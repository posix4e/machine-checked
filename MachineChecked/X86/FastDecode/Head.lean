/-
  MachineChecked.X86.FastDecode.Head

  Optimized, formally proved-equal prefix/head/parser execution hot path for Rattle's
  `X86.decode`.

  Eliminates the main per-instruction allocation and dispatch bottlenecks in upstream `X86.Decode`:
  * `Head.withPrefix`: replaces the 11-element `List` + `List.lookup` + eager `plain` copy
    with an O(1) 256-entry `Array` classification table + C-switch dispatch (allocating
    nothing on non-prefix opcode bytes).
  * Byte-0 fast path (`fastDecodeWithConfigRaw` / `fastDecodeWithConfig`): handles the
    dominant x86-64 shapes (0-prefix 1-byte opcodes, `REX + 1-byte opcode`, `0x0F + opcode`,
    `REX + 0x0F + opcode`) using fresh literal `Head` constructors (zero reads/`lean_inc`s
    of shared `Head.empty`, zero `setFields`/`isUd`/`clwb`/`0F01` checks on map-0 opcodes).
  * Cold prefix loop (`fastParseHeadCont` / `fastParseHeadAt`): compact O(1) `HeadByteClass`
    dispatch with shared `@[noinline]` `applyLegacyPrefixFast` and out-of-line VEX/EVEX/REX2
    handlers (keeping hot code small in L1 I-cache).
  * `decodeLenient` + `afterHead` + `allUsed`: skips dead AMD / non-64-bit / CLWB /
    `unlessOmitted` / `mayBeOmitted` wrappers on Intel 64-bit dialects, isolates cold
    CLWB / `0x0F01` / non-Intel64 branches in `@[noinline]` helpers (zero eager `Head`
    field unpacking or closure allocation on the hot path), and fuses `allUsed` +
    `reservedIf .scalarVexLength` + pair projection into `fastRunParserDecodeMUsed`.

  Every fast routine is proved **formally equal** to upstream `X86.Decode.*` /
  `BareMachine.runParserPrefix` with zero `sorry`, zero `native_decide`, zero `bv_decide`,
  and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

import MachineChecked.X86.BareMachine

namespace MachineChecked.X86.FastDecode

open _root_.X86 _root_.X86.Decode
open MachineChecked.X86.BareMachine

/-! ## Section 1: Fused Byte-Limited Parser Runners (`fastRunParser`, `fastRunParserDecodeM`, `fastRunParserDecodeMUsed`) -/

/-- Direct byte-limited parser runner over a `ByteArray`, avoiding per-byte `Parser.upTo`
    wrapper closures and `BitVec.ofNat` modulo overhead. -/
def fastRunParser {α : Type} :
    (limit : Nat) → Parser α → ByteArray → Nat → Nat → Option (α × Nat)
  | _, .ret a, _, _, consumed => some (a, consumed)
  | limit + 1, .next k, bs, off, consumed =>
    if h : off < bs.size then
      fastRunParser limit (k bs[off].toBitVec) bs (off + 1) (consumed + 1)
    else none
  | _, _, _, _, _ => none

/-- Fused `DecodeM` runner that simultaneously interprets `Parser`, enforces the `limit` byte
    cap, checks `isLongScalar` (matching `reservedIf .scalarVexLength`), and projects `Instr`
    without intermediate `Parser.bind` closures or nested `Option (Prod ...)` allocations. -/
@[specialize 1] def fastRunParserDecodeM (isLongScalarFn : Head → Bool) :
    (limit : Nat) → Parser (Instr × DecodeState) → ByteArray → Nat → Nat → Option (Instr × Nat)
  | _, .ret (i, s'), _, _, consumed =>
    if isLongScalarFn s'.head then none else some (i, consumed)
  | limit + 1, .next k, bs, off, consumed =>
    if h : off < bs.size then
      fastRunParserDecodeM isLongScalarFn limit (k bs[off].toBitVec) bs (off + 1) (consumed + 1)
    else none
  | _, _, _, _, _ => none

/-- Fused `DecodeM` runner that additionally checks `s'.unused.isEmpty` at `.ret` (fusing
    `X86.Decode.allUsed` directly so `Tables` does not need to wrap every operand byte in
    `finishAllUsed` `.next` closures). Exact for all dialects because both `.invalid` and
    `.mayReject` (AMD erratum 1339 on `[.z]`) map to `none` under `runParserPrefix`. -/
@[specialize 1] def fastRunParserDecodeMUsed (isLongScalarFn : Head → Bool) :
    (limit : Nat) → Parser (Instr × DecodeState) → ByteArray → Nat → Nat → Option (Instr × Nat)
  | _, .ret (i, s'), _, _, consumed =>
    match s'.unused with
    | [] => if isLongScalarFn s'.head then none else some (i, consumed)
    | _ :: _ => none
  | limit + 1, .next k, bs, off, consumed =>
    if h : off < bs.size then
      fastRunParserDecodeMUsed isLongScalarFn limit (k bs[off].toBitVec) bs (off + 1) (consumed + 1)
    else none
  | _, _, _, _, _ => none

private theorem uint8_toBitVec_eq_ofNat (u : UInt8) :
    u.toBitVec = BitVec.ofNat 8 u.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt u.toBitVec.isLt).symm

theorem fastRunParser_eq_runParserPrefix (fuel limit : Nat) (hfl : limit < fuel)
    (p : Parser Instr) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser limit p bs off consumed =
      runParserPrefix fuel (p.upTo limit) bs off consumed := by
  induction limit generalizing fuel p off consumed with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases p <;> rfl
  | succ limit' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases p with
      | ret a => rfl
      | invalid => rfl
      | tooLong => rfl
      | unmodelled => rfl
      | mayReject d rest => rfl
      | reserved d rest => rfl
      | next k =>
        simp only [fastRunParser, Parser.upTo, runParserPrefix]
        split
        · rw [uint8_toBitVec_eq_ofNat]
          exact ih fuel' (by omega) (k (BitVec.ofNat 8 bs[off].toNat)) (off + 1) (consumed + 1)
        · rfl

theorem fastRunParser_unlessOmitted {α : Type} (omits : Bool) (limit : Nat)
    (p : Parser α) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser limit (unlessOmitted omits p) bs off consumed =
      fastRunParser limit p bs off consumed := by
  induction limit generalizing p off consumed with
  | zero =>
    cases p with
    | invalid => cases omits <;> rfl
    | _ => rfl
  | succ limit' ih =>
    cases p with
    | ret a => rfl
    | invalid => cases omits <;> rfl
    | tooLong => rfl
    | unmodelled => rfl
    | mayReject d rest => rfl
    | reserved d rest => rfl
    | next k =>
      simp only [unlessOmitted, fastRunParser]
      split
      · exact ih (k bs[off].toBitVec) (off + 1) (consumed + 1)
      · rfl

theorem fastRunParser_consumed_le {α : Type} {limit : Nat} {p : Parser α}
    {bs : ByteArray} {off consumed consumed' : Nat} {a : α}
    (h : fastRunParser limit p bs off consumed = some (a, consumed')) :
    consumed ≤ consumed' := by
  induction limit generalizing p off consumed with
  | zero =>
    cases p with
    | ret x =>
      simp only [fastRunParser, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | _ => simp [fastRunParser] at h
  | succ limit' ih =>
    cases p with
    | ret x =>
      simp only [fastRunParser, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | next k =>
      simp only [fastRunParser] at h
      split at h
      · have hle := ih h
        omega
      · contradiction
    | _ => simp [fastRunParser] at h

theorem fastRunParser_bind {α β : Type} (limit : Nat) (p : Parser α) (f : α → Parser β)
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParser limit (p.bind f) bs off consumed =
      match fastRunParser limit p bs off consumed with
      | none => none
      | some (a, consumed') =>
        fastRunParser (limit - (consumed' - consumed)) (f a) bs
          (off + (consumed' - consumed)) consumed' := by
  induction limit generalizing p off consumed with
  | zero =>
    cases p <;> simp [Parser.bind, fastRunParser]
  | succ limit' ih =>
    cases p with
    | ret a => simp [Parser.bind, fastRunParser]
    | invalid => rfl
    | tooLong => rfl
    | unmodelled => rfl
    | mayReject d rest => rfl
    | reserved d rest => rfl
    | next k =>
      simp only [Parser.bind, fastRunParser]
      split
      · rw [ih (k bs[off].toBitVec) (off + 1) (consumed + 1)]
        cases hres : fastRunParser limit' (k bs[off].toBitVec) bs (off + 1) (consumed + 1) with
        | none => rfl
        | some ac =>
          rcases ac with ⟨a, consumed'⟩
          dsimp only
          have hle := fastRunParser_consumed_le hres
          have h1 : limit' - (consumed' - (consumed + 1)) =
              limit' + 1 - (consumed' - consumed) := by omega
          have h2 : off + 1 + (consumed' - (consumed + 1)) =
              off + (consumed' - consumed) := by omega
          rw [h1, h2]
      · rfl

theorem fastRunParserDecodeM_eq (isLongScalarFn : Head → Bool)
    (hLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (limit : Nat) (p : Parser (Instr × DecodeState))
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParserDecodeM isLongScalarFn limit p bs off consumed =
      fastRunParser limit
        ((p.bind fun x =>
          (DecodeM.reservedIf .scalarVexLength x.2.head.isLongScalar x.2).bind
            fun y => .ret (x.1, y.2)).bind fun z => .ret z.1)
        bs off consumed := by
  induction limit generalizing p off consumed with
  | zero =>
    cases p with
    | ret x =>
      rcases x with ⟨i, s'⟩
      simp only [fastRunParserDecodeM, hLong, Parser.bind, DecodeM.reservedIf]
      cases s'.head.isLongScalar <;> rfl
    | _ => rfl
  | succ limit' ih =>
    cases p with
    | ret x =>
      rcases x with ⟨i, s'⟩
      simp only [fastRunParserDecodeM, hLong, Parser.bind, DecodeM.reservedIf]
      cases s'.head.isLongScalar <;> rfl
    | invalid => rfl
    | tooLong => rfl
    | unmodelled => rfl
    | mayReject d rest => rfl
    | reserved d rest => rfl
    | next k =>
      simp only [fastRunParserDecodeM, Parser.bind, fastRunParser]
      split
      · exact ih (k bs[off].toBitVec) (off + 1) (consumed + 1)
      · rfl

private theorem fastRunParserDecodeM_allUsed_ret (isLongScalarFn : Head → Bool)
    (limit : Nat) (i : Instr) (s' : DecodeState) (bs : ByteArray) (off consumed : Nat) :
    (match s'.unused with
     | [] => if isLongScalarFn s'.head then none else some (i, consumed)
     | _ :: _ => none) =
      fastRunParserDecodeM isLongScalarFn limit
        ((allUsed i s').bind fun y => .ret (i, y.2)) bs off consumed := by
  unfold allUsed
  simp only [Bind.bind, DecodeM.state, Parser.bind]
  cases hu : s'.unused with
  | nil =>
    simp only [List.isEmpty_nil, DecodeM.require]
    have hneq : (([] : List PrefixField) == [.z]) = false := rfl
    rw [hneq]
    simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Parser.bind]
    cases limit <;> rfl
  | cons f fs =>
    cases hzeq : (f :: fs == [.z]) with
    | true =>
      simp only [↓reduceIte, DecodeM.amdMayIgnore, DecodeM.amd, DecodeM.dialect, DecodeM.state,
        DecodeM.require, DecodeM.invalid, DecodeM.mayReject, DecodeM.parse, Bind.bind, Pure.pure,
        Parser.bind]
      cases s'.dialect.cpu.hasQuirk .amdEncodings <;> cases limit <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, DecodeM.require,
        DecodeM.invalid, DecodeM.parse, Parser.bind]
      cases limit <;> rfl

theorem fastRunParserDecodeMUsed_eq (isLongScalarFn : Head → Bool)
    (limit : Nat) (p : Parser (Instr × DecodeState))
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParserDecodeMUsed isLongScalarFn limit p bs off consumed =
      fastRunParserDecodeM isLongScalarFn limit
        (p.bind fun x => (allUsed x.1 x.2).bind fun y => .ret (x.1, y.2))
        bs off consumed := by
  induction limit generalizing p off consumed with
  | zero =>
    cases p with
    | ret x =>
      rcases x with ⟨i, s'⟩
      exact fastRunParserDecodeM_allUsed_ret isLongScalarFn 0 i s' bs off consumed
    | _ => rfl
  | succ limit' ih =>
    cases p with
    | ret x =>
      rcases x with ⟨i, s'⟩
      exact fastRunParserDecodeM_allUsed_ret isLongScalarFn (limit' + 1) i s' bs off consumed
    | invalid => rfl
    | tooLong => rfl
    | unmodelled => rfl
    | mayReject d rest => rfl
    | reserved d rest => rfl
    | next k =>
      simp only [fastRunParserDecodeMUsed, Parser.bind, fastRunParserDecodeM]
      split
      · exact ih (k bs[off].toBitVec) (off + 1) (consumed + 1)
      · rfl

theorem parser_orLenient_invalid {α : Type} (c : Choice) (p : Parser α) :
    p.orLenient c .invalid = p := by
  induction p with
  | ret a => rfl
  | invalid => rfl
  | tooLong => rfl
  | unmodelled => rfl
  | mayReject d rest ih => simp [Parser.orLenient, ih]
  | reserved d rest ih => simp [Parser.orLenient, ih]
  | next k _ => rfl

/-! ## Section 2: Bit-Masking, Fresh Literal `Head` Constructors, O(1) Byte-Class Table & Prefix Helpers -/

/-- Precomputed dialect flags, hoisted once per dialect to avoid per-instruction `CpuModel.features`
    and `Quirk.vendor` lookups. -/
structure DialectConfig where
  dialect : Dialect
  is64 : Bool
  dropLegacySeg : Bool
  hasApx : Bool
  hasAvx512f : Bool
  hasVex : Bool
  isIntel64 : Bool
  hasClwb : Bool

def DialectConfig.ofDialect (d : Dialect) : DialectConfig :=
  let is64 := d.is64Bit
  { dialect := d
    is64 := is64
    dropLegacySeg := is64 && !d.allSegments
    hasApx := d.apx
    hasAvx512f := d.cpu.has .avx512f
    hasVex := d.mode.hasVex
    isIntel64 := is64 && !d.cpu.hasQuirk .amdEncodings
    hasClwb := d.cpu.has .clwb }

/-- Classification of every first/prefix/opcode byte into a dense enum so `match` compiles to a
    single O(1) C `switch` jump table after one bounds-check-free array load. -/
inductive HeadByteClass
  | normal
  | rex
  | esc0F
  | p66 | pF3 | pF2 | lock | p67 | fs | gs | es | cs | ss | ds
  | vexC4 | vexC5 | evex62 | rex2D5
  deriving DecidableEq

def classifyHeadByte (u : UInt8) : HeadByteClass :=
  if (u &&& 0xF0) == 0x40 then .rex
  else match u with
    | 0x0F => .esc0F
    | 0x66 => .p66 | 0xF3 => .pF3 | 0xF2 => .pF2 | 0xF0 => .lock | 0x67 => .p67
    | 0x64 => .fs  | 0x65 => .gs  | 0x26 => .es  | 0x2E => .cs   | 0x36 => .ss | 0x3E => .ds
    | 0xC4 => .vexC4 | 0xC5 => .vexC5 | 0x62 => .evex62 | 0xD5 => .rex2D5
    | _ => .normal

/-- Precomputed 256-entry table mapping `u.toNat` directly to `HeadByteClass` in O(1). -/
def headByteClassTable : Array HeadByteClass :=
  Array.ofFn fun (i : Fin 256) => classifyHeadByte (UInt8.ofNat i.val)

theorem headByteClassTable_size : headByteClassTable.size = 256 := by
  simp [headByteClassTable]

theorem headByteClassTable_get (u : UInt8) :
    headByteClassTable[u.toNat]'(by rw [headByteClassTable_size]; exact u.toBitVec.isLt) =
      classifyHeadByte u := by
  simp only [headByteClassTable, Array.getElem_ofFn]
  have heq : UInt8.ofNat u.toNat = u := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat u.toNat).toNat = u.toNat
    simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt u.toBitVec.isLt
  rw [heq]

@[inline] def headByteClassOf (u : UInt8) : HeadByteClass :=
  headByteClassTable[u.toNat]'(by rw [headByteClassTable_size]; exact u.toBitVec.isLt)

theorem headByteClassOf_eq (u : UInt8) : headByteClassOf u = classifyHeadByte u :=
  headByteClassTable_get u

private def zeroBits2 : Bits 2 := 0#2
private def zeroBits3 : Bits 3 := 0#3

/-- Fresh literal `Head` for a 0-prefix 1-byte opcode (zero reads/`lean_inc`s of `Head.empty`). -/
@[inline] def mkHeadNormal (op : Byte) : Head :=
  { lock := false, prefix66 := false, prefix67 := false, prefix3E := false, rep := .none,
    seg := none, encoding := .legacy, rex := false, rex2 := false, w := false, r := 0, x := 0,
    b := 0, x4 := 0, vvvv := 0, v4 := 0, pp := .np, ll := zeroBits2, aaa := zeroBits3,
    z := false, evexB := false, nd := false, map := 0, opcode := op, modrm := none }

/-- Fresh literal `Head` for `REX + 1-byte opcode` (single allocation, zero `Head.empty` copy). -/
@[inline] def mkHeadRex (u : UInt8) (op : Byte) : Head :=
  { lock := false, prefix66 := false, prefix67 := false, prefix3E := false, rep := .none,
    seg := none, encoding := .legacy, rex := true, rex2 := false,
    w := (u &&& 0x08) != 0,
    r := if (u &&& 0x04) != 0 then 8 else 0,
    x := if (u &&& 0x02) != 0 then 8 else 0,
    b := if (u &&& 0x01) != 0 then 8 else 0,
    x4 := 0, vvvv := 0, v4 := 0, pp := .np, ll := zeroBits2, aaa := zeroBits3,
    z := false, evexB := false, nd := false, map := 0, opcode := op, modrm := none }

/-- Fresh literal `Head` for a single `REX` prefix before entering the cold prefix loop. -/
@[inline] def mkHeadRexOnly (u : UInt8) : Head :=
  mkHeadRex u 0#8

/-- Fresh literal `Head` for a 0-prefix `0x0F` map-1 opcode. -/
@[inline] def mkHeadMap1 (op : Byte) : Head :=
  { lock := false, prefix66 := false, prefix67 := false, prefix3E := false, rep := .none,
    seg := none, encoding := .legacy, rex := false, rex2 := false, w := false, r := 0, x := 0,
    b := 0, x4 := 0, vvvv := 0, v4 := 0, pp := .np, ll := zeroBits2, aaa := zeroBits3,
    z := false, evexB := false, nd := false, map := 1, opcode := op, modrm := none }

/-- Fresh literal `Head` for `REX + 0x0F` map-1 opcode. -/
@[inline] def mkHeadRexMap1 (u : UInt8) (op : Byte) : Head :=
  { lock := false, prefix66 := false, prefix67 := false, prefix3E := false, rep := .none,
    seg := none, encoding := .legacy, rex := true, rex2 := false,
    w := (u &&& 0x08) != 0,
    r := if (u &&& 0x04) != 0 then 8 else 0,
    x := if (u &&& 0x02) != 0 then 8 else 0,
    b := if (u &&& 0x01) != 0 then 8 else 0,
    x4 := 0, vvvv := 0, v4 := 0, pp := .np, ll := zeroBits2, aaa := zeroBits3,
    z := false, evexB := false, nd := false, map := 1, opcode := op, modrm := none }

@[inline] def fastWithRex (h : Head) (u : UInt8) : Head :=
  { h with
    rex := (u &&& 0x40) != 0
    w := (u &&& 0x08) != 0
    r := if (u &&& 0x04) != 0 then 8 else 0
    x := if (u &&& 0x02) != 0 then 8 else 0
    b := if (u &&& 0x01) != 0 then 8 else 0 }

/-- Specialized `fastWithRex` when `u` is already known to be a REX prefix (`0x40..0x4F`),
    where bit 6 (`rex`) is statically `true`. -/
@[inline] def fastWithRexPrefix (h : Head) (u : UInt8) : Head :=
  { h with
    rex := true
    w := (u &&& 0x08) != 0
    r := if (u &&& 0x04) != 0 then 8 else 0
    x := if (u &&& 0x02) != 0 then 8 else 0
    b := if (u &&& 0x01) != 0 then 8 else 0 }

@[inline] def fastClearRex (h : Head) : Head :=
  { h with rex := false, w := false, r := 0, x := 0, b := 0 }

/-- Shared out-of-line legacy prefix updater so `fastParseHeadCont` does not duplicate 11
    separate 25-field `Head` struct-update blocks in generated C. Still mutates `h` in-place
    when `h` is uniquely owned (RC=1). -/
@[noinline] def applyLegacyPrefixFast (dropLegacySeg : Bool) (h : Head) (cls : HeadByteClass) : Head :=
  let plain := fastClearRex h
  match cls with
  | .p66 => { plain with prefix66 := true }
  | .pF3 => { plain with rep := .rep }
  | .pF2 => { plain with rep := .repne }
  | .lock => { plain with lock := true }
  | .p67 => { plain with prefix67 := true }
  | .fs => { plain with seg := some .fs }
  | .gs => { plain with seg := some .gs }
  | .es => if dropLegacySeg then plain else { plain with seg := some .es }
  | .cs => if dropLegacySeg then plain else { plain with seg := some .cs }
  | .ss => if dropLegacySeg then plain else { plain with seg := some .ss }
  | .ds => if dropLegacySeg then { plain with prefix3E := true }
           else { plain with seg := some .ds, prefix3E := true }
  | _ => plain

@[inline] def fastMandatoryPrefixOfBits (u : UInt8) : MandatoryPrefix :=
  match u &&& 3 with
  | 0 => .np
  | 1 => .p66
  | 2 => .pF3
  | _ => .pF2

@[inline] def fastIsVectorMap (n : Nat) : Bool :=
  n == 1 || n == 2 || n == 3 || n == 5 || n == 6 || n == 7

@[inline] def fastWithPayload (is64 : Bool) (h : Head) (p q : UInt8) : Head :=
  { h with
    r := if (p &&& 0x80) == 0 then 8 else 0
    x := if (p &&& 0x40) == 0 then 8 else 0
    b := if is64 then (if (p &&& 0x20) == 0 then 8 else 0) else 0
    w := (q &&& 0x80) != 0
    vvvv := (((~~~q) >>> 3) &&& 0x0F).toNat
    pp := fastMandatoryPrefixOfBits q }

/-- O(1) table-dispatched prefix matcher replacing `Head.withPrefix`'s 11-element `List`
    allocation and eager `h.withRex 0#8` copy. Returns `none` with zero allocations for
    non-prefix bytes. -/
def fastWithPrefix (d : Dialect) (h : Head) (c : Byte) : Option Head :=
  let u := UInt8.ofBitVec c
  match headByteClassOf u with
  | .normal | .esc0F | .vexC4 | .vexC5 | .evex62 | .rex2D5 => none
  | .rex => if d.is64Bit then some (fastWithRexPrefix h u) else none
  | cls => some (applyLegacyPrefixFast (d.is64Bit && !d.allSegments) h cls)

/-! ### Pure kernel-decided 8-bit helper lemmas (zero `native_decide` / `bv_decide`) -/

private theorem forall_uint8_of_fin16 (P : UInt8 → Prop)
    (h : ∀ hi lo : Fin 16, P (UInt8.ofNat (16 * hi.val + lo.val))) : ∀ u : UInt8, P u := by
  intro u
  have hlt : u.toNat < 256 := u.toBitVec.isLt
  have hhi : u.toNat / 16 < 16 := by omega
  have hlo : u.toNat % 16 < 16 := by omega
  have heq : UInt8.ofNat (16 * (u.toNat / 16) + u.toNat % 16) = u := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat (16 * (u.toNat / 16) + u.toNat % 16)).toNat = u.toNat
    simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
    omega
  rw [← heq]
  exact h ⟨u.toNat / 16, hhi⟩ ⟨u.toNat % 16, hlo⟩

private theorem u8_isRex_eq : ∀ u : UInt8,
    ((u &&& 0xF0) == 0x40) = (Bits.field u.toBitVec 4 4 == 4) :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_rex_bit6 : ∀ u : UInt8,
    classifyHeadByte u = .rex → Bits.bit u.toBitVec 6 = true :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_bit6_eq : ∀ u : UInt8,
    ((u &&& 0x40) != 0) = Bits.bit u.toBitVec 6 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_bit3_eq : ∀ u : UInt8,
    ((u &&& 0x08) != 0) = Bits.bit u.toBitVec 3 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_bit7_eq : ∀ u : UInt8,
    ((u &&& 0x80) != 0) = Bits.bit u.toBitVec 7 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_bit4_eq : ∀ u : UInt8,
    ((u &&& 0x10) != 0) = Bits.bit u.toBitVec 4 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_bit2_eq : ∀ u : UInt8,
    ((u &&& 0x04) != 0) = Bits.bit u.toBitVec 2 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_rexR_eq : ∀ u : UInt8,
    (if (u &&& 0x04) != 0 then 8 else 0) = 8 * Bits.field u.toBitVec 2 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_rexX_eq : ∀ u : UInt8,
    (if (u &&& 0x02) != 0 then 8 else 0) = 8 * Bits.field u.toBitVec 1 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_rexB_eq : ∀ u : UInt8,
    (if (u &&& 0x01) != 0 then 8 else 0) = 8 * Bits.field u.toBitVec 0 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_inv7_eq : ∀ u : UInt8,
    (if (u &&& 0x80) == 0 then 8 else 0) = 8 * inverted u.toBitVec 7 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_inv6_eq : ∀ u : UInt8,
    (if (u &&& 0x40) == 0 then 8 else 0) = 8 * inverted u.toBitVec 6 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_inv5_eq : ∀ u : UInt8,
    (if (u &&& 0x20) == 0 then 8 else 0) = 8 * inverted u.toBitVec 5 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_inv4_16_eq : ∀ u : UInt8,
    (if (u &&& 0x10) == 0 then 16 else 0) = 16 * inverted u.toBitVec 4 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_inv3_16_eq : ∀ u : UInt8,
    (if (u &&& 0x08) == 0 then 16 else 0) = 16 * inverted u.toBitVec 3 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_inv2_16_eq : ∀ u : UInt8,
    (if (u &&& 0x04) == 0 then 16 else 0) = 16 * inverted u.toBitVec 2 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_inv3_4_eq : ∀ u : UInt8,
    (((~~~u) >>> 3) &&& 0x0F).toNat = inverted u.toBitVec 3 4 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_vexLL_eq : ∀ u : UInt8,
    (if (u &&& 0x04) != 0 then (1#2 : Bits 2) else 0#2) = Bits.zext 2 (Bits.slice u.toBitVec 2 1) :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_mod3_eq : ∀ u : UInt8,
    ((u &&& 0xC0) == 0xC0) = (modOf u.toBitVec == 3) :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_field05_eq : ∀ u : UInt8,
    (u &&& 0x1F).toNat = Bits.field u.toBitVec 0 5 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_field04_eq : ∀ u : UInt8,
    (u &&& 0x0F).toNat = Bits.field u.toBitVec 0 4 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_field03_eq : ∀ u : UInt8,
    (u &&& 0x07).toNat = Bits.field u.toBitVec 0 3 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_field71_eq : ∀ u : UInt8,
    (u >>> 7).toNat = Bits.field u.toBitVec 7 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_field61_16_eq : ∀ u : UInt8,
    (if (u &&& 0x40) != 0 then 16 else 0) = 16 * Bits.field u.toBitVec 6 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_field51_16_eq : ∀ u : UInt8,
    (if (u &&& 0x20) != 0 then 16 else 0) = 16 * Bits.field u.toBitVec 5 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_field41_16_eq : ∀ u : UInt8,
    (if (u &&& 0x10) != 0 then 16 else 0) = 16 * Bits.field u.toBitVec 4 1 :=
  forall_uint8_of_fin16 _ (by decide)

private theorem u8_field31_16_eq : ∀ u : UInt8,
    (if (u &&& 0x08) != 0 then 16 else 0) = 16 * Bits.field u.toBitVec 3 1 :=
  forall_uint8_of_fin16 _ (by decide)

theorem fastMandatoryPrefixOfBits_eq : ∀ u : UInt8,
    fastMandatoryPrefixOfBits u = MandatoryPrefix.ofBits (Bits.slice u.toBitVec 0 2) :=
  forall_uint8_of_fin16 _ (by decide)

theorem fastWithRex_eq (h : Head) (u : UInt8) :
    fastWithRex h u = h.withRex u.toBitVec := by
  simp only [fastWithRex, Head.withRex, u8_bit6_eq, u8_bit3_eq, u8_rexR_eq, u8_rexX_eq, u8_rexB_eq]

theorem fastWithRexPrefix_eq (h : Head) (u : UInt8) (hrex : classifyHeadByte u = .rex) :
    fastWithRexPrefix h u = h.withRex u.toBitVec := by
  simp only [fastWithRexPrefix, Head.withRex, u8_rex_bit6 u hrex, u8_bit3_eq,
    u8_rexR_eq, u8_rexX_eq, u8_rexB_eq]

theorem fastClearRex_eq (h : Head) : fastClearRex h = h.withRex 0#8 := rfl

theorem fastIsVectorMap_eq (n : Nat) :
    fastIsVectorMap n = vectorMaps.contains n := by
  have hbeq : ∀ k : Nat, (n == k) = decide (n = k) := fun k => by
    cases h : (n == k)
    · simp only [beq_eq_false_iff_ne] at h; simp [h]
    · simp only [beq_iff_eq] at h; simp [h]
  simp [fastIsVectorMap, vectorMaps, Bool.or_assoc, hbeq]

theorem fastWithPayload_eq (d : Dialect) (h : Head) (p q : UInt8) :
    fastWithPayload d.is64Bit h p q = h.withPayload d p.toBitVec q.toBitVec := by
  simp only [fastWithPayload, Head.withPayload, u8_inv7_eq, u8_inv6_eq, u8_inv5_eq,
    u8_bit7_eq, u8_inv3_4_eq, fastMandatoryPrefixOfBits_eq]

private theorem u8_beq_eq_toBitVec (u : UInt8) (v : UInt8) :
    (u == v) = (u.toBitVec == v.toBitVec) := by
  cases u; cases v; rfl

/-- Helper classifying legacy prefixes purely by `UInt8`, used for proving `fastWithPrefix_eq`. -/
private inductive LegacyPrefixKind
  | none | lock | repne | rep | p66 | p67 | fs | gs | es | cs | ss | ds
  deriving DecidableEq

private def rawLegacyList : List (Byte × LegacyPrefixKind) :=
  [(0xF0#8, .lock), (0xF2#8, .repne), (0xF3#8, .rep),
   (0x66#8, .p66), (0x67#8, .p67), (0x64#8, .fs), (0x65#8, .gs),
   (0x26#8, .es), (0x2E#8, .cs), (0x36#8, .ss), (0x3E#8, .ds)]

private def lookupLegacyPrefix (u : UInt8) : LegacyPrefixKind :=
  (List.lookup u.toBitVec rawLegacyList).getD .none

private def headClassToLegacyKind : HeadByteClass → LegacyPrefixKind
  | .lock => .lock | .pF2 => .repne | .pF3 => .rep
  | .p66 => .p66 | .p67 => .p67 | .fs => .fs | .gs => .gs
  | .es => .es | .cs => .cs | .ss => .ss | .ds => .ds
  | _ => .none

private theorem headClass_isRex_iff : ∀ u : UInt8,
    (classifyHeadByte u == .rex) = ((u &&& 0xF0) == 0x40) :=
  forall_uint8_of_fin16 _ (by decide)

private theorem headClass_legacy_eq : ∀ u : UInt8,
    headClassToLegacyKind (classifyHeadByte u) = lookupLegacyPrefix u :=
  forall_uint8_of_fin16 _ (by decide)

private theorem lookup_rawLegacyList_ne_none : ∀ u : UInt8,
    List.lookup u.toBitVec rawLegacyList ≠ some .none :=
  forall_uint8_of_fin16 _ (by decide)

private theorem headClass_special_val : ∀ u : UInt8,
    (classifyHeadByte u = .esc0F → u = 0x0F) ∧
    (classifyHeadByte u = .vexC4 → u = 0xC4) ∧
    (classifyHeadByte u = .vexC5 → u = 0xC5) ∧
    (classifyHeadByte u = .evex62 → u = 0x62) ∧
    (classifyHeadByte u = .rex2D5 → u = 0xD5) ∧
    ((classifyHeadByte u = .normal ∨ classifyHeadByte u = .rex) →
      (u.toBitVec == 0xC4#8) = false ∧ (u.toBitVec == 0xC5#8) = false ∧
      (u.toBitVec == 0x62#8) = false ∧ (u.toBitVec == 0xD5#8) = false ∧
      (u.toBitVec == 0x0F#8) = false) :=
  forall_uint8_of_fin16 _ (by decide)

private theorem list_lookup_map_snd {α β γ : Type} [BEq α] (a : α) (f : β → γ)
    (xs : List (α × β)) :
    List.lookup a (xs.map fun p => (p.1, f p.2)) = (List.lookup a xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.lookup]
    cases a == x.1 <;> simp [ih]

private def applyLegacyPrefixKind (dropLegacySeg : Bool) (plain : Head) :
    LegacyPrefixKind → Option Head
  | .none  => none
  | .lock  => some { plain with lock := true }
  | .repne => some { plain with rep := .repne }
  | .rep   => some { plain with rep := .rep }
  | .p66   => some { plain with prefix66 := true }
  | .p67   => some { plain with prefix67 := true }
  | .fs    => some { plain with seg := some .fs }
  | .gs    => some { plain with seg := some .gs }
  | .es    => some (if dropLegacySeg then plain else { plain with seg := some .es })
  | .cs    => some (if dropLegacySeg then plain else { plain with seg := some .cs })
  | .ss    => some (if dropLegacySeg then plain else { plain with seg := some .ss })
  | .ds    => some (if dropLegacySeg then { plain with prefix3E := true }
                    else { plain with seg := some .ds, prefix3E := true })

private def applyLegacyPrefixKindVal (dropLegacySeg : Bool) (plain : Head) :
    LegacyPrefixKind → Head
  | .none  => plain
  | .lock  => { plain with lock := true }
  | .repne => { plain with rep := .repne }
  | .rep   => { plain with rep := .rep }
  | .p66   => { plain with prefix66 := true }
  | .p67   => { plain with prefix67 := true }
  | .fs    => { plain with seg := some .fs }
  | .gs    => { plain with seg := some .gs }
  | .es    => if dropLegacySeg then plain else { plain with seg := some .es }
  | .cs    => if dropLegacySeg then plain else { plain with seg := some .cs }
  | .ss    => if dropLegacySeg then plain else { plain with seg := some .ss }
  | .ds    => if dropLegacySeg then { plain with prefix3E := true }
              else { plain with seg := some .ds, prefix3E := true }

private theorem head_withPrefix_via_class (d : Dialect) (h : Head) (u : UInt8) :
    Head.withPrefix d h u.toBitVec =
      match classifyHeadByte u with
      | .rex => if d.is64Bit then some (fastWithRexPrefix h u) else none
      | cls => applyLegacyPrefixKind (d.is64Bit && !d.allSegments) (fastClearRex h)
                 (headClassToLegacyKind cls) := by
  unfold Head.withPrefix
  rw [← u8_isRex_eq u, ← headClass_isRex_iff u]
  have hrex_case :
      (if d.is64Bit && (classifyHeadByte u == .rex) then some (h.withRex u.toBitVec)
       else applyLegacyPrefixKind (d.is64Bit && !d.allSegments) (fastClearRex h)
         (headClassToLegacyKind (classifyHeadByte u))) =
      match classifyHeadByte u with
      | .rex => if d.is64Bit then some (fastWithRexPrefix h u) else none
      | cls => applyLegacyPrefixKind (d.is64Bit && !d.allSegments) (fastClearRex h)
                 (headClassToLegacyKind cls) := by
    cases hcls : classifyHeadByte u with
    | rex =>
      simp only [beq_self_eq_true, Bool.and_true, headClassToLegacyKind, applyLegacyPrefixKind]
      rw [← fastWithRexPrefix_eq h u hcls]
    | _ => simp
  rw [← hrex_case]
  by_cases hrex : (d.is64Bit && (classifyHeadByte u == .rex)) = true
  · simp [hrex]
  · simp only [hrex, Bool.false_eq_true, ↓reduceIte]
    let drop := d.is64Bit && !d.allSegments
    let plain := fastClearRex h
    have hplain : h.withRex 0#8 = plain := rfl
    rw [hplain]
    have hds :
        { (if drop then plain else { plain with seg := some .ds }) with prefix3E := true } =
        (if drop then { plain with prefix3E := true }
         else { plain with seg := some .ds, prefix3E := true }) := by
      cases hdrop : drop <;> rfl
    have hmap :
        [(0xF0#8, { plain with lock := true }),
         (0xF2#8, { plain with rep := .repne }), (0xF3#8, { plain with rep := .rep }),
         (0x66#8, { plain with prefix66 := true }), (0x67#8, { plain with prefix67 := true }),
         (0x64#8, { plain with seg := some .fs }), (0x65#8, { plain with seg := some .gs }),
         (0x26#8, if drop then plain else { plain with seg := some .es }),
         (0x2E#8, if drop then plain else { plain with seg := some .cs }),
         (0x36#8, if drop then plain else { plain with seg := some .ss }),
         (0x3E#8, { (if drop then plain else { plain with seg := some .ds }) with prefix3E := true })]
        = rawLegacyList.map (fun p => (p.1, applyLegacyPrefixKindVal drop plain p.2)) := by
      simp [rawLegacyList, applyLegacyPrefixKindVal, hds]
    change List.lookup u.toBitVec
        [(0xF0#8, { plain with lock := true }),
         (0xF2#8, { plain with rep := .repne }), (0xF3#8, { plain with rep := .rep }),
         (0x66#8, { plain with prefix66 := true }), (0x67#8, { plain with prefix67 := true }),
         (0x64#8, { plain with seg := some .fs }), (0x65#8, { plain with seg := some .gs }),
         (0x26#8, if drop then plain else { plain with seg := some .es }),
         (0x2E#8, if drop then plain else { plain with seg := some .cs }),
         (0x36#8, if drop then plain else { plain with seg := some .ss }),
         (0x3E#8, { (if drop then plain else { plain with seg := some .ds }) with prefix3E := true })]
      = applyLegacyPrefixKind drop plain (headClassToLegacyKind (classifyHeadByte u))
    rw [hmap, list_lookup_map_snd, headClass_legacy_eq u]
    unfold lookupLegacyPrefix
    cases hlu : List.lookup u.toBitVec rawLegacyList with
    | none => rfl
    | some k =>
      cases k with
      | none => exact absurd hlu (lookup_rawLegacyList_ne_none u)
      | _ => rfl

theorem fastWithPrefix_eq (d : Dialect) (h : Head) (c : Byte) :
    fastWithPrefix d h c = Head.withPrefix d h c := by
  have hc : c = (UInt8.ofBitVec c).toBitVec := rfl
  rw [hc, head_withPrefix_via_class]
  unfold fastWithPrefix
  dsimp only
  have hu : UInt8.ofBitVec (UInt8.ofBitVec c).toBitVec = UInt8.ofBitVec c := rfl
  rw [hu, headByteClassOf_eq]
  cases classifyHeadByte (UInt8.ofBitVec c) <;> rfl

/-! ## Section 3: Direct ByteArray Head Parser (`fastParseHeadCont`, `fastParseHeadAt`) -/

/-- Out-of-line VEX/EVEX handler (kept non-inline to keep the hot prefix loop compact in L1 I-cache). -/
@[specialize 2] def fastVexOrEvexCont {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (h : Head) (c p : UInt8)
    (limit : Nat) (bs : ByteArray) (off consumed : Nat) : Option α :=
  let hasRep := match h.rep with | .none => false | _ => true
  if h.rex || h.prefix66 || h.lock || hasRep then
    none
  else if c == 0xC5 then
    match limit with
    | 0 => none
    | limit' + 1 =>
      if hoff : off < bs.size then
        let op := bs[off]
        let h' : Head :=
          { h with
            encoding := .vex
            map := 1
            r := if (p &&& 0x80) == 0 then 8 else 0
            vvvv := (((~~~p) >>> 3) &&& 0x0F).toNat
            ll := if (p &&& 0x04) != 0 then 1#2 else 0#2
            pp := fastMandatoryPrefixOfBits p
            opcode := op.toBitVec }
        k cfg h' limit' bs (off + 1) (consumed + 1)
      else none
  else if c == 0xC4 then
    let m := (p &&& 0x1F).toNat
    if !fastIsVectorMap m then none
    else
      match limit with
      | 0 | 1 => none
      | limit' + 2 =>
        if hoff1 : off + 1 < bs.size then
          let q := bs[off]'(by omega)
          let op := bs[off + 1]
          let h' : Head :=
            { fastWithPayload cfg.is64 h p q with
              encoding := .vex
              map := m
              ll := if (q &&& 0x04) != 0 then 1#2 else 0#2
              opcode := op.toBitVec }
          k cfg h' limit' bs (off + 2) (consumed + 2)
        else none
  else
    if !(cfg.hasApx || (cfg.hasAvx512f && fastIsVectorMap (p &&& 0x0F).toNat)) then none
    else
      match limit with
      | 0 | 1 => none
      | limit' + 2 =>
        if hoff1 : off + 1 < bs.size then
          let q := bs[off]'(by omega)
          let z := bs[off + 1]
          if !(cfg.hasApx || (q &&& 0x04) != 0) then none
          else
            match limit' with
            | 0 => none
            | limit'' + 1 =>
              if hoff2 : off + 2 < bs.size then
                let op := bs[off + 2]
                let base := fastWithPayload cfg.is64 h p q
                let full : Head :=
                  { base with
                    encoding := .evex
                    map := (p &&& 0x07).toNat
                    r := if cfg.is64 then base.r + (if (p &&& 0x10) == 0 then 16 else 0) else 0
                    x4 := if (q &&& 0x04) == 0 then 16 else 0
                    b := base.b + (if (p &&& 0x08) != 0 then 16 else 0)
                    v4 := if (z &&& 0x08) == 0 then 16 else 0
                    z := (z &&& 0x80) != 0
                    ll := Bits.slice z.toBitVec 5 2
                    evexB := (z &&& 0x10) != 0
                    aaa := Bits.slice z.toBitVec 0 3
                    opcode := op.toBitVec }
                k cfg (if full.map == 4 then full.asLegacy else full)
                  limit'' bs (off + 3) (consumed + 3)
              else none
        else none

@[specialize 2] def fastVectorCont {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (h : Head) (c : UInt8)
    (limit : Nat) (bs : ByteArray) (off consumed : Nat) : Option α :=
  match limit with
  | 0 => none
  | limit' + 1 =>
    if hoff : off < bs.size then
      let p := bs[off]
      if cfg.is64 || (cfg.hasVex && (p &&& 0xC0) == 0xC0) then
        fastVexOrEvexCont k cfg h c p limit' bs (off + 1) (consumed + 1)
      else if (p &&& 0xC0) == 0xC0 then
        none
      else
        k cfg { h with opcode := c.toBitVec, modrm := some p.toBitVec }
          limit' bs (off + 1) (consumed + 1)
    else none

@[specialize 2] def fastRex2Cont {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (h : Head) (limit : Nat) (bs : ByteArray) (off consumed : Nat) : Option α :=
  if h.rex then none
  else
    match limit with
    | 0 | 1 => none
    | limit' + 2 =>
      if hoff1 : off + 1 < bs.size then
        let p := bs[off]'(by omega)
        let op := bs[off + 1]
        let low := fastWithRex h p
        let full : Head :=
          { low with
            rex := true
            rex2 := true
            map := (p >>> 7).toNat
            r := low.r + (if (p &&& 0x40) != 0 then 16 else 0)
            x4 := if (p &&& 0x20) != 0 then 16 else 0
            b := low.b + (if (p &&& 0x10) != 0 then 16 else 0)
            opcode := op.toBitVec }
        if full.allowsRex2 then
          k cfg full limit' bs (off + 2) (consumed + 2)
        else none
      else none

/-- Fused direct `ByteArray` head parser in continuation-passing style.
    Uses a single O(1) `headByteClassTable` load + C `switch` jump table per byte, a shared
    `@[noinline]` `applyLegacyPrefixFast` helper (keeping the loop compact in L1 I-cache),
    zero `Parser.next` closures, and RC=1 in-place `Head` updates, then tail-calls
    `k cfg h rem bs off consumed`. -/
@[specialize 2] def fastParseHeadCont {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) :
    (limit : Nat) → Head → ByteArray → Nat → Nat → Option α
  | 0, _, _, _, _ => none
  | limit' + 1, h, bs, off, consumed =>
    if hoff : off < bs.size then
      let u := bs[off]
      let off1 := off + 1
      let c1 := consumed + 1
      let cls := headByteClassOf u
      match cls with
      | .normal => k cfg { h with opcode := u.toBitVec } limit' bs off1 c1
      | .rex =>
        if cfg.is64 then
          fastParseHeadCont k cfg limit' (fastWithRexPrefix h u) bs off1 c1
        else
          k cfg { h with opcode := u.toBitVec } limit' bs off1 c1
      | .esc0F =>
        match limit' with
        | 0 => none
        | limit'' + 1 =>
          if hoff1 : off1 < bs.size then
            let u1 := bs[off1]
            if u1 == 0x38 then
              match limit'' with
              | 0 => none
              | limit''' + 1 =>
                if hoff2 : off1 + 1 < bs.size then
                  k cfg { h with map := 2, opcode := bs[off1 + 1].toBitVec }
                    limit''' bs (off1 + 2) (c1 + 2)
                else none
            else if u1 == 0x3A then
              match limit'' with
              | 0 => none
              | limit''' + 1 =>
                if hoff2 : off1 + 1 < bs.size then
                  k cfg { h with map := 3, opcode := bs[off1 + 1].toBitVec }
                    limit''' bs (off1 + 2) (c1 + 2)
                else none
            else
              k cfg { h with map := 1, opcode := u1.toBitVec }
                limit'' bs (off1 + 1) (c1 + 1)
          else none
      | .vexC4 => fastVectorCont k cfg h 0xC4 limit' bs off1 c1
      | .vexC5 => fastVectorCont k cfg h 0xC5 limit' bs off1 c1
      | .evex62 => fastVectorCont k cfg h 0x62 limit' bs off1 c1
      | .rex2D5 =>
        if cfg.hasApx then fastRex2Cont k cfg h limit' bs off1 c1
        else k cfg { h with opcode := (0xD5 : UInt8).toBitVec } limit' bs off1 c1
      | _ =>
        fastParseHeadCont k cfg limit' (applyLegacyPrefixFast cfg.dropLegacySeg h cls) bs off1 c1
    else none

/-- Standalone direct `ByteArray` head parser returning `(Head, consumed)` without allocating
    any `Parser` trees. -/
def fastParseHeadAt (d : Dialect) (bs : ByteArray) (pos : Nat) : Option (Head × Nat) :=
  fastParseHeadCont (fun _ h _ _ _ consumed => some (h, consumed))
    (DialectConfig.ofDialect d) maxLength .empty bs pos 0

/-! ### Equivalence proofs for `fastParseHeadCont` and `fastParseHeadAt` -/

private theorem rep_ne_none_eq (r : Insn.Rep) :
    (match r with | .none => false | _ => true) = (r != .none) := by
  cases r <;> rfl

private theorem fastVexOrEvexCont_eq {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (d : Dialect) (h : Head) (c p : UInt8)
    (limit : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastVexOrEvexCont k (DialectConfig.ofDialect d) h c p limit bs off consumed =
      match fastRunParser limit (h.vexOrEvex d c.toBitVec p.toBitVec) bs off consumed with
      | none => none
      | some (h', consumed') =>
        k (DialectConfig.ofDialect d) h' (limit - (consumed' - consumed)) bs
          (off + (consumed' - consumed)) consumed' := by
  unfold fastVexOrEvexCont Head.vexOrEvex
  dsimp only
  rw [rep_ne_none_eq]
  by_cases hbad : (h.rex || h.prefix66 || h.lock || h.rep != .none) = true
  · simp only [hbad, ↓reduceIte, Bind.bind, rejectPrefix]
    cases d.cpu.hidesFma4 && c.toBitVec == 0xC4#8 && Bits.field p.toBitVec 0 5 == 3 <;>
      cases limit <;> simp [Parser.bind, fastRunParser]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hc5 : (c == 0xC5) = (c.toBitVec == 0xC5#8) := u8_beq_eq_toBitVec c 0xC5
    have hc4 : (c == 0xC4) = (c.toBitVec == 0xC4#8) := u8_beq_eq_toBitVec c 0xC4
    rw [hc5]
    by_cases h5 : (c.toBitVec == 0xC5#8) = true
    · simp only [h5, ↓reduceIte, Head.vex2, Bind.bind, Pure.pure, Parser.byte, Parser.bind]
      cases limit with
      | zero => rfl
      | succ limit' =>
        simp only [fastRunParser]
        split
        · dsimp only
          simp only [u8_inv7_eq, u8_inv3_4_eq, u8_vexLL_eq, fastMandatoryPrefixOfBits_eq]
          have h1 : limit' + 1 - (consumed + 1 - consumed) = limit' := by omega
          have h2 : off + (consumed + 1 - consumed) = off + 1 := by omega
          rw [h1, h2]
        · rfl
    · simp only [h5, Bool.false_eq_true, ↓reduceIte]
      rw [hc4]
      by_cases h4 : (c.toBitVec == 0xC4#8) = true
      · simp only [h4, ↓reduceIte, Head.vex3, u8_field05_eq, fastIsVectorMap_eq]
        cases hm : vectorMaps.contains (Bits.field p.toBitVec 0 5) with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Parser.require, Bind.bind]
          cases limit <;> simp [Parser.bind, fastRunParser]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Parser.require, Bind.bind, Pure.pure, Parser.byte, Parser.bind]
          cases limit with
          | zero => rfl
          | succ limit1 =>
            cases limit1 with
            | zero =>
              simp only [fastRunParser]
              by_cases hoff0 : off < bs.size <;> simp [hoff0]
            | succ limit' =>
              simp only [fastRunParser]
              by_cases hoff1 : off + 1 < bs.size
              · have hoff0 : off < bs.size := by omega
                have hcfg_is64 : (DialectConfig.ofDialect d).is64 = d.is64Bit := rfl
                simp only [hoff1, hoff0, ↓reduceDIte, hcfg_is64, fastWithPayload_eq, u8_vexLL_eq]
                have hlim : limit' + 2 - (consumed + 1 + 1 - consumed) = limit' := by omega
                have hoff_eq : off + (consumed + 1 + 1 - consumed) = off + 2 := by omega
                have hcon : consumed + 1 + 1 = consumed + 2 := by omega
                rw [hlim, hoff_eq, hcon]
              · simp only [hoff1, ↓reduceDIte]
                by_cases hoff0 : off < bs.size
                · simp [hoff0]
                · simp [hoff0]
      · simp only [h4, Bool.false_eq_true, ↓reduceIte, Head.evex, u8_field04_eq, fastIsVectorMap_eq]
        have hcfg_apx : (DialectConfig.ofDialect d).hasApx = d.apx := rfl
        have hcfg_avx : (DialectConfig.ofDialect d).hasAvx512f = d.cpu.has .avx512f := rfl
        have hcfg_is64 : (DialectConfig.ofDialect d).is64 = d.is64Bit := rfl
        rw [hcfg_apx, hcfg_avx]
        cases hok : (d.apx || (d.cpu.has .avx512f && vectorMaps.contains (Bits.field p.toBitVec 0 4))) with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Parser.require, Bind.bind]
          cases limit <;> simp [Parser.bind, fastRunParser]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Parser.require, Bind.bind, Pure.pure, Parser.byte, Parser.bind]
          cases limit with
          | zero => rfl
          | succ limit1 =>
            cases limit1 with
            | zero =>
              simp only [fastRunParser]
              by_cases hoff0 : off < bs.size <;> simp [hoff0]
            | succ limit' =>
              simp only [fastRunParser]
              by_cases hoff1 : off + 1 < bs.size
              · have hoff0 : off < bs.size := by omega
                simp only [hoff1, hoff0, ↓reduceDIte, u8_bit2_eq]
                cases hq : (d.apx || Bits.bit bs[off].toBitVec 2) with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  cases limit' <;> simp [Parser.bind, fastRunParser]
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Parser.bind]
                  cases limit' with
                  | zero => rfl
                  | succ limit'' =>
                    simp only [fastRunParser]
                    by_cases hoff2 : off + 2 < bs.size
                    · simp only [hoff2, ↓reduceDIte, hcfg_is64, fastWithPayload_eq,
                        u8_field03_eq, u8_inv4_16_eq, u8_inv2_16_eq, u8_field31_16_eq,
                        u8_inv3_16_eq, u8_bit7_eq, u8_bit4_eq]
                      have hlim : limit'' + 1 + 2 - (consumed + 1 + 1 + 1 - consumed) = limit'' := by omega
                      have hoff_eq : off + (consumed + 1 + 1 + 1 - consumed) = off + 3 := by omega
                      have hcon : consumed + 1 + 1 + 1 = consumed + 3 := by omega
                      rw [hlim, hoff_eq, hcon]
                    · simp [hoff2]
              · simp only [hoff1, ↓reduceDIte]
                by_cases hoff0 : off < bs.size
                · simp [hoff0]
                · simp [hoff0]

private theorem fastVectorCont_eq {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (d : Dialect) (h : Head) (c : UInt8)
    (limit : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastVectorCont k (DialectConfig.ofDialect d) h c limit bs off consumed =
      match fastRunParser limit (h.vector d c.toBitVec) bs off consumed with
      | none => none
      | some (h', consumed') =>
        k (DialectConfig.ofDialect d) h' (limit - (consumed' - consumed)) bs
          (off + (consumed' - consumed)) consumed' := by
  unfold fastVectorCont Head.vector
  simp only [Bind.bind, Pure.pure, Parser.byte, Parser.bind]
  cases limit with
  | zero => rfl
  | succ limit' =>
    simp only [fastRunParser]
    split
    · have hcfg_is64 : (DialectConfig.ofDialect d).is64 = d.is64Bit := rfl
      have hcfg_vex : (DialectConfig.ofDialect d).hasVex = d.mode.hasVex := rfl
      rw [hcfg_is64, hcfg_vex, u8_mod3_eq]
      by_cases hcond : (d.is64Bit || (d.mode.hasVex && modOf bs[off].toBitVec == 3)) = true
      · simp only [hcond, ↓reduceIte]
        rw [fastVexOrEvexCont_eq]
        cases hres : fastRunParser limit' (h.vexOrEvex d c.toBitVec bs[off].toBitVec) bs (off + 1) (consumed + 1) with
        | none => rfl
        | some hc =>
          rcases hc with ⟨h', consumed'⟩
          dsimp only
          have hle := fastRunParser_consumed_le hres
          have h1 : limit' - (consumed' - (consumed + 1)) =
              limit' + 1 - (consumed' - consumed) := by omega
          have h2 : off + 1 + (consumed' - (consumed + 1)) =
              off + (consumed' - consumed) := by omega
          rw [h1, h2]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        by_cases hmod : (modOf bs[off].toBitVec == 3) = true
        · simp only [hmod, ↓reduceIte]
          cases limit' <;> simp [fastRunParser]
        · simp only [hmod, Bool.false_eq_true, ↓reduceIte, fastRunParser]
          have h1 : limit' + 1 - (consumed + 1 - consumed) = limit' := by omega
          have h2 : off + (consumed + 1 - consumed) = off + 1 := by omega
          rw [h1, h2]
    · rfl

private theorem fastRex2Cont_eq {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (h : Head) (limit : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRex2Cont k cfg h limit bs off consumed =
      match fastRunParser limit h.rex2From bs off consumed with
      | none => none
      | some (h', consumed') =>
        k cfg h' (limit - (consumed' - consumed)) bs (off + (consumed' - consumed)) consumed' := by
  unfold fastRex2Cont Head.rex2From
  cases hrex : h.rex with
  | true =>
    simp only [↓reduceIte, Bool.not_true, Parser.require, Bind.bind]
    cases limit <;> simp [Parser.bind, fastRunParser]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Parser.require, Bind.bind, Pure.pure, Parser.byte, Parser.bind]
    cases limit with
    | zero => rfl
    | succ limit1 =>
      cases limit1 with
      | zero =>
        simp only [fastRunParser]
        by_cases hoff0 : off < bs.size <;> simp [hoff0]
      | succ limit' =>
        simp only [fastRunParser]
        by_cases hoff1 : off + 1 < bs.size
        · have hoff0 : off < bs.size := by omega
          simp only [hoff1, hoff0, ↓reduceDIte, fastWithRex_eq, u8_field71_eq,
            u8_field61_16_eq, u8_field51_16_eq, u8_field41_16_eq]
          split
          · simp only [Parser.bind, fastRunParser]
            have hlim : limit' + 2 - (consumed + 1 + 1 - consumed) = limit' := by omega
            have hoff_eq : off + (consumed + 1 + 1 - consumed) = off + 2 := by omega
            have hcon : consumed + 1 + 1 = consumed + 2 := by omega
            rw [hlim, hoff_eq, hcon]
          · cases limit' <;> simp [Parser.bind, fastRunParser]
        · simp only [hoff1, ↓reduceDIte]
          by_cases hoff0 : off < bs.size
          · simp [hoff0]
          · simp [hoff0]

private theorem fastEscapeCont_eq {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (h : Head) (limit : Nat) (bs : ByteArray) (off consumed : Nat) :
    (match limit with
     | 0 => none
     | limit' + 1 =>
       if hoff : off < bs.size then
         let u1 := bs[off]
         if u1 == 0x38 then
           match limit' with
           | 0 => none
           | limit'' + 1 =>
             if hoff2 : off + 1 < bs.size then
               k cfg { h with map := 2, opcode := bs[off + 1].toBitVec }
                 limit'' bs (off + 2) (consumed + 2)
             else none
         else if u1 == 0x3A then
           match limit' with
           | 0 => none
           | limit'' + 1 =>
             if hoff2 : off + 1 < bs.size then
               k cfg { h with map := 3, opcode := bs[off + 1].toBitVec }
                 limit'' bs (off + 2) (consumed + 2)
             else none
         else
           k cfg { h with map := 1, opcode := u1.toBitVec } limit' bs (off + 1) (consumed + 1)
       else none) =
      match fastRunParser limit h.escape bs off consumed with
      | none => none
      | some (h', consumed') =>
        k cfg h' (limit - (consumed' - consumed)) bs (off + (consumed' - consumed)) consumed' := by
  unfold Head.escape
  simp only [Bind.bind, Pure.pure, Parser.byte, Parser.bind]
  cases limit with
  | zero => rfl
  | succ limit' =>
    simp only [fastRunParser]
    split
    · have h56 : (0x38 : UInt8).toBitVec = 0x38#8 := rfl
      have h58 : (0x3A : UInt8).toBitVec = 0x3A#8 := rfl
      rw [u8_beq_eq_toBitVec _ 0x38, u8_beq_eq_toBitVec _ 0x3A, h56, h58]
      by_cases h38 : (bs[off].toBitVec == 0x38#8) = true
      · simp only [h38, ↓reduceIte]
        cases limit' with
        | zero => rfl
        | succ limit'' =>
          simp only [fastRunParser]
          split
          · dsimp only
            have hlim : limit'' + 1 + 1 - (consumed + 1 + 1 - consumed) = limit'' := by omega
            have hoff_eq : off + (consumed + 1 + 1 - consumed) = off + 2 := by omega
            have hcon : consumed + 1 + 1 = consumed + 2 := by omega
            rw [hlim, hoff_eq, hcon]
          · rfl
      · simp only [h38, Bool.false_eq_true, ↓reduceIte]
        by_cases h3A : (bs[off].toBitVec == 0x3A#8) = true
        · simp only [h3A, ↓reduceIte]
          cases limit' with
          | zero => rfl
          | succ limit'' =>
            simp only [fastRunParser]
            split
            · dsimp only
              have hlim : limit'' + 1 + 1 - (consumed + 1 + 1 - consumed) = limit'' := by omega
              have hoff_eq : off + (consumed + 1 + 1 - consumed) = off + 2 := by omega
              have hcon : consumed + 1 + 1 = consumed + 2 := by omega
              rw [hlim, hoff_eq, hcon]
            · rfl
        · simp only [h3A, Bool.false_eq_true, ↓reduceIte, fastRunParser]
          have hlim : limit' + 1 - (consumed + 1 - consumed) = limit' := by omega
          have hoff_eq : off + (consumed + 1 - consumed) = off + 1 := by omega
          rw [hlim, hoff_eq]
    · rfl

private theorem fastParseHeadCont_step_prefix {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (d : Dialect) (limit' : Nat) (h' : Head)
    (bs : ByteArray) (off consumed : Nat)
    (ih : ∀ h off consumed,
      fastParseHeadCont k (DialectConfig.ofDialect d) limit' h bs off consumed =
        match fastRunParser limit' (Head.parse d limit' h) bs off consumed with
        | none => none
        | some (h'', consumed') =>
          k (DialectConfig.ofDialect d) h'' (limit' - (consumed' - consumed)) bs
            (off + (consumed' - consumed)) consumed') :
    fastParseHeadCont k (DialectConfig.ofDialect d) limit' h' bs (off + 1) (consumed + 1) =
      match fastRunParser limit' (Head.parse d limit' h') bs (off + 1) (consumed + 1) with
      | none => none
      | some (h'', consumed') =>
        k (DialectConfig.ofDialect d) h'' (limit' + 1 - (consumed' - consumed)) bs
          (off + (consumed' - consumed)) consumed' := by
  rw [ih h' (off + 1) (consumed + 1)]
  cases hres : fastRunParser limit' (Head.parse d limit' h') bs (off + 1) (consumed + 1) with
  | none => rfl
  | some hc =>
    rcases hc with ⟨h'', consumed'⟩
    dsimp only
    have hle := fastRunParser_consumed_le hres
    have h1 : limit' - (consumed' - (consumed + 1)) = limit' + 1 - (consumed' - consumed) := by omega
    have h2 : off + 1 + (consumed' - (consumed + 1)) = off + (consumed' - consumed) := by omega
    rw [h1, h2]

private theorem fastParseHeadCont_step_opcode {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (p : Parser Head) (limit' : Nat) (bs : ByteArray) (off consumed : Nat)
    (step : Option α)
    (hstep : step =
      match fastRunParser limit' p bs (off + 1) (consumed + 1) with
      | none => none
      | some (h'', consumed') =>
        k cfg h'' (limit' - (consumed' - (consumed + 1))) bs
          (off + 1 + (consumed' - (consumed + 1))) consumed') :
    step =
      match fastRunParser limit' p bs (off + 1) (consumed + 1) with
      | none => none
      | some (h'', consumed') =>
        k cfg h'' (limit' + 1 - (consumed' - consumed)) bs
          (off + (consumed' - consumed)) consumed' := by
  rw [hstep]
  cases hres : fastRunParser limit' p bs (off + 1) (consumed + 1) with
  | none => rfl
  | some hc =>
    rcases hc with ⟨h'', consumed'⟩
    dsimp only
    have hle := fastRunParser_consumed_le hres
    have h1 : limit' - (consumed' - (consumed + 1)) = limit' + 1 - (consumed' - consumed) := by omega
    have h2 : off + 1 + (consumed' - (consumed + 1)) = off + (consumed' - consumed) := by omega
    rw [h1, h2]

theorem fastParseHeadCont_eq {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (d : Dialect) (limit : Nat) (h : Head)
    (bs : ByteArray) (off consumed : Nat) :
    fastParseHeadCont k (DialectConfig.ofDialect d) limit h bs off consumed =
      match fastRunParser limit (Head.parse d limit h) bs off consumed with
      | none => none
      | some (h', consumed') =>
        k (DialectConfig.ofDialect d) h' (limit - (consumed' - consumed)) bs
          (off + (consumed' - consumed)) consumed' := by
  induction limit generalizing h off consumed with
  | zero => rfl
  | succ limit' ih =>
    dsimp only [fastParseHeadCont, Head.parse]
    simp only [Bind.bind, Parser.byte, Parser.bind, fastRunParser]
    split
    · rename_i hoff
      generalize hu : bs[off] = u
      rw [headByteClassOf_eq u, head_withPrefix_via_class d h u]
      have hcfg_is64 : (DialectConfig.ofDialect d).is64 = d.is64Bit := rfl
      have hcfg_drop : (DialectConfig.ofDialect d).dropLegacySeg = (d.is64Bit && !d.allSegments) := rfl
      have hcfg_apx : (DialectConfig.ofDialect d).hasApx = d.apx := rfl
      cases hcls : classifyHeadByte u with
      | normal =>
        have hns := (headClass_special_val u).2.2.2.2.2 (Or.inl hcls)
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, Head.opcodeFrom,
          hns.1, hns.2.1, hns.2.2.1, hns.2.2.2.1, hns.2.2.2.2,
          Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Pure.pure, fastRunParser]
        have h1 : limit' + 1 - (consumed + 1 - consumed) = limit' := by omega
        have h2 : off + (consumed + 1 - consumed) = off + 1 := by omega
        rw [h1, h2]
      | rex =>
        rw [hcfg_is64]
        cases h64 : d.is64Bit with
        | true =>
          simp only [↓reduceIte]
          exact fastParseHeadCont_step_prefix k d limit' (fastWithRexPrefix h u) bs off consumed ih
        | false =>
          have hns := (headClass_special_val u).2.2.2.2.2 (Or.inr hcls)
          simp only [Bool.false_eq_true, ↓reduceIte, Head.opcodeFrom,
            hns.1, hns.2.1, hns.2.2.1, hns.2.2.2.1, hns.2.2.2.2,
            Bool.false_or, Bool.false_and, Pure.pure, fastRunParser]
          have h1 : limit' + 1 - (consumed + 1 - consumed) = limit' := by omega
          have h2 : off + (consumed + 1 - consumed) = off + 1 := by omega
          rw [h1, h2]
      | esc0F =>
        have hu0F : u = 0x0F := (headClass_special_val u).1 hcls
        subst hu0F
        have h0F_eval : ((0x0F : UInt8).toBitVec == 0xC4#8) = false ∧
            ((0x0F : UInt8).toBitVec == 0xC5#8) = false ∧
            ((0x0F : UInt8).toBitVec == 0x62#8) = false ∧
            ((0x0F : UInt8).toBitVec == 0xD5#8) = false ∧
            ((0x0F : UInt8).toBitVec == 0x0F#8) = true := by decide
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, Head.opcodeFrom,
          h0F_eval, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact fastParseHeadCont_step_opcode k (DialectConfig.ofDialect d) h.escape limit' bs off consumed _
          (fastEscapeCont_eq k (DialectConfig.ofDialect d) h limit' bs (off + 1) (consumed + 1))
      | p66 =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | pF3 =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | pF2 =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | lock =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | p67 =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | fs =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | gs =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | es =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast, hcfg_drop]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | cs =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast, hcfg_drop]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | ss =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast, hcfg_drop]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | ds =>
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, applyLegacyPrefixFast, hcfg_drop]
        exact fastParseHeadCont_step_prefix k d limit' _ bs off consumed ih
      | vexC4 =>
        have huC4 : u = 0xC4 := (headClass_special_val u).2.1 hcls
        subst huC4
        have hC4_eval : ((0xC4 : UInt8).toBitVec == 0xC4#8) = true := by decide
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, Head.opcodeFrom,
          hC4_eval, Bool.true_or, ↓reduceIte]
        exact fastParseHeadCont_step_opcode k (DialectConfig.ofDialect d)
          (h.vector d (0xC4 : UInt8).toBitVec) limit' bs off consumed _
          (fastVectorCont_eq k d h 0xC4 limit' bs (off + 1) (consumed + 1))
      | vexC5 =>
        have huC5 : u = 0xC5 := (headClass_special_val u).2.2.1 hcls
        subst huC5
        have hC5_eval : ((0xC5 : UInt8).toBitVec == 0xC4#8) = false ∧
            ((0xC5 : UInt8).toBitVec == 0xC5#8) = true := by decide
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, Head.opcodeFrom,
          hC5_eval, Bool.false_or, Bool.true_or, ↓reduceIte]
        exact fastParseHeadCont_step_opcode k (DialectConfig.ofDialect d)
          (h.vector d (0xC5 : UInt8).toBitVec) limit' bs off consumed _
          (fastVectorCont_eq k d h 0xC5 limit' bs (off + 1) (consumed + 1))
      | evex62 =>
        have hu62 : u = 0x62 := (headClass_special_val u).2.2.2.1 hcls
        subst hu62
        have h62_eval : ((0x62 : UInt8).toBitVec == 0xC4#8) = false ∧
            ((0x62 : UInt8).toBitVec == 0xC5#8) = false ∧
            ((0x62 : UInt8).toBitVec == 0x62#8) = true := by decide
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, Head.opcodeFrom,
          h62_eval, Bool.false_or, ↓reduceIte]
        exact fastParseHeadCont_step_opcode k (DialectConfig.ofDialect d)
          (h.vector d (0x62 : UInt8).toBitVec) limit' bs off consumed _
          (fastVectorCont_eq k d h 0x62 limit' bs (off + 1) (consumed + 1))
      | rex2D5 =>
        have huD5 : u = 0xD5 := (headClass_special_val u).2.2.2.2.1 hcls
        subst huD5
        have hD5_eval : ((0xD5 : UInt8).toBitVec == 0xC4#8) = false ∧
            ((0xD5 : UInt8).toBitVec == 0xC5#8) = false ∧
            ((0xD5 : UInt8).toBitVec == 0x62#8) = false ∧
            ((0xD5 : UInt8).toBitVec == 0xD5#8) = true ∧
            ((0xD5 : UInt8).toBitVec == 0x0F#8) = false := by decide
        simp only [headClassToLegacyKind, applyLegacyPrefixKind, Head.opcodeFrom, hcfg_apx,
          hD5_eval, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases hapx : d.apx with
        | true =>
          simp only [↓reduceIte]
          exact fastParseHeadCont_step_opcode k (DialectConfig.ofDialect d) h.rex2From limit' bs off consumed _
            (fastRex2Cont_eq k (DialectConfig.ofDialect d) h limit' bs (off + 1) (consumed + 1))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, fastRunParser]
          have h1 : limit' + 1 - (consumed + 1 - consumed) = limit' := by omega
          have h2 : off + (consumed + 1 - consumed) = off + 1 := by omega
          rw [h1, h2]
    · rfl

theorem fastParseHeadAt_eq (d : Dialect) (bs : ByteArray) (pos : Nat) :
    fastParseHeadAt d bs pos =
      fastRunParser maxLength
        (unlessOmitted d.cpu.hasLaterAvx10 (Head.parse d maxLength .empty))
        bs pos 0 := by
  unfold fastParseHeadAt
  rw [fastRunParser_unlessOmitted, fastParseHeadCont_eq]
  cases fastRunParser maxLength (Head.parse d maxLength .empty) bs pos 0 <;> rfl

/-! ## Section 4: Fast `decodeLenient`, `afterHead`, Cold Helpers & Fused Top-Level Decoders -/

private theorem pp_is_p66_eq (p : MandatoryPrefix) :
    (match p with | .p66 => true | _ => false) = (p == .p66) := by
  cases p <;> rfl

private theorem opcodeKey_eq_iff (h : Head) (hi lo : Nat) (hlo : lo < 256) :
    (h.opcodeKey == 256 * hi + lo) =
      (h.opcode.toNat == lo && [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map == hi) := by
  unfold Head.opcodeKey
  have hop : h.opcode.toNat < 256 := h.opcode.isLt
  cases heq : (256 * [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map + h.opcode.toNat == 256 * hi + lo)
  · simp only [beq_eq_false_iff_ne] at heq
    symm
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases h1 : h.opcode.toNat = lo
    · by_cases h2 : [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map = hi
      · exact absurd (by omega) heq
      · exact Or.inr h2
    · exact Or.inl h1
  · simp only [beq_iff_eq] at heq
    symm
    simp only [Bool.and_eq_true, beq_iff_eq]
    omega

private theorem map_getD_eq_15 (m : Nat) :
    ([0, 0x0F, 0x0F38, 0x0F3A].getD m m == 0x0F) = (m == 1 || m == 15) := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | m + 4 =>
    simp [List.getD]

private theorem opcode_toNat_eq_iff (op : Byte) (n : Nat) (hn : n < 256) :
    (op.toNat == n) = (op == BitVec.ofNat 8 n) := by
  cases h_eq : (op == BitVec.ofNat 8 n)
  · simp only [beq_eq_false_iff_ne] at h_eq ⊢
    intro hnat
    apply h_eq
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    exact hnat
  · simp only [beq_iff_eq] at h_eq ⊢
    rw [h_eq]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem opcodeKey_eq_0F01 (h : Head) :
    (h.opcodeKey == 0x0F01) = (h.opcode.toNat == 1 && (h.map == 1 || h.map == 15)) := by
  have h1 := opcodeKey_eq_iff h 0x0F 0x01 (by decide)
  change (h.opcodeKey == 256 * 0x0F + 0x01) = _
  rw [h1, map_getD_eq_15]

private theorem opcodeKey_eq_0FAE (h : Head) :
    (h.opcodeKey == 0x0FAE) = (h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) := by
  have h1 := opcodeKey_eq_iff h 0x0F 0xAE (by decide)
  change (h.opcodeKey == 256 * 0x0F + 0xAE) = _
  rw [h1, map_getD_eq_15]

private theorem onSomeAmd_eq_invalid (s : DecodeState)
    (hIntel : s.dialect.cpu.hasQuirk .amdEncodings = false) :
    onSomeAmd s = .invalid := by
  simp [onSomeAmd, DecodeM.amd, DecodeM.dialect, DecodeM.state, DecodeM.require,
    DecodeM.invalid, DecodeM.parse, Bind.bind, Pure.pure, Parser.bind, hIntel]

private theorem onSomeIntel_eq_invalid (s : DecodeState)
    (hSkip : (s.dialect.cpu.has .clwb && s.head.pp == .p66 &&
      s.head.opcode.toNat == 0xAE && (s.head.map == 1 || s.head.map == 15)) = false) :
    onSomeIntel s = .invalid := by
  unfold onSomeIntel
  simp only [Bind.bind, Pure.pure, DecodeM.head, DecodeM.state, DecodeM.require,
    DecodeM.invalid, Parser.bind]
  cases hkey : (s.head.opcodeKey == 0x0FAE && s.head.pp == .p66) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, DecodeM.parse, Parser.bind]
  | true =>
    simp only [↓reduceIte]
    rw [opcodeKey_eq_0FAE] at hkey
    have hclwb : s.dialect.cpu.has .clwb = false := by
      cases hc : s.dialect.cpu.has .clwb with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true] at hkey
        rcases hkey with ⟨⟨h1, h2⟩, h3⟩
        simp [hc, h1, h2, h3] at hSkip
    simp only [allHold, When.holds, DecodeM.amd, DecodeM.dialect, DecodeM.state,
      DecodeM.has, Bind.bind, Pure.pure, Parser.bind]
    cases s.dialect.cpu.hasQuirk .amdEncodings <;> simp [hclwb, DecodeM.parse, Parser.bind]

private theorem amdChoice_orLenient_intel (s : DecodeState)
    (hIntel : s.dialect.cpu.hasQuirk .amdEncodings = false) :
    ((amdChoice s).bind fun x => Parser.orLenient x.1 (byLine x.2) (onSomeAmd x.2)) =
      if s.head.opcode.toNat == 1 && !s.head.evexB && (s.head.map == 1 || s.head.map == 15) then
        (DecodeM.modrm s).bind fun x => byLine x.2
      else
        byLine s := by
  unfold amdChoice
  simp only [Bind.bind, Pure.pure, DecodeM.head, DecodeM.state, Parser.bind, opcodeKey_eq_0F01]
  cases hevex : s.head.evexB with
  | true =>
    simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      Parser.bind]
    rw [onSomeAmd_eq_invalid s hIntel, parser_orLenient_invalid]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
    cases hop : (s.head.opcode.toNat == 1 && (s.head.map == 1 || s.head.map == 15)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Parser.bind]
      rw [onSomeAmd_eq_invalid s hIntel, parser_orLenient_invalid]
    | true =>
      simp only [↓reduceIte, DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.parse,
        DecodeM.changeHead, DecodeM.change, Bind.bind, Pure.pure, Parser.byte, Parser.bind]
      cases s.head.modrm with
      | some m =>
        simp only [Parser.bind]
        rw [onSomeAmd_eq_invalid s hIntel, parser_orLenient_invalid]
      | none =>
        simp only [Parser.bind]
        congr 1
        funext b
        rw [onSomeAmd_eq_invalid { s with head := { s.head with modrm := some b } } hIntel,
          parser_orLenient_invalid]

/-- Fast `decodeLenient` parameterized by `byLineFn` and `isLongScalarFn`.
    Skips `checkHighRegister`, `amdChoice` (except the rare `0x0F01` ModRM cache),
    `onSomeAmd`, `onSomeIntel` (unless `clwb` + `0F AE` + `p66`), and `orLenient` on Intel
    64-bit dialects, while falling back to upstream `decodeLenient` for all other dialects. -/
def fastDecodeLenient (byLineFn : DecodeM Instr) (isLongScalarFn : Head → Bool) : DecodeM Instr :=
  fun s =>
    if s.dialect.is64Bit && !s.dialect.cpu.hasQuirk .amdEncodings then
      let checked : Parser (Instr × DecodeState) :=
        if s.head.opcode.toNat == 1 && !s.head.evexB && (s.head.map == 1 || s.head.map == 15) then
          (DecodeM.modrm s).bind fun x => byLineFn x.2
        else
          byLineFn s
      let isP66 := match s.head.pp with | .p66 => true | _ => false
      let withIntel :=
        if s.dialect.cpu.has .clwb && isP66 &&
           s.head.opcode.toNat == 0xAE && (s.head.map == 1 || s.head.map == 15) then
          checked.orLenient .clwbUnderVex (onSomeIntel s)
        else
          checked
      withIntel.bind fun x =>
        (DecodeM.reservedIf .scalarVexLength (isLongScalarFn x.2.head) x.2).bind
          fun y => .ret (x.1, y.2)
    else
      decodeLenient s

theorem fastDecodeLenient_eq (byLineFn : DecodeM Instr) (isLongScalarFn : Head → Bool)
    (hByLine : byLineFn = byLine)
    (hLong : ∀ h, isLongScalarFn h = h.isLongScalar) :
    fastDecodeLenient byLineFn isLongScalarFn = decodeLenient := by
  funext s
  unfold fastDecodeLenient
  dsimp only
  rw [pp_is_p66_eq]
  by_cases hi64 : (s.dialect.is64Bit && !s.dialect.cpu.hasQuirk .amdEncodings) = true
  · simp only [hi64, ↓reduceIte, hByLine]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi64
    rcases hi64 with ⟨h64, hIntel⟩
    unfold decodeLenient
    simp only [Bind.bind, Pure.pure, DecodeM.orLenient, DecodeM.head, DecodeM.state,
      checkHighRegister, DecodeM.in64BitMode, DecodeM.dialect, h64, Bool.true_or, ↓reduceIte,
      Parser.bind, amdChoice_orLenient_intel s hIntel]
    have hLongFn : (fun x : Instr × DecodeState =>
        (DecodeM.reservedIf .scalarVexLength (isLongScalarFn x.2.head) x.2).bind
          fun y => .ret (x.1, y.2)) =
      (fun x : Instr × DecodeState =>
        (DecodeM.reservedIf .scalarVexLength x.2.head.isLongScalar x.2).bind
          fun y => .ret (x.1, y.2)) := by
      funext x; rw [hLong]
    rw [hLongFn]
    cases hclwb : (s.dialect.cpu.has .clwb && s.head.pp == .p66 &&
        s.head.opcode.toNat == 0xAE && (s.head.map == 1 || s.head.map == 15)) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [onSomeIntel_eq_invalid s hclwb, parser_orLenient_invalid]
  · simp [hi64]

/-- Parser-level fast `afterHead` parameterized by the fast table/head predicates. -/
def fastAfterHead (byLineFn : DecodeM Instr) (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool) (isLongScalarFn : Head → Bool)
    (mayBeOmittedFn : Head → CpuModel → Bool)
    (d : Dialect) (h : Head) : Parser Instr :=
  if isUdFn h then
    .reserved .udSkipsOperand
      ((DecodeM.skipOperand ⟨d, h, .unscaled, none, []⟩).bind fun _ => .ret (.move .ud2))
  else
    (unlessOmitted (mayBeOmittedFn h d.cpu)
      (fastDecodeLenient byLineFn isLongScalarFn ⟨d, h, .unscaled, none, setFieldsFn h⟩)).bind
      fun x => .ret x.1

theorem fastAfterHead_eq (byLineFn : DecodeM Instr) (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool) (isLongScalarFn : Head → Bool)
    (mayBeOmittedFn : Head → CpuModel → Bool)
    (hByLine : byLineFn = byLine)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (hOmitted : ∀ h c, mayBeOmittedFn h c = h.mayBeOmitted c)
    (d : Dialect) (h : Head) :
    fastAfterHead byLineFn setFieldsFn isUdFn isLongScalarFn mayBeOmittedFn d h =
      afterHead d h := by
  unfold fastAfterHead afterHead
  rw [hIsUd, hOmitted, hSetFields, fastDecodeLenient_eq byLineFn isLongScalarFn hByLine hIsLong]

/-! ### Cold `@[noinline]` helpers for `fastAfterHeadAt` / `fastAfterHeadAtRaw`
    Keeping these out-of-line prevents Lean's compiler from eagerly unpacking all 25 `Head`
    fields or allocating shared condition closures on the hot path. -/

@[noinline] def fastAfterHeadColdGeneral (d : Dialect) (h : Head) (rem : Nat)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  fastRunParser rem (afterHead d h) bs off consumed

@[noinline, specialize 1 2 3] def fastAfterHeadCold0F01
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isLongScalarFn : Head → Bool)
    (cfg : DialectConfig) (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    Option (Instr × Nat) :=
  let sf := setFieldsFn h
  if !h.evexB && (h.map == 1 || h.map == 15) then
    match h.modrm with
    | some _ =>
      fastRunParserDecodeM isLongScalarFn rem
        (byLineFn ⟨cfg.dialect, h, .unscaled, none, sf⟩) bs off consumed
    | none =>
      match rem with
      | 0 => none
      | rem' + 1 =>
        if hoff : off < bs.size then
          let h' := { h with modrm := some bs[off].toBitVec }
          fastRunParserDecodeM isLongScalarFn rem'
            (byLineFn ⟨cfg.dialect, h', .unscaled, none, sf⟩) bs (off + 1) (consumed + 1)
        else none
  else
    fastRunParserDecodeM isLongScalarFn rem
      (byLineFn ⟨cfg.dialect, h, .unscaled, none, sf⟩) bs off consumed

@[noinline, specialize 1 2 3] def fastAfterHeadColdClwb
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isLongScalarFn : Head → Bool)
    (cfg : DialectConfig) (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    Option (Instr × Nat) :=
  let isP66 := match h.pp with | .p66 => true | _ => false
  if isP66 && h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15) then
    fastRunParser rem (afterHead cfg.dialect h) bs off consumed
  else if h.opcode.toNat == 1 then
    fastAfterHeadCold0F01 byLineFn setFieldsFn isLongScalarFn cfg h rem bs off consumed
  else
    let sf := setFieldsFn h
    fastRunParserDecodeM isLongScalarFn rem
      (byLineFn ⟨cfg.dialect, h, .unscaled, none, sf⟩) bs off consumed

@[noinline, specialize 1 2 3] def fastAfterHeadCold0F01Raw
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isLongScalarFn : Head → Bool)
    (cfg : DialectConfig) (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    Option (Instr × Nat) :=
  let sf := setFieldsFn h
  if !h.evexB && (h.map == 1 || h.map == 15) then
    match h.modrm with
    | some _ =>
      fastRunParserDecodeMUsed isLongScalarFn rem
        (byLineRawFn ⟨cfg.dialect, h, .unscaled, none, sf⟩) bs off consumed
    | none =>
      match rem with
      | 0 => none
      | rem' + 1 =>
        if hoff : off < bs.size then
          let h' := { h with modrm := some bs[off].toBitVec }
          fastRunParserDecodeMUsed isLongScalarFn rem'
            (byLineRawFn ⟨cfg.dialect, h', .unscaled, none, sf⟩) bs (off + 1) (consumed + 1)
        else none
  else
    fastRunParserDecodeMUsed isLongScalarFn rem
      (byLineRawFn ⟨cfg.dialect, h, .unscaled, none, sf⟩) bs off consumed

@[noinline, specialize 1 2 3] def fastAfterHeadColdClwbRaw
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isLongScalarFn : Head → Bool)
    (cfg : DialectConfig) (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    Option (Instr × Nat) :=
  let isP66 := match h.pp with | .p66 => true | _ => false
  if isP66 && h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15) then
    fastRunParser rem (afterHead cfg.dialect h) bs off consumed
  else if h.opcode.toNat == 1 then
    fastAfterHeadCold0F01Raw byLineRawFn setFieldsFn isLongScalarFn cfg h rem bs off consumed
  else
    let sf := setFieldsFn h
    fastRunParserDecodeMUsed isLongScalarFn rem
      (byLineRawFn ⟨cfg.dialect, h, .unscaled, none, sf⟩) bs off consumed

/-- Hot-path fused post-head executor directly over `(bs, off, rem, consumed)`.
    All cold paths (`!isIntel64`, `hasClwb`, `opcode == 0x01`) are isolated in `@[noinline]`
    helpers so the hot path performs zero `Head` field unpacking and zero closure allocation. -/
@[inline] def fastAfterHeadAt
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (cfg : DialectConfig)
    (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    Option (Instr × Nat) :=
  if isUdFn h then
    none
  else if !cfg.isIntel64 then
    fastAfterHeadColdGeneral cfg.dialect h rem bs off consumed
  else if cfg.hasClwb then
    fastAfterHeadColdClwb byLineFn setFieldsFn isLongScalarFn cfg h rem bs off consumed
  else if h.opcode.toNat == 1 then
    fastAfterHeadCold0F01 byLineFn setFieldsFn isLongScalarFn cfg h rem bs off consumed
  else
    let sf := setFieldsFn h
    fastRunParserDecodeM isLongScalarFn rem
      (byLineFn ⟨cfg.dialect, h, .unscaled, none, sf⟩) bs off consumed

/-- Raw variant of `fastAfterHeadAt` that fuses `allUsed` into `fastRunParserDecodeMUsed`,
    allowing `byLineRawFn` to skip `finishAllUsed` `.next` wrapper closures per operand byte. -/
@[inline] def fastAfterHeadAtRaw
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (cfg : DialectConfig)
    (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    Option (Instr × Nat) :=
  if isUdFn h then
    none
  else if !cfg.isIntel64 then
    fastAfterHeadColdGeneral cfg.dialect h rem bs off consumed
  else if cfg.hasClwb then
    fastAfterHeadColdClwbRaw byLineRawFn setFieldsFn isLongScalarFn cfg h rem bs off consumed
  else if h.opcode.toNat == 1 then
    fastAfterHeadCold0F01Raw byLineRawFn setFieldsFn isLongScalarFn cfg h rem bs off consumed
  else
    let sf := setFieldsFn h
    fastRunParserDecodeMUsed isLongScalarFn rem
      (byLineRawFn ⟨cfg.dialect, h, .unscaled, none, sf⟩) bs off consumed

/-! ### Equivalence proofs for `fastAfterHeadAt` and `fastAfterHeadAtRaw` -/

private theorem afterHead_intel64_nonClwb_eq
    (isLongScalarFn : Head → Bool) (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (d : Dialect) (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (hud : h.isUdWithOperand = false)
    (hi64 : (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) = true)
    (hNoClwb : (d.cpu.has .clwb && h.pp == .p66 &&
      h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) = false) :
    fastRunParser rem (afterHead d h) bs off consumed =
      if h.opcode.toNat == 1 && !h.evexB && (h.map == 1 || h.map == 15) then
        match h.modrm with
        | some _ =>
          fastRunParserDecodeM isLongScalarFn rem
            (byLine ⟨d, h, .unscaled, none, h.setFields⟩) bs off consumed
        | none =>
          match rem with
          | 0 => none
          | rem' + 1 =>
            if hoff : off < bs.size then
              fastRunParserDecodeM isLongScalarFn rem'
                (byLine ⟨d, { h with modrm := some bs[off].toBitVec }, .unscaled, none, h.setFields⟩)
                bs (off + 1) (consumed + 1)
            else none
      else
        fastRunParserDecodeM isLongScalarFn rem
          (byLine ⟨d, h, .unscaled, none, h.setFields⟩) bs off consumed := by
  have hrhs : fastRunParser rem (afterHead d h) bs off consumed =
      fastRunParser rem
        ((fastDecodeLenient byLine isLongScalarFn
            ⟨d, h, .unscaled, none, h.setFields⟩).bind fun x => .ret x.1)
        bs off consumed := by
    unfold afterHead
    simp only [hud, Bool.false_eq_true, ↓reduceIte]
    rw [fastRunParser_bind, fastRunParser_unlessOmitted, ← fastRunParser_bind,
      fastDecodeLenient_eq byLine isLongScalarFn rfl hIsLong]
  have hLongFn : (fun x : Instr × DecodeState =>
      (DecodeM.reservedIf .scalarVexLength (isLongScalarFn x.2.head) x.2).bind
        fun y => .ret (x.1, y.2)) =
    (fun x : Instr × DecodeState =>
      (DecodeM.reservedIf .scalarVexLength x.2.head.isLongScalar x.2).bind
        fun y => .ret (x.1, y.2)) := by
    funext x; rw [hIsLong]
  rw [hrhs]
  unfold fastDecodeLenient
  dsimp only
  rw [pp_is_p66_eq]
  simp only [hi64, hNoClwb, Bool.false_eq_true, ↓reduceIte, hLongFn]
  by_cases h01 : (h.opcode.toNat == 1 && !h.evexB && (h.map == 1 || h.map == 15)) = true
  · simp only [h01, ↓reduceIte]
    cases hmod : h.modrm with
    | some m =>
      simp only [DecodeM.modrm, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure,
        Parser.bind, hmod]
      rw [fastRunParserDecodeM_eq isLongScalarFn hIsLong]
    | none =>
      simp only [DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.parse,
        DecodeM.changeHead, DecodeM.change, Bind.bind, Pure.pure, Parser.byte,
        Parser.bind, hmod]
      cases rem with
      | zero => rfl
      | succ rem' =>
        simp only [fastRunParser]
        split
        · rw [fastRunParserDecodeM_eq isLongScalarFn hIsLong]
        · rfl
  · simp only [h01, Bool.false_eq_true, ↓reduceIte]
    rw [fastRunParserDecodeM_eq isLongScalarFn hIsLong]

private theorem fastAfterHeadCold0F01_eq
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isLongScalarFn : Head → Bool)
    (d : Dialect)
    (hByLine : ∀ s, s.dialect = d → byLineFn s = byLine s)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (hud : h.isUdWithOperand = false)
    (hi64 : (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) = true)
    (hNoClwb : (d.cpu.has .clwb && h.pp == .p66 &&
      h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) = false)
    (hop1 : (h.opcode.toNat == 1) = true) :
    fastAfterHeadCold0F01 byLineFn setFieldsFn isLongScalarFn
      (DialectConfig.ofDialect d) h rem bs off consumed =
      fastRunParser rem (afterHead d h) bs off consumed := by
  rw [afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d h rem bs off consumed hud hi64 hNoClwb]
  unfold fastAfterHeadCold0F01
  have hcfg_d : (DialectConfig.ofDialect d).dialect = d := rfl
  simp only [hop1, Bool.true_and, hSetFields h, hcfg_d]
  by_cases hcond : (!h.evexB && (h.map == 1 || h.map == 15)) = true
  · simp only [hcond, ↓reduceIte]
    cases h.modrm with
    | some _ => rw [hByLine _ rfl]
    | none =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        dsimp only
        split
        · rw [hByLine _ rfl]
        · rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hByLine _ rfl]

theorem fastAfterHeadAt_eq_for
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (d : Dialect)
    (hByLine : ∀ s, s.dialect = d → byLineFn s = byLine s)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastAfterHeadAt byLineFn setFieldsFn isUdFn isLongScalarFn
      (DialectConfig.ofDialect d) h rem bs off consumed =
      fastRunParser rem (afterHead d h) bs off consumed := by
  unfold fastAfterHeadAt
  rw [hIsUd]
  cases hud : h.isUdWithOperand with
  | true =>
    simp only [↓reduceIte, afterHead, hud]
    cases rem <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcfg_i64 : (DialectConfig.ofDialect d).isIntel64 =
        (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) := rfl
    have hcfg_clwb : (DialectConfig.ofDialect d).hasClwb = d.cpu.has .clwb := rfl
    have hcfg_d : (DialectConfig.ofDialect d).dialect = d := rfl
    rw [hcfg_i64]
    cases hi64 : (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, fastAfterHeadColdGeneral, hcfg_d]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcfg_clwb]
      cases hclwb : d.cpu.has .clwb with
      | true =>
        simp only [↓reduceIte]
        unfold fastAfterHeadColdClwb
        dsimp only
        rw [pp_is_p66_eq, hcfg_d]
        cases hclwbMatch : (h.pp == .p66 && h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hNoClwb : (d.cpu.has .clwb && h.pp == .p66 &&
              h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) = false := by
            simp [hclwb, hclwbMatch]
          cases hop1 : (h.opcode.toNat == 1) with
          | true =>
            simp only [↓reduceIte]
            exact fastAfterHeadCold0F01_eq byLineFn setFieldsFn isLongScalarFn d
              hByLine hSetFields hIsLong h rem bs off consumed hud hi64 hNoClwb hop1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d h rem bs off consumed hud hi64 hNoClwb]
            simp only [hop1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSetFields h]
            rw [hByLine _ rfl]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hNoClwb : (d.cpu.has .clwb && h.pp == .p66 &&
            h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) = false := by
          simp [hclwb]
        cases hop1 : (h.opcode.toNat == 1) with
        | true =>
          simp only [↓reduceIte]
          exact fastAfterHeadCold0F01_eq byLineFn setFieldsFn isLongScalarFn d
            hByLine hSetFields hIsLong h rem bs off consumed hud hi64 hNoClwb hop1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hcfg_d]
          rw [afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d h rem bs off consumed hud hi64 hNoClwb]
          simp only [hop1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSetFields h]
          rw [hByLine _ rfl]

theorem fastAfterHeadAt_eq
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (hByLine : byLineFn = byLine)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (d : Dialect) (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastAfterHeadAt byLineFn setFieldsFn isUdFn isLongScalarFn
      (DialectConfig.ofDialect d) h rem bs off consumed =
      fastRunParser rem (afterHead d h) bs off consumed :=
  fastAfterHeadAt_eq_for byLineFn setFieldsFn isUdFn isLongScalarFn d
    (fun s _ => congrFun hByLine s) hSetFields hIsUd hIsLong h rem bs off consumed

private theorem fastAfterHeadCold0F01Raw_eq
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isLongScalarFn : Head → Bool)
    (d : Dialect)
    (hByLineRaw : ∀ s, s.dialect = d →
      (byLineRawFn s).bind (fun x => (allUsed x.1 x.2).bind fun y => .ret (x.1, y.2)) = byLine s)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (hud : h.isUdWithOperand = false)
    (hi64 : (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) = true)
    (hNoClwb : (d.cpu.has .clwb && h.pp == .p66 &&
      h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) = false)
    (hop1 : (h.opcode.toNat == 1) = true) :
    fastAfterHeadCold0F01Raw byLineRawFn setFieldsFn isLongScalarFn
      (DialectConfig.ofDialect d) h rem bs off consumed =
      fastRunParser rem (afterHead d h) bs off consumed := by
  rw [afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d h rem bs off consumed hud hi64 hNoClwb]
  unfold fastAfterHeadCold0F01Raw
  have hcfg_d : (DialectConfig.ofDialect d).dialect = d := rfl
  simp only [hop1, Bool.true_and, hSetFields h, hcfg_d]
  by_cases hcond : (!h.evexB && (h.map == 1 || h.map == 15)) = true
  · simp only [hcond, ↓reduceIte]
    cases h.modrm with
    | some _ => rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]
    | none =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        dsimp only
        split
        · rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]
        · rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]

theorem fastAfterHeadAtRaw_eq
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (d : Dialect)
    (hByLineRaw : ∀ s, s.dialect = d →
      (byLineRawFn s).bind (fun x => (allUsed x.1 x.2).bind fun y => .ret (x.1, y.2)) = byLine s)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (h : Head) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastAfterHeadAtRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn
      (DialectConfig.ofDialect d) h rem bs off consumed =
      fastRunParser rem (afterHead d h) bs off consumed := by
  unfold fastAfterHeadAtRaw
  rw [hIsUd]
  cases hud : h.isUdWithOperand with
  | true =>
    simp only [↓reduceIte, afterHead, hud]
    cases rem <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcfg_i64 : (DialectConfig.ofDialect d).isIntel64 =
        (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) := rfl
    have hcfg_clwb : (DialectConfig.ofDialect d).hasClwb = d.cpu.has .clwb := rfl
    have hcfg_d : (DialectConfig.ofDialect d).dialect = d := rfl
    rw [hcfg_i64]
    cases hi64 : (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, fastAfterHeadColdGeneral, hcfg_d]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcfg_clwb]
      cases hclwb : d.cpu.has .clwb with
      | true =>
        simp only [↓reduceIte]
        unfold fastAfterHeadColdClwbRaw
        dsimp only
        rw [pp_is_p66_eq, hcfg_d]
        cases hclwbMatch : (h.pp == .p66 && h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hNoClwb : (d.cpu.has .clwb && h.pp == .p66 &&
              h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) = false := by
            simp [hclwb, hclwbMatch]
          cases hop1 : (h.opcode.toNat == 1) with
          | true =>
            simp only [↓reduceIte]
            exact fastAfterHeadCold0F01Raw_eq byLineRawFn setFieldsFn isLongScalarFn d
              hByLineRaw hSetFields hIsLong h rem bs off consumed hud hi64 hNoClwb hop1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d h rem bs off consumed hud hi64 hNoClwb]
            simp only [hop1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSetFields h]
            rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hNoClwb : (d.cpu.has .clwb && h.pp == .p66 &&
            h.opcode.toNat == 0xAE && (h.map == 1 || h.map == 15)) = false := by
          simp [hclwb]
        cases hop1 : (h.opcode.toNat == 1) with
        | true =>
          simp only [↓reduceIte]
          exact fastAfterHeadCold0F01Raw_eq byLineRawFn setFieldsFn isLongScalarFn d
            hByLineRaw hSetFields hIsLong h rem bs off consumed hud hi64 hNoClwb hop1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hcfg_d]
          rw [afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d h rem bs off consumed hud hi64 hNoClwb]
          simp only [hop1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSetFields h]
          rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]

/-! ### Top-Level Fused Decoders with Byte-0 Fast Path (Zero `Head.empty` Copy) -/

/-- Hot-path entry for `fastDecodeWithConfigRaw`: handles 0-prefix 1-byte opcodes,
    `REX + 1-byte opcode`, `0x0F + opcode`, and `REX + 0x0F + opcode` with fresh literal
    `Head` construction (zero `Head.empty` copy, zero `setFields`/`isUd`/`clwb`/`0F01` checks
    on map-0 opcodes), and falls back to `fastParseHeadCont` for all other prefixes/escapes. -/
@[inline] def fastDecodeWithConfigRaw
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (cfg : DialectConfig) (bs : ByteArray) (pos : Nat) : Option (Instr × Nat) :=
  if cfg.isIntel64 then
    if h0 : pos < bs.size then
      let u0 := bs[pos]
      match headByteClassOf u0 with
      | .normal =>
        fastRunParserDecodeMUsed isLongScalarFn 14
          (byLineRawFn ⟨cfg.dialect, mkHeadNormal u0.toBitVec, .unscaled, none, []⟩)
          bs (pos + 1) 1
      | .rex =>
        if h1 : pos + 1 < bs.size then
          let u1 := bs[pos + 1]
          match headByteClassOf u1 with
          | .normal =>
            fastRunParserDecodeMUsed isLongScalarFn 13
              (byLineRawFn ⟨cfg.dialect, mkHeadRex u0 u1.toBitVec, .unscaled, none, []⟩)
              bs (pos + 2) 2
          | .esc0F =>
            if h2 : pos + 2 < bs.size then
              let u2 := bs[pos + 2]
              if u2 == 0x38 || u2 == 0x3A then
                fastParseHeadCont
                  (fastAfterHeadAtRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn)
                  cfg 14 (mkHeadRexOnly u0) bs (pos + 1) 1
              else if u2 == 0xB9 || u2 == 0xFF then
                none
              else if u2 == 0x01 then
                fastAfterHeadCold0F01Raw byLineRawFn setFieldsFn isLongScalarFn
                  cfg (mkHeadRexMap1 u0 u2.toBitVec) 12 bs (pos + 3) 3
              else
                fastRunParserDecodeMUsed isLongScalarFn 12
                  (byLineRawFn ⟨cfg.dialect, mkHeadRexMap1 u0 u2.toBitVec, .unscaled, none, []⟩)
                  bs (pos + 3) 3
            else none
          | _ =>
            fastParseHeadCont
              (fastAfterHeadAtRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn)
              cfg 14 (mkHeadRexOnly u0) bs (pos + 1) 1
        else none
      | .esc0F =>
        if h1 : pos + 1 < bs.size then
          let u1 := bs[pos + 1]
          if u1 == 0x38 || u1 == 0x3A then
            fastParseHeadCont
              (fastAfterHeadAtRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn)
              cfg maxLength .empty bs pos 0
          else if u1 == 0xB9 || u1 == 0xFF then
            none
          else if u1 == 0x01 then
            fastAfterHeadCold0F01Raw byLineRawFn setFieldsFn isLongScalarFn
              cfg (mkHeadMap1 u1.toBitVec) 13 bs (pos + 2) 2
          else
            fastRunParserDecodeMUsed isLongScalarFn 13
              (byLineRawFn ⟨cfg.dialect, mkHeadMap1 u1.toBitVec, .unscaled, none, []⟩)
              bs (pos + 2) 2
        else none
      | _ =>
        fastParseHeadCont
          (fastAfterHeadAtRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn)
          cfg maxLength .empty bs pos 0
    else none
  else
    fastParseHeadCont
      (fastAfterHeadAtRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn)
      cfg maxLength .empty bs pos 0

/-- Convenience wrapper for `fastDecodeWithConfigRaw` taking `Dialect` directly. -/
@[inline] def fastDecodeWithRaw
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (d : Dialect) (bs : ByteArray) (pos : Nat) : Option (Instr × Nat) :=
  fastDecodeWithConfigRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn
    (DialectConfig.ofDialect d) bs pos

/-- Top-level fused x86-64 decoder using precomputed `DialectConfig` and standard `byLine` hook
    (with byte-0 fast path avoiding `Head.empty` copy on `.normal` and `REX + .normal`). -/
@[inline] def fastDecodeWithConfig
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (cfg : DialectConfig) (bs : ByteArray) (pos : Nat) : Option (Instr × Nat) :=
  if cfg.isIntel64 then
    if h0 : pos < bs.size then
      let u0 := bs[pos]
      match headByteClassOf u0 with
      | .normal =>
        fastRunParserDecodeM isLongScalarFn 14
          (byLineFn ⟨cfg.dialect, mkHeadNormal u0.toBitVec, .unscaled, none, []⟩)
          bs (pos + 1) 1
      | .rex =>
        if h1 : pos + 1 < bs.size then
          let u1 := bs[pos + 1]
          match headByteClassOf u1 with
          | .normal =>
            fastRunParserDecodeM isLongScalarFn 13
              (byLineFn ⟨cfg.dialect, mkHeadRex u0 u1.toBitVec, .unscaled, none, []⟩)
              bs (pos + 2) 2
          | _ =>
            fastParseHeadCont
              (fastAfterHeadAt byLineFn setFieldsFn isUdFn isLongScalarFn)
              cfg 14 (mkHeadRexOnly u0) bs (pos + 1) 1
        else none
      | _ =>
        fastParseHeadCont
          (fastAfterHeadAt byLineFn setFieldsFn isUdFn isLongScalarFn)
          cfg maxLength .empty bs pos 0
    else none
  else
    fastParseHeadCont
      (fastAfterHeadAt byLineFn setFieldsFn isUdFn isLongScalarFn)
      cfg maxLength .empty bs pos 0

/-- Convenience wrapper taking `Dialect` directly. -/
@[inline] def fastDecodeWith
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (d : Dialect) (bs : ByteArray) (pos : Nat) : Option (Instr × Nat) :=
  fastDecodeWithConfig byLineFn setFieldsFn isUdFn isLongScalarFn
    (DialectConfig.ofDialect d) bs pos

/-! ### Helper lemmas for byte-0 literal `Head` equivalence proofs -/

private theorem mkHeadNormal_eq (op : Byte) :
    mkHeadNormal op = { Head.empty with opcode := op } := rfl

private theorem mkHeadRexOnly_eq (u : UInt8) :
    mkHeadRexOnly u = fastWithRexPrefix Head.empty u := rfl

private theorem mkHeadRex_eq (u : UInt8) (op : Byte) :
    mkHeadRex u op = { fastWithRexPrefix Head.empty u with opcode := op } := rfl

private theorem mkHeadMap1_eq (op : Byte) :
    mkHeadMap1 op = { Head.empty with map := 1, opcode := op } := rfl

private theorem mkHeadRexMap1_eq (u : UInt8) (op : Byte) :
    mkHeadRexMap1 u op = { fastWithRexPrefix Head.empty u with map := 1, opcode := op } := rfl

private theorem mkHeadNormal_isUd (op : Byte) :
    (mkHeadNormal op).isUdWithOperand = false := by
  unfold Head.isUdWithOperand Head.opcodeKey mkHeadNormal
  have hlt : op.toNat < 256 := op.isLt
  simp only [beq_self_eq_true, Bool.true_and, List.contains_cons, List.contains_nil,
    Bool.or_false, List.getD, List.getElem?_cons_zero, Option.getD_some,
    Nat.mul_zero, Nat.zero_add, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private theorem mkHeadRex_isUd (u : UInt8) (op : Byte) :
    (mkHeadRex u op).isUdWithOperand = false := by
  unfold Head.isUdWithOperand Head.opcodeKey mkHeadRex
  have hlt : op.toNat < 256 := op.isLt
  simp only [beq_self_eq_true, Bool.true_and, List.contains_cons, List.contains_nil,
    Bool.or_false, List.getD, List.getElem?_cons_zero, Option.getD_some,
    Nat.mul_zero, Nat.zero_add, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private theorem mkHeadMap1_isUd : ∀ u : UInt8,
    (mkHeadMap1 u.toBitVec).isUdWithOperand = (u == 0xB9 || u == 0xFF) :=
  forall_uint8_of_fin16 _ (by decide)

private theorem mkHeadRexMap1_isUd (r u : UInt8) :
    (mkHeadRexMap1 r u.toBitVec).isUdWithOperand = (u == 0xB9 || u == 0xFF) := by
  have h : (mkHeadRexMap1 r u.toBitVec).isUdWithOperand = (mkHeadMap1 u.toBitVec).isUdWithOperand := rfl
  rw [h, mkHeadMap1_isUd]

private theorem mkHeadNormal_setFields (op : Byte) : (mkHeadNormal op).setFields = [] := rfl
private theorem mkHeadRex_setFields (u : UInt8) (op : Byte) : (mkHeadRex u op).setFields = [] := rfl
private theorem mkHeadMap1_setFields (op : Byte) : (mkHeadMap1 op).setFields = [] := rfl
private theorem mkHeadRexMap1_setFields (u : UInt8) (op : Byte) : (mkHeadRexMap1 u op).setFields = [] := rfl

private theorem u8_eq_01_iff : ∀ u : UInt8,
    (u == 0x01) = (u.toBitVec.toNat == 1) :=
  forall_uint8_of_fin16 _ (by decide)

private theorem runParserPrefix_eq_fastParseHeadCont
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option (Instr × Nat))
    (d : Dialect) (bs : ByteArray) (pos : Nat)
    (hk : ∀ h rem off consumed,
      k (DialectConfig.ofDialect d) h rem bs off consumed =
        fastRunParser rem (afterHead d h) bs off consumed) :
    fastParseHeadCont k (DialectConfig.ofDialect d) maxLength .empty bs pos 0 =
      runParserPrefix 32 (X86.decode d) bs pos 0 := by
  unfold X86.decode
  rw [← fastRunParser_eq_runParserPrefix 32 maxLength (by decide),
    fastRunParser_bind, fastRunParser_unlessOmitted, fastParseHeadCont_eq]
  cases fastRunParser maxLength (Head.parse d maxLength .empty) bs pos 0 with
  | none => rfl
  | some hc =>
    rcases hc with ⟨h', consumed'⟩
    simp only [Nat.sub_zero]
    exact hk h' (maxLength - consumed') (pos + consumed') consumed'

private theorem fastParseHeadCont_oob {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (limit' : Nat) (h : Head) (bs : ByteArray) (off consumed : Nat)
    (hoob : ¬ off < bs.size) :
    fastParseHeadCont k cfg (limit' + 1) h bs off consumed = none := by
  dsimp only [fastParseHeadCont]
  simp [hoob]

private theorem fastParseHeadCont_normal {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (limit' : Nat) (h : Head) (bs : ByteArray) (off consumed : Nat)
    (hoff : off < bs.size) (hcls : headByteClassOf bs[off] = .normal) :
    fastParseHeadCont k cfg (limit' + 1) h bs off consumed =
      k cfg { h with opcode := bs[off].toBitVec } limit' bs (off + 1) (consumed + 1) := by
  dsimp only [fastParseHeadCont]
  simp [hoff, hcls]

private theorem fastParseHeadCont_rex64 {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (limit' : Nat) (h : Head) (bs : ByteArray) (off consumed : Nat)
    (hoff : off < bs.size) (hcls : headByteClassOf bs[off] = .rex) (h64 : cfg.is64 = true) :
    fastParseHeadCont k cfg (limit' + 1) h bs off consumed =
      fastParseHeadCont k cfg limit' (fastWithRexPrefix h bs[off]) bs (off + 1) (consumed + 1) := by
  dsimp only [fastParseHeadCont]
  simp [hoff, hcls, h64]

private theorem fastParseHeadCont_esc0F_oob {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (limit'' : Nat) (h : Head) (bs : ByteArray) (off consumed : Nat)
    (hoff : off < bs.size) (hcls : headByteClassOf bs[off] = .esc0F)
    (hoob1 : ¬ off + 1 < bs.size) :
    fastParseHeadCont k cfg (limit'' + 2) h bs off consumed = none := by
  dsimp only [fastParseHeadCont]
  simp [hoff, hcls, hoob1]

private theorem fastParseHeadCont_esc0F_map1 {α : Type}
    (k : DialectConfig → Head → Nat → ByteArray → Nat → Nat → Option α)
    (cfg : DialectConfig) (limit'' : Nat) (h : Head) (bs : ByteArray) (off consumed : Nat)
    (hoff : off < bs.size) (hcls : headByteClassOf bs[off] = .esc0F)
    (hoff1 : off + 1 < bs.size)
    (hne38 : (bs[off + 1] == 0x38) = false) (hne3A : (bs[off + 1] == 0x3A) = false) :
    fastParseHeadCont k cfg (limit'' + 2) h bs off consumed =
      k cfg { h with map := 1, opcode := bs[off + 1].toBitVec }
        limit'' bs (off + 2) (consumed + 2) := by
  dsimp only [fastParseHeadCont]
  simp [hoff, hcls, hoff1, hne38, hne3A]

theorem fastDecodeWithConfigRaw_eq_runParserPrefix
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (d : Dialect)
    (hByLineRaw : ∀ s, s.dialect = d →
      (byLineRawFn s).bind (fun x => (allUsed x.1 x.2).bind fun y => .ret (x.1, y.2)) = byLine s)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (bs : ByteArray) (pos : Nat) :
    fastDecodeWithConfigRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn
      (DialectConfig.ofDialect d) bs pos =
      runParserPrefix 32 (X86.decode d) bs pos 0 := by
  let k := fastAfterHeadAtRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn
  have hk : ∀ h rem off consumed,
      k (DialectConfig.ofDialect d) h rem bs off consumed =
        fastRunParser rem (afterHead d h) bs off consumed := fun h rem off consumed =>
    fastAfterHeadAtRaw_eq byLineRawFn setFieldsFn isUdFn isLongScalarFn d
      hByLineRaw hSetFields hIsUd hIsLong h rem bs off consumed
  rw [← runParserPrefix_eq_fastParseHeadCont k d bs pos hk]
  unfold fastDecodeWithConfigRaw
  have hcfg_i64 : (DialectConfig.ofDialect d).isIntel64 =
      (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) := rfl
  have hcfg_is64 : (DialectConfig.ofDialect d).is64 = d.is64Bit := rfl
  have hcfg_d : (DialectConfig.ofDialect d).dialect = d := rfl
  rw [hcfg_i64]
  cases hi64 : (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) with
  | false => simp [k]
  | true =>
    have h64 : (DialectConfig.ofDialect d).is64 = true := by
      rw [hcfg_is64]; exact (Bool.and_eq_true _ _ |>.mp hi64).1
    simp only [↓reduceIte]
    by_cases h0 : pos < bs.size
    · simp only [h0, ↓reduceDIte]
      cases hcls0 : headByteClassOf bs[pos] with
      | normal =>
        rw [show maxLength = 14 + 1 from rfl,
          fastParseHeadCont_normal k _ 14 .empty bs pos 0 h0 hcls0,
          ← mkHeadNormal_eq, hk,
          afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d _ 14 bs (pos + 1) 1
            (mkHeadNormal_isUd _) hi64 (by simp [mkHeadNormal])]
        simp only [mkHeadNormal_setFields, hcfg_d]
        have hmap0 : ((mkHeadNormal bs[pos].toBitVec).opcode.toNat == 1 &&
            !(mkHeadNormal bs[pos].toBitVec).evexB &&
            ((mkHeadNormal bs[pos].toBitVec).map == 1 || (mkHeadNormal bs[pos].toBitVec).map == 15)) = false := by
          simp [mkHeadNormal]
        rw [hmap0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]
      | rex =>
        rw [show maxLength = 14 + 1 from rfl,
          fastParseHeadCont_rex64 k _ 14 .empty bs pos 0 h0 hcls0 h64,
          ← mkHeadRexOnly_eq]
        by_cases h1 : pos + 1 < bs.size
        · simp only [h1, ↓reduceDIte]
          cases hcls1 : headByteClassOf bs[pos + 1] with
          | normal =>
            rw [show (14 : Nat) = 13 + 1 from rfl,
              fastParseHeadCont_normal k _ 13 (mkHeadRexOnly bs[pos]) bs (pos + 1) 1 h1 hcls1]
            have hrex_eq : { mkHeadRexOnly bs[pos] with opcode := bs[pos + 1].toBitVec } =
                mkHeadRex bs[pos] bs[pos + 1].toBitVec := rfl
            rw [hrex_eq, hk,
              afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d _ 13 bs (pos + 2) 2
                (mkHeadRex_isUd _ _) hi64 (by simp [mkHeadRex])]
            simp only [mkHeadRex_setFields, hcfg_d]
            have hmap0 : ((mkHeadRex bs[pos] bs[pos + 1].toBitVec).opcode.toNat == 1 &&
                !(mkHeadRex bs[pos] bs[pos + 1].toBitVec).evexB &&
                ((mkHeadRex bs[pos] bs[pos + 1].toBitVec).map == 1 ||
                 (mkHeadRex bs[pos] bs[pos + 1].toBitVec).map == 15)) = false := by
              simp [mkHeadRex]
            rw [hmap0]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]
          | esc0F =>
            by_cases h2 : pos + 2 < bs.size
            · simp only [h2, ↓reduceDIte]
              by_cases h383A : (bs[pos + 2] == 0x38 || bs[pos + 2] == 0x3A) = true
              · simp only [h383A, ↓reduceIte]; rfl
              · simp only [h383A, Bool.false_eq_true, ↓reduceIte]
                have hne38 : (bs[pos + 2] == 0x38) = false := by
                  cases h_ : (bs[pos + 2] == 0x38) <;> simp_all
                have hne3A : (bs[pos + 2] == 0x3A) = false := by
                  cases h_ : (bs[pos + 2] == 0x3A) <;> simp_all
                rw [show (14 : Nat) = 12 + 2 from rfl,
                  fastParseHeadCont_esc0F_map1 k _ 12 (mkHeadRexOnly bs[pos]) bs (pos + 1) 1
                    h1 hcls1 h2 hne38 hne3A]
                have hrm1 : { mkHeadRexOnly bs[pos] with map := 1, opcode := bs[pos + 2].toBitVec } =
                    mkHeadRexMap1 bs[pos] bs[pos + 2].toBitVec := rfl
                rw [hrm1, hk]
                cases hud : (bs[pos + 2] == 0xB9 || bs[pos + 2] == 0xFF) with
                | true =>
                  simp only [↓reduceIte, afterHead, mkHeadRexMap1_isUd, hud]; rfl
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hud' : (mkHeadRexMap1 bs[pos] bs[pos + 2].toBitVec).isUdWithOperand = false := by
                    rw [mkHeadRexMap1_isUd]; exact hud
                  have hNoClwb : (d.cpu.has .clwb && (mkHeadRexMap1 bs[pos] bs[pos + 2].toBitVec).pp == .p66 &&
                      (mkHeadRexMap1 bs[pos] bs[pos + 2].toBitVec).opcode.toNat == 0xAE &&
                      ((mkHeadRexMap1 bs[pos] bs[pos + 2].toBitVec).map == 1 ||
                       (mkHeadRexMap1 bs[pos] bs[pos + 2].toBitVec).map == 15)) = false := by
                    simp [mkHeadRexMap1]
                  cases h01 : (bs[pos + 2] == 0x01) with
                  | true =>
                    simp only [↓reduceIte]
                    have hop1 : ((mkHeadRexMap1 bs[pos] bs[pos + 2].toBitVec).opcode.toNat == 1) = true := by
                      change (bs[pos + 2].toBitVec.toNat == 1) = true
                      rw [← u8_eq_01_iff]; exact h01
                    exact fastAfterHeadCold0F01Raw_eq byLineRawFn setFieldsFn isLongScalarFn d
                      hByLineRaw hSetFields hIsLong _ 12 bs (pos + 3) 3 hud' hi64 hNoClwb hop1
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d _ 12 bs (pos + 3) 3
                      hud' hi64 hNoClwb]
                    have hop1 : ((mkHeadRexMap1 bs[pos] bs[pos + 2].toBitVec).opcode.toNat == 1) = false := by
                      change (bs[pos + 2].toBitVec.toNat == 1) = false
                      rw [← u8_eq_01_iff]; exact h01
                    simp only [hop1, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                      mkHeadRexMap1_setFields, hcfg_d]
                    rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]
            · simp only [h2, ↓reduceDIte]
              rw [show (14 : Nat) = 12 + 2 from rfl,
                fastParseHeadCont_esc0F_oob k _ 12 (mkHeadRexOnly bs[pos]) bs (pos + 1) 1 h1 hcls1 h2]
          | _ => rfl
        · simp only [h1, ↓reduceDIte]
          rw [show (14 : Nat) = 13 + 1 from rfl,
            fastParseHeadCont_oob k _ 13 (mkHeadRexOnly bs[pos]) bs (pos + 1) 1 h1]
      | esc0F =>
        by_cases h1 : pos + 1 < bs.size
        · simp only [h1, ↓reduceDIte]
          by_cases h383A : (bs[pos + 1] == 0x38 || bs[pos + 1] == 0x3A) = true
          · simp only [h383A, ↓reduceIte]; rfl
          · simp only [h383A, Bool.false_eq_true, ↓reduceIte]
            have hne38 : (bs[pos + 1] == 0x38) = false := by
              cases h_ : (bs[pos + 1] == 0x38) <;> simp_all
            have hne3A : (bs[pos + 1] == 0x3A) = false := by
              cases h_ : (bs[pos + 1] == 0x3A) <;> simp_all
            rw [show maxLength = 13 + 2 from rfl,
              fastParseHeadCont_esc0F_map1 k _ 13 .empty bs pos 0 h0 hcls0 h1 hne38 hne3A,
              ← mkHeadMap1_eq, hk]
            cases hud : (bs[pos + 1] == 0xB9 || bs[pos + 1] == 0xFF) with
            | true =>
              simp only [↓reduceIte, afterHead, mkHeadMap1_isUd, hud]; rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hud' : (mkHeadMap1 bs[pos + 1].toBitVec).isUdWithOperand = false := by
                rw [mkHeadMap1_isUd]; exact hud
              have hNoClwb : (d.cpu.has .clwb && (mkHeadMap1 bs[pos + 1].toBitVec).pp == .p66 &&
                  (mkHeadMap1 bs[pos + 1].toBitVec).opcode.toNat == 0xAE &&
                  ((mkHeadMap1 bs[pos + 1].toBitVec).map == 1 ||
                   (mkHeadMap1 bs[pos + 1].toBitVec).map == 15)) = false := by
                simp [mkHeadMap1]
              cases h01 : (bs[pos + 1] == 0x01) with
              | true =>
                simp only [↓reduceIte]
                have hop1 : ((mkHeadMap1 bs[pos + 1].toBitVec).opcode.toNat == 1) = true := by
                  change (bs[pos + 1].toBitVec.toNat == 1) = true
                  rw [← u8_eq_01_iff]; exact h01
                exact fastAfterHeadCold0F01Raw_eq byLineRawFn setFieldsFn isLongScalarFn d
                  hByLineRaw hSetFields hIsLong _ 13 bs (pos + 2) 2 hud' hi64 hNoClwb hop1
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d _ 13 bs (pos + 2) 2
                  hud' hi64 hNoClwb]
                have hop1 : ((mkHeadMap1 bs[pos + 1].toBitVec).opcode.toNat == 1) = false := by
                  change (bs[pos + 1].toBitVec.toNat == 1) = false
                  rw [← u8_eq_01_iff]; exact h01
                simp only [hop1, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  mkHeadMap1_setFields, hcfg_d]
                rw [fastRunParserDecodeMUsed_eq, hByLineRaw _ rfl]
        · simp only [h1, ↓reduceDIte]
          rw [show maxLength = 13 + 2 from rfl,
            fastParseHeadCont_esc0F_oob k _ 13 .empty bs pos 0 h0 hcls0 h1]
      | _ => rfl
    · simp only [h0, ↓reduceDIte]
      rw [show maxLength = 14 + 1 from rfl, fastParseHeadCont_oob k _ 14 .empty bs pos 0 h0]

theorem fastDecodeWithRaw_eq_runParserPrefix
    (byLineRawFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (d : Dialect)
    (hByLineRaw : ∀ s, s.dialect = d →
      (byLineRawFn s).bind (fun x => (allUsed x.1 x.2).bind fun y => .ret (x.1, y.2)) = byLine s)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (bs : ByteArray) (pos : Nat) :
    fastDecodeWithRaw byLineRawFn setFieldsFn isUdFn isLongScalarFn d bs pos =
      runParserPrefix 32 (X86.decode d) bs pos 0 :=
  fastDecodeWithConfigRaw_eq_runParserPrefix byLineRawFn setFieldsFn isUdFn isLongScalarFn d
    hByLineRaw hSetFields hIsUd hIsLong bs pos

theorem fastDecodeWithConfig_eq_runParserPrefix_for
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (d : Dialect)
    (hByLine : ∀ s, s.dialect = d → byLineFn s = byLine s)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (bs : ByteArray) (pos : Nat) :
    fastDecodeWithConfig byLineFn setFieldsFn isUdFn isLongScalarFn
      (DialectConfig.ofDialect d) bs pos =
      runParserPrefix 32 (X86.decode d) bs pos 0 := by
  let k := fastAfterHeadAt byLineFn setFieldsFn isUdFn isLongScalarFn
  have hk : ∀ h rem off consumed,
      k (DialectConfig.ofDialect d) h rem bs off consumed =
        fastRunParser rem (afterHead d h) bs off consumed := fun h rem off consumed =>
    fastAfterHeadAt_eq_for byLineFn setFieldsFn isUdFn isLongScalarFn d
      hByLine hSetFields hIsUd hIsLong h rem bs off consumed
  rw [← runParserPrefix_eq_fastParseHeadCont k d bs pos hk]
  unfold fastDecodeWithConfig
  have hcfg_i64 : (DialectConfig.ofDialect d).isIntel64 =
      (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) := rfl
  have hcfg_is64 : (DialectConfig.ofDialect d).is64 = d.is64Bit := rfl
  have hcfg_d : (DialectConfig.ofDialect d).dialect = d := rfl
  rw [hcfg_i64]
  cases hi64 : (d.is64Bit && !d.cpu.hasQuirk .amdEncodings) with
  | false => simp [k]
  | true =>
    have h64 : (DialectConfig.ofDialect d).is64 = true := by
      rw [hcfg_is64]; exact (Bool.and_eq_true _ _ |>.mp hi64).1
    simp only [↓reduceIte]
    by_cases h0 : pos < bs.size
    · simp only [h0, ↓reduceDIte]
      cases hcls0 : headByteClassOf bs[pos] with
      | normal =>
        rw [show maxLength = 14 + 1 from rfl,
          fastParseHeadCont_normal k _ 14 .empty bs pos 0 h0 hcls0,
          ← mkHeadNormal_eq, hk,
          afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d _ 14 bs (pos + 1) 1
            (mkHeadNormal_isUd _) hi64 (by simp [mkHeadNormal])]
        simp only [mkHeadNormal_setFields, hcfg_d]
        have hmap0 : ((mkHeadNormal bs[pos].toBitVec).opcode.toNat == 1 &&
            !(mkHeadNormal bs[pos].toBitVec).evexB &&
            ((mkHeadNormal bs[pos].toBitVec).map == 1 || (mkHeadNormal bs[pos].toBitVec).map == 15)) = false := by
          simp [mkHeadNormal]
        rw [hmap0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hByLine _ rfl]
      | rex =>
        rw [show maxLength = 14 + 1 from rfl,
          fastParseHeadCont_rex64 k _ 14 .empty bs pos 0 h0 hcls0 h64,
          ← mkHeadRexOnly_eq]
        by_cases h1 : pos + 1 < bs.size
        · simp only [h1, ↓reduceDIte]
          cases hcls1 : headByteClassOf bs[pos + 1] with
          | normal =>
            rw [show (14 : Nat) = 13 + 1 from rfl,
              fastParseHeadCont_normal k _ 13 (mkHeadRexOnly bs[pos]) bs (pos + 1) 1 h1 hcls1]
            have hrex_eq : { mkHeadRexOnly bs[pos] with opcode := bs[pos + 1].toBitVec } =
                mkHeadRex bs[pos] bs[pos + 1].toBitVec := rfl
            rw [hrex_eq, hk,
              afterHead_intel64_nonClwb_eq isLongScalarFn hIsLong d _ 13 bs (pos + 2) 2
                (mkHeadRex_isUd _ _) hi64 (by simp [mkHeadRex])]
            simp only [mkHeadRex_setFields, hcfg_d]
            have hmap0 : ((mkHeadRex bs[pos] bs[pos + 1].toBitVec).opcode.toNat == 1 &&
                !(mkHeadRex bs[pos] bs[pos + 1].toBitVec).evexB &&
                ((mkHeadRex bs[pos] bs[pos + 1].toBitVec).map == 1 ||
                 (mkHeadRex bs[pos] bs[pos + 1].toBitVec).map == 15)) = false := by
              simp [mkHeadRex]
            rw [hmap0]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hByLine _ rfl]
          | _ => rfl
        · simp only [h1, ↓reduceDIte]
          rw [show (14 : Nat) = 13 + 1 from rfl,
            fastParseHeadCont_oob k _ 13 (mkHeadRexOnly bs[pos]) bs (pos + 1) 1 h1]
      | _ => rfl
    · simp only [h0, ↓reduceDIte]
      rw [show maxLength = 14 + 1 from rfl, fastParseHeadCont_oob k _ 14 .empty bs pos 0 h0]

theorem fastDecodeWithConfig_eq_runParserPrefix
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (hByLine : byLineFn = byLine)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (d : Dialect) (bs : ByteArray) (pos : Nat) :
    fastDecodeWithConfig byLineFn setFieldsFn isUdFn isLongScalarFn
      (DialectConfig.ofDialect d) bs pos =
      runParserPrefix 32 (X86.decode d) bs pos 0 :=
  fastDecodeWithConfig_eq_runParserPrefix_for byLineFn setFieldsFn isUdFn isLongScalarFn d
    (fun s _ => congrFun hByLine s) hSetFields hIsUd hIsLong bs pos

theorem fastDecodeWith_eq_runParserPrefix
    (byLineFn : DecodeM Instr)
    (setFieldsFn : Head → List PrefixField)
    (isUdFn : Head → Bool)
    (isLongScalarFn : Head → Bool)
    (hByLine : byLineFn = byLine)
    (hSetFields : ∀ h, setFieldsFn h = h.setFields)
    (hIsUd : ∀ h, isUdFn h = h.isUdWithOperand)
    (hIsLong : ∀ h, isLongScalarFn h = h.isLongScalar)
    (d : Dialect) (bs : ByteArray) (pos : Nat) :
    fastDecodeWith byLineFn setFieldsFn isUdFn isLongScalarFn d bs pos =
      runParserPrefix 32 (X86.decode d) bs pos 0 :=
  fastDecodeWithConfig_eq_runParserPrefix byLineFn setFieldsFn isUdFn isLongScalarFn
    hByLine hSetFields hIsUd hIsLong d bs pos

end MachineChecked.X86.FastDecode
