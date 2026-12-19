/-
  MachineChecked.X86.FastDecode

  Top-level proved-equal fast x86-64 decoder combining:
  * A direct zero-allocation scalar x86-64 decoder over `ByteArray` covering the
    256-byte lead-byte table, unboxed tail-recursive prefix loop, and Map-0 / Map-0F
    scalar instructions (`fastScalarLoop`, `fastScalarMap0`, `fastScalarMap1`) with
    no `Head` / `DecodeState` / `Parser` heap allocations on the hot path, and
  * Cold fallback to `fastDecodeAtFallback` composing `MachineChecked.X86.FastDecode.Tables`
    and `MachineChecked.X86.FastDecode.Head` for SIMD/VEX/EVEX/system/cold forms.

  Exports:
  * `fastDecodeAt (bs : ByteArray) (pos : Nat) : Option (X86.Instr × Nat)` — specialized to
    `liftDialect`.
  * `fastDecodeAt_eq_decodeRattleAt` — exact formal equality against upstream
    `runParserPrefix 32 (X86.decode liftDialect) bs pos 0`.
  * `fastDecodeAtFor (d : X86.Decode.Dialect)` + `fastDecodeAtFor_eq` — general-`Dialect`
    proved-equal fast decoder.

  Zero `sorry`, zero `native_decide`, zero `bv_decide`, zero `unsafe`/`partial`/`@[implemented_by]`,
  standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

import MachineChecked.X86.BareMachine
import MachineChecked.X86.FastDecode.Tables
import MachineChecked.X86.FastDecode.Head

set_option autoImplicit false

namespace MachineChecked.X86.FastDecode

open _root_.X86 _root_.X86.Insn _root_.X86.Decode
open MachineChecked.X86.BareMachine

/-- CPU profile enabling standard 64-bit scalar and SIMD extensions (`cmov`, CET IBT,
    BMI1/2, LZCNT, SSE..SSE4.2, AVX/AVX2). Shared by `RattleLift`. -/
def liftCpu : X86.CpuModel where
  vendor := .intel
  cpuid _ _ := ⟨0#32, 0#32, 0#32, 0#32⟩
  result _ n _ := 0#n
  lacksMsr _ := true
  features f :=
    f == .cmov || f == .cetIbt || f == .bmi1 || f == .bmi2 || f == .lzcnt ||
    f == .sse || f == .sse2 || f == .sse3 || f == .sse41 || f == .sse42 ||
    f == .avx || f == .avx2
  vmx := .absent

/-- 64-bit long-mode decoding dialect for `RattleLift`. -/
def liftDialect : X86.Decode.Dialect where
  cpu := liftCpu
  mode := .long64
  apxEnabled := false
  allSegments := false

/-- Precomputed `DialectConfig` for `liftDialect` (hoisted once at startup). -/
def liftDialectConfig : DialectConfig :=
  DialectConfig.ofDialect liftDialect

/-- Precompiled 6144-entry dialect-specialized dispatch table for `liftDialect`. -/
def liftDispatchTable : Array DispatchEntry :=
  buildDispatchTableFor liftDialect

/-- Specialized raw O(1) compiled `byLine` for `liftDialect`. -/
def fastByLineLiftRaw : DecodeM Instr :=
  fastByLineRawFor liftDispatchTable (buildDispatchTableFor_size liftDialect)

/-- Cold fallback decoder for SIMD/VEX/EVEX/system/exotic-prefix instructions. -/
@[noinline] def fastDecodeAtFallback (bs : ByteArray) (pos : Nat) : Option (X86.Instr × Nat) :=
  fastDecodeWithConfigRaw
    fastByLineLiftRaw
    fastSetFields
    fastIsUdWithOperand
    fastIsLongScalar
    liftDialectConfig
    bs pos

theorem fastDecodeAtFallback_eq (bs : ByteArray) (pos : Nat) :
    fastDecodeAtFallback bs pos = runParserPrefix 32 (X86.decode liftDialect) bs pos 0 :=
  fastDecodeWithConfigRaw_eq_runParserPrefix
    fastByLineLiftRaw fastSetFields fastIsUdWithOperand fastIsLongScalar
    liftDialect
    (fun s hs => fastByLineRawFor_bind_allUsed_eq liftDialect s hs)
    fastSetFields_eq fastIsUdWithOperand_eq fastIsLongScalar_eq
    bs pos

/-! ## Section 1: Unboxed Legacy Head Spec & `afterHead_lift_legacy_eq` -/

/-- Specification `Head` represented by unboxed scalar prefix state `(rexByte, p66, lock, rp)`. -/
def mkLegacyHead (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) : Head :=
  { Head.empty with prefix66 := p66, lock := lock, rep := rp }.withRex rexByte.toBitVec

/-- Specification `Head` after parsing a map-0 or map-1 legacy opcode byte `op`. -/
def mkLegacyOpHead (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op : UInt8) : Head :=
  { mkLegacyHead rexByte p66 lock rp with map := map, opcode := op.toBitVec }

@[inline] def rexFlag (u : UInt8) : Bool := (u &&& 0x40) != 0
@[inline] def rexW (u : UInt8) : Bool := (u &&& 0x08) != 0
@[inline] def rexR (u : UInt8) : Nat := ((u &&& 0x04) <<< 1).toNat
@[inline] def rexX (u : UInt8) : Nat := ((u &&& 0x02) <<< 2).toNat
@[inline] def rexB (u : UInt8) : Nat := ((u &&& 0x01) <<< 3).toNat

private theorem rexFlag_eq (u : UInt8) : rexFlag u = Bits.bit u.toBitVec 6 := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem rexW_eq (u : UInt8) : rexW u = Bits.bit u.toBitVec 3 := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem rexR_eq (u : UInt8) : rexR u = 8 * Bits.field u.toBitVec 2 1 := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem rexX_eq (u : UInt8) : rexX u = 8 * Bits.field u.toBitVec 1 1 := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem rexB_eq (u : UInt8) : rexB u = 8 * Bits.field u.toBitVec 0 1 := by
  cases u with | ofBitVec bv => revert bv; decide

private theorem rexR_le (u : UInt8) : rexR u ≤ 8 := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem rexX_le (u : UInt8) : rexX u ≤ 8 := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem rexB_le (u : UInt8) : rexB u ≤ 8 := by
  cases u with | ofBitVec bv => revert bv; decide

@[inline] def fastOpSize (rexByte : UInt8) (p66 : Bool) : Size16Up :=
  if rexW rexByte then .b64 else if p66 then .b16 else .b32

@[inline] def fastStackOpSize (rexByte : UInt8) (p66 : Bool) : Size16Up :=
  if p66 && !rexW rexByte then .b16 else .b64

@[inline] def fastOpSizeOrByte (rexByte : UInt8) (p66 : Bool) (op : UInt8) : Size :=
  if (op &&& 1) != 0 then (fastOpSize rexByte p66).size else .b8

private theorem u8_bit0_eq (u : UInt8) : ((u &&& 1) != 0) = Bits.bit u.toBitVec 0 := by
  cases u with | ofBitVec bv => revert bv; decide

private theorem fastStackOpSize_eq (rexByte : UInt8) (p66 : Bool) :
    fastStackOpSize rexByte p66 =
      let sz := fastOpSize rexByte p66
      if sz == .b32 then .b64 else sz := by
  unfold fastStackOpSize fastOpSize
  cases rexW rexByte <;> cases p66 <;> rfl

private theorem parser_bind_assoc {α β γ : Type} (p : Parser α) (f : α → Parser β) (g : β → Parser γ) :
    (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | ret a => rfl
  | invalid => rfl
  | tooLong => rfl
  | unmodelled => rfl
  | mayReject d r ih => simp [Parser.bind, ih]
  | reserved d r ih => simp [Parser.bind, ih]
  | next k ih => simp only [Parser.bind]; congr 1; funext b; exact ih b

private theorem fastRunParser_bind_invalid {α β : Type} (rem : Nat) (p : Parser α)
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (p.bind (fun _ => (Parser.invalid : Parser β))) bs off consumed = none := by
  induction rem generalizing p off consumed with
  | zero => cases p <;> rfl
  | succ rem' ih =>
    cases p with
    | next k =>
      simp only [Parser.bind, fastRunParser]
      split
      · exact ih (k bs[off].toBitVec) (off + 1) (consumed + 1)
      · rfl
    | _ => rfl

/-- Post-`byLine` finalizer for `fastRunParser`. -/
def finishDecode (x : Instr × DecodeState) : Parser Instr :=
  (DecodeM.reservedIf .scalarVexLength x.2.head.isLongScalar x.2).bind fun _ => .ret x.1

private theorem finishDecode_legacy (i : Instr) (s : DecodeState)
    (henc : s.head.encoding = .legacy) :
    finishDecode (i, s) = .ret i := by
  unfold finishDecode DecodeM.reservedIf Head.isLongScalar
  simp [henc, Parser.bind, Pure.pure]

private theorem mkLegacyOpHead_setFields (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op : UInt8) :
    (mkLegacyOpHead rexByte p66 lock rp map op).setFields =
      if lock then [.lock] else [] := by
  rw [← fastSetFields_eq]
  cases lock <;> rfl

theorem afterHead_lift_legacy_eq
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op : UInt8)
    (hvalid : map = 0 ∨ (map = 1 ∧ op ≠ 1 ∧ op ≠ 0xB9 ∧ op ≠ 0xFF))
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    let h := mkLegacyOpHead rexByte p66 lock rp map op
    fastRunParser rem (afterHead liftDialect h) bs off consumed =
      fastRunParser rem
        ((byLine ⟨liftDialect, h, .unscaled, none, if lock then [.lock] else []⟩).bind
          finishDecode)
        bs off consumed := by
  intro h
  have h1 := (fastAfterHeadAt_eq_for byLine fastSetFields fastIsUdWithOperand fastIsLongScalar
    liftDialect (fun _ _ => rfl) fastSetFields_eq fastIsUdWithOperand_eq fastIsLongScalar_eq
    h rem bs off consumed).symm
  rw [h1]
  have hud : fastIsUdWithOperand h = false := by
    unfold fastIsUdWithOperand
    rcases hvalid with rfl | ⟨rfl, _, hne1, hne2⟩
    · rfl
    · have h1' : (op.toBitVec == 0xB9#8) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply hne1; exact UInt8.eq_of_toBitVec_eq heq
      have h2' : (op.toBitVec == 0xFF#8) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply hne2; exact UInt8.eq_of_toBitVec_eq heq
      simp [h, mkLegacyOpHead, mkLegacyHead, Head.withRex, Head.empty, h1', h2']
  have hsf : fastSetFields h = if lock then [.lock] else [] := by
    rw [fastSetFields_eq]; exact mkLegacyOpHead_setFields rexByte p66 lock rp map op
  have hi64 : (DialectConfig.ofDialect liftDialect).isIntel64 = true := rfl
  have hclwb : (DialectConfig.ofDialect liftDialect).hasClwb = false := rfl
  have hcfgd : (DialectConfig.ofDialect liftDialect).dialect = liftDialect := rfl
  unfold fastAfterHeadAt
  rw [hud, hi64, hclwb]
  simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  have hfin : ∀ p : Parser (Instr × DecodeState),
      fastRunParserDecodeM fastIsLongScalar rem p bs off consumed =
        fastRunParser rem (p.bind finishDecode) bs off consumed := fun p => by
    rw [fastRunParserDecodeM_eq fastIsLongScalar fastIsLongScalar_eq]
    congr 1
    rw [parser_bind_assoc]
    congr 1; funext x
    unfold finishDecode
    rw [parser_bind_assoc]; rfl
  cases hop1 : (h.opcode.toNat == 1) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hsf, hcfgd]
    exact hfin _
  | true =>
    simp only [↓reduceIte]
    rcases hvalid with rfl | ⟨rfl, hne1, _, _⟩
    · unfold fastAfterHeadCold0F01
      simp only [h, mkLegacyOpHead, mkLegacyHead, Head.withRex, Head.empty, hcfgd]
      rw [← hsf]; exact hfin _
    · exfalso; apply hne1
      have hto : op.toBitVec.toNat = (1 : UInt8).toBitVec.toNat := by
        have : (op.toNat == 1) = true := hop1
        exact beq_iff_eq.mp this
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hto)

/-! ## Section 2: Row Isolation Lemmas for `linesByByte` / `candidates` -/

private theorem linesByByte_getD (op : Nat) (hop : op < 256) :
    linesByByte.getD op [] =
      lines.filter fun l => l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count := by
  unfold linesByByte
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hop]
  rfl

private theorem list_filter_append_all_false {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.all (fun x => !p x) = true) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [h.1, ih h.2]

private theorem list_filter_of_all_disjoint (p q : Line → Bool) (ls : List Line)
    (h : ls.all q = true) (himp : ∀ l, q l = true → p l = false) : ls.filter p = [] := by
  apply list_filter_append_all_false
  rw [List.all_eq_true] at h ⊢
  intro l hl
  rw [himp l (h l hl)]; rfl

private def isEscape (e : Nat) (l : Line) : Bool := l.first / 256 == e
private def notEscape (e : Nat) (l : Line) : Bool := l.first / 256 != e
private def inRow (e r : Nat) (l : Line) : Bool :=
  l.first / 256 == e && l.first % 256 / 16 == r && l.first % 256 + l.count ≤ᵇ 16 * (r + 1)

private theorem all_x87_ge_D8 : x87EscapeLines.all (fun l => 0xD8 ≤ᵇ l.first % 256) = true := by
  simp only [x87EscapeLines, List.all_append]; decide

private theorem all_non_map0 :
    (map0FLines ++ map0F38Lines ++ map0F3ALines ++ map4Lines ++ map5Lines ++ map6Lines ++ map7Lines).all
      (notEscape 0) = true := by
  simp only [map0FLines, map0F38Lines, map0F3ALines, map4Lines, map5Lines, map6Lines, map7Lines,
    List.all_append]
  decide

private theorem all_non_map0F :
    (oneByteLines ++ x87EscapeLines ++ map0F38Lines ++ map0F3ALines ++ map4Lines ++ map5Lines ++
      map6Lines ++ map7Lines).all (notEscape 0x0F) = true := by
  simp only [oneByteLines, x87EscapeLines, map0F38Lines, map0F3ALines, map4Lines, map5Lines,
    map6Lines, map7Lines, List.all_append]
  decide

private theorem oneByte_rows_ok :
    row0x.all (inRow 0 0) = true ∧ row1x.all (inRow 0 1) = true ∧
    row2x.all (inRow 0 2) = true ∧ row3x.all (inRow 0 3) = true ∧
    row4x.all (inRow 0 4) = true ∧ row5x.all (inRow 0 5) = true ∧
    row6x.all (inRow 0 6) = true ∧ row7x.all (inRow 0 7) = true ∧
    row8x.all (inRow 0 8) = true ∧ row9x.all (inRow 0 9) = true ∧
    rowAx.all (inRow 0 10) = true ∧ rowBx.all (inRow 0 11) = true ∧
    rowCx.all (inRow 0 12) = true ∧ rowDx.all (inRow 0 13) = true ∧
    rowEx.all (inRow 0 14) = true ∧ rowFx.all (inRow 0 15) = true := by
  decide

private theorem map0F_rows_ok :
    row0F0x.all (inRow 0x0F 0) = true ∧ row0F1x.all (inRow 0x0F 1) = true ∧
    row0F2x.all (inRow 0x0F 2) = true ∧ row0F3x.all (inRow 0x0F 3) = true ∧
    row0F4x.all (inRow 0x0F 4) = true ∧ row0F5x.all (inRow 0x0F 5) = true ∧
    row0F6x.all (inRow 0x0F 6) = true ∧ row0F7x.all (inRow 0x0F 7) = true ∧
    row0F8x.all (inRow 0x0F 8) = true ∧ row0F9x.all (inRow 0x0F 9) = true ∧
    row0FAx.all (inRow 0x0F 10) = true ∧ row0FBx.all (inRow 0x0F 11) = true ∧
    row0FCx.all (inRow 0x0F 12) = true ∧ row0FDx.all (inRow 0x0F 13) = true ∧
    row0FEx.all (inRow 0x0F 14) = true ∧ row0FFx.all (inRow 0x0F 15) = true := by
  decide

private def lineFits (e op : Nat) (l : Line) : Bool :=
  (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) && (l.first / 256 == e)

private theorem candidates_eq_filter_flatMap (h : Head) (e : Nat)
    (he : h.opcodeKey / 256 = e) :
    candidates h (linesByByte.getD h.opcode.toNat []) =
      (lines.filter (lineFits e h.opcode.toNat)).flatMap fun l =>
        (l.variants.filter (·.encoding == h.encoding)).map fun v => (v, l.read) := by
  unfold candidates
  rw [linesByByte_getD h.opcode.toNat h.opcode.isLt, he]
  dsimp only
  rw [List.filter_filter]
  congr 2; funext l
  simp only [lineFits, Bool.and_comm]

private theorem filter_inRow_ne (e r op : Nat) (ls : List Line)
    (hall : ls.all (inRow e r) = true) (hne : op / 16 ≠ r) :
    ls.filter (lineFits e op) = [] := by
  apply list_filter_of_all_disjoint _ (inRow e r) ls hall
  intro l hl
  simp only [inRow, Bool.and_eq_true, beq_iff_eq, X86.Compare.le, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨_, hr⟩, hhi⟩
  apply Bool.eq_false_iff.mpr
  intro hf
  simp only [lineFits, Bool.and_eq_true, X86.Compare.le, X86.Compare.lt, decide_eq_true_eq,
    beq_iff_eq] at hf
  rcases hf with ⟨⟨hlo, hlt⟩, _⟩
  omega

private theorem filter_notEscape (e op : Nat) (ls : List Line)
    (hall : ls.all (notEscape e) = true) :
    ls.filter (lineFits e op) = [] := by
  apply list_filter_of_all_disjoint _ (notEscape e) ls hall
  intro l hl
  simp only [notEscape, bne_iff_ne, ne_eq] at hl
  unfold lineFits
  simp [beq_eq_false_iff_ne.mpr hl]

private theorem filter_x87_lt_D8 (op : Nat) (hlt : op < 0xD8) :
    x87EscapeLines.filter (lineFits 0 op) = [] := by
  apply list_filter_of_all_disjoint _ (fun l => 0xD8 ≤ᵇ l.first % 256) x87EscapeLines all_x87_ge_D8
  intro l hl
  simp only [X86.Compare.le, decide_eq_true_eq] at hl
  apply Bool.eq_false_iff.mpr
  intro hf
  simp only [lineFits, Bool.and_eq_true, X86.Compare.le, decide_eq_true_eq] at hf
  omega

private def oneByteRow : Nat → List Line
  | 0 => row0x | 1 => row1x | 2 => row2x | 3 => row3x
  | 4 => row4x | 5 => row5x | 6 => row6x | 7 => row7x
  | 8 => row8x | 9 => row9x | 10 => rowAx | 11 => rowBx
  | 12 => rowCx | 13 => rowDx | 14 => rowEx | _ => rowFx

private def map0FRow : Nat → List Line
  | 0 => row0F0x | 1 => row0F1x | 2 => row0F2x | 3 => row0F3x
  | 4 => row0F4x | 5 => row0F5x | 6 => row0F6x | 7 => row0F7x
  | 8 => row0F8x | 9 => row0F9x | 10 => row0FAx | 11 => row0FBx
  | 12 => row0FCx | 13 => row0FDx | 14 => row0FEx | _ => row0FFx

private theorem oneByteLines_filter_row (r op : Nat) (hr : op / 16 = r) (hrop : r < 16) :
    oneByteLines.filter (lineFits 0 op) = (oneByteRow r).filter (lineFits 0 op) := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc, hd, he, hf⟩ := oneByte_rows_ok
  unfold oneByteLines
  simp only [List.filter_append]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r' <;>
    try omega
  all_goals
    simp only [oneByteRow]
    repeat (first
      | rw [filter_inRow_ne 0 0 op row0x h0 (by omega)]
      | rw [filter_inRow_ne 0 1 op row1x h1 (by omega)]
      | rw [filter_inRow_ne 0 2 op row2x h2 (by omega)]
      | rw [filter_inRow_ne 0 3 op row3x h3 (by omega)]
      | rw [filter_inRow_ne 0 4 op row4x h4 (by omega)]
      | rw [filter_inRow_ne 0 5 op row5x h5 (by omega)]
      | rw [filter_inRow_ne 0 6 op row6x h6 (by omega)]
      | rw [filter_inRow_ne 0 7 op row7x h7 (by omega)]
      | rw [filter_inRow_ne 0 8 op row8x h8 (by omega)]
      | rw [filter_inRow_ne 0 9 op row9x h9 (by omega)]
      | rw [filter_inRow_ne 0 10 op rowAx ha (by omega)]
      | rw [filter_inRow_ne 0 11 op rowBx hb (by omega)]
      | rw [filter_inRow_ne 0 12 op rowCx hc (by omega)]
      | rw [filter_inRow_ne 0 13 op rowDx hd (by omega)]
      | rw [filter_inRow_ne 0 14 op rowEx he (by omega)]
      | rw [filter_inRow_ne 0 15 op rowFx hf (by omega)])
    simp only [List.nil_append, List.append_nil]

private theorem map0FLines_filter_row (r op : Nat) (hr : op / 16 = r) (hrop : r < 16) :
    map0FLines.filter (lineFits 0x0F op) = (map0FRow r).filter (lineFits 0x0F op) := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc, hd, he, hf⟩ := map0F_rows_ok
  unfold map0FLines
  simp only [List.filter_append]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r' <;>
    try omega
  all_goals
    simp only [map0FRow]
    repeat (first
      | rw [filter_inRow_ne 0x0F 0 op row0F0x h0 (by omega)]
      | rw [filter_inRow_ne 0x0F 1 op row0F1x h1 (by omega)]
      | rw [filter_inRow_ne 0x0F 2 op row0F2x h2 (by omega)]
      | rw [filter_inRow_ne 0x0F 3 op row0F3x h3 (by omega)]
      | rw [filter_inRow_ne 0x0F 4 op row0F4x h4 (by omega)]
      | rw [filter_inRow_ne 0x0F 5 op row0F5x h5 (by omega)]
      | rw [filter_inRow_ne 0x0F 6 op row0F6x h6 (by omega)]
      | rw [filter_inRow_ne 0x0F 7 op row0F7x h7 (by omega)]
      | rw [filter_inRow_ne 0x0F 8 op row0F8x h8 (by omega)]
      | rw [filter_inRow_ne 0x0F 9 op row0F9x h9 (by omega)]
      | rw [filter_inRow_ne 0x0F 10 op row0FAx ha (by omega)]
      | rw [filter_inRow_ne 0x0F 11 op row0FBx hb (by omega)]
      | rw [filter_inRow_ne 0x0F 12 op row0FCx hc (by omega)]
      | rw [filter_inRow_ne 0x0F 13 op row0FDx hd (by omega)]
      | rw [filter_inRow_ne 0x0F 14 op row0FEx he (by omega)]
      | rw [filter_inRow_ne 0x0F 15 op row0FFx hf (by omega)])
    simp only [List.nil_append, List.append_nil]

theorem candidates_map0_row (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (r : Nat) (hr : op.toNat / 16 = r) (hnotx87 : op.toNat < 0xD8 ∨ 0xE0 ≤ op.toNat) :
    let h := mkLegacyOpHead rexByte p66 lock rp 0 op
    candidates h (linesByByte.getD h.opcode.toNat []) =
      ((oneByteRow r).filter (lineFits 0 op.toNat)).flatMap fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read) := by
  intro h
  have hop : op.toNat < 256 := op.toBitVec.isLt
  have he : h.opcodeKey / 256 = 0 := by rw [opcodeKey_div256]; rfl
  rw [candidates_eq_filter_flatMap h 0 he]
  have hfl : lines.filter (lineFits 0 op.toNat) = (oneByteRow r).filter (lineFits 0 op.toNat) := by
    have hlines : lines = oneByteLines ++ x87EscapeLines ++
        (map0FLines ++ map0F38Lines ++ map0F3ALines ++ map4Lines ++ map5Lines ++ map6Lines ++ map7Lines) := by
      simp [lines, List.append_assoc]
    rw [hlines, List.filter_append, List.filter_append,
        filter_notEscape 0 op.toNat _ all_non_map0, List.append_nil]
    have hx87 : x87EscapeLines.filter (lineFits 0 op.toNat) = [] := by
      rcases hnotx87 with hlt | hge
      · exact filter_x87_lt_D8 op.toNat hlt
      · have hx87_hi : x87EscapeLines.all (fun l => l.first % 256 + l.count ≤ᵇ 0xE0) = true := by
          simp only [x87EscapeLines, List.all_append]; decide
        apply list_filter_of_all_disjoint _ _ x87EscapeLines hx87_hi
        intro l hl
        simp only [X86.Compare.le, decide_eq_true_eq] at hl
        apply Bool.eq_false_iff.mpr
        intro hf
        simp only [lineFits, Bool.and_eq_true, X86.Compare.lt, decide_eq_true_eq] at hf
        omega
    rw [hx87, List.append_nil, oneByteLines_filter_row r op.toNat hr (by omega)]
  change (lines.filter (lineFits 0 op.toNat)).flatMap _ = _
  rw [hfl]; rfl

theorem candidates_map1_row (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (r : Nat) (hr : op.toNat / 16 = r) :
    let h := mkLegacyOpHead rexByte p66 lock rp 1 op
    candidates h (linesByByte.getD h.opcode.toNat []) =
      ((map0FRow r).filter (lineFits 0x0F op.toNat)).flatMap fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read) := by
  intro h
  have hop : op.toNat < 256 := op.toBitVec.isLt
  have he : h.opcodeKey / 256 = 0x0F := by rw [opcodeKey_div256]; rfl
  rw [candidates_eq_filter_flatMap h 0x0F he]
  have hfl : lines.filter (lineFits 0x0F op.toNat) = (map0FRow r).filter (lineFits 0x0F op.toNat) := by
    have hall : (oneByteLines ++ x87EscapeLines).all (notEscape 0x0F) = true ∧
        (map0F38Lines ++ map0F3ALines ++ map4Lines ++ map5Lines ++ map6Lines ++ map7Lines).all
          (notEscape 0x0F) = true := by
      have h := all_non_map0F
      simp only [List.all_append, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩,
        ⟨⟨⟨⟨⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩⟩
    have hlines : lines = (oneByteLines ++ x87EscapeLines) ++ map0FLines ++
        (map0F38Lines ++ map0F3ALines ++ map4Lines ++ map5Lines ++ map6Lines ++ map7Lines) := by
      simp [lines, List.append_assoc]
    rw [hlines, List.filter_append, List.filter_append,
        filter_notEscape 0x0F op.toNat _ hall.1,
        filter_notEscape 0x0F op.toNat _ hall.2,
        List.nil_append, List.append_nil,
        map0FLines_filter_row r op.toNat hr (by omega)]
  change (lines.filter (lineFits 0x0F op.toNat)).flatMap _ = _
  rw [hfl]; rfl

/-! ## Section 3: Unboxed Primitives & Direct `ByteArray` Operand Readers -/

@[inline] def fastGpr (n : Nat) : Gpr :=
  match n with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8  | 9 => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

private theorem fastGpr_eq (n : Nat) (hn : n < 16) : fastGpr n = Gpr.ofNumber n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    first | rfl | omega

@[inline] def fastReg8 (rex : Bool) (n : Nat) : Reg .b8 :=
  if rex then .low (fastGpr n)
  else match n with
  | 4 => .high .ah | 5 => .high .ch | 6 => .high .dh | 7 => .high .bh
  | _ => .low (fastGpr n)

@[inline] def fastReg (sz : Size) (rex : Bool) (n : Nat) : Reg sz :=
  match sz with
  | .b8 => fastReg8 rex n
  | .b16 => .low (fastGpr n)
  | .b32 => .low (fastGpr n)
  | .b64 => .low (fastGpr n)

private theorem fastReg8_eq (rex : Bool) (n : Nat) (hn : n < 16) :
    fastReg8 rex n =
      ((if rex then none else List.lookup n [(4, HighByte.ah), (5, .ch), (6, .dh), (7, .bh)]).map .high).getD
        (.low (Gpr.ofNumber n)) := by
  cases rex <;>
    (rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
      first | rfl | omega)

@[inline] def fastCond (n : Nat) : Cond :=
  match n with
  | 0 => .overflow | 1 => .noOverflow | 2 => .below | 3 => .aboveOrEqual
  | 4 => .equal | 5 => .notEqual | 6 => .belowOrEqual | 7 => .above
  | 8 => .negative | 9 => .nonNegative | 10 => .parityEven | 11 => .parityOdd
  | 12 => .less | 13 => .greaterOrEqual | 14 => .lessOrEqual | _ => .greater

private theorem fastCond_eq (n : Nat) (hn : n < 16) : fastCond n = Field.condOf n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    first | rfl | omega

@[inline] def fastScale (u : UInt8) : Scale :=
  match (u >>> 6).toNat with
  | 0 => .x1 | 1 => .x2 | 2 => .x4 | _ => .x8

private theorem u8_mod_eq (u : UInt8) : (u >>> 6).toNat = modOf u.toBitVec := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem u8_reg_eq (u : UInt8) : ((u >>> 3) &&& 7).toNat = regOf u.toBitVec := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem u8_rm_eq (u : UInt8) : (u &&& 7).toNat = rmOf u.toBitVec := by
  cases u with | ofBitVec bv => revert bv; decide
private theorem u8_lo4_eq (u : UInt8) : (u &&& 15).toNat = Bits.field u.toBitVec 0 4 := by
  cases u with | ofBitVec bv => revert bv; decide

private theorem fastScale_eq (u : UInt8) :
    fastScale u = DecodeM.byTwoBits u.toBitVec 6 Scale.x1 .x2 .x4 .x8 := by
  unfold fastScale DecodeM.byTwoBits
  rw [u8_mod_eq]
  have hlt : modOf u.toBitVec < 4 := (Bits.slice u.toBitVec 6 2).isLt
  change (match modOf u.toBitVec with | 0 => Scale.x1 | 1 => .x2 | 2 => .x4 | _ => .x8) =
    [Scale.x1, .x2, .x4].getD (modOf u.toBitVec) .x8
  generalize modOf u.toBitVec = m at hlt ⊢
  rcases m with _ | _ | _ | _ | n <;> first | rfl | omega

/-! ### Unboxed little-endian integer readers & sign-extenders (zero `Int`/bignum allocation) -/

@[inline] def readU16 (b0 b1 : UInt8) : UInt16 :=
  b0.toUInt16 ||| (b1.toUInt16 <<< 8)

@[inline] def readU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

@[inline] def readU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

@[inline] def sext8to16 (b : UInt8) : Bits 16 :=
  (if b ≥ 0x80 then (0xFF00 : UInt16) ||| b.toUInt16 else b.toUInt16).toBitVec

@[inline] def sext8to32 (b : UInt8) : Bits 32 :=
  (if b ≥ 0x80 then (0xFFFFFF00 : UInt32) ||| b.toUInt32 else b.toUInt32).toBitVec

@[inline] def sext8to64 (b : UInt8) : Bits 64 :=
  (if b ≥ 0x80 then (0xFFFFFFFFFFFFFF00 : UInt64) ||| b.toUInt64 else b.toUInt64).toBitVec

@[inline] def sext32to64 (v : UInt32) : Bits 64 :=
  (if v ≥ 0x80000000 then (0xFFFFFFFF00000000 : UInt64) ||| v.toUInt64 else v.toUInt64).toBitVec

private theorem sext8to16_eq (b : UInt8) :
    sext8to16 b = Bits.zext 16 (Bits.sext 64 b.toBitVec) := by
  cases b with | ofBitVec bv => revert bv; decide

private theorem sext8to32_eq (b : UInt8) :
    sext8to32 b = Bits.zext 32 (Bits.sext 64 b.toBitVec) := by
  cases b with | ofBitVec bv => revert bv; decide

private theorem sext8to64_eq (b : UInt8) :
    sext8to64 b = Bits.sext 64 b.toBitVec := by
  cases b with | ofBitVec bv => revert bv; decide

private theorem nat_or_shift_eq_add : ∀ {k a b : Nat}, a < 2 ^ k → a ||| (b <<< k) = a + b * 2 ^ k
  | 0, a, b, ha => by
    have : a = 0 := by omega
    subst this; simp
  | k + 1, a, b, ha => by
    have hdiv : (a ||| b <<< (k + 1)) / 2 = (a + b * 2 ^ (k + 1)) / 2 := by
      have hsr : ∀ x : Nat, x / 2 = x >>> 1 := fun x => by simp [Nat.shiftRight_eq_div_pow]
      have hdiv1 : (a ||| b <<< (k + 1)) / 2 = (a / 2) ||| (b <<< k) := by
        rw [hsr, Nat.shiftRight_or_distrib, ← hsr]
        congr 1
        rw [← hsr, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ,
          ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
      have hdiv2 : (a + b * 2 ^ (k + 1)) / 2 = a / 2 + b * 2 ^ k := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by omega)]
      rw [hdiv1, hdiv2]
      exact nat_or_shift_eq_add (k := k) (by rw [Nat.pow_succ] at ha; omega)
    have hmod : (a ||| b <<< (k + 1)) % 2 = (a + b * 2 ^ (k + 1)) % 2 := by
      have htb : (a ||| b <<< (k + 1)).testBit 0 = a.testBit 0 := by simp
      rw [Nat.testBit_zero, Nat.testBit_zero] at htb
      have h1 : (a ||| b <<< (k + 1)) % 2 = a % 2 := by
        have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
        have hb2 : (a ||| b <<< (k + 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
        by_cases h0 : a % 2 = 1
        · simp only [h0, decide_true, decide_eq_true_eq] at htb; omega
        · have h0' : a % 2 = 0 := by omega
          rw [h0'] at htb
          have hf : decide ((a ||| b <<< (k + 1)) % 2 = 1) = false := htb
          rw [decide_eq_false_iff_not] at hf; omega
      have h2 : (a + b * 2 ^ (k + 1)) % 2 = a % 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      rw [h1, h2]
    have hx := Nat.div_add_mod (a ||| b <<< (k + 1)) 2
    have hy := Nat.div_add_mod (a + b * 2 ^ (k + 1)) 2
    omega

private theorem sext32to64_eq (v : UInt32) :
    sext32to64 v = Bits.sext 64 v.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  unfold sext32to64 Bits.sext
  have hmsb : v.toBitVec.msb = decide (0x80000000 ≤ v.toNat) := by
    rw [BitVec.msb_eq_decide]
    change decide (2 ^ 31 ≤ v.toNat) = decide (0x80000000 ≤ v.toNat)
    rfl
  rw [BitVec.toNat_signExtend]
  simp only [BitVec.toNat_setWidth, hmsb]
  by_cases hge : (0x80000000 : UInt32) ≤ v
  · have hge' : 0x80000000 ≤ v.toNat := hge
    simp only [ge_iff_le, hge, ↓reduceIte, hge', decide_true]
    change ((0xFFFFFFFF00000000 : UInt64) ||| v.toUInt64).toNat = _
    rw [UInt64.toNat_or, UInt32.toNat_toUInt64, Nat.or_comm]
    have hmask : (0xFFFFFFFF00000000 : UInt64).toNat = (2 ^ 32 - 1) <<< 32 := by decide
    rw [hmask, nat_or_shift_eq_add (k := 32) hv]
    have hvbt : v.toBitVec.toNat = v.toNat := rfl
    rw [hvbt, Nat.mod_eq_of_lt (by omega)]
  · have hlt' : v.toNat < 0x80000000 := by
      have : ¬(0x80000000 ≤ v.toNat) := hge
      omega
    simp only [ge_iff_le, hge, ↓reduceIte, show decide (0x80000000 ≤ v.toNat) = false by
      rw [decide_eq_false_iff_not]; omega]
    change v.toUInt64.toNat = v.toBitVec.toNat % 2 ^ 64
    have hvbt : v.toBitVec.toNat = v.toNat := rfl
    rw [UInt32.toNat_toUInt64, hvbt, Nat.mod_eq_of_lt (by omega)]

private theorem readU16_eq (b0 b1 : UInt8) :
    (readU16 b0 b1).toBitVec = Bits.ofBytes 16 [b0.toBitVec, b1.toBitVec] := by
  apply BitVec.eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  change (b0.toUInt16 ||| (b1.toUInt16 <<< 8)).toNat = _
  rw [UInt16.toNat_or, UInt8.toNat_toUInt16, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16]
  have hsh : (b1.toNat <<< ((8 : UInt16).toNat % 16)) % 2 ^ 16 = b1.toNat <<< 8 := by
    have : (8 : UInt16).toNat % 16 = 8 := rfl
    rw [this, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsh, nat_or_shift_eq_add (k := 8) (by omega)]
  simp [Bits.ofBytes, Bits.ofList, Bits.ofNat, Bits.toNat, BitVec.toNat_ofNat]; omega

private theorem readU32_eq (b0 b1 b2 b3 : UInt8) :
    (readU32 b0 b1 b2 b3).toBitVec =
      Bits.ofBytes 32 [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec] := by
  apply BitVec.eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hsh : ∀ (u : UInt8) (k : UInt32), k.toNat ≤ 24 →
      (u.toUInt32 <<< k).toNat = u.toNat <<< k.toNat := fun u k hk => by
    have hu : u.toNat < 256 := u.toBitVec.isLt
    have hpow : 2 ^ k.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hk
    have hmul : u.toNat * 2 ^ k.toNat < 2 ^ 32 := by
      calc u.toNat * 2 ^ k.toNat ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) hpow
        _ < 2 ^ 32 := by decide
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (by omega : k.toNat < 32),
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hmul
  change (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toNat = _
  repeat rw [UInt32.toNat_or]
  rw [UInt8.toNat_toUInt32, hsh b1 8 (by decide), hsh b2 16 (by decide), hsh b3 24 (by decide)]
  change b0.toNat ||| b1.toNat <<< 8 ||| b2.toNat <<< 16 ||| b3.toNat <<< 24 = _
  rw [nat_or_shift_eq_add (k := 8) (by omega),
      nat_or_shift_eq_add (k := 16) (by omega),
      nat_or_shift_eq_add (k := 24) (by omega)]
  simp [Bits.ofBytes, Bits.ofList, Bits.ofNat, Bits.toNat, BitVec.toNat_ofNat]; omega

private theorem readU64_eq (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (readU64 b0 b1 b2 b3 b4 b5 b6 b7).toBitVec =
      Bits.ofBytes 64 [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec,
                       b4.toBitVec, b5.toBitVec, b6.toBitVec, b7.toBitVec] := by
  apply BitVec.eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  have hsh : ∀ (u : UInt8) (k : UInt64), k.toNat ≤ 56 →
      (u.toUInt64 <<< k).toNat = u.toNat <<< k.toNat := fun u k hk => by
    have hu : u.toNat < 256 := u.toBitVec.isLt
    have hpow : 2 ^ k.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hk
    have hmul : u.toNat * 2 ^ k.toNat < 2 ^ 64 := by
      calc u.toNat * 2 ^ k.toNat ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) hpow
        _ < 2 ^ 64 := by decide
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by omega : k.toNat < 64),
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hmul
  change (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
          (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)).toNat = _
  repeat rw [UInt64.toNat_or]
  rw [UInt8.toNat_toUInt64, hsh b1 8 (by decide), hsh b2 16 (by decide), hsh b3 24 (by decide),
      hsh b4 32 (by decide), hsh b5 40 (by decide), hsh b6 48 (by decide), hsh b7 56 (by decide)]
  change b0.toNat ||| b1.toNat <<< 8 ||| b2.toNat <<< 16 ||| b3.toNat <<< 24 |||
         b4.toNat <<< 32 ||| b5.toNat <<< 40 ||| b6.toNat <<< 48 ||| b7.toNat <<< 56 = _
  rw [nat_or_shift_eq_add (k := 8) (by omega),
      nat_or_shift_eq_add (k := 16) (by omega),
      nat_or_shift_eq_add (k := 24) (by omega),
      nat_or_shift_eq_add (k := 32) (by omega),
      nat_or_shift_eq_add (k := 40) (by omega),
      nat_or_shift_eq_add (k := 48) (by omega),
      nat_or_shift_eq_add (k := 56) (by omega)]
  simp [Bits.ofBytes, Bits.ofList, Bits.ofNat, Bits.toNat, BitVec.toNat_ofNat]; omega

private theorem zext_sext_self (n : Nat) (hn : n ≤ 64) (x : Bits n) :
    Bits.zext n (Bits.sext 64 x) = x := by
  unfold Bits.zext Bits.sext
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, ↓reduceIte]
  have h64 : i < 64 := by omega
  simp [h64, hi]

private theorem zext64_sext64 (x : Bits 64) : Bits.zext 64 x = x := by
  unfold Bits.zext; simp

/-! ### Direct CPS ByteArray Immediate & Memory Readers -/

@[inline] def fastSigned8 {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits 64 → Nat → Nat → Nat → Option α) : Option α :=
  match rem with
  | 0 => none
  | rem' + 1 =>
    if h : off < bs.size then
      k (sext8to64 bs[off]) rem' (off + 1) (consumed + 1)
    else none

@[inline] def fastSigned32 {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits 64 → Nat → Nat → Nat → Option α) : Option α :=
  match rem with
  | 0 | 1 | 2 | 3 => none
  | rem' + 4 =>
    if h : off + 3 < bs.size then
      let v := readU32 (bs[off]'(by omega)) (bs[off + 1]'(by omega)) (bs[off + 2]'(by omega)) bs[off + 3]
      k (sext32to64 v) rem' (off + 4) (consumed + 4)
    else none

@[inline] def fastImm8 {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits 8 → Nat → Nat → Nat → Option α) : Option α :=
  match rem with
  | 0 => none
  | rem' + 1 =>
    if h : off < bs.size then
      k bs[off].toBitVec rem' (off + 1) (consumed + 1)
    else none

@[inline] def fastU16 {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits 16 → Nat → Nat → Nat → Option α) : Option α :=
  match rem with
  | 0 | 1 => none
  | rem' + 2 =>
    if h : off + 1 < bs.size then
      k (readU16 (bs[off]'(by omega)) bs[off + 1]).toBitVec rem' (off + 2) (consumed + 2)
    else none

@[inline] def fastU32 {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits 32 → Nat → Nat → Nat → Option α) : Option α :=
  match rem with
  | 0 | 1 | 2 | 3 => none
  | rem' + 4 =>
    if h : off + 3 < bs.size then
      let v := readU32 (bs[off]'(by omega)) (bs[off + 1]'(by omega)) (bs[off + 2]'(by omega)) bs[off + 3]
      k v.toBitVec rem' (off + 4) (consumed + 4)
    else none

@[inline] def fastU64 {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits 64 → Nat → Nat → Nat → Option α) : Option α :=
  match rem with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => none
  | rem' + 8 =>
    if h : off + 7 < bs.size then
      let v := readU64 (bs[off]'(by omega)) (bs[off + 1]'(by omega))
                       (bs[off + 2]'(by omega)) (bs[off + 3]'(by omega))
                       (bs[off + 4]'(by omega)) (bs[off + 5]'(by omega))
                       (bs[off + 6]'(by omega)) bs[off + 7]
      k v.toBitVec rem' (off + 8) (consumed + 8)
    else none

@[inline] def fastImm {α : Type} (sz : Size) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits sz.bits → Nat → Nat → Nat → Option α) : Option α :=
  match sz with
  | .b8 => fastImm8 rem bs off consumed k
  | .b16 => fastU16 rem bs off consumed k
  | .b32 => fastU32 rem bs off consumed k
  | .b64 => fastSigned32 rem bs off consumed k

@[inline] def fastSignedImm8 {α : Type} (sz : Size) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits sz.bits → Nat → Nat → Nat → Option α) : Option α :=
  match rem with
  | 0 => none
  | rem' + 1 =>
    if h : off < bs.size then
      let b := bs[off]
      let v : Bits sz.bits := match sz with
        | .b8 => b.toBitVec
        | .b16 => sext8to16 b
        | .b32 => sext8to32 b
        | .b64 => sext8to64 b
      k v rem' (off + 1) (consumed + 1)
    else none

@[inline] def fastUnsigned {α : Type} (sz : Size) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Bits sz.bits → Nat → Nat → Nat → Option α) : Option α :=
  match sz with
  | .b8 => fastImm8 rem bs off consumed k
  | .b16 => fastU16 rem bs off consumed k
  | .b32 => fastU32 rem bs off consumed k
  | .b64 => fastU64 rem bs off consumed k

private theorem ofBytes8_eq (b0 : UInt8) : Bits.ofBytes 8 [b0.toBitVec] = b0.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [Bits.ofBytes, Bits.ofList, Bits.ofNat, Bits.toNat]

private theorem zext8_ofBytes64 (b0 : UInt8) :
    Bits.zext 8 (Bits.ofBytes 64 [b0.toBitVec]) = b0.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [Bits.zext, Bits.ofBytes, Bits.ofList, Bits.ofNat, Bits.toNat]

private theorem zext16_ofBytes64 (b0 b1 : UInt8) :
    Bits.zext 16 (Bits.ofBytes 64 [b0.toBitVec, b1.toBitVec]) = (readU16 b0 b1).toBitVec := by
  rw [readU16_eq]
  apply BitVec.eq_of_toNat_eq
  have h0 : b0.toBitVec.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toBitVec.toNat < 256 := b1.toBitVec.isLt
  simp only [Bits.zext, Bits.ofBytes, Bits.ofList, Bits.ofNat, Bits.toNat, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem zext32_ofBytes64 (b0 b1 b2 b3 : UInt8) :
    Bits.zext 32 (Bits.ofBytes 64 [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec]) =
      (readU32 b0 b1 b2 b3).toBitVec := by
  rw [readU32_eq]
  apply BitVec.eq_of_toNat_eq
  have h0 : b0.toBitVec.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toBitVec.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toBitVec.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toBitVec.toNat < 256 := b3.toBitVec.isLt
  simp only [Bits.zext, Bits.ofBytes, Bits.ofList, Bits.ofNat, Bits.toNat, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem fastSigned8_eq {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits 64 → Parser α) :
    fastRunParser rem ((Parser.signed 8).bind f) bs off consumed =
      fastSigned8 rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  have hp : Parser.signed 8 = .next fun b0 => .ret (Bits.sext 64 (Bits.ofBytes 8 [b0])) := rfl
  rw [hp]; unfold fastSigned8; simp only [Parser.bind]
  cases rem with
  | zero => rfl
  | succ rem' =>
    simp only [fastRunParser]
    split
    · rw [ofBytes8_eq, sext8to64_eq]
    · rfl

private theorem fastSigned32_eq {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits 64 → Parser α) :
    fastRunParser rem ((Parser.signed 32).bind f) bs off consumed =
      fastSigned32 rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  have hp : Parser.signed 32 =
      .next fun b0 => .next fun b1 => .next fun b2 => .next fun b3 =>
        .ret (Bits.sext 64 (Bits.ofBytes 32 [b0, b1, b2, b3])) := rfl
  rw [hp]; unfold fastSigned32; simp only [Parser.bind]
  rcases rem with _ | _ | _ | _ | rem'
  · rfl
  · simp only [fastRunParser]; split <;> rfl
  · simp only [fastRunParser]; split <;> first | rfl | (split <;> rfl)
  · simp only [fastRunParser]; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  · simp only [fastRunParser]
    by_cases h3 : off + 3 < bs.size
    · have h0 : off < bs.size := by omega
      have h1 : off + 1 < bs.size := by omega
      have h2 : off + 2 < bs.size := by omega
      simp only [h0, h1, h2, h3, ↓reduceDIte, sext32to64_eq, readU32_eq]
    · simp only [h3, ↓reduceDIte]
      by_cases h0 : off < bs.size
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : off + 1 < bs.size
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : off + 2 < bs.size <;> simp [h2]
        · simp [h1]
      · simp [h0]

private theorem fastImm8_eq {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits 8 → Parser α) :
    fastRunParser rem ((Parser.unsigned 8).bind fun v => f (Bits.zext 8 v)) bs off consumed =
      fastImm8 rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  have hp : Parser.unsigned 8 = .next fun b0 => .ret (Bits.ofBytes 64 [b0]) := rfl
  rw [hp]; unfold fastImm8; simp only [Parser.bind]
  cases rem with
  | zero => rfl
  | succ rem' =>
    simp only [fastRunParser]
    split
    · rw [zext8_ofBytes64]
    · rfl

private theorem fastImm8_apply {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits 64 → Parser α) (g : Bits 8 → Nat → Nat → Nat → Option (α × Nat))
    (hfg : ∀ (b : UInt8) rem' off' c',
      fastRunParser rem' (f (Bits.ofBytes 64 [b.toBitVec])) bs off' c' = g b.toBitVec rem' off' c') :
    fastRunParser rem ((Parser.unsigned 8).bind f) bs off consumed =
      fastImm8 rem bs off consumed g := by
  have hp : Parser.unsigned 8 = .next fun b0 => .ret (Bits.ofBytes 64 [b0]) := rfl
  rw [hp]; unfold fastImm8; simp only [Parser.bind]
  cases rem with
  | zero => rfl
  | succ rem' =>
    simp only [fastRunParser]
    split
    · exact hfg bs[off] rem' (off + 1) (consumed + 1)
    · rfl

private theorem fastU16_eq {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits 16 → Parser α) :
    fastRunParser rem ((Parser.unsigned 16).bind fun v => f (Bits.zext 16 v)) bs off consumed =
      fastU16 rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  have hp : Parser.unsigned 16 = .next fun b0 => .next fun b1 => .ret (Bits.ofBytes 64 [b0, b1]) := rfl
  rw [hp]; unfold fastU16; simp only [Parser.bind]
  rcases rem with _ | _ | rem'
  · rfl
  · simp only [fastRunParser]; split <;> rfl
  · simp only [fastRunParser]
    by_cases h1 : off + 1 < bs.size
    · have h0 : off < bs.size := by omega
      simp only [h0, h1, ↓reduceDIte, zext16_ofBytes64]
    · simp only [h1, ↓reduceDIte]
      by_cases h0 : off < bs.size <;> simp [h0]

private theorem fastU32_eq {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits 32 → Parser α) :
    fastRunParser rem ((Parser.unsigned 32).bind fun v => f (Bits.zext 32 v)) bs off consumed =
      fastU32 rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  have hp : Parser.unsigned 32 =
      .next fun b0 => .next fun b1 => .next fun b2 => .next fun b3 =>
        .ret (Bits.ofBytes 64 [b0, b1, b2, b3]) := rfl
  rw [hp]; unfold fastU32; simp only [Parser.bind]
  rcases rem with _ | _ | _ | _ | rem'
  · rfl
  · simp only [fastRunParser]; split <;> rfl
  · simp only [fastRunParser]; split <;> first | rfl | (split <;> rfl)
  · simp only [fastRunParser]; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  · simp only [fastRunParser]
    by_cases h3 : off + 3 < bs.size
    · have h0 : off < bs.size := by omega
      have h1 : off + 1 < bs.size := by omega
      have h2 : off + 2 < bs.size := by omega
      simp only [h0, h1, h2, h3, ↓reduceDIte, zext32_ofBytes64]
    · simp only [h3, ↓reduceDIte]
      by_cases h0 : off < bs.size
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : off + 1 < bs.size
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : off + 2 < bs.size <;> simp [h2]
        · simp [h1]
      · simp [h0]

private theorem fastU64_eq {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits 64 → Parser α) :
    fastRunParser rem ((Parser.unsigned 64).bind fun v => f (Bits.zext 64 v)) bs off consumed =
      fastU64 rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  have hp : Parser.unsigned 64 =
      .next fun b0 => .next fun b1 => .next fun b2 => .next fun b3 =>
      .next fun b4 => .next fun b5 => .next fun b6 => .next fun b7 =>
        .ret (Bits.ofBytes 64 [b0, b1, b2, b3, b4, b5, b6, b7]) := rfl
  rw [hp]; unfold fastU64; simp only [Parser.bind]
  rcases rem with _ | _ | _ | _ | _ | _ | _ | _ | rem'
  · rfl
  · simp only [fastRunParser]; split <;> rfl
  · simp only [fastRunParser]; repeat (split <;> try rfl)
  · simp only [fastRunParser]; repeat (split <;> try rfl)
  · simp only [fastRunParser]; repeat (split <;> try rfl)
  · simp only [fastRunParser]; repeat (split <;> try rfl)
  · simp only [fastRunParser]; repeat (split <;> try rfl)
  · simp only [fastRunParser]; repeat (split <;> try rfl)
  · simp only [fastRunParser]
    by_cases h7 : off + 7 < bs.size
    · have h0 : off < bs.size := by omega
      have h1 : off + 1 < bs.size := by omega
      have h2 : off + 2 < bs.size := by omega
      have h3 : off + 3 < bs.size := by omega
      have h4 : off + 4 < bs.size := by omega
      have h5 : off + 5 < bs.size := by omega
      have h6 : off + 6 < bs.size := by omega
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte, zext64_sext64, readU64_eq]
    · simp only [h7, ↓reduceDIte]
      repeat (split <;> try rfl)

private theorem fastUnsigned_eq {α : Type} (sz : Size) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits sz.bits → Parser α) :
    fastRunParser rem ((Parser.unsigned sz.bits).bind fun v => f (Bits.zext sz.bits v)) bs off consumed =
      fastUnsigned sz rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  cases sz with
  | b8 => exact fastImm8_eq rem bs off consumed f
  | b16 => exact fastU16_eq rem bs off consumed f
  | b32 => exact fastU32_eq rem bs off consumed f
  | b64 => exact fastU64_eq rem bs off consumed f

private theorem fastImm_eq {α : Type} (sz : Size) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits sz.bits → Parser α) :
    fastRunParser rem ((Parser.signed (min sz.bits 32)).bind fun v => f (Bits.zext sz.bits v)) bs off consumed =
      fastImm sz rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  cases sz with
  | b8 =>
    show fastRunParser rem ((Parser.signed 8).bind fun v => f (Bits.zext 8 v)) bs off consumed = _
    rw [fastSigned8_eq]; unfold fastSigned8 fastImm fastImm8
    cases rem with
    | zero => rfl
    | succ rem' =>
      dsimp only; split
      · rw [sext8to64_eq, zext_sext_self 8 (by omega)]
      · rfl
  | b16 =>
    show fastRunParser rem ((Parser.signed 16).bind fun v => f (Bits.zext 16 v)) bs off consumed = _
    have hp : Parser.signed 16 = .next fun b0 => .next fun b1 =>
        .ret (Bits.sext 64 (Bits.ofBytes 16 [b0, b1])) := rfl
    rw [hp]; unfold fastImm fastU16; simp only [Parser.bind]
    rcases rem with _ | _ | rem'
    · rfl
    · simp only [fastRunParser]; split <;> rfl
    · simp only [fastRunParser]
      by_cases h1 : off + 1 < bs.size
      · have h0 : off < bs.size := by omega
        simp only [h0, h1, ↓reduceDIte, zext_sext_self 16 (by omega), readU16_eq]
      · simp only [h1, ↓reduceDIte]; by_cases h0 : off < bs.size <;> simp [h0]
  | b32 =>
    show fastRunParser rem ((Parser.signed 32).bind fun v => f (Bits.zext 32 v)) bs off consumed = _
    have hp : Parser.signed 32 = .next fun b0 => .next fun b1 => .next fun b2 => .next fun b3 =>
        .ret (Bits.sext 64 (Bits.ofBytes 32 [b0, b1, b2, b3])) := rfl
    rw [hp]; unfold fastImm fastU32; simp only [Parser.bind]
    rcases rem with _ | _ | _ | _ | rem'
    · rfl
    · simp only [fastRunParser]; split <;> rfl
    · simp only [fastRunParser]; split <;> first | rfl | (split <;> rfl)
    · simp only [fastRunParser]; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
    · simp only [fastRunParser]
      by_cases h3 : off + 3 < bs.size
      · have h0 : off < bs.size := by omega
        have h1 : off + 1 < bs.size := by omega
        have h2 : off + 2 < bs.size := by omega
        simp only [h0, h1, h2, h3, ↓reduceDIte, zext_sext_self 32 (by omega), readU32_eq]
      · simp only [h3, ↓reduceDIte]
        repeat (split <;> try rfl)
  | b64 =>
    show fastRunParser rem ((Parser.signed 32).bind fun v => f (Bits.zext 64 v)) bs off consumed = _
    rw [fastSigned32_eq]; unfold fastSigned32 fastImm fastSigned32
    simp only [zext64_sext64]

private theorem fastSignedImm8_eq {α : Type} (sz : Size) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Bits sz.bits → Parser α) :
    fastRunParser rem ((Parser.signed 8).bind fun v => f (Bits.zext sz.bits v)) bs off consumed =
      fastSignedImm8 sz rem bs off consumed (fun v rem' off' consumed' =>
        fastRunParser rem' (f v) bs off' consumed') := by
  rw [fastSigned8_eq]; unfold fastSigned8 fastSignedImm8
  cases rem with
  | zero => rfl
  | succ rem' =>
    dsimp only; split
    · cases sz with
      | b8 => simp only [sext8to64_eq, zext_sext_self 8 (by omega)]
      | b16 => simp only [sext8to64_eq, sext8to16_eq]
      | b32 => simp only [sext8to64_eq, sext8to32_eq]
      | b64 => simp only [zext64_sext64]
    · rfl

/-! ### Unboxed Direct 64-bit ModRM + SIB + Disp Address Decoder -/

@[inline] def fastReadMem64 {α : Type} (rexByte m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Address → Nat → Nat → Nat → Option α) : Option α :=
  let mod := (m >>> 6).toNat
  let rm := (m &&& 7).toNat
  let segOf (base : Option Gpr) : Seg :=
    match base with
    | some .rsp | some .rbp => .ss
    | _ => .ds
  if rm == 4 then
    match rem with
    | 0 => none
    | rem1 + 1 =>
      if hsib : off < bs.size then
        let sib := bs[off]
        let off1 := off + 1
        let c1 := consumed + 1
        let baseLow := (sib &&& 7).toNat
        let noBase := mod == 0 && baseLow == 5
        let base : Option Gpr := if noBase then none else some (fastGpr (baseLow + rexB rexByte))
        let idxGpr := fastGpr (((sib >>> 3) &&& 7).toNat + rexX rexByte)
        let idx : Option Index := if idxGpr == .rsp then none else some ⟨idxGpr, fastScale sib⟩
        let orig : AddrOrigin := .regs base idx
        let seg := segOf base
        if mod == 1 then
          fastSigned8 rem1 bs off1 c1 fun d rem2 off2 c2 =>
            k ⟨seg, orig, d, .b64⟩ rem2 off2 c2
        else if noBase || mod == 2 then
          fastSigned32 rem1 bs off1 c1 fun d rem2 off2 c2 =>
            k ⟨seg, orig, d, .b64⟩ rem2 off2 c2
        else
          k ⟨seg, orig, 0#64, .b64⟩ rem1 off1 c1
      else none
  else
    let noBase := mod == 0 && rm == 5
    let base : Option Gpr := if noBase then none else some (fastGpr (rm + rexB rexByte))
    let orig : AddrOrigin := if noBase then .rip else .regs base none
    let seg := segOf base
    if mod == 1 then
      fastSigned8 rem bs off consumed fun d rem2 off2 c2 =>
        k ⟨seg, orig, d, .b64⟩ rem2 off2 c2
    else if noBase || mod == 2 then
      fastSigned32 rem bs off consumed fun d rem2 off2 c2 =>
        k ⟨seg, orig, d, .b64⟩ rem2 off2 c2
    else
      k ⟨seg, orig, 0#64, .b64⟩ rem off consumed

private theorem segOf_none_eq (base : Option Gpr) :
    (match base with | some .rsp | some .rbp => Seg.ss | _ => .ds) =
      (none : Option Seg).getD (DecodeM.usualSeg base) := by
  cases base with
  | none => rfl
  | some g => cases g <;> rfl

theorem fastReadMem64_state_eq {α : Type}
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (hnotreg : (m >>> 6).toNat ≠ 3)
    (unused : List PrefixField) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Address → DecodeState → Parser α)
    (g : Address → Nat → Nat → Nat → Option (α × Nat))
    (hcont : ∀ a addr rem' off' c',
      fastRunParser rem'
        (f a ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
              .unscaled, some addr, unused.filter (· != .x4)⟩)
        bs off' c' = g a rem' off' c') :
    fastRunParser rem
      ((DecodeM.mem ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                     .unscaled, none, unused⟩).bind fun x => f x.1 x.2)
      bs off consumed =
      fastReadMem64 rexByte m rem bs off consumed g := by
  let h := mkLegacyOpHead rexByte p66 lock rp map op
  let hm : Head := { h with modrm := some m.toBitVec }
  let s : DecodeState := ⟨liftDialect, hm, .unscaled, none, unused⟩
  have hp67 : hm.prefix67 = false := rfl
  have hx4 : hm.x4 = 0 := rfl
  have hseg : hm.seg = none := rfl
  have hb : hm.b = rexB rexByte := (rexB_eq rexByte).symm
  have hx : hm.x = rexX rexByte := (rexX_eq rexByte).symm
  have h64 : liftDialect.is64Bit = true := rfl
  have hcs : liftDialect.mode.codeSize = .b64 := rfl
  have hdisp1 : DecodeM.dispScale hm .unscaled = 1 := rfl
  have hx8 : rexX rexByte ≤ 8 := rexX_le rexByte
  have hb8 : rexB rexByte ≤ 8 := rexB_le rexByte
  have hmul1 : ∀ d : Bits 64, d * Bits.ofNat 64 1 = d := fun d => by
    apply BitVec.eq_of_toNat_eq; simp [Bits.ofNat]
  have hmem_step : (DecodeM.mem s).bind (fun x => f x.1 x.2) =
      let s1 : DecodeState := { s with unused := s.unused.filter (· != .x4) }
      (DecodeM.modrmAddress32 s1).bind fun x =>
        let ma := x.1
        let index := ma.index.bind fun n =>
          if Gpr.ofNumber (n + x.2.head.x4) == .rsp then none
          else some (Index.mk (.ofNumber (n + x.2.head.x4)) ma.scale)
        f ⟨x.2.head.seg.getD (DecodeM.usualSeg ma.base),
           if ma.ripRelative then .rip else .regs ma.base index, ma.disp,
           match x.2.head.prefix67, x.2.dialect.mode.codeSize with
           | false, sz => sz | true, .b32 => .b16 | true, _ => .b32⟩
          { x.2 with address := some ma } := by
    have h64ne16 : (Size16Up.b64 == Size16Up.b16) = false := rfl
    simp only [DecodeM.mem, DecodeM.modrmAddress, DecodeM.isRegister, DecodeM.modrm,
      DecodeM.addressSize, DecodeM.head, DecodeM.dialect, DecodeM.state, DecodeM.require,
      DecodeM.consume, DecodeM.change, DecodeM.segFor, s, hp67, hcs,
      show hm.modrm = some m.toBitVec from rfl,
      Bind.bind, Pure.pure, Parser.bind, ← u8_mod_eq, beq_eq_false_iff_ne.mpr hnotreg,
      Bool.not_false, ↓reduceIte, h64ne16, Bool.false_eq_true, parser_bind_assoc]
    congr 1; funext x
    cases x.2.head.prefix67 <;> cases x.2.dialect.mode <;> rfl
  change fastRunParser rem ((DecodeM.mem s).bind fun x => f x.1 x.2) bs off consumed = _
  rw [hmem_step]
  dsimp only
  simp only [DecodeM.modrmAddress32, DecodeM.modrm, DecodeM.head, DecodeM.state,
    DecodeM.in64BitMode, DecodeM.dialect, DecodeM.parse, s,
    show hm.modrm = some m.toBitVec from rfl, Bind.bind, Pure.pure, Parser.bind]
  rw [← u8_rm_eq m]
  unfold fastReadMem64
  dsimp only
  cases hrm4 : ((m &&& 7).toNat == 4) with
  | true =>
    simp only [↓reduceIte, Parser.byte, Parser.bind, parser_bind_assoc]
    cases rem with
    | zero => rfl
    | succ rem1 =>
      simp only [fastRunParser]
      split
      · let sib := bs[off]
        have hbl : (sib &&& 7).toNat = Bits.field sib.toBitVec 0 3 := u8_rm_eq sib
        have hidx : ((sib >>> 3) &&& 7).toNat = Bits.field sib.toBitVec 3 3 := u8_reg_eq sib
        have hbl8 : (sib &&& 7).toNat < 8 := by rw [hbl]; exact (Bits.slice sib.toBitVec 0 3).isLt
        have hidx8 : ((sib >>> 3) &&& 7).toNat < 8 := by rw [hidx]; exact (Bits.slice sib.toBitVec 3 3).isLt
        simp only [DecodeM.displacement, DecodeM.modrm, DecodeM.head, DecodeM.state,
          DecodeM.parse, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc,
          show hm.modrm = some m.toBitVec from rfl,
          hb, hx, hdisp1, Option.bind_some, segOf_none_eq]
        rw [← u8_mod_eq m, ← hbl, ← hidx, ← fastScale_eq sib]
        cases hm1 : ((m >>> 6).toNat == 1) with
        | true =>
          simp only [↓reduceIte, parser_bind_assoc, Parser.bind, hmul1,
            Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ← fastGpr_eq ((sib &&& 7).toNat + rexB rexByte) (by omega)]
          rw [fastSigned8_eq]
          unfold fastSigned8
          cases rem1 with
          | zero => rfl
          | succ rem2 =>
            dsimp only; split
            · simp only [hp67, hx4, hseg, hcs, Nat.add_zero,
                ← fastGpr_eq (((sib >>> 3) &&& 7).toNat + rexX rexByte) (by omega)]
              exact hcont _ _ _ _ _
            · rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, DecodeM.parse]
          cases hnb : (((m >>> 6).toNat == 0 && (sib &&& 7).toNat == 5) || (m >>> 6).toNat == 2) with
          | true =>
            simp only [↓reduceIte, parser_bind_assoc, Parser.bind,
              Bool.not_true, Bool.and_false, Bool.false_eq_true,
              ← fastGpr_eq ((sib &&& 7).toNat + rexB rexByte) (by omega)]
            rw [fastSigned32_eq]
            unfold fastSigned32
            rcases rem1 with _ | _ | _ | _ | rem2 <;> try rfl
            dsimp only; split
            · simp only [hp67, hx4, hseg, hcs, Nat.add_zero,
                ← fastGpr_eq (((sib >>> 3) &&& 7).toNat + rexX rexByte) (by omega)]
              exact hcont _ _ _ _ _
            · rfl
          | false =>
            have hs0 : Parser.signed 0 = .ret 0#64 := rfl
            simp only [Bool.false_eq_true, ↓reduceIte, hs0, Parser.bind,
              Bool.not_true, Bool.and_false, hp67, hx4, hseg, hcs, Nat.add_zero,
              ← fastGpr_eq ((sib &&& 7).toNat + rexB rexByte) (by omega),
              ← fastGpr_eq (((sib >>> 3) &&& 7).toNat + rexX rexByte) (by omega)]
            exact hcont _ _ _ _ _
      · rfl
  | false =>
    have hrmlt : (m &&& 7).toNat < 8 := by rw [u8_rm_eq]; exact (Bits.slice m.toBitVec 0 3).isLt
    simp only [Bool.false_eq_true, ↓reduceIte, DecodeM.displacement, DecodeM.modrm,
      DecodeM.head, DecodeM.state, DecodeM.parse, Bind.bind, Pure.pure, Parser.bind,
      parser_bind_assoc, show hm.modrm = some m.toBitVec from rfl,
      hb, hdisp1, Bool.and_true, Bool.not_false, Option.bind_none, segOf_none_eq]
    rw [← u8_mod_eq m, show Bits.field m.toBitVec 0 3 = (m &&& 7).toNat from (u8_rm_eq m).symm]
    cases hm1 : ((m >>> 6).toNat == 1) with
    | true =>
      simp only [↓reduceIte, parser_bind_assoc, Parser.bind, hmul1,
        ← fastGpr_eq ((m &&& 7).toNat + rexB rexByte) (by omega)]
      rw [fastSigned8_eq]
      unfold fastSigned8
      cases rem with
      | zero => rfl
      | succ rem2 =>
        dsimp only; split
        · simp only [hp67, hseg, hcs, h64, Bool.and_true]
          exact hcont _ _ _ _ _
        · rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DecodeM.parse]
      cases hnb : (((m >>> 6).toNat == 0 && (m &&& 7).toNat == 5) || (m >>> 6).toNat == 2) with
      | true =>
        simp only [↓reduceIte, parser_bind_assoc, Parser.bind,
          ← fastGpr_eq ((m &&& 7).toNat + rexB rexByte) (by omega)]
        rw [fastSigned32_eq]
        unfold fastSigned32
        rcases rem with _ | _ | _ | _ | rem2 <;> try rfl
        dsimp only; split
        · simp only [hp67, hseg, hcs, h64, Bool.and_true]
          exact hcont _ _ _ _ _
        · rfl
      | false =>
        have hs0 : Parser.signed 0 = .ret 0#64 := rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hs0, Parser.bind, hp67, hseg, hcs, h64,
          Bool.and_true, ← fastGpr_eq ((m &&& 7).toNat + rexB rexByte) (by omega)]
        exact hcont _ _ _ _ _

/-! ### `KeepsLock` monotonicity + Operand Combinators -/

private def KeepsLock {α : Type} : Parser (α × DecodeState) → Prop
  | .ret (_, s) => PrefixField.lock ∈ s.unused
  | .next k => ∀ b, KeepsLock (k b)
  | _ => True

private def DKeepsLock {α : Type} (m : DecodeM α) : Prop :=
  ∀ s, PrefixField.lock ∈ s.unused → KeepsLock (m s)

private theorem keepsLock_pbind {α β : Type} {p : Parser (α × DecodeState)}
    {f : α × DecodeState → Parser (β × DecodeState)}
    (hp : KeepsLock p) (hf : ∀ x, PrefixField.lock ∈ x.2.unused → KeepsLock (f x)) :
    KeepsLock (p.bind f) := by
  induction p with
  | ret x => exact hf x hp
  | invalid => trivial
  | tooLong => trivial
  | unmodelled => trivial
  | mayReject _ _ _ => trivial
  | reserved _ _ _ => trivial
  | next k ih => intro b; exact ih b (hp b)

private theorem dkl_bind {α β : Type} {m : DecodeM α} {f : α → DecodeM β}
    (hm : DKeepsLock m) (hf : ∀ a, DKeepsLock (f a)) :
    DKeepsLock (m >>= f) :=
  fun s hs => keepsLock_pbind (hm s hs) (fun x hs' => hf x.1 x.2 hs')

private theorem dkl_pure {α : Type} (a : α) : DKeepsLock (pure a : DecodeM α) :=
  fun _ hs => hs

private theorem dkl_parse {α : Type} (p : Parser α) : DKeepsLock (DecodeM.parse p) := by
  intro s hs; unfold DecodeM.parse
  induction p with
  | ret a => exact hs
  | invalid => trivial
  | tooLong => trivial
  | unmodelled => trivial
  | mayReject _ _ _ => trivial
  | reserved _ _ _ => trivial
  | next k ih => intro b; exact ih b

private theorem dkl_state : DKeepsLock DecodeM.state := fun _ hs => hs
private theorem dkl_head : DKeepsLock DecodeM.head := fun _ hs => hs
private theorem dkl_dialect : DKeepsLock DecodeM.dialect := fun _ hs => hs
private theorem dkl_in64 : DKeepsLock DecodeM.in64BitMode := fun _ hs => hs
private theorem dkl_amd : DKeepsLock DecodeM.amd := fun _ hs => hs
private theorem dkl_require (b : Bool) : DKeepsLock (DecodeM.require b) := by
  intro s hs; cases b
  · change KeepsLock (Parser.invalid : Parser (Unit × DecodeState)); trivial
  · exact hs

private theorem dkl_modrm : DKeepsLock DecodeM.modrm := by
  intro s hs; unfold DecodeM.modrm
  simp only [DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind]
  cases s.head.modrm with
  | some _ => exact hs
  | none => intro _; exact hs

private theorem dkl_isRegister : DKeepsLock DecodeM.isRegister :=
  dkl_bind dkl_modrm (fun _ => dkl_pure _)

private theorem dkl_addressSize : DKeepsLock DecodeM.addressSize := by
  intro s hs; unfold DecodeM.addressSize
  simp only [DecodeM.head, DecodeM.dialect, DecodeM.state, Bind.bind, Pure.pure, Parser.bind]
  cases s.head.prefix67 <;> cases s.dialect.mode.codeSize <;> exact hs

private theorem dkl_opSize : DKeepsLock DecodeM.opSize := by
  intro s hs; unfold DecodeM.opSize DecodeM.operand64
  simp only [DecodeM.in64BitMode, DecodeM.dialect, DecodeM.head, DecodeM.state,
    Bind.bind, Pure.pure, Parser.bind]; exact hs

private theorem dkl_opSizeOrByte : DKeepsLock DecodeM.opSizeOrByte := by
  unfold DecodeM.opSizeOrByte
  exact dkl_bind dkl_head fun h => by
    cases Bits.bit h.opcode 0
    · exact dkl_bind (dkl_require _) (fun _ => dkl_pure _)
    · exact dkl_bind dkl_opSize (fun _ => dkl_pure _)

private theorem dkl_stackOpSize : DKeepsLock DecodeM.stackOpSize :=
  dkl_bind dkl_opSize (fun _ => dkl_bind dkl_in64 (fun _ => dkl_pure _))

private theorem dkl_branchOpSize : DKeepsLock DecodeM.branchOpSize :=
  dkl_bind dkl_in64 (fun b1 => dkl_bind dkl_amd (fun b2 => by
    cases b1 <;> cases b2 <;> first | exact dkl_pure _ | exact dkl_stackOpSize))

private theorem dkl_ite {α : Type} (b : Bool) {t e : DecodeM α}
    (ht : DKeepsLock t) (he : DKeepsLock e) : DKeepsLock (if b then t else e) := by
  cases b <;> simpa

private theorem dkl_mem : DKeepsLock DecodeM.mem := by
  have hdisp : ∀ nb bits, DKeepsLock (DecodeM.displacement nb bits) := fun nb bits => by
    unfold DecodeM.displacement
    exact dkl_bind dkl_state fun _ => dkl_bind dkl_modrm fun _ =>
      dkl_ite _ (dkl_bind (dkl_parse _) (fun _ => dkl_pure _)) (dkl_parse _)
  have hm16 : DKeepsLock DecodeM.modrmAddress16 := by
    unfold DecodeM.modrmAddress16
    exact dkl_bind dkl_modrm fun _ => dkl_bind dkl_modrm fun _ =>
      dkl_bind (hdisp _ _) fun _ => dkl_pure _
  have hm32 : DKeepsLock DecodeM.modrmAddress32 := by
    unfold DecodeM.modrmAddress32
    exact dkl_bind dkl_head fun _ => dkl_bind dkl_modrm fun _ =>
      let jp := fun (_ : Byte) =>
        dkl_bind dkl_modrm fun _ => dkl_bind dkl_in64 fun _ =>
        dkl_bind (hdisp _ _) fun _ => dkl_pure _
      dkl_ite _ (dkl_bind (dkl_parse _) jp) (dkl_bind dkl_modrm jp)
  have hma : DKeepsLock DecodeM.modrmAddress := by
    unfold DecodeM.modrmAddress
    exact dkl_bind dkl_state fun st => by
      cases st.address with
      | some _ => exact dkl_pure _
      | none =>
        let jp := fun (m : ModrmAddress) =>
          dkl_bind (show DKeepsLock (DecodeM.change fun d => { d with address := some m }) from fun _ hs => hs)
            fun _ => dkl_pure m
        exact dkl_bind dkl_isRegister fun _ =>
          dkl_bind (dkl_require _) fun _ =>
          dkl_bind (fun s hs => List.mem_filter.mpr ⟨hs, by decide⟩) fun _ =>
          dkl_bind dkl_addressSize fun _ =>
          dkl_ite _ (dkl_bind hm16 jp) (dkl_bind hm32 jp)
  unfold DecodeM.mem
  exact dkl_bind hma fun _ => dkl_bind dkl_head fun _ =>
    dkl_bind (fun _ hs => hs) fun _ => dkl_bind dkl_addressSize fun _ => dkl_pure _

private theorem dkl_gpr {num : DecodeM Nat} (hn : DKeepsLock num) : DKeepsLock (Field.gpr num) := by
  unfold Field.gpr
  exact dkl_bind hn fun _ => dkl_bind dkl_dialect fun _ =>
    dkl_bind (dkl_require _) fun _ => dkl_pure _

private theorem dkl_register {sz : Size} {num : DecodeM Nat} (hn : DKeepsLock num) :
    DKeepsLock (Field.register sz num) := by
  cases sz with
  | b8 =>
    unfold Field.register
    exact dkl_bind hn fun _ => dkl_bind dkl_head fun _ => dkl_pure _
  | _ =>
    unfold Field.register
    exact dkl_bind (dkl_gpr hn) fun _ => dkl_pure _

private theorem dkl_regNumber : DKeepsLock Field.regNumber :=
  dkl_bind dkl_modrm fun _ => dkl_bind dkl_head fun _ => dkl_pure _

private theorem dkl_rmNumber : DKeepsLock Field.rmNumber :=
  dkl_bind dkl_modrm fun _ => dkl_bind dkl_head fun _ => dkl_pure _

private theorem dkl_opcodeNumber : DKeepsLock Field.opcodeNumber :=
  dkl_bind dkl_head fun _ => dkl_bind dkl_head fun _ => dkl_pure _

private theorem dkl_rmReg {sz : Size} : DKeepsLock (Field.rmReg (sz := sz)) :=
  dkl_register (dkl_bind dkl_isRegister fun _ => dkl_bind (dkl_require _) fun _ => dkl_rmNumber)

private theorem dkl_reg {sz : Size} : DKeepsLock (Field.reg (sz := sz)) := dkl_register dkl_regNumber
private theorem dkl_regGpr : DKeepsLock Field.regGpr := dkl_gpr dkl_regNumber
private theorem dkl_opcodeReg {sz : Size} : DKeepsLock (Field.opcodeReg (sz := sz)) := dkl_register dkl_opcodeNumber
private theorem dkl_opcodeGpr : DKeepsLock Field.opcodeGpr := dkl_gpr dkl_opcodeNumber

private theorem dkl_rm {sz : Size} : DKeepsLock (Field.rm (sz := sz)) := by
  unfold Field.rm DecodeM.regOrMem
  exact dkl_bind dkl_isRegister fun b => by
    cases b
    · exact dkl_bind dkl_mem fun _ => dkl_pure _
    · exact dkl_bind dkl_rmReg fun _ => dkl_pure _

private theorem dkl_rmSource {sz : Size} : DKeepsLock (Field.rmSource (sz := sz)) := by
  unfold Field.rmSource DecodeM.regOrMem
  exact dkl_bind dkl_isRegister fun b => by
    cases b
    · exact dkl_bind dkl_mem fun _ => dkl_pure _
    · exact dkl_bind dkl_rmReg fun _ => dkl_pure _

private theorem dkl_rmOperands {sz : Size} {right : DecodeM (RegImm sz)} (hr : DKeepsLock right) :
    DKeepsLock (Field.rmOperands right) := by
  unfold Field.rmOperands
  exact dkl_bind dkl_isRegister fun b => by
    cases b
    · exact dkl_bind dkl_mem fun _ => dkl_bind hr fun _ => dkl_pure _
    · exact dkl_bind dkl_rmReg fun _ => dkl_bind hr fun _ => dkl_pure _

private theorem dkl_skipOperand : DKeepsLock DecodeM.skipOperand := by
  unfold DecodeM.skipOperand DecodeM.regOrMem
  exact dkl_bind dkl_isRegister fun b => by
    cases b
    · exact dkl_bind dkl_mem fun _ => dkl_pure _
    · exact dkl_pure _

private theorem dkl_regSource {sz : Size} : DKeepsLock (Field.regSource (sz := sz)) :=
  dkl_bind dkl_reg fun _ => dkl_pure _

private theorem dkl_unsigned (n : Nat) : DKeepsLock (Field.unsigned n) :=
  dkl_bind (dkl_parse _) fun _ => dkl_pure _

private theorem dkl_imm8 : DKeepsLock Field.imm8 := dkl_unsigned 8

private theorem dkl_signedFor (sz : Size) : DKeepsLock (Field.signedFor sz) := dkl_parse _

private theorem dkl_imm (sz : Size) : DKeepsLock (Field.imm sz) :=
  dkl_bind (dkl_signedFor sz) fun _ => dkl_pure _

private theorem dkl_signedImm8 (sz : Size) : DKeepsLock (Field.signedImm8 sz) :=
  dkl_bind (dkl_signedFor .b8) fun _ => dkl_pure _

private theorem dkl_fullImm {sz : Size} : DKeepsLock (Field.fullImm (sz := sz)) :=
  dkl_bind (dkl_imm sz) fun _ => dkl_pure _

private theorem dkl_byteImm {sz : Size} : DKeepsLock (Field.byteImm (sz := sz)) :=
  dkl_bind (dkl_signedImm8 sz) fun _ => dkl_pure _

private theorem dkl_bitIndex {sz : Size} : DKeepsLock (bitIndex (sz := sz)) :=
  dkl_bind (dkl_bind dkl_imm8 fun _ => dkl_pure _) fun _ => dkl_pure _

private theorem dkl_cond : DKeepsLock Field.cond := dkl_bind dkl_head fun _ => dkl_pure _

private theorem fastRunParser_keepsLock (rem : Nat) (p : Parser (Instr × DecodeState))
    (bs : ByteArray) (off consumed : Nat) (hkl : KeepsLock p) :
    fastRunParser rem
      (p.bind fun x => (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
      bs off consumed = none := by
  have hret : ∀ (i : Instr) (s : DecodeState), PrefixField.lock ∈ s.unused →
      (allUsed i s).bind (fun y => finishDecode (i, y.2)) = .invalid := by
    intro i s hs
    have hne_nil : s.unused.isEmpty = false := by
      cases hu : s.unused with
      | nil => simp [hu] at hs
      | cons _ _ => rfl
    have hne_z : (s.unused == [.z]) = false := by
      apply Bool.eq_false_iff.mpr; intro heq
      have hz : s.unused = [.z] := beq_iff_eq.mp heq
      simp [hz] at hs
    simp only [allUsed, DecodeM.state, DecodeM.require, DecodeM.invalid, DecodeM.parse,
      Bind.bind, Parser.bind, hne_nil, hne_z, Bool.false_eq_true, ↓reduceIte]
  induction rem generalizing p off consumed with
  | zero =>
    cases p with
    | ret x => simp [Parser.bind, hret x.1 x.2 hkl, fastRunParser]
    | _ => rfl
  | succ rem' ih =>
    cases p with
    | ret x => simp [Parser.bind, hret x.1 x.2 hkl, fastRunParser]
    | next k =>
      simp only [Parser.bind, fastRunParser]
      split
      · exact ih (k bs[off].toBitVec) (off + 1) (consumed + 1) (hkl _)
      · rfl
    | _ => rfl

/-! ### Direct CPS Operand Combinators (`fastModrm`, `fastRm`, `fastRmwDest`, `fastExchanged`, `fastSkipOperand`) -/

@[inline] def fastModrm {α : Type} (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : UInt8 → Nat → Nat → Nat → Option α) : Option α :=
  match rem with
  | 0 => none
  | rem' + 1 =>
    if h : off < bs.size then k bs[off] rem' (off + 1) (consumed + 1)
    else none

@[inline] def fastRm {α : Type} (sz : Size) (rexByte m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : RegMem sz → Nat → Nat → Nat → Option α) : Option α :=
  if (m >>> 6) == 3 then
    k (.reg (fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte))) rem off consumed
  else
    fastReadMem64 rexByte m rem bs off consumed fun a rem' off' c' => k (.mem a) rem' off' c'

@[inline] def fastRmSource {α : Type} (sz : Size) (rexByte m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : RegMemImm sz → Nat → Nat → Nat → Option α) : Option α :=
  if (m >>> 6) == 3 then
    k (.reg (fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte))) rem off consumed
  else
    fastReadMem64 rexByte m rem bs off consumed fun a rem' off' c' => k (.mem a) rem' off' c'

@[inline] def fastRmwDest {α : Type} (sz : Size) (rexByte m : UInt8) (lock : Bool)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : RmwDest sz → Nat → Nat → Nat → Option α) : Option α :=
  if (m >>> 6) == 3 then
    if lock then none
    else k (.reg (fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte))) rem off consumed
  else
    fastReadMem64 rexByte m rem bs off consumed fun a rem' off' c' =>
      k (.mem (if lock then .locked else .unlocked) a) rem' off' c'

@[inline] def fastExchanged {α : Type} (sz : Size) (rexByte m : UInt8) (lock : Bool)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : RegMem sz → Nat → Nat → Nat → Option α) : Option α :=
  if (m >>> 6) == 3 then
    if lock then none
    else k (.reg (fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte))) rem off consumed
  else
    fastReadMem64 rexByte m rem bs off consumed fun a rem' off' c' => k (.mem a) rem' off' c'

@[inline] def fastSkipOperand {α : Type} (rexByte m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : Nat → Nat → Nat → Option α) : Option α :=
  if (m >>> 6) == 3 then k rem off consumed
  else fastReadMem64 rexByte m rem bs off consumed fun _ rem' off' c' => k rem' off' c'

private theorem u8_mod_eq3 (m : UInt8) : ((m >>> 6) == 3) = ((m >>> 6).toNat == 3) := by
  cases m with | ofBitVec bv => revert bv; decide

private theorem fastReg_eq (sz : Size) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op : UInt8) (modrm : Option Byte) (addr : Option ModrmAddress)
    (unused : List PrefixField) (n : Nat) (hn : n < 16) :
    let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := modrm },
                            .unscaled, addr, unused⟩
    Field.register sz (pure n) s = .ret (fastReg sz (rexFlag rexByte) n, s) := by
  intro s
  have hlt16 : (n <ᵇ 16) = true := decide_eq_true hn
  have hrex : s.head.rex = rexFlag rexByte := (rexFlag_eq rexByte).symm
  cases sz with
  | b8 =>
    simp only [Field.register, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      hrex, ← fastReg8_eq (rexFlag rexByte) n hn]; rfl
  | b16 | b32 | b64 =>
    simp only [Field.register, Field.gpr, DecodeM.dialect, DecodeM.state, DecodeM.require,
      Bind.bind, Pure.pure, Parser.bind, hlt16, Bool.true_or, ↓reduceIte,
      ← fastGpr_eq n hn]; rfl

private theorem field_rmReg_eq (sz : Size) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op m : UInt8) (hm3 : ((m >>> 6).toNat == 3) = true)
    (addr : Option ModrmAddress) (unused : List PrefixField) :
    let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                            .unscaled, addr, unused⟩
    Field.rmReg (sz := sz) s =
      .ret (fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte), s) := by
  intro s
  have hb8 : rexB rexByte ≤ 8 := rexB_le rexByte
  have hrmlt : (m &&& 7).toNat < 8 := by rw [u8_rm_eq]; exact (Bits.slice m.toBitVec 0 3).isLt
  have hmod : s.head.modrm = some m.toBitVec := rfl
  have hb : s.head.b = rexB rexByte := (rexB_eq rexByte).symm
  have hregOnly : Field.registerOnly Field.rmNumber s = .ret ((m &&& 7).toNat + rexB rexByte, s) := by
    simp only [Field.registerOnly, Field.rmNumber, DecodeM.isRegister, DecodeM.modrm,
      DecodeM.head, DecodeM.state, DecodeM.require, Bind.bind, Pure.pure, Parser.bind,
      hmod, hb, ← u8_mod_eq, ← u8_rm_eq, hm3, ↓reduceIte]
  have hregstep : Field.register sz (Field.registerOnly Field.rmNumber) s =
      Field.register sz (pure ((m &&& 7).toNat + rexB rexByte)) s := by
    cases sz <;> simp only [Field.register, Field.gpr, Bind.bind, Pure.pure, Parser.bind, hregOnly]
  unfold Field.rmReg; rw [hregstep]
  exact fastReg_eq sz rexByte p66 lock rp map op (some m.toBitVec) addr unused _ (by omega)

private theorem field_reg_eq (sz : Size) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op m : UInt8) (addr : Option ModrmAddress) (unused : List PrefixField) :
    let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                            .unscaled, addr, unused⟩
    Field.reg (sz := sz) s =
      .ret (fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte), s) := by
  intro s
  have hr8 : rexR rexByte ≤ 8 := rexR_le rexByte
  have hreglt : ((m >>> 3) &&& 7).toNat < 8 := by rw [u8_reg_eq]; exact (Bits.slice m.toBitVec 3 3).isLt
  have hmod : s.head.modrm = some m.toBitVec := rfl
  have hr : s.head.r = rexR rexByte := (rexR_eq rexByte).symm
  have hnum : Field.regNumber s = .ret (((m >>> 3) &&& 7).toNat + rexR rexByte, s) := by
    simp only [Field.regNumber, DecodeM.modrm, DecodeM.head, DecodeM.state,
      Bind.bind, Pure.pure, Parser.bind, hmod, hr, ← u8_reg_eq]
  have hregstep : Field.register sz Field.regNumber s =
      Field.register sz (pure (((m >>> 3) &&& 7).toNat + rexR rexByte)) s := by
    cases sz <;> simp only [Field.register, Field.gpr, Bind.bind, Pure.pure, Parser.bind, hnum]
  unfold Field.reg; rw [hregstep]
  exact fastReg_eq sz rexByte p66 lock rp map op (some m.toBitVec) addr unused _ (by omega)

private theorem field_regGpr_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op m : UInt8) (addr : Option ModrmAddress) (unused : List PrefixField) :
    let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                            .unscaled, addr, unused⟩
    Field.regGpr s = .ret (fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte), s) := by
  intro s
  have hr8 : rexR rexByte ≤ 8 := rexR_le rexByte
  have hreglt : ((m >>> 3) &&& 7).toNat < 8 := by rw [u8_reg_eq]; exact (Bits.slice m.toBitVec 3 3).isLt
  have hmod : s.head.modrm = some m.toBitVec := rfl
  have hr : s.head.r = rexR rexByte := (rexR_eq rexByte).symm
  have hlt16 : ((((m >>> 3) &&& 7).toNat + rexR rexByte) <ᵇ 16) = true := decide_eq_true (by omega)
  simp only [Field.regGpr, Field.gpr, Field.regNumber, DecodeM.modrm, DecodeM.head,
    DecodeM.dialect, DecodeM.state, DecodeM.require, Bind.bind, Pure.pure, Parser.bind,
    hmod, hr, ← u8_reg_eq, hlt16, Bool.true_or, ↓reduceIte,
    ← fastGpr_eq (((m >>> 3) &&& 7).toNat + rexR rexByte) (by omega)]

private theorem field_opcodeReg_eq (sz : Size) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op : UInt8) :
    let s : DecodeState := ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩
    Field.opcodeReg (sz := sz) s =
      .ret (fastReg sz (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte), s) := by
  intro s
  have hb8 : rexB rexByte ≤ 8 := rexB_le rexByte
  have hoplt : (op &&& 7).toNat < 8 := by rw [u8_rm_eq]; exact (Bits.slice op.toBitVec 0 3).isLt
  have hop : s.head.opcode = op.toBitVec := rfl
  have hb : s.head.b = rexB rexByte := (rexB_eq rexByte).symm
  have hnum : Field.opcodeNumber s = .ret ((op &&& 7).toNat + rexB rexByte, s) := by
    simp only [Field.opcodeNumber, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      hop, hb, show Bits.field op.toBitVec 0 3 = (op &&& 7).toNat from (u8_rm_eq op).symm]
  have hregstep : Field.register sz Field.opcodeNumber s =
      Field.register sz (pure ((op &&& 7).toNat + rexB rexByte)) s := by
    cases sz <;> simp only [Field.register, Field.gpr, Bind.bind, Pure.pure, Parser.bind, hnum]
  unfold Field.opcodeReg; rw [hregstep]
  exact fastReg_eq sz rexByte p66 lock rp map op none none [] _ (by omega)

private theorem field_opcodeGpr_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op : UInt8) :
    let s : DecodeState := ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩
    Field.opcodeGpr s = .ret (fastGpr ((op &&& 7).toNat + rexB rexByte), s) := by
  intro s
  have hb8 : rexB rexByte ≤ 8 := rexB_le rexByte
  have hoplt : (op &&& 7).toNat < 8 := by rw [u8_rm_eq]; exact (Bits.slice op.toBitVec 0 3).isLt
  have hop : s.head.opcode = op.toBitVec := rfl
  have hb : s.head.b = rexB rexByte := (rexB_eq rexByte).symm
  have hlt16 : (((op &&& 7).toNat + rexB rexByte) <ᵇ 16) = true := decide_eq_true (by omega)
  simp only [Field.opcodeGpr, Field.gpr, Field.opcodeNumber, DecodeM.head, DecodeM.dialect,
    DecodeM.state, DecodeM.require, Bind.bind, Pure.pure, Parser.bind, hop, hb,
    show Bits.field op.toBitVec 0 3 = (op &&& 7).toNat from (u8_rm_eq op).symm,
    hlt16, Bool.true_or, ↓reduceIte,
    ← fastGpr_eq ((op &&& 7).toNat + rexB rexByte) (by omega)]

private theorem fastRm_state_eq {α : Type} (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : RegMem sz × DecodeState → Parser α)
    (g : RegMem sz → Nat → Nat → Nat → Option (α × Nat))
    (hcont : ∀ rm addr rem' off' c',
      fastRunParser rem'
        (f (rm, ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                .unscaled, addr, []⟩))
        bs off' c' = g rm rem' off' c') :
    fastRunParser rem
      ((Field.rm (sz := sz) ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                             .unscaled, none, []⟩).bind f)
      bs off consumed =
      fastRm sz rexByte m rem bs off consumed g := by
  let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                          .unscaled, none, []⟩
  change fastRunParser rem ((Field.rm (sz := sz) s).bind f) bs off consumed = _
  unfold fastRm
  rw [u8_mod_eq3]
  cases hm3 : ((m >>> 6).toNat == 3) with
  | true =>
    have hreg := field_rmReg_eq sz rexByte p66 lock rp map op m hm3 none []
    simp only [↓reduceIte, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm,
      DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3]
    change fastRunParser rem (((Field.rmReg (sz := sz) s).bind fun a => .ret (RegMem.reg a.1, a.2)).bind f)
      bs off consumed = _
    rw [hreg]; exact hcont _ none rem off consumed
  | false =>
    have hnotreg : (m >>> 6).toNat ≠ 3 := beq_eq_false_iff_ne.mp hm3
    simp only [Bool.false_eq_true, ↓reduceIte, Field.rm, DecodeM.regOrMem, DecodeM.isRegister,
      DecodeM.modrm, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3, parser_bind_assoc]
    exact fastReadMem64_state_eq rexByte p66 lock rp map op m hnotreg [] rem bs off consumed
      (fun a s' => f (.mem a, s')) (fun a rem' off' c' => g (.mem a) rem' off' c')
      (fun a addr rem' off' c' => hcont (.mem a) (some addr) rem' off' c')

private theorem fastRmSource_state_eq {α : Type} (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : RegMemImm sz → DecodeState → Parser α)
    (g : RegMemImm sz → Nat → Nat → Nat → Option (α × Nat))
    (hcont : ∀ rm addr rem' off' c',
      fastRunParser rem'
        (f rm ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
               .unscaled, addr, []⟩)
        bs off' c' = g rm rem' off' c') :
    fastRunParser rem
      ((Field.rmSource (sz := sz) ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                                   .unscaled, none, []⟩).bind fun x => f x.1 x.2)
      bs off consumed =
      fastRmSource sz rexByte m rem bs off consumed g := by
  let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                          .unscaled, none, []⟩
  change fastRunParser rem ((Field.rmSource (sz := sz) s).bind fun x => f x.1 x.2) bs off consumed = _
  unfold fastRmSource
  rw [u8_mod_eq3]
  cases hm3 : ((m >>> 6).toNat == 3) with
  | true =>
    have hreg := field_rmReg_eq sz rexByte p66 lock rp map op m hm3 none []
    simp only [↓reduceIte, Field.rmSource, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm,
      DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3]
    change fastRunParser rem (((Field.rmReg (sz := sz) s).bind fun a => .ret (RegMemImm.reg a.1, a.2)).bind
      fun x => f x.1 x.2) bs off consumed = _
    rw [hreg]; exact hcont _ none rem off consumed
  | false =>
    have hnotreg : (m >>> 6).toNat ≠ 3 := beq_eq_false_iff_ne.mp hm3
    simp only [Bool.false_eq_true, ↓reduceIte, Field.rmSource, DecodeM.regOrMem, DecodeM.isRegister,
      DecodeM.modrm, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3, parser_bind_assoc]
    exact fastReadMem64_state_eq rexByte p66 lock rp map op m hnotreg [] rem bs off consumed
      (fun a s' => f (.mem a) s') (fun a rem' off' c' => g (.mem a) rem' off' c')
      (fun a addr rem' off' c' => hcont (.mem a) (some addr) rem' off' c')

private theorem fastRmwDest_state_eq (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : RmwDest sz → DecodeM Instr)
    (g : RmwDest sz → Nat → Nat → Nat → Option (Instr × Nat))
    (hfkl : ∀ d, DKeepsLock (f d))
    (hcont : ∀ d addr rem' off' c',
      fastRunParser rem'
        ((f d ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
               .unscaled, addr, []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off' c' = g d rem' off' c') :
    fastRunParser rem
      ((Field.rmwDest (sz := sz) ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                                  .unscaled, none, if lock then [.lock] else []⟩).bind fun x =>
        (f x.1 x.2).bind fun z => (allUsed z.1 z.2).bind fun y => finishDecode (z.1, y.2))
      bs off consumed =
      fastRmwDest sz rexByte m lock rem bs off consumed g := by
  let u := if lock then [PrefixField.lock] else []
  let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                          .unscaled, none, u⟩
  change fastRunParser rem ((Field.rmwDest (sz := sz) s).bind fun x =>
    (f x.1 x.2).bind fun z => (allUsed z.1 z.2).bind fun y => finishDecode (z.1, y.2)) bs off consumed = _
  unfold fastRmwDest
  rw [u8_mod_eq3]
  cases hm3 : ((m >>> 6).toNat == 3) with
  | true =>
    have hreg := field_rmReg_eq sz rexByte p66 lock rp map op m hm3 none u
    simp only [↓reduceIte, Field.rmwDest, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3]
    change fastRunParser rem (((Field.rmReg (sz := sz) s).bind fun a => .ret (RmwDest.reg a.1, a.2)).bind
      fun x => (f x.1 x.2).bind fun z => (allUsed z.1 z.2).bind fun y => finishDecode (z.1, y.2))
      bs off consumed = _
    rw [hreg]; simp only [Parser.bind]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      exact fastRunParser_keepsLock rem _ bs off consumed (hfkl _ s (by simp [s, u]))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hcont _ none rem off consumed
  | false =>
    have hnotreg : (m >>> 6).toNat ≠ 3 := beq_eq_false_iff_ne.mp hm3
    have hlock_clear : s.unused.filter (· != .lock) = [] := by cases lock <;> rfl
    have hlock_head : s.head.lock = lock := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Field.rmwDest, Field.lock, DecodeM.isRegister,
      DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.consume, DecodeM.change,
      Bind.bind, Pure.pure, Parser.bind, show s.head.modrm = some m.toBitVec from rfl,
      ← u8_mod_eq, hm3, hlock_clear, hlock_head, parser_bind_assoc]
    exact fastReadMem64_state_eq rexByte p66 lock rp map op m hnotreg [] rem bs off consumed
      (fun a s' => (f (.mem (if lock then .locked else .unlocked) a) s').bind fun x =>
        (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
      (fun a rem' off' c' => g (.mem (if lock then .locked else .unlocked) a) rem' off' c')
      (fun a addr rem' off' c' => hcont (.mem (if lock then .locked else .unlocked) a) (some addr) rem' off' c')

private theorem fastExchanged_state_eq (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : RegMem sz → DecodeM Instr)
    (g : RegMem sz → Nat → Nat → Nat → Option (Instr × Nat))
    (hfkl : ∀ d, DKeepsLock (f d))
    (hcont : ∀ d addr rem' off' c',
      fastRunParser rem'
        ((f d ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
               .unscaled, addr, []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off' c' = g d rem' off' c') :
    fastRunParser rem
      ((exchanged (sz := sz) ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                              .unscaled, none, if lock then [.lock] else []⟩).bind fun x =>
        (f x.1 x.2).bind fun z => (allUsed z.1 z.2).bind fun y => finishDecode (z.1, y.2))
      bs off consumed =
      fastExchanged sz rexByte m lock rem bs off consumed g := by
  let u := if lock then [PrefixField.lock] else []
  let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                          .unscaled, none, u⟩
  change fastRunParser rem ((exchanged (sz := sz) s).bind fun x =>
    (f x.1 x.2).bind fun z => (allUsed z.1 z.2).bind fun y => finishDecode (z.1, y.2)) bs off consumed = _
  unfold fastExchanged
  rw [u8_mod_eq3]
  cases hm3 : ((m >>> 6).toNat == 3) with
  | true =>
    have hreg := field_rmReg_eq sz rexByte p66 lock rp map op m hm3 none u
    simp only [↓reduceIte, exchanged, Field.rm, DecodeM.regOrMem, DecodeM.isRegister,
      DecodeM.modrm, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3]
    change fastRunParser rem (((Field.rmReg (sz := sz) s).bind fun a => .ret (RegMem.reg a.1, a.2)).bind
      fun x => (f x.1 x.2).bind fun z => (allUsed z.1 z.2).bind fun y => finishDecode (z.1, y.2))
      bs off consumed = _
    rw [hreg]; simp only [Parser.bind]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      exact fastRunParser_keepsLock rem _ bs off consumed (hfkl _ s (by simp [s, u]))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hcont _ none rem off consumed
  | false =>
    have hnotreg : (m >>> 6).toNat ≠ 3 := beq_eq_false_iff_ne.mp hm3
    have hlock_clear : s.unused.filter (· != .lock) = [] := by cases lock <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, exchanged, Field.rm, DecodeM.regOrMem,
      DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.consume,
      DecodeM.change, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3, hlock_clear, parser_bind_assoc]
    exact fastReadMem64_state_eq rexByte p66 lock rp map op m hnotreg [] rem bs off consumed
      (fun a s' => (f (.mem a) s').bind fun x =>
        (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
      (fun a rem' off' c' => g (.mem a) rem' off' c')
      (fun a addr rem' off' c' => hcont (.mem a) (some addr) rem' off' c')

private theorem fastSkipOperand_state_eq {α : Type}
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : DecodeState → Parser α)
    (g : Nat → Nat → Nat → Option (α × Nat))
    (hcont : ∀ addr rem' off' c',
      fastRunParser rem'
        (f ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
            .unscaled, addr, []⟩)
        bs off' c' = g rem' off' c') :
    fastRunParser rem
      ((DecodeM.skipOperand ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                             .unscaled, none, []⟩).bind fun x => f x.2)
      bs off consumed =
      fastSkipOperand rexByte m rem bs off consumed g := by
  let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                          .unscaled, none, []⟩
  change fastRunParser rem ((DecodeM.skipOperand s).bind fun x => f x.2) bs off consumed = _
  unfold fastSkipOperand
  rw [u8_mod_eq3]
  cases hm3 : ((m >>> 6).toNat == 3) with
  | true =>
    simp only [↓reduceIte, DecodeM.skipOperand, DecodeM.regOrMem, DecodeM.isRegister,
      DecodeM.modrm, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3]
    exact hcont none rem off consumed
  | false =>
    have hnotreg : (m >>> 6).toNat ≠ 3 := beq_eq_false_iff_ne.mp hm3
    simp only [Bool.false_eq_true, ↓reduceIte, DecodeM.skipOperand, DecodeM.regOrMem,
      DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure,
      Parser.bind, show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3, parser_bind_assoc]
    exact fastReadMem64_state_eq rexByte p66 lock rp map op m hnotreg [] rem bs off consumed
      (fun _ s' => f s') (fun _ rem' off' c' => g rem' off' c')
      (fun _ addr rem' off' c' => hcont (some addr) rem' off' c')

/-! ### `fastRmOperands` / `fastRmwOperands` + `DecodeM` field evaluators -/

@[inline] def fastRmOperands {α : Type} (sz : Size) (rexByte m : UInt8)
    (readRight : Nat → ByteArray → Nat → Nat → (RegImm sz → Nat → Nat → Nat → Option α) → Option α)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : TwoOperands sz → Nat → Nat → Nat → Option α) : Option α :=
  if (m >>> 6) == 3 then
    let dst := fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte)
    readRight rem bs off consumed fun r rem' off' c' => k (.reg dst (Field.asSource r)) rem' off' c'
  else
    fastReadMem64 rexByte m rem bs off consumed fun a rem1 off1 c1 =>
      readRight rem1 bs off1 c1 fun r rem2 off2 c2 => k (.mem a r) rem2 off2 c2

@[inline] def fastRmwOperands {α : Type} (sz : Size) (rexByte m : UInt8) (lock : Bool)
    (readRight : Nat → ByteArray → Nat → Nat → (RegImm sz → Nat → Nat → Nat → Option α) → Option α)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (k : RmwOperands sz → Nat → Nat → Nat → Option α) : Option α :=
  if (m >>> 6) == 3 then
    if lock then none
    else
      let dst := fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte)
      readRight rem bs off consumed fun r rem' off' c' => k (.reg dst (Field.asSource r)) rem' off' c'
  else
    fastReadMem64 rexByte m rem bs off consumed fun a rem1 off1 c1 =>
      readRight rem1 bs off1 c1 fun r rem2 off2 c2 =>
        k (.mem (if lock then .locked else .unlocked) a r) rem2 off2 c2

private theorem fastRmOperands_state_eq {α : Type} (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (bs : ByteArray)
    (right : DecodeM (RegImm sz))
    (readRight : Nat → ByteArray → Nat → Nat → (RegImm sz → Nat → Nat → Nat → Option (α × Nat)) → Option (α × Nat))
    (hright : ∀ addr rem1 off1 c1 (f1 : RegImm sz → DecodeState → Parser α)
        (g1 : RegImm sz → Nat → Nat → Nat → Option (α × Nat)),
      (∀ r rem2 off2 c2,
        fastRunParser rem2
          (f1 r ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                 .unscaled, addr, []⟩)
          bs off2 c2 = g1 r rem2 off2 c2) →
      fastRunParser rem1
        ((right ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                 .unscaled, addr, []⟩).bind fun x => f1 x.1 x.2)
        bs off1 c1 = readRight rem1 bs off1 c1 g1)
    (rem off consumed : Nat)
    (f : TwoOperands sz → DecodeState → Parser α)
    (g : TwoOperands sz → Nat → Nat → Nat → Option (α × Nat))
    (hcont : ∀ ops addr rem' off' c',
      fastRunParser rem'
        (f ops ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                .unscaled, addr, []⟩)
        bs off' c' = g ops rem' off' c') :
    fastRunParser rem
      ((Field.rmOperands right ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                                .unscaled, none, []⟩).bind fun x => f x.1 x.2)
      bs off consumed =
      fastRmOperands sz rexByte m readRight rem bs off consumed g := by
  let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                          .unscaled, none, []⟩
  change fastRunParser rem ((Field.rmOperands right s).bind fun x => f x.1 x.2) bs off consumed = _
  unfold fastRmOperands
  rw [u8_mod_eq3]
  cases hm3 : ((m >>> 6).toNat == 3) with
  | true =>
    have hreg := field_rmReg_eq sz rexByte p66 lock rp map op m hm3 none []
    simp only [↓reduceIte, Field.rmOperands, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3]
    change fastRunParser rem
      ((((Field.rmReg (sz := sz) s).bind fun x => (right x.2).bind fun y =>
          .ret (TwoOperands.reg x.1 (Field.asSource y.1), y.2))).bind fun x => f x.1 x.2)
      bs off consumed = _
    rw [hreg]; simp only [Parser.bind, parser_bind_assoc]
    exact hright none rem off consumed
      (fun r s' => f (.reg (fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte)) (Field.asSource r)) s')
      (fun r rem' off' c' => g (.reg (fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte)) (Field.asSource r)) rem' off' c')
      (fun r rem2 off2 c2 => hcont _ none rem2 off2 c2)
  | false =>
    have hnotreg : (m >>> 6).toNat ≠ 3 := beq_eq_false_iff_ne.mp hm3
    simp only [Bool.false_eq_true, ↓reduceIte, Field.rmOperands, DecodeM.isRegister, DecodeM.modrm,
      DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3, parser_bind_assoc]
    exact fastReadMem64_state_eq rexByte p66 lock rp map op m hnotreg [] rem bs off consumed
      (fun a s' => (right s').bind fun y => f (.mem a y.1) y.2)
      (fun a rem1 off1 c1 => readRight rem1 bs off1 c1 fun r rem2 off2 c2 => g (.mem a r) rem2 off2 c2)
      (fun a addr rem1 off1 c1 =>
        hright (some addr) rem1 off1 c1 (fun r s' => f (.mem a r) s')
          (fun r rem2 off2 c2 => g (.mem a r) rem2 off2 c2)
          (fun r rem2 off2 c2 => hcont (.mem a r) (some addr) rem2 off2 c2))

private theorem fastRmwOperands_state_eq (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (bs : ByteArray)
    (right : DecodeM (RegImm sz))
    (hrkl : DKeepsLock right)
    (readRight : Nat → ByteArray → Nat → Nat → (RegImm sz → Nat → Nat → Nat → Option (Instr × Nat)) → Option (Instr × Nat))
    (hright : ∀ addr u rem1 off1 c1 (f1 : RegImm sz → DecodeState → Parser Instr)
        (g1 : RegImm sz → Nat → Nat → Nat → Option (Instr × Nat)),
      (∀ r rem2 off2 c2,
        fastRunParser rem2
          (f1 r ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                 .unscaled, addr, u⟩)
          bs off2 c2 = g1 r rem2 off2 c2) →
      fastRunParser rem1
        ((right ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                 .unscaled, addr, u⟩).bind fun x => f1 x.1 x.2)
        bs off1 c1 = readRight rem1 bs off1 c1 g1)
    (rem off consumed : Nat)
    (mk : RmwOperands sz → Instr) :
    fastRunParser rem
      ((Field.rmwOperands right ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                                 .unscaled, none, if lock then [.lock] else []⟩).bind fun x =>
        (allUsed (mk x.1) x.2).bind fun y => finishDecode (mk x.1, y.2))
      bs off consumed =
      fastRmwOperands sz rexByte m lock readRight rem bs off consumed
        (fun ops _ _ c' => some (mk ops, c')) := by
  let u := if lock then [PrefixField.lock] else []
  let s : DecodeState := ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                          .unscaled, none, u⟩
  have hhenc : s.head.encoding = .legacy := rfl
  have hall_nil : ∀ (i : Instr) (addr : Option ModrmAddress),
      (allUsed i ⟨liftDialect, s.head, .unscaled, addr, []⟩).bind (fun y => finishDecode (i, y.2)) = .ret i :=
    fun i addr => by
      simp only [allUsed, DecodeM.state, DecodeM.require, Bind.bind, Pure.pure, Parser.bind]
      exact finishDecode_legacy i ⟨liftDialect, s.head, .unscaled, addr, []⟩ hhenc
  change fastRunParser rem
    ((Field.rmwOperands right s).bind fun x =>
      (allUsed (mk x.1) x.2).bind fun y => finishDecode (mk x.1, y.2)) bs off consumed = _
  unfold fastRmwOperands
  rw [u8_mod_eq3]
  cases hm3 : ((m >>> 6).toNat == 3) with
  | true =>
    have hreg := field_rmReg_eq sz rexByte p66 lock rp map op m hm3 none u
    simp only [↓reduceIte, Field.rmwOperands, Field.rmOperands, DecodeM.isRegister, DecodeM.modrm,
      DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3]
    change fastRunParser rem
      ((((Field.rmReg (sz := sz) s).bind fun x => (right x.2).bind fun y =>
          .ret (TwoOperands.reg x.1 (Field.asSource y.1), y.2)).bind fun z =>
          Field.inPlace z.1 z.2).bind fun x =>
        (allUsed (mk x.1) x.2).bind fun y => finishDecode (mk x.1, y.2)) bs off consumed = _
    rw [hreg]; simp only [Parser.bind, parser_bind_assoc, Field.inPlace, Pure.pure]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : KeepsLock ((right s).bind fun y =>
          .ret (mk (.reg (fastReg sz (rexFlag rexByte) ((m &&& 7).toNat + rexB rexByte))
                (Field.asSource y.1)), y.2)) :=
        keepsLock_pbind (hrkl s (by simp [s, u])) (fun _ hs => hs)
      have hres := fastRunParser_keepsLock rem _ bs off consumed hkl
      simpa only [parser_bind_assoc, Parser.bind] using hres
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hright none [] rem off consumed
        (fun r s' => (allUsed (mk (.reg _ (Field.asSource r))) s').bind fun y => finishDecode (_, y.2))
        (fun r _ _ c' => some (mk (.reg _ (Field.asSource r)), c'))
        (fun r rem2 off2 c2 => by rw [hall_nil]; cases rem2 <;> rfl)
  | false =>
    have hnotreg : (m >>> 6).toNat ≠ 3 := beq_eq_false_iff_ne.mp hm3
    have hlock_clear : u.filter (· != .lock) = [] := by cases lock <;> rfl
    have hlock_head : s.head.lock = lock := rfl
    have hufx4 : u.filter (· != .x4) = u := by cases lock <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Field.rmwOperands, Field.rmOperands, DecodeM.isRegister,
      DecodeM.modrm, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
      show s.head.modrm = some m.toBitVec from rfl, ← u8_mod_eq, hm3, parser_bind_assoc]
    exact fastReadMem64_state_eq rexByte p66 lock rp map op m hnotreg u rem bs off consumed
      (fun a s' => (right s').bind fun y =>
        (Field.inPlace (.mem a y.1) y.2).bind fun z =>
          (allUsed (mk z.1) z.2).bind fun w => finishDecode (mk z.1, w.2))
      (fun a rem1 off1 c1 => readRight rem1 bs off1 c1 fun r _ _ c2 =>
        some (mk (.mem (if lock then .locked else .unlocked) a r), c2))
      (fun a addr rem1 off1 c1 => by
        rw [hufx4]
        exact hright (some addr) u rem1 off1 c1
          (fun r s' => (Field.inPlace (.mem a r) s').bind fun z =>
            (allUsed (mk z.1) z.2).bind fun w => finishDecode (mk z.1, w.2))
          (fun r _ _ c2 => some (mk (.mem (if lock then .locked else .unlocked) a r), c2))
          (fun r rem2 off2 c2 => by
            simp only [Field.inPlace, Field.lock, DecodeM.consume, DecodeM.change, DecodeM.head,
              DecodeM.state, Bind.bind, Pure.pure, Parser.bind, hlock_clear]
            rw [hall_nil]; cases rem2 <;> rfl))

private theorem right_regSource_eq (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8) :
    ∀ addr u rem1 off1 c1 (bs : ByteArray) (f1 : RegImm sz → DecodeState → Parser Instr)
        (g1 : RegImm sz → Nat → Nat → Nat → Option (Instr × Nat)),
      (∀ r rem2 off2 c2,
        fastRunParser rem2
          (f1 r ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                 .unscaled, addr, u⟩)
          bs off2 c2 = g1 r rem2 off2 c2) →
      fastRunParser rem1
        ((Field.regSource (sz := sz) ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                                      .unscaled, addr, u⟩).bind fun x => f1 x.1 x.2)
        bs off1 c1 =
        (fun rem _ off c k => k (.reg (fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte))) rem off c)
          rem1 bs off1 c1 g1 := by
  intro addr u rem1 off1 c1 bs f1 g1 hc
  unfold Field.regSource
  simp only [Bind.bind, Pure.pure]
  rw [field_reg_eq sz rexByte p66 lock rp map op m addr u]
  exact hc _ rem1 off1 c1

private theorem right_fullImm_eq (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8) :
    ∀ addr u rem1 off1 c1 (bs : ByteArray) (f1 : RegImm sz → DecodeState → Parser Instr)
        (g1 : RegImm sz → Nat → Nat → Nat → Option (Instr × Nat)),
      (∀ r rem2 off2 c2,
        fastRunParser rem2
          (f1 r ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                 .unscaled, addr, u⟩)
          bs off2 c2 = g1 r rem2 off2 c2) →
      fastRunParser rem1
        ((Field.fullImm (sz := sz) ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                                    .unscaled, addr, u⟩).bind fun x => f1 x.1 x.2)
        bs off1 c1 =
        (fun rem bs off c k => fastImm sz rem bs off c fun v rem' off' c' => k (.imm v) rem' off' c')
          rem1 bs off1 c1 g1 := by
  intro addr u rem1 off1 c1 bs f1 g1 hc
  simp only [Field.fullImm, Field.immSource, Field.imm, Field.signedFor, DecodeM.parse,
    Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
  rw [fastImm_eq sz rem1 bs off1 c1 (fun v => f1 (.imm v) _)]
  cases sz <;> dsimp only [fastImm]
  · unfold fastImm8; cases rem1 with | zero => rfl | succ _ => dsimp only; split <;> first | exact hc _ _ _ _ | rfl
  · unfold fastU16; rcases rem1 with _ | _ | _ <;> try rfl
    dsimp only; split <;> first | exact hc _ _ _ _ | rfl
  · unfold fastU32; rcases rem1 with _ | _ | _ | _ | _ <;> try rfl
    dsimp only; split <;> first | exact hc _ _ _ _ | rfl
  · unfold fastSigned32; rcases rem1 with _ | _ | _ | _ | _ <;> try rfl
    dsimp only; split <;> first | exact hc _ _ _ _ | rfl

private theorem right_byteImm_eq (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8) :
    ∀ addr u rem1 off1 c1 (bs : ByteArray) (f1 : RegImm sz → DecodeState → Parser Instr)
        (g1 : RegImm sz → Nat → Nat → Nat → Option (Instr × Nat)),
      (∀ r rem2 off2 c2,
        fastRunParser rem2
          (f1 r ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                 .unscaled, addr, u⟩)
          bs off2 c2 = g1 r rem2 off2 c2) →
      fastRunParser rem1
        ((Field.byteImm (sz := sz) ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                                    .unscaled, addr, u⟩).bind fun x => f1 x.1 x.2)
        bs off1 c1 =
        (fun rem bs off c k => fastSignedImm8 sz rem bs off c fun v rem' off' c' => k (.imm v) rem' off' c')
          rem1 bs off1 c1 g1 := by
  intro addr u rem1 off1 c1 bs f1 g1 hc
  simp only [Field.byteImm, Field.immSource, Field.signedImm8, Field.signedFor, DecodeM.parse,
    Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
  change fastRunParser rem1 ((Parser.signed 8).bind fun a => f1 (.imm (Bits.zext sz.bits a)) _) bs off1 c1 = _
  rw [fastSignedImm8_eq sz rem1 bs off1 c1 (fun v => f1 (.imm v) _)]
  cases sz <;> (unfold fastSignedImm8; cases rem1 with
    | zero => rfl
    | succ _ => dsimp only; split <;> first | exact hc _ _ _ _ | rfl)

/-! ### `DecodeM` pure field evaluators (universal over any `s : DecodeState`) -/

private theorem dm_opSize_eq (rexByte : UInt8) (p66 : Bool) (s : DecodeState)
    (hd : s.dialect = liftDialect) (hw : s.head.w = rexW rexByte) (h66 : s.head.prefix66 = p66) :
    DecodeM.opSize s = .ret (fastOpSize rexByte p66, s) := by
  simp only [DecodeM.opSize, DecodeM.operand64, DecodeM.in64BitMode, DecodeM.dialect,
    DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind, hd, hw, h66]
  unfold fastOpSize
  cases rexW rexByte <;> cases p66 <;> rfl

private theorem dm_opSizeOrByte_eq (rexByte : UInt8) (p66 : Bool) (op : UInt8) (s : DecodeState)
    (hd : s.dialect = liftDialect) (hw : s.head.w = rexW rexByte) (h66 : s.head.prefix66 = p66)
    (hop : s.head.opcode = op.toBitVec) (henc : s.head.encoding = .legacy) :
    DecodeM.opSizeOrByte s = .ret (fastOpSizeOrByte rexByte p66 op, s) := by
  have hbit0 : Bits.bit s.head.opcode 0 = ((op &&& 1) != 0) := by rw [hop]; exact (u8_bit0_eq op).symm
  unfold DecodeM.opSizeOrByte fastOpSizeOrByte
  simp only [DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind]
  rw [hbit0]
  cases ((op &&& 1) != 0) with
  | true =>
    simp only [↓reduceIte]
    rw [dm_opSize_eq rexByte p66 s hd hw h66]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, DecodeM.require, henc, beq_self_eq_true,
      Bool.true_or, Pure.pure, Parser.bind]

private theorem dm_stackOpSize_eq (rexByte : UInt8) (p66 : Bool) (s : DecodeState)
    (hd : s.dialect = liftDialect) (hw : s.head.w = rexW rexByte) (h66 : s.head.prefix66 = p66) :
    DecodeM.stackOpSize s = .ret (fastStackOpSize rexByte p66, s) := by
  unfold DecodeM.stackOpSize
  simp only [Bind.bind, Pure.pure]
  rw [dm_opSize_eq rexByte p66 s hd hw h66, fastStackOpSize_eq]
  simp only [DecodeM.in64BitMode, DecodeM.dialect, DecodeM.state, Bind.bind, Pure.pure, Parser.bind, hd]
  rfl

private theorem dm_branchOpSize_eq (s : DecodeState) (hd : s.dialect = liftDialect) :
    DecodeM.branchOpSize s = .ret (.b64, s) := by
  simp [DecodeM.branchOpSize, DecodeM.in64BitMode, DecodeM.amd, DecodeM.dialect, DecodeM.state,
    Bind.bind, Pure.pure, Parser.bind, hd, liftDialect, liftCpu, CpuModel.hasQuirk,
    Quirk.vendor, Dialect.is64Bit, Mode.is64Bit]

private theorem dm_addressSize_eq (s : DecodeState) (hd : s.dialect = liftDialect)
    (hp67 : s.head.prefix67 = false) :
    DecodeM.addressSize s = .ret (.b64, s) := by
  simp [DecodeM.addressSize, DecodeM.head, DecodeM.dialect, DecodeM.state,
    Bind.bind, Pure.pure, Parser.bind, hd, hp67, liftDialect, Mode.codeSize]

private theorem dm_cond_eq (op : UInt8) (s : DecodeState) (hop : s.head.opcode = op.toBitVec) :
    Field.cond s = .ret (fastCond (op &&& 15).toNat, s) := by
  have hlt : (op &&& 15).toNat < 16 := by
    rw [u8_lo4_eq]; exact (Bits.slice op.toBitVec 0 4).isLt
  simp only [Field.cond, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind,
    hop, ← u8_lo4_eq, ← fastCond_eq _ hlt]

private theorem afterHead_by_cands
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op : UInt8)
    (hvalid : map = 0 ∨ (map = 1 ∧ op ≠ 1 ∧ op ≠ 0xB9 ∧ op ≠ 0xFF))
    (cs : List (Variant × DecodeM Instr))
    (hc : candidates (mkLegacyOpHead rexByte p66 lock rp map op)
            (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp map op).opcode.toNat []) = cs)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp map op)) bs off consumed =
      fastRunParser rem
        ((firstFit cs ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none,
                       if lock then [.lock] else []⟩).bind finishDecode)
        bs off consumed := by
  rw [afterHead_lift_legacy_eq rexByte p66 lock rp map op hvalid]
  simp only [byLine, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind, hc]

private theorem op_bit0_false (op : UInt8) (heven : op.toNat % 2 = 0) :
    ((op &&& 1) != 0) = false := by
  have h1 : (op &&& 1).toNat = op.toNat % 2 := by
    simp only [UInt8.toNat_and, UInt8.reduceToNat]; simp [Nat.and_two_pow_sub_one_eq_mod op.toNat 1]
  have h2 : (op &&& 1) = 0 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (op &&& 1).toNat = 0; omega
  rw [h2]; rfl

private theorem op_bit0_true (op : UInt8) (hodd : op.toNat % 2 = 1) :
    ((op &&& 1) != 0) = true := by
  have h1 : (op &&& 1).toNat = op.toNat % 2 := by
    simp only [UInt8.toNat_and, UInt8.reduceToNat]; simp [Nat.and_two_pow_sub_one_eq_mod op.toNat 1]
  apply bne_iff_ne.mpr; intro heq; rw [heq] at h1; simp at h1; omega

private theorem dm_modrm_none_eq {α : Type}
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op : UInt8)
    (u : List PrefixField) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Byte × DecodeState → Parser α)
    (g : UInt8 → Nat → Nat → Nat → Option (α × Nat))
    (hcont : ∀ m rem' off' c',
      fastRunParser rem'
        (f (m.toBitVec, ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                         .unscaled, none, u⟩))
        bs off' c' = g m rem' off' c') :
    fastRunParser rem
      ((DecodeM.modrm ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, u⟩).bind f)
      bs off consumed =
      fastModrm rem bs off consumed g := by
  unfold DecodeM.modrm fastModrm
  simp only [DecodeM.head, DecodeM.state, DecodeM.parse, DecodeM.changeHead, DecodeM.change,
    Bind.bind, Pure.pure, Parser.byte, Parser.bind,
    show (mkLegacyOpHead rexByte p66 lock rp map op).modrm = none from rfl]
  cases rem with
  | zero => rfl
  | succ rem' =>
    simp only [fastRunParser]
    split
    · exact hcont bs[off] rem' (off + 1) (consumed + 1)
    · rfl

private theorem allUsed_finish_nil (i : Instr) (h : Head) (henc : h.encoding = .legacy)
    (addr : Option ModrmAddress) :
    (allUsed i ⟨liftDialect, h, .unscaled, addr, []⟩).bind (fun y => finishDecode (i, y.2)) =
      .ret i := by
  simp only [allUsed, DecodeM.state, DecodeM.require, Bind.bind, Pure.pure, Parser.bind]
  exact finishDecode_legacy i ⟨liftDialect, h, .unscaled, addr, []⟩ henc

private theorem fastRmwDest_pure_eq (sz : Size)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op m : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (mk : RmwDest sz → Instr) :
    fastRunParser rem
      ((Field.rmwDest (sz := sz) ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
                                  .unscaled, none, if lock then [.lock] else []⟩).bind fun x =>
        (allUsed (mk x.1) x.2).bind fun y => finishDecode (mk x.1, y.2))
      bs off consumed =
      fastRmwDest sz rexByte m lock rem bs off consumed (fun dst _ _ c2 => some (mk dst, c2)) := by
  exact fastRmwDest_state_eq sz rexByte p66 lock rp map op m rem bs off consumed
    (fun dst => pure (mk dst))
    (fun dst _ _ c2 => some (mk dst, c2))
    (fun _ => dkl_pure _)
    (fun dst addr rem2 off2 c2 => by
      simp only [Pure.pure, Parser.bind]; rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)

private theorem afterHead_single_uncond
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op : UInt8)
    (hvalid : map = 0 ∨ (map = 1 ∧ op ≠ 1 ∧ op ≠ 0xB9 ∧ op ≠ 0xFF))
    (read : DecodeM Instr)
    (hcand : candidates (mkLegacyOpHead rexByte p66 lock rp map op)
               (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp map op).opcode.toNat []) =
               [({ encoding := .legacy, tuple := .unscaled, conditions := [] }, read)])
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp map op)) bs off consumed =
      fastRunParser rem
        ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none,
                if lock then [.lock] else []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off consumed := by
  rw [afterHead_lift_legacy_eq rexByte p66 lock rp map op hvalid]
  simp only [byLine, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind, hcand,
    firstFit, allHold, DecodeM.change, parser_bind_assoc]

private theorem afterHead_single_uncond_nolock
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op : UInt8)
    (hvalid : map = 0 ∨ (map = 1 ∧ op ≠ 1 ∧ op ≠ 0xB9 ∧ op ≠ 0xFF))
    (read : DecodeM Instr) (hkl : DKeepsLock read)
    (hcand : candidates (mkLegacyOpHead rexByte p66 lock rp map op)
               (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp map op).opcode.toNat []) =
               [({ encoding := .legacy, tuple := .unscaled, conditions := [] }, read)])
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp map op)) bs off consumed =
      if lock then none
      else fastRunParser rem
        ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off consumed := by
  rw [afterHead_single_uncond rexByte p66 lock rp map op hvalid read hcand]
  cases lock with
  | true =>
    simp only [↓reduceIte]
    exact fastRunParser_keepsLock rem _ bs off consumed (hkl _ (by simp))
  | false => rfl

/-! ## Section 4: Direct Map-0 Scalar Decoders (`fastScalarMap0`) -/

@[inline] def mkAluRmwInstr (aluKind : UInt8) (sz : Size) (ops : RmwOperands sz) : Instr :=
  match aluKind.toNat with
  | 0 => .arithmetic (.alu .add sz (.inPlace ops) .set)
  | 1 => .arithmetic (.alu .or sz (.inPlace ops) .set)
  | 2 => .arithmetic (.withCarry .adc sz (.inPlace ops))
  | 3 => .arithmetic (.withCarry .sbb sz (.inPlace ops))
  | 4 => .arithmetic (.alu .and sz (.inPlace ops) .set)
  | 5 => .arithmetic (.alu .sub sz (.inPlace ops) .set)
  | _ => .arithmetic (.alu .xor sz (.inPlace ops) .set)

@[inline] def mkAluRegRmInstr (aluKind : UInt8) (sz : Size) (r : Reg sz) (s : RegMemImm sz) : Instr :=
  match aluKind.toNat with
  | 0 => .arithmetic (.alu .add sz (.inPlace (.reg r s)) .set)
  | 1 => .arithmetic (.alu .or sz (.inPlace (.reg r s)) .set)
  | 2 => .arithmetic (.withCarry .adc sz (.inPlace (.reg r s)))
  | 3 => .arithmetic (.withCarry .sbb sz (.inPlace (.reg r s)))
  | 4 => .arithmetic (.alu .and sz (.inPlace (.reg r s)) .set)
  | 5 => .arithmetic (.alu .sub sz (.inPlace (.reg r s)) .set)
  | 6 => .arithmetic (.alu .xor sz (.inPlace (.reg r s)) .set)
  | 7 => .arithmetic (.cmp sz (.reg r s))
  | _ => .move (.mov sz (.reg r s))

@[inline] def mkAluRaxImmInstr (aluKind : UInt8) (sz : Size) (v : Bits sz.bits) : Instr :=
  match aluKind.toNat with
  | 0 => .arithmetic (.alu .add sz (.inPlace (.reg (.low .rax) (.imm v))) .set)
  | 1 => .arithmetic (.alu .or sz (.inPlace (.reg (.low .rax) (.imm v))) .set)
  | 2 => .arithmetic (.withCarry .adc sz (.inPlace (.reg (.low .rax) (.imm v))))
  | 3 => .arithmetic (.withCarry .sbb sz (.inPlace (.reg (.low .rax) (.imm v))))
  | 4 => .arithmetic (.alu .and sz (.inPlace (.reg (.low .rax) (.imm v))) .set)
  | 5 => .arithmetic (.alu .sub sz (.inPlace (.reg (.low .rax) (.imm v))) .set)
  | 6 => .arithmetic (.alu .xor sz (.inPlace (.reg (.low .rax) (.imm v))) .set)
  | 7 => .arithmetic (.cmp sz (.reg (.low .rax) (.imm v)))
  | _ => .arithmetic (.test sz (.reg (.low .rax)) (.imm v))

@[noinline] def fastAluRmwReg (aluKind : UInt8)
    (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  let sz := fastOpSizeOrByte rexByte p66 op
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    let src : RegImm sz := .reg (fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte))
    fastRmwOperands sz rexByte m lock (fun rem _ off c k => k src rem off c) rem1 bs off1 c1
      fun ops _ _ c2 => some (mkAluRmwInstr aluKind sz ops, c2)

@[noinline] def fastTwoOpRmReg (isMov : Bool)
    (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSizeOrByte rexByte p66 op
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let src : RegImm sz := .reg (fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte))
      fastRmOperands sz rexByte m (fun rem _ off c k => k src rem off c) rem1 bs off1 c1
        fun ops _ _ c2 => some (if isMov then .move (.mov sz ops) else .arithmetic (.cmp sz ops), c2)

@[noinline] def fastRegRm (aluKind : UInt8)
    (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSizeOrByte rexByte p66 op
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let dst := fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)
      fastRmSource sz rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
        some (mkAluRegRmInstr aluKind sz dst src, c2)

@[noinline] def fastRaxImm (aluKind : UInt8)
    (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSizeOrByte rexByte p66 op
    fastImm sz rem bs off consumed fun v _ _ c1 => some (mkAluRaxImmInstr aluKind sz v, c1)

@[noinline] def fastGrp1 (sz : Size) (isByteImm : Bool)
    (rexByte : UInt8) (lock : Bool)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  let readImm := fun rem bs off c (k : RegImm sz → Nat → Nat → Nat → Option (Instr × Nat)) =>
    if isByteImm then fastSignedImm8 sz rem bs off c fun v rem' off' c' => k (.imm v) rem' off' c'
    else fastImm sz rem bs off c fun v rem' off' c' => k (.imm v) rem' off' c'
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    let d := (m >>> 3) &&& 7
    if d == 7 then
      if lock then none
      else fastRmOperands sz rexByte m readImm rem1 bs off1 c1 fun ops _ _ c2 =>
        some (.arithmetic (.cmp sz ops), c2)
    else
      fastRmwOperands sz rexByte m lock readImm rem1 bs off1 c1 fun ops _ _ c2 =>
        some (mkAluRmwInstr d sz ops, c2)

@[noinline] def fastShift (cntKind : UInt8) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSizeOrByte rexByte p66 op
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let d := ((m >>> 3) &&& 7).toNat
      fastRm sz rexByte m rem1 bs off1 c1 fun dst rem2 off2 c2 =>
        let finish (cnt : ShiftCount) (c3 : Nat) : Option (Instr × Nat) :=
          match d with
          | 0 => some (.shift (.shift .rol sz (.inPlace dst) cnt .set), c3)
          | 1 => some (.shift (.shift .ror sz (.inPlace dst) cnt .set), c3)
          | 2 => some (.shift (.carryRotate .left sz (.inPlace dst) cnt), c3)
          | 3 => some (.shift (.carryRotate .right sz (.inPlace dst) cnt), c3)
          | 4 | 6 => some (.shift (.shift .shl sz (.inPlace dst) cnt .set), c3)
          | 5 => some (.shift (.shift .shr sz (.inPlace dst) cnt .set), c3)
          | _ => some (.shift (.shift .sar sz (.inPlace dst) cnt .set), c3)
        if cntKind == 0 then
          fastImm8 rem2 bs off2 c2 fun imm _ _ c3 => finish (.imm imm) c3
        else if cntKind == 1 then
          finish (.imm 1#8) c2
        else
          finish .cl c2

@[noinline] def fastGrp3 (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  let sz := fastOpSizeOrByte rexByte p66 op
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    let d := ((m >>> 3) &&& 7).toNat
    if d == 2 || d == 3 then
      fastRmwDest sz rexByte m lock rem1 bs off1 c1 fun dst _ _ c2 =>
        some (if d == 2 then .arithmetic (.not sz (.inPlace dst))
              else .arithmetic (.unary .neg sz (.inPlace dst) .set), c2)
    else if lock then none
    else
      fastRm sz rexByte m rem1 bs off1 c1 fun dst rem2 off2 c2 =>
        match d with
        | 0 | 1 => fastImm sz rem2 bs off2 c2 fun imm _ _ c3 =>
                     some (.arithmetic (.test sz dst (.imm imm)), c3)
        | 4 => some (.arithmetic (.mul .unsigned sz dst .set), c2)
        | 5 => some (.arithmetic (.mul .signed sz dst .set), c2)
        | 6 => some (.arithmetic (.div .unsigned sz dst .set), c2)
        | _ => some (.arithmetic (.div .signed sz dst .set), c2)

@[noinline] def fastMovsxd (rexByte : UInt8) (p66 lock : Bool)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
      if rexW rexByte then
        fastRm .b32 rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
          some (.move (.extend .signed .b64 dst .b32 src), c2)
      else
        let sz : Size16Up := if p66 then .b16 else .b32
        let srcSz : Size32Down := if sz == .b16 then .b16 else .b32
        fastRm srcSz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
          some (.move (.extend .signed sz dst srcSz src), c2)

@[noinline] def fastImulImm (isByte : Bool) (rexByte : UInt8) (p66 lock : Bool)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSize rexByte p66
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
      fastRm sz.size rexByte m rem1 bs off1 c1 fun src rem2 off2 c2 =>
        if isByte then
          fastSignedImm8 sz.size rem2 bs off2 c2 fun imm _ _ c3 =>
            some (.arithmetic (.imulImm sz dst src imm .set), c3)
        else
          fastImm sz.size rem2 bs off2 c2 fun imm _ _ c3 =>
            some (.arithmetic (.imulImm sz dst src imm .set), c3)

@[noinline] def fastTestRmReg (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSizeOrByte rexByte p66 op
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let r := fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)
      fastRm sz rexByte m rem1 bs off1 c1 fun dst _ _ c2 =>
        some (.arithmetic (.test sz dst (.reg r)), c2)

@[noinline] def fastXchgRmReg (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  let sz := fastOpSizeOrByte rexByte p66 op
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    let r := fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)
    fastExchanged sz rexByte m lock rem1 bs off1 c1 fun dst _ _ c2 =>
      some (.exchange (.xchg sz dst r), c2)

@[noinline] def fastLea (rexByte : UInt8) (p66 lock : Bool)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSize rexByte p66
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      if (m >>> 6) == 3 then none
      else
        let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
        fastReadMem64 rexByte m rem1 bs off1 c1 fun a _ _ c2 =>
          some (.move (.lea sz dst a), c2)

@[noinline] def fastPopRm (rexByte : UInt8) (p66 lock : Bool)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    if ((m >>> 3) &&& 7) != 0 then none
    else if lock then none
    else
      let sz := fastStackOpSize rexByte p66
      fastRm sz.size rexByte m rem1 bs off1 c1 fun dst _ _ c2 =>
        some (.stack (.pop sz dst), c2)

@[noinline] def fastMovRmImm (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    if ((m >>> 3) &&& 7) != 0 then none
    else if lock then none
    else
      let sz := fastOpSizeOrByte rexByte p66 op
      fastRmOperands sz rexByte m
        (fun rem bs off c k => fastImm sz rem bs off c fun v rem' off' c' => k (.imm v) rem' off' c')
        rem1 bs off1 c1 fun ops _ _ c2 => some (.move (.mov sz ops), c2)

@[noinline] def fastGrp4 (rexByte : UInt8) (lock : Bool)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    let d := ((m >>> 3) &&& 7).toNat
    if d == 0 || d == 1 then
      fastRmwDest .b8 rexByte m lock rem1 bs off1 c1 fun dst _ _ c2 =>
        some (.arithmetic (.unary (if d == 0 then .inc else .dec) .b8 (.inPlace dst) .set), c2)
    else none

@[noinline] def fastGrp5 (rexByte : UInt8) (p66 lock : Bool)
    (rem : Nat) (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    let d := ((m >>> 3) &&& 7).toNat
    if d == 0 || d == 1 then
      let sz := (fastOpSize rexByte p66).size
      fastRmwDest sz rexByte m lock rem1 bs off1 c1 fun dst _ _ c2 =>
        some (.arithmetic (.unary (if d == 0 then .inc else .dec) sz (.inPlace dst) .set), c2)
    else if d == 2 || d == 4 then
      if lock then none
      else fastRm .b64 rexByte m rem1 bs off1 c1 fun dst _ _ c2 =>
        some (if d == 2 then .branch (.callIndirect .tracked .b64 dst)
              else .branch (.jmpIndirect .tracked .b64 dst), c2)
    else if d == 6 then
      if lock then none
      else
        let sz := fastStackOpSize rexByte p66
        fastRmSource sz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
          some (.stack (.push sz src), c2)
    else if d == 7 then none
    else fastDecodeAtFallback bs origPos

private theorem u8_hi4_eq (op : UInt8) : (op >>> 4).toNat = op.toNat / 16 := by
  cases op with | ofBitVec bv => revert bv; decide

private theorem u8_lo4_mod (op : UInt8) : (op &&& 15).toNat = op.toNat % 16 := by
  cases op with | ofBitVec bv => revert bv; decide

private theorem u8_bit3_eq (op : UInt8) : ((op &&& 8) == 0) = decide (op.toNat % 16 < 8) := by
  cases op with | ofBitVec bv => revert bv; decide

private theorem u8_hi5_eq (op : UInt8) : (op >>> 3).toNat = op.toNat / 8 := by
  cases op with | ofBitVec bv => revert bv; decide

private theorem u8_lo3_mod (op : UInt8) : (op &&& 7).toNat = op.toNat % 8 := by
  cases op with | ofBitVec bv => revert bv; decide

@[inline] def fastScalarMap0_0_3 (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  let grp := op >>> 3
  match (op &&& 7).toNat with
  | 0 | 1 =>
    if grp == 7 then fastTwoOpRmReg false rexByte p66 lock op rem bs off consumed
    else fastAluRmwReg grp rexByte p66 lock op rem bs off consumed
  | 2 | 3 => fastRegRm grp rexByte p66 lock op rem bs off consumed
  | 4 | 5 => fastRaxImm grp rexByte p66 lock op rem bs off consumed
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap0_row5 (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastStackOpSize rexByte p66
    let r := fastReg sz.size (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte)
    if (op &&& 8) == 0 then some (.stack (.push sz (.reg r)), consumed)
    else some (.stack (.pop sz (.reg r)), consumed)

@[inline] def fastScalarMap0_row6 (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 3 => fastMovsxd rexByte p66 lock rem bs off consumed
  | 8 =>
    if lock then none
    else
      let sz := fastStackOpSize rexByte p66
      fastImm sz.size rem bs off consumed fun v _ _ c1 => some (.stack (.push sz (.imm v)), c1)
  | 9 => fastImulImm false rexByte p66 lock rem bs off consumed
  | 10 =>
    if lock then none
    else
      let sz := fastStackOpSize rexByte p66
      fastSignedImm8 sz.size rem bs off consumed fun v _ _ c1 => some (.stack (.push sz (.imm v)), c1)
  | 11 => fastImulImm true rexByte p66 lock rem bs off consumed
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap0_row7 (rem : Nat) (lock : Bool) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else fastSigned8 rem bs off consumed fun d _ _ c1 =>
    some (.branch (.jcc (fastCond (op &&& 15).toNat) .b64 d), c1)

@[inline] def fastScalarMap0_row8 (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 0 => fastGrp1 .b8 false rexByte lock rem bs off consumed
  | 1 => fastGrp1 (fastOpSize rexByte p66).size false rexByte lock rem bs off consumed
  | 3 => fastGrp1 (fastOpSize rexByte p66).size true rexByte lock rem bs off consumed
  | 4 | 5 => fastTestRmReg rexByte p66 lock op rem bs off consumed
  | 6 | 7 => fastXchgRmReg rexByte p66 lock op rem bs off consumed
  | 8 | 9 => fastTwoOpRmReg true rexByte p66 lock op rem bs off consumed
  | 10 | 11 => fastRegRm 8 rexByte p66 lock op rem bs off consumed
  | 13 => fastLea rexByte p66 lock rem bs off consumed
  | 15 => fastPopRm rexByte p66 lock rem bs off consumed
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap0_row9 (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos consumed : Nat) : Option (Instr × Nat) :=
  let lo := (op &&& 15).toNat
  if lo == 0 then
    if rexB rexByte != 0 then
      match rp with
      | .rep => none
      | _ =>
        if lock then none
        else
          let sz := fastOpSize rexByte p66
          some (.exchange (.xchg sz.size (.reg (fastReg sz.size (rexFlag rexByte) (rexB rexByte))) (.low .rax)), consumed)
    else
      if lock then none
      else match rp with
        | .rep => some (.cache .pause, consumed)
        | _ => some (.move .nop, consumed)
  else if lo < 8 then
    if lock then none
    else
      let sz := fastOpSize rexByte p66
      some (.exchange (.xchg sz.size (.reg (fastReg sz.size (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte))) (.low .rax)), consumed)
  else if lo == 8 then
    if lock then none
    else
      let sz := fastOpSize rexByte p66
      some (.move (.extend .signed sz .rax (halfOf sz) (.reg (.low .rax))), consumed)
  else if lo == 9 then
    if lock then none
    else some (.move (.cwd (fastOpSize rexByte p66)), consumed)
  else fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap0_rowA (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 4 | 5 =>
    if lock then none
    else
      let tm : Times := if rp == .none then .once else .counted
      some (.string ⟨.movs .ds tm, fastOpSizeOrByte rexByte p66 op, .b64⟩, consumed)
  | 8 | 9 => fastRaxImm 8 rexByte p66 lock op rem bs off consumed
  | 10 | 11 =>
    if lock then none
    else
      let tm : Times := if rp == .none then .once else .counted
      some (.string ⟨.stos tm, fastOpSizeOrByte rexByte p66 op, .b64⟩, consumed)
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap0_rowB (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else if (op &&& 8) == 0 then
    fastImm8 rem bs off consumed fun v _ _ c1 =>
      some (.move (.mov .b8 (.reg (fastReg8 (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte)) (.imm v))), c1)
  else
    let sz := fastOpSize rexByte p66
    let dst := fastReg sz.size (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte)
    fastUnsigned sz.size rem bs off consumed fun v _ _ c1 =>
      some (.move (.mov sz.size (.reg dst (.imm v))), c1)

@[inline] def fastScalarMap0_rowC (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 0 | 1 => fastShift 0 rexByte p66 lock op rem bs off consumed
  | 3 => if lock then none else some (.branch (.ret .b64 0#16), consumed)
  | 6 | 7 => fastMovRmImm rexByte p66 lock op rem bs off consumed
  | 9 => if lock then none else some (.stack (.leave (fastStackOpSize rexByte p66)), consumed)
  | 12 => if lock then none else some (.far .int3, consumed)
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap0_rowD (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 0 | 1 => fastShift 1 rexByte p66 lock op rem bs off consumed
  | 2 | 3 => fastShift 2 rexByte p66 lock op rem bs off consumed
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap0_rowE (rem : Nat) (lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 8 =>
    if lock then none
    else fastSigned32 rem bs off consumed fun d _ _ c1 => some (.branch (.call .b64 d), c1)
  | 9 =>
    if lock then none
    else fastSigned32 rem bs off consumed fun d _ _ c1 => some (.branch (.jmp .b64 d), c1)
  | 11 =>
    if lock then none
    else fastSigned8 rem bs off consumed fun d _ _ c1 => some (.branch (.jmp .b64 d), c1)
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap0_rowF (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 5 => if lock then none else some (.flag .cmc, consumed)
  | 6 | 7 => fastGrp3 rexByte p66 lock op rem bs off consumed
  | 8 => if lock then none else some (.flag .clc, consumed)
  | 9 => if lock then none else some (.flag .stc, consumed)
  | 12 => if lock then none else some (.flag .cld, consumed)
  | 13 => if lock then none else some (.flag .std, consumed)
  | 14 => fastGrp4 rexByte lock rem bs off consumed
  | 15 => fastGrp5 rexByte p66 lock rem bs origPos off consumed
  | _ => fastDecodeAtFallback bs origPos

/-- Direct zero-allocation Map-0 scalar decoder covering all hot 1-byte opcodes;
    cold/uncommon opcodes delegate to `fastDecodeAtFallback`. -/
def fastScalarMap0 (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op >>> 4).toNat with
  | 0 | 1 | 2 | 3 => fastScalarMap0_0_3 rem rexByte p66 lock op bs origPos off consumed
  | 5 => fastScalarMap0_row5 rexByte p66 lock op consumed
  | 6 => fastScalarMap0_row6 rem rexByte p66 lock op bs origPos off consumed
  | 7 => fastScalarMap0_row7 rem lock op bs off consumed
  | 8 => fastScalarMap0_row8 rem rexByte p66 lock op bs origPos off consumed
  | 9 => fastScalarMap0_row9 rexByte p66 lock rp op bs origPos consumed
  | 10 => fastScalarMap0_rowA rem rexByte p66 lock rp op bs origPos off consumed
  | 11 => fastScalarMap0_rowB rem rexByte p66 lock op bs off consumed
  | 12 => fastScalarMap0_rowC rem rexByte p66 lock op bs origPos off consumed
  | 13 => fastScalarMap0_rowD rem rexByte p66 lock op bs origPos off consumed
  | 14 => fastScalarMap0_rowE rem lock op bs origPos off consumed
  | 15 => fastScalarMap0_rowF rem rexByte p66 lock op bs origPos off consumed
  | _ => fastDecodeAtFallback bs origPos



/-! ### Map-0 Family Equivalence Lemmas & `fastScalarMap0_eq` -/

private theorem fastAluRmwReg_eq (aluKind : UInt8) (rexByte : UInt8) (p66 lock : Bool)
    (rp : Rep) (op : UInt8) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    let read : DecodeM Instr := do
      let sz ← DecodeM.opSizeOrByte
      let ops ← Field.rmwOperands Field.regSource
      pure (mkAluRmwInstr aluKind sz ops)
    fastRunParser rem
      ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none,
              if lock then [.lock] else []⟩).bind fun x =>
        (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
      bs off consumed =
      fastAluRmwReg aluKind rexByte p66 lock op rem bs off consumed := by
  intro read
  unfold fastAluRmwReg read
  simp only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
  rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
  simp only [Parser.bind, Field.rmwOperands, Field.rmOperands, DecodeM.isRegister, Bind.bind,
    Pure.pure, parser_bind_assoc]
  apply dm_modrm_none_eq rexByte p66 lock rp 0 op (if lock then [.lock] else []) rem bs off consumed
  intro m rem1 off1 c1
  have h1 := fastRmwOperands_state_eq (fastOpSizeOrByte rexByte p66 op)
    rexByte p66 lock rp 0 op m bs Field.regSource dkl_regSource
    (fun rem _ off c k => k (.reg (fastReg _ (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte))) rem off c)
    (fun addr u r1 o1 cc1 f1 g1 hc => right_regSource_eq _ rexByte p66 lock rp 0 op m addr u r1 o1 cc1 bs f1 g1 hc)
    rem1 off1 c1 (mkAluRmwInstr aluKind _)
  simpa only [Field.rmwOperands, Field.rmOperands, DecodeM.isRegister, DecodeM.modrm,
    DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using h1

private theorem fastTwoOpRmReg_eq (isMov : Bool) (rexByte : UInt8) (p66 lock : Bool)
    (rp : Rep) (op : UInt8) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    let read : DecodeM Instr := do
      let sz ← DecodeM.opSizeOrByte
      let ops ← Field.rmOperands Field.regSource
      pure (if isMov then .move (.mov sz ops) else .arithmetic (.cmp sz ops))
    fastRunParser rem
      ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none,
              if lock then [.lock] else []⟩).bind fun x =>
        (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
      bs off consumed =
      fastTwoOpRmReg isMov rexByte p66 lock op rem bs off consumed := by
  intro read
  unfold fastTwoOpRmReg
  cases lock with
  | true =>
    simp only [↓reduceIte]
    have hkl : DKeepsLock read := dkl_bind dkl_opSizeOrByte fun _ =>
      dkl_bind (dkl_rmOperands dkl_regSource) fun _ => dkl_pure _
    exact fastRunParser_keepsLock rem _ bs off consumed (hkl _ (by simp))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, read, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
    simp only [Parser.bind, Field.rmOperands, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
    apply dm_modrm_none_eq rexByte p66 false rp 0 op [] rem bs off consumed
    intro m rem1 off1 c1
    have h1 := fastRmOperands_state_eq (fastOpSizeOrByte rexByte p66 op)
      rexByte p66 false rp 0 op m bs Field.regSource
      (fun rem _ off c k => k (.reg (fastReg _ (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte))) rem off c)
      (fun addr r1 o1 cc1 f1 g1 hc => right_regSource_eq _ rexByte p66 false rp 0 op m addr [] r1 o1 cc1 bs f1 g1 hc)
      rem1 off1 c1
      (fun ops s' => (allUsed (if isMov then .move (.mov _ ops) else .arithmetic (.cmp _ ops)) s').bind
        fun y => finishDecode (_, y.2))
      (fun ops _ _ c2 => some (if isMov then .move (.mov _ ops) else .arithmetic (.cmp _ ops), c2))
      (fun ops addr rem' off' c' => by
        rw [allUsed_finish_nil _ _ rfl addr]; cases rem' <;> rfl)
    simpa only [Field.rmOperands, DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state,
      Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using h1

private theorem reg_modrm_pull {α : Type} (sz : Size) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op : UInt8) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Reg sz × DecodeState → Parser α) :
    fastRunParser rem
      ((Field.reg (sz := sz) ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩).bind f)
      bs off consumed =
      fastModrm rem bs off consumed (fun m rem1 off1 c1 =>
        fastRunParser rem1
          (f (fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte),
              ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
               .unscaled, none, []⟩))
          bs off1 c1) := by
  have hpull :
      (Field.reg (sz := sz) ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩).bind f =
      (DecodeM.modrm ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩).bind
        fun x => (Field.reg (sz := sz) x.2).bind f := by
    cases sz <;> simp only [Field.reg, Field.register, Field.gpr, Field.regNumber, DecodeM.modrm,
      DecodeM.head, DecodeM.state, DecodeM.dialect, DecodeM.require, DecodeM.parse,
      DecodeM.changeHead, DecodeM.change, Bind.bind, Pure.pure, Parser.byte, Parser.bind,
      parser_bind_assoc, show (mkLegacyOpHead rexByte p66 lock rp map op).modrm = none from rfl]
  rw [hpull]
  apply dm_modrm_none_eq rexByte p66 lock rp map op [] rem bs off consumed
  intro m rem1 off1 c1
  rw [field_reg_eq sz rexByte p66 lock rp map op m none []]; rfl

private theorem fastRegRm_eq (aluKind : UInt8) (rexByte : UInt8) (p66 lock : Bool)
    (rp : Rep) (op : UInt8) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    let read : DecodeM Instr := do
      let sz ← DecodeM.opSizeOrByte
      let r ← Field.reg
      let rms ← Field.rmSource
      pure (mkAluRegRmInstr aluKind sz r rms)
    fastRunParser rem
      ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none,
              if lock then [.lock] else []⟩).bind fun x =>
        (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
      bs off consumed =
      fastRegRm aluKind rexByte p66 lock op rem bs off consumed := by
  intro read
  unfold fastRegRm
  cases lock with
  | true =>
    simp only [↓reduceIte]
    have hkl : DKeepsLock read := dkl_bind dkl_opSizeOrByte fun _ =>
      dkl_bind dkl_reg fun _ => dkl_bind dkl_rmSource fun _ => dkl_pure _
    exact fastRunParser_keepsLock rem _ bs off consumed (hkl _ (by simp))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, read, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
    simp only [Parser.bind]
    rw [reg_modrm_pull _ rexByte p66 false rp 0 op rem bs off consumed]
    unfold fastModrm
    cases rem with
    | zero => rfl
    | succ rem1 =>
      dsimp only; split
      · exact fastRmSource_state_eq _ rexByte p66 false rp 0 op bs[off] rem1 bs (off + 1) (consumed + 1)
          (fun src s' =>
            let r := fastReg (fastOpSizeOrByte rexByte p66 op) (rexFlag rexByte) (((bs[off] >>> 3) &&& 7).toNat + rexR rexByte)
            (allUsed (mkAluRegRmInstr aluKind (fastOpSizeOrByte rexByte p66 op) r src) s').bind fun y =>
              finishDecode (mkAluRegRmInstr aluKind (fastOpSizeOrByte rexByte p66 op) r src, y.2))
          (fun src _ _ c2 =>
            let r := fastReg (fastOpSizeOrByte rexByte p66 op) (rexFlag rexByte) (((bs[off] >>> 3) &&& 7).toNat + rexR rexByte)
            some (mkAluRegRmInstr aluKind (fastOpSizeOrByte rexByte p66 op) r src, c2))
          (fun src addr rem' off' c' => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem' <;> rfl)
      · rfl

private theorem fastRaxImm_eq (aluKind : UInt8) (rexByte : UInt8) (p66 lock : Bool)
    (rp : Rep) (op : UInt8) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    let read : DecodeM Instr := do
      let sz ← DecodeM.opSizeOrByte
      let v ← Field.imm sz
      pure (mkAluRaxImmInstr aluKind sz v)
    fastRunParser rem
      ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none,
              if lock then [.lock] else []⟩).bind fun x =>
        (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
      bs off consumed =
      fastRaxImm aluKind rexByte p66 lock op rem bs off consumed := by
  intro read
  unfold fastRaxImm
  cases lock with
  | true =>
    simp only [↓reduceIte]
    have hkl : DKeepsLock read := dkl_bind dkl_opSizeOrByte fun sz =>
      dkl_bind (dkl_imm sz) fun _ => dkl_pure _
    exact fastRunParser_keepsLock rem _ bs off consumed (hkl _ (by simp))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, read, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
    simp only [Field.imm, Field.signedFor, DecodeM.parse, Bind.bind, Pure.pure, Parser.bind,
      parser_bind_assoc]
    rw [fastImm_eq (fastOpSizeOrByte rexByte p66 op) rem bs off consumed
      (fun v => (allUsed (mkAluRaxImmInstr aluKind (fastOpSizeOrByte rexByte p66 op) v)
        ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 0 op, .unscaled, none, []⟩).bind
        fun y => finishDecode (mkAluRaxImmInstr aluKind (fastOpSizeOrByte rexByte p66 op) v, y.2))]
    cases fastOpSizeOrByte rexByte p66 op <;> dsimp only [fastImm]
    · unfold fastImm8
      cases rem with
      | zero => rfl
      | succ rem' =>
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem' <;> rfl
        · rfl
    · unfold fastU16
      rcases rem with _ | _ | rem' <;> try rfl
      dsimp only; split
      · rw [allUsed_finish_nil _ _ rfl none]; cases rem' <;> rfl
      · rfl
    · unfold fastU32
      rcases rem with _ | _ | _ | _ | rem' <;> try rfl
      dsimp only; split
      · rw [allUsed_finish_nil _ _ rfl none]; cases rem' <;> rfl
      · rfl
    · unfold fastSigned32
      rcases rem with _ | _ | _ | _ | rem' <;> try rfl
      dsimp only; split
      · rw [allUsed_finish_nil _ _ rfl none]; cases rem' <;> rfl
      · rfl

private theorem regGpr_modrm_pull {α : Type} (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (map : Nat) (op : UInt8) (rem : Nat) (bs : ByteArray) (off consumed : Nat)
    (f : Gpr × DecodeState → Parser α) :
    fastRunParser rem
      ((Field.regGpr ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩).bind f)
      bs off consumed =
      fastModrm rem bs off consumed (fun m rem1 off1 c1 =>
        fastRunParser rem1
          (f (fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte),
              ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some m.toBitVec },
               .unscaled, none, []⟩))
          bs off1 c1) := by
  have hpull :
      (Field.regGpr ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩).bind f =
      (DecodeM.modrm ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, []⟩).bind
        fun x => (Field.regGpr x.2).bind f := by
    simp only [Field.regGpr, Field.gpr, Field.regNumber, DecodeM.modrm, DecodeM.head, DecodeM.state,
      DecodeM.dialect, DecodeM.require, DecodeM.parse, DecodeM.changeHead, DecodeM.change,
      Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc,
      show (mkLegacyOpHead rexByte p66 lock rp map op).modrm = none from rfl]
  rw [hpull]
  apply dm_modrm_none_eq rexByte p66 lock rp map op [] rem bs off consumed
  intro m rem1 off1 c1
  rw [field_regGpr_eq rexByte p66 lock rp map op m none []]; rfl

private theorem firstFit_digit_modrm_pull
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (map : Nat) (op : UInt8)
    (u : List PrefixField) (k : Nat) (restCond : List When) (r0 : DecodeM Instr)
    (rest : List (Variant × DecodeM Instr)) :
    firstFit ((⟨.legacy, .digit k :: restCond, .unscaled⟩, r0) :: rest)
      ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp map op, .unscaled, none, u⟩ =
      .next fun b =>
        firstFit ((⟨.legacy, .digit k :: restCond, .unscaled⟩, r0) :: rest)
          ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp map op with modrm := some b }, .unscaled, none, u⟩ := by
  simp only [firstFit, allHold, When.holds, DecodeM.modrm, DecodeM.head, DecodeM.state,
    DecodeM.parse, DecodeM.changeHead, DecodeM.change, Bind.bind, Pure.pure, Parser.byte,
    Parser.bind, show (mkLegacyOpHead rexByte p66 lock rp map op).modrm = none from rfl]

private theorem allHold_digit_some (k : Nat) (d : Dialect) (h : Head) (m : UInt8)
    (t : TupleType) (a : Option ModrmAddress) (u : List PrefixField) :
    allHold [.digit k] ⟨d, { h with modrm := some m.toBitVec }, t, a, u⟩ =
      .ret ((((m >>> 3) &&& 7).toNat == k), ⟨d, { h with modrm := some m.toBitVec }, t, a, u⟩) := by
  simp only [allHold, When.holds, DecodeM.modrm, DecodeM.head, DecodeM.state,
    Bind.bind, Pure.pure, Parser.bind, ← u8_reg_eq]
  cases (((m >>> 3) &&& 7).toNat == k) <;> rfl

private theorem fastRunParser_next_eq_fastModrm {α : Type} (rem : Nat) (bs : ByteArray)
    (off consumed : Nat) (k : Byte → Parser α) (g : UInt8 → Nat → Nat → Nat → Option (α × Nat))
    (h : ∀ m rem1 off1 c1, fastRunParser rem1 (k m.toBitVec) bs off1 c1 = g m rem1 off1 c1) :
    fastRunParser rem (.next k) bs off consumed = fastModrm rem bs off consumed g := by
  unfold fastModrm
  cases rem with
  | zero => rfl
  | succ rem1 =>
    simp only [fastRunParser]
    split
    · exact h bs[off] rem1 (off + 1) (consumed + 1)
    · rfl

private theorem firstFit_8digits
    (r0 r1 r2 r3 r4 r5 r6 r7 : DecodeM Instr)
    (d : Dialect) (h : Head) (m : UInt8) (u : List PrefixField) :
    (firstFit [(⟨.legacy, [.digit 0], .unscaled⟩, r0), (⟨.legacy, [.digit 1], .unscaled⟩, r1),
               (⟨.legacy, [.digit 2], .unscaled⟩, r2), (⟨.legacy, [.digit 3], .unscaled⟩, r3),
               (⟨.legacy, [.digit 4], .unscaled⟩, r4), (⟨.legacy, [.digit 5], .unscaled⟩, r5),
               (⟨.legacy, [.digit 6], .unscaled⟩, r6), (⟨.legacy, [.digit 7], .unscaled⟩, r7)]
      ⟨d, { h with modrm := some m.toBitVec }, .unscaled, none, u⟩).bind finishDecode =
      let chosen := match ((m >>> 3) &&& 7).toNat with
        | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | 5 => r5 | 6 => r6 | _ => r7
      (chosen ⟨d, { h with modrm := some m.toBitVec }, .unscaled, none, u⟩).bind fun x =>
        (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2) := by
  have hdlt : ((m >>> 3) &&& 7).toNat < 8 := by rw [u8_reg_eq]; exact (Bits.slice m.toBitVec 3 3).isLt
  have hcases :
      ((m >>> 3) &&& 7).toNat = 0 ∨ ((m >>> 3) &&& 7).toNat = 1 ∨
      ((m >>> 3) &&& 7).toNat = 2 ∨ ((m >>> 3) &&& 7).toNat = 3 ∨
      ((m >>> 3) &&& 7).toNat = 4 ∨ ((m >>> 3) &&& 7).toNat = 5 ∨
      ((m >>> 3) &&& 7).toNat = 6 ∨ ((m >>> 3) &&& 7).toNat = 7 := by omega
  rcases hcases with hdeq | hdeq | hdeq | hdeq | hdeq | hdeq | hdeq | hdeq <;>
    simp only [firstFit, allHold_digit_some, hdeq, Nat.reduceBEq, DecodeM.change, Bind.bind,
      Pure.pure, Parser.bind, parser_bind_assoc]

private theorem u8_reg_eq7 (m : UInt8) : (((m >>> 3) &&& 7) == 7) = (((m >>> 3) &&& 7).toNat == 7) := by
  cases m with | ofBitVec bv => revert bv; decide

private theorem u8_reg_ne0 (m : UInt8) : (((m >>> 3) &&& 7) != 0) = (((m >>> 3) &&& 7).toNat != 0) := by
  cases m with | ofBitVec bv => revert bv; decide

private theorem fastGrp1_body_eq (sz : Size) (isByte : Bool)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (getSz : DecodeM Size)
    (hgetSz : ∀ (m : UInt8) (u' : List PrefixField),
      getSz ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m.toBitVec },
             .unscaled, none, u'⟩ =
        .ret (sz, ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m.toBitVec },
                   .unscaled, none, u'⟩))
    (hgetSz_kl : DKeepsLock getSz)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    let h := mkLegacyOpHead rexByte p66 lock rp 0 op
    let u := if lock then [PrefixField.lock] else []
    let mkImm : (s : Size) → DecodeM (RegImm s) := fun s =>
      if isByte then Field.byteImm (sz := s) else Field.fullImm (sz := s)
    let r0 : DecodeM Instr := do let s ← getSz; return .arithmetic (.alu .add s (.inPlace (← Field.rmwOperands (mkImm s))) .set)
    let r1 : DecodeM Instr := do let s ← getSz; return .arithmetic (.alu .or s (.inPlace (← Field.rmwOperands (mkImm s))) .set)
    let r2 : DecodeM Instr := do let s ← getSz; return .arithmetic (.withCarry .adc s (.inPlace (← Field.rmwOperands (mkImm s))))
    let r3 : DecodeM Instr := do let s ← getSz; return .arithmetic (.withCarry .sbb s (.inPlace (← Field.rmwOperands (mkImm s))))
    let r4 : DecodeM Instr := do let s ← getSz; return .arithmetic (.alu .and s (.inPlace (← Field.rmwOperands (mkImm s))) .set)
    let r5 : DecodeM Instr := do let s ← getSz; return .arithmetic (.alu .sub s (.inPlace (← Field.rmwOperands (mkImm s))) .set)
    let r6 : DecodeM Instr := do let s ← getSz; return .arithmetic (.alu .xor s (.inPlace (← Field.rmwOperands (mkImm s))) .set)
    let r7 : DecodeM Instr := do let s ← getSz; return .arithmetic (.cmp s (← Field.rmOperands (mkImm s)))
    fastRunParser rem
      ((firstFit [(⟨.legacy, [.digit 0], .unscaled⟩, r0), (⟨.legacy, [.digit 1], .unscaled⟩, r1),
                  (⟨.legacy, [.digit 2], .unscaled⟩, r2), (⟨.legacy, [.digit 3], .unscaled⟩, r3),
                  (⟨.legacy, [.digit 4], .unscaled⟩, r4), (⟨.legacy, [.digit 5], .unscaled⟩, r5),
                  (⟨.legacy, [.digit 6], .unscaled⟩, r6), (⟨.legacy, [.digit 7], .unscaled⟩, r7)]
        ⟨liftDialect, h, .unscaled, none, u⟩).bind finishDecode)
      bs off consumed =
      fastGrp1 sz isByte rexByte lock rem bs off consumed := by
  intro h u mkImm r0 r1 r2 r3 r4 r5 r6 r7
  rw [firstFit_digit_modrm_pull rexByte p66 lock rp 0 op u 0 [] r0]
  simp only [Parser.bind]
  unfold fastGrp1
  apply fastRunParser_next_eq_fastModrm
  intro m rem1 off1 c1
  rw [firstFit_8digits r0 r1 r2 r3 r4 r5 r6 r7 liftDialect h m u]
  have hmkImm_kl : ∀ s, DKeepsLock (mkImm s) := fun s => by
    cases isByte <;> simp only [mkImm, Bool.false_eq_true, ↓reduceIte]
    · exact dkl_fullImm
    · exact dkl_byteImm
  let readImm := fun rem bs off c (k : RegImm sz → Nat → Nat → Nat → Option (Instr × Nat)) =>
    if isByte then fastSignedImm8 sz rem bs off c fun v rem' off' c' => k (.imm v) rem' off' c'
    else fastImm sz rem bs off c fun v rem' off' c' => k (.imm v) rem' off' c'
  have hright : ∀ addr u' r1' o1' cc1' (f1 : RegImm sz → DecodeState → Parser Instr)
      (g1 : RegImm sz → Nat → Nat → Nat → Option (Instr × Nat)),
      (∀ r rem2 off2 c2,
        fastRunParser rem2
          (f1 r ⟨liftDialect, { h with modrm := some m.toBitVec }, .unscaled, addr, u'⟩)
          bs off2 c2 = g1 r rem2 off2 c2) →
      fastRunParser r1'
        ((mkImm sz ⟨liftDialect, { h with modrm := some m.toBitVec }, .unscaled, addr, u'⟩).bind
          fun x => f1 x.1 x.2)
        bs o1' cc1' = readImm r1' bs o1' cc1' g1 := by
    intro addr u' r1' o1' cc1' f1 g1 hc
    cases isByte <;> simp only [mkImm, readImm, Bool.false_eq_true, ↓reduceIte]
    · exact right_fullImm_eq sz rexByte p66 lock rp 0 op m addr u' r1' o1' cc1' bs f1 g1 hc
    · exact right_byteImm_eq sz rexByte p66 lock rp 0 op m addr u' r1' o1' cc1' bs f1 g1 hc
  have hdlt : ((m >>> 3) &&& 7).toNat < 8 := by rw [u8_reg_eq]; exact (Bits.slice m.toBitVec 3 3).isLt
  dsimp only
  rw [u8_reg_eq7]
  cases hd7 : (((m >>> 3) &&& 7).toNat == 7) with
  | true =>
    have hdeq : ((m >>> 3) &&& 7).toNat = 7 := beq_iff_eq.mp hd7
    simp only [↓reduceIte, hdeq]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : DKeepsLock r7 := dkl_bind hgetSz_kl fun s =>
        dkl_bind (dkl_rmOperands (hmkImm_kl s)) fun _ => dkl_pure _
      exact fastRunParser_keepsLock rem1 _ bs off1 c1 (hkl _ (by simp [u]))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, r7, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      change fastRunParser rem1 ((getSz ⟨liftDialect, { h with modrm := some m.toBitVec }, .unscaled, none, []⟩).bind _) bs off1 c1 = _
      rw [hgetSz m []]
      simp only [Parser.bind]
      exact fastRmOperands_state_eq sz rexByte p66 false rp 0 op m bs (mkImm sz) readImm
        (fun addr r1' o1' cc1' f1 g1 hc => hright addr [] r1' o1' cc1' f1 g1 hc)
        rem1 off1 c1
        (fun ops s' => (allUsed (.arithmetic (.cmp sz ops)) s').bind fun y => finishDecode (_, y.2))
        (fun ops _ _ c2 => some (.arithmetic (.cmp sz ops), c2))
        (fun ops addr rem' off' c' => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem' <;> rfl)
  | false =>
    have hdne : ((m >>> 3) &&& 7).toNat ≠ 7 := beq_eq_false_iff_ne.mp hd7
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrmw := fun (k : UInt8) =>
      fastRmwOperands_state_eq sz rexByte p66 lock rp 0 op m bs (mkImm sz) (hmkImm_kl sz) readImm
        hright rem1 off1 c1 (mkAluRmwInstr k sz)
    have hto : ((m >>> 3) &&& 7).toNat < 7 := by omega
    have hstep_rmw : ∀ (k : Nat) (hk : ((m >>> 3) &&& 7).toNat = k),
        fastRunParser rem1
          (((do let s ← getSz; pure (mkAluRmwInstr ((m >>> 3) &&& 7) s (← Field.rmwOperands (mkImm s))))
              ⟨liftDialect, { h with modrm := some m.toBitVec }, .unscaled, none, u⟩).bind fun x =>
            (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
          bs off1 c1 =
          fastRmwOperands sz rexByte m lock readImm rem1 bs off1 c1 fun ops _ _ c2 =>
            some (mkAluRmwInstr ((m >>> 3) &&& 7) sz ops, c2) := by
      intro k _
      simp only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [hgetSz m u]
      simp only [Parser.bind]
      exact hrmw ((m >>> 3) &&& 7)
    cases h0 : ((m >>> 3) &&& 7).toNat with
    | zero => have hs := hstep_rmw 0 h0; simp only [mkAluRmwInstr, h0] at hs ⊢; exact hs
    | succ d1 => cases d1 with
      | zero => have hs := hstep_rmw 1 h0; simp only [mkAluRmwInstr, h0] at hs ⊢; exact hs
      | succ d2 => cases d2 with
        | zero => have hs := hstep_rmw 2 h0; simp only [mkAluRmwInstr, h0] at hs ⊢; exact hs
        | succ d3 => cases d3 with
          | zero => have hs := hstep_rmw 3 h0; simp only [mkAluRmwInstr, h0] at hs ⊢; exact hs
          | succ d4 => cases d4 with
            | zero => have hs := hstep_rmw 4 h0; simp only [mkAluRmwInstr, h0] at hs ⊢; exact hs
            | succ d5 => cases d5 with
              | zero => have hs := hstep_rmw 5 h0; simp only [mkAluRmwInstr, h0] at hs ⊢; exact hs
              | succ d6 => cases d6 with
                | zero => have hs := hstep_rmw 6 h0; simp only [mkAluRmwInstr, h0] at hs ⊢; exact hs
                | succ _ => omega

private theorem fastShift_body_eq (cntKind : UInt8) (rexByte : UInt8) (p66 lock : Bool)
    (rp : Rep) (op : UInt8) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    let h := mkLegacyOpHead rexByte p66 lock rp 0 op
    let u := if lock then [PrefixField.lock] else []
    let cntM : DecodeM ShiftCount :=
      if cntKind == 0 then do return .imm (← Field.imm8)
      else if cntKind == 1 then pure (.imm 1#8)
      else pure .cl
    let mkR (d : Nat) : DecodeM Instr := do
      let sz ← DecodeM.opSizeOrByte
      let dst ← Field.rm
      let cnt ← cntM
      match d with
      | 0 => pure (.shift (.shift .rol sz (.inPlace dst) cnt .set))
      | 1 => pure (.shift (.shift .ror sz (.inPlace dst) cnt .set))
      | 2 => pure (.shift (.carryRotate .left sz (.inPlace dst) cnt))
      | 3 => pure (.shift (.carryRotate .right sz (.inPlace dst) cnt))
      | 4 | 6 => pure (.shift (.shift .shl sz (.inPlace dst) cnt .set))
      | 5 => pure (.shift (.shift .shr sz (.inPlace dst) cnt .set))
      | _ => pure (.shift (.shift .sar sz (.inPlace dst) cnt .set))
    fastRunParser rem
      ((firstFit [(⟨.legacy, [.digit 0], .unscaled⟩, mkR 0), (⟨.legacy, [.digit 1], .unscaled⟩, mkR 1),
                  (⟨.legacy, [.digit 2], .unscaled⟩, mkR 2), (⟨.legacy, [.digit 3], .unscaled⟩, mkR 3),
                  (⟨.legacy, [.digit 4], .unscaled⟩, mkR 4), (⟨.legacy, [.digit 5], .unscaled⟩, mkR 5),
                  (⟨.legacy, [.digit 6], .unscaled⟩, mkR 6), (⟨.legacy, [.digit 7], .unscaled⟩, mkR 7)]
        ⟨liftDialect, h, .unscaled, none, u⟩).bind finishDecode)
      bs off consumed =
      fastShift cntKind rexByte p66 lock op rem bs off consumed := by
  intro h u cntM mkR
  unfold fastShift
  have hcnt_kl : DKeepsLock cntM := by
    unfold cntM
    split
    · exact dkl_bind dkl_imm8 fun _ => dkl_pure _
    · split <;> exact dkl_pure _
  have hmkR_kl : ∀ d, DKeepsLock (mkR d) := fun d =>
    dkl_bind dkl_opSizeOrByte fun _ => dkl_bind dkl_rm fun _ => dkl_bind hcnt_kl fun _ =>
      by rcases d with _ | _ | _ | _ | _ | _ | _ | _ <;> exact dkl_pure _
  rw [firstFit_digit_modrm_pull rexByte p66 lock rp 0 op u 0 [] (mkR 0)]
  simp only [Parser.bind]
  cases lock with
  | true =>
    simp only [↓reduceIte]
    cases rem with
    | zero => rfl
    | succ rem1 =>
      simp only [fastRunParser]; split
      · rw [firstFit_8digits (mkR 0) (mkR 1) (mkR 2) (mkR 3) (mkR 4) (mkR 5) (mkR 6) (mkR 7) liftDialect h bs[off] u]
        have hmem : PrefixField.lock ∈ u := by simp [u]
        have hchosen : ∀ dg : Nat,
            DKeepsLock
              (match dg with
               | 0 => mkR 0 | 1 => mkR 1 | 2 => mkR 2 | 3 => mkR 3
               | 4 => mkR 4 | 5 => mkR 5 | 6 => mkR 6 | _ => mkR 7) := fun dg => by
          have hdg : dg = 0 ∨ dg = 1 ∨ dg = 2 ∨ dg = 3 ∨ dg = 4 ∨ dg = 5 ∨ dg = 6 ∨ 7 ≤ dg := by omega
          rcases hdg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h7
          · exact hmkR_kl 0
          · exact hmkR_kl 1
          · exact hmkR_kl 2
          · exact hmkR_kl 3
          · exact hmkR_kl 4
          · exact hmkR_kl 5
          · exact hmkR_kl 6
          · rcases dg with _ | _ | _ | _ | _ | _ | _ | n <;> first | exact hmkR_kl 7 | omega
        exact fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1) (hchosen _ _ hmem)
      · rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply fastRunParser_next_eq_fastModrm
    intro m rem1 off1 c1
    rw [firstFit_8digits (mkR 0) (mkR 1) (mkR 2) (mkR 3) (mkR 4) (mkR 5) (mkR 6) (mkR 7) liftDialect h m u]
    have hdlt : ((m >>> 3) &&& 7).toNat < 8 := by rw [u8_reg_eq]; exact (Bits.slice m.toBitVec 3 3).isLt
    have hstep : ∀ d,
        fastRunParser rem1
          ((mkR d ⟨liftDialect, { h with modrm := some m.toBitVec }, .unscaled, none, []⟩).bind fun x =>
            (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
          bs off1 c1 =
        fastRm (fastOpSizeOrByte rexByte p66 op) rexByte m rem1 bs off1 c1 fun dst rem2 off2 c2 =>
          let sz := fastOpSizeOrByte rexByte p66 op
          let finish (cnt : ShiftCount) (c3 : Nat) : Option (Instr × Nat) :=
            match d with
            | 0 => some (.shift (.shift .rol sz (.inPlace dst) cnt .set), c3)
            | 1 => some (.shift (.shift .ror sz (.inPlace dst) cnt .set), c3)
            | 2 => some (.shift (.carryRotate .left sz (.inPlace dst) cnt), c3)
            | 3 => some (.shift (.carryRotate .right sz (.inPlace dst) cnt), c3)
            | 4 | 6 => some (.shift (.shift .shl sz (.inPlace dst) cnt .set), c3)
            | 5 => some (.shift (.shift .shr sz (.inPlace dst) cnt .set), c3)
            | _ => some (.shift (.shift .sar sz (.inPlace dst) cnt .set), c3)
          if cntKind == 0 then fastImm8 rem2 bs off2 c2 fun imm _ _ c3 => finish (.imm imm) c3
          else if cntKind == 1 then finish (.imm 1#8) c2
          else finish .cl c2 := by
      intro d
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ <;> (
        dsimp only [mkR]
        simp only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
        simp only [Parser.bind]
        apply fastRm_state_eq _ rexByte p66 false rp 0 op m rem1 bs off1 c1
        intro dst addr rem2 off2 c2
        have hfin : ∀ (i : Instr) rem3 off3 c3,
            fastRunParser rem3
              ((allUsed i ⟨liftDialect, { mkLegacyOpHead rexByte p66 false rp 0 op with modrm := some m.toBitVec }, .unscaled, addr, []⟩).bind
                fun y => finishDecode (i, y.2))
              bs off3 c3 = some (i, c3) := fun i rem3 off3 c3 => by
          rw [allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl
        cases hc0 : (cntKind == 0) with
        | true =>
          simp only [cntM, hc0, ↓reduceIte, Field.imm8, Field.unsigned, DecodeM.parse,
            Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
          apply fastImm8_apply rem2 bs off2 c2
          intro b rem3 off3 c3
          rw [zext8_ofBytes64]
          exact hfin _ rem3 off3 c3
        | false =>
          cases hc1 : (cntKind == 1) with
          | true =>
            simp only [cntM, hc0, hc1, Bool.false_eq_true, ↓reduceIte, Pure.pure, Parser.bind]
            exact hfin _ rem2 off2 c2
          | false =>
            simp only [cntM, hc0, hc1, Bool.false_eq_true, ↓reduceIte, Pure.pure, Parser.bind]
            exact hfin _ rem2 off2 c2)
    dsimp only
    generalize ((m >>> 3) &&& 7).toNat = dg at hdlt ⊢
    have hcases : dg = 0 ∨ dg = 1 ∨ dg = 2 ∨ dg = 3 ∨ dg = 4 ∨ dg = 5 ∨ dg = 6 ∨ dg = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstep 0
    · exact hstep 1
    · exact hstep 2
    · exact hstep 3
    · exact hstep 4
    · exact hstep 5
    · exact hstep 6
    · exact hstep 7

private theorem fastGrp3_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0xF6 ∨ op.toNat = 0xF7)
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastGrp3 rexByte p66 lock op rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 15 (by rcases hop with h1 | h1 <;> omega)
    (Or.inr (by rcases hop with h1 | h1 <;> omega))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
      [(⟨.legacy, [.digit 0], .unscaled⟩, do return .arithmetic (.test (← DecodeM.opSizeOrByte) (← Field.rm) (← Field.fullImm))),
       (⟨.legacy, [.digit 1], .unscaled⟩, do return .arithmetic (.test (← DecodeM.opSizeOrByte) (← Field.rm) (← Field.fullImm))),
       (⟨.legacy, [.digit 2], .unscaled⟩, do return .arithmetic (.not (← DecodeM.opSizeOrByte) (.inPlace (← Field.rmwDest)))),
       (⟨.legacy, [.digit 3], .unscaled⟩, do return .arithmetic (.unary .neg (← DecodeM.opSizeOrByte) (.inPlace (← Field.rmwDest)) .set)),
       (⟨.legacy, [.digit 4], .unscaled⟩, do return .arithmetic (.mul .unsigned (← DecodeM.opSizeOrByte) (← Field.rm) .set)),
       (⟨.legacy, [.digit 5], .unscaled⟩, do return .arithmetic (.mul .signed (← DecodeM.opSizeOrByte) (← Field.rm) .set)),
       (⟨.legacy, [.digit 6], .unscaled⟩, do return .arithmetic (.div .unsigned (← DecodeM.opSizeOrByte) (← Field.rm) .set)),
       (⟨.legacy, [.digit 7], .unscaled⟩, do return .arithmetic (.div .signed (← DecodeM.opSizeOrByte) (← Field.rm) .set))] := by
    rw [hrow]; rcases hop with h1 | h1 <;> (rw [h1]; rfl)
  rw [afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ hcand]
  rw [firstFit_digit_modrm_pull rexByte p66 lock rp 0 op (if lock then [.lock] else []) 0 []]
  simp only [Parser.bind]
  unfold fastGrp3
  apply fastRunParser_next_eq_fastModrm
  intro m rem1 off1 c1
  rw [firstFit_8digits _ _ _ _ _ _ _ _ liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op) m]
  have hdlt : ((m >>> 3) &&& 7).toNat < 8 := by rw [u8_reg_eq]; exact (Bits.slice m.toBitVec 3 3).isLt
  have htest_branch :
      fastRunParser rem1
        (((do return .arithmetic (.test (← DecodeM.opSizeOrByte) (← Field.rm) (← Field.fullImm)) : DecodeM Instr)
          ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m.toBitVec },
           .unscaled, none, if lock then [.lock] else []⟩).bind
          fun x => (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off1 c1 =
      if lock then none
      else fastRm (fastOpSizeOrByte rexByte p66 op) rexByte m rem1 bs off1 c1 fun dst rem2 off2 c2 =>
        fastImm (fastOpSizeOrByte rexByte p66 op) rem2 bs off2 c2 fun imm _ _ c3 =>
          some (.arithmetic (.test (fastOpSizeOrByte rexByte p66 op) dst (.imm imm)), c3) := by
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : DKeepsLock (do return .arithmetic (.test (← DecodeM.opSizeOrByte) (← Field.rm) (← Field.fullImm)) : DecodeM Instr) :=
        dkl_bind dkl_opSizeOrByte fun _ => dkl_bind dkl_rm fun _ => dkl_bind dkl_fullImm fun _ => dkl_pure _
      exact fastRunParser_keepsLock rem1 _ bs off1 c1 (hkl _ (by simp))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
      simp only [Parser.bind]
      apply fastRm_state_eq _ rexByte p66 false rp 0 op m rem1 bs off1 c1
      intro dst addr rem2 off2 c2
      exact right_fullImm_eq _ rexByte p66 false rp 0 op m addr [] rem2 off2 c2 bs
        (fun imm s' => (allUsed (.arithmetic (.test _ dst imm)) s').bind fun y => finishDecode (_, y.2))
        (fun imm _ _ c3 => some (.arithmetic (.test _ dst imm), c3))
        (fun imm rem3 off3 c3 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl)
  have hmuldiv : ∀ (mk : (sz : Size) → RegMem sz → Instr),
      fastRunParser rem1
        (((do let sz ← DecodeM.opSizeOrByte; return mk sz (← Field.rm) : DecodeM Instr)
          ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m.toBitVec },
           .unscaled, none, if lock then [.lock] else []⟩).bind
          fun x => (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off1 c1 =
      if lock then none
      else fastRm (fastOpSizeOrByte rexByte p66 op) rexByte m rem1 bs off1 c1 fun dst _ _ c2 =>
        some (mk (fastOpSizeOrByte rexByte p66 op) dst, c2) := by
    intro mk
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : DKeepsLock (do let sz ← DecodeM.opSizeOrByte; return mk sz (← Field.rm)) :=
        dkl_bind dkl_opSizeOrByte fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
      exact fastRunParser_keepsLock rem1 _ bs off1 c1 (hkl _ (by simp))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
      simp only [Parser.bind]
      apply fastRm_state_eq _ rexByte p66 false rp 0 op m rem1 bs off1 c1
      intro dst addr rem2 off2 c2
      rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
  have hnotneg : ∀ (mk : (sz : Size) → RmwDest sz → Instr),
      fastRunParser rem1
        (((do let sz ← DecodeM.opSizeOrByte; return mk sz (← Field.rmwDest) : DecodeM Instr)
          ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m.toBitVec },
           .unscaled, none, if lock then [.lock] else []⟩).bind
          fun x => (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off1 c1 =
      fastRmwDest (fastOpSizeOrByte rexByte p66 op) rexByte m lock rem1 bs off1 c1 fun dst _ _ c2 =>
        some (mk (fastOpSizeOrByte rexByte p66 op) dst, c2) := by
    intro mk
    simp only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
    simp only [Parser.bind]
    exact fastRmwDest_pure_eq _ rexByte p66 lock rp 0 op m rem1 bs off1 c1 (mk _)
  generalize ((m >>> 3) &&& 7).toNat = dg at hdlt ⊢
  rcases dg with _ | _ | _ | _ | _ | _ | _ | _ | n
  · exact htest_branch
  · exact htest_branch
  · exact hnotneg (fun sz dst => .arithmetic (.not sz (.inPlace dst)))
  · exact hnotneg (fun sz dst => .arithmetic (.unary .neg sz (.inPlace dst) .set))
  · exact hmuldiv (fun sz dst => .arithmetic (.mul .unsigned sz dst .set))
  · exact hmuldiv (fun sz dst => .arithmetic (.mul .signed sz dst .set))
  · exact hmuldiv (fun sz dst => .arithmetic (.div .unsigned sz dst .set))
  · exact hmuldiv (fun sz dst => .arithmetic (.div .signed sz dst .set))
  · omega

private theorem fastMovsxd_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0x63) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastMovsxd rexByte p66 lock rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 6 (by omega) (Or.inl (by omega))
  let r64 : DecodeM Instr := do return .move (.extend .signed .b64 (← Field.regGpr) .b32 (← Field.rm))
  let r32 : DecodeM Instr := do
    let sz ← DecodeM.opSize
    return .move (.extend .signed sz (← Field.regGpr) (if sz == .b16 then .b16 else .b32) (← Field.rm))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
      [(⟨.legacy, [.only64, .w .w1], .unscaled⟩, r64),
       (⟨.legacy, [.only64, .w .w0, .register], .unscaled⟩, r32),
       (⟨.legacy, [.intel, .only64, .w .w0, .memory], .unscaled⟩, r32),
       (⟨.legacy, [.amd, .only64, .w .w0, .memory], .unscaled⟩,
        do return .move (.extend .signed (← DecodeM.opSize) (← Field.regGpr) .b32 (← Field.rm))),
       (⟨.legacy, [.not64], .unscaled⟩,
        do return .segment (.arpl (← Field.rm) (← Field.regGpr)))] := by
    rw [hrow, hop]; rfl
  rw [afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ hcand]
  have hw : (mkLegacyOpHead rexByte p66 lock rp 0 op).w = rexW rexByte := (rexW_eq rexByte).symm
  unfold fastMovsxd
  cases hrw : rexW rexByte with
  | true =>
    have hh1 : allHold [.only64, .w .w1]
        ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none, if lock then [.lock] else []⟩ =
        .ret (true, ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none, if lock then [.lock] else []⟩) := by
      simp [allHold, When.holds, WBit.holds, DecodeM.in64BitMode, DecodeM.dialect, DecodeM.head,
        DecodeM.state, Bind.bind, Pure.pure, Parser.bind, liftDialect, Dialect.is64Bit, Mode.is64Bit,
        hw, hrw]
    simp only [firstFit, hh1, DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : DKeepsLock r64 := dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
      exact fastRunParser_keepsLock rem _ bs off consumed (hkl _ (by simp))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, r64, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [regGpr_modrm_pull rexByte p66 false rp 0 op rem bs off consumed]
      unfold fastModrm
      cases rem with
      | zero => rfl
      | succ rem1 =>
        dsimp only; split
        · apply fastRm_state_eq .b32 rexByte p66 false rp 0 op bs[off] rem1 bs (off + 1) (consumed + 1)
          intro src addr rem2 off2 c2
          rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
        · rfl
  | false =>
    have hh1 : allHold [.only64, .w .w1]
        ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none, if lock then [.lock] else []⟩ =
        .ret (false, ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none, if lock then [.lock] else []⟩) := by
      simp [allHold, When.holds, WBit.holds, DecodeM.in64BitMode, DecodeM.dialect, DecodeM.head,
        DecodeM.state, Bind.bind, Pure.pure, Parser.bind, liftDialect, Dialect.is64Bit, Mode.is64Bit,
        hw, hrw]
    have hh2_pull : allHold [.only64, .w .w0, .register]
        ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none, if lock then [.lock] else []⟩ =
        .next fun b => .ret (modOf b == 3,
          ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some b },
           .unscaled, none, if lock then [.lock] else []⟩) := by
      simp only [allHold, When.holds, WBit.holds, DecodeM.in64BitMode, DecodeM.isRegister,
        DecodeM.modrm, DecodeM.dialect, DecodeM.head, DecodeM.state, DecodeM.parse,
        DecodeM.changeHead, DecodeM.change, Bind.bind, Pure.pure, Parser.byte, Parser.bind,
        show liftDialect.is64Bit = true from rfl, hw, hrw, Bool.not_false,
        show (mkLegacyOpHead rexByte p66 lock rp 0 op).modrm = none from rfl]
      congr 1; funext b
      cases (modOf b == 3) <;> rfl
    have hamd : liftDialect.cpu.hasQuirk .amdEncodings = false := by decide
    have hhh3 : ∀ (lk : Bool) (m : UInt8), (modOf m.toBitVec == 3) = false →
        allHold [.intel, .only64, .w .w0, .memory]
          ⟨liftDialect, { mkLegacyOpHead rexByte p66 lk rp 0 op with modrm := some m.toBitVec },
           .unscaled, none, if lk then [.lock] else []⟩ =
          .ret (true, ⟨liftDialect, { mkLegacyOpHead rexByte p66 lk rp 0 op with modrm := some m.toBitVec },
           .unscaled, none, if lk then [.lock] else []⟩) := fun lk m hm3 => by
      have hw' : (mkLegacyOpHead rexByte p66 lk rp 0 op).w = rexW rexByte := (rexW_eq rexByte).symm
      simp only [allHold, When.holds, WBit.holds, DecodeM.amd, DecodeM.in64BitMode, DecodeM.isRegister,
        DecodeM.modrm, DecodeM.dialect, DecodeM.head, DecodeM.state, Bind.bind, Pure.pure,
        Parser.bind, hamd, show liftDialect.is64Bit = true from rfl, hw', hrw, hm3, Bool.not_false]
    simp only [firstFit, hh1, hh2_pull, Bind.bind, Pure.pure, Parser.bind]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      cases rem with
      | zero => rfl
      | succ rem1 =>
        simp only [fastRunParser]; split
        · have hkl : DKeepsLock r32 := dkl_bind dkl_opSize fun _ =>
            dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
          cases hm3 : (modOf bs[off].toBitVec == 3) with
          | true =>
            simp only [DecodeM.change, Parser.bind, parser_bind_assoc]
            simpa only [r32, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1)
                (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true rp 0 op with modrm := some bs[off].toBitVec },
                      .unscaled, none, [.lock]⟩ (by simp))
          | false =>
            have h3 := hhh3 true bs[off] hm3
            simp only [↓reduceIte] at h3
            simp only [h3, DecodeM.change, Parser.bind, parser_bind_assoc]
            simpa only [r32, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1)
                (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true rp 0 op with modrm := some bs[off].toBitVec },
                      .unscaled, none, [.lock]⟩ (by simp))
        · rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply fastRunParser_next_eq_fastModrm
      intro m rem1 off1 c1
      have hbody_false :
          fastRunParser rem1
            ((r32 ⟨liftDialect, { mkLegacyOpHead rexByte p66 false rp 0 op with modrm := some m.toBitVec },
                   .unscaled, none, []⟩).bind fun x =>
              (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
            bs off1 c1 =
          let sz : Size16Up := if p66 then .b16 else .b32
          let srcSz : Size32Down := if sz == .b16 then .b16 else .b32
          fastRm srcSz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
            some (.move (.extend .signed sz (fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)) srcSz src), c2) := by
        cases p66 with
        | true =>
          simp only [r32, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
          rw [dm_opSize_eq rexByte true _ rfl (rexW_eq rexByte).symm rfl,
            show fastOpSize rexByte true = .b16 by simp [fastOpSize, hrw]]
          simp only [↓reduceIte,
            Parser.bind, field_regGpr_eq rexByte true false rp 0 op m none []]
          apply fastRm_state_eq .b16 rexByte true false rp 0 op m rem1 bs off1 c1
          intro src addr rem2 off2 c2
          rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
        | false =>
          simp only [r32, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
          rw [dm_opSize_eq rexByte false _ rfl (rexW_eq rexByte).symm rfl,
            show fastOpSize rexByte false = .b32 by simp [fastOpSize, hrw]]
          simp only [Bool.false_eq_true, ↓reduceIte,
            Parser.bind, field_regGpr_eq rexByte false false rp 0 op m none []]
          apply fastRm_state_eq .b32 rexByte false false rp 0 op m rem1 bs off1 c1
          intro src addr rem2 off2 c2
          rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
      cases hm3 : (modOf m.toBitVec == 3) with
      | true =>
        simp only [DecodeM.change, Parser.bind, parser_bind_assoc]
        exact hbody_false
      | false =>
        have h3 := hhh3 false m hm3
        simp only [Bool.false_eq_true, ↓reduceIte] at h3
        simp only [h3, DecodeM.change, Parser.bind, parser_bind_assoc]
        simpa only [r32, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody_false

private theorem fastImulImm_eq (isByte : Bool) (rexByte : UInt8) (p66 lock : Bool)
    (rp : Rep) (op : UInt8) (hop : (isByte = false ∧ op.toNat = 0x69) ∨ (isByte = true ∧ op.toNat = 0x6B))
    (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastImulImm isByte rexByte p66 lock rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 6 (by rcases hop with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega)
    (Or.inl (by rcases hop with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega))
  unfold fastImulImm
  rcases hop with ⟨rfl, hop69⟩ | ⟨rfl, hop6B⟩
  · have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
        (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
        [(⟨.legacy, [], .unscaled⟩,
          do let sz ← DecodeM.opSize
             return .arithmetic (.imulImm sz (← Field.regGpr) (← Field.rm) (← Field.imm sz.size) .set))] := by
      rw [hrow, hop69]; rfl
    rw [afterHead_single_uncond_nolock rexByte p66 lock rp 0 op (Or.inl rfl) _
      (dkl_bind dkl_opSize fun sz => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ =>
        dkl_bind (dkl_imm sz.size) fun _ => dkl_pure _) hcand]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind]
      rw [regGpr_modrm_pull rexByte p66 false rp 0 op rem bs off consumed]
      unfold fastModrm
      cases rem with
      | zero => rfl
      | succ rem1 =>
        dsimp only; split
        · apply fastRm_state_eq _ rexByte p66 false rp 0 op bs[off] rem1 bs (off + 1) (consumed + 1)
          intro src addr rem2 off2 c2
          simp only [Field.imm, Field.signedFor, DecodeM.parse, Bind.bind, Pure.pure, Parser.bind,
            parser_bind_assoc]
          let dst := fastGpr (((bs[off] >>> 3) &&& 7).toNat + rexR rexByte)
          rw [fastImm_eq (fastOpSize rexByte p66).size rem2 bs off2 c2
            (fun v => (allUsed (.arithmetic (.imulImm (fastOpSize rexByte p66) dst src v .set))
              ⟨liftDialect, { mkLegacyOpHead rexByte p66 false rp 0 op with modrm := some bs[off].toBitVec },
               .unscaled, addr, []⟩).bind fun y =>
              finishDecode (.arithmetic (.imulImm (fastOpSize rexByte p66) dst src v .set), y.2))]
          revert src
          cases (fastOpSize rexByte p66) <;> (intro src; dsimp only [Size16Up.size, fastImm])
          · unfold fastU16; rcases rem2 with _ | _ | rem3 <;> try rfl
            dsimp only; split
            · rw [allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl
            · rfl
          · unfold fastU32; rcases rem2 with _ | _ | _ | _ | rem3 <;> try rfl
            dsimp only; split
            · rw [allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl
            · rfl
          · unfold fastSigned32; rcases rem2 with _ | _ | _ | _ | rem3 <;> try rfl
            dsimp only; split
            · rw [allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl
            · rfl
        · rfl
  · have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
        (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
        [(⟨.legacy, [], .unscaled⟩,
          do let sz ← DecodeM.opSize
             return .arithmetic (.imulImm sz (← Field.regGpr) (← Field.rm) (← Field.signedImm8 sz.size) .set))] := by
      rw [hrow, hop6B]; rfl
    rw [afterHead_single_uncond_nolock rexByte p66 lock rp 0 op (Or.inl rfl) _
      (dkl_bind dkl_opSize fun sz => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ =>
        dkl_bind (dkl_signedImm8 sz.size) fun _ => dkl_pure _) hcand]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind]
      rw [regGpr_modrm_pull rexByte p66 false rp 0 op rem bs off consumed]
      unfold fastModrm
      cases rem with
      | zero => rfl
      | succ rem1 =>
        dsimp only; split
        · apply fastRm_state_eq _ rexByte p66 false rp 0 op bs[off] rem1 bs (off + 1) (consumed + 1)
          intro src addr rem2 off2 c2
          simp only [Field.signedImm8, Field.signedFor, DecodeM.parse, Bind.bind, Pure.pure,
            Parser.bind, parser_bind_assoc]
          let dst := fastGpr (((bs[off] >>> 3) &&& 7).toNat + rexR rexByte)
          change fastRunParser rem2 ((Parser.signed 8).bind fun a =>
            (allUsed (.arithmetic (.imulImm (fastOpSize rexByte p66) dst src (Bits.zext (fastOpSize rexByte p66).size.bits a) .set))
              ⟨liftDialect, { mkLegacyOpHead rexByte p66 false rp 0 op with modrm := some bs[off].toBitVec },
               .unscaled, addr, []⟩).bind fun y =>
              finishDecode (.arithmetic (.imulImm (fastOpSize rexByte p66) dst src (Bits.zext (fastOpSize rexByte p66).size.bits a) .set), y.2))
            bs off2 c2 = _
          rw [fastSignedImm8_eq (fastOpSize rexByte p66).size rem2 bs off2 c2
            (fun v => (allUsed (.arithmetic (.imulImm (fastOpSize rexByte p66) dst src v .set))
              ⟨liftDialect, { mkLegacyOpHead rexByte p66 false rp 0 op with modrm := some bs[off].toBitVec },
               .unscaled, addr, []⟩).bind fun y =>
              finishDecode (.arithmetic (.imulImm (fastOpSize rexByte p66) dst src v .set), y.2))]
          revert src
          cases (fastOpSize rexByte p66) <;> (intro src; unfold fastSignedImm8; cases rem2 with
            | zero => rfl
            | succ rem3 =>
              dsimp only; split
              · rw [allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl
              · rfl)
        · rfl

private theorem fastTestRmReg_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0x84 ∨ op.toNat = 0x85) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastTestRmReg rexByte p66 lock op rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 8 (by rcases hop with h1 | h1 <;> omega)
    (Or.inl (by rcases hop with h1 | h1 <;> omega))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
      [(⟨.legacy, [], .unscaled⟩,
        do return .arithmetic (.test (← DecodeM.opSizeOrByte) (← Field.rm) (← Field.regSource)))] := by
    rw [hrow]; rcases hop with h1 | h1 <;> (rw [h1]; rfl)
  rw [afterHead_single_uncond_nolock rexByte p66 lock rp 0 op (Or.inl rfl) _
    (dkl_bind dkl_opSizeOrByte fun _ => dkl_bind dkl_rm fun _ => dkl_bind dkl_regSource fun _ => dkl_pure _) hcand]
  unfold fastTestRmReg
  cases lock with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
    simp only [Parser.bind, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, Bind.bind, Pure.pure,
      parser_bind_assoc]
    apply dm_modrm_none_eq rexByte p66 false rp 0 op [] rem bs off consumed
    intro m rem1 off1 c1
    have hrm := fastRm_state_eq (fastOpSizeOrByte rexByte p66 op) rexByte p66 false rp 0 op m rem1 bs off1 c1
      (fun x => (Field.regSource x.2).bind fun r =>
        (allUsed (.arithmetic (.test (fastOpSizeOrByte rexByte p66 op) x.1 r.1)) r.2).bind fun y =>
          finishDecode (.arithmetic (.test (fastOpSizeOrByte rexByte p66 op) x.1 r.1), y.2))
      (fun dst _ _ c2 => some (.arithmetic (.test _ dst (.reg (fastReg _ (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)))), c2))
      (fun dst addr rem2 off2 c2 =>
        right_regSource_eq _ rexByte p66 false rp 0 op m addr [] rem2 off2 c2 bs
          (fun r s' => (allUsed (.arithmetic (.test (fastOpSizeOrByte rexByte p66 op) dst r)) s').bind fun y =>
            finishDecode (.arithmetic (.test (fastOpSizeOrByte rexByte p66 op) dst r), y.2))
          (fun r _ _ c3 => some (.arithmetic (.test _ dst r), c3))
          (fun r rem3 off3 c3 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl))
    simpa only [Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrm

private theorem fastXchgRmReg_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0x86 ∨ op.toNat = 0x87) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastXchgRmReg rexByte p66 lock op rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 8 (by rcases hop with h1 | h1 <;> omega)
    (Or.inl (by rcases hop with h1 | h1 <;> omega))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
      [(⟨.legacy, [], .unscaled⟩,
        do return .exchange (.xchg (← DecodeM.opSizeOrByte) (← exchanged) (← Field.reg)))] := by
    rw [hrow]; rcases hop with h1 | h1 <;> (rw [h1]; rfl)
  rw [afterHead_single_uncond rexByte p66 lock rp 0 op (Or.inl rfl) _ hcand]
  unfold fastXchgRmReg
  simp only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
  rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
  simp only [Parser.bind, exchanged, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
  apply dm_modrm_none_eq rexByte p66 lock rp 0 op (if lock then [.lock] else []) rem bs off consumed
  intro m rem1 off1 c1
  have hex := fastExchanged_state_eq (fastOpSizeOrByte rexByte p66 op) rexByte p66 lock rp 0 op m rem1 bs off1 c1
    (fun dst => do return .exchange (.xchg _ dst (← Field.reg)))
    (fun dst _ _ c2 => some (.exchange (.xchg _ dst (fastReg _ (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte))), c2))
    (fun _ => dkl_bind dkl_reg fun _ => dkl_pure _)
    (fun dst addr rem2 off2 c2 => by
      simp only [Bind.bind, Pure.pure, Parser.bind,
        field_reg_eq _ rexByte p66 lock rp 0 op m addr []]
      rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
  simpa only [exchanged, DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state,
    Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hex

private theorem fastLea_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0x8D) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastLea rexByte p66 lock rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 8 (by omega) (Or.inl (by omega))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
      [(⟨.legacy, [], .unscaled⟩,
        do return .move (.lea (← DecodeM.opSize) (← Field.regGpr) (← DecodeM.mem)))] := by
    rw [hrow, hop]; rfl
  rw [afterHead_single_uncond_nolock rexByte p66 lock rp 0 op (Or.inl rfl) _
    (dkl_bind dkl_opSize fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_mem fun _ => dkl_pure _) hcand]
  unfold fastLea
  cases lock with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
    simp only [Parser.bind]
    rw [regGpr_modrm_pull rexByte p66 false rp 0 op rem bs off consumed]
    unfold fastModrm
    cases rem with
    | zero => rfl
    | succ rem1 =>
      dsimp only; split
      · rw [u8_mod_eq3]
        cases hm3 : ((bs[off] >>> 6).toNat == 3) with
        | true =>
          simp only [↓reduceIte, DecodeM.mem, DecodeM.modrmAddress, DecodeM.isRegister,
            DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.require, DecodeM.invalid,
            DecodeM.parse, Bind.bind, Pure.pure, Parser.bind, ← u8_mod_eq, hm3, Bool.not_true]
          cases rem1 <;> rfl
        | false =>
          have hnotreg : (bs[off] >>> 6).toNat ≠ 3 := beq_eq_false_iff_ne.mp hm3
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact fastReadMem64_state_eq rexByte p66 false rp 0 op bs[off] hnotreg [] rem1 bs (off + 1) (consumed + 1)
            (fun a s' =>
              (allUsed (.move (.lea (fastOpSize rexByte p66) (fastGpr (((bs[off] >>> 3) &&& 7).toNat + rexR rexByte)) a)) s').bind fun y =>
                finishDecode (.move (.lea (fastOpSize rexByte p66) (fastGpr (((bs[off] >>> 3) &&& 7).toNat + rexR rexByte)) a), y.2))
            (fun a _ _ c2 =>
              some (.move (.lea (fastOpSize rexByte p66) (fastGpr (((bs[off] >>> 3) &&& 7).toNat + rexR rexByte)) a), c2))
            (fun a addr rem2 off2 c2 => by simp only [List.filter_nil]; rw [allUsed_finish_nil _ _ rfl (some addr)]; cases rem2 <;> rfl)
      · rfl

private theorem fastPopRm_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0x8F) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastPopRm rexByte p66 lock rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 8 (by omega) (Or.inl (by omega))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
      [(⟨.legacy, [.digit 0], .unscaled⟩,
        do return .stack (.pop (← DecodeM.stackOpSize) (← Field.rm)))] := by
    rw [hrow, hop]; rfl
  rw [afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ hcand]
  rw [firstFit_digit_modrm_pull rexByte p66 lock rp 0 op (if lock then [.lock] else []) 0 []]
  simp only [Parser.bind]
  unfold fastPopRm
  apply fastRunParser_next_eq_fastModrm
  intro m rem1 off1 c1
  simp only [firstFit, allHold_digit_some,
    DecodeM.change, DecodeM.invalid, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
  rw [u8_reg_ne0]
  cases hd0 : (((m >>> 3) &&& 7).toNat == 0) with
  | false =>
    simp only [↓reduceIte, show (((m >>> 3) &&& 7).toNat != 0) = true by rw [bne, hd0]; rfl]
    cases rem1 <;> rfl
  | true =>
    simp only [↓reduceIte, show (((m >>> 3) &&& 7).toNat != 0) = false by rw [bne, hd0]; rfl, Bool.false_eq_true]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : DKeepsLock (do return .stack (.pop (← DecodeM.stackOpSize) (← Field.rm)) : DecodeM Instr) :=
        dkl_bind dkl_stackOpSize fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
      simpa only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
        fastRunParser_keepsLock rem1 _ bs off1 c1
          (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true rp 0 op with modrm := some m.toBitVec },
                .unscaled, none, [.lock]⟩ (by simp))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Parser.bind, parser_bind_assoc]
      rw [dm_stackOpSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind]
      apply fastRm_state_eq _ rexByte p66 false rp 0 op m rem1 bs off1 c1
      intro dst addr rem2 off2 c2
      rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl

private theorem fastMovRmImm_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0xC6 ∨ op.toNat = 0xC7) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastMovRmImm rexByte p66 lock op rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 12 (by rcases hop with h1 | h1 <;> omega)
    (Or.inl (by rcases hop with h1 | h1 <;> omega))
  have hrtm_false : ∀ (m : UInt8) (u : List PrefixField),
      allHold [.modrm 0xF8, .has .rtm]
        ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m.toBitVec }, .unscaled, none, u⟩ =
      .ret (false, ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m.toBitVec }, .unscaled, none, u⟩) := by
    intro m u
    simp only [allHold, When.holds, DecodeM.modrm, DecodeM.has, DecodeM.dialect, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind]
    cases (m.toBitVec.toNat == 0xF8) <;> rfl
  have hbody : ∀ (r_rtm : DecodeM Instr),
      fastRunParser rem
        ((firstFit
          [(⟨.legacy, [.digit 0], .unscaled⟩,
            do return .move (.mov (← DecodeM.opSizeOrByte) (← Field.rmOperands Field.fullImm))),
           (⟨.legacy, [.modrm 0xF8, .has .rtm], .unscaled⟩, r_rtm)]
          ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none, if lock then [.lock] else []⟩).bind finishDecode)
        bs off consumed =
      fastMovRmImm rexByte p66 lock op rem bs off consumed := by
    intro r_rtm
    rw [firstFit_digit_modrm_pull rexByte p66 lock rp 0 op (if lock then [.lock] else []) 0 []]
    simp only [Parser.bind]
    unfold fastMovRmImm
    apply fastRunParser_next_eq_fastModrm
    intro m rem1 off1 c1
    simp only [firstFit, allHold_digit_some,
      DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [u8_reg_ne0]
    cases hd0 : (((m >>> 3) &&& 7).toNat == 0) with
    | false =>
      simp only [↓reduceIte, show (((m >>> 3) &&& 7).toNat != 0) = true by rw [bne, hd0]; rfl,
        hrtm_false, DecodeM.invalid, DecodeM.parse, Parser.bind]
      cases rem1 <;> rfl
    | true =>
      simp only [↓reduceIte, show (((m >>> 3) &&& 7).toNat != 0) = false by rw [bne, hd0]; rfl, Bool.false_eq_true]
      cases lock with
      | true =>
        simp only [↓reduceIte]
        have hkl : DKeepsLock (do return .move (.mov (← DecodeM.opSizeOrByte) (← Field.rmOperands Field.fullImm)) : DecodeM Instr) :=
          dkl_bind dkl_opSizeOrByte fun _ => dkl_bind (dkl_rmOperands dkl_fullImm) fun _ => dkl_pure _
        simpa only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
          fastRunParser_keepsLock rem1 _ bs off1 c1
            (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true rp 0 op with modrm := some m.toBitVec },
                  .unscaled, none, [.lock]⟩ (by simp))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Parser.bind, parser_bind_assoc]
        rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
        simp only [Parser.bind]
        exact fastRmOperands_state_eq (fastOpSizeOrByte rexByte p66 op)
          rexByte p66 false rp 0 op m bs Field.fullImm
          (fun rem bs off c k => fastImm _ rem bs off c fun v rem' off' c' => k (.imm v) rem' off' c')
          (fun addr r1 o1 cc1 f1 g1 hc => right_fullImm_eq _ rexByte p66 false rp 0 op m addr [] r1 o1 cc1 bs f1 g1 hc)
          rem1 off1 c1
          (fun ops s' => (allUsed (.move (.mov _ ops)) s').bind fun y => finishDecode (_, y.2))
          (fun ops _ _ c2 => some (.move (.mov _ ops), c2))
          (fun ops addr rem2 off2 c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
  rcases hop with h1 | h1
  · have hc : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
        (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
        [(⟨.legacy, [.digit 0], .unscaled⟩,
          do return .move (.mov (← DecodeM.opSizeOrByte) (← Field.rmOperands Field.fullImm))),
         (⟨.legacy, [.modrm 0xF8, .has .rtm], .unscaled⟩,
          do return .tsx (.xabort (← Field.imm8)))] := by rw [hrow, h1]; rfl
    rw [afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ hc]; exact hbody _
  · have hc : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
        (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
        [(⟨.legacy, [.digit 0], .unscaled⟩,
          do return .move (.mov (← DecodeM.opSizeOrByte) (← Field.rmOperands Field.fullImm))),
         (⟨.legacy, [.modrm 0xF8, .has .rtm], .unscaled⟩,
          do return .tsx (.xbegin (← Field.signedFor (← DecodeM.opSize).size)))] := by rw [hrow, h1]; rfl
    rw [afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ hc]; exact hbody _

private theorem fastGrp4_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0xFE) (rem : Nat) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastGrp4 rexByte lock rem bs off consumed := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 15 (by omega) (Or.inr (by omega))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
      [(⟨.legacy, [.digit 0], .unscaled⟩,
        do return .arithmetic (.unary .inc (← DecodeM.opSizeOrByte) (.inPlace (← Field.rmwDest)) .set)),
       (⟨.legacy, [.digit 1], .unscaled⟩,
        do return .arithmetic (.unary .dec (← DecodeM.opSizeOrByte) (.inPlace (← Field.rmwDest)) .set))] := by
    rw [hrow, hop]; rfl
  have hsz8 : fastOpSizeOrByte rexByte p66 op = .b8 := by
    unfold fastOpSizeOrByte; simp [op_bit0_false op (by omega)]
  rw [afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ hcand]
  rw [firstFit_digit_modrm_pull rexByte p66 lock rp 0 op (if lock then [.lock] else []) 0 []]
  simp only [Parser.bind]
  unfold fastGrp4
  apply fastRunParser_next_eq_fastModrm
  intro m rem1 off1 c1
  have hdlt : ((m >>> 3) &&& 7).toNat < 8 := by rw [u8_reg_eq]; exact (Bits.slice m.toBitVec 3 3).isLt
  have hd_cases : ((m >>> 3) &&& 7).toNat = 0 ∨ ((m >>> 3) &&& 7).toNat = 1 ∨ (2 ≤ ((m >>> 3) &&& 7).toNat) := by omega
  rcases hd_cases with hdeq | hdeq | hge
  · simp only [firstFit, allHold_digit_some, hdeq, Nat.reduceBEq, Bool.true_or, ↓reduceIte,
      DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl, hsz8]
    simp only [Parser.bind]
    exact fastRmwDest_pure_eq .b8 rexByte p66 lock rp 0 op m rem1 bs off1 c1
      (fun dst => .arithmetic (.unary .inc .b8 (.inPlace dst) .set))
  · simp only [firstFit, allHold_digit_some, hdeq, Nat.reduceBEq, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl, hsz8]
    simp only [Parser.bind]
    exact fastRmwDest_pure_eq .b8 rexByte p66 lock rp 0 op m rem1 bs off1 c1
      (fun dst => .arithmetic (.unary .dec .b8 (.inPlace dst) .set))
  · have hne0 : (((m >>> 3) &&& 7).toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hne1 : (((m >>> 3) &&& 7).toNat == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [firstFit, allHold_digit_some, hne0, hne1, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      DecodeM.invalid, DecodeM.parse, Bind.bind, Pure.pure, Parser.bind]
    cases rem1 <;> rfl

private theorem fastGrp5_eq (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0xFF) (rem : Nat) (bs : ByteArray) (origPos off consumed : Nat)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastGrp5 rexByte p66 lock rem bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hrow := candidates_map0_row rexByte p66 lock rp op 15 (by omega) (Or.inr (by omega))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
      [(⟨.legacy, [.digit 0], .unscaled⟩,
        do return .arithmetic (.unary .inc (← DecodeM.opSizeOrByte) (.inPlace (← Field.rmwDest)) .set)),
       (⟨.legacy, [.digit 1], .unscaled⟩,
        do return .arithmetic (.unary .dec (← DecodeM.opSizeOrByte) (.inPlace (← Field.rmwDest)) .set)),
       (⟨.legacy, [.digit 2], .unscaled⟩,
        do return .branch (.callIndirect (← tracking) (← DecodeM.branchOpSize) (← Field.rm))),
       (⟨.legacy, [.digit 3], .unscaled⟩,
        do return .far (.callFar (← DecodeM.opSize) (.mem (← DecodeM.mem)))),
       (⟨.legacy, [.digit 4], .unscaled⟩,
        do return .branch (.jmpIndirect (← tracking) (← DecodeM.branchOpSize) (← Field.rm))),
       (⟨.legacy, [.digit 5], .unscaled⟩,
        do return .far (.jmpFar (← DecodeM.opSize) (.mem (← DecodeM.mem)))),
       (⟨.legacy, [.digit 6], .unscaled⟩,
        do return .stack (.push (← DecodeM.stackOpSize) (← Field.rmSource)))] := by
    rw [hrow, hop]; rfl
  have hszOp : fastOpSizeOrByte rexByte p66 op = (fastOpSize rexByte p66).size := by
    unfold fastOpSizeOrByte; simp [op_bit0_true op (by omega)]
  have htrack : ∀ m u,
      tracking ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m }, .unscaled, none, u⟩ =
        .ret (.tracked, ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m }, .unscaled, none, u⟩) := fun _ _ => rfl
  have htrack_kl : DKeepsLock tracking := by
    unfold tracking DecodeM.dataSeg DecodeM.segFor
    exact dkl_bind dkl_head fun _ => dkl_bind dkl_head fun _ => dkl_pure _
  have hrhs_pull :
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastModrm rem bs off consumed (fun m rem1 off1 c1 =>
        fastRunParser rem1
          ((firstFit (candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
              (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []))
            ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some m.toBitVec },
             .unscaled, none, if lock then [.lock] else []⟩).bind
            finishDecode)
          bs off1 c1) := by
    rw [afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ hcand]
    rw [firstFit_digit_modrm_pull rexByte p66 lock rp 0 op (if lock then [.lock] else []) 0 []]
    simp only [Parser.bind]
    exact fastRunParser_next_eq_fastModrm rem bs off consumed _ _ (fun _ _ _ _ => by rw [hcand])
  rw [horig, hrhs_pull]
  unfold fastGrp5 fastModrm
  cases rem with
  | zero => rfl
  | succ rem1 =>
    dsimp only; split
    · rename_i hoff
      have horig_m : fastDecodeAtFallback bs origPos =
          fastRunParser rem1
            ((firstFit (candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
                (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []))
              ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 0 op with modrm := some bs[off].toBitVec },
               .unscaled, none, if lock then [.lock] else []⟩).bind
              finishDecode)
            bs (off + 1) (consumed + 1) := by
        rw [horig, hrhs_pull]; simp [fastModrm, hoff]
      generalize bs[off] = m at horig_m ⊢
      have hdlt : ((m >>> 3) &&& 7).toNat < 8 := by rw [u8_reg_eq]; exact (Bits.slice m.toBitVec 3 3).isLt
      have hdg_cases :
          ((m >>> 3) &&& 7).toNat = 0 ∨ ((m >>> 3) &&& 7).toNat = 1 ∨
          ((m >>> 3) &&& 7).toNat = 2 ∨ ((m >>> 3) &&& 7).toNat = 3 ∨
          ((m >>> 3) &&& 7).toNat = 4 ∨ ((m >>> 3) &&& 7).toNat = 5 ∨
          ((m >>> 3) &&& 7).toNat = 6 ∨ ((m >>> 3) &&& 7).toNat = 7 := by omega
      rcases hdg_cases with hdeq | hdeq | hdeq | hdeq | hdeq | hdeq | hdeq | hdeq
      · simp only [hcand, firstFit, allHold_digit_some, hdeq, Nat.reduceBEq,
          Bool.true_or, ↓reduceIte, DecodeM.change, Bind.bind, Pure.pure,
          Parser.bind, parser_bind_assoc]
        rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl, hszOp]
        simp only [Parser.bind]
        exact (fastRmwDest_pure_eq _ rexByte p66 lock rp 0 op m rem1 bs (off + 1) (consumed + 1)
          (fun dst => .arithmetic (.unary .inc _ (.inPlace dst) .set))).symm
      · simp only [hcand, firstFit, allHold_digit_some, hdeq, Nat.reduceBEq,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte, DecodeM.change, Bind.bind, Pure.pure,
          Parser.bind, parser_bind_assoc]
        rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl, hszOp]
        simp only [Parser.bind]
        exact (fastRmwDest_pure_eq _ rexByte p66 lock rp 0 op m rem1 bs (off + 1) (consumed + 1)
          (fun dst => .arithmetic (.unary .dec _ (.inPlace dst) .set))).symm
      · simp only [hcand, firstFit, allHold_digit_some, hdeq, Nat.reduceBEq,
          Bool.or_self, Bool.true_or, Bool.false_eq_true, ↓reduceIte, DecodeM.change,
          Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        cases lock with
        | true =>
          simp only [↓reduceIte]
          have hkl : DKeepsLock (do return .branch (.callIndirect (← tracking) (← DecodeM.branchOpSize) (← Field.rm)) : DecodeM Instr) :=
            dkl_bind htrack_kl fun _ => dkl_bind dkl_branchOpSize fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
          exact Eq.symm (by
            simpa only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1)
                (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true rp 0 op with modrm := some m.toBitVec },
                      .unscaled, none, [.lock]⟩ (by simp)))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, htrack, Parser.bind]
          rw [dm_branchOpSize_eq _ rfl]
          simp only [Parser.bind]
          exact (fastRm_state_eq .b64 rexByte p66 false rp 0 op m rem1 bs (off + 1) (consumed + 1)
            (fun x => (allUsed (.branch (.callIndirect .tracked .b64 x.1)) x.2).bind fun y =>
              finishDecode (.branch (.callIndirect .tracked .b64 x.1), y.2))
            (fun dst _ _ c2 => some (.branch (.callIndirect .tracked .b64 dst), c2))
            (fun dst addr rem2 off2 c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)).symm
      · simp only [hdeq, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact horig_m
      · simp only [hcand, firstFit, allHold_digit_some, hdeq, Nat.reduceBEq,
          Bool.or_self, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        cases lock with
        | true =>
          simp only [↓reduceIte]
          have hkl : DKeepsLock (do return .branch (.jmpIndirect (← tracking) (← DecodeM.branchOpSize) (← Field.rm)) : DecodeM Instr) :=
            dkl_bind htrack_kl fun _ => dkl_bind dkl_branchOpSize fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
          exact Eq.symm (by
            simpa only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1)
                (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true rp 0 op with modrm := some m.toBitVec },
                      .unscaled, none, [.lock]⟩ (by simp)))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, htrack, Parser.bind]
          rw [dm_branchOpSize_eq _ rfl]
          simp only [Parser.bind]
          exact (fastRm_state_eq .b64 rexByte p66 false rp 0 op m rem1 bs (off + 1) (consumed + 1)
            (fun x => (allUsed (.branch (.jmpIndirect .tracked .b64 x.1)) x.2).bind fun y =>
              finishDecode (.branch (.jmpIndirect .tracked .b64 x.1), y.2))
            (fun dst _ _ c2 => some (.branch (.jmpIndirect .tracked .b64 dst), c2))
            (fun dst addr rem2 off2 c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)).symm
      · simp only [hdeq, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact horig_m
      · simp only [hcand, firstFit, allHold_digit_some, hdeq, Nat.reduceBEq,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        cases lock with
        | true =>
          simp only [↓reduceIte]
          have hkl : DKeepsLock (do return .stack (.push (← DecodeM.stackOpSize) (← Field.rmSource)) : DecodeM Instr) :=
            dkl_bind dkl_stackOpSize fun _ => dkl_bind dkl_rmSource fun _ => dkl_pure _
          exact Eq.symm (by
            simpa only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1)
                (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true rp 0 op with modrm := some m.toBitVec },
                      .unscaled, none, [.lock]⟩ (by simp)))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dm_stackOpSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
          simp only [Parser.bind]
          exact (fastRmSource_state_eq _ rexByte p66 false rp 0 op m rem1 bs (off + 1) (consumed + 1)
            (fun src s' => (allUsed (.stack (.push (fastStackOpSize rexByte p66) src)) s').bind fun y =>
              finishDecode (.stack (.push (fastStackOpSize rexByte p66) src), y.2))
            (fun src _ _ c2 => some (.stack (.push _ src), c2))
            (fun src addr rem2 off2 c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)).symm
      · simp only [hcand, firstFit, allHold_digit_some, hdeq, Nat.reduceBEq,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, DecodeM.invalid, DecodeM.parse,
          Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        cases rem1 <;> rfl
    · rfl

private theorem map0_single_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat)
    (r : Nat) (hr : op.toNat / 16 = r) (hnot : op.toNat < 0xD8 ∨ 0xE0 ≤ op.toNat)
    (read : DecodeM Instr)
    (hc : ((oneByteRow r).filter (lineFits 0 op.toNat)).flatMap (fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
        [(⟨.legacy, [], .unscaled⟩, read)]) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      fastRunParser rem
        ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none,
                if lock then [.lock] else []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off consumed :=
  afterHead_single_uncond rexByte p66 lock rp 0 op (Or.inl rfl) read
    (by rw [candidates_map0_row rexByte p66 lock rp op r hr hnot]; exact hc) rem bs off consumed

private theorem map0_single_nl_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat)
    (r : Nat) (hr : op.toNat / 16 = r) (hnot : op.toNat < 0xD8 ∨ 0xE0 ≤ op.toNat)
    (read : DecodeM Instr) (hkl : DKeepsLock read)
    (hc : ((oneByteRow r).filter (lineFits 0 op.toNat)).flatMap (fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
        [(⟨.legacy, [], .unscaled⟩, read)]) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed =
      if lock then none
      else fastRunParser rem
        ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 0 op, .unscaled, none, []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off consumed :=
  afterHead_single_uncond_nolock rexByte p66 lock rp 0 op (Or.inl rfl) read hkl
    (by rw [candidates_map0_row rexByte p66 lock rp op r hr hnot]; exact hc) rem bs off consumed

private theorem map0_pure_flag_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed)
    (i : Instr) (r : Nat) (hr : op.toNat / 16 = r) (hnot : op.toNat < 0xD8 ∨ 0xE0 ≤ op.toNat)
    (hc : ((oneByteRow r).filter (lineFits 0 op.toNat)).flatMap (fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
        [(⟨.legacy, [], .unscaled⟩, pure i)]) :
    (if lock then none else some (i, consumed)) = fastDecodeAtFallback bs origPos := by
  rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed r hr hnot _ (dkl_pure _) hc]
  cases lock with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Parser.bind]
    rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl

private theorem fastScalarMap0_0_3_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hlt : op.toNat < 0x40)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_0_3 rem rexByte p66 lock op bs origPos off consumed =
      fastDecodeAtFallback bs origPos := by
  have hsublt : (op &&& 7).toNat < 8 := by rw [u8_lo3_mod]; omega
  have hgrplt : (op >>> 3).toNat < 8 := by rw [u8_hi5_eq]; omega
  have hsub_mod : (op &&& 7).toNat = op.toNat % 8 := u8_lo3_mod op
  have hgrp_div : (op >>> 3).toNat = op.toNat / 8 := u8_hi5_eq op
  have hgrp7 : ((op >>> 3) == 7) = decide (op.toNat / 8 = 7) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [← hgrp_div, h]; rfl
    · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (op >>> 3).toNat = 7; omega
  have hrow_eq : op.toNat / 16 = (op.toNat / 8) / 2 := by omega
  -- Helper: check any concrete op.toNat in 0..63 where op % 8 < 6
  have hdisp : ∀ (g : Nat), op.toNat / 8 = g → g < 8 →
      fastScalarMap0_0_3 rem rexByte p66 lock op bs origPos off consumed =
        fastDecodeAtFallback bs origPos := fun g hg hglt => by
    unfold fastScalarMap0_0_3; dsimp only
    rw [hgrp7, hg]
    have hsub_cases :
        (op &&& 7).toNat = 0 ∨ (op &&& 7).toNat = 1 ∨
        (op &&& 7).toNat = 2 ∨ (op &&& 7).toNat = 3 ∨
        (op &&& 7).toNat = 4 ∨ (op &&& 7).toNat = 5 ∨
        (op &&& 7).toNat = 6 ∨ (op &&& 7).toNat = 7 := by omega
    rcases hsub_cases with hs | hs | hs | hs | hs | hs | hs | hs
    · have hop : op.toNat = 8 * g := by omega
      simp only [hs]
      have hgl : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
      rcases hgl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (
        simp only [decide_eq_true_eq, Nat.reduceEqDiff, ↓reduceIte]
        rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed (op.toNat / 16) rfl (Or.inl (by omega)) _ (by rw [hop]; rfl)]
        first
        | exact (fastTwoOpRmReg_eq false rexByte p66 lock rp op rem bs off consumed).symm
        | (have h1 := (fastAluRmwReg_eq (op >>> 3) rexByte p66 lock rp op rem bs off consumed).symm;
           simp only [mkAluRmwInstr, hgrp_div, hg] at h1 ⊢; exact h1))
    · have hop : op.toNat = 8 * g + 1 := by omega
      simp only [hs]
      have hgl : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
      rcases hgl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (
        simp only [decide_eq_true_eq, Nat.reduceEqDiff, ↓reduceIte]
        rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed (op.toNat / 16) rfl (Or.inl (by omega)) _ (by rw [hop]; rfl)]
        first
        | exact (fastTwoOpRmReg_eq false rexByte p66 lock rp op rem bs off consumed).symm
        | (have h1 := (fastAluRmwReg_eq (op >>> 3) rexByte p66 lock rp op rem bs off consumed).symm;
           simp only [mkAluRmwInstr, hgrp_div, hg] at h1 ⊢; exact h1))
    · have hop : op.toNat = 8 * g + 2 := by omega
      simp only [hs]
      have hgl : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
      rcases hgl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (
        rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed (op.toNat / 16) rfl (Or.inl (by omega)) _ (by rw [hop]; rfl)]
        have h1 := (fastRegRm_eq (op >>> 3) rexByte p66 lock rp op rem bs off consumed).symm
        simp only [mkAluRegRmInstr, hgrp_div, hg] at h1 ⊢; exact h1)
    · have hop : op.toNat = 8 * g + 3 := by omega
      simp only [hs]
      have hgl : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
      rcases hgl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (
        rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed (op.toNat / 16) rfl (Or.inl (by omega)) _ (by rw [hop]; rfl)]
        have h1 := (fastRegRm_eq (op >>> 3) rexByte p66 lock rp op rem bs off consumed).symm
        simp only [mkAluRegRmInstr, hgrp_div, hg] at h1 ⊢; exact h1)
    · have hop : op.toNat = 8 * g + 4 := by omega
      simp only [hs]
      have hgl : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
      rcases hgl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (
        rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed (op.toNat / 16) rfl (Or.inl (by omega)) _ (by rw [hop]; rfl)]
        have h1 := (fastRaxImm_eq (op >>> 3) rexByte p66 lock rp op rem bs off consumed).symm
        simp only [mkAluRaxImmInstr, hgrp_div, hg] at h1 ⊢; exact h1)
    · have hop : op.toNat = 8 * g + 5 := by omega
      simp only [hs]
      have hgl : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
      rcases hgl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (
        rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed (op.toNat / 16) rfl (Or.inl (by omega)) _ (by rw [hop]; rfl)]
        have h1 := (fastRaxImm_eq (op >>> 3) rexByte p66 lock rp op rem bs off consumed).symm
        simp only [mkAluRaxImmInstr, hgrp_div, hg] at h1 ⊢; exact h1)
    · simp only [hs]
    · simp only [hs]
  exact hdisp (op.toNat / 8) rfl (by omega)

private theorem fastScalarMap0_row5_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 5)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_row5 rexByte p66 lock op consumed = fastDecodeAtFallback bs origPos := by
  unfold fastScalarMap0_row5
  rw [u8_bit3_eq]
  by_cases hlt : op.toNat % 16 < 8
  · have hop : 0x50 ≤ op.toNat ∧ op.toNat < 0x58 := by omega
    simp only [decide_eq_true hlt, ↓reduceIte]
    have hfilt : (oneByteRow 5).filter (lineFits 0 op.toNat) =
        [ops 0x50 8 [] do return .stack (.push (← DecodeM.stackOpSize) (.reg (← Field.opcodeReg)))] := by
      simp only [oneByteRow, row5x, List.filter_cons, List.filter_nil, lineFits, ops, X86.Compare.le, X86.Compare.lt]
      simp [decide_eq_true hop.1, decide_eq_true hop.2,
        show decide (0x58 ≤ op.toNat) = false by rw [decide_eq_false_iff_not]; omega]
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 5 hrow (Or.inl (by omega)) _
      (dkl_bind dkl_stackOpSize fun _ => dkl_bind dkl_opcodeReg fun _ => dkl_pure _) (by rw [hfilt]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_stackOpSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind, field_opcodeReg_eq _ rexByte p66 false rp 0 op]
      rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
  · have hop : 0x58 ≤ op.toNat ∧ op.toNat < 0x60 := by omega
    simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    have hfilt : (oneByteRow 5).filter (lineFits 0 op.toNat) =
        [ops 0x58 8 [] do return .stack (.pop (← DecodeM.stackOpSize) (.reg (← Field.opcodeReg)))] := by
      simp only [oneByteRow, row5x, List.filter_cons, List.filter_nil, lineFits, ops, X86.Compare.le, X86.Compare.lt]
      simp [decide_eq_true hop.1, decide_eq_true hop.2,
        show decide (op.toNat < 0x58) = false by rw [decide_eq_false_iff_not]; omega]
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 5 hrow (Or.inl (by omega)) _
      (dkl_bind dkl_stackOpSize fun _ => dkl_bind dkl_opcodeReg fun _ => dkl_pure _) (by rw [hfilt]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_stackOpSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind, field_opcodeReg_eq _ rexByte p66 false rp 0 op]
      rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl

private theorem fastScalarMap0_row6_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 6)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_row6 rem rexByte p66 lock op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap0_row6
  split
  · rename_i h3; have hop : op.toNat = 0x63 := by omega
    rw [horig]; exact (fastMovsxd_eq rexByte p66 lock rp op hop rem bs off consumed).symm
  · rename_i h8; have hop : op.toNat = 0x68 := by omega
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 6 hrow (Or.inl (by omega)) _
      (dkl_bind dkl_stackOpSize fun sz => dkl_bind (dkl_imm sz.size) fun _ => dkl_pure _) (by rw [hop]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_stackOpSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Field.imm, Field.signedFor, DecodeM.parse, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [fastImm_eq (fastStackOpSize rexByte p66).size rem bs off consumed
        (fun v => (allUsed (.stack (.push (fastStackOpSize rexByte p66) (.imm v)))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 0 op, .unscaled, none, []⟩).bind
          fun y => finishDecode (.stack (.push (fastStackOpSize rexByte p66) (.imm v)), y.2))]
      cases (fastStackOpSize rexByte p66) <;> dsimp only [Size16Up.size, fastImm]
      · unfold fastU16; rcases rem with _ | _ | rem1 <;> try rfl
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl
      · unfold fastU32; rcases rem with _ | _ | _ | _ | rem1 <;> try rfl
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl
      · unfold fastSigned32; rcases rem with _ | _ | _ | _ | rem1 <;> try rfl
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl
  · rename_i h9; have hop : op.toNat = 0x69 := by omega
    rw [horig]; exact (fastImulImm_eq false rexByte p66 lock rp op (Or.inl ⟨rfl, hop⟩) rem bs off consumed).symm
  · rename_i hA; have hop : op.toNat = 0x6A := by omega
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 6 hrow (Or.inl (by omega)) _
      (dkl_bind dkl_stackOpSize fun sz => dkl_bind (dkl_signedImm8 sz.size) fun _ => dkl_pure _) (by rw [hop]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_stackOpSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Field.signedImm8, Field.signedFor, DecodeM.parse, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      change _ = fastRunParser rem ((Parser.signed 8).bind fun a =>
        (allUsed (.stack (.push (fastStackOpSize rexByte p66) (.imm (Bits.zext (fastStackOpSize rexByte p66).size.bits a))))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 0 op, .unscaled, none, []⟩).bind fun y =>
          finishDecode (.stack (.push (fastStackOpSize rexByte p66) (.imm (Bits.zext (fastStackOpSize rexByte p66).size.bits a))), y.2))
        bs off consumed
      rw [fastSignedImm8_eq (fastStackOpSize rexByte p66).size rem bs off consumed
        (fun v => (allUsed (.stack (.push (fastStackOpSize rexByte p66) (.imm v)))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 0 op, .unscaled, none, []⟩).bind
          fun y => finishDecode (.stack (.push (fastStackOpSize rexByte p66) (.imm v)), y.2))]
      cases (fastStackOpSize rexByte p66) <;> (unfold fastSignedImm8; cases rem with
        | zero => rfl
        | succ rem1 =>
          dsimp only; split
          · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
          · rfl)
  · rename_i hB; have hop : op.toNat = 0x6B := by omega
    rw [horig]; exact (fastImulImm_eq true rexByte p66 lock rp op (Or.inr ⟨rfl, hop⟩) rem bs off consumed).symm
  · rfl

private theorem fastScalarMap0_row7_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 7)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_row7 rem lock op bs off consumed = fastDecodeAtFallback bs origPos := by
  unfold fastScalarMap0_row7
  have hop : 0x70 ≤ op.toNat ∧ op.toNat < 0x80 := by omega
  have hfilt : (oneByteRow 7).filter (lineFits 0 op.toNat) = row7x := by
    simp only [oneByteRow, row7x, List.filter_cons, List.filter_nil, lineFits, ops, X86.Compare.le, X86.Compare.lt]
    simp [decide_eq_true hop.1, decide_eq_true hop.2]
  rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 7 hrow (Or.inl (by omega)) _
    (dkl_bind dkl_cond fun _ => dkl_bind dkl_branchOpSize fun _ => dkl_bind (dkl_signedFor .b8) fun _ => dkl_pure _)
    (by rw [hfilt]; rfl)]
  cases lock with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_cond_eq op _ rfl]
    simp only [Parser.bind]
    rw [dm_branchOpSize_eq _ rfl]
    simp only [Field.signedFor, DecodeM.parse, Parser.bind, parser_bind_assoc]
    change _ = fastRunParser rem ((Parser.signed 8).bind fun d => _) bs off consumed
    rw [fastSigned8_eq]; unfold fastSigned8
    cases rem with
    | zero => rfl
    | succ rem1 =>
      dsimp only; split
      · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
      · rfl

private theorem fastScalarMap0_row8_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 8)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_row8 rem rexByte p66 lock op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap0_row8
  split
  · rename_i h0; have hop : op.toNat = 0x80 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 8 hrow (Or.inl (by omega))
    have hsz8 : fastOpSizeOrByte rexByte p66 op = .b8 := by unfold fastOpSizeOrByte; simp [op_bit0_false op (by omega)]
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastGrp1_body_eq .b8 false rexByte p66 lock rp op DecodeM.opSizeOrByte
      (fun m u' => by rw [← hsz8]; exact dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl)
      dkl_opSizeOrByte rem bs off consumed).symm
  · rename_i h1; have hop : op.toNat = 0x81 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 8 hrow (Or.inl (by omega))
    have hszOp : fastOpSizeOrByte rexByte p66 op = (fastOpSize rexByte p66).size := by
      unfold fastOpSizeOrByte; simp [op_bit0_true op (by omega)]
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastGrp1_body_eq (fastOpSize rexByte p66).size false rexByte p66 lock rp op DecodeM.opSizeOrByte
      (fun m u' => by rw [← hszOp]; exact dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl)
      dkl_opSizeOrByte rem bs off consumed).symm
  · rename_i h3; have hop : op.toNat = 0x83 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 8 hrow (Or.inl (by omega))
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastGrp1_body_eq (fastOpSize rexByte p66).size true rexByte p66 lock rp op
      (do return (← DecodeM.opSize).size)
      (fun m u' => by simp only [Bind.bind, Pure.pure]; rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]; rfl)
      (dkl_bind dkl_opSize fun _ => dkl_pure _) rem bs off consumed).symm
  · rename_i h4; rw [horig]; exact (fastTestRmReg_eq rexByte p66 lock rp op (by omega) rem bs off consumed).symm
  · rename_i h5; rw [horig]; exact (fastTestRmReg_eq rexByte p66 lock rp op (by omega) rem bs off consumed).symm
  · rename_i h6; rw [horig]; exact (fastXchgRmReg_eq rexByte p66 lock rp op (by omega) rem bs off consumed).symm
  · rename_i h7; rw [horig]; exact (fastXchgRmReg_eq rexByte p66 lock rp op (by omega) rem bs off consumed).symm
  · rename_i h8; have hop : op.toNat = 0x88 := by omega
    rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed 8 hrow (Or.inl (by omega)) _ (by rw [hop]; rfl)]
    exact (fastTwoOpRmReg_eq true rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i h9; have hop : op.toNat = 0x89 := by omega
    rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed 8 hrow (Or.inl (by omega)) _ (by rw [hop]; rfl)]
    exact (fastTwoOpRmReg_eq true rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i hA; have hop : op.toNat = 0x8A := by omega
    rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed 8 hrow (Or.inl (by omega)) _ (by rw [hop]; rfl)]
    exact (fastRegRm_eq 8 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i hB; have hop : op.toNat = 0x8B := by omega
    rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed 8 hrow (Or.inl (by omega)) _ (by rw [hop]; rfl)]
    exact (fastRegRm_eq 8 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i hD; have hop : op.toNat = 0x8D := by omega
    rw [horig]; exact (fastLea_eq rexByte p66 lock rp op hop rem bs off consumed).symm
  · rename_i hF; have hop : op.toNat = 0x8F := by omega
    rw [horig]; exact (fastPopRm_eq rexByte p66 lock rp op hop rem bs off consumed).symm
  · rfl

private theorem fastScalarMap0_row9_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 9)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_row9 rexByte p66 lock rp op bs origPos consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap0_row9; dsimp only
  split
  · rename_i h0; have hop : op.toNat = 0x90 := by have := beq_iff_eq.mp h0; omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 9 hrow (Or.inl (by omega))
    let rx : DecodeM Instr := do return .exchange (.xchg (← DecodeM.opSize).size (.reg (← Field.opcodeReg)) (.low .rax))
    have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
        (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
        [(⟨.legacy, [.amd, .mandatory .pF3, .rexB], .unscaled⟩, do DecodeM.reservedIf .pauseWithRexInvalid true; rx),
         (⟨.legacy, [.noRep, .rexB], .unscaled⟩, rx),
         (⟨.legacy, [.mandatory .pF2, .rexB], .unscaled⟩, rx),
         (⟨.legacy, [.mandatory .pF3, .rexB], .unscaled⟩, do DecodeM.reservedIf .pauseWithRexInvalid true; pure (.cache .pause)),
         (⟨.legacy, [.mandatory .pF3], .unscaled⟩, pure (.cache .pause)),
         (⟨.legacy, [], .unscaled⟩, pure (.move .nop))] := by
      rw [hrow', hop]; rfl
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ hcand]
    have hb : ∀ lk r, (mkLegacyOpHead rexByte p66 lk r 0 op).b = rexB rexByte := fun _ _ => (rexB_eq rexByte).symm
    have hrep : ∀ lk r, (mkLegacyOpHead rexByte p66 lk r 0 op).rep = r := fun _ _ => rfl
    have hop0 : (op &&& 7).toNat = 0 := by rw [u8_lo3_mod]; omega
    have hamd : liftDialect.cpu.hasQuirk .amdEncodings = false := by decide
    have hp66f : ((if p66 = true then MandatoryPrefix.p66 else MandatoryPrefix.np) == MandatoryPrefix.pF3) = false := by cases p66 <;> rfl
    have hp66f2 : ((if p66 = true then MandatoryPrefix.p66 else MandatoryPrefix.np) == MandatoryPrefix.pF2) = false := by cases p66 <;> rfl
    cases hbne : (rexB rexByte != 0) with
    | true =>
      cases rp with
      | none =>
        simp only [firstFit, allHold, When.holds, Head.mandatory, DecodeM.amd, DecodeM.dialect,
          DecodeM.head, DecodeM.state, DecodeM.change, Bind.bind, Pure.pure, Parser.bind,
          hamd, hb, hrep, hbne, ↓reduceIte, beq_self_eq_true, parser_bind_assoc]
        cases lock with
        | true =>
          simp only [↓reduceIte]
          have hkl : DKeepsLock rx := dkl_bind dkl_opSize fun _ => dkl_bind dkl_opcodeReg fun _ => dkl_pure _
          exact Eq.symm (by
            simpa only [rx, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem _ bs off consumed
                (hkl ⟨liftDialect, mkLegacyOpHead rexByte p66 true .none 0 op, .unscaled, none, [.lock]⟩ (by simp)))
        | false =>
          simp only [rx, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
          rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
          simp only [Parser.bind, field_opcodeReg_eq _ rexByte p66 false .none 0 op, hop0, Nat.zero_add]
          rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
      | repne =>
        simp only [firstFit, allHold, When.holds, Head.mandatory, DecodeM.amd, DecodeM.dialect,
          DecodeM.head, DecodeM.state, DecodeM.change, Bind.bind, Pure.pure, Parser.bind,
          hamd, hb, hrep, hbne, ↓reduceIte, beq_self_eq_true,
          show (Rep.repne == Rep.none) = false from rfl, parser_bind_assoc]
        cases lock with
        | true =>
          simp only [↓reduceIte]
          have hkl : DKeepsLock rx := dkl_bind dkl_opSize fun _ => dkl_bind dkl_opcodeReg fun _ => dkl_pure _
          exact Eq.symm (by
            simpa only [rx, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem _ bs off consumed
                (hkl ⟨liftDialect, mkLegacyOpHead rexByte p66 true .repne 0 op, .unscaled, none, [.lock]⟩ (by simp)))
        | false =>
          simp only [rx, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
          rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
          simp only [Parser.bind, field_opcodeReg_eq _ rexByte p66 false .repne 0 op, hop0, Nat.zero_add]
          rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
      | rep =>
        simp only [firstFit, allHold, When.holds, Head.mandatory, DecodeM.amd, DecodeM.dialect,
          DecodeM.head, DecodeM.state, DecodeM.change, Bind.bind, Pure.pure, Parser.bind,
          hamd, hb, hrep, hbne, ↓reduceIte, beq_self_eq_true,
          show (Rep.rep == Rep.none) = false from rfl,
          show (MandatoryPrefix.pF3 == MandatoryPrefix.pF2) = false from rfl,
          DecodeM.reservedIf, DecodeM.parse]
        cases rem <;> rfl
    | false =>
      cases rp with
      | rep =>
        simp only [firstFit, allHold, When.holds, Head.mandatory, DecodeM.amd, DecodeM.dialect,
          DecodeM.head, DecodeM.state, DecodeM.change, Bind.bind, Pure.pure, Parser.bind,
          hamd, hb, hrep, hbne, ↓reduceIte, Bool.false_eq_true,
          show (Rep.rep == Rep.none) = false from rfl,
          show (MandatoryPrefix.pF3 == MandatoryPrefix.pF2) = false from rfl,
          show (MandatoryPrefix.pF3 == MandatoryPrefix.pF3) = true from rfl, parser_bind_assoc]
        cases lock with
        | true =>
          simp only [↓reduceIte]
          exact Eq.symm (by
            simpa only [Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem _ bs off consumed
                (dkl_pure (.cache .pause) ⟨liftDialect, mkLegacyOpHead rexByte p66 true .rep 0 op, .unscaled, none, [.lock]⟩ (by simp)))
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
      | none =>
        simp only [firstFit, allHold, When.holds, Head.mandatory, DecodeM.amd, DecodeM.dialect,
          DecodeM.head, DecodeM.state, DecodeM.change, Bind.bind, Pure.pure, Parser.bind,
          hamd, hb, hrep, hbne, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true,
          show (mkLegacyOpHead rexByte p66 lock .none 0 op).prefix66 = p66 from rfl,
          show (mkLegacyOpHead rexByte p66 lock .none 0 op).pp = .np from rfl,
          hp66f, hp66f2, parser_bind_assoc]
        cases lock with
        | true =>
          simp only [↓reduceIte]
          exact Eq.symm (by
            simpa only [Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem _ bs off consumed
                (dkl_pure (.move .nop) ⟨liftDialect, mkLegacyOpHead rexByte p66 true .none 0 op, .unscaled, none, [.lock]⟩ (by simp)))
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
      | repne =>
        simp only [firstFit, allHold, When.holds, Head.mandatory, DecodeM.amd, DecodeM.dialect,
          DecodeM.head, DecodeM.state, DecodeM.change, Bind.bind, Pure.pure, Parser.bind,
          hamd, hb, hrep, hbne, ↓reduceIte, Bool.false_eq_true,
          show (Rep.repne == Rep.none) = false from rfl,
          show (MandatoryPrefix.pF2 == MandatoryPrefix.pF3) = false from rfl,
          show (MandatoryPrefix.pF2 == MandatoryPrefix.pF2) = true from rfl, parser_bind_assoc]
        cases lock with
        | true =>
          simp only [↓reduceIte]
          exact Eq.symm (by
            simpa only [Pure.pure, Parser.bind, parser_bind_assoc] using
              fastRunParser_keepsLock rem _ bs off consumed
                (dkl_pure (.move .nop) ⟨liftDialect, mkLegacyOpHead rexByte p66 true .repne 0 op, .unscaled, none, [.lock]⟩ (by simp)))
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
  · rename_i hne0
    split
    · rename_i hlt8
      have hop : 0x91 ≤ op.toNat ∧ op.toNat < 0x98 := by
        have : (op &&& 15).toNat ≠ 0 := by intro h; exact hne0 (beq_iff_eq.mpr h)
        omega
      have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 0 op)
          (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 0 op).opcode.toNat []) =
          [(⟨.legacy, [], .unscaled⟩,
            do return .exchange (.xchg (← DecodeM.opSize).size (.reg (← Field.opcodeReg)) (.low .rax)))] := by
        rw [candidates_map0_row rexByte p66 lock rp op 9 hrow (Or.inl (by omega))]
        have hne : ∀ k, k ≠ op.toNat → (k ≤ᵇ op.toNat && op.toNat <ᵇ k + 1) = false := fun k hk => by
          simp only [X86.Compare.le, X86.Compare.lt]
          apply Bool.eq_false_iff.mpr; intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
        simp only [oneByteRow, row9x, List.filter_cons, List.filter_nil, lineFits, ops, X86.Decode.op, reserved,
          hne 0x90 (by omega), hne 0x98 (by omega), hne 0x99 (by omega), hne 0x9A (by omega),
          hne 0x9B (by omega), hne 0x9C (by omega), hne 0x9D (by omega), hne 0x9E (by omega),
          hne 0x9F (by omega), Bool.false_and,
          show (0x91 ≤ᵇ op.toNat && op.toNat <ᵇ 0x91 + 7) = true by
            simp [X86.Compare.le, X86.Compare.lt, decide_eq_true hop.1, decide_eq_true hop.2]]
        rfl
      rw [horig, afterHead_single_uncond_nolock rexByte p66 lock rp 0 op (Or.inl rfl) _
        (dkl_bind dkl_opSize fun _ => dkl_bind dkl_opcodeReg fun _ => dkl_pure _) hcand]
      cases lock with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
        simp only [Parser.bind, field_opcodeReg_eq _ rexByte p66 false rp 0 op]
        rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
    · split
      · rename_i h8; have hop : op.toNat = 0x98 := by have := beq_iff_eq.mp h8; omega
        rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 9 hrow (Or.inl (by omega)) _ (dkl_bind dkl_opSize fun _ => dkl_pure _) (by rw [hop]; rfl)]
        cases lock with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
          rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
          simp only [Parser.bind]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
      · split
        · rename_i h9; have hop : op.toNat = 0x99 := by have := beq_iff_eq.mp h9; omega
          rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 9 hrow (Or.inl (by omega)) _ (dkl_bind dkl_opSize fun _ => dkl_pure _) (by rw [hop]; rfl)]
          cases lock with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
            rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
            simp only [Parser.bind]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
        · rfl

private theorem fastScalarMap0_rowA_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 10)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_rowA rem rexByte p66 lock rp op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  have hmovs : ∀ (hop : op.toNat = 0xA4 ∨ op.toNat = 0xA5),
      (if lock then none else
        let tm : Times := if rp == .none then .once else .counted
        some (.string ⟨.movs .ds tm, fastOpSizeOrByte rexByte p66 op, .b64⟩, consumed)) =
      fastDecodeAtFallback bs origPos := fun hop => by
    have hkl : DKeepsLock (do return .string ⟨.movs (← DecodeM.dataSeg) (← times), ← DecodeM.opSizeOrByte, ← DecodeM.addressSize⟩ : DecodeM Instr) := by
      unfold DecodeM.dataSeg DecodeM.segFor times rep
      exact dkl_bind dkl_head fun _ => dkl_bind (dkl_bind dkl_head fun _ => dkl_pure _) fun _ =>
        dkl_bind dkl_opSizeOrByte fun _ => dkl_bind dkl_addressSize fun _ => dkl_pure _
    have hc : ((oneByteRow 10).filter (lineFits 0 op.toNat)).flatMap (fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
        [(⟨.legacy, [], .unscaled⟩,
          do return .string ⟨.movs (← DecodeM.dataSeg) (← times), ← DecodeM.opSizeOrByte, ← DecodeM.addressSize⟩)] := by
      rcases hop with h1 | h1 <;> (rw [h1]; rfl)
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 10 hrow (Or.inl (by omega)) _ hkl hc]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DecodeM.dataSeg, DecodeM.segFor, times, rep,
        DecodeM.head, DecodeM.state, Bind.bind, Pure.pure,
        Parser.bind, parser_bind_assoc,
        show (mkLegacyOpHead rexByte p66 false rp 0 op).seg = none from rfl,
        show (mkLegacyOpHead rexByte p66 false rp 0 op).rep = rp from rfl]
      rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
      simp only [Parser.bind]
      rw [dm_addressSize_eq _ rfl rfl]
      simp only [Parser.bind]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
  have hstos : ∀ (hop : op.toNat = 0xAA ∨ op.toNat = 0xAB),
      (if lock then none else
        let tm : Times := if rp == .none then .once else .counted
        some (.string ⟨.stos tm, fastOpSizeOrByte rexByte p66 op, .b64⟩, consumed)) =
      fastDecodeAtFallback bs origPos := fun hop => by
    have hkl : DKeepsLock (do return .string ⟨.stos (← times), ← DecodeM.opSizeOrByte, ← DecodeM.addressSize⟩ : DecodeM Instr) := by
      unfold times rep
      exact dkl_bind (dkl_bind dkl_head fun _ => dkl_pure _) fun _ =>
        dkl_bind dkl_opSizeOrByte fun _ => dkl_bind dkl_addressSize fun _ => dkl_pure _
    have hc : ((oneByteRow 10).filter (lineFits 0 op.toNat)).flatMap (fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
        [(⟨.legacy, [], .unscaled⟩,
          do return .string ⟨.stos (← times), ← DecodeM.opSizeOrByte, ← DecodeM.addressSize⟩)] := by
      rcases hop with h1 | h1 <;> (rw [h1]; rfl)
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 10 hrow (Or.inl (by omega)) _ hkl hc]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, times, rep, DecodeM.head,
        DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc,
        show (mkLegacyOpHead rexByte p66 false rp 0 op).rep = rp from rfl]
      rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
      simp only [Parser.bind]
      rw [dm_addressSize_eq _ rfl rfl]
      simp only [Parser.bind]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
  unfold fastScalarMap0_rowA
  split
  · rename_i h4; exact hmovs (Or.inl (by omega))
  · rename_i h5; exact hmovs (Or.inr (by omega))
  · rename_i h8; have hop : op.toNat = 0xA8 := by omega
    rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed 10 hrow (Or.inl (by omega)) _ (by rw [hop]; rfl)]
    exact (fastRaxImm_eq 8 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i h9; have hop : op.toNat = 0xA9 := by omega
    rw [horig, map0_single_eq rem rexByte p66 lock rp op bs off consumed 10 hrow (Or.inl (by omega)) _ (by rw [hop]; rfl)]
    exact (fastRaxImm_eq 8 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i hA; exact hstos (Or.inl (by omega))
  · rename_i hB; exact hstos (Or.inr (by omega))
  · rfl

private theorem fastScalarMap0_rowB_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 11)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_rowB rem rexByte p66 lock op bs off consumed = fastDecodeAtFallback bs origPos := by
  unfold fastScalarMap0_rowB
  rw [u8_bit3_eq]
  by_cases hlt : op.toNat % 16 < 8
  · have hop : 0xB0 ≤ op.toNat ∧ op.toNat < 0xB8 := by omega
    simp only [decide_eq_true hlt, ↓reduceIte]
    have hfilt : (oneByteRow 11).filter (lineFits 0 op.toNat) =
        [ops 0xB0 8 [] do return .move (.mov .b8 (.reg (← Field.opcodeReg) (.imm (← Field.unsigned 8))))] := by
      simp only [oneByteRow, rowBx, List.filter_cons, List.filter_nil, lineFits, ops, X86.Compare.le, X86.Compare.lt]
      simp [decide_eq_true hop.1, decide_eq_true hop.2,
        show decide (0xB8 ≤ op.toNat) = false by rw [decide_eq_false_iff_not]; omega]
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 11 hrow (Or.inl (by omega)) _
      (dkl_bind dkl_opcodeReg fun _ => dkl_bind (dkl_unsigned 8) fun _ => dkl_pure _) (by rw [hfilt]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Field.unsigned, DecodeM.parse, Bind.bind, Pure.pure,
        Parser.bind, parser_bind_assoc, field_opcodeReg_eq .b8 rexByte p66 false rp 0 op]
      rw [fastImm8_eq rem bs off consumed (fun v =>
        (allUsed (.move (.mov .b8 (.reg (fastReg .b8 (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte)) (.imm v))))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 0 op, .unscaled, none, []⟩).bind fun y =>
          finishDecode (.move (.mov .b8 (.reg (fastReg .b8 (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte)) (.imm v))), y.2))]
      unfold fastImm8
      cases rem with
      | zero => rfl
      | succ rem1 =>
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl
  · have hop : 0xB8 ≤ op.toNat ∧ op.toNat < 0xC0 := by omega
    simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    have hfilt : (oneByteRow 11).filter (lineFits 0 op.toNat) =
        [ops 0xB8 8 [] do let sz ← DecodeM.opSize; return .move (.mov sz.size (.reg (← Field.opcodeReg) (.imm (← Field.unsigned sz.bits))))] := by
      simp only [oneByteRow, rowBx, List.filter_cons, List.filter_nil, lineFits, ops, X86.Compare.le, X86.Compare.lt]
      simp [decide_eq_true hop.1, decide_eq_true hop.2,
        show decide (op.toNat < 0xB8) = false by rw [decide_eq_false_iff_not]; omega]
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 11 hrow (Or.inl (by omega)) _
      (dkl_bind dkl_opSize fun sz => dkl_bind dkl_opcodeReg fun _ => dkl_bind (dkl_unsigned sz.bits) fun _ => dkl_pure _)
      (by rw [hfilt]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind, field_opcodeReg_eq _ rexByte p66 false rp 0 op, Field.unsigned,
        DecodeM.parse, Bind.bind, Pure.pure, parser_bind_assoc]
      cases (fastOpSize rexByte p66) with
      | b16 =>
        dsimp only [Size16Up.size, Size16Up.bits, fastUnsigned]
        let dst := fastReg .b16 (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte)
        rw [fastU16_eq rem bs off consumed (fun v => (allUsed (.move (.mov .b16 (.reg dst (.imm v))))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 0 op, .unscaled, none, []⟩).bind
          fun y => finishDecode (.move (.mov .b16 (.reg dst (.imm v))), y.2))]
        unfold fastU16
        rcases rem with _ | _ | rem1 <;> try rfl
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl
      | b32 =>
        dsimp only [Size16Up.size, Size16Up.bits, fastUnsigned]
        let dst := fastReg .b32 (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte)
        rw [fastU32_eq rem bs off consumed (fun v => (allUsed (.move (.mov .b32 (.reg dst (.imm v))))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 0 op, .unscaled, none, []⟩).bind
          fun y => finishDecode (.move (.mov .b32 (.reg dst (.imm v))), y.2))]
        unfold fastU32
        rcases rem with _ | _ | _ | _ | rem1 <;> try rfl
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl
      | b64 =>
        dsimp only [Size16Up.size, Size16Up.bits, fastUnsigned]
        let dst := fastReg .b64 (rexFlag rexByte) ((op &&& 7).toNat + rexB rexByte)
        rw [fastU64_eq rem bs off consumed (fun v => (allUsed (.move (.mov .b64 (.reg dst (.imm v))))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 0 op, .unscaled, none, []⟩).bind
          fun y => finishDecode (.move (.mov .b64 (.reg dst (.imm v))), y.2))]
        unfold fastU64
        rcases rem with _ | _ | _ | _ | _ | _ | _ | _ | rem1 <;> try rfl
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl

private theorem fastScalarMap0_rowC_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 12)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_rowC rem rexByte p66 lock op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap0_rowC
  split
  · rename_i h0; have hop : op.toNat = 0xC0 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 12 hrow (Or.inl (by omega))
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastShift_body_eq 0 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i h1; have hop : op.toNat = 0xC1 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 12 hrow (Or.inl (by omega))
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastShift_body_eq 0 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i h3; have hop : op.toNat = 0xC3 := by omega
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 12 hrow (Or.inl (by omega)) _ (dkl_bind dkl_branchOpSize fun _ => dkl_pure _) (by rw [hop]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_branchOpSize_eq _ rfl]
      simp only [Parser.bind]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
  · rename_i h6; rw [horig]; exact (fastMovRmImm_eq rexByte p66 lock rp op (by omega) rem bs off consumed).symm
  · rename_i h7; rw [horig]; exact (fastMovRmImm_eq rexByte p66 lock rp op (by omega) rem bs off consumed).symm
  · rename_i h9; have hop : op.toNat = 0xC9 := by omega
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 12 hrow (Or.inl (by omega)) _ (dkl_bind dkl_stackOpSize fun _ => dkl_pure _) (by rw [hop]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_stackOpSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind]; rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
  · rename_i hC; have hop : op.toNat = 0xCC := by omega
    exact map0_pure_flag_eq rem rexByte p66 lock rp op bs origPos off consumed horig (.far .int3) 12 hrow (Or.inl (by omega)) (by rw [hop]; rfl)
  · rfl

private theorem fastScalarMap0_rowD_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 13)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_rowD rem rexByte p66 lock op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap0_rowD
  split
  · rename_i h0; have hop : op.toNat = 0xD0 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 13 hrow (Or.inl (by omega))
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastShift_body_eq 1 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i h1; have hop : op.toNat = 0xD1 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 13 hrow (Or.inl (by omega))
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastShift_body_eq 1 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i h2; have hop : op.toNat = 0xD2 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 13 hrow (Or.inl (by omega))
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastShift_body_eq 2 rexByte p66 lock rp op rem bs off consumed).symm
  · rename_i h3; have hop : op.toNat = 0xD3 := by omega
    have hrow' := candidates_map0_row rexByte p66 lock rp op 13 hrow (Or.inl (by omega))
    rw [horig, afterHead_by_cands rexByte p66 lock rp 0 op (Or.inl rfl) _ (by rw [hrow', hop])]
    exact (fastShift_body_eq 2 rexByte p66 lock rp op rem bs off consumed).symm
  · rfl

private theorem fastScalarMap0_rowE_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 14)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_rowE rem lock op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap0_rowE
  split
  · rename_i h8; have hop : op.toNat = 0xE8 := by omega
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 14 hrow (Or.inr (by omega)) _
      (dkl_bind dkl_branchOpSize fun sz => dkl_bind (dkl_signedFor sz.size) fun _ => dkl_pure _) (by rw [hop]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_branchOpSize_eq _ rfl]
      simp only [Field.signedFor, DecodeM.parse, Parser.bind, parser_bind_assoc]
      change _ = fastRunParser rem ((Parser.signed 32).bind fun d => _) bs off consumed
      rw [fastSigned32_eq]; unfold fastSigned32
      rcases rem with _ | _ | _ | _ | rem1 <;> try rfl
      dsimp only; split
      · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
      · rfl
  · rename_i h9; have hop : op.toNat = 0xE9 := by omega
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 14 hrow (Or.inr (by omega)) _
      (dkl_bind dkl_branchOpSize fun sz => dkl_bind (dkl_signedFor sz.size) fun _ => dkl_pure _) (by rw [hop]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_branchOpSize_eq _ rfl]
      simp only [Field.signedFor, DecodeM.parse, Parser.bind, parser_bind_assoc]
      change _ = fastRunParser rem ((Parser.signed 32).bind fun d => _) bs off consumed
      rw [fastSigned32_eq]; unfold fastSigned32
      rcases rem with _ | _ | _ | _ | rem1 <;> try rfl
      dsimp only; split
      · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
      · rfl
  · rename_i hB; have hop : op.toNat = 0xEB := by omega
    rw [horig, map0_single_nl_eq rem rexByte p66 lock rp op bs off consumed 14 hrow (Or.inr (by omega)) _
      (dkl_bind dkl_branchOpSize fun _ => dkl_bind (dkl_signedFor .b8) fun _ => dkl_pure _) (by rw [hop]; rfl)]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_branchOpSize_eq _ rfl]
      simp only [Field.signedFor, DecodeM.parse, Parser.bind, parser_bind_assoc]
      change _ = fastRunParser rem ((Parser.signed 8).bind fun d => _) bs off consumed
      rw [fastSigned8_eq]; unfold fastSigned8
      cases rem with
      | zero => rfl
      | succ rem1 =>
        dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl
  · rfl

private theorem fastScalarMap0_rowF_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 15)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0_rowF rem rexByte p66 lock op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap0_rowF
  split
  · rename_i h5; have hop : op.toNat = 0xF5 := by omega
    exact map0_pure_flag_eq rem rexByte p66 lock rp op bs origPos off consumed horig (.flag .cmc) 15 hrow (Or.inr (by omega)) (by rw [hop]; rfl)
  · rename_i h6; rw [horig]; exact (fastGrp3_eq rexByte p66 lock rp op (by omega) rem bs off consumed).symm
  · rename_i h7; rw [horig]; exact (fastGrp3_eq rexByte p66 lock rp op (by omega) rem bs off consumed).symm
  · rename_i h8; have hop : op.toNat = 0xF8 := by omega
    exact map0_pure_flag_eq rem rexByte p66 lock rp op bs origPos off consumed horig (.flag .clc) 15 hrow (Or.inr (by omega)) (by rw [hop]; rfl)
  · rename_i h9; have hop : op.toNat = 0xF9 := by omega
    exact map0_pure_flag_eq rem rexByte p66 lock rp op bs origPos off consumed horig (.flag .stc) 15 hrow (Or.inr (by omega)) (by rw [hop]; rfl)
  · rename_i hC; have hop : op.toNat = 0xFC := by omega
    exact map0_pure_flag_eq rem rexByte p66 lock rp op bs origPos off consumed horig (.flag .cld) 15 hrow (Or.inr (by omega)) (by rw [hop]; rfl)
  · rename_i hD; have hop : op.toNat = 0xFD := by omega
    exact map0_pure_flag_eq rem rexByte p66 lock rp op bs origPos off consumed horig (.flag .std) 15 hrow (Or.inr (by omega)) (by rw [hop]; rfl)
  · rename_i hE; have hop : op.toNat = 0xFE := by omega
    rw [horig]; exact (fastGrp4_eq rexByte p66 lock rp op hop rem bs off consumed).symm
  · rename_i hF; have hop : op.toNat = 0xFF := by omega
    exact fastGrp5_eq rexByte p66 lock rp op hop rem bs origPos off consumed horig
  · rfl

theorem fastScalarMap0_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 0 op)) bs off consumed) :
    fastScalarMap0 rem rexByte p66 lock rp op bs origPos off consumed =
      fastDecodeAtFallback bs origPos := by
  have hhi : (op >>> 4).toNat = op.toNat / 16 := u8_hi4_eq op
  unfold fastScalarMap0
  split
  · rename_i h0; exact fastScalarMap0_0_3_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h1; exact fastScalarMap0_0_3_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h2; exact fastScalarMap0_0_3_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h3; exact fastScalarMap0_0_3_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h5; exact fastScalarMap0_row5_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h6; exact fastScalarMap0_row6_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h7; exact fastScalarMap0_row7_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h8; exact fastScalarMap0_row8_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h9; exact fastScalarMap0_row9_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i hA; exact fastScalarMap0_rowA_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i hB; exact fastScalarMap0_rowB_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i hC; exact fastScalarMap0_rowC_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i hD; exact fastScalarMap0_rowD_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i hE; exact fastScalarMap0_rowE_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i hF; exact fastScalarMap0_rowF_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rfl

/-! ## Section 5: Direct Map-0F (`0F xx`) Scalar Fast Path + Proofs -/

@[noinline] def fastNop0F1E (rem : Nat) (rexByte : UInt8) (lock : Bool) (rp : Rep)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match rp with
  | .rep =>
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      if (m >>> 6) == 3 && ((m >>> 3) &&& 7) == 1 then fastDecodeAtFallback bs origPos
      else if m == 0xFA then if lock then none else some (.cet .endbr64, c1)
      else if m == 0xFB then if lock then none else some (.cet .endbr32, c1)
      else if lock then none
      else fastSkipOperand rexByte m rem1 bs off1 c1 fun _ _ c2 => some (.move .nop, c2)
  | _ =>
    if lock then none
    else fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      fastSkipOperand rexByte m rem1 bs off1 c1 fun _ _ c2 => some (.move .nop, c2)

@[noinline] def fastNop0F1F (rem : Nat) (rexByte : UInt8) (lock : Bool)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    fastSkipOperand rexByte m rem1 bs off1 c1 fun _ _ c2 => some (.move .nop, c2)

@[noinline] def fastCmovcc (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSize rexByte p66
    let cc := fastCond (op &&& 15).toNat
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
      fastRm sz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
        some (.move (.cmovcc cc sz (.inPlace dst) src), c2)

@[noinline] def fastSetcc (rem : Nat) (rexByte : UInt8) (lock : Bool) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let cc := fastCond (op &&& 15).toNat
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      fastRm .b8 rexByte m rem1 bs off1 c1 fun dst _ _ c2 =>
        some (.bitOps (.setcc cc dst), c2)

@[noinline] def fastBtReg (kind : UInt8) (rem : Nat) (rexByte : UInt8) (p66 lock : Bool)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if kind == 0 then
    if lock then none
    else
      let sz := fastOpSize rexByte p66
      fastModrm rem bs off consumed fun m rem1 off1 c1 =>
        let src : RegImm sz.size := .reg (fastReg sz.size (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte))
        fastRm sz.size rexByte m rem1 bs off1 c1 fun dst _ _ c2 =>
          some (.bitOps (.bt sz dst src), c2)
  else
    let sz := fastOpSize rexByte p66
    let bop : BtOp := if kind == 1 then .bts else if kind == 2 then .btr else .btc
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let src : RegImm sz.size := .reg (fastReg sz.size (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte))
      fastRmwDest sz.size rexByte m lock rem1 bs off1 c1 fun dst _ _ c2 =>
        some (.bitOps (.bitModify bop sz dst src), c2)

@[noinline] def fastDoubleShift (isRight isImm : Bool) (rem : Nat)
    (rexByte : UInt8) (p66 lock : Bool)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSize rexByte p66
    let dir : Direction := if isRight then .right else .left
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let src := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
      fastRm sz.size rexByte m rem1 bs off1 c1 fun dst rem2 off2 c2 =>
        if isImm then
          fastImm8 rem2 bs off2 c2 fun imm _ _ c3 =>
            some (.shift (.doubleShift dir sz (.inPlace dst) src (.imm imm) .set), c3)
        else
          some (.shift (.doubleShift dir sz (.inPlace dst) src .cl .set), c2)

@[noinline] def fastImul2 (rem : Nat) (rexByte : UInt8) (p66 lock : Bool)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSize rexByte p66
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
      fastRm sz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
        some (.arithmetic (.imul sz (.inPlace dst) src .set), c2)

@[noinline] def fastCmpxchgXadd (isXadd : Bool) (rem : Nat)
    (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  let sz := fastOpSizeOrByte rexByte p66 op
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    let r := fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)
    fastRmwDest sz rexByte m lock rem1 bs off1 c1 fun dst _ _ c2 =>
      if isXadd then some (.exchange (.xadd sz dst r), c2)
      else some (.exchange (.cmpxchg sz dst r), c2)

@[noinline] def fastMovx (isSigned is16 : Bool) (rem : Nat)
    (rexByte : UInt8) (p66 lock : Bool)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSize rexByte p66
    let sgn : Sign := if isSigned then .signed else .unsigned
    let srcSz : Size32Down := if is16 then .b16 else .b8
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
      fastRm srcSz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
        some (.move (.extend sgn sz dst srcSz src), c2)

@[noinline] def fastBtImm (rem : Nat) (rexByte : UInt8) (p66 lock : Bool)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  fastModrm rem bs off consumed fun m rem1 off1 c1 =>
    let d := ((m >>> 3) &&& 7).toNat
    if d < 4 then none
    else
      let sz := fastOpSize rexByte p66
      if d == 4 then
        if lock then none
        else fastRm sz.size rexByte m rem1 bs off1 c1 fun dst rem2 off2 c2 =>
          fastImm8 rem2 bs off2 c2 fun imm _ _ c3 =>
            some (.bitOps (.bt sz dst (.imm (Bits.zext sz.size.bits imm))), c3)
      else
        let bop : BtOp := if d == 5 then .bts else if d == 6 then .btr else .btc
        fastRmwDest sz.size rexByte m lock rem1 bs off1 c1 fun dst rem2 off2 c2 =>
          fastImm8 rem2 bs off2 c2 fun imm _ _ c3 =>
            some (.bitOps (.bitModify bop sz dst (.imm (Bits.zext sz.size.bits imm))), c3)

@[noinline] def fastBitScan (isHigh : Bool) (rem : Nat)
    (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (bs : ByteArray) (off consumed : Nat) : Option (Instr × Nat) :=
  if lock then none
  else
    let sz := fastOpSize rexByte p66
    let h : Half := if isHigh then .high else .low
    let isCount := rp == .rep
    fastModrm rem bs off consumed fun m rem1 off1 c1 =>
      let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
      fastRm sz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
        if isCount then some (.bitOps (.countZeros h sz dst src .set), c2)
        else some (.bitOps (.scan h sz dst src), c2)

@[inline] def fastScalarMap1_row1 (rem : Nat) (rexByte : UInt8) (lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 0xE => fastNop0F1E rem rexByte lock rp bs origPos off consumed
  | 0xF => fastNop0F1F rem rexByte lock bs off consumed
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap1_rowA (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 3 => fastBtReg 0 rem rexByte p66 lock bs off consumed
  | 4 => fastDoubleShift false true rem rexByte p66 lock bs off consumed
  | 5 => fastDoubleShift false false rem rexByte p66 lock bs off consumed
  | 0xB => fastBtReg 1 rem rexByte p66 lock bs off consumed
  | 0xC => fastDoubleShift true true rem rexByte p66 lock bs off consumed
  | 0xD => fastDoubleShift true false rem rexByte p66 lock bs off consumed
  | 0xF => fastImul2 rem rexByte p66 lock bs off consumed
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap1_rowB (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op &&& 15).toNat with
  | 0 | 1 => fastCmpxchgXadd false rem rexByte p66 lock op bs off consumed
  | 3 => fastBtReg 2 rem rexByte p66 lock bs off consumed
  | 6 => fastMovx false false rem rexByte p66 lock bs off consumed
  | 7 => fastMovx false true rem rexByte p66 lock bs off consumed
  | 0xA => fastBtImm rem rexByte p66 lock bs off consumed
  | 0xB => fastBtReg 3 rem rexByte p66 lock bs off consumed
  | 0xC => fastBitScan false rem rexByte p66 lock rp bs off consumed
  | 0xD => fastBitScan true rem rexByte p66 lock rp bs off consumed
  | 0xE => fastMovx true false rem rexByte p66 lock bs off consumed
  | 0xF => fastMovx true true rem rexByte p66 lock bs off consumed
  | _ => fastDecodeAtFallback bs origPos

@[inline] def fastScalarMap1_rowC (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  let lo := (op &&& 15).toNat
  if lo < 2 then
    fastCmpxchgXadd true rem rexByte p66 lock op bs off consumed
  else if 8 ≤ lo then
    if lock then none
    else some (.move (.bswap (fastOpSize rexByte p66) (fastGpr ((op &&& 7).toNat + rexB rexByte))), consumed)
  else
    fastDecodeAtFallback bs origPos

def fastScalarMap1 (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) : Option (Instr × Nat) :=
  match (op >>> 4).toNat with
  | 1 => fastScalarMap1_row1 rem rexByte lock rp op bs origPos off consumed
  | 4 => fastCmovcc rem rexByte p66 lock op bs off consumed
  | 8 =>
    if lock then none
    else fastSigned32 rem bs off consumed fun disp _ _ c1 =>
      some (.branch (.jcc (fastCond (op &&& 15).toNat) .b64 disp), c1)
  | 9 => fastSetcc rem rexByte lock op bs off consumed
  | 0xA => fastScalarMap1_rowA rem rexByte p66 lock op bs origPos off consumed
  | 0xB => fastScalarMap1_rowB rem rexByte p66 lock rp op bs origPos off consumed
  | 0xC => fastScalarMap1_rowC rem rexByte p66 lock op bs origPos off consumed
  | _ => fastDecodeAtFallback bs origPos

/-! ### Map-0F Proofs -/

private theorem lift_has_cmov : liftDialect.cpu.has .cmov = true := by decide
private theorem lift_has_bmi1 : liftDialect.cpu.has .bmi1 = true := by decide
private theorem lift_has_lzcnt : liftDialect.cpu.has .lzcnt = true := by decide

private theorem map1_valid_of_ne (op : UInt8) (h1 : op.toNat ≠ 1) (h2 : op.toNat ≠ 0xB9) (h3 : op.toNat ≠ 0xFF) :
    (1 : Nat) = 0 ∨ ((1 : Nat) = 1 ∧ op ≠ 1 ∧ op ≠ 0xB9 ∧ op ≠ 0xFF) :=
  Or.inr ⟨rfl, fun h => h1 (by subst h; rfl), fun h => h2 (by subst h; rfl), fun h => h3 (by subst h; rfl)⟩

private theorem map1_single_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat)
    (r : Nat) (hr : op.toNat / 16 = r)
    (h1 : op.toNat ≠ 1) (h2 : op.toNat ≠ 0xB9) (h3 : op.toNat ≠ 0xFF)
    (read : DecodeM Instr)
    (hc : ((map0FRow r).filter (lineFits 0x0F op.toNat)).flatMap (fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
        [(⟨.legacy, [], .unscaled⟩, read)]) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastRunParser rem
        ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 1 op, .unscaled, none,
                if lock then [.lock] else []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off consumed :=
  afterHead_single_uncond rexByte p66 lock rp 1 op (map1_valid_of_ne op h1 h2 h3) read
    (by rw [candidates_map1_row rexByte p66 lock rp op r hr]; exact hc) rem bs off consumed

private theorem map1_single_nl_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (off consumed : Nat)
    (r : Nat) (hr : op.toNat / 16 = r)
    (h1 : op.toNat ≠ 1) (h2 : op.toNat ≠ 0xB9) (h3 : op.toNat ≠ 0xFF)
    (read : DecodeM Instr) (hkl : DKeepsLock read)
    (hc : ((map0FRow r).filter (lineFits 0x0F op.toNat)).flatMap (fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
        [(⟨.legacy, [], .unscaled⟩, read)]) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      if lock then none
      else fastRunParser rem
        ((read ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 1 op, .unscaled, none, []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off consumed :=
  afterHead_single_uncond_nolock rexByte p66 lock rp 1 op (map1_valid_of_ne op h1 h2 h3) read hkl
    (by rw [candidates_map1_row rexByte p66 lock rp op r hr]; exact hc) rem bs off consumed

private theorem flatMap_filter_no_legacy (p : Line → Bool)
    (ls : List Line) (h : ls.all (fun l => (l.variants.filter (·.encoding == .legacy)).isEmpty) = true) :
    (ls.filter p).flatMap (fun l => (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) = [] := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [List.filter_cons]
    cases p l <;> simp [h.1, ih h.2]

private theorem row0F4x_tail_no_legacy :
    row0F4x.tail.all (fun l => (l.variants.filter (·.encoding == .legacy)).isEmpty) = true := by decide

private theorem row0F9x_tail_no_legacy :
    row0F9x.tail.all (fun l => (l.variants.filter (·.encoding == .legacy)).isEmpty) = true := by decide

private theorem row0FCx_init_lt_C8 :
    (row0FCx.take (row0FCx.length - 1)).all (fun l => decide (l.first % 256 + l.count ≤ 0xC8)) = true := by decide

private theorem fastNop0F1E_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0x1E) (bs : ByteArray) (origPos off consumed : Nat)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed) :
    fastNop0F1E rem rexByte lock rp bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hrow := candidates_map1_row rexByte p66 lock rp op 1 (by omega)
  let rdssp : DecodeM Instr := do return .cet (.rdssp (← DecodeM.opSize32or64) (← Field.rmGpr))
  let nop : DecodeM Instr := Field.ignoringOperand (Instr.move .nop)
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 1 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 1 op).opcode.toNat []) =
      [(⟨.legacy, [.mandatory .pF3, .register, .digit 1], .unscaled⟩, rdssp),
       (⟨.legacy, [.mandatory .pF3, .modrm 0xFA], .unscaled⟩, pure (.cet .endbr64)),
       (⟨.legacy, [.mandatory .pF3, .modrm 0xFB], .unscaled⟩, pure (.cet .endbr32)),
       (⟨.legacy, [], .unscaled⟩, nop)] := by
    rw [hrow, hop]; rfl
  unfold fastNop0F1E
  cases rp with
  | rep =>
    dsimp only
    rw [horig]
    have hbody := afterHead_by_cands rexByte p66 lock .rep 1 op (map1_valid_of_ne op (by omega) (by omega) (by omega)) _ hcand rem bs off consumed
    have hpF3 : (mkLegacyOpHead rexByte p66 lock .rep 1 op).mandatory = .pF3 := rfl
    have hmodnone : (mkLegacyOpHead rexByte p66 lock .rep 1 op).modrm = none := rfl
    have h1_pull : allHold [.mandatory .pF3, .register, .digit 1]
        ⟨liftDialect, mkLegacyOpHead rexByte p66 lock .rep 1 op, .unscaled, none, if lock then [.lock] else []⟩ =
        .next fun b => .ret ((modOf b == 3) && (regOf b == 1),
          ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock .rep 1 op with modrm := some b },
           .unscaled, none, if lock then [.lock] else []⟩) := by
      simp only [allHold, When.holds, DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state,
        DecodeM.parse, DecodeM.changeHead, DecodeM.change, Bind.bind, Pure.pure, Parser.byte, Parser.bind,
        hpF3, hmodnone, beq_self_eq_true]
      congr 1; funext b
      cases (modOf b == 3) <;> cases h2 : (regOf b == 1) <;>
        simp only [h2, Parser.bind, Bool.true_and, Bool.false_and]
    unfold fastModrm
    cases rem with
    | zero =>
      rw [hbody]; simp only [firstFit, h1_pull, Bind.bind, Parser.bind]; rfl
    | succ rem1 =>
      dsimp only; split
      · rename_i hlt
        by_cases hrd : ((bs[off] >>> 6) == 3 && ((bs[off] >>> 3) &&& 7) == 1) = true
        · simp only [hrd, ↓reduceIte, ← horig]
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
          rw [hbody]
          simp only [firstFit, h1_pull, Bind.bind, Parser.bind, fastRunParser, hlt, ↓reduceDIte]
          have hrd' : ((modOf bs[off].toBitVec == 3) && (regOf bs[off].toBitVec == 1)) = false := by
            have hconv : ((modOf bs[off].toBitVec == 3) && (regOf bs[off].toBitVec == 1)) =
                ((bs[off] >>> 6) == 3 && ((bs[off] >>> 3) &&& 7) == 1) := by
              cases bs[off] with | ofBitVec bv => revert bv; decide
            rw [hconv]; exact Bool.eq_false_iff.mpr hrd
          simp only [hrd', allHold, When.holds, Head.mandatory, DecodeM.modrm, DecodeM.head, DecodeM.state,
            DecodeM.change, Bind.bind, Pure.pure, Parser.bind,
            show (mkLegacyOpHead rexByte p66 lock .rep 1 op).rep = .rep from rfl, beq_self_eq_true]
          have hfa_iff : (Bits.toNat bs[off].toBitVec == 0xFA) = (bs[off] == 0xFA) := by
            cases bs[off] with | ofBitVec bv => revert bv; decide
          have hfb_iff : (Bits.toNat bs[off].toBitVec == 0xFB) = (bs[off] == 0xFB) := by
            cases bs[off] with | ofBitVec bv => revert bv; decide
          rw [hfa_iff]
          cases hfa : (bs[off] == 0xFA) with
          | true =>
            simp only [↓reduceIte, Parser.bind, parser_bind_assoc]
            cases lock with
            | true =>
              simp only [↓reduceIte]
              exact Eq.symm (by
                simpa only [Pure.pure, Parser.bind, parser_bind_assoc,
                  show (mkLegacyOpHead rexByte p66 true .rep 1 op).rep = .rep from rfl] using
                  fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1)
                    (dkl_pure (.cet .endbr64)
                      ⟨liftDialect, { mkLegacyOpHead rexByte p66 true .rep 1 op with modrm := some bs[off].toBitVec },
                       .unscaled, none, [.lock]⟩ (by simp)))
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Parser.bind]
            rw [hfb_iff]
            cases hfb : (bs[off] == 0xFB) with
            | true =>
              simp only [↓reduceIte, Parser.bind, parser_bind_assoc]
              cases lock with
              | true =>
                simp only [↓reduceIte]
                exact Eq.symm (by
                  simpa only [Pure.pure, Parser.bind, parser_bind_assoc,
                    show (mkLegacyOpHead rexByte p66 true .rep 1 op).rep = .rep from rfl] using
                    fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1)
                      (dkl_pure (.cet .endbr32)
                        ⟨liftDialect, { mkLegacyOpHead rexByte p66 true .rep 1 op with modrm := some bs[off].toBitVec },
                         .unscaled, none, [.lock]⟩ (by simp)))
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, nop, Field.ignoringOperand,
                Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
              cases lock with
              | true =>
                simp only [↓reduceIte]
                have hkl : DKeepsLock (Field.ignoringOperand (Instr.move .nop)) :=
                  dkl_bind dkl_skipOperand fun _ => dkl_pure _
                exact Eq.symm (by
                  simpa only [Field.ignoringOperand, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc,
                    show (mkLegacyOpHead rexByte p66 true .rep 1 op).rep = .rep from rfl] using
                    fastRunParser_keepsLock rem1 _ bs (off + 1) (consumed + 1)
                      (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true .rep 1 op with modrm := some bs[off].toBitVec },
                            .unscaled, none, [.lock]⟩ (by simp)))
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact (fastSkipOperand_state_eq rexByte p66 false .rep 1 op bs[off] rem1 bs (off + 1) (consumed + 1)
                  (fun s' => (allUsed (.move .nop) s').bind fun y => finishDecode (.move .nop, y.2))
                  (fun _ _ c2 => some (.move .nop, c2))
                  (fun addr rem2 _ c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)).symm
      · rename_i hlt; rw [hbody]; simp only [firstFit, h1_pull, Bind.bind, Parser.bind, fastRunParser, hlt, ↓reduceDIte]
  | none =>
    rw [horig, afterHead_by_cands rexByte p66 lock .none 1 op (map1_valid_of_ne op (by omega) (by omega) (by omega)) _ hcand]
    have hnotF3 : ((if p66 = true then MandatoryPrefix.p66 else MandatoryPrefix.np) == MandatoryPrefix.pF3) = false := by cases p66 <;> rfl
    simp only [firstFit, allHold, When.holds, Head.mandatory, DecodeM.head, DecodeM.state,
      DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc,
      show (mkLegacyOpHead rexByte p66 lock .none 1 op).rep = .none from rfl,
      show (mkLegacyOpHead rexByte p66 lock .none 1 op).prefix66 = p66 from rfl,
      show (mkLegacyOpHead rexByte p66 lock .none 1 op).pp = .np from rfl, hnotF3]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : DKeepsLock nop := dkl_bind dkl_skipOperand fun _ => dkl_pure _
      exact Eq.symm (by
        simpa only [nop, Field.ignoringOperand, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
          fastRunParser_keepsLock rem _ bs off consumed
            (hkl ⟨liftDialect, mkLegacyOpHead rexByte p66 true .none 1 op, .unscaled, none, [.lock]⟩ (by simp)))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, nop, Field.ignoringOperand, DecodeM.skipOperand,
        DecodeM.regOrMem, DecodeM.isRegister, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      apply Eq.symm
      apply dm_modrm_none_eq rexByte p66 false .none 1 op [] rem bs off consumed
      intro m rem1 off1 c1
      have hskip := fastSkipOperand_state_eq rexByte p66 false .none 1 op m rem1 bs off1 c1
        (fun s' => (allUsed (.move .nop) s').bind fun y => finishDecode (.move .nop, y.2))
        (fun _ _ c2 => some (.move .nop, c2))
        (fun addr rem2 _ c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
      simpa only [DecodeM.skipOperand, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm,
        DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hskip
  | repne =>
    rw [horig, afterHead_by_cands rexByte p66 lock .repne 1 op (map1_valid_of_ne op (by omega) (by omega) (by omega)) _ hcand]
    simp only [firstFit, allHold, When.holds, Head.mandatory, DecodeM.head, DecodeM.state,
      DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc,
      show (mkLegacyOpHead rexByte p66 lock .repne 1 op).rep = .repne from rfl,
      show (MandatoryPrefix.pF2 == MandatoryPrefix.pF3) = false from rfl]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : DKeepsLock nop := dkl_bind dkl_skipOperand fun _ => dkl_pure _
      exact Eq.symm (by
        simpa only [nop, Field.ignoringOperand, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
          fastRunParser_keepsLock rem _ bs off consumed
            (hkl ⟨liftDialect, mkLegacyOpHead rexByte p66 true .repne 1 op, .unscaled, none, [.lock]⟩ (by simp)))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, nop, Field.ignoringOperand, DecodeM.skipOperand,
        DecodeM.regOrMem, DecodeM.isRegister, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      apply Eq.symm
      apply dm_modrm_none_eq rexByte p66 false .repne 1 op [] rem bs off consumed
      intro m rem1 off1 c1
      have hskip := fastSkipOperand_state_eq rexByte p66 false .repne 1 op m rem1 bs off1 c1
        (fun s' => (allUsed (.move .nop) s').bind fun y => finishDecode (.move .nop, y.2))
        (fun _ _ c2 => some (.move .nop, c2))
        (fun addr rem2 _ c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
      simpa only [DecodeM.skipOperand, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm,
        DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hskip

private theorem fastNop0F1F_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0x1F) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastNop0F1F rem rexByte lock bs off consumed := by
  have hkl : DKeepsLock (Field.ignoringOperand (Instr.move .nop)) := dkl_bind dkl_skipOperand fun _ => dkl_pure _
  rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 1 (by omega) (by omega) (by omega) (by omega)
    (Field.ignoringOperand (Instr.move .nop)) hkl (by rw [hop]; rfl)]
  unfold fastNop0F1F
  cases lock with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Field.ignoringOperand, DecodeM.skipOperand,
      DecodeM.regOrMem, DecodeM.isRegister, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    apply dm_modrm_none_eq rexByte p66 false rp 1 op [] rem bs off consumed
    intro m rem1 off1 c1
    have hskip := fastSkipOperand_state_eq rexByte p66 false rp 1 op m rem1 bs off1 c1
      (fun s' => (allUsed (.move .nop) s').bind fun y => finishDecode (.move .nop, y.2))
      (fun _ _ c2 => some (.move .nop, c2))
      (fun addr rem2 _ c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
    simpa only [DecodeM.skipOperand, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm,
      DecodeM.head, DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hskip

private theorem fastCmovcc_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hrow : op.toNat / 16 = 4) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastCmovcc rem rexByte p66 lock op bs off consumed := by
  have hop : 0x40 ≤ op.toNat ∧ op.toNat < 0x50 := by omega
  let r : DecodeM Instr := do
    return .move (.cmovcc (← Field.cond) (← DecodeM.opSize) (.inPlace (← Field.regGpr)) (← Field.rm))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 1 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 1 op).opcode.toNat []) =
      [(⟨.legacy, [.has .cmov], .unscaled⟩, r)] := by
    rw [candidates_map1_row rexByte p66 lock rp op 4 hrow]
    have hsplit : row0F4x = X86.Decode.ops 0x0F40 16 [.has .cmov] r :: row0F4x.tail := rfl
    have hfit : lineFits 0x0F op.toNat (X86.Decode.ops 0x0F40 16 [.has .cmov] r) = true := by
      dsimp only [X86.Decode.ops, lineFits]
      simp only [Bool.and_eq_true, X86.leb_iff, X86.ltb_iff, beq_iff_eq]
      exact ⟨⟨by omega, by omega⟩, trivial⟩
    change (row0F4x.filter (lineFits 0x0F op.toNat)).flatMap _ = _
    rw [hsplit]
    simp only [List.filter_cons, hfit, ↓reduceIte, List.flatMap_cons,
      flatMap_filter_no_legacy _ _ row0F4x_tail_no_legacy, List.append_nil]
    rfl
  rw [afterHead_by_cands rexByte p66 lock rp 1 op (map1_valid_of_ne op (by omega) (by omega) (by omega)) _ hcand]
  simp only [firstFit, allHold, When.holds, DecodeM.has, DecodeM.dialect, DecodeM.state,
    DecodeM.change, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc, lift_has_cmov]
  unfold fastCmovcc
  cases lock with
  | true =>
    simp only [↓reduceIte]
    have hkl : DKeepsLock r := dkl_bind dkl_cond fun _ => dkl_bind dkl_opSize fun _ =>
      dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
    exact fastRunParser_keepsLock rem _ bs off consumed (hkl _ (by simp))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, r, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_cond_eq op _ rfl]
    simp only [Parser.bind]
    rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
    simp only [Parser.bind]
    rw [regGpr_modrm_pull rexByte p66 false rp 1 op rem bs off consumed]
    unfold fastModrm
    cases rem with
    | zero => rfl
    | succ rem1 =>
      dsimp only; split
      · apply fastRm_state_eq _ rexByte p66 false rp 1 op bs[off] rem1 bs (off + 1) (consumed + 1)
        intro src addr rem2 off2 c2
        rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
      · rfl

private theorem fastSetcc_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hrow : op.toNat / 16 = 9) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastSetcc rem rexByte lock op bs off consumed := by
  have hop : 0x90 ≤ op.toNat ∧ op.toNat < 0xA0 := by omega
  let r : DecodeM Instr := do return .bitOps (.setcc (← Field.cond) (← Field.rm))
  have hkl : DKeepsLock r := dkl_bind dkl_cond fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
  have hcand : ((map0FRow 9).filter (lineFits 0x0F op.toNat)).flatMap (fun l =>
      (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
      [(⟨.legacy, [], .unscaled⟩, r)] := by
    have hsplit : row0F9x = X86.Decode.ops 0x0F90 16 [] r :: row0F9x.tail := rfl
    have hfit : lineFits 0x0F op.toNat (X86.Decode.ops 0x0F90 16 [] r) = true := by
      dsimp only [X86.Decode.ops, lineFits]
      simp only [Bool.and_eq_true, X86.leb_iff, X86.ltb_iff, beq_iff_eq]
      exact ⟨⟨by omega, by omega⟩, trivial⟩
    change (row0F9x.filter (lineFits 0x0F op.toNat)).flatMap _ = _
    rw [hsplit]
    simp only [List.filter_cons, hfit, ↓reduceIte, List.flatMap_cons,
      flatMap_filter_no_legacy _ _ row0F9x_tail_no_legacy, List.append_nil]
    rfl
  rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 9 hrow (by omega) (by omega) (by omega) r hkl hcand]
  unfold fastSetcc
  cases lock with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, r, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_cond_eq op _ rfl]
    simp only [Parser.bind, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
    apply dm_modrm_none_eq rexByte p66 false rp 1 op [] rem bs off consumed
    intro m rem1 off1 c1
    have hrm := fastRm_state_eq .b8 rexByte p66 false rp 1 op m rem1 bs off1 c1
      (fun x => (allUsed (.bitOps (.setcc (fastCond (op &&& 15).toNat) x.1)) x.2).bind fun y =>
        finishDecode (.bitOps (.setcc (fastCond (op &&& 15).toNat) x.1), y.2))
      (fun dst _ _ c2 => some (.bitOps (.setcc (fastCond (op &&& 15).toNat) dst), c2))
      (fun dst addr rem2 _ c2 => by rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
    simpa only [Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrm

private theorem fastBtReg_eq (kind : UInt8) (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : (kind = 0 ∧ op.toNat = 0xA3) ∨ (kind = 1 ∧ op.toNat = 0xAB) ∨
           (kind = 2 ∧ op.toNat = 0xB3) ∨ (kind = 3 ∧ op.toNat = 0xBB))
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastBtReg kind rem rexByte p66 lock bs off consumed := by
  unfold fastBtReg
  rcases hop with ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩
  · -- kind = 0: 0F A3 BT (non-lockable)
    let r : DecodeM Instr := do return .bitOps (.bt (← DecodeM.opSize) (← Field.rm) (← Field.regSource))
    have hkl : DKeepsLock r :=
      dkl_bind dkl_opSize fun _ => dkl_bind dkl_rm fun _ => dkl_bind dkl_regSource fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 10 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    simp only [beq_self_eq_true, ↓reduceIte]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, r, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
      apply dm_modrm_none_eq rexByte p66 false rp 1 op [] rem bs off consumed
      intro m rem1 off1 c1
      have hrm := fastRm_state_eq (fastOpSize rexByte p66).size rexByte p66 false rp 1 op m rem1 bs off1 c1
        (fun x => (Field.regSource x.2).bind fun x1 =>
          (allUsed (.bitOps (.bt (fastOpSize rexByte p66) x.1 x1.1)) x1.2).bind fun y =>
            finishDecode (.bitOps (.bt (fastOpSize rexByte p66) x.1 x1.1), y.2))
        (fun dst _ _ c2 => some (.bitOps (.bt (fastOpSize rexByte p66) dst
          (.reg (fastReg (fastOpSize rexByte p66).size (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)))), c2))
        (fun dst addr rem2 _ c2 => by
          simp only [Field.regSource, Bind.bind, Pure.pure, Parser.bind,
            field_reg_eq _ rexByte p66 false rp 1 op m addr []]
          rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
      simpa only [Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
        DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrm
  · -- kind = 1: 0F AB BTS (lockable)
    let r : DecodeM Instr := do return .bitOps (.bitModify .bts (← DecodeM.opSize) (← Field.rmwDest) (← Field.regSource))
    rw [map1_single_eq rem rexByte p66 lock rp op bs off consumed 10 (by omega) (by omega) (by omega) (by omega) r (by rw [hop]; rfl)]
    simp only [show ((1 : UInt8) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      r, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
    simp only [Parser.bind, Field.rmwDest, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
    apply dm_modrm_none_eq rexByte p66 lock rp 1 op (if lock then [.lock] else []) rem bs off consumed
    intro m rem1 off1 c1
    have hrmw := fastRmwDest_state_eq (fastOpSize rexByte p66).size rexByte p66 lock rp 1 op m rem1 bs off1 c1
      (fun dst => do return .bitOps (.bitModify .bts (fastOpSize rexByte p66) dst (← Field.regSource)))
      (fun dst _ _ c2 => some (.bitOps (.bitModify .bts (fastOpSize rexByte p66) dst
        (.reg (fastReg (fastOpSize rexByte p66).size (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)))), c2))
      (fun _ => dkl_bind dkl_regSource fun _ => dkl_pure _)
      (fun dst addr rem2 _ c2 => by
        simp only [Field.regSource, Bind.bind, Pure.pure, Parser.bind,
          field_reg_eq _ rexByte p66 lock rp 1 op m addr []]
        rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
    simpa only [Field.rmwDest, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrmw
  · -- kind = 2: 0F B3 BTR (lockable)
    let r : DecodeM Instr := do return .bitOps (.bitModify .btr (← DecodeM.opSize) (← Field.rmwDest) (← Field.regSource))
    rw [map1_single_eq rem rexByte p66 lock rp op bs off consumed 11 (by omega) (by omega) (by omega) (by omega) r (by rw [hop]; rfl)]
    simp only [show ((2 : UInt8) == 0) = false from rfl, show ((2 : UInt8) == 1) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, r, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
    simp only [Parser.bind, Field.rmwDest, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
    apply dm_modrm_none_eq rexByte p66 lock rp 1 op (if lock then [.lock] else []) rem bs off consumed
    intro m rem1 off1 c1
    have hrmw := fastRmwDest_state_eq (fastOpSize rexByte p66).size rexByte p66 lock rp 1 op m rem1 bs off1 c1
      (fun dst => do return .bitOps (.bitModify .btr (fastOpSize rexByte p66) dst (← Field.regSource)))
      (fun dst _ _ c2 => some (.bitOps (.bitModify .btr (fastOpSize rexByte p66) dst
        (.reg (fastReg (fastOpSize rexByte p66).size (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)))), c2))
      (fun _ => dkl_bind dkl_regSource fun _ => dkl_pure _)
      (fun dst addr rem2 _ c2 => by
        simp only [Field.regSource, Bind.bind, Pure.pure, Parser.bind,
          field_reg_eq _ rexByte p66 lock rp 1 op m addr []]
        rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
    simpa only [Field.rmwDest, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrmw
  · -- kind = 3: 0F BB BTC (lockable)
    let r : DecodeM Instr := do return .bitOps (.bitModify .btc (← DecodeM.opSize) (← Field.rmwDest) (← Field.regSource))
    rw [map1_single_eq rem rexByte p66 lock rp op bs off consumed 11 (by omega) (by omega) (by omega) (by omega) r (by rw [hop]; rfl)]
    simp only [show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 1) = false from rfl,
      show ((3 : UInt8) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      r, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
    simp only [Parser.bind, Field.rmwDest, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
    apply dm_modrm_none_eq rexByte p66 lock rp 1 op (if lock then [.lock] else []) rem bs off consumed
    intro m rem1 off1 c1
    have hrmw := fastRmwDest_state_eq (fastOpSize rexByte p66).size rexByte p66 lock rp 1 op m rem1 bs off1 c1
      (fun dst => do return .bitOps (.bitModify .btc (fastOpSize rexByte p66) dst (← Field.regSource)))
      (fun dst _ _ c2 => some (.bitOps (.bitModify .btc (fastOpSize rexByte p66) dst
        (.reg (fastReg (fastOpSize rexByte p66).size (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)))), c2))
      (fun _ => dkl_bind dkl_regSource fun _ => dkl_pure _)
      (fun dst addr rem2 _ c2 => by
        simp only [Field.regSource, Bind.bind, Pure.pure, Parser.bind,
          field_reg_eq _ rexByte p66 lock rp 1 op m addr []]
        rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
    simpa only [Field.rmwDest, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrmw

private theorem fastDoubleShift_eq (isRight isImm : Bool) (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : (isRight = false ∧ isImm = true ∧ op.toNat = 0xA4) ∨
           (isRight = false ∧ isImm = false ∧ op.toNat = 0xA5) ∨
           (isRight = true ∧ isImm = true ∧ op.toNat = 0xAC) ∨
           (isRight = true ∧ isImm = false ∧ op.toNat = 0xAD))
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastDoubleShift isRight isImm rem rexByte p66 lock bs off consumed := by
  have hbody : ∀ (dir : Direction) (ii : Bool),
      (if lock then none else
        fastRunParser rem
          (((do
              let sz ← DecodeM.opSize
              let dst ← Field.rm
              let src ← Field.regGpr
              let cnt ← (if ii then (do return ShiftCount.imm (← Field.imm8)) else pure .cl)
              pure (.shift (.doubleShift dir sz (.inPlace dst) src cnt .set)) : DecodeM Instr)
            ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 1 op, .unscaled, none, []⟩).bind fun x =>
              (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
          bs off consumed) =
      if lock then none
      else
        let sz := fastOpSize rexByte p66
        fastModrm rem bs off consumed fun m rem1 off1 c1 =>
          let src := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
          fastRm sz.size rexByte m rem1 bs off1 c1 fun dst rem2 off2 c2 =>
            if ii then
              fastImm8 rem2 bs off2 c2 fun imm _ _ c3 =>
                some (.shift (.doubleShift dir sz (.inPlace dst) src (.imm imm) .set), c3)
            else
              some (.shift (.doubleShift dir sz (.inPlace dst) src .cl .set), c2) := by
    intro dir ii
    cases lock with
    | true => rfl
    | false =>
      cases ii with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
        simp only [Parser.bind, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
        apply dm_modrm_none_eq rexByte p66 false rp 1 op [] rem bs off consumed
        intro m rem1 off1 c1
        have hrm := fastRm_state_eq (fastOpSize rexByte p66).size rexByte p66 false rp 1 op m rem1 bs off1 c1
          (fun x => (Field.regGpr x.2).bind fun x1 =>
            (Field.imm8 x1.2).bind fun x2 =>
              (allUsed (.shift (.doubleShift dir (fastOpSize rexByte p66) (.inPlace x.1) x1.1 (.imm x2.1) .set)) x2.2).bind fun y =>
                finishDecode (.shift (.doubleShift dir (fastOpSize rexByte p66) (.inPlace x.1) x1.1 (.imm x2.1) .set), y.2))
          (fun dst rem2 off2 c2 =>
            fastImm8 rem2 bs off2 c2 fun imm _ _ c3 =>
              some (.shift (.doubleShift dir (fastOpSize rexByte p66) (.inPlace dst)
                (fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)) (.imm imm) .set), c3))
          (fun dst addr rem2 off2 c2 => by
            simp only [field_regGpr_eq rexByte p66 false rp 1 op m addr [], Parser.bind,
              Field.imm8, Field.unsigned, DecodeM.parse, Bind.bind, Pure.pure, parser_bind_assoc]
            apply fastImm8_apply rem2 bs off2 c2
            intro b rem3 _ c3
            rw [zext8_ofBytes64, allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl)
        simpa only [Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
          DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
        simp only [Parser.bind, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
        apply dm_modrm_none_eq rexByte p66 false rp 1 op [] rem bs off consumed
        intro m rem1 off1 c1
        have hrm := fastRm_state_eq (fastOpSize rexByte p66).size rexByte p66 false rp 1 op m rem1 bs off1 c1
          (fun x => (Field.regGpr x.2).bind fun x1 =>
            (allUsed (.shift (.doubleShift dir (fastOpSize rexByte p66) (.inPlace x.1) x1.1 .cl .set)) x1.2).bind fun y =>
              finishDecode (.shift (.doubleShift dir (fastOpSize rexByte p66) (.inPlace x.1) x1.1 .cl .set), y.2))
          (fun dst _ _ c2 =>
            some (.shift (.doubleShift dir (fastOpSize rexByte p66) (.inPlace dst)
              (fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)) .cl .set), c2))
          (fun dst addr rem2 _ c2 => by
            simp only [field_regGpr_eq rexByte p66 false rp 1 op m addr [], Parser.bind]
            rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
        simpa only [Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
          DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrm
  unfold fastDoubleShift
  rcases hop with ⟨rfl, rfl, hop⟩ | ⟨rfl, rfl, hop⟩ | ⟨rfl, rfl, hop⟩ | ⟨rfl, rfl, hop⟩
  · let r : DecodeM Instr := do return .shift (.doubleShift .left (← DecodeM.opSize) (.inPlace (← Field.rm)) (← Field.regGpr) (.imm (← Field.imm8)) .set)
    have hkl : DKeepsLock r :=
      dkl_bind dkl_opSize fun _ => dkl_bind dkl_rm fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_imm8 fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 10 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    simpa only [r, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody .left true
  · let r : DecodeM Instr := do return .shift (.doubleShift .left (← DecodeM.opSize) (.inPlace (← Field.rm)) (← Field.regGpr) .cl .set)
    have hkl : DKeepsLock r :=
      dkl_bind dkl_opSize fun _ => dkl_bind dkl_rm fun _ => dkl_bind dkl_regGpr fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 10 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    simpa only [r, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody .left false
  · let r : DecodeM Instr := do return .shift (.doubleShift .right (← DecodeM.opSize) (.inPlace (← Field.rm)) (← Field.regGpr) (.imm (← Field.imm8)) .set)
    have hkl : DKeepsLock r :=
      dkl_bind dkl_opSize fun _ => dkl_bind dkl_rm fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_imm8 fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 10 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    simpa only [r, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody .right true
  · let r : DecodeM Instr := do return .shift (.doubleShift .right (← DecodeM.opSize) (.inPlace (← Field.rm)) (← Field.regGpr) .cl .set)
    have hkl : DKeepsLock r :=
      dkl_bind dkl_opSize fun _ => dkl_bind dkl_rm fun _ => dkl_bind dkl_regGpr fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 10 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    simpa only [r, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody .right false

private theorem fastImul2_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0xAF) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastImul2 rem rexByte p66 lock bs off consumed := by
  let r : DecodeM Instr := do return .arithmetic (.imul (← DecodeM.opSize) (.inPlace (← Field.regGpr)) (← Field.rm) .set)
  have hkl : DKeepsLock r :=
    dkl_bind dkl_opSize fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
  rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 10 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
  unfold fastImul2
  cases lock with
  | true => rfl
  | false =>
    simp only [r, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
    simp only [Parser.bind]
    rw [regGpr_modrm_pull rexByte p66 false rp 1 op rem bs off consumed]
    unfold fastModrm
    cases rem with
    | zero => rfl
    | succ rem1 =>
      dsimp only; split
      · apply fastRm_state_eq _ rexByte p66 false rp 1 op bs[off] rem1 bs (off + 1) (consumed + 1)
        intro src addr rem2 _ c2
        rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
      · rfl

private theorem fastCmpxchgXadd_eq (isXadd : Bool) (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : (isXadd = false ∧ (op.toNat = 0xB0 ∨ op.toNat = 0xB1)) ∨
           (isXadd = true ∧ (op.toNat = 0xC0 ∨ op.toNat = 0xC1)))
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastCmpxchgXadd isXadd rem rexByte p66 lock op bs off consumed := by
  have hbody : ∀ (mk : ∀ sz, RmwDest sz → Reg sz → Instr),
      fastRunParser rem
        (((do return mk (← DecodeM.opSizeOrByte) (← Field.rmwDest) (← Field.reg) : DecodeM Instr)
          ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 1 op, .unscaled, none, if lock then [.lock] else []⟩).bind fun x =>
            (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off consumed =
      let sz := fastOpSizeOrByte rexByte p66 op
      fastModrm rem bs off consumed fun m rem1 off1 c1 =>
        let r := fastReg sz (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)
        fastRmwDest sz rexByte m lock rem1 bs off1 c1 fun dst _ _ c2 => some (mk sz dst r, c2) := by
    intro mk
    simp only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSizeOrByte_eq rexByte p66 op _ rfl (rexW_eq rexByte).symm rfl rfl rfl]
    simp only [Parser.bind, Field.rmwDest, DecodeM.isRegister, Bind.bind, Pure.pure, parser_bind_assoc]
    apply dm_modrm_none_eq rexByte p66 lock rp 1 op (if lock then [.lock] else []) rem bs off consumed
    intro m rem1 off1 c1
    have hrmw := fastRmwDest_state_eq (fastOpSizeOrByte rexByte p66 op) rexByte p66 lock rp 1 op m rem1 bs off1 c1
      (fun dst => do return mk (fastOpSizeOrByte rexByte p66 op) dst (← Field.reg))
      (fun dst _ _ c2 => some (mk (fastOpSizeOrByte rexByte p66 op) dst
        (fastReg (fastOpSizeOrByte rexByte p66 op) (rexFlag rexByte) (((m >>> 3) &&& 7).toNat + rexR rexByte)), c2))
      (fun _ => dkl_bind dkl_reg fun _ => dkl_pure _)
      (fun dst addr rem2 _ c2 => by
        simp only [Bind.bind, Pure.pure, Parser.bind,
          field_reg_eq _ rexByte p66 lock rp 1 op m addr []]
        rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl)
    simpa only [Field.rmwDest, Field.rm, DecodeM.regOrMem, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hrmw
  unfold fastCmpxchgXadd
  rcases hop with ⟨rfl, hop | hop⟩ | ⟨rfl, hop | hop⟩
  · let r : DecodeM Instr := do return .exchange (.cmpxchg (← DecodeM.opSizeOrByte) (← Field.rmwDest) (← Field.reg))
    rw [map1_single_eq rem rexByte p66 lock rp op bs off consumed 11 (by omega) (by omega) (by omega) (by omega) r (by rw [hop]; rfl)]
    simpa only [r, Bool.false_eq_true, ↓reduceIte] using hbody (fun sz dst r => .exchange (.cmpxchg sz dst r))
  · let r : DecodeM Instr := do return .exchange (.cmpxchg (← DecodeM.opSizeOrByte) (← Field.rmwDest) (← Field.reg))
    rw [map1_single_eq rem rexByte p66 lock rp op bs off consumed 11 (by omega) (by omega) (by omega) (by omega) r (by rw [hop]; rfl)]
    simpa only [r, Bool.false_eq_true, ↓reduceIte] using hbody (fun sz dst r => .exchange (.cmpxchg sz dst r))
  · let r : DecodeM Instr := do return .exchange (.xadd (← DecodeM.opSizeOrByte) (← Field.rmwDest) (← Field.reg))
    rw [map1_single_eq rem rexByte p66 lock rp op bs off consumed 12 (by omega) (by omega) (by omega) (by omega) r (by rw [hop]; rfl)]
    simpa only [r, ↓reduceIte] using hbody (fun sz dst r => .exchange (.xadd sz dst r))
  · let r : DecodeM Instr := do return .exchange (.xadd (← DecodeM.opSizeOrByte) (← Field.rmwDest) (← Field.reg))
    rw [map1_single_eq rem rexByte p66 lock rp op bs off consumed 12 (by omega) (by omega) (by omega) (by omega) r (by rw [hop]; rfl)]
    simpa only [r, ↓reduceIte] using hbody (fun sz dst r => .exchange (.xadd sz dst r))

private theorem fastMovx_eq (isSigned is16 : Bool) (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : (isSigned = false ∧ is16 = false ∧ op.toNat = 0xB6) ∨
           (isSigned = false ∧ is16 = true ∧ op.toNat = 0xB7) ∨
           (isSigned = true ∧ is16 = false ∧ op.toNat = 0xBE) ∨
           (isSigned = true ∧ is16 = true ∧ op.toNat = 0xBF))
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastMovx isSigned is16 rem rexByte p66 lock bs off consumed := by
  have hbody : ∀ (sgn : Sign) (srcSz : Size32Down),
      (if lock then none else
        fastRunParser rem
          (((do return .move (.extend sgn (← DecodeM.opSize) (← Field.regGpr) srcSz (← Field.rm)) : DecodeM Instr)
            ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 1 op, .unscaled, none, []⟩).bind fun x =>
              (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
          bs off consumed) =
      if lock then none
      else
        let sz := fastOpSize rexByte p66
        fastModrm rem bs off consumed fun m rem1 off1 c1 =>
          let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
          fastRm srcSz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
            some (.move (.extend sgn sz dst srcSz src), c2) := by
    intro sgn srcSz
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind]
      rw [regGpr_modrm_pull rexByte p66 false rp 1 op rem bs off consumed]
      unfold fastModrm
      cases rem with
      | zero => rfl
      | succ rem1 =>
        dsimp only; split
        · apply fastRm_state_eq srcSz.size rexByte p66 false rp 1 op bs[off] rem1 bs (off + 1) (consumed + 1)
          intro src addr rem2 _ c2
          rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
        · rfl
  unfold fastMovx
  rcases hop with ⟨rfl, rfl, hop⟩ | ⟨rfl, rfl, hop⟩ | ⟨rfl, rfl, hop⟩ | ⟨rfl, rfl, hop⟩
  · let r : DecodeM Instr := do return .move (.extend .unsigned (← DecodeM.opSize) (← Field.regGpr) .b8 (← Field.rm))
    have hkl : DKeepsLock r := dkl_bind dkl_opSize fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 11 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    exact hbody .unsigned .b8
  · let r : DecodeM Instr := do return .move (.extend .unsigned (← DecodeM.opSize) (← Field.regGpr) .b16 (← Field.rm))
    have hkl : DKeepsLock r := dkl_bind dkl_opSize fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 11 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    exact hbody .unsigned .b16
  · let r : DecodeM Instr := do return .move (.extend .signed (← DecodeM.opSize) (← Field.regGpr) .b8 (← Field.rm))
    have hkl : DKeepsLock r := dkl_bind dkl_opSize fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 11 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    exact hbody .signed .b8
  · let r : DecodeM Instr := do return .move (.extend .signed (← DecodeM.opSize) (← Field.regGpr) .b16 (← Field.rm))
    have hkl : DKeepsLock r := dkl_bind dkl_opSize fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
    rw [map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 11 (by omega) (by omega) (by omega) (by omega) r hkl (by rw [hop]; rfl)]
    exact hbody .signed .b16

private theorem fastBtImm_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : op.toNat = 0xBA) (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastBtImm rem rexByte p66 lock bs off consumed := by
  have hrow := candidates_map1_row rexByte p66 lock rp op 11 (by omega)
  let r4 : DecodeM Instr := do return .bitOps (.bt (← DecodeM.opSize) (← Field.rm) (← bitIndex))
  let r5 : DecodeM Instr := do return .bitOps (.bitModify .bts (← DecodeM.opSize) (← Field.rmwDest) (← bitIndex))
  let r6 : DecodeM Instr := do return .bitOps (.bitModify .btr (← DecodeM.opSize) (← Field.rmwDest) (← bitIndex))
  let r7 : DecodeM Instr := do return .bitOps (.bitModify .btc (← DecodeM.opSize) (← Field.rmwDest) (← bitIndex))
  have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 1 op)
      (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 1 op).opcode.toNat []) =
      [(⟨.legacy, [.digit 4], .unscaled⟩, r4),
       (⟨.legacy, [.digit 5], .unscaled⟩, r5),
       (⟨.legacy, [.digit 6], .unscaled⟩, r6),
       (⟨.legacy, [.digit 7], .unscaled⟩, r7)] := by
    rw [hrow, hop]; rfl
  rw [afterHead_by_cands rexByte p66 lock rp 1 op (map1_valid_of_ne op (by omega) (by omega) (by omega)) _ hcand]
  rw [firstFit_digit_modrm_pull rexByte p66 lock rp 1 op]
  simp only [Parser.bind]
  unfold fastBtImm
  apply fastRunParser_next_eq_fastModrm
  intro m rem1 off1 c1
  have hdlt : ((m >>> 3) &&& 7).toNat < 8 := by
    cases m with | ofBitVec bv => revert bv; decide
  have hmodb : ∀ (bop : BtOp),
      fastRunParser rem1
        (((do return .bitOps (.bitModify bop (← DecodeM.opSize) (← Field.rmwDest) (← bitIndex)) : DecodeM Instr)
          ⟨liftDialect, { mkLegacyOpHead rexByte p66 lock rp 1 op with modrm := some m.toBitVec },
           .unscaled, none, if lock then [.lock] else []⟩).bind fun x =>
          (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off1 c1 =
      let sz := fastOpSize rexByte p66
      fastRmwDest sz.size rexByte m lock rem1 bs off1 c1 fun dst rem2 off2 c2 =>
        fastImm8 rem2 bs off2 c2 fun imm _ _ c3 =>
          some (.bitOps (.bitModify bop sz dst (.imm (Bits.zext sz.size.bits imm))), c3) := fun bop => by
    simp only [Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
    rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
    simp only [Parser.bind]
    exact fastRmwDest_state_eq (fastOpSize rexByte p66).size rexByte p66 lock rp 1 op m rem1 bs off1 c1
      (fun dst => do return .bitOps (.bitModify bop (fastOpSize rexByte p66) dst (← bitIndex)))
      (fun dst rem2 off2 c2 => fastImm8 rem2 bs off2 c2 fun imm _ _ c3 =>
        some (.bitOps (.bitModify bop (fastOpSize rexByte p66) dst (.imm (Bits.zext (fastOpSize rexByte p66).size.bits imm))), c3))
      (fun _ => dkl_bind dkl_bitIndex fun _ => dkl_pure _)
      (fun dst addr rem2 off2 c2 => by
        simp only [bitIndex, Field.immSource, Field.imm8, Field.unsigned, DecodeM.parse,
          Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        apply fastImm8_apply rem2 bs off2 c2
        intro b rem3 _ c3
        rw [zext8_ofBytes64, allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl)
  rcases (show ((m >>> 3) &&& 7).toNat = 0 ∨ ((m >>> 3) &&& 7).toNat = 1 ∨
               ((m >>> 3) &&& 7).toNat = 2 ∨ ((m >>> 3) &&& 7).toNat = 3 ∨
               ((m >>> 3) &&& 7).toNat = 4 ∨ ((m >>> 3) &&& 7).toNat = 5 ∨
               ((m >>> 3) &&& 7).toNat = 6 ∨ ((m >>> 3) &&& 7).toNat = 7 by omega) with
    hd | hd | hd | hd | hd | hd | hd | hd
  · simp only [firstFit, allHold_digit_some, hd, Nat.reduceBEq, DecodeM.invalid, DecodeM.parse,
      Bind.bind, Pure.pure, Parser.bind, show (0 : Nat) < 4 by omega, ↓reduceIte]
    cases rem1 <;> rfl
  · simp only [firstFit, allHold_digit_some, hd, Nat.reduceBEq, DecodeM.invalid, DecodeM.parse,
      Bind.bind, Pure.pure, Parser.bind, show (1 : Nat) < 4 by omega, ↓reduceIte]
    cases rem1 <;> rfl
  · simp only [firstFit, allHold_digit_some, hd, Nat.reduceBEq, DecodeM.invalid, DecodeM.parse,
      Bind.bind, Pure.pure, Parser.bind, show (2 : Nat) < 4 by omega, ↓reduceIte]
    cases rem1 <;> rfl
  · simp only [firstFit, allHold_digit_some, hd, Nat.reduceBEq, DecodeM.invalid, DecodeM.parse,
      Bind.bind, Pure.pure, Parser.bind, show (3 : Nat) < 4 by omega, ↓reduceIte]
    cases rem1 <;> rfl
  · simp only [firstFit, allHold_digit_some, hd, Nat.reduceBEq, DecodeM.change, Bind.bind, Pure.pure,
      Parser.bind, parser_bind_assoc, show ¬((4 : Nat) < 4) by omega, ↓reduceIte]
    cases lock with
    | true =>
      simp only [↓reduceIte]
      have hkl : DKeepsLock r4 := dkl_bind dkl_opSize fun _ => dkl_bind dkl_rm fun _ => dkl_bind dkl_bitIndex fun _ => dkl_pure _
      simpa only [r4, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using
        fastRunParser_keepsLock rem1 _ bs off1 c1
          (hkl ⟨liftDialect, { mkLegacyOpHead rexByte p66 true rp 1 op with modrm := some m.toBitVec },
                .unscaled, none, [.lock]⟩ (by simp))
    | false =>
      simp only [r4, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
      simp only [Parser.bind]
      apply fastRm_state_eq _ rexByte p66 false rp 1 op m rem1 bs off1 c1
      intro dst addr rem2 off2 c2
      simp only [bitIndex, Field.immSource, Field.imm8, Field.unsigned, DecodeM.parse,
        Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      apply fastImm8_apply rem2 bs off2 c2
      intro b rem3 _ c3
      rw [zext8_ofBytes64, allUsed_finish_nil _ _ rfl addr]; cases rem3 <;> rfl
  · simp only [firstFit, allHold_digit_some, hd, Nat.reduceBEq, Bool.false_eq_true, DecodeM.change,
      Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc, show ¬((5 : Nat) < 4) by omega, ↓reduceIte]
    simpa only [r5, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hmodb .bts
  · simp only [firstFit, allHold_digit_some, hd, Nat.reduceBEq, Bool.false_eq_true, DecodeM.change,
      Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc, show ¬((6 : Nat) < 4) by omega, ↓reduceIte]
    simpa only [r6, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hmodb .btr
  · simp only [firstFit, allHold_digit_some, hd, Nat.reduceBEq, Bool.false_eq_true, DecodeM.change,
      Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc, show ¬((7 : Nat) < 4) by omega, ↓reduceIte]
    simpa only [r7, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hmodb .btc

private theorem fastBitScan_eq (isHigh : Bool) (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (hop : (isHigh = false ∧ op.toNat = 0xBC) ∨ (isHigh = true ∧ op.toNat = 0xBD))
    (bs : ByteArray) (off consumed : Nat) :
    fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed =
      fastBitScan isHigh rem rexByte p66 lock rp bs off consumed := by
  have hbody : ∀ (h : Half) (isCount : Bool),
      fastRunParser rem
        (((if isCount then
             (do return .bitOps (.countZeros h (← DecodeM.opSize) (← Field.regGpr) (← Field.rm) .set) : DecodeM Instr)
           else
             (do return .bitOps (.scan h (← DecodeM.opSize) (← Field.regGpr) (← Field.rm)) : DecodeM Instr))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 lock rp 1 op, .unscaled, none, if lock then [.lock] else []⟩).bind fun x =>
            (allUsed x.1 x.2).bind fun y => finishDecode (x.1, y.2))
        bs off consumed =
      if lock then none
      else
        let sz := fastOpSize rexByte p66
        fastModrm rem bs off consumed fun m rem1 off1 c1 =>
          let dst := fastGpr (((m >>> 3) &&& 7).toNat + rexR rexByte)
          fastRm sz.size rexByte m rem1 bs off1 c1 fun src _ _ c2 =>
            if isCount then some (.bitOps (.countZeros h sz dst src .set), c2)
            else some (.bitOps (.scan h sz dst src), c2) := by
    intro h isCount
    cases isCount with
    | true =>
      simp only [↓reduceIte]
      cases lock with
      | true =>
        simp only [↓reduceIte]
        have hkl : DKeepsLock (do return .bitOps (.countZeros h (← DecodeM.opSize) (← Field.regGpr) (← Field.rm) .set) : DecodeM Instr) :=
          dkl_bind dkl_opSize fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
        exact fastRunParser_keepsLock rem _ bs off consumed (hkl _ (by simp))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
        simp only [Parser.bind]
        rw [regGpr_modrm_pull rexByte p66 false rp 1 op rem bs off consumed]
        unfold fastModrm
        cases rem with
        | zero => rfl
        | succ rem1 =>
          dsimp only; split
          · apply fastRm_state_eq _ rexByte p66 false rp 1 op bs[off] rem1 bs (off + 1) (consumed + 1)
            intro src addr rem2 _ c2
            rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
          · rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases lock with
      | true =>
        simp only [↓reduceIte]
        have hkl : DKeepsLock (do return .bitOps (.scan h (← DecodeM.opSize) (← Field.regGpr) (← Field.rm)) : DecodeM Instr) :=
          dkl_bind dkl_opSize fun _ => dkl_bind dkl_regGpr fun _ => dkl_bind dkl_rm fun _ => dkl_pure _
        exact fastRunParser_keepsLock rem _ bs off consumed (hkl _ (by simp))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
        simp only [Parser.bind]
        rw [regGpr_modrm_pull rexByte p66 false rp 1 op rem bs off consumed]
        unfold fastModrm
        cases rem with
        | zero => rfl
        | succ rem1 =>
          dsimp only; split
          · apply fastRm_state_eq _ rexByte p66 false rp 1 op bs[off] rem1 bs (off + 1) (consumed + 1)
            intro src addr rem2 _ c2
            rw [allUsed_finish_nil _ _ rfl addr]; cases rem2 <;> rfl
          · rfl
  have hmand_eq : ((mkLegacyOpHead rexByte p66 lock rp 1 op).mandatory == .pF3) = (rp == .rep) := by
    cases rp with
    | rep => rfl
    | repne => rfl
    | none => cases p66 <;> rfl
  unfold fastBitScan
  rcases hop with ⟨rfl, hop⟩ | ⟨rfl, hop⟩
  · have hrow := candidates_map1_row rexByte p66 lock rp op 11 (by omega)
    have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 1 op)
        (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 1 op).opcode.toNat []) =
        [(⟨.legacy, [.mandatory .pF3, .has .bmi1], .unscaled⟩,
          do return .bitOps (.countZeros .low (← DecodeM.opSize) (← Field.regGpr) (← Field.rm) .set)),
         (⟨.legacy, [], .unscaled⟩,
          do return .bitOps (.scan .low (← DecodeM.opSize) (← Field.regGpr) (← Field.rm)))] := by
      rw [hrow, hop]; rfl
    rw [afterHead_by_cands rexByte p66 lock rp 1 op (map1_valid_of_ne op (by omega) (by omega) (by omega)) _ hcand]
    simp only [firstFit, allHold, When.holds, DecodeM.has, DecodeM.dialect, DecodeM.head, DecodeM.state,
      DecodeM.change, Bind.bind, Pure.pure, Parser.bind, hmand_eq, Bool.false_eq_true, ↓reduceIte]
    cases hrp : (rp == .rep) with
    | true =>
      simpa only [hrp, lift_has_bmi1, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody .low true
    | false =>
      simpa only [hrp, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody .low false
  · have hrow := candidates_map1_row rexByte p66 lock rp op 11 (by omega)
    have hcand : candidates (mkLegacyOpHead rexByte p66 lock rp 1 op)
        (linesByByte.getD (mkLegacyOpHead rexByte p66 lock rp 1 op).opcode.toNat []) =
        [(⟨.legacy, [.mandatory .pF3, .has .lzcnt], .unscaled⟩,
          do return .bitOps (.countZeros .high (← DecodeM.opSize) (← Field.regGpr) (← Field.rm) .set)),
         (⟨.legacy, [], .unscaled⟩,
          do return .bitOps (.scan .high (← DecodeM.opSize) (← Field.regGpr) (← Field.rm)))] := by
      rw [hrow, hop]; rfl
    rw [afterHead_by_cands rexByte p66 lock rp 1 op (map1_valid_of_ne op (by omega) (by omega) (by omega)) _ hcand]
    simp only [firstFit, allHold, When.holds, DecodeM.has, DecodeM.dialect, DecodeM.head, DecodeM.state,
      DecodeM.change, Bind.bind, Pure.pure, Parser.bind, hmand_eq, ↓reduceIte]
    cases hrp : (rp == .rep) with
    | true =>
      simpa only [hrp, lift_has_lzcnt, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody .high true
    | false =>
      simpa only [hrp, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc] using hbody .high false

private theorem fastScalarMap1_row1_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 1)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed) :
    fastScalarMap1_row1 rem rexByte lock rp op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap1_row1
  split
  · rename_i hE; exact fastNop0F1E_eq rem rexByte p66 lock rp op (by omega) bs origPos off consumed horig
  · rename_i hF; rw [horig]; exact (fastNop0F1F_eq rem rexByte p66 lock rp op (by omega) bs off consumed).symm
  · rfl

private theorem fastScalarMap1_rowA_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 10)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed) :
    fastScalarMap1_rowA rem rexByte p66 lock op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap1_rowA
  split
  · rename_i h3; rw [horig]; exact (fastBtReg_eq 0 rem rexByte p66 lock rp op (Or.inl ⟨rfl, by omega⟩) bs off consumed).symm
  · rename_i h4; rw [horig]; exact (fastDoubleShift_eq false true rem rexByte p66 lock rp op (Or.inl ⟨rfl, rfl, by omega⟩) bs off consumed).symm
  · rename_i h5; rw [horig]; exact (fastDoubleShift_eq false false rem rexByte p66 lock rp op (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)) bs off consumed).symm
  · rename_i hB; rw [horig]; exact (fastBtReg_eq 1 rem rexByte p66 lock rp op (Or.inr (Or.inl ⟨rfl, by omega⟩)) bs off consumed).symm
  · rename_i hC; rw [horig]; exact (fastDoubleShift_eq true true rem rexByte p66 lock rp op (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))) bs off consumed).symm
  · rename_i hD; rw [horig]; exact (fastDoubleShift_eq true false rem rexByte p66 lock rp op (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))) bs off consumed).symm
  · rename_i hF; rw [horig]; exact (fastImul2_eq rem rexByte p66 lock rp op (by omega) bs off consumed).symm
  · rfl

private theorem fastScalarMap1_rowB_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 11)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed) :
    fastScalarMap1_rowB rem rexByte p66 lock rp op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap1_rowB
  split
  · rename_i h0; rw [horig]; exact (fastCmpxchgXadd_eq false rem rexByte p66 lock rp op (Or.inl ⟨rfl, Or.inl (by omega)⟩) bs off consumed).symm
  · rename_i h1; rw [horig]; exact (fastCmpxchgXadd_eq false rem rexByte p66 lock rp op (Or.inl ⟨rfl, Or.inr (by omega)⟩) bs off consumed).symm
  · rename_i h3; rw [horig]; exact (fastBtReg_eq 2 rem rexByte p66 lock rp op (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))) bs off consumed).symm
  · rename_i h6; rw [horig]; exact (fastMovx_eq false false rem rexByte p66 lock rp op (Or.inl ⟨rfl, rfl, by omega⟩) bs off consumed).symm
  · rename_i h7; rw [horig]; exact (fastMovx_eq false true rem rexByte p66 lock rp op (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)) bs off consumed).symm
  · rename_i hA; rw [horig]; exact (fastBtImm_eq rem rexByte p66 lock rp op (by omega) bs off consumed).symm
  · rename_i hB; rw [horig]; exact (fastBtReg_eq 3 rem rexByte p66 lock rp op (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))) bs off consumed).symm
  · rename_i hC; rw [horig]; exact (fastBitScan_eq false rem rexByte p66 lock rp op (Or.inl ⟨rfl, by omega⟩) bs off consumed).symm
  · rename_i hD; rw [horig]; exact (fastBitScan_eq true rem rexByte p66 lock rp op (Or.inr ⟨rfl, by omega⟩) bs off consumed).symm
  · rename_i hE; rw [horig]; exact (fastMovx_eq true false rem rexByte p66 lock rp op (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))) bs off consumed).symm
  · rename_i hF; rw [horig]; exact (fastMovx_eq true true rem rexByte p66 lock rp op (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))) bs off consumed).symm
  · rfl

private theorem fastScalarMap1_rowC_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat) (hrow : op.toNat / 16 = 12)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed) :
    fastScalarMap1_rowC rem rexByte p66 lock op bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  have hlo : (op &&& 15).toNat = op.toNat % 16 := u8_lo4_mod op
  unfold fastScalarMap1_rowC; dsimp only
  split
  · rename_i hlt2
    rw [horig]
    exact (fastCmpxchgXadd_eq true rem rexByte p66 lock rp op (Or.inr ⟨rfl, by omega⟩) bs off consumed).symm
  · rename_i hge2
    split
    · rename_i hge8
      have hop : 0xC8 ≤ op.toNat ∧ op.toNat < 0xD0 := by omega
      let r : DecodeM Instr := do return .move (.bswap (← DecodeM.opSize) (← Field.opcodeGpr))
      have hkl : DKeepsLock r := dkl_bind dkl_opSize fun _ => dkl_bind dkl_opcodeGpr fun _ => dkl_pure _
      have hcand : ((map0FRow 12).filter (lineFits 0x0F op.toNat)).flatMap (fun l =>
          (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
          [(⟨.legacy, [], .unscaled⟩, r)] := by
        have hsplit : row0FCx = row0FCx.take (row0FCx.length - 1) ++ [X86.Decode.ops 0x0FC8 8 [] r] := rfl
        have hinit_nil : (row0FCx.take (row0FCx.length - 1)).filter (lineFits 0x0F op.toNat) = [] := by
          apply list_filter_of_all_disjoint _ (fun l => decide (l.first % 256 + l.count ≤ 0xC8)) _ row0FCx_init_lt_C8
          intro l hlt
          simp only [decide_eq_true_eq] at hlt
          simp only [lineFits, Bool.and_eq_false_iff, X86.Compare.le, X86.Compare.lt, decide_eq_false_iff_not]
          left; right; omega
        have hfit : lineFits 0x0F op.toNat (X86.Decode.ops 0x0FC8 8 [] r) = true := by
          dsimp only [X86.Decode.ops, lineFits]
          simp only [Bool.and_eq_true, X86.leb_iff, X86.ltb_iff, beq_iff_eq]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
        change (row0FCx.filter (lineFits 0x0F op.toNat)).flatMap _ = _
        rw [hsplit, List.filter_append, hinit_nil, List.nil_append, List.filter_cons, List.filter_nil, hfit]
        rfl
      rw [horig, map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 12 hrow (by omega) (by omega) (by omega) r hkl hcand]
      cases lock with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, r, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
        rw [dm_opSize_eq rexByte p66 _ rfl (rexW_eq rexByte).symm rfl]
        simp only [Parser.bind, field_opcodeGpr_eq rexByte p66 false rp 1 op]
        rw [allUsed_finish_nil _ _ rfl none]; cases rem <;> rfl
    · rfl

theorem fastScalarMap1_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (op : UInt8)
    (bs : ByteArray) (origPos off consumed : Nat)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 op)) bs off consumed) :
    fastScalarMap1 rem rexByte p66 lock rp op bs origPos off consumed =
      fastDecodeAtFallback bs origPos := by
  have hhi : (op >>> 4).toNat = op.toNat / 16 := u8_hi4_eq op
  unfold fastScalarMap1
  split
  · rename_i h1; exact fastScalarMap1_row1_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i h4; rw [horig]; exact (fastCmovcc_eq rem rexByte p66 lock rp op (by omega) bs off consumed).symm
  · rename_i h8
    have hrow : op.toNat / 16 = 8 := by omega
    have hop : 0x80 ≤ op.toNat ∧ op.toNat < 0x90 := by omega
    let r : DecodeM Instr := do
      let sz ← DecodeM.branchOpSize
      return .branch (.jcc (← Field.cond) sz (← Field.signedFor sz.size))
    have hkl : DKeepsLock r := dkl_bind dkl_branchOpSize fun _ =>
      dkl_bind dkl_cond fun _ => dkl_bind (dkl_signedFor _) fun _ => dkl_pure _
    have hcand : ((map0FRow 8).filter (lineFits 0x0F op.toNat)).flatMap (fun l =>
        (l.variants.filter (·.encoding == .legacy)).map fun v => (v, l.read)) =
        [(⟨.legacy, [], .unscaled⟩, r)] := by
      have hsplit : row0F8x = [X86.Decode.ops 0x0F80 16 [] r] := rfl
      have hfit : lineFits 0x0F op.toNat (X86.Decode.ops 0x0F80 16 [] r) = true := by
        dsimp only [X86.Decode.ops, lineFits]
        simp only [Bool.and_eq_true, X86.leb_iff, X86.ltb_iff, beq_iff_eq]
        exact ⟨⟨by omega, by omega⟩, trivial⟩
      change (row0F8x.filter (lineFits 0x0F op.toNat)).flatMap _ = _
      rw [hsplit, List.filter_cons, List.filter_nil, hfit]; rfl
    rw [horig, map1_single_nl_eq rem rexByte p66 lock rp op bs off consumed 8 hrow (by omega) (by omega) (by omega) r hkl hcand]
    cases lock with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, r, Bind.bind, Pure.pure, Parser.bind, parser_bind_assoc]
      rw [dm_branchOpSize_eq _ rfl]
      simp only [Parser.bind]
      rw [dm_cond_eq op _ rfl]
      simp only [Parser.bind, Field.signedFor, DecodeM.parse, parser_bind_assoc,
        show min Size16Up.b64.size.bits 32 = 32 from rfl]
      rw [fastSigned32_eq rem bs off consumed (fun disp =>
        (allUsed (.branch (.jcc (fastCond (op &&& 15).toNat) .b64 disp))
          ⟨liftDialect, mkLegacyOpHead rexByte p66 false rp 1 op, .unscaled, none, []⟩).bind fun y =>
            finishDecode (.branch (.jcc (fastCond (op &&& 15).toNat) .b64 disp), y.2))]
      unfold fastSigned32
      rcases rem with _ | _ | _ | _ | rem1
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only; split
        · rw [allUsed_finish_nil _ _ rfl none]; cases rem1 <;> rfl
        · rfl
  · rename_i h9; rw [horig]; exact (fastSetcc_eq rem rexByte p66 lock rp op (by omega) bs off consumed).symm
  · rename_i hA; exact fastScalarMap1_rowA_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i hB; exact fastScalarMap1_rowB_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rename_i hC; exact fastScalarMap1_rowC_eq rem rexByte p66 lock rp op bs origPos off consumed (by omega) horig
  · rfl

/-! ## Section 6: 256-Byte Lead Table, Unboxed Prefix Loop & Top-Level `fastDecodeAt` -/

private def scalarLeadByte (n : Nat) : UInt8 :=
  if 0x40 ≤ n && n < 0x50 then 1       -- REX
  else if n == 0x0F then 2             -- 0F escape
  else if n == 0x66 then 3             -- 66 operand-size
  else if n == 0xF0 then 4             -- F0 LOCK
  else if n == 0xF3 then 5             -- F3 REP
  else if n == 0xF2 then 6             -- F2 REPNE
  else if n == 0x26 || n == 0x2E || n == 0x36 then 7  -- ES/CS/SS (clear REX in 64-bit)
  else if n == 0x67 || n == 0x64 || n == 0x65 || n == 0x3E || n == 0xC4 || n == 0xC5 || n == 0x62 then 8 -- cold
  else 0                               -- Map-0 legacy opcode

/-- Precomputed 256-byte lead-byte classifier table (hoisted once at module init). -/
def scalarLeadTable : ByteArray :=
  ByteArray.mk ((Array.range 256).map scalarLeadByte)

private theorem scalarLeadTable_size : scalarLeadTable.size = 256 := by
  simp [scalarLeadTable, ByteArray.size]

private theorem scalarLead_uget_eq (c : UInt8) :
    scalarLeadTable.uget c.toUSize (by rw [scalarLeadTable_size, UInt8.toNat_toUSize]; exact c.toBitVec.isLt) =
      scalarLeadByte c.toNat := by
  simp [ByteArray.uget, scalarLeadTable]

private theorem withPrefix_lift_spec (rexByte : UInt8) (p66 lock : Bool) (rp : Rep) (c : UInt8) :
    match (scalarLeadByte c.toNat).toNat with
    | 0 => (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect c.toBitVec = none ∧
           (mkLegacyHead rexByte p66 lock rp).opcodeFrom liftDialect c.toBitVec =
             .ret (mkLegacyOpHead rexByte p66 lock rp 0 c)
    | 1 => (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect c.toBitVec =
             some (mkLegacyHead c p66 lock rp)
    | 2 => (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect c.toBitVec = none ∧
           (mkLegacyHead rexByte p66 lock rp).opcodeFrom liftDialect c.toBitVec =
             (mkLegacyHead rexByte p66 lock rp).escape
    | 3 => (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect c.toBitVec =
             some (mkLegacyHead 0 true lock rp)
    | 4 => (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect c.toBitVec =
             some (mkLegacyHead 0 p66 true rp)
    | 5 => (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect c.toBitVec =
             some (mkLegacyHead 0 p66 lock .rep)
    | 6 => (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect c.toBitVec =
             some (mkLegacyHead 0 p66 lock .repne)
    | 7 => (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect c.toBitVec =
             some (mkLegacyHead 0 p66 lock rp)
    | _ => True := by
  have h1 : ∀ (c : UInt8), (scalarLeadByte c.toNat).toNat = 1 → (Bits.field c.toBitVec 4 4 == 4) = true := by
    intro ⟨bv⟩; revert bv; decide
  have h2 : ∀ (c : UInt8), (scalarLeadByte c.toNat).toNat = 2 → c.toBitVec = 0x0F#8 := by
    intro ⟨bv⟩; revert bv; decide
  have h3 : ∀ (c : UInt8), (scalarLeadByte c.toNat).toNat = 3 → c.toBitVec = 0x66#8 := by
    intro ⟨bv⟩; revert bv; decide
  have h4 : ∀ (c : UInt8), (scalarLeadByte c.toNat).toNat = 4 → c.toBitVec = 0xF0#8 := by
    intro ⟨bv⟩; revert bv; decide
  have h5 : ∀ (c : UInt8), (scalarLeadByte c.toNat).toNat = 5 → c.toBitVec = 0xF3#8 := by
    intro ⟨bv⟩; revert bv; decide
  have h6 : ∀ (c : UInt8), (scalarLeadByte c.toNat).toNat = 6 → c.toBitVec = 0xF2#8 := by
    intro ⟨bv⟩; revert bv; decide
  have h7 : ∀ (c : UInt8), (scalarLeadByte c.toNat).toNat = 7 →
      c.toBitVec = 0x26#8 ∨ c.toBitVec = 0x2E#8 ∨ c.toBitVec = 0x36#8 := by
    intro ⟨bv⟩; revert bv; decide
  have h0_pre : ∀ (c : UInt8), (scalarLeadByte c.toNat).toNat = 0 →
      (Bits.field c.toBitVec 4 4 == 4) = false ∧
      (c.toBitVec == 0xF0#8) = false ∧ (c.toBitVec == 0xF2#8) = false ∧ (c.toBitVec == 0xF3#8) = false ∧
      (c.toBitVec == 0x66#8) = false ∧ (c.toBitVec == 0x67#8) = false ∧ (c.toBitVec == 0x64#8) = false ∧
      (c.toBitVec == 0x65#8) = false ∧ (c.toBitVec == 0x26#8) = false ∧ (c.toBitVec == 0x2E#8) = false ∧
      (c.toBitVec == 0x36#8) = false ∧ (c.toBitVec == 0x3E#8) = false ∧
      (c.toBitVec == 0xC4#8) = false ∧ (c.toBitVec == 0xC5#8) = false ∧ (c.toBitVec == 0x62#8) = false ∧
      (c.toBitVec == 0x0F#8) = false := by
    intro ⟨bv⟩; revert bv; decide
  have hwithRex : ∀ (x : UInt8), (mkLegacyHead rexByte p66 lock rp).withRex x.toBitVec = mkLegacyHead x p66 lock rp :=
    fun _ => rfl
  split
  · rename_i h0
    obtain ⟨h4f, hF0, hF2, hF3, h66, h67, h64, h65, h26, h2E, h36, h3E, hC4, hC5, h62, h0F⟩ := h0_pre c h0
    constructor
    · simp only [Head.withPrefix, show liftDialect.is64Bit = true from rfl, h4f, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, List.lookup, hF0, hF2, hF3, h66, h67, h64, h65,
        h26, h2E, h36, h3E]
    · simp only [Head.opcodeFrom, show liftDialect.apx = false from rfl, Bool.and_false,
        hC4, hC5, h62, h0F, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Pure.pure]
      rfl
  · rename_i h1'
    simp only [Head.withPrefix, show liftDialect.is64Bit = true from rfl, h1 c h1', Bool.and_true, ↓reduceIte, hwithRex]
  · rename_i h2'
    have hc := h2 c h2'
    rw [hc]
    constructor <;> rfl
  · rename_i h3'
    rw [h3 c h3']; rfl
  · rename_i h4'
    rw [h4 c h4']; rfl
  · rename_i h5'
    rw [h5 c h5']; rfl
  · rename_i h6'
    rw [h6 c h6']; rfl
  · rename_i h7'
    rcases h7 c h7' with hc | hc | hc <;> (rw [hc]; rfl)
  · trivial

/-- Zero-allocation unboxed tail-recursive prefix loop + direct scalar map-0/map-1 dispatch. -/
def fastScalarLoop : (rem : Nat) → UInt8 → Bool → Bool → Rep → ByteArray → Nat → Nat → Nat → Option (Instr × Nat)
  | 0, _, _, _, _, _, _, _, _ => none
  | rem' + 1, rexByte, p66, lock, rp, bs, origPos, off, consumed =>
    if h : off < bs.size then
      let c := bs[off]
      match (scalarLeadTable.uget c.toUSize (by rw [scalarLeadTable_size, UInt8.toNat_toUSize]; exact c.toBitVec.isLt)).toNat with
      | 0 => fastScalarMap0 rem' rexByte p66 lock rp c bs origPos (off + 1) (consumed + 1)
      | 1 => fastScalarLoop rem' c p66 lock rp bs origPos (off + 1) (consumed + 1)
      | 2 =>
        match rem' with
        | 0 => none
        | rem'' + 1 =>
          if h2 : off + 1 < bs.size then
            let op := bs[off + 1]
            if op == 0x38 || op == 0x3A then fastDecodeAtFallback bs origPos
            else fastScalarMap1 rem'' rexByte p66 lock rp op bs origPos (off + 2) (consumed + 2)
          else none
      | 3 => fastScalarLoop rem' 0 true lock rp bs origPos (off + 1) (consumed + 1)
      | 4 => fastScalarLoop rem' 0 p66 true rp bs origPos (off + 1) (consumed + 1)
      | 5 => fastScalarLoop rem' 0 p66 lock .rep bs origPos (off + 1) (consumed + 1)
      | 6 => fastScalarLoop rem' 0 p66 lock .repne bs origPos (off + 1) (consumed + 1)
      | 7 => fastScalarLoop rem' 0 p66 lock rp bs origPos (off + 1) (consumed + 1)
      | _ => fastDecodeAtFallback bs origPos
    else none

private theorem fastScalarLoop_eq (rem : Nat) (rexByte : UInt8) (p66 lock : Bool) (rp : Rep)
    (bs : ByteArray) (origPos off consumed : Nat)
    (horig : fastDecodeAtFallback bs origPos =
      fastRunParser rem ((Head.parse liftDialect rem (mkLegacyHead rexByte p66 lock rp)).bind (afterHead liftDialect)) bs off consumed) :
    fastScalarLoop rem rexByte p66 lock rp bs origPos off consumed = fastDecodeAtFallback bs origPos := by
  induction rem generalizing rexByte p66 lock rp off consumed with
  | zero =>
    rw [horig]; rfl
  | succ rem' ih =>
    unfold fastScalarLoop
    split
    · rename_i hlt
      have hstep : fastRunParser (rem' + 1)
            ((Head.parse liftDialect (rem' + 1) (mkLegacyHead rexByte p66 lock rp)).bind (afterHead liftDialect)) bs off consumed =
          fastRunParser rem'
            ((match (mkLegacyHead rexByte p66 lock rp).withPrefix liftDialect bs[off].toBitVec with
              | some h' => Head.parse liftDialect rem' h'
              | none => (mkLegacyHead rexByte p66 lock rp).opcodeFrom liftDialect bs[off].toBitVec).bind (afterHead liftDialect))
            bs (off + 1) (consumed + 1) := by
        simp only [Head.parse, Bind.bind, Parser.byte, Parser.bind, fastRunParser, hlt, ↓reduceDIte]; rfl
      rw [hstep] at horig
      dsimp only
      rw [scalarLead_uget_eq bs[off]]
      have hspec := withPrefix_lift_spec rexByte p66 lock rp bs[off]
      generalize htag : (scalarLeadByte bs[off].toNat).toNat = tag at hspec ⊢
      rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | tag'
      · obtain ⟨hpre, hopc⟩ := hspec
        rw [hpre, hopc] at horig
        exact fastScalarMap0_eq rem' rexByte p66 lock rp bs[off] bs origPos (off + 1) (consumed + 1) horig
      · rw [hspec] at horig
        exact ih bs[off] p66 lock rp (off + 1) (consumed + 1) horig
      · obtain ⟨hpre, hopc⟩ := hspec
        rw [hpre, hopc] at horig
        simp only [Nat.reduceAdd]
        cases rem' with
        | zero =>
          rw [horig]
          simp only [Head.escape, Bind.bind, Parser.byte, Parser.bind]; rfl
        | succ rem'' =>
          dsimp only; split
          · rename_i hlt2
            by_cases hesc : (bs[off + 1] == 0x38 || bs[off + 1] == 0x3A) = true
            · simp only [hesc, ↓reduceIte]
            · simp only [hesc, Bool.false_eq_true, ↓reduceIte]
              have hne38 : (bs[off + 1].toBitVec == 0x38#8) = false := by
                have hconv : (bs[off + 1].toBitVec == 0x38#8) = (bs[off + 1] == 0x38) := by
                  cases bs[off + 1] with | ofBitVec bv => revert bv; decide
                rw [hconv]; cases h38 : (bs[off + 1] == 0x38) <;> simp_all
              have hne3A : (bs[off + 1].toBitVec == 0x3A#8) = false := by
                have hconv : (bs[off + 1].toBitVec == 0x3A#8) = (bs[off + 1] == 0x3A) := by
                  cases bs[off + 1] with | ofBitVec bv => revert bv; decide
                rw [hconv]; cases h3A : (bs[off + 1] == 0x3A) <;> simp_all
              have horig' : fastDecodeAtFallback bs origPos =
                  fastRunParser rem'' (afterHead liftDialect (mkLegacyOpHead rexByte p66 lock rp 1 bs[off + 1]))
                    bs (off + 2) (consumed + 2) := by
                rw [horig]
                simp only [Head.escape, Bind.bind, Pure.pure, Parser.byte, Parser.bind, fastRunParser, hlt2, ↓reduceDIte,
                  hne38, hne3A, Bool.false_eq_true, ↓reduceIte]
                rfl
              exact fastScalarMap1_eq rem'' rexByte p66 lock rp bs[off + 1] bs origPos (off + 2) (consumed + 2) horig'
          · rename_i hlt2
            rw [horig]
            simp only [Head.escape, Bind.bind, Parser.byte, Parser.bind, fastRunParser, hlt2, ↓reduceDIte]
      · rw [hspec] at horig
        exact ih 0 true lock rp (off + 1) (consumed + 1) horig
      · rw [hspec] at horig
        exact ih 0 p66 true rp (off + 1) (consumed + 1) horig
      · rw [hspec] at horig
        exact ih 0 p66 lock .rep (off + 1) (consumed + 1) horig
      · rw [hspec] at horig
        exact ih 0 p66 lock .repne (off + 1) (consumed + 1) horig
      · rw [hspec] at horig
        exact ih 0 p66 lock rp (off + 1) (consumed + 1) horig
      · rfl
    · rename_i hlt
      rw [horig]
      simp only [Head.parse, Bind.bind, Parser.byte, Parser.bind, fastRunParser, hlt, ↓reduceDIte]

private theorem unlessOmitted_false {α : Type} (p : Parser α) : unlessOmitted false p = p := by
  induction p with
  | next k ih => simp only [unlessOmitted]; congr 1; funext b; exact ih b
  | mayReject d r ih => simp only [unlessOmitted, ih]
  | reserved d r ih => simp only [unlessOmitted, ih]
  | invalid => rfl
  | ret _ => rfl
  | tooLong => rfl
  | unmodelled => rfl

/-- Fast x86-64 instruction decoder specialized to `liftDialect`, formally proved equal to
    `runParserPrefix 32 (X86.decode liftDialect) bs pos 0`.
    Handles all common 64-bit scalar instructions (map 0 and map 0F) directly over `ByteArray`
    with zero `Head`/`DecodeState`/`Parser` heap allocations, falling back to the proved O(1)
    compiled table decoder (`fastDecodeAtFallback`) for SIMD/VEX/EVEX/system/cold forms. -/
def fastDecodeAt (bs : ByteArray) (pos : Nat) : Option (X86.Instr × Nat) :=
  fastScalarLoop 15 0 false false .none bs pos pos 0

/-- Fast x86-64 instruction decoder for an arbitrary `X86.Decode.Dialect`. -/
def fastDecodeAtFor (d : X86.Decode.Dialect) (bs : ByteArray) (pos : Nat) :
    Option (X86.Instr × Nat) :=
  fastDecodeWithRaw
    fastByLineRaw
    fastSetFields
    fastIsUdWithOperand
    fastIsLongScalar
    d bs pos

/-- Main equivalence theorem: `fastDecodeAt` produces the exact same result as upstream
    `runParserPrefix 32 (X86.decode liftDialect) bs pos 0` on every `ByteArray` and offset. -/
theorem fastDecodeAt_eq_decodeRattleAt (bs : ByteArray) (pos : Nat) :
    fastDecodeAt bs pos = runParserPrefix 32 (X86.decode liftDialect) bs pos 0 := by
  have hmain : fastDecodeAtFallback bs pos =
      fastRunParser 15 ((Head.parse liftDialect 15 (mkLegacyHead 0 false false .none)).bind (afterHead liftDialect)) bs pos 0 := by
    rw [fastDecodeAtFallback_eq]
    unfold X86.decode maxLength
    have havx : liftDialect.cpu.hasLaterAvx10 = false := by decide
    rw [havx, unlessOmitted_false, ← fastRunParser_eq_runParserPrefix 32 15 (by omega)]
    rfl
  rw [← fastDecodeAtFallback_eq]
  exact fastScalarLoop_eq 15 0 false false .none bs pos pos 0 hmain

/-- General equivalence theorem for arbitrary `X86.Decode.Dialect`. -/
theorem fastDecodeAtFor_eq (d : X86.Decode.Dialect) (bs : ByteArray) (pos : Nat) :
    fastDecodeAtFor d bs pos = runParserPrefix 32 (X86.decode d) bs pos 0 :=
  fastDecodeWithRaw_eq_runParserPrefix
    fastByLineRaw fastSetFields fastIsUdWithOperand fastIsLongScalar
    d
    (fun s _ => fastByLineRaw_bind_allUsed_eq s)
    fastSetFields_eq fastIsUdWithOperand_eq fastIsLongScalar_eq
    bs pos

end MachineChecked.X86.FastDecode
