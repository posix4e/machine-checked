/-
  MachineChecked.X86.FastDecode.Tables

  Precomputed O(1) opcode-table lookup, compiled dispatch tree, and allocation-free
  helpers for Rattle's `X86.Decode`, formally proved equal to upstream `X86.Decode.*`
  with zero `sorry`, zero `native_decide`, and standard axioms only.
-/

import X86.Decode.Decoder

set_option autoImplicit false

open X86 X86.Insn X86.Decode

namespace MachineChecked.X86.FastDecode

private theorem byte_toNat_lt (b : Byte) : b.toNat < 256 := b.isLt

/-! ## Section 1: Pure `Head` & `CpuModel` Fast Helpers -/

/-- Map number to escape prefix (`0`, `0x0F`, `0x0F38`, `0x0F3A`, or `m` verbatim). -/
@[inline] def mapEscape (m : Nat) : Nat :=
  match m with
  | 0 => 0
  | 1 => 0x0F
  | 2 => 0x0F38
  | 3 => 0x0F3A
  | m => m

theorem mapEscape_eq (m : Nat) :
    mapEscape m = [0, 0x0F, 0x0F38, 0x0F3A].getD m m := by
  rcases m with _ | _ | _ | _ | n <;> rfl

/-- Allocation-free replacement for `X86.Decode.Head.opcodeKey`. -/
@[inline] def fastOpcodeKey (h : @& Head) : Nat :=
  match h.map with
  | 0 => h.opcode.toNat
  | 1 => 0x0F00 + h.opcode.toNat
  | 2 => 0x0F3800 + h.opcode.toNat
  | 3 => 0x0F3A00 + h.opcode.toNat
  | m => 256 * m + h.opcode.toNat

theorem fastOpcodeKey_eq (h : Head) : fastOpcodeKey h = h.opcodeKey := by
  unfold fastOpcodeKey Head.opcodeKey
  rcases h.map with _ | _ | _ | _ | n
  · simp
  · simp
  · simp
  · simp
  · rfl

theorem opcodeKey_div256 (h : Head) : h.opcodeKey / 256 = mapEscape h.map := by
  rw [← fastOpcodeKey_eq]
  have hop : h.opcode.toNat < 256 := byte_toNat_lt h.opcode
  rcases hm : h.map with _ | _ | _ | _ | n <;> simp only [fastOpcodeKey, mapEscape, hm] <;> omega

/-- Allocation-free replacement for `X86.Decode.Head.setFields` (zero heap allocations on
    ordinary legacy instructions where all 8 prefix-tracking fields are clear). -/
def fastSetFields (h : @& Head) : List PrefixField :=
  let acc : List PrefixField := []
  let acc := if h.nd then .nd :: acc else acc
  let acc := if h.evexB then .evexB :: acc else acc
  let acc := if h.z then .z :: acc else acc
  let acc := if h.aaa != 0#3 then .aaa :: acc else acc
  let acc := if h.v4 != 0 then .v4 :: acc else acc
  let acc := if h.vvvv != 0 then .vvvv :: acc else acc
  let acc := if h.x4 != 0 && !h.rex2 then .x4 :: acc else acc
  if h.lock then .lock :: acc else acc

private theorem filterMap_pair_cons (p : PrefixField) (b : Bool) (rest : List (PrefixField × Bool)) :
    List.filterMap (fun (x : PrefixField × Bool) => if x.2 then some x.1 else none) ((p, b) :: rest) =
      if b then p :: List.filterMap (fun (x : PrefixField × Bool) => if x.2 then some x.1 else none) rest
      else List.filterMap (fun (x : PrefixField × Bool) => if x.2 then some x.1 else none) rest := by
  cases b <;> rfl

theorem fastSetFields_eq (h : Head) : fastSetFields h = h.setFields := by
  unfold fastSetFields Head.setFields
  simp only [filterMap_pair_cons, List.filterMap_nil]

private theorem mapEscape_eq_0_iff (m : Nat) : mapEscape m = 0 ↔ m = 0 := by
  rcases m with _ | _ | _ | _ | n <;> simp only [mapEscape] <;> (constructor <;> intro <;> omega)

private theorem mapEscape_eq_0F_iff (m : Nat) :
    mapEscape m = 0x0F ↔ m = 1 ∨ m = 0x0F := by
  rcases m with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · simp only [mapEscape]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h) <;> omega

private theorem mapEscape_eq_0F38_iff (m : Nat) :
    mapEscape m = 0x0F38 ↔ m = 2 ∨ m = 0x0F38 := by
  rcases m with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · simp only [mapEscape]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h) <;> omega

private theorem opcodeKey_eq_iff (h : Head) (e op : Nat) (hop : op < 256) :
    h.opcodeKey = 256 * e + op ↔ mapEscape h.map = e ∧ h.opcode.toNat = op := by
  rw [← fastOpcodeKey_eq]
  have hlt : h.opcode.toNat < 256 := byte_toNat_lt h.opcode
  rcases hm : h.map with _ | _ | _ | _ | n <;>
    simp only [fastOpcodeKey, mapEscape, hm] <;> (constructor <;> intro <;> omega)

private theorem bv8_eq_iff (b : Byte) (k : Nat) (hk : k < 256) :
    b = BitVec.ofNat 8 k ↔ b.toNat = k := by
  constructor
  · intro h; rw [h]; simp [Nat.mod_eq_of_lt hk]
  · intro h; apply BitVec.eq_of_toNat_eq; simp [h, Nat.mod_eq_of_lt hk]

/-- Allocation-free replacement for `X86.Decode.Head.isUdWithOperand`. -/
@[inline] def fastIsUdWithOperand (h : @& Head) : Bool :=
  match h.encoding with
  | .legacy =>
    (h.map == 1 || h.map == 0x0F) && (h.opcode == 0xB9#8 || h.opcode == 0xFF#8)
  | _ => false

theorem fastIsUdWithOperand_eq (h : Head) : fastIsUdWithOperand h = h.isUdWithOperand := by
  unfold fastIsUdWithOperand Head.isUdWithOperand
  cases h.encoding
  · simp only [beq_self_eq_true, Bool.true_and, List.contains_cons, List.contains_nil,
      Bool.or_false]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    have h1 := opcodeKey_eq_iff h 0x0F 0xB9 (by omega)
    have h2 := opcodeKey_eq_iff h 0x0F 0xFF (by omega)
    rw [h1, h2, mapEscape_eq_0F_iff,
        bv8_eq_iff h.opcode 0xB9 (by omega),
        bv8_eq_iff h.opcode 0xFF (by omega)]
    exact and_or_left
  · rfl
  · rfl

/-- Allocation-free replacement for `X86.Decode.Head.isLongScalar`. -/
@[inline] def fastIsLongScalar (h : @& Head) : Bool :=
  match h.encoding with
  | .vex =>
    if h.map == 1 && h.ll != 0#2 then
      match h.pp with
      | .np | .p66 => h.opcode == 0x2E#8 || h.opcode == 0x2F#8
      | .pF3 | .pF2 =>
        match h.opcode.toNat with
        | 0x10 | 0x11 | 0x2A | 0x2C | 0x2D | 0x51 | 0x58 | 0x59 | 0x5A | 0x5C | 0x5D | 0x5E | 0x5F | 0xC2 => true
        | _ => false
    else false
  | _ => false

private theorem isLongScalar_none_aux (b : Byte) :
    (b == 0x2E#8 || b == 0x2F#8) = ([0x2E, 0x2F].contains b.toNat) := by
  decide +revert

private theorem isLongScalar_rep_aux (b : Byte) :
    (match b.toNat with
     | 0x10 | 0x11 | 0x2A | 0x2C | 0x2D | 0x51 | 0x58 | 0x59 | 0x5A | 0x5C | 0x5D | 0x5E | 0x5F | 0xC2 => true
     | _ => false) =
    ([0x10, 0x11, 0x2A, 0x2C, 0x2D, 0x51, 0x58, 0x59, 0x5A, 0x5C, 0x5D, 0x5E, 0x5F, 0xC2].contains b.toNat) := by
  decide +revert

theorem fastIsLongScalar_eq (h : Head) : fastIsLongScalar h = h.isLongScalar := by
  unfold fastIsLongScalar Head.isLongScalar
  cases h.encoding
  · rfl
  · simp only [beq_self_eq_true, Bool.true_and]
    cases (h.map == 1 && h.ll != 0#2)
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      cases h.pp <;> simp only [MandatoryPrefix.rep, ↓reduceIte, reduceCtorEq, beq_self_eq_true,
        beq_iff_eq]
      · exact isLongScalar_none_aux h.opcode
      · exact isLongScalar_none_aux h.opcode
      · exact isLongScalar_rep_aux h.opcode
      · exact isLongScalar_rep_aux h.opcode
  · rfl

/-- Allocation-free check for retired Xeon Phi features. -/
@[inline] def hasXeonPhi (c : CpuModel) : Bool :=
  c.has .avx512pf || c.has .avx512er || c.has .avx512x4vnniw || c.has .avx512x4fmaps

theorem hasXeonPhi_eq (c : CpuModel) : hasXeonPhi c = xeonPhiFeatures.any c.has := by
  simp [hasXeonPhi, xeonPhiFeatures, Bool.or_assoc]

/-- Allocation-free check for retired x86 extensions. -/
@[inline] def hasRetired (c : CpuModel) : Bool :=
  c.has .xop || c.has .lwp || c.has .fma4 || c.has .tbm || c.has .amd3dNow || hasXeonPhi c

theorem hasRetired_eq (c : CpuModel) : hasRetired c = retiredFeatures.any c.has := by
  simp [hasRetired, hasXeonPhi, retiredFeatures, xeonPhiFeatures, Bool.or_assoc]

/-- Allocation-free replacement for `X86.Decode.Head.amongOmitted`. -/
@[inline] def fastAmongOmitted (h : Head) (c : CpuModel) : Bool :=
  match h.encoding with
  | .legacy =>
    (h.map == 0 && h.opcode == 0x8F#8) ||
    ((h.map == 1 || h.map == 0x0F) && (h.opcode == 0x0E#8 || h.opcode == 0x0F#8))
  | .vex => h.map == 3
  | .evex => h.map == 2 && hasXeonPhi c

theorem fastAmongOmitted_eq (h : Head) (c : CpuModel) :
    fastAmongOmitted h c = h.amongOmitted c := by
  unfold fastAmongOmitted Head.amongOmitted
  cases h.encoding
  · simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    have h0 := opcodeKey_eq_iff h 0 0x8F (by omega)
    have h1 := opcodeKey_eq_iff h 0x0F 0x0E (by omega)
    have h2 := opcodeKey_eq_iff h 0x0F 0x0F (by omega)
    rw [h0, h1, h2, mapEscape_eq_0_iff, mapEscape_eq_0F_iff,
        bv8_eq_iff h.opcode 0x8F (by omega),
        bv8_eq_iff h.opcode 0x0E (by omega),
        bv8_eq_iff h.opcode 0x0F (by omega)]
    rw [and_or_left]
  · rfl
  · simp [hasXeonPhi_eq]

/-- Allocation-free replacement for `X86.Decode.Head.amongFma4`. -/
@[inline] def fastAmongFma4 (h : Head) : Bool :=
  (h.map == 3 || h.map == 0x0F3A) && (0x5C ≤ᵇ h.opcode.toNat && h.opcode.toNat ≤ᵇ 0x7F)

theorem fastAmongFma4_eq (h : Head) : fastAmongFma4 h = h.amongFma4 := by
  unfold fastAmongFma4 Head.amongFma4
  rw [← fastOpcodeKey_eq]
  have hlt : h.opcode.toNat < 256 := byte_toNat_lt h.opcode
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, X86.Compare.le, decide_eq_true_eq]
  rcases hm : h.map with _ | _ | _ | _ | n
  · simp only [fastOpcodeKey, hm]; constructor <;> intro <;> omega
  · simp only [fastOpcodeKey, hm]; constructor <;> intro <;> omega
  · simp only [fastOpcodeKey, hm]; constructor <;> intro <;> omega
  · simp only [fastOpcodeKey, hm]
    constructor
    · rintro ⟨_, h1, h2⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨Or.inl trivial, by omega, by omega⟩
  · simp only [fastOpcodeKey, hm]
    constructor
    · rintro ⟨h0 | h0, h1, h2⟩ <;> omega
    · intro ⟨h1, h2⟩; exact ⟨Or.inr (by omega), by omega, by omega⟩

/-- Allocation-free replacement for `X86.Decode.Head.mayBeOmitted`. -/
def fastMayBeOmitted (h : Head) (c : CpuModel) : Bool :=
  c.hasLaterAvx10 ||
  (hasRetired c && fastAmongOmitted h c) ||
  (c.hidesFma4 && h.encoding != .evex && fastAmongFma4 h) ||
  (!c.has .clflushopt && (h.map == 1 || h.map == 0x0F) && h.opcode == 0xAE#8)

theorem fastMayBeOmitted_eq (h : Head) (c : CpuModel) :
    fastMayBeOmitted h c = h.mayBeOmitted c := by
  unfold fastMayBeOmitted Head.mayBeOmitted
  rw [hasRetired_eq, fastAmongOmitted_eq, fastAmongFma4_eq]
  have hae : ((h.map == 1 || h.map == 0x0F) && h.opcode == 0xAE#8) = (h.opcodeKey == 0x0FAE) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    have h1 := opcodeKey_eq_iff h 0x0F 0xAE (by omega)
    rw [h1, mapEscape_eq_0F_iff, bv8_eq_iff h.opcode 0xAE (by omega)]
  simp only [Bool.and_assoc, hae]

/-- Allocation-free ModRM choice table for `0x0F 0x01` in `amdChoice`. -/
def amdChoiceOfModrm (m : Nat) : Choice :=
  match m with
  | 0xCA | 0xCB | 0xD8 | 0xD9 | 0xDA | 0xDB | 0xDD | 0xDF => .kernelPrefixIgnored
  | 0xC8 | 0xC9 | 0xFA | 0xFB => .waitPrefixIgnored
  | 0xD0 | 0xD1 => .xcrPrefixIgnored
  | 0xEE | 0xEF => .pkruPrefixIgnored
  | 0xFC => .clzeroPrefixIgnored
  | 0xFD => .rdpruPrefixIgnored
  | _ => .systemPrefixIgnored

private theorem amdChoiceOfModrm_eq (n : Nat) :
    amdChoiceOfModrm n =
      (([([0xCA, 0xCB, 0xD8, 0xD9, 0xDA, 0xDB, 0xDD, 0xDF], Choice.kernelPrefixIgnored),
         ([0xC8, 0xC9, 0xFA, 0xFB], .waitPrefixIgnored), ([0xD0, 0xD1], .xcrPrefixIgnored),
         ([0xEE, 0xEF], .pkruPrefixIgnored), ([0xFC], .clzeroPrefixIgnored),
         ([0xFD], .rdpruPrefixIgnored)].find? (·.1.contains n)).map (·.2)).getD
        .systemPrefixIgnored := by
  unfold amdChoiceOfModrm
  simp only [List.find?, List.contains_cons, List.contains_nil, Bool.or_false]
  split
  all_goals first | rfl | (simp_all [beq_false_of_ne])

/-- Allocation-free replacement for `X86.Decode.amdChoice`. -/
def fastAmdChoice : DecodeM Choice := fun d =>
  let h := d.head
  if h.evexB then
    let movesMask := h.pp == .pF3 && (h.map == 2 || h.map == 0x0F38) &&
      (h.opcode == 0x38#8 || h.opcode == 0x39#8)
    .ret (if movesMask then .storeEvexBitIgnored else .broadcastIgnored, d)
  else if (h.map == 1 || h.map == 0x0F) && h.opcode == 0x01#8 then
    match h.modrm with
    | some m => .ret (amdChoiceOfModrm m.toNat, d)
    | none => .next fun m =>
      .ret (amdChoiceOfModrm m.toNat, { d with head := { h with modrm := some m } })
  else
    .ret (.systemPrefixIgnored, d)

theorem fastAmdChoice_eq : fastAmdChoice = X86.Decode.amdChoice := by
  funext d
  unfold fastAmdChoice X86.Decode.amdChoice
  dsimp only [bind, pure, DecodeM.head, DecodeM.state, Parser.bind]
  cases hev : d.head.evexB
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h01 : ((d.head.map == 1 || d.head.map == 0x0F) && d.head.opcode == 0x01#8) =
        (d.head.opcodeKey == 0x0F01) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      have h1 := opcodeKey_eq_iff d.head 0x0F 0x01 (by omega)
      rw [h1, mapEscape_eq_0F_iff, bv8_eq_iff d.head.opcode 0x01 (by omega)]
    rw [h01]
    cases hk : (d.head.opcodeKey == 0x0F01)
    · rfl
    · simp only [↓reduceIte, DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.parse,
        DecodeM.changeHead, DecodeM.change, Parser.byte, bind, pure, Parser.bind]
      cases hm : d.head.modrm with
      | some m => simp only [amdChoiceOfModrm_eq, Parser.bind]
      | none => simp only [amdChoiceOfModrm_eq, Parser.bind, hev]
  · simp only [↓reduceIte]
    have hmm :
        ((d.head.map == 2 || d.head.map == 0x0F38) &&
          (d.head.opcode == 0x38#8 || d.head.opcode == 0x39#8)) =
        [0x0F3838, 0x0F3839].contains d.head.opcodeKey := by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      have h1 := opcodeKey_eq_iff d.head 0x0F38 0x38 (by omega)
      have h2 := opcodeKey_eq_iff d.head 0x0F38 0x39 (by omega)
      rw [h1, h2, mapEscape_eq_0F38_iff,
          bv8_eq_iff d.head.opcode 0x38 (by omega),
          bv8_eq_iff d.head.opcode 0x39 (by omega)]
      exact and_or_left
    simp only [Bool.and_assoc, hmm]

/-! ## Section 2: Precomputed O(1) Candidate Table (`candTable` & `fastCandidates`) -/

/-- Encode `Encoding` into `0..2`. -/
@[inline] def encIdx : Encoding → Nat
  | .legacy => 0
  | .vex => 1
  | .evex => 2

/-- Escape value corresponding to compact slot `0..7`. -/
@[inline] def slotEscape : Nat → Nat
  | 0 => 0
  | 1 => 0x0F
  | 2 => 0x0F38
  | 3 => 0x0F3A
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | _ => 7

/-- Map an escape value (`l.first / 256` or `mapEscape h.map`) to a slot in `0..7`, or `8` if unknown. -/
@[inline] def escapeToSlot (e : Nat) : Nat :=
  match e with
  | 0 => 0
  | 0x0F => 1
  | 0x0F38 => 2
  | 0x0F3A => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | _ => 8

/-- Fast direct map-to-slot conversion (`m < 8` takes a single comparison on the hot path). -/
@[inline] def mapToSlot (m : Nat) : Nat :=
  if m < 8 then m
  else if m == 0x0F then 1
  else if m == 0x0F38 then 2
  else if m == 0x0F3A then 3
  else 8

/-- Predicate characterizing the 8 escape values present in `X86.Decode.lines`. -/
def isKnownEscape (e : Nat) : Bool :=
  e == 0 || e == 0x0F || e == 0x0F38 || e == 0x0F3A || e == 4 || e == 5 || e == 6 || e == 7

theorem mapToSlot_eq (m : Nat) : mapToSlot m = escapeToSlot (mapEscape m) := by
  unfold mapToSlot escapeToSlot mapEscape
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h1 : n + 8 = 0x0F
    · simp [h1]
    · by_cases h2 : n + 8 = 0x0F38
      · simp [h2]
      · by_cases h3 : n + 8 = 0x0F3A
        · simp [h3]
        · have hlt : ¬ (n + 8 < 8) := by omega
          simp only [hlt, ↓reduceIte, beq_iff_eq, h1, h2, h3]

theorem slotEscape_escapeToSlot {e : Nat} (h : escapeToSlot e < 8) :
    slotEscape (escapeToSlot e) = e := by
  unfold escapeToSlot at h ⊢
  split at h <;> simp_all [slotEscape]

theorem escapeToSlot_slotEscape {s : Nat} (h : s < 8) :
    escapeToSlot (slotEscape s) = s := by
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem escapeToSlot_lt_iff (e : Nat) : escapeToSlot e < 8 ↔ isKnownEscape e = true := by
  unfold escapeToSlot isKnownEscape
  split <;> simp_all

/-- Flat table size: `3 encodings × 8 escape slots × 256 opcodes = 6144`. -/
abbrev tableSize : Nat := 6144

/-- Flat index into the 6144-element `(encoding, slot, opcode)` tables. -/
@[inline] def tableIdx (enc : Encoding) (slot op : Nat) : Nat :=
  encIdx enc * 2048 + slot * 256 + op

theorem tableIdx_lt (enc : Encoding) {slot op : Nat} (hs : slot < 8) (ho : op < 256) :
    tableIdx enc slot op < tableSize := by
  unfold tableIdx encIdx tableSize
  cases enc <;> dsimp only <;> omega

/-- Per-line contribution to bucket `(enc, esc, op)`. -/
def lineCandidatesFor (enc : Encoding) (esc op : Nat) (l : Line) :
    List (Variant × DecodeM Instr) :=
  if (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) && l.first / 256 == esc then
    (l.variants.filter (·.encoding == enc)).map fun v => (v, l.read)
  else []

/-- Prepend `items` to buckets `base + op` for `op ∈ [start, start + count)` clipped to `< 256`. -/
def prependRange (base : Nat) (items : List (Variant × DecodeM Instr)) :
    (start count : Nat) →
    Array (List (Variant × DecodeM Instr)) → Array (List (Variant × DecodeM Instr))
  | _, 0, arr => arr
  | start, k + 1, arr =>
    let arr' :=
      if h : start < 256 then
        if hb : base + start < arr.size then
          arr.set (base + start) (items ++ arr[base + start]) hb
        else arr
      else arr
    prependRange base items (start + 1) k arr'

theorem prependRange_size (base : Nat) (items : List (Variant × DecodeM Instr))
    (start count : Nat) (arr : Array (List (Variant × DecodeM Instr))) :
    (prependRange base items start count arr).size = arr.size := by
  induction count generalizing start arr with
  | zero => rfl
  | succ k ih =>
    unfold prependRange
    rw [ih]
    split
    · split
      · simp
      · rfl
    · rfl

theorem prependRange_get (base : Nat) (items : List (Variant × DecodeM Instr))
    (start count : Nat) (arr : Array (List (Variant × DecodeM Instr)))
    (i : Nat) (hi : i < arr.size) :
    (prependRange base items start count arr)[i]'(by rw [prependRange_size]; exact hi) =
      (if base ≤ i ∧ i < base + 256 ∧ start ≤ i - base ∧ i - base < start + count
       then items else []) ++ arr[i] := by
  induction count generalizing start arr with
  | zero =>
    unfold prependRange
    have hnot : ¬ (base ≤ i ∧ i < base + 256 ∧ start ≤ i - base ∧ i - base < start + 0) := by
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), List.nil_append]
  | succ k ih =>
    unfold prependRange
    have hsz1 : (if h : start < 256 then
                   if hb : base + start < arr.size then
                     arr.set (base + start) (items ++ arr[base + start]) hb
                   else arr
                 else arr).size = arr.size := by
      split
      · split
        · simp
        · rfl
      · rfl
    rw [ih (start + 1) _ (by rw [hsz1]; exact hi)]
    by_cases hhit : base + start = i ∧ start < 256
    · rcases hhit with ⟨hbi, hs256⟩
      have hb : base + start < arr.size := by omega
      have hnotRec : ¬ (base ≤ i ∧ i < base + 256 ∧ start + 1 ≤ i - base ∧ i - base < start + 1 + k) := by
        omega
      have hhere : base ≤ i ∧ i < base + 256 ∧ start ≤ i - base ∧ i - base < start + (k + 1) := by
        omega
      have hset :
          (if h : start < 256 then
             if hb : base + start < arr.size then
               arr.set (base + start) (items ++ arr[base + start]) hb
             else arr
           else arr)[i]'(by rw [hsz1]; exact hi) = items ++ arr[i] := by
        simp only [hs256, ↓reduceDIte, hb]
        subst hbi
        exact Array.getElem_set_self hb
      rw [hset, ite_eq_right_of_eq_false _ _ (eq_false hnotRec), ite_eq_left_of_eq_true _ _ (eq_true hhere),
        List.nil_append]
    · have hne_or_ge : (start < 256 → base + start ≠ i) := by
        intro hs hbi; exact hhit ⟨hbi, hs⟩
      have hget :
          (if h : start < 256 then
             if hb : base + start < arr.size then
               arr.set (base + start) (items ++ arr[base + start]) hb
             else arr
           else arr)[i]'(by rw [hsz1]; exact hi) = arr[i] := by
        split
        · rename_i hs
          split
          · rename_i hb
            exact Array.getElem_set_ne hb hi (hne_or_ge hs)
          · rfl
        · rfl
      rw [hget]
      have hiff :
          (base ≤ i ∧ i < base + 256 ∧ start + 1 ≤ i - base ∧ i - base < start + 1 + k) ↔
          (base ≤ i ∧ i < base + 256 ∧ start ≤ i - base ∧ i - base < start + (k + 1)) := by
        constructor
        · intro h; omega
        · intro h
          have hne : i - base ≠ start := by
            intro heq
            have hs : start < 256 := by omega
            exact hne_or_ge hs (by omega)
          omega
      by_cases hc : base ≤ i ∧ i < base + 256 ∧ start + 1 ≤ i - base ∧ i - base < start + 1 + k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hc))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hiff.mpr h)))]

/-- Insert a single line's variants for one encoding and escape slot. -/
def insertEnc (enc : Encoding) (slot : Nat) (l : Line)
    (arr : Array (List (Variant × DecodeM Instr))) :
    Array (List (Variant × DecodeM Instr)) :=
  let items := (l.variants.filter (·.encoding == enc)).map fun v => (v, l.read)
  if items.isEmpty then arr
  else prependRange (encIdx enc * 2048 + slot * 256) items (l.first % 256) l.count arr

theorem insertEnc_size (enc : Encoding) (slot : Nat) (l : Line)
    (arr : Array (List (Variant × DecodeM Instr))) :
    (insertEnc enc slot l arr).size = arr.size := by
  unfold insertEnc
  dsimp only
  split
  · rfl
  · exact prependRange_size _ _ _ _ _

theorem insertEnc_get (enc' : Encoding) (slot' : Nat) (l : Line)
    (arr : Array (List (Variant × DecodeM Instr))) (hsz : arr.size = tableSize)
    (enc : Encoding) (slot op : Nat) (hs : slot < 8) (hs' : slot' < 8) (ho : op < 256) :
    (insertEnc enc' slot' l arr)[tableIdx enc slot op]'(by rw [insertEnc_size, hsz]; exact tableIdx_lt enc hs ho) =
      (if enc = enc' ∧ slot = slot' ∧
          (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) = true
       then (l.variants.filter (·.encoding == enc)).map fun v => (v, l.read)
       else []) ++ arr[tableIdx enc slot op]'(by rw [hsz]; exact tableIdx_lt enc hs ho) := by
  unfold insertEnc
  dsimp only
  split
  · rename_i hemp
    have hnil : ((l.variants.filter (·.encoding == enc')).map fun v => (v, l.read)) = [] :=
      List.isEmpty_iff.mp hemp
    split
    · rename_i hc
      rcases hc with ⟨rfl, _, _⟩
      simp only [hnil, List.nil_append]
    · simp only [List.nil_append]
  · have hlt : tableIdx enc slot op < arr.size := by rw [hsz]; exact tableIdx_lt enc hs ho
    rw [prependRange_get _ _ _ _ arr (tableIdx enc slot op) hlt]
    have hcond :
        (encIdx enc' * 2048 + slot' * 256 ≤ tableIdx enc slot op ∧
         tableIdx enc slot op < encIdx enc' * 2048 + slot' * 256 + 256 ∧
         l.first % 256 ≤ tableIdx enc slot op - (encIdx enc' * 2048 + slot' * 256) ∧
         tableIdx enc slot op - (encIdx enc' * 2048 + slot' * 256) < l.first % 256 + l.count) ↔
        (enc = enc' ∧ slot = slot' ∧
         (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) = true) := by
      simp only [Bool.and_eq_true, X86.Compare.le, X86.Compare.lt, decide_eq_true_eq]
      unfold tableIdx encIdx
      cases enc <;> cases enc' <;> simp <;> omega
    by_cases hc : enc = enc' ∧ slot = slot' ∧
        (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hc)), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rcases hc with ⟨rfl, _, _⟩
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hcond.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hc)]

/-- Insert a single `Line` into all relevant `(encoding, slot, opcode)` buckets. -/
def insertLine (l : Line) (arr : Array (List (Variant × DecodeM Instr))) :
    Array (List (Variant × DecodeM Instr)) :=
  let slot := escapeToSlot (l.first / 256)
  if slot < 8 then
    let arr := insertEnc .legacy slot l arr
    let arr := insertEnc .vex slot l arr
    insertEnc .evex slot l arr
  else arr

theorem insertLine_size (l : Line) (arr : Array (List (Variant × DecodeM Instr))) :
    (insertLine l arr).size = arr.size := by
  unfold insertLine
  dsimp only
  split
  · rw [insertEnc_size, insertEnc_size, insertEnc_size]
  · rfl

theorem insertLine_get (l : Line) (arr : Array (List (Variant × DecodeM Instr)))
    (hsz : arr.size = tableSize)
    (enc : Encoding) (slot op : Nat) (hs : slot < 8) (ho : op < 256) :
    (insertLine l arr)[tableIdx enc slot op]'(by rw [insertLine_size, hsz]; exact tableIdx_lt enc hs ho) =
      lineCandidatesFor enc (slotEscape slot) op l ++
        arr[tableIdx enc slot op]'(by rw [hsz]; exact tableIdx_lt enc hs ho) := by
  unfold insertLine
  dsimp only
  by_cases hsl : escapeToSlot (l.first / 256) < 8
  · simp only [hsl, ↓reduceIte]
    have hsz1 : (insertEnc .legacy (escapeToSlot (l.first / 256)) l arr).size = tableSize := by
      rw [insertEnc_size, hsz]
    have hsz2 : (insertEnc .vex (escapeToSlot (l.first / 256)) l
        (insertEnc .legacy (escapeToSlot (l.first / 256)) l arr)).size = tableSize := by
      rw [insertEnc_size, hsz1]
    rw [insertEnc_get .evex _ l _ hsz2 enc slot op hs hsl ho]
    rw [insertEnc_get .vex _ l _ hsz1 enc slot op hs hsl ho]
    rw [insertEnc_get .legacy _ l _ hsz enc slot op hs hsl ho]
    have hesc : (slot = escapeToSlot (l.first / 256)) ↔ (l.first / 256 == slotEscape slot) = true := by
      simp only [beq_iff_eq]
      constructor
      · intro h; rw [h, slotEscape_escapeToSlot hsl]
      · intro h; rw [h, escapeToSlot_slotEscape hs]
    unfold lineCandidatesFor
    cases enc <;> simp only [reduceCtorEq, false_and, ↓reduceIte, List.nil_append, true_and]
    all_goals
      by_cases hmatch : (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) = true ∧
          (l.first / 256 == slotEscape slot) = true
      · have hboth : slot = escapeToSlot (l.first / 256) ∧
            (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) = true :=
          ⟨hesc.mpr hmatch.2, hmatch.1⟩
        have hbool : ((l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) &&
            (l.first / 256 == slotEscape slot)) = true := by
          rw [hmatch.1, hmatch.2]; rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true hboth), ite_eq_left_of_eq_true _ _ (eq_true hbool)]
      · have hnot1 : ¬ (slot = escapeToSlot (l.first / 256) ∧
            (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) = true) := by
          intro h; exact hmatch ⟨h.2, hesc.mp h.1⟩
        have hnot2 : ¬ (((l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) &&
            (l.first / 256 == slotEscape slot)) = true) := by
          intro h; exact hmatch (Bool.and_eq_true_iff.mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_right_of_eq_false _ _ (eq_false hnot2)]
  · simp only [hsl, ↓reduceIte]
    have hne : (l.first / 256 == slotEscape slot) = false := by
      cases hb : (l.first / 256 == slotEscape slot)
      · rfl
      · exfalso
        have heq : l.first / 256 = slotEscape slot := beq_iff_eq.mp hb
        rw [heq, escapeToSlot_slotEscape hs] at hsl
        exact hsl hs
    simp only [lineCandidatesFor, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]

/-- Build the 6144-entry candidate table in a single tail-recursive pass over `ls`. -/
def buildCandTable (ls : List Line) : Array (List (Variant × DecodeM Instr)) :=
  ls.reverse.foldl (fun arr l => insertLine l arr) (Array.replicate tableSize [])

private theorem foldr_insertLine_size (ls : List Line)
    (arr : Array (List (Variant × DecodeM Instr))) :
    (ls.foldr insertLine arr).size = arr.size := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.foldr_cons, insertLine_size, ih]

theorem buildCandTable_size (ls : List Line) : (buildCandTable ls).size = tableSize := by
  unfold buildCandTable
  rw [List.foldl_reverse]
  rw [foldr_insertLine_size]
  simp

private theorem foldr_insertLine_get (ls : List Line)
    (enc : Encoding) (slot op : Nat) (hs : slot < 8) (ho : op < 256) :
    (ls.foldr insertLine (Array.replicate tableSize []))[tableIdx enc slot op]'(by
        rw [foldr_insertLine_size]; simp; exact tableIdx_lt enc hs ho) =
      ls.flatMap (lineCandidatesFor enc (slotEscape slot) op) := by
  induction ls with
  | nil =>
    simp
  | cons l rest ih =>
    simp only [List.foldr_cons, List.flatMap_cons]
    have hsz : (rest.foldr insertLine (Array.replicate tableSize [])).size = tableSize := by
      rw [foldr_insertLine_size]; simp
    rw [insertLine_get l _ hsz enc slot op hs ho, ih]

theorem buildCandTable_get (ls : List Line) (enc : Encoding) (slot op : Nat)
    (hs : slot < 8) (ho : op < 256) :
    (buildCandTable ls)[tableIdx enc slot op]'(by rw [buildCandTable_size]; exact tableIdx_lt enc hs ho) =
      ls.flatMap (lineCandidatesFor enc (slotEscape slot) op) := by
  unfold buildCandTable
  have heq : ls.reverse.foldl (fun arr l => insertLine l arr) (Array.replicate tableSize []) =
      ls.foldr insertLine (Array.replicate tableSize []) := by
    rw [List.foldl_reverse]
  simp only [heq]
  exact foldr_insertLine_get ls enc slot op hs ho

/-- Precomputed 6144-entry candidate table for `X86.Decode.lines` (computed once at startup). -/
def candTable : Array (List (Variant × DecodeM Instr)) :=
  buildCandTable X86.Decode.lines

theorem candTable_size : candTable.size = tableSize :=
  buildCandTable_size X86.Decode.lines

theorem candTable_get (enc : Encoding) (slot op : Nat) (hs : slot < 8) (ho : op < 256) :
    candTable[tableIdx enc slot op]'(by rw [candTable_size]; exact tableIdx_lt enc hs ho) =
      X86.Decode.lines.flatMap (lineCandidatesFor enc (slotEscape slot) op) :=
  buildCandTable_get X86.Decode.lines enc slot op hs ho

/-- Every line in `X86.Decode.lines` belongs to one of the 8 known escape slots. -/
theorem all_lines_known_escape :
    X86.Decode.lines.all (fun l => isKnownEscape (l.first / 256)) = true := by
  simp only [X86.Decode.lines, oneByteLines, x87EscapeLines, map0FLines, map0F38Lines,
    map0F3ALines, map4Lines, map5Lines, map6Lines, map7Lines, List.all_append]
  decide

/-- O(1) array-backed replacement for `X86.Decode.candidates h (linesByByte.getD h.opcode.toNat [])`. -/
def fastCandidates (h : Head) : List (Variant × DecodeM Instr) :=
  let slot := mapToSlot h.map
  if hs : slot < 8 then
    candTable[tableIdx h.encoding slot h.opcode.toNat]'(by
      rw [candTable_size]; exact tableIdx_lt h.encoding hs (byte_toNat_lt h.opcode))
  else []

private theorem linesByByte_getD (op : Nat) (hop : op < 256) :
    X86.Decode.linesByByte.getD op [] =
      X86.Decode.lines.filter (fun l => l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) := by
  unfold X86.Decode.linesByByte
  simp [List.getD, List.getElem?_map, List.getElem?_range hop]

private theorem flatMap_lineCandidatesFor_eq (ls : List Line) (enc : Encoding) (esc op : Nat) :
    ls.flatMap (lineCandidatesFor enc esc op) =
      ((ls.filter fun l => l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count).filter
        fun l => l.first / 256 == esc).flatMap
        (fun l => (l.variants.filter (·.encoding == enc)).map fun v => (v, l.read)) := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.flatMap_cons, List.filter_cons, lineCandidatesFor]
    cases hb1 : (l.first % 256 ≤ᵇ op && op <ᵇ l.first % 256 + l.count) <;>
    cases hb2 : (l.first / 256 == esc)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.filter_cons, hb2, ih]
    · simp only [Bool.and_self, ↓reduceIte, List.filter_cons, hb2, List.flatMap_cons, ih]

theorem fastCandidates_eq (h : Head) :
    fastCandidates h = X86.Decode.candidates h (X86.Decode.linesByByte.getD h.opcode.toNat []) := by
  unfold fastCandidates X86.Decode.candidates
  rw [linesByByte_getD h.opcode.toNat (byte_toNat_lt h.opcode), opcodeKey_div256]
  dsimp only
  by_cases hs : mapToSlot h.map < 8
  · simp only [hs, ↓reduceDIte]
    rw [candTable_get h.encoding (mapToSlot h.map) h.opcode.toNat hs (byte_toNat_lt h.opcode)]
    have hslot : slotEscape (mapToSlot h.map) = mapEscape h.map := by
      rw [mapToSlot_eq] at hs ⊢
      exact slotEscape_escapeToSlot hs
    rw [hslot, flatMap_lineCandidatesFor_eq]
  · simp only [hs, ↓reduceDIte]
    rw [mapToSlot_eq] at hs
    have hnotKnown : isKnownEscape (mapEscape h.map) = false := by
      cases hk : isKnownEscape (mapEscape h.map)
      · rfl
      · exact absurd ((escapeToSlot_lt_iff _).mpr hk) hs
    have hfilt :
        ((X86.Decode.lines.filter fun l =>
            l.first % 256 ≤ᵇ h.opcode.toNat && h.opcode.toNat <ᵇ l.first % 256 + l.count).filter
          fun l => l.first / 256 == mapEscape h.map) = [] := by
      rw [List.filter_eq_nil_iff]
      intro l hl
      have hl' : l ∈ X86.Decode.lines := (List.mem_filter.mp hl).1
      have hknown : isKnownEscape (l.first / 256) = true :=
        List.all_eq_true.mp all_lines_known_escape l hl'
      intro heq
      have hdiv : l.first / 256 = mapEscape h.map := beq_iff_eq.mp heq
      rw [hdiv] at hknown
      rw [hknown] at hnotKnown
      cases hnotKnown
    rw [hfilt]
    rfl

/-! ## Section 3: Zero-Allocation `fastFirstFit` & Compiled `DispatchEntry` -/

/-- Allocation-free bit extraction lemmas for ModRM fields. -/
theorem modOf_eq (m : Byte) : modOf m = m.toNat >>> 6 := by
  simp only [modOf, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  have hlt : m.toNat < 256 := byte_toNat_lt m
  have hsh : m.toNat >>> 6 < 4 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  exact Nat.mod_eq_of_lt hsh

theorem regOf_eq (m : Byte) : regOf m = (m.toNat >>> 3) &&& 7 := by
  simp only [regOf, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  have h : (m.toNat >>> 3) &&& 7 = (m.toNat >>> 3) % 8 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (m.toNat >>> 3) 3
  rw [h]

/-- Allocation-free membership check replacing `(lengths.map Length.code).contains c`. -/
def lengthCodeIn (ls : @& List Length) (c : Nat) : Bool :=
  match ls with
  | [] => false
  | l :: rest => l.code == c || lengthCodeIn rest c

theorem lengthCodeIn_eq (ls : List Length) (c : Nat) :
    lengthCodeIn ls c = (ls.map Length.code).contains c := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [lengthCodeIn, List.map_cons, List.contains_cons, ih]
    have hcomm : (l.code == c) = (c == l.code) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact eq_comm
    rw [hcomm]

/-- Evaluate `When` assuming `d.head.modrm = some m` (zero `Parser` / `Option` allocations). -/
@[inline] def checkWhenWithModrm (d : @& DecodeState) (m : Byte) (c : @& When) : Bool :=
  match c with
  | .mandatory p => d.head.mandatory == p
  | .noRep => d.head.rep == .none
  | .w .wig => true
  | .w .w0 => !d.head.w
  | .w .w1 => d.head.w
  | .w .size32 => !(d.dialect.is64Bit && d.head.w)
  | .w .size64 => d.dialect.is64Bit && d.head.w
  | .rexB => d.head.b != 0
  | .locked => d.head.lock
  | .rex2 => d.head.rex2
  | .noRex2 => !d.head.rex2
  | .apx => d.dialect.apx
  | .digit n => ((m.toNat >>> 3) &&& 7) == n
  | .modrm byte => m.toNat == byte
  | .register => (m.toNat >>> 6) == 3
  | .memory => (m.toNat >>> 6) != 3
  | .only64 => d.dialect.is64Bit
  | .not64 => !d.dialect.is64Bit
  | .lengthIn lengths =>
    let lc := if d.head.evexB && ((m.toNat >>> 6) == 3) then 2 else d.head.ll.toNat
    lengthCodeIn lengths lc
  | .has f => d.dialect.cpu.has f
  | .hasUnless512 f =>
    let lc := if d.head.evexB && ((m.toNat >>> 6) == 3) then 2 else d.head.ll.toNat
    lc == 2 || d.dialect.cpu.has f
  | .avx10v2 => 2 ≤ᵇ d.dialect.cpu.avx10Version
  | .avx10Aux =>
    let cpu := d.dialect.cpu
    2 ≤ᵇ cpu.avx10Version || (cpu.has .avx10 && cpu.has .avx10Aux)
  | .amd => d.dialect.cpu.hasQuirk .amdEncodings
  | .intel => !(d.dialect.cpu.hasQuirk .amdEncodings)

/-- Evaluate `When` purely if `modrm` is already present or not needed; return `none` iff
    `d.head.modrm = none` and this condition must fetch ModRM. -/
@[inline] def checkWhenPure (d : @& DecodeState) (c : @& When) : Option Bool :=
  match c with
  | .mandatory p => some (d.head.mandatory == p)
  | .noRep => some (d.head.rep == .none)
  | .w .wig => some true
  | .w .w0 => some (!d.head.w)
  | .w .w1 => some d.head.w
  | .w .size32 => some (!(d.dialect.is64Bit && d.head.w))
  | .w .size64 => some (d.dialect.is64Bit && d.head.w)
  | .rexB => some (d.head.b != 0)
  | .locked => some d.head.lock
  | .rex2 => some d.head.rex2
  | .noRex2 => some (!d.head.rex2)
  | .apx => some d.dialect.apx
  | .digit n =>
    match d.head.modrm with
    | some m => some (((m.toNat >>> 3) &&& 7) == n)
    | none => none
  | .modrm byte =>
    match d.head.modrm with
    | some m => some (m.toNat == byte)
    | none => none
  | .register =>
    match d.head.modrm with
    | some m => some ((m.toNat >>> 6) == 3)
    | none => none
  | .memory =>
    match d.head.modrm with
    | some m => some ((m.toNat >>> 6) != 3)
    | none => none
  | .only64 => some d.dialect.is64Bit
  | .not64 => some (!d.dialect.is64Bit)
  | .lengthIn lengths =>
    if d.head.evexB then
      match d.head.modrm with
      | some m =>
        let lc := if (m.toNat >>> 6) == 3 then 2 else d.head.ll.toNat
        some (lengthCodeIn lengths lc)
      | none => none
    else
      some (lengthCodeIn lengths d.head.ll.toNat)
  | .has f => some (d.dialect.cpu.has f)
  | .hasUnless512 f =>
    if d.head.evexB then
      match d.head.modrm with
      | some m =>
        let lc := if (m.toNat >>> 6) == 3 then 2 else d.head.ll.toNat
        some (lc == 2 || d.dialect.cpu.has f)
      | none => none
    else
      some (d.head.ll.toNat == 2 || d.dialect.cpu.has f)
  | .avx10v2 => some (2 ≤ᵇ d.dialect.cpu.avx10Version)
  | .avx10Aux =>
    let cpu := d.dialect.cpu
    some (2 ≤ᵇ cpu.avx10Version || (cpu.has .avx10 && cpu.has .avx10Aux))
  | .amd => some (d.dialect.cpu.hasQuirk .amdEncodings)
  | .intel => some (!(d.dialect.cpu.hasQuirk .amdEncodings))

theorem holds_of_modrm_some (d : DecodeState) (m : Byte) (hm : d.head.modrm = some m) (c : When) :
    c.holds d = .ret (checkWhenWithModrm d m c, d) := by
  cases c with
  | w bit =>
    cases bit <;>
      simp [When.holds, WBit.holds, checkWhenWithModrm, DecodeM.head, DecodeM.state,
        DecodeM.operand64, DecodeM.in64BitMode, DecodeM.dialect, bind, pure, Parser.bind]
  | digit n =>
    simp [When.holds, checkWhenWithModrm, DecodeM.modrm, DecodeM.head, DecodeM.state,
      bind, pure, Parser.bind, hm, regOf_eq]
  | modrm byte =>
    simp [When.holds, checkWhenWithModrm, DecodeM.modrm, DecodeM.head, DecodeM.state,
      bind, pure, Parser.bind, hm]
  | register =>
    simp [When.holds, checkWhenWithModrm, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, bind, pure, Parser.bind, hm, modOf_eq]
  | memory =>
    simp [When.holds, checkWhenWithModrm, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
      DecodeM.state, bind, pure, Parser.bind, hm, modOf_eq, bne]
  | lengthIn lengths =>
    simp only [When.holds, checkWhenWithModrm, DecodeM.lengthCode, DecodeM.hasEmbeddedRounding,
      DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state, bind, pure, Parser.bind,
      modOf_eq, lengthCodeIn_eq]
    cases d.head.evexB
    · simp [Parser.bind]
    · simp only [↓reduceIte, hm, Parser.bind, Bool.true_and]
      by_cases hmod : (m.toNat >>> 6 == 3) = true <;> simp [hmod, Parser.bind]
  | hasUnless512 f =>
    simp only [When.holds, checkWhenWithModrm, DecodeM.lengthCode, DecodeM.hasEmbeddedRounding,
      DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.has, DecodeM.dialect,
      bind, pure, Parser.bind, modOf_eq]
    cases d.head.evexB
    · simp [Parser.bind]
    · simp only [↓reduceIte, hm, Parser.bind, Bool.true_and]
      by_cases hmod : (m.toNat >>> 6 == 3) = true <;> simp [hmod, Parser.bind]
  | _ =>
    simp [When.holds, checkWhenWithModrm, DecodeM.head, DecodeM.state, DecodeM.dialect,
      DecodeM.in64BitMode, DecodeM.has, DecodeM.amd, bind, pure, Parser.bind]

theorem holds_of_checkWhenPure_some (d : DecodeState) (c : When) (b : Bool)
    (h : checkWhenPure d c = some b) :
    c.holds d = .ret (b, d) := by
  cases c with
  | w bit =>
    cases bit <;>
      simp_all [checkWhenPure, When.holds, WBit.holds, DecodeM.head, DecodeM.state,
        DecodeM.operand64, DecodeM.in64BitMode, DecodeM.dialect, bind, pure, Parser.bind]
  | digit n =>
    unfold checkWhenPure at h
    cases hm : d.head.modrm with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.some.injEq] at h
      subst h
      exact holds_of_modrm_some d m hm (.digit n)
  | modrm byte =>
    unfold checkWhenPure at h
    cases hm : d.head.modrm with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.some.injEq] at h
      subst h
      exact holds_of_modrm_some d m hm (.modrm byte)
  | register =>
    unfold checkWhenPure at h
    cases hm : d.head.modrm with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.some.injEq] at h
      subst h
      exact holds_of_modrm_some d m hm .register
  | memory =>
    unfold checkWhenPure at h
    cases hm : d.head.modrm with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.some.injEq] at h
      subst h
      exact holds_of_modrm_some d m hm .memory
  | lengthIn lengths =>
    unfold checkWhenPure at h
    cases hev : d.head.evexB with
    | false =>
      simp only [hev, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [When.holds, DecodeM.lengthCode, DecodeM.hasEmbeddedRounding, DecodeM.head,
        DecodeM.state, bind, pure, Parser.bind, hev, lengthCodeIn_eq]
    | true =>
      simp only [hev, ↓reduceIte] at h
      cases hm : d.head.modrm with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, Option.some.injEq] at h
        subst h
        simpa [checkWhenWithModrm, hev] using holds_of_modrm_some d m hm (.lengthIn lengths)
  | hasUnless512 f =>
    unfold checkWhenPure at h
    cases hev : d.head.evexB with
    | false =>
      simp only [hev, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [When.holds, DecodeM.lengthCode, DecodeM.hasEmbeddedRounding, DecodeM.head,
        DecodeM.state, DecodeM.has, DecodeM.dialect, bind, pure, Parser.bind, hev]
    | true =>
      simp only [hev, ↓reduceIte] at h
      cases hm : d.head.modrm with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, Option.some.injEq] at h
        subst h
        simpa [checkWhenWithModrm, hev] using holds_of_modrm_some d m hm (.hasUnless512 f)
  | _ =>
    simp_all [checkWhenPure, When.holds, DecodeM.head, DecodeM.state, DecodeM.dialect,
      DecodeM.in64BitMode, DecodeM.has, DecodeM.amd, bind, pure, Parser.bind]

theorem holds_of_checkWhenPure_none (d : DecodeState) (c : When)
    (h : checkWhenPure d c = none) :
    c.holds d = .next fun m =>
      let d' := { d with head := { d.head with modrm := some m } }
      .ret (checkWhenWithModrm d' m c, d') := by
  cases c with
  | w bit => cases bit <;> simp [checkWhenPure] at h
  | digit n =>
    unfold checkWhenPure at h
    cases hm : d.head.modrm with
    | some m => simp [hm] at h
    | none =>
      simp [When.holds, checkWhenWithModrm, DecodeM.modrm, DecodeM.head, DecodeM.state,
        DecodeM.parse, DecodeM.changeHead, DecodeM.change, Parser.byte, bind, pure, Parser.bind,
        hm, regOf_eq]
  | modrm byte =>
    unfold checkWhenPure at h
    cases hm : d.head.modrm with
    | some m => simp [hm] at h
    | none =>
      simp [When.holds, checkWhenWithModrm, DecodeM.modrm, DecodeM.head, DecodeM.state,
        DecodeM.parse, DecodeM.changeHead, DecodeM.change, Parser.byte, bind, pure, Parser.bind, hm]
  | register =>
    unfold checkWhenPure at h
    cases hm : d.head.modrm with
    | some m => simp [hm] at h
    | none =>
      simp [When.holds, checkWhenWithModrm, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
        DecodeM.state, DecodeM.parse, DecodeM.changeHead, DecodeM.change, Parser.byte, bind, pure,
        Parser.bind, hm, modOf_eq]
  | memory =>
    unfold checkWhenPure at h
    cases hm : d.head.modrm with
    | some m => simp [hm] at h
    | none =>
      simp [When.holds, checkWhenWithModrm, DecodeM.isRegister, DecodeM.modrm, DecodeM.head,
        DecodeM.state, DecodeM.parse, DecodeM.changeHead, DecodeM.change, Parser.byte, bind, pure,
        Parser.bind, hm, modOf_eq, bne]
  | lengthIn lengths =>
    unfold checkWhenPure at h
    cases hev : d.head.evexB with
    | false => simp [hev] at h
    | true =>
      simp only [hev, ↓reduceIte] at h
      cases hm : d.head.modrm with
      | some m => simp [hm] at h
      | none =>
        simp only [When.holds, checkWhenWithModrm, DecodeM.lengthCode, DecodeM.hasEmbeddedRounding,
          DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.parse,
          DecodeM.changeHead, DecodeM.change, Parser.byte, bind, pure, Parser.bind,
          hev, hm, modOf_eq, lengthCodeIn_eq, ↓reduceIte, Bool.true_and]
        congr 1; funext m
        by_cases hmod : (m.toNat >>> 6 == 3) = true <;> simp [hmod, Parser.bind]
  | hasUnless512 f =>
    unfold checkWhenPure at h
    cases hev : d.head.evexB with
    | false => simp [hev] at h
    | true =>
      simp only [hev, ↓reduceIte] at h
      cases hm : d.head.modrm with
      | some m => simp [hm] at h
      | none =>
        simp only [When.holds, checkWhenWithModrm, DecodeM.lengthCode, DecodeM.hasEmbeddedRounding,
          DecodeM.isRegister, DecodeM.modrm, DecodeM.head, DecodeM.state, DecodeM.has,
          DecodeM.dialect, DecodeM.parse, DecodeM.changeHead, DecodeM.change, Parser.byte,
          bind, pure, Parser.bind, hev, hm, modOf_eq, ↓reduceIte, Bool.true_and]
        congr 1; funext m
        by_cases hmod : (m.toNat >>> 6 == 3) = true <;> simp [hmod, Parser.bind]
  | _ => simp [checkWhenPure] at h

/-- Evaluate a list of conditions once ModRM `m` is known. -/
def checkCondsWithModrm (d : @& DecodeState) (m : Byte) (cs : @& List When) : Bool :=
  match cs with
  | [] => true
  | c :: rest => checkWhenWithModrm d m c && checkCondsWithModrm d m rest

theorem allHold_of_modrm_some (d : DecodeState) (m : Byte) (hm : d.head.modrm = some m)
    (cs : List When) :
    allHold cs d = .ret (checkCondsWithModrm d m cs, d) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold allHold checkCondsWithModrm
    dsimp only [bind, pure]
    rw [holds_of_modrm_some d m hm c]
    simp only [Parser.bind]
    cases checkWhenWithModrm d m c
    · rfl
    · simpa using ih

/-- Result of checking a condition list without allocating closures on pure paths. -/
inductive CondResult where
  | matched
  | failed
  | needModrm (cur : When) (rem : List When)

/-- Evaluate a condition list purely until all succeed, one fails, or ModRM must be fetched. -/
def checkConds (d : @& DecodeState) (cs : @& List When) : CondResult :=
  match cs with
  | [] => .matched
  | c :: rest =>
    match checkWhenPure d c with
    | some true => checkConds d rest
    | some false => .failed
    | none => .needModrm c rest

private theorem allHold_cons_of_pure {c : When} {d : DecodeState} {b : Bool}
    (hc : c.holds d = .ret (b, d)) (rest : List When) :
    allHold (c :: rest) d = if b then allHold rest d else .ret (false, d) := by
  conv => lhs; unfold allHold
  dsimp only [bind, pure]
  rw [hc]
  cases b <;> rfl

theorem allHold_of_checkConds (d : DecodeState) (cs : List When) :
    match checkConds d cs with
    | .matched => allHold cs d = .ret (true, d)
    | .failed => allHold cs d = .ret (false, d)
    | .needModrm c rem =>
      allHold cs d = .next fun m =>
        let d' := { d with head := { d.head with modrm := some m } }
        .ret (checkWhenWithModrm d' m c && checkCondsWithModrm d' m rem, d') := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold checkConds
    cases hc : checkWhenPure d c with
    | some b =>
      have hstep := allHold_cons_of_pure (holds_of_checkWhenPure_some d c b hc) rest
      cases b
      · simpa using hstep
      · dsimp only
        rw [hstep]
        simpa using ih
    | none =>
      dsimp only
      conv => lhs; unfold allHold
      dsimp only [bind, pure]
      rw [holds_of_checkWhenPure_none d c hc]
      simp only [Parser.bind]
      congr 1
      funext m
      let d' : DecodeState := { d with head := { d.head with modrm := some m } }
      cases hb : checkWhenWithModrm d' m c
      · rfl
      · simpa [d'] using allHold_of_modrm_some d' m rfl rest

/-- Allocation-free fused replacement for `read >>= fun i => allUsed i >>= fun _ => pure i`. -/
def finishAllUsed : Parser (Instr × DecodeState) → Parser (Instr × DecodeState)
  | p@(.ret (i, d)) =>
    match d.unused with
    | [] => p
    | [.z] =>
      if d.dialect.cpu.hasQuirk .amdEncodings then
        .mayReject (zeroingChoice i) (.ret (i, { d with unused := [] }))
      else .invalid
    | _ => .invalid
  | .invalid => .invalid
  | .tooLong => .tooLong
  | .unmodelled => .unmodelled
  | .mayReject c rest => .mayReject c (finishAllUsed rest)
  | .reserved c rest => .reserved c (finishAllUsed rest)
  | .next k => .next fun b => finishAllUsed (k b)

theorem finishAllUsed_eq (p : Parser (Instr × DecodeState)) :
    finishAllUsed p = p.bind fun x => (allUsed x.1 x.2).bind fun y => .ret (x.1, y.2) := by
  induction p with
  | ret x =>
    rcases x with ⟨i, d⟩
    unfold finishAllUsed allUsed
    simp only [Parser.bind, DecodeM.state, DecodeM.amdMayIgnore, DecodeM.amd, DecodeM.dialect,
      DecodeM.require, DecodeM.mayReject, DecodeM.consume, DecodeM.change, DecodeM.invalid,
      DecodeM.parse, bind, pure]
    cases hu : d.unused with
    | nil => rfl
    | cons f rest =>
      cases rest with
      | nil =>
        cases f with
        | z =>
          simp only [beq_self_eq_true, ↓reduceIte]
          cases d.dialect.cpu.hasQuirk .amdEncodings <;>
            simp [DecodeM.parse, Parser.bind, hu, List.filter]
        | _ => simp [DecodeM.parse, Parser.bind]
      | cons _ _ => simp [DecodeM.parse, Parser.bind]
  | invalid => rfl
  | tooLong => rfl
  | unmodelled => rfl
  | mayReject c rest ih =>
    simp only [finishAllUsed, Parser.bind, ih]
  | reserved c rest ih =>
    simp only [finishAllUsed, Parser.bind, ih]
  | next k ih =>
    simp only [finishAllUsed, Parser.bind]
    congr 1; funext b; exact ih b

/-- Cold helper to update `d.tuple` to `.unscaled` without unpacking `d` on the hot path. -/
@[noinline] def setTupleUnscaled (d : DecodeState) : DecodeState :=
  { d with tuple := .unscaled }

/-- Cold helper to update `d.tuple` without unpacking `d` when already equal. -/
@[noinline] def setTupleCold (d : DecodeState) (t : TupleType) : DecodeState :=
  { d with tuple := t }

/-- Update `d.tuple` without allocating a new `DecodeState` when already equal. -/
@[inline] def setTupleIfNeeded (d : DecodeState) (t : @& TupleType) : DecodeState :=
  if t == d.tuple then d else setTupleCold d t

/-- Cold helper to record the fetched ModRM byte in `DecodeState` without hoisting all
    25 `Head` field loads into hot dispatch functions. -/
@[noinline] def setModrmState (d : DecodeState) (m : Byte) : DecodeState :=
  { d with head := { d.head with modrm := some m } }

theorem setTupleIfNeeded_eq (d : DecodeState) (t : TupleType) :
    setTupleIfNeeded d t = { d with tuple := t } := by
  unfold setTupleIfNeeded setTupleCold
  split
  · rename_i h
    have heq : t = d.tuple := beq_iff_eq.mp h
    cases d
    simp_all
  · rfl

/-- Zero-allocation replacement for `X86.Decode.firstFit` WITHOUT trailing `allUsed` check
    (for callers that fuse `unused.isEmpty` at `.ret`). Borrows `cs` from static tables. -/
def fastFirstFitRaw (cs : @& List (Variant × DecodeM Instr)) (d : DecodeState) :
    Parser (Instr × DecodeState) :=
  match cs with
  | [] => .invalid
  | (v, read) :: rest =>
    match checkConds d v.conditions with
    | .matched => read (setTupleIfNeeded d v.tuple)
    | .failed => fastFirstFitRaw rest d
    | .needModrm c rem =>
      .next fun m =>
        let d' := setModrmState d m
        if checkWhenWithModrm d' m c && checkCondsWithModrm d' m rem then
          read (setTupleIfNeeded d' v.tuple)
        else
          fastFirstFitRaw rest d'

theorem finishAllUsed_fastFirstFitRaw (cs : List (Variant × DecodeM Instr)) (d : DecodeState) :
    finishAllUsed (fastFirstFitRaw cs d) = X86.Decode.firstFit cs d := by
  induction cs generalizing d with
  | nil => rfl
  | cons vr rest ih =>
    rcases vr with ⟨v, read⟩
    unfold fastFirstFitRaw X86.Decode.firstFit
    dsimp only [bind, pure, DecodeM.change]
    have hcond := allHold_of_checkConds d v.conditions
    cases hres : checkConds d v.conditions with
    | matched =>
      rw [hres] at hcond
      dsimp only at hcond
      rw [hcond]
      simp only [Parser.bind, setTupleIfNeeded_eq, finishAllUsed_eq]
    | failed =>
      rw [hres] at hcond
      dsimp only at hcond
      rw [hcond]
      simp only [Parser.bind]
      exact ih d
    | needModrm c rem =>
      rw [hres] at hcond
      dsimp only at hcond
      rw [hcond]
      simp only [Parser.bind, finishAllUsed, setModrmState]
      congr 1
      funext m
      let d' : DecodeState := { d with head := { d.head with modrm := some m } }
      by_cases hb : (checkWhenWithModrm d' m c && checkCondsWithModrm d' m rem) = true
      · simp only [d'] at hb
        simp only [hb, ↓reduceIte, setTupleIfNeeded_eq, finishAllUsed_eq]
      · simp only [d'] at hb
        have hbf : (checkWhenWithModrm { d with head := { d.head with modrm := some m } } m c &&
            checkCondsWithModrm { d with head := { d.head with modrm := some m } } m rem) = false :=
          Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ih d'

/-- Zero-allocation replacement for `X86.Decode.firstFit`. -/
def fastFirstFit (cs : @& List (Variant × DecodeM Instr)) : DecodeM Instr := fun d =>
  finishAllUsed (fastFirstFitRaw cs d)

theorem fastFirstFit_eq (cs : List (Variant × DecodeM Instr)) :
    fastFirstFit cs = X86.Decode.firstFit cs := by
  funext d
  exact finishAllUsed_fastFirstFitRaw cs d

/-! ### Compiled Multi-Level Dispatch Tree (`byMandatory` → `byDigit` → `LeafDispatch`) -/

/-- Leaf dispatch node (either empty, single unconditional unscaled reader, or fast list scan). -/
inductive LeafDispatch where
  | empty
  | directUnscaled (read : DecodeM Instr)
  | list (entries : List (Variant × DecodeM Instr))

/-- Compact 8-way ModRM `/digit` table (boxed once so `.next` closures capture 1 static pointer). -/
structure DigitTable where
  s0 : LeafDispatch
  s1 : LeafDispatch
  s2 : LeafDispatch
  s3 : LeafDispatch
  s4 : LeafDispatch
  s5 : LeafDispatch
  s6 : LeafDispatch
  s7 : LeafDispatch

/-- Flat second-level dispatch node (no `.leaf` indirection). -/
inductive DigitOrLeaf where
  | empty
  | directUnscaled (read : DecodeM Instr)
  | list (entries : List (Variant × DecodeM Instr))
  | byDigit (dt : DigitTable)

/-- Flat top-level dispatch node (no `.core`/`.leaf` indirection; direct tag switch). -/
inductive DispatchEntry where
  | empty
  | directUnscaled (read : DecodeM Instr)
  | list (entries : List (Variant × DecodeM Instr))
  | byDigit (dt : DigitTable)
  | byMandatory (np p66 pF3 pF2 : DigitOrLeaf)

/-- Run a `LeafDispatch` without `finishAllUsed`, borrowing `e` from static tables. -/
@[noinline] def runLeafRaw (e : @& LeafDispatch) (d : DecodeState) :
    Parser (Instr × DecodeState) :=
  match e with
  | .empty => .invalid
  | .directUnscaled read =>
    let d' := match d.tuple with
      | .bytes 1 => d
      | _ => setTupleUnscaled d
    read d'
  | .list entries => fastFirstFitRaw entries d

/-- Pick one of the 8 `/digit` slots given ModRM byte `m`. -/
@[noinline] def pickDigitRaw (dt : @& DigitTable) (m : Byte) (d : DecodeState) :
    Parser (Instr × DecodeState) :=
  match (m.toNat >>> 3) &&& 7 with
  | 0 => runLeafRaw dt.s0 d
  | 1 => runLeafRaw dt.s1 d
  | 2 => runLeafRaw dt.s2 d
  | 3 => runLeafRaw dt.s3 d
  | 4 => runLeafRaw dt.s4 d
  | 5 => runLeafRaw dt.s5 d
  | 6 => runLeafRaw dt.s6 d
  | _ => runLeafRaw dt.s7 d

/-- Run an 8-way `/digit` dispatch without `finishAllUsed`, borrowing `dt`. -/
@[noinline] def runByDigitRaw (dt : @& DigitTable) (d : DecodeState) :
    Parser (Instr × DecodeState) :=
  match d.head.modrm with
  | some m => pickDigitRaw dt m d
  | none => .next fun m => pickDigitRaw dt m (setModrmState d m)

/-- Run a `DigitOrLeaf` without `finishAllUsed`, borrowing `e`. -/
@[noinline] def runDigitOrLeafRaw (e : @& DigitOrLeaf) (d : DecodeState) :
    Parser (Instr × DecodeState) :=
  match e with
  | .empty => .invalid
  | .directUnscaled read =>
    let d' := match d.tuple with
      | .bytes 1 => d
      | _ => setTupleUnscaled d
    read d'
  | .list entries => fastFirstFitRaw entries d
  | .byDigit dt => runByDigitRaw dt d

/-- Run a `byMandatory` dispatch without `finishAllUsed`, borrowing all 4 sub-entries. -/
@[noinline] def runByMandatoryRaw (np p66 pF3 pF2 : @& DigitOrLeaf) (d : DecodeState) :
    Parser (Instr × DecodeState) :=
  match d.head.mandatory with
  | .np => runDigitOrLeafRaw np d
  | .p66 => runDigitOrLeafRaw p66 d
  | .pF3 => runDigitOrLeafRaw pF3 d
  | .pF2 => runDigitOrLeafRaw pF2 d

/-- Run a compiled `DispatchEntry` without `finishAllUsed`, borrowing `e` (zero RC ops on
    the static table entry and zero `Head` unpacking on the hot `.directUnscaled` path). -/
@[noinline] def runDispatchEntryRaw (e : @& DispatchEntry) (d : DecodeState) :
    Parser (Instr × DecodeState) :=
  match e with
  | .empty => .invalid
  | .directUnscaled read =>
    let d' := match d.tuple with
      | .bytes 1 => d
      | _ => setTupleUnscaled d
    read d'
  | .list entries => fastFirstFitRaw entries d
  | .byDigit dt => runByDigitRaw dt d
  | .byMandatory np p66 pF3 pF2 => runByMandatoryRaw np p66 pF3 pF2 d

/-- Run a `LeafDispatch` with `finishAllUsed`. -/
def runLeaf (e : @& LeafDispatch) : DecodeM Instr := fun d =>
  finishAllUsed (runLeafRaw e d)

/-- Run a `DigitOrLeaf` with `finishAllUsed`. -/
def runDigitOrLeaf (e : @& DigitOrLeaf) : DecodeM Instr := fun d =>
  finishAllUsed (runDigitOrLeafRaw e d)

/-- Run a `DispatchEntry` with `finishAllUsed`. -/
def runDispatchEntry (e : @& DispatchEntry) : DecodeM Instr := fun d =>
  finishAllUsed (runDispatchEntryRaw e d)

/-- Whether a `When` condition never fetches `modrm` for any `DecodeState`. -/
def isAlwaysPure : When → Bool
  | .mandatory _ | .noRep | .w _ | .rexB | .locked | .rex2 | .noRex2 | .apx
  | .only64 | .not64 | .has _ | .avx10v2 | .avx10Aux | .amd | .intel => true
  | .digit _ | .modrm _ | .register | .memory | .lengthIn _ | .hasUnless512 _ => false

private theorem holds_isAlwaysPure (c : When) (hp : isAlwaysPure c = true) (d : DecodeState) :
    ∃ b : Bool, c.holds d = .ret (b, d) := by
  cases c with
  | w bit =>
    cases bit <;> exact ⟨_, holds_of_checkWhenPure_some d _ _ rfl⟩
  | digit _ | modrm _ | register | memory | lengthIn _ | hasUnless512 _ =>
    simp [isAlwaysPure] at hp
  | mandatory _ | noRep | rexB | locked | rex2 | noRex2 | apx | only64 | not64
  | has _ | avx10v2 | avx10Aux | amd | intel =>
    exact ⟨_, holds_of_checkWhenPure_some d _ _ rfl⟩

/-- Strip unconditional `.w .wig` from the leading pure prefix of a condition list. -/
def stripWig : List When → List When
  | [] => []
  | c :: rest =>
    if c == .w .wig then stripWig rest
    else if isAlwaysPure c then c :: stripWig rest
    else c :: rest

theorem allHold_stripWig (cs : List When) (d : DecodeState) :
    allHold (stripWig cs) d = allHold cs d := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold stripWig
    cases hwig : (c == .w .wig)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hp : isAlwaysPure c with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rcases holds_isAlwaysPure c hp d with ⟨b, hb⟩
        rw [allHold_cons_of_pure hb (stripWig rest), allHold_cons_of_pure hb rest, ih]
    · simp only [↓reduceIte]
      have hceq : c = .w .wig := beq_iff_eq.mp hwig
      subst hceq
      have hstep : allHold (.w .wig :: rest) d = allHold rest d :=
        allHold_cons_of_pure (b := true) rfl rest
      rw [hstep, ih]

/-- Simplify a variant's leading pure conditions for a known `MandatoryPrefix` `mp`.
    Returns `none` iff the variant is guaranteed to fail without reading `modrm`. -/
def simplifyCondsMand (mp : MandatoryPrefix) : List When → Option (List When)
  | [] => some []
  | c :: rest =>
    match c with
    | .w .wig => simplifyCondsMand mp rest
    | .mandatory p => if p == mp then simplifyCondsMand mp rest else none
    | _ =>
      if isAlwaysPure c then
        (simplifyCondsMand mp rest).map (c :: ·)
      else
        some (c :: rest)

private theorem allHold_simplifyCondsMand_step (c : When) (rest : List When)
    (d : DecodeState) (hp : isAlwaysPure c = true) (res : Option (List When))
    (ih : match res with
          | none => allHold rest d = .ret (false, d)
          | some cs' => allHold cs' d = allHold rest d) :
    match res.map (c :: ·) with
    | none => allHold (c :: rest) d = .ret (false, d)
    | some cs' => allHold cs' d = allHold (c :: rest) d := by
  rcases holds_isAlwaysPure c hp d with ⟨b, hb⟩
  cases res with
  | none =>
    dsimp only [Option.map] at ih ⊢
    rw [allHold_cons_of_pure hb rest]
    cases b
    · rfl
    · simpa using ih
  | some rest' =>
    dsimp only [Option.map] at ih ⊢
    rw [allHold_cons_of_pure hb rest', allHold_cons_of_pure hb rest, ih]

theorem allHold_simplifyCondsMand (mp : MandatoryPrefix) (cs : List When)
    (d : DecodeState) (hmp : d.head.mandatory = mp) :
    match simplifyCondsMand mp cs with
    | none => allHold cs d = .ret (false, d)
    | some cs' => allHold cs' d = allHold cs d := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold simplifyCondsMand
    cases c with
    | w bit =>
      cases bit
      · have hstep : allHold (.w .wig :: rest) d = allHold rest d :=
          allHold_cons_of_pure (b := true) rfl rest
        rw [hstep]; exact ih
      · exact allHold_simplifyCondsMand_step (.w .w0) rest d rfl _ ih
      · exact allHold_simplifyCondsMand_step (.w .w1) rest d rfl _ ih
      · exact allHold_simplifyCondsMand_step (.w .size32) rest d rfl _ ih
      · exact allHold_simplifyCondsMand_step (.w .size64) rest d rfl _ ih
    | mandatory p =>
      cases hp : (p == mp)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have hne : (d.head.mandatory == p) = false := by
          rw [hmp]
          cases hb : (mp == p)
          · rfl
          · exfalso
            have : (p == mp) = true := beq_iff_eq.mpr (beq_iff_eq.mp hb).symm
            rw [this] at hp; cases hp
        have hholds : (When.mandatory p).holds d = .ret (false, d) := by
          simp [When.holds, DecodeM.head, DecodeM.state, bind, pure, Parser.bind, hne]
        simpa using allHold_cons_of_pure hholds rest
      · simp only [hp, ↓reduceIte]
        have heq : (d.head.mandatory == p) = true := by
          rw [hmp, beq_iff_eq]; exact (beq_iff_eq.mp hp).symm
        have hholds : (When.mandatory p).holds d = .ret (true, d) := by
          simp [When.holds, DecodeM.head, DecodeM.state, bind, pure, Parser.bind, heq]
        have hstep : allHold (.mandatory p :: rest) d = allHold rest d := by
          simpa using allHold_cons_of_pure hholds rest
        rw [hstep]; exact ih
    | _ =>
      dsimp only
      cases hp : isAlwaysPure _ with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact allHold_simplifyCondsMand_step _ rest d hp _ ih

/-- Filter and simplify a candidate list for a known `MandatoryPrefix` `mp`. -/
def filterMandatory (mp : MandatoryPrefix) :
    List (Variant × DecodeM Instr) → List (Variant × DecodeM Instr)
  | [] => []
  | (v, read) :: rest =>
    match simplifyCondsMand mp v.conditions with
    | none => filterMandatory mp rest
    | some cs' => ({ v with conditions := cs' }, read) :: filterMandatory mp rest

theorem firstFit_filterMandatory (mp : MandatoryPrefix)
    (cs : List (Variant × DecodeM Instr)) (d : DecodeState) (hmp : d.head.mandatory = mp) :
    firstFit (filterMandatory mp cs) d = firstFit cs d := by
  induction cs generalizing d with
  | nil => rfl
  | cons vr rest ih =>
    rcases vr with ⟨v, read⟩
    unfold filterMandatory
    have hsm := allHold_simplifyCondsMand mp v.conditions d hmp
    cases h : simplifyCondsMand mp v.conditions with
    | none =>
      rw [h] at hsm
      dsimp only at hsm
      conv => rhs; unfold firstFit
      dsimp only [bind, pure]
      rw [hsm]
      simp only [Parser.bind]
      exact ih d hmp
    | some cs' =>
      rw [h] at hsm
      dsimp only at hsm
      simp only [firstFit, bind, pure]
      rw [hsm]
      have hcond := allHold_of_checkConds d v.conditions
      cases hres : checkConds d v.conditions with
      | matched =>
        rw [hres] at hcond; dsimp only at hcond; rw [hcond]; rfl
      | failed =>
        rw [hres] at hcond; dsimp only at hcond; rw [hcond]
        simp only [Parser.bind]
        exact ih d hmp
      | needModrm c rem =>
        rw [hres] at hcond; dsimp only at hcond; rw [hcond]
        simp only [Parser.bind]
        congr 1; funext m
        let d' : DecodeState := { d with head := { d.head with modrm := some m } }
        have hmp' : d'.head.mandatory = mp := by
          unfold Head.mandatory at hmp ⊢; exact hmp
        cases checkWhenWithModrm d' m c && checkCondsWithModrm d' m rem
        · exact ih d' hmp'
        · rfl

/-- Compile a candidate list into a `LeafDispatch`. -/
def compileLeaf (cs : List (Variant × DecodeM Instr)) : LeafDispatch :=
  let cs := cs.map fun (v, r) => ({ v with conditions := stripWig v.conditions }, r)
  match cs with
  | [] => .empty
  | [(v, read)] =>
    if v.conditions.isEmpty && v.tuple == .unscaled then .directUnscaled read
    else .list [(v, read)]
  | _ => .list cs

private theorem firstFit_stripWig_map (cs : List (Variant × DecodeM Instr)) (d : DecodeState) :
    firstFit (cs.map fun (v, r) => ({ v with conditions := stripWig v.conditions }, r)) d =
      firstFit cs d := by
  induction cs generalizing d with
  | nil => rfl
  | cons vr rest ih =>
    rcases vr with ⟨v, read⟩
    simp only [List.map_cons, firstFit, bind, pure, allHold_stripWig]
    have hcond := allHold_of_checkConds d v.conditions
    cases hres : checkConds d v.conditions with
    | matched =>
      rw [hres] at hcond; dsimp only at hcond; rw [hcond]; rfl
    | failed =>
      rw [hres] at hcond; dsimp only at hcond; rw [hcond]
      simp only [Parser.bind]; exact ih d
    | needModrm c rem =>
      rw [hres] at hcond; dsimp only at hcond; rw [hcond]
      simp only [Parser.bind]; congr 1; funext m
      cases checkWhenWithModrm { d with head := { d.head with modrm := some m } } m c &&
          checkCondsWithModrm { d with head := { d.head with modrm := some m } } m rem
      · exact ih _
      · rfl

theorem runLeaf_compileLeaf (cs : List (Variant × DecodeM Instr)) (d : DecodeState) :
    runLeaf (compileLeaf cs) d = firstFit cs d := by
  unfold compileLeaf
  rw [← firstFit_stripWig_map cs d]
  generalize cs.map (fun (v, r) => ({ v with conditions := stripWig v.conditions }, r)) = ls
  match ls with
  | [] => rfl
  | [(v, read)] =>
    dsimp only
    cases hc : (v.conditions.isEmpty && v.tuple == .unscaled)
    · simp only [Bool.false_eq_true, ↓reduceIte, runLeaf, runLeafRaw]
      exact finishAllUsed_fastFirstFitRaw [(v, read)] d
    · simp only [↓reduceIte, runLeaf, runLeafRaw]
      have ⟨hcond, htup⟩ := Bool.and_eq_true_iff.mp hc
      have hnil : v.conditions = [] := List.isEmpty_iff.mp hcond
      have htupeq : v.tuple = .unscaled := beq_iff_eq.mp htup
      have hd' : (match d.tuple with | .bytes 1 => d | _ => setTupleUnscaled d) =
          { d with tuple := v.tuple } := by
        rw [htupeq]
        unfold setTupleUnscaled
        cases d with
        | mk dia hd tup addr un =>
          cases tup with
          | bytes n =>
            rcases n with _ | _ | _ <;> rfl
          | _ => rfl
      rw [hd', finishAllUsed_eq]
      simp [firstFit, hnil, allHold, DecodeM.change, bind, pure, Parser.bind]
  | x :: y :: rest =>
    dsimp only [runLeaf, runLeafRaw]
    exact finishAllUsed_fastFirstFitRaw (x :: y :: rest) d

/-- Check whether every candidate in a non-empty list starts with `.digit k` (`k < 8`). -/
def allStartWithDigit : List (Variant × DecodeM Instr) → Bool
  | [] => false
  | cs => cs.all fun (v, _) =>
    match v.conditions with
    | .digit k :: _ => k <ᵇ 8
    | _ => false

/-- Keep candidates whose leading `.digit k` matches `dg`, stripping that `.digit k`. -/
def filterDigit (dg : Nat) :
    List (Variant × DecodeM Instr) → List (Variant × DecodeM Instr)
  | [] => []
  | (v, read) :: rest =>
    match v.conditions with
    | .digit k :: rem =>
      if k == dg then ({ v with conditions := rem }, read) :: filterDigit dg rest
      else filterDigit dg rest
    | _ => (v, read) :: filterDigit dg rest

private theorem firstFit_filterDigit (dg : Nat) (cs : List (Variant × DecodeM Instr))
    (d : DecodeState) (m : Byte) (hm : d.head.modrm = some m)
    (hdg : ((m.toNat >>> 3) &&& 7) = dg) :
    firstFit (filterDigit dg cs) d = firstFit cs d := by
  induction cs with
  | nil => rfl
  | cons vr rest ih =>
    rcases vr with ⟨v, read⟩
    have hallAll := allHold_of_modrm_some d m hm v.conditions
    unfold filterDigit
    cases hcs : v.conditions with
    | nil =>
      simp only [firstFit, bind, pure, allHold, Parser.bind, hcs]
    | cons c rem =>
      cases c with
      | digit k =>
        have hholds : (When.digit k).holds d = .ret (dg == k, d) := by
          have := holds_of_modrm_some d m hm (.digit k)
          simpa [checkWhenWithModrm, hdg] using this
        cases hk : (k == dg)
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          have hdgk : (dg == k) = false := by
            cases hb : (dg == k)
            · rfl
            · exfalso
              have : (k == dg) = true := beq_iff_eq.mpr (beq_iff_eq.mp hb).symm
              rw [this] at hk; cases hk
          have hall : allHold (.digit k :: rem) d = .ret (false, d) :=
            allHold_cons_of_pure (b := false) (by simpa [hdgk] using hholds) rem
          conv => rhs; unfold firstFit
          dsimp only [bind, pure]
          rw [hcs, hall]
          simp only [Parser.bind]
          exact ih
        · simp only [hk, ↓reduceIte]
          have hdgk : (dg == k) = true := by
            rw [beq_iff_eq]; exact (beq_iff_eq.mp hk).symm
          have hall : allHold (.digit k :: rem) d = allHold rem d := by
            simpa using allHold_cons_of_pure (b := true) (by simpa [hdgk] using hholds) rem
          simp only [firstFit, bind, pure, hcs, hall]
          have hrem := allHold_of_modrm_some d m hm rem
          rw [hrem]
          cases checkCondsWithModrm d m rem
          · simp only [Parser.bind]; exact ih
          · rfl
      | _ =>
        simp only [firstFit, bind, pure]
        rw [hallAll]
        cases checkCondsWithModrm d m v.conditions
        · simp only [Parser.bind]; exact ih
        · rfl

/-- Embed a `LeafDispatch` flatly into `DigitOrLeaf`. -/
def leafToDigitOrLeaf : LeafDispatch → DigitOrLeaf
  | .empty => .empty
  | .directUnscaled read => .directUnscaled read
  | .list entries => .list entries

private theorem runDigitOrLeafRaw_leaf (e : LeafDispatch) (d : DecodeState) :
    runDigitOrLeafRaw (leafToDigitOrLeaf e) d = runLeafRaw e d := by
  cases e <;> rfl

/-- Compile a candidate list into a flat `DigitOrLeaf` (emitting O(1) 8-way `/digit` dispatch
    whenever all variants start with `.digit k`). -/
def compileDigitOrLeaf (cs : List (Variant × DecodeM Instr)) : DigitOrLeaf :=
  if allStartWithDigit cs then
    .byDigit ⟨
      compileLeaf (filterDigit 0 cs),
      compileLeaf (filterDigit 1 cs),
      compileLeaf (filterDigit 2 cs),
      compileLeaf (filterDigit 3 cs),
      compileLeaf (filterDigit 4 cs),
      compileLeaf (filterDigit 5 cs),
      compileLeaf (filterDigit 6 cs),
      compileLeaf (filterDigit 7 cs)⟩
  else
    leafToDigitOrLeaf (compileLeaf cs)

private theorem firstFit_head_digit_none (v : Variant) (read : DecodeM Instr)
    (rest : List (Variant × DecodeM Instr)) (k : Nat) (rem : List When)
    (hvc : v.conditions = .digit k :: rem)
    (d : DecodeState) (hnone : d.head.modrm = none) :
    firstFit ((v, read) :: rest) d =
      .next fun m => firstFit ((v, read) :: rest) { d with head := { d.head with modrm := some m } } := by
  have h1 : checkWhenPure d (.digit k) = none := by
    simp [checkWhenPure, hnone]
  have hholds := holds_of_checkWhenPure_none d (.digit k) h1
  conv => lhs; unfold firstFit
  dsimp only [bind, pure]
  rw [hvc]
  conv => lhs; arg 1; unfold allHold
  dsimp only [bind, pure]
  rw [hholds]
  simp only [Parser.bind]
  congr 1
  funext m
  let d' : DecodeState := { d with head := { d.head with modrm := some m } }
  have hholds' : (When.digit k).holds d' = .ret (checkWhenWithModrm d' m (.digit k), d') :=
    holds_of_modrm_some d' m rfl (.digit k)
  conv => rhs; unfold firstFit
  dsimp only [bind, pure]
  rw [hvc]
  conv => rhs; arg 1; unfold allHold
  dsimp only [bind, pure]
  rw [hholds']
  rfl

private theorem digit_mod8_lt (m : Byte) : ((m.toNat >>> 3) &&& 7) < 8 := by
  have h : (m.toNat >>> 3) &&& 7 = (m.toNat >>> 3) % 8 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (m.toNat >>> 3) 3
  omega

theorem runDigitOrLeaf_compileDigitOrLeaf (cs : List (Variant × DecodeM Instr)) (d : DecodeState) :
    runDigitOrLeaf (compileDigitOrLeaf cs) d = firstFit cs d := by
  unfold compileDigitOrLeaf runDigitOrLeaf
  cases had : allStartWithDigit cs
  · simp only [Bool.false_eq_true, ↓reduceIte, runDigitOrLeafRaw_leaf]
    exact runLeaf_compileLeaf cs d
  · simp only [↓reduceIte, runDigitOrLeafRaw, runByDigitRaw]
    have hpick : ∀ (m : Byte) (st : DecodeState), st.head.modrm = some m →
        finishAllUsed (pickDigitRaw ⟨
          compileLeaf (filterDigit 0 cs),
          compileLeaf (filterDigit 1 cs),
          compileLeaf (filterDigit 2 cs),
          compileLeaf (filterDigit 3 cs),
          compileLeaf (filterDigit 4 cs),
          compileLeaf (filterDigit 5 cs),
          compileLeaf (filterDigit 6 cs),
          compileLeaf (filterDigit 7 cs)⟩ m st) = firstFit cs st := by
      intro m st hm
      unfold pickDigitRaw
      dsimp only
      have hlt := digit_mod8_lt m
      generalize hdg : ((m.toNat >>> 3) &&& 7) = dg at hlt ⊢
      rcases dg with _ | _ | _ | _ | _ | _ | _ | _ | n
      · simp only; exact (runLeaf_compileLeaf (filterDigit 0 cs) st).trans (firstFit_filterDigit 0 cs st m hm hdg)
      · simp only; exact (runLeaf_compileLeaf (filterDigit 1 cs) st).trans (firstFit_filterDigit 1 cs st m hm hdg)
      · simp only; exact (runLeaf_compileLeaf (filterDigit 2 cs) st).trans (firstFit_filterDigit 2 cs st m hm hdg)
      · simp only; exact (runLeaf_compileLeaf (filterDigit 3 cs) st).trans (firstFit_filterDigit 3 cs st m hm hdg)
      · simp only; exact (runLeaf_compileLeaf (filterDigit 4 cs) st).trans (firstFit_filterDigit 4 cs st m hm hdg)
      · simp only; exact (runLeaf_compileLeaf (filterDigit 5 cs) st).trans (firstFit_filterDigit 5 cs st m hm hdg)
      · simp only; exact (runLeaf_compileLeaf (filterDigit 6 cs) st).trans (firstFit_filterDigit 6 cs st m hm hdg)
      · simp only; exact (runLeaf_compileLeaf (filterDigit 7 cs) st).trans (firstFit_filterDigit 7 cs st m hm hdg)
      · omega
    cases hm : d.head.modrm with
    | some m => exact hpick m d hm
    | none =>
      dsimp only [finishAllUsed, setModrmState]
      cases cs with
      | nil => simp [allStartWithDigit] at had
      | cons vr rest =>
        rcases vr with ⟨v, read⟩
        simp only [allStartWithDigit, List.all_cons, Bool.and_eq_true] at had
        cases hvc : v.conditions with
        | nil => simp [hvc] at had
        | cons c rem =>
          cases c with
          | digit k =>
            rw [firstFit_head_digit_none v read rest k rem hvc d hm]
            congr 1; funext m
            exact hpick m { d with head := { d.head with modrm := some m } } rfl
          | _ => simp [hvc] at had

/-- Embed a `DigitOrLeaf` flatly into `DispatchEntry`. -/
def digitOrLeafToEntry : DigitOrLeaf → DispatchEntry
  | .empty => .empty
  | .directUnscaled read => .directUnscaled read
  | .list entries => .list entries
  | .byDigit dt => .byDigit dt

private theorem runDispatchEntryRaw_digitOrLeaf (e : DigitOrLeaf) (d : DecodeState) :
    runDispatchEntryRaw (digitOrLeafToEntry e) d = runDigitOrLeafRaw e d := by
  cases e <;> rfl

/-- Check whether any variant has `.mandatory _` in its leading pure condition prefix. -/
def hasPureMandatory : List When → Bool
  | [] => false
  | .mandatory _ :: _ => true
  | c :: rest => if isAlwaysPure c then hasPureMandatory rest else false

def anyHasPureMandatory (cs : List (Variant × DecodeM Instr)) : Bool :=
  cs.any fun (v, _) => hasPureMandatory v.conditions

/-- Compile a candidate list into a flat `DispatchEntry` (`byMandatory` → `byDigit` → `LeafDispatch`). -/
def compileEntry (cs : List (Variant × DecodeM Instr)) : DispatchEntry :=
  if anyHasPureMandatory cs then
    .byMandatory
      (compileDigitOrLeaf (filterMandatory .np cs))
      (compileDigitOrLeaf (filterMandatory .p66 cs))
      (compileDigitOrLeaf (filterMandatory .pF3 cs))
      (compileDigitOrLeaf (filterMandatory .pF2 cs))
  else
    digitOrLeafToEntry (compileDigitOrLeaf cs)

theorem runDispatchEntry_compileEntry (cs : List (Variant × DecodeM Instr)) (d : DecodeState) :
    runDispatchEntry (compileEntry cs) d = firstFit cs d := by
  unfold compileEntry runDispatchEntry
  cases hm : anyHasPureMandatory cs
  · simp only [Bool.false_eq_true, ↓reduceIte, runDispatchEntryRaw_digitOrLeaf]
    exact runDigitOrLeaf_compileDigitOrLeaf cs d
  · simp only [↓reduceIte, runDispatchEntryRaw, runByMandatoryRaw]
    cases hmp : d.head.mandatory with
    | np =>
      dsimp only
      exact (runDigitOrLeaf_compileDigitOrLeaf _ d).trans (firstFit_filterMandatory .np cs d hmp)
    | p66 =>
      dsimp only
      exact (runDigitOrLeaf_compileDigitOrLeaf _ d).trans (firstFit_filterMandatory .p66 cs d hmp)
    | pF3 =>
      dsimp only
      exact (runDigitOrLeaf_compileDigitOrLeaf _ d).trans (firstFit_filterMandatory .pF3 cs d hmp)
    | pF2 =>
      dsimp only
      exact (runDigitOrLeaf_compileDigitOrLeaf _ d).trans (firstFit_filterMandatory .pF2 cs d hmp)

/-- Precomputed 6144-entry compiled dispatch table for arbitrary `Dialect` (computed once at startup). -/
def dispatchTable : Array DispatchEntry :=
  candTable.map compileEntry

theorem dispatchTable_size : dispatchTable.size = tableSize := by
  unfold dispatchTable
  rw [Array.size_map, candTable_size]

private theorem idx_leg_lt (slot op : Nat) (hs : slot < 8) (ho : op < 256) :
    slot * 256 + op < tableSize := by unfold tableSize; omega

private theorem idx_vex_lt (slot op : Nat) (hs : slot < 8) (ho : op < 256) :
    2048 + slot * 256 + op < tableSize := by unfold tableSize; omega

private theorem idx_evex_lt (slot op : Nat) (hs : slot < 8) (ho : op < 256) :
    4096 + slot * 256 + op < tableSize := by unfold tableSize; omega

/-- Compute the flat `0..6143` table index from `(h.encoding, h.map, h.opcode)` (reading only
    those 3 fields of `Head`), or `tableSize` (`6144`) if `h.map` is outside the 8 known slots. -/
@[inline] def computeDispatchIdx (h : @& Head) : Nat :=
  match h.encoding with
  | .legacy =>
    match h.map with
    | 0 => h.opcode.toNat
    | 1 => 256 + h.opcode.toNat
    | 2 => 512 + h.opcode.toNat
    | 3 => 768 + h.opcode.toNat
    | m =>
      let slot := mapToSlot m
      if slot < 8 then slot * 256 + h.opcode.toNat else tableSize
  | .vex =>
    let slot := mapToSlot h.map
    if slot < 8 then 2048 + slot * 256 + h.opcode.toNat else tableSize
  | .evex =>
    let slot := mapToSlot h.map
    if slot < 8 then 4096 + slot * 256 + h.opcode.toNat else tableSize

private theorem computeDispatchIdx_eq (h : Head) :
    computeDispatchIdx h =
      if mapToSlot h.map < 8 then tableIdx h.encoding (mapToSlot h.map) h.opcode.toNat
      else tableSize := by
  unfold computeDispatchIdx
  cases h.encoding with
  | legacy =>
    dsimp only
    rcases hm : h.map with _ | _ | _ | _ | m4
    · have hms : mapToSlot 0 = 0 := rfl
      have hlt : (0 : Nat) < 8 := by omega
      simp only [hms, hlt, ↓reduceIte, tableIdx, encIdx, Nat.zero_mul, Nat.zero_add]
    · have hms : mapToSlot 1 = 1 := rfl
      have hlt : (1 : Nat) < 8 := by omega
      simp only [hms, hlt, ↓reduceIte, tableIdx, encIdx, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    · have hms : mapToSlot 2 = 2 := rfl
      have hlt : (2 : Nat) < 8 := by omega
      simp only [hms, hlt, ↓reduceIte, tableIdx, encIdx, Nat.zero_mul, Nat.zero_add]
    · have hms : mapToSlot 3 = 3 := rfl
      have hlt : (3 : Nat) < 8 := by omega
      simp only [hms, hlt, ↓reduceIte, tableIdx, encIdx, Nat.zero_mul, Nat.zero_add]
    · by_cases hs : mapToSlot (m4 + 4) < 8
      · simp only [hs, ↓reduceIte, tableIdx, encIdx, Nat.zero_mul, Nat.zero_add]
      · simp only [hs, ↓reduceIte]
  | vex =>
    dsimp only
    by_cases hs : mapToSlot h.map < 8
    · simp only [hs, ↓reduceIte, tableIdx, encIdx, Nat.one_mul]
    · simp only [hs, ↓reduceIte]
  | evex =>
    dsimp only
    by_cases hs : mapToSlot h.map < 8
    · simp only [hs, ↓reduceIte, tableIdx, encIdx]
    · simp only [hs, ↓reduceIte]

/-- Compact O(1) raw dispatch lookup over a 6144-entry `Array DispatchEntry` (borrows `tbl` and
    the fetched `DispatchEntry` with zero RC churn; omits `finishAllUsed`). -/
@[inline] def runDispatchTableRaw (tbl : @& Array DispatchEntry) (htbl : tbl.size = tableSize) :
    DecodeM Instr := fun d =>
  let idx := computeDispatchIdx d.head
  if hi : idx < tableSize then
    runDispatchEntryRaw (tbl[idx]'(by rw [htbl]; exact hi)) d
  else .invalid

/-- Compact O(1) dispatch lookup with `finishAllUsed`. -/
@[inline] def runDispatchTable (tbl : @& Array DispatchEntry) (htbl : tbl.size = tableSize) :
    DecodeM Instr := fun d =>
  finishAllUsed (runDispatchTableRaw tbl htbl d)

/-- O(1) raw compiled dispatch replacement for `X86.Decode.byLine` (without `finishAllUsed`,
    for callers that fuse `unused.isEmpty` at `.ret`). -/
def fastByLineRaw : DecodeM Instr :=
  runDispatchTableRaw dispatchTable dispatchTable_size

/-- O(1) compiled dispatch replacement for `X86.Decode.byLine` (general over all `Dialect`s). -/
def fastByLine : DecodeM Instr :=
  runDispatchTable dispatchTable dispatchTable_size

private theorem finishAllUsed_runDispatchTableRaw_aux
    (tbl : Array DispatchEntry) (htbl : tbl.size = tableSize)
    (ctbl : Array (List (Variant × DecodeM Instr))) (hctbl : ctbl.size = tableSize)
    (d : DecodeState)
    (hspec : ∀ (i : Nat) (hi : i < tableSize),
      finishAllUsed (runDispatchEntryRaw (tbl[i]'(by rw [htbl]; exact hi)) d) =
        firstFit (ctbl[i]'(by rw [hctbl]; exact hi)) d) :
    finishAllUsed (runDispatchTableRaw tbl htbl d) =
      firstFit (let slot := mapToSlot d.head.map
                if hs : slot < 8 then
                  ctbl[tableIdx d.head.encoding slot d.head.opcode.toNat]'(by
                    rw [hctbl]; exact tableIdx_lt d.head.encoding hs (byte_toNat_lt d.head.opcode))
                else []) d := by
  unfold runDispatchTableRaw
  dsimp only
  by_cases hs : mapToSlot d.head.map < 8
  · have hidx : computeDispatchIdx d.head =
        tableIdx d.head.encoding (mapToSlot d.head.map) d.head.opcode.toNat := by
      rw [computeDispatchIdx_eq, ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hlt : computeDispatchIdx d.head < tableSize := by
      rw [hidx]; exact tableIdx_lt d.head.encoding hs (byte_toNat_lt d.head.opcode)
    simp only [hlt, hs, ↓reduceDIte]
    have heq := hspec (computeDispatchIdx d.head) hlt
    rw [heq]
    simp only [hidx]
  · have hidx : computeDispatchIdx d.head = tableSize := by
      rw [computeDispatchIdx_eq, ite_eq_right_of_eq_false _ _ (eq_false hs)]
    have hnot : ¬ (computeDispatchIdx d.head < tableSize) := by rw [hidx]; omega
    simp only [hnot, hs, ↓reduceDIte, finishAllUsed, firstFit, DecodeM.invalid, DecodeM.parse,
      Parser.bind]

private theorem finishAllUsed_runDispatchTableRaw_eq
    (tbl : Array DispatchEntry) (htbl : tbl.size = tableSize)
    (d : DecodeState)
    (hspec : ∀ (i : Nat) (hi : i < tableSize),
      finishAllUsed (runDispatchEntryRaw (tbl[i]'(by rw [htbl]; exact hi)) d) =
        firstFit (candTable[i]'(by rw [candTable_size]; exact hi)) d) :
    finishAllUsed (runDispatchTableRaw tbl htbl d) = X86.Decode.byLine d := by
  have hby : X86.Decode.byLine d = firstFit (fastCandidates d.head) d := by
    unfold X86.Decode.byLine
    simp only [DecodeM.head, DecodeM.state, bind, pure, Parser.bind, fastCandidates_eq]
  rw [hby]
  exact finishAllUsed_runDispatchTableRaw_aux tbl htbl candTable candTable_size d hspec

theorem fastByLineRaw_allUsed_eq (d : DecodeState) :
    finishAllUsed (fastByLineRaw d) = X86.Decode.byLine d := by
  unfold fastByLineRaw
  apply finishAllUsed_runDispatchTableRaw_eq dispatchTable dispatchTable_size d
  intro i hi
  unfold dispatchTable
  simp only [Array.getElem_map]
  rw [show finishAllUsed (runDispatchEntryRaw _ d) = runDispatchEntry _ d from rfl]
  exact runDispatchEntry_compileEntry _ d

theorem fastByLineRaw_bind_allUsed_eq (d : DecodeState) :
    (fastByLineRaw d).bind (fun x => (allUsed x.1 x.2).bind fun y => .ret (x.1, y.2)) =
      X86.Decode.byLine d := by
  rw [← finishAllUsed_eq, fastByLineRaw_allUsed_eq]

theorem fastByLine_eq : fastByLine = X86.Decode.byLine := by
  funext d
  exact fastByLineRaw_allUsed_eq d

/-! ## Section 4: Optional Dialect-Specialized Dispatch Table (`buildDispatchTableFor`) -/

/-- Evaluate a `When` condition that depends solely on `Dialect` (or is constant). -/
def evalDialectWhen (dia : Dialect) : When → Option Bool
  | .w .wig => some true
  | .only64 => some dia.is64Bit
  | .not64 => some (!dia.is64Bit)
  | .apx => some dia.apx
  | .has f => some (dia.cpu.has f)
  | .avx10v2 => some (2 ≤ᵇ dia.cpu.avx10Version)
  | .avx10Aux => some (2 ≤ᵇ dia.cpu.avx10Version || (dia.cpu.has .avx10 && dia.cpu.has .avx10Aux))
  | .amd => some (dia.cpu.hasQuirk .amdEncodings)
  | .intel => some (!(dia.cpu.hasQuirk .amdEncodings))
  | _ => none

private theorem holds_of_evalDialectWhen (dia : Dialect) (c : When) (b : Bool)
    (heval : evalDialectWhen dia c = some b) (d : DecodeState) (hd : d.dialect = dia) :
    c.holds d = .ret (b, d) := by
  cases c with
  | w bit =>
    cases bit <;> simp [evalDialectWhen] at heval
    rw [heval]
    simp [When.holds, WBit.holds, pure]
  | only64 =>
    simp only [evalDialectWhen, Option.some.injEq] at heval
    rw [← heval]
    simp [When.holds, DecodeM.in64BitMode, DecodeM.dialect, DecodeM.state, bind, pure, Parser.bind, hd]
  | not64 =>
    simp only [evalDialectWhen, Option.some.injEq] at heval
    rw [← heval]
    simp [When.holds, DecodeM.in64BitMode, DecodeM.dialect, DecodeM.state, bind, pure, Parser.bind, hd]
  | apx =>
    simp only [evalDialectWhen, Option.some.injEq] at heval
    rw [← heval]
    simp [When.holds, DecodeM.dialect, DecodeM.state, bind, pure, Parser.bind, hd]
  | has f =>
    simp only [evalDialectWhen, Option.some.injEq] at heval
    rw [← heval]
    simp [When.holds, DecodeM.has, DecodeM.dialect, DecodeM.state, bind, pure, Parser.bind, hd]
  | avx10v2 =>
    simp only [evalDialectWhen, Option.some.injEq] at heval
    rw [← heval]
    simp [When.holds, DecodeM.dialect, DecodeM.state, bind, pure, Parser.bind, hd]
  | avx10Aux =>
    simp only [evalDialectWhen, Option.some.injEq] at heval
    rw [← heval]
    simp [When.holds, DecodeM.dialect, DecodeM.state, bind, pure, Parser.bind, hd]
  | amd =>
    simp only [evalDialectWhen, Option.some.injEq] at heval
    rw [← heval]
    simp [When.holds, DecodeM.amd, DecodeM.dialect, DecodeM.state, bind, pure, Parser.bind, hd]
  | intel =>
    simp only [evalDialectWhen, Option.some.injEq] at heval
    rw [← heval]
    simp [When.holds, DecodeM.amd, DecodeM.dialect, DecodeM.state, bind, pure, Parser.bind, hd]
  | _ => simp [evalDialectWhen] at heval

/-- Simplify the leading pure prefix of a condition list for a fixed `Dialect`. -/
def simplifyCondsDialect (dia : Dialect) : List When → Option (List When)
  | [] => some []
  | c :: rest =>
    match evalDialectWhen dia c with
    | some true => simplifyCondsDialect dia rest
    | some false => none
    | none =>
      if isAlwaysPure c then
        (simplifyCondsDialect dia rest).map (c :: ·)
      else
        some (c :: rest)

theorem allHold_simplifyCondsDialect (dia : Dialect) (cs : List When)
    (d : DecodeState) (hd : d.dialect = dia) :
    match simplifyCondsDialect dia cs with
    | none => allHold cs d = .ret (false, d)
    | some cs' => allHold cs' d = allHold cs d := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold simplifyCondsDialect
    cases he : evalDialectWhen dia c with
    | some b =>
      have hholds := holds_of_evalDialectWhen dia c b he d hd
      cases b
      · exact allHold_cons_of_pure hholds rest
      · rw [allHold_cons_of_pure hholds rest]; exact ih
    | none =>
      cases hp : isAlwaysPure c with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact allHold_simplifyCondsMand_step c rest d hp _ ih

/-- Drop unreachable variants and strip constant dialect checks for a fixed `Dialect`. -/
def filterDialect (dia : Dialect) :
    List (Variant × DecodeM Instr) → List (Variant × DecodeM Instr)
  | [] => []
  | (v, read) :: rest =>
    match simplifyCondsDialect dia v.conditions with
    | none => filterDialect dia rest
    | some cs' => ({ v with conditions := cs' }, read) :: filterDialect dia rest

theorem firstFit_filterDialect (dia : Dialect)
    (cs : List (Variant × DecodeM Instr)) (d : DecodeState) (hd : d.dialect = dia) :
    firstFit (filterDialect dia cs) d = firstFit cs d := by
  induction cs generalizing d with
  | nil => rfl
  | cons vr rest ih =>
    rcases vr with ⟨v, read⟩
    unfold filterDialect
    have hsd := allHold_simplifyCondsDialect dia v.conditions d hd
    cases h : simplifyCondsDialect dia v.conditions with
    | none =>
      rw [h] at hsd; dsimp only at hsd
      conv => rhs; unfold firstFit
      dsimp only [bind, pure]
      rw [hsd]; simp only [Parser.bind]
      exact ih d hd
    | some cs' =>
      rw [h] at hsd; dsimp only at hsd
      simp only [firstFit, bind, pure]
      rw [hsd]
      have hcond := allHold_of_checkConds d v.conditions
      cases hres : checkConds d v.conditions with
      | matched => rw [hres] at hcond; dsimp only at hcond; rw [hcond]; rfl
      | failed =>
        rw [hres] at hcond; dsimp only at hcond; rw [hcond]
        simp only [Parser.bind]; exact ih d hd
      | needModrm c rem =>
        rw [hres] at hcond; dsimp only at hcond; rw [hcond]
        simp only [Parser.bind]
        congr 1; funext m
        let d' : DecodeState := { d with head := { d.head with modrm := some m } }
        cases checkWhenWithModrm d' m c && checkCondsWithModrm d' m rem
        · exact ih d' hd
        · rfl

/-- Precompile a dialect-specialized 6144-entry dispatch table (hoist once per `Dialect`,
    e.g. `liftDialect`, to fold `only64`/`not64`/`amd`/`intel`/`has`/`apx` checks at startup). -/
def buildDispatchTableFor (dia : Dialect) : Array DispatchEntry :=
  candTable.map fun cs => compileEntry (filterDialect dia cs)

theorem buildDispatchTableFor_size (dia : Dialect) :
    (buildDispatchTableFor dia).size = tableSize := by
  unfold buildDispatchTableFor
  rw [Array.size_map, candTable_size]

/-- Run a precompiled dialect-specialized dispatch table WITHOUT `finishAllUsed`
    (for callers that fuse `s'.unused.isEmpty` at `.ret`, avoiding per-byte wrapper closures). -/
def fastByLineRawFor (tbl : @& Array DispatchEntry) (htbl : tbl.size = tableSize) :
    DecodeM Instr :=
  runDispatchTableRaw tbl htbl

theorem fastByLineRawFor_allUsed_eq (dia : Dialect) (d : DecodeState) (hd : d.dialect = dia) :
    finishAllUsed (fastByLineRawFor (buildDispatchTableFor dia) (buildDispatchTableFor_size dia) d) =
      X86.Decode.byLine d := by
  unfold fastByLineRawFor
  apply finishAllUsed_runDispatchTableRaw_eq (buildDispatchTableFor dia) (buildDispatchTableFor_size dia) d
  intro i hi
  unfold buildDispatchTableFor
  simp only [Array.getElem_map]
  rw [show finishAllUsed (runDispatchEntryRaw _ d) = runDispatchEntry _ d from rfl,
      runDispatchEntry_compileEntry, firstFit_filterDialect dia _ d hd]

theorem fastByLineRawFor_bind_allUsed_eq (dia : Dialect) (d : DecodeState) (hd : d.dialect = dia) :
    (fastByLineRawFor (buildDispatchTableFor dia) (buildDispatchTableFor_size dia) d).bind
        (fun x => (allUsed x.1 x.2).bind fun y => .ret (x.1, y.2)) =
      X86.Decode.byLine d := by
  rw [← finishAllUsed_eq, fastByLineRawFor_allUsed_eq dia d hd]

/-- Run a precompiled dialect-specialized dispatch table (built with `buildDispatchTableFor dia`). -/
def fastByLineFor (tbl : @& Array DispatchEntry) (htbl : tbl.size = tableSize) : DecodeM Instr :=
  runDispatchTable tbl htbl

theorem fastByLineFor_eq (dia : Dialect) (d : DecodeState) (hd : d.dialect = dia) :
    fastByLineFor (buildDispatchTableFor dia) (buildDispatchTableFor_size dia) d =
      X86.Decode.byLine d :=
  fastByLineRawFor_allUsed_eq dia d hd

end MachineChecked.X86.FastDecode
