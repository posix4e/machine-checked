/-
  MachineChecked.X86.BareMachine

  Layer-0 bare 64-bit long-mode specialization of Rattle's `X86` model for `MachineChecked`,
  and the foundation for proved Layer 0 → 0.5 (`X86` → `Lprog.X86`) lift simulation —
  mirroring `MachineChecked/ARM/Lift/Sound/Basic.lean` and `Transfer.lean`.

  * **Byte-addressed flat memory** (`FlatMem`, `flatMem`, `x86Isa`): upgrades the test-only
    doubleword memory in `Tools/Test/LsymX86.lean` to full `.b1`/`.b2`/`.b4`/`.b8`
    little-endian memory.
  * **1-core bare long-mode specialization** (`bareCpu`, `baselineDialect64`, `bareRegs`,
    `bareConfig`): proves `in64BitMode = true`, `runsPlainly = true`, `consistent = true`,
    and instantiates `X86.subsetMonotone` (`subset_to_full_x86`) so proofs over a restricted
    scalar subset `X86.x86Within small cfg` lift automatically to full `X86.x86 cfg`.
  * **Proved `Lprog` lift soundness starter** (`Agree`, `runOps`, `liftI_mov64_sound`,
    `liftI_mov32_sound`, `liftI_add64_sound`, `liftI_sub64_sound`, `liftI_not64_sound`,
    `liftI_nop_sound`): connects `MachineChecked.X86.Lift.liftI` directly to
    `X86.Instr.dispatch` with `0 sorry`.
-/

import Std.Tactic.BVDecide
import MachineChecked.X86.X86Model
import MachineChecked.X86.Lift.Lift
import Lprog.Op

namespace MachineChecked.X86.BareMachine

open Lprog Lprog.X86 Lprog.Build
open MachineChecked.X86.Lift

/-! ## Byte-Addressed Flat Memory and `Lprog.Isa` -/

abbrev FlatMem := BitVec 64 → BitVec 8

def readMemLE (m : FlatMem) (a : BitVec 64) (w : Width) : BitVec 64 :=
  let b (i : Nat) : BitVec 64 := BitVec.setWidth 64 (m (a + BitVec.ofNat 64 i))
  match w with
  | .b1 => b 0
  | .b2 => b 0 ||| (b 1 <<< 8)
  | .b4 => b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24)
  | .b8 =>
    b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

def writeByte (m : FlatMem) (a : BitVec 64) (v : BitVec 8) : FlatMem :=
  fun x => if x == a then v else m x

def writeMemLE (m : FlatMem) (a : BitVec 64) (w : Width) (v : BitVec 64) : FlatMem :=
  let byte (i : Nat) : BitVec 8 := BitVec.truncate 8 (v >>> (i * 8))
  let m0 := writeByte m a (byte 0)
  match w with
  | .b1 => m0
  | .b2 => writeByte m0 (a + 1#64) (byte 1)
  | .b4 =>
    let m1 := writeByte m0 (a + 1#64) (byte 1)
    let m2 := writeByte m1 (a + 2#64) (byte 2)
    writeByte m2 (a + 3#64) (byte 3)
  | .b8 =>
    let m1 := writeByte m0 (a + 1#64) (byte 1)
    let m2 := writeByte m1 (a + 2#64) (byte 2)
    let m3 := writeByte m2 (a + 3#64) (byte 3)
    let m4 := writeByte m3 (a + 4#64) (byte 4)
    let m5 := writeByte m4 (a + 5#64) (byte 5)
    let m6 := writeByte m5 (a + 6#64) (byte 6)
    writeByte m6 (a + 7#64) (byte 7)

/-- Full byte-addressed little-endian x86-64 memory at Lprog. -/
def flatMem : Mem FlatMem where
  load w a m := some (readMemLE m a w)
  store w a v m := some (writeMemLE m a w v)

/-- x86-64 at Lprog, backed by flat byte memory. -/
abbrev x86Isa : Isa := Isa.ofOps Lprog.X86.Reg .ra .rsp FlatMem flatMem

/-- Execute a list of Lprog operations under `flatMem`. -/
def runOps : List (Op Lprog.X86.Reg) → (Lprog.X86.Reg → BitVec 64) → FlatMem →
    Option ((Lprog.X86.Reg → BitVec 64) × FlatMem)
  | [], regs, m => some (regs, m)
  | o :: os, regs, m => (o.eval flatMem regs m).bind fun p => runOps os p.1 p.2

/-! ## Bare 1-Core 64-Bit Long-Mode `X86` Configuration -/

/-- Baseline Intel 64-bit processor with CMOV and CET (`endbr64`). -/
def bareCpu : X86.CpuModel where
  vendor := .intel
  cpuid _ _ := ⟨0#32, 0#32, 0#32, 0#32⟩
  result _ n _ := 0#n
  lacksMsr _ := true
  features f := f == .cmov || f == .cetIbt
  vmx := .absent

/-- 64-bit long-mode decoding dialect matching `bareCpu`. -/
def baselineDialect64 : X86.Decode.Dialect where
  cpu := bareCpu
  mode := .long64
  apxEnabled := false
  allSegments := false

/-- Single-core bare configuration for `X86.x86` / `X86.x86Within`. -/
def bareConfig (ram : X86.PAddr → Bool) (profile : X86.Profile) : X86.Config 1 where
  cpu _ := bareCpu
  topology := ⟨fun _ => 0, fun _ => 0⟩
  msrScope _ := none
  ramPage := ram
  profile := profile

/-- Map `Fin 16` ModR/M register index to Rattle's `X86.Gpr`. -/
def fin16ToGpr (i : Fin 16) : X86.Gpr :=
  match i.val with
  | 0  => .rax | 1  => .rcx | 2  => .rdx | 3  => .rbx
  | 4  => .rsp | 5  => .rbp | 6  => .rsi | 7  => .rdi
  | 8  => .r8  | 9  => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _  => .r15

theorem fin16ToGpr_beq : ∀ i j : Fin 16, (fin16ToGpr i == fin16ToGpr j) = (i == j) := by
  decide

theorem ofGpr_ne_flags : ∀ i : Fin 16,
    Lprog.X86.Reg.ofGpr i ≠ .cf ∧ Lprog.X86.Reg.ofGpr i ≠ .zf ∧
    Lprog.X86.Reg.ofGpr i ≠ .sf ∧ Lprog.X86.Reg.ofGpr i ≠ .ovf ∧
    Lprog.X86.Reg.ofGpr i ≠ .pf ∧ Lprog.X86.Reg.ofGpr i ≠ .df ∧
    Lprog.X86.Reg.ofGpr i ≠ .ra ∧ Lprog.X86.Reg.ofGpr i ≠ .t0 ∧
    Lprog.X86.Reg.ofGpr i ≠ .t1 ∧ Lprog.X86.Reg.ofGpr i ≠ .t2 ∧
    Lprog.X86.Reg.ofGpr i ≠ .t3 ∧ Lprog.X86.Reg.ofGpr i ≠ .t4 ∧
    Lprog.X86.Reg.ofGpr i ≠ .t5 := by
  decide

theorem ofGpr_inj : ∀ {i j : Fin 16}, Lprog.X86.Reg.ofGpr i = Lprog.X86.Reg.ofGpr j → i = j := by
  decide

/-- Construct a valid bare 64-bit long-mode `X86.Regs` from an Lprog register file and `rip`. -/
def bareRegs (regs : Lprog.X86.Reg → BitVec 64) (rip : BitVec 64) (pf af : Bool := false) : X86.Regs :=
  let data := X86.Segment.flatData (.ofBits 0x10#16) X86.ring0
  let gprLookup : X86.Gpr → X86.Bits 64
    | .rax => regs .rax | .rcx => regs .rcx | .rdx => regs .rdx | .rbx => regs .rbx
    | .rsp => regs .rsp | .rbp => regs .rbp | .rsi => regs .rsi | .rdi => regs .rdi
    | .r8  => regs .r8  | .r9  => regs .r9  | .r10 => regs .r10 | .r11 => regs .r11
    | .r12 => regs .r12 | .r13 => regs .r13 | .r14 => regs .r14 | .r15 => regs .r15
    | _    => 0#64
  { gpr := X86.Table.ofFn gprLookup
    vec := .const 0#512
    mask := .const 0#64
    rip := rip
    flags := { cf := regs .cf != 0#64, pf := pf, af := af, zf := regs .zf != 0#64,
               sf := regs .sf != 0#64, of := regs .ovf != 0#64, df := regs .df != 0#64 }
    systemFlags := X86.SystemFlags.ofBits 0#64
    mxcsr := .initial
    pkru := 0#32
    ssp := 0#64
    x87 := .initial
    tiles := .initial
    cs := X86.Segment.flatCode64 (.ofBits 0x08#16) X86.ring0
    ss := data, ds := data, es := data, fs := data, gs := data
    ldtr := .empty (.null X86.ring0)
    tr := ⟨⟨.null X86.ring0, ⟨0#64, 0xFFFF#32⟩, 0x8B#16⟩, .b32⟩
    gdtr := ⟨0#64, 0#16⟩
    idtr := ⟨0#64, 0#16⟩
    cpl := X86.ring0
    cr0 := { X86.Cr0.ofBits 0#64 with pe := true, pg := true, ne := true }
    cr2 := 0#64
    cr3 := X86.Cr3.ofBits 0#64
    cr4 := { X86.Cr4.ofBits 0#64 with pae := true }
    cr8 := 0#4
    xcr0 := (X86.Xcr0.ofBits 1#64).get (by decide)
    efer := X86.Efer.known 0x0500#64
    debug := .initial
    xss := 0#64
    xfd := 0#64
    xfdErr := 0#64
    pkrs := 0#32
    uintr := .initial
    virt := .initial
    pasid := 0#64
    userMsrCtl := 0#64
    star := X86.Star.ofBits 0#64
    lstar := 0#64
    cstar := 0#64
    fmask := 0#64
    kernelGsBase := 0#64
    sysenter := ⟨.null X86.ring0, 0#64, 0#64, 0#16⟩
    tscAux := 0#32
    tscAdjust := 0#64
    cet := .initial
    fred := .initial
    pat := 0x0007040600070406#64
    hidden := .initial }

theorem bareRegs_in64BitMode (regs : Lprog.X86.Reg → BitVec 64) (rip : BitVec 64) :
    (bareRegs regs rip).in64BitMode = true := rfl

theorem bareRegs_runsPlainly (regs : Lprog.X86.Reg → BitVec 64) (rip : BitVec 64) :
    (bareRegs regs rip).runsPlainly = true := rfl

theorem bareRegs_consistent (regs : Lprog.X86.Reg → BitVec 64) (rip : BitVec 64) :
    (bareRegs regs rip).consistent = true := rfl

theorem bareRegs_isa_plain (regs : Lprog.X86.Reg → BitVec 64) (rip : BitVec 64) :
    X86.x86Isa bareCpu (bareRegs regs rip) .instruction =
      X86.instructionCycle.run bareCpu (bareRegs regs rip) :=
  X86.x86Isa_plain (bareRegs_runsPlainly regs rip) bareCpu

/-! ## Subset-to-Full-Machine Lifting via `X86.subsetMonotone` -/

/-- Any run of the full x86 machine (`X86.x86 cfg`, with closed devices) starting from a state
    where the lifted instruction subset `small` never gets stuck is matched step-for-step by
    `X86.x86Within small cfg`. This lets `MachineChecked` prove simulation on an incrementally
    growing scalar subset and lift theorems to full x86-64 automatically. -/
theorem subset_to_full_x86 (small : X86.InstrSet) (cfg : X86.Config 1)
    (interrupts : X86.ApicMessage → Bool)
    (r : ((X86.x86 cfg).closed interrupts).Run)
    (hDefined : ((X86.x86Within small cfg).closed interrupts).Defined (r.state 0)) :
    ∃ q : ((X86.x86Within small cfg).closed interrupts).Run,
      q.state 0 = r.state 0 ∧
      q.label = r.label ∧
      (∀ t, (q.state t).EqUpToRest (r.state t)) ∧
      (X86.Fair r.state r.label → X86.Fair q.state q.label) :=
  X86.subsetMonotone 1 small (fun _ _ _ => true) cfg interrupts r (fun _ _ _ _ => rfl) hDefined

/-! ## Byte-Level Decoder over `X86.decode` (No Assembly / Assembler TCB) -/

def runParserPrefix (fuel : Nat) (p : X86.Decode.Parser X86.Instr)
    (bs : ByteArray) (off consumed : Nat) : Option (X86.Instr × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match p with
    | .ret i => some (i, consumed)
    | .next k =>
      if h : off < bs.size then
        runParserPrefix fuel' (k (BitVec.ofNat 8 bs[off].toNat)) bs (off + 1) (consumed + 1)
      else none
    | .mayReject _ _ | .reserved _ _ | .invalid | .tooLong | .unmodelled => none

/-- Decode one x86-64 instruction directly from ELF bytes using Rattle's formal decoder. -/
def decodeX86Prefix (bs : ByteArray) (off : Nat := 0) : Option (X86.Instr × Nat) :=
  runParserPrefix 32 (X86.decode baselineDialect64) bs off 0

/-! ## Flat-RAM Runner for `X86.Prog` and `Agree` Relation -/

def applyBytesFlat (mem : FlatMem) (bytes : X86.Bytes) : FlatMem :=
  bytes.foldl (fun m (a, b) => writeByte m (BitVec.ofNat 64 a) b) mem

def runProgFlat (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat) :
    X86.Prog (Unit × X86.Regs) → FlatMem → Option (X86.Regs × FlatMem)
  | .ret ((), r), mem => some (r, mem)
  | .exit _, _ => none
  | .ask q k, mem =>
    match q with
    | .any bound => runProgFlat choiceAns anyAns (k (anyAns bound)) mem
    | .choice d => runProgFlat choiceAns anyAns (k (choiceAns d)) mem
    | .translate la _ => runProgFlat choiceAns anyAns (k (.ok la.toNat)) mem
    | .translatePhysical a _ => runProgFlat choiceAns anyAns (k (.ok a)) mem
    | .fetch loc =>
      let bs := loc.map fun a => mem (BitVec.ofNat 64 a)
      runProgFlat choiceAns anyAns (k (some bs)) mem
    | .load loc =>
      let bs := loc.map fun a => mem (BitVec.ofNat 64 a)
      let val : loc.Value := X86.Bits.ofBytes (8 * loc.length) bs
      runProgFlat choiceAns anyAns (k val) mem
    | .store _ bytes =>
      runProgFlat choiceAns anyAns (k ()) (applyBytesFlat mem bytes)
    | .rmw _ loc f =>
      let bs := loc.map fun a => mem (BitVec.ofNat 64 a)
      let old : loc.Value := X86.Bits.ofBytes (8 * loc.length) bs
      let newVal := f old
      runProgFlat choiceAns anyAns (k old) (applyBytesFlat mem (loc.place newVal))
    | .fence _ | .persist _ | .changeTlb _ => runProgFlat choiceAns anyAns (k ()) mem
    | .readApic | .writeApic _ | .platform _ | .virt _ => none

def stepX86Flat (c : X86.CpuModel) (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat)
    (i : X86.Instr) (r : X86.Regs) (nextRip : BitVec 64) (mem : FlatMem) :
    Option (X86.Regs × FlatMem) :=
  runProgFlat choiceAns anyAns (i.dispatch ⟨c, r⟩ { r with rip := nextRip }) mem

/-- A flag as an Lprog register holds it (`0#64` or `1#64`). -/
def flagVal (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

/-- **Lprog state stands for an `X86` bare machine state**: the 16 general registers,
    the five architectural flags (`cf`, `zf`, `sf`, `ovf`, `df`), and flat byte memory agree.
    The lift's temporaries (`t0`..`t5`), `ra`, and `pf` cache are unconstrained here. -/
structure Agree (regs : Lprog.X86.Reg → BitVec 64) (m : FlatMem)
    (r : X86.Regs) (xm : FlatMem) : Prop where
  gpr   : ∀ i : Fin 16, regs (.ofGpr i) = r.gpr.get (fin16ToGpr i)
  cf    : regs .cf  = flagVal r.flags.cf
  zf    : regs .zf  = flagVal r.flags.zf
  sf    : regs .sf  = flagVal r.flags.sf
  ovf   : regs .ovf = flagVal r.flags.of
  df    : regs .df  = flagVal r.flags.df
  memEq : m = xm

/-! ## Proved Layer 0 → 0.5 Lift Soundness (Starter Core) -/

private theorem bv_zext32_eq (v : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 v) = X86.Bits.zext 64 (X86.Bits.zext 32 v) := rfl

private theorem bv_add_cf_eq (a b : BitVec 64) :
    (if BitVec.ult (a + b) a then 1#64 else 0#64) =
      flagVal (X86.Bits.msb ((a &&& b) ||| ((a ||| b) &&& ~~~(a + b)))) := by
  simp only [flagVal, X86.Bits.msb, X86.Bits.bit]
  bv_decide

private theorem bv_add_of_eq (a b : BitVec 64) :
    (((a ^^^ (a + b)) &&& (b ^^^ (a + b))) >>> 63 &&& 1#64) =
      flagVal (X86.Bits.msb ((a ^^^ (a + b)) &&& (b ^^^ (a + b)))) := by
  simp only [flagVal, X86.Bits.msb, X86.Bits.bit]
  bv_decide

private theorem bv_sub_cf_eq (a b : BitVec 64) :
    (if BitVec.ult a b then 1#64 else 0#64) =
      flagVal (X86.Bits.msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& (a - b)))) := by
  simp only [flagVal, X86.Bits.msb, X86.Bits.bit]
  bv_decide

private theorem bv_sub_of_eq (a b : BitVec 64) :
    (((a ^^^ b) &&& (a ^^^ (a - b))) >>> 63 &&& 1#64) =
      flagVal (X86.Bits.msb ((a ^^^ b) &&& (a ^^^ (a - b)))) := by
  simp only [flagVal, X86.Bits.msb, X86.Bits.bit]
  bv_decide

private theorem bv_zf_eq (x : BitVec 64) :
    (if BitVec.ult x 1#64 then 1#64 else 0#64) = flagVal (x == 0#64) := by
  simp only [flagVal]
  bv_decide

private theorem bv_sf_eq (x : BitVec 64) :
    (x >>> 63 &&& 1#64) = flagVal (X86.Bits.msb x) := by
  simp only [flagVal, X86.Bits.msb, X86.Bits.bit]
  bv_decide

/-- Soundness of `MachineChecked.X86.Lift.liftI` for `mov r64, r64` against `X86.Instr.dispatch`. -/
theorem liftI_mov64_sound (cx : Lprog.Linked.Cx) (next : Option (Lprog.Linked.At (Option Lift.Instr)))
    (addr : BitVec 64) (sz : Nat) (dst src : Fin 16)
    (regs : Lprog.X86.Reg → BitVec 64) (m : FlatMem) (r : X86.Regs) (xm : FlatMem)
    (hAgree : Agree regs m r xm)
    (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat) :
    let ops := wr .q (.reg dst) (rdSrc .q .t5 (.loc (.reg src))).2
    let x86i : X86.Instr := .move (.mov .b64 (.reg (.low (fin16ToGpr dst)) (.reg (.low (fin16ToGpr src)))))
    liftI cx next ⟨addr, sz, some (.mov .q (.reg dst) (.loc (.reg src)))⟩ = ops.map .Lopn ∧
    ∃ regs' m' r' xm',
      runOps ops regs m = some (regs', m') ∧
      stepX86Flat bareCpu choiceAns anyAns x86i r (addr + BitVec.ofNat 64 sz) xm = some (r', xm') ∧
      Agree regs' m' r' xm' := by
  refine ⟨rfl, _, _, _, _, rfl, rfl, ?_⟩
  constructor
  · intro i
    change updReg regs (.ofGpr dst) (regs (.ofGpr src)) (.ofGpr i) =
      (r.gpr.set (fin16ToGpr dst) (X86.Bits.zext 64 (X86.Bits.zext 64 (r.gpr.get (fin16ToGpr src))))).get (fin16ToGpr i)
    rw [X86.Table.get_set, fin16ToGpr_beq]
    simp only [updReg, X86.Bits.zext, BitVec.setWidth_eq]
    by_cases h : i = dst
    · subst h; simp [hAgree.gpr src]
    · have hne : Lprog.X86.Reg.ofGpr i ≠ Lprog.X86.Reg.ofGpr dst := fun heq => h (ofGpr_inj heq)
      have hbeq : (i == dst) = false := beq_false_of_ne h
      simp [hne, hbeq, hAgree.gpr i]
  · simp [updReg, (ofGpr_ne_flags dst).1.symm, hAgree.cf]
  · simp [updReg, (ofGpr_ne_flags dst).2.1.symm, hAgree.zf]
  · simp [updReg, (ofGpr_ne_flags dst).2.2.1.symm, hAgree.sf]
  · simp [updReg, (ofGpr_ne_flags dst).2.2.2.1.symm, hAgree.ovf]
  · simp [updReg, (ofGpr_ne_flags dst).2.2.2.2.2.1.symm, hAgree.df]
  · exact hAgree.memEq

/-- Soundness of `MachineChecked.X86.Lift.liftI` for 32-bit zero-extending `mov r32, r32`. -/
theorem liftI_mov32_sound (cx : Lprog.Linked.Cx) (next : Option (Lprog.Linked.At (Option Lift.Instr)))
    (addr : BitVec 64) (sz : Nat) (dst src : Fin 16)
    (regs : Lprog.X86.Reg → BitVec 64) (m : FlatMem) (r : X86.Regs) (xm : FlatMem)
    (hAgree : Agree regs m r xm)
    (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat) :
    let ops := wr .d (.reg dst) (rdSrc .d .t5 (.loc (.reg src))).2
    let x86i : X86.Instr := .move (.mov .b32 (.reg (.low (fin16ToGpr dst)) (.reg (.low (fin16ToGpr src)))))
    liftI cx next ⟨addr, sz, some (.mov .d (.reg dst) (.loc (.reg src)))⟩ = ops.map .Lopn ∧
    ∃ regs' m' r' xm',
      runOps ops regs m = some (regs', m') ∧
      stepX86Flat bareCpu choiceAns anyAns x86i r (addr + BitVec.ofNat 64 sz) xm = some (r', xm') ∧
      Agree regs' m' r' xm' := by
  refine ⟨rfl, _, _, _, _, rfl, rfl, ?_⟩
  constructor
  · intro i
    change updReg regs (.ofGpr dst) ((UnOp.zext .b4).eval (regs (.ofGpr src))) (.ofGpr i) =
      (r.gpr.set (fin16ToGpr dst) (X86.Bits.zext 64 (X86.Bits.zext 32 (r.gpr.get (fin16ToGpr src))))).get (fin16ToGpr i)
    rw [X86.Table.get_set, fin16ToGpr_beq]
    simp only [updReg, UnOp.eval, Width.bits]
    by_cases h : i = dst
    · subst h; simp [hAgree.gpr src, bv_zext32_eq]
    · have hne : Lprog.X86.Reg.ofGpr i ≠ Lprog.X86.Reg.ofGpr dst := fun heq => h (ofGpr_inj heq)
      have hbeq : (i == dst) = false := beq_false_of_ne h
      simp [hne, hbeq, hAgree.gpr i]
  · simp [updReg, (ofGpr_ne_flags dst).1.symm, hAgree.cf]
  · simp [updReg, (ofGpr_ne_flags dst).2.1.symm, hAgree.zf]
  · simp [updReg, (ofGpr_ne_flags dst).2.2.1.symm, hAgree.sf]
  · simp [updReg, (ofGpr_ne_flags dst).2.2.2.1.symm, hAgree.ovf]
  · simp [updReg, (ofGpr_ne_flags dst).2.2.2.2.2.1.symm, hAgree.df]
  · exact hAgree.memEq

/-- Soundness of `MachineChecked.X86.Lift.liftI` for `add r64, r64` (GPRs + `CF`/`ZF`/`SF`/`OF`/`DF`). -/
theorem liftI_add64_sound (cx : Lprog.Linked.Cx) (next : Option (Lprog.Linked.At (Option Lift.Instr)))
    (addr : BitVec 64) (sz : Nat) (dst src : Fin 16)
    (regs : Lprog.X86.Reg → BitVec 64) (m : FlatMem) (r : X86.Regs) (xm : FlatMem)
    (hAgree : Agree regs m r xm)
    (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat) :
    let ops := aluOps .add .q (Lift.g dst) (Lift.g src) ++ wr .q (.reg dst) (.reg .t0)
    let x86i : X86.Instr :=
      .arithmetic (.alu .add .b64 (.inPlace (.reg (.low (fin16ToGpr dst)) (.reg (.low (fin16ToGpr src))))) .set)
    liftI cx next ⟨addr, sz, some (.alu .add .q (.reg dst) (.loc (.reg src)))⟩ = ops.map .Lopn ∧
    ∃ regs' m' r' xm',
      runOps ops regs m = some (regs', m') ∧
      stepX86Flat bareCpu choiceAns anyAns x86i r (addr + BitVec.ofNat 64 sz) xm = some (r', xm') ∧
      Agree regs' m' r' xm' := by
  refine ⟨rfl, _, _, _, _, rfl, rfl, ?_⟩
  let a := r.gpr.get (fin16ToGpr dst)
  let b := r.gpr.get (fin16ToGpr src)
  have ha : regs (.ofGpr dst) = a := hAgree.gpr dst
  have hb : regs (.ofGpr src) = b := hAgree.gpr src
  have hd := ofGpr_ne_flags dst
  have hs := ofGpr_ne_flags src
  constructor
  · intro i
    have hi := ofGpr_ne_flags i
    dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, add, sub, band, bor, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [Expr.eval, BinOp.eval, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.1, hi.2.2.1, hi.2.1, hi.2.2.2.1, hi.1,
      ↓reduceIte, ha, hb, X86.Table.get_set, fin16ToGpr_beq, X86.Bits.zext, BitVec.setWidth_eq]
    by_cases h : i = dst
    · subst h; simp; rfl
    · have hne : Lprog.X86.Reg.ofGpr i ≠ Lprog.X86.Reg.ofGpr dst := fun heq => h (ofGpr_inj heq)
      have hbeq : (i == dst) = false := beq_false_of_ne h
      simp [hne, hbeq, hAgree.gpr i]
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, add, band, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [Expr.eval, BinOp.eval, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hd.1.symm, hd.2.2.2.2.2.2.2.1,
      ha, hb, X86.Insn.addFlags, X86.Bits.zext, BitVec.setWidth_eq, ↓reduceIte]
    exact bv_add_cf_eq a b
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, add, band, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [Expr.eval, BinOp.eval, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hd.2.1.symm,
      ha, hb, X86.Insn.addFlags, X86.Insn.resultFlags, X86.Bits.zext, BitVec.setWidth_eq, ↓reduceIte]
    exact bv_zf_eq (a + b)
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, add, band, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [Expr.eval, BinOp.eval, Size.bits, Size.bytes, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hd.2.2.1.symm,
      ha, hb, X86.Insn.addFlags, X86.Insn.resultFlags, X86.Bits.zext, BitVec.setWidth_eq, ↓reduceIte]
    exact bv_sf_eq (a + b)
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, add, band, bxor, lshr, bit, isZero, num, Option.bind, Size.bits, Size.bytes]
    simp only [Nat.reduceMul, Nat.reduceSub, ↓reduceIte,
      Expr.eval, BinOp.eval, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hd.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1, hd.1, hs.2.2.2.2.2.2.2.1, hs.1,
      ha, hb, X86.Insn.addFlags, X86.Bits.zext, BitVec.setWidth_eq]
    exact bv_add_of_eq a b
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, add, band, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [updReg, reduceCtorEq, hd.2.2.2.2.2.1.symm, ↓reduceIte, X86.Insn.addFlags, X86.Insn.resultFlags]
    exact hAgree.df
  · exact hAgree.memEq

/-- Soundness of `MachineChecked.X86.Lift.liftI` for `sub r64, r64` (GPRs + `CF`/`ZF`/`SF`/`OF`/`DF`). -/
theorem liftI_sub64_sound (cx : Lprog.Linked.Cx) (next : Option (Lprog.Linked.At (Option Lift.Instr)))
    (addr : BitVec 64) (sz : Nat) (dst src : Fin 16)
    (regs : Lprog.X86.Reg → BitVec 64) (m : FlatMem) (r : X86.Regs) (xm : FlatMem)
    (hAgree : Agree regs m r xm)
    (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat) :
    let ops := aluOps .sub .q (Lift.g dst) (Lift.g src) ++ wr .q (.reg dst) (.reg .t0)
    let x86i : X86.Instr :=
      .arithmetic (.alu .sub .b64 (.inPlace (.reg (.low (fin16ToGpr dst)) (.reg (.low (fin16ToGpr src))))) .set)
    liftI cx next ⟨addr, sz, some (.alu .sub .q (.reg dst) (.loc (.reg src)))⟩ = ops.map .Lopn ∧
    ∃ regs' m' r' xm',
      runOps ops regs m = some (regs', m') ∧
      stepX86Flat bareCpu choiceAns anyAns x86i r (addr + BitVec.ofNat 64 sz) xm = some (r', xm') ∧
      Agree regs' m' r' xm' := by
  refine ⟨rfl, _, _, _, _, rfl, rfl, ?_⟩
  let a := r.gpr.get (fin16ToGpr dst)
  let b := r.gpr.get (fin16ToGpr src)
  have ha : regs (.ofGpr dst) = a := hAgree.gpr dst
  have hb : regs (.ofGpr src) = b := hAgree.gpr src
  have hd := ofGpr_ne_flags dst
  have hs := ofGpr_ne_flags src
  constructor
  · intro i
    have hi := ofGpr_ne_flags i
    dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, add, sub, band, bor, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [Expr.eval, BinOp.eval, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.1, hi.2.2.1, hi.2.1, hi.2.2.2.1, hi.1,
      ↓reduceIte, ha, hb, X86.Table.get_set, fin16ToGpr_beq, X86.Bits.zext, BitVec.setWidth_eq]
    by_cases h : i = dst
    · subst h; simp; rfl
    · have hne : Lprog.X86.Reg.ofGpr i ≠ Lprog.X86.Reg.ofGpr dst := fun heq => h (ofGpr_inj heq)
      have hbeq : (i == dst) = false := beq_false_of_ne h
      simp [hne, hbeq, hAgree.gpr i]
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, sub, band, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [Expr.eval, BinOp.eval, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hd.1.symm, hd.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
      ha, hb, X86.Insn.subFlags, X86.Bits.zext, BitVec.setWidth_eq, ↓reduceIte]
    exact bv_sub_cf_eq a b
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, sub, band, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [Expr.eval, BinOp.eval, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hd.2.1.symm,
      ha, hb, X86.Insn.subFlags, X86.Insn.resultFlags, X86.Bits.zext, BitVec.setWidth_eq, ↓reduceIte]
    exact bv_zf_eq (a - b)
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, sub, band, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [Expr.eval, BinOp.eval, Size.bits, Size.bytes, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hd.2.2.1.symm,
      ha, hb, X86.Insn.subFlags, X86.Insn.resultFlags, X86.Bits.zext, BitVec.setWidth_eq, ↓reduceIte]
    exact bv_sf_eq (a - b)
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, sub, band, bxor, lshr, bit, isZero, num, Option.bind, Size.bits, Size.bytes]
    simp only [Nat.reduceMul, Nat.reduceSub, ↓reduceIte,
      Expr.eval, BinOp.eval, X86.Insn.AluOp.apply, X86.Size.bits,
      updReg, reduceCtorEq, hd.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1, hd.1, hs.2.2.2.2.2.2.2.1, hs.1,
      ha, hb, X86.Insn.subFlags, X86.Bits.zext, BitVec.setWidth_eq]
    exact bv_sub_of_eq a b
  · dsimp only [runOps, Op.eval, aluOps, wr, setZS, Lift.g, Lift.low, Lift.msb,
      Lift.r, sub, band, bxor, lshr, bit, isZero, num, Option.bind]
    simp only [updReg, reduceCtorEq, hd.2.2.2.2.2.1.symm, ↓reduceIte, X86.Insn.subFlags, X86.Insn.resultFlags]
    exact hAgree.df
  · exact hAgree.memEq

/-- Soundness of `MachineChecked.X86.Lift.liftI` for `not r64`. -/
theorem liftI_not64_sound (cx : Lprog.Linked.Cx) (next : Option (Lprog.Linked.At (Option Lift.Instr)))
    (addr : BitVec 64) (sz : Nat) (dst : Fin 16)
    (regs : Lprog.X86.Reg → BitVec 64) (m : FlatMem) (r : X86.Regs) (xm : FlatMem)
    (hAgree : Agree regs m r xm)
    (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat) :
    let ops := [.set .t0 (bnot (Lift.g dst))] ++ wr .q (.reg dst) (.reg .t0)
    let x86i : X86.Instr := .arithmetic (.not .b64 (.inPlace (.reg (.low (fin16ToGpr dst)))))
    liftI cx next ⟨addr, sz, some (.unary .not .q (.reg dst))⟩ = ops.map .Lopn ∧
    ∃ regs' m' r' xm',
      runOps ops regs m = some (regs', m') ∧
      stepX86Flat bareCpu choiceAns anyAns x86i r (addr + BitVec.ofNat 64 sz) xm = some (r', xm') ∧
      Agree regs' m' r' xm' := by
  refine ⟨rfl, _, _, _, _, rfl, rfl, ?_⟩
  have hd := ofGpr_ne_flags dst
  constructor
  · intro i
    have hi := ofGpr_ne_flags i
    dsimp only [runOps, Op.eval, Expr.eval, UnOp.eval, wr, Lift.g, bnot, Option.bind]
    simp only [updReg, hi.2.2.2.2.2.2.2.1, ↓reduceIte, hAgree.gpr dst,
      X86.Table.get_set, fin16ToGpr_beq, X86.Bits.zext, BitVec.setWidth_eq]
    by_cases h : i = dst
    · subst h; simp [X86.Size.bits, X86.Compare.lt]
    · have hne : Lprog.X86.Reg.ofGpr i ≠ Lprog.X86.Reg.ofGpr dst := fun heq => h (ofGpr_inj heq)
      have hbeq : (i == dst) = false := beq_false_of_ne h
      simp [hne, hbeq, hAgree.gpr i]
  · simp only [updReg, reduceCtorEq, hd.1.symm, ↓reduceIte, hAgree.cf]
  · simp only [updReg, reduceCtorEq, hd.2.1.symm, ↓reduceIte, hAgree.zf]
  · simp only [updReg, reduceCtorEq, hd.2.2.1.symm, ↓reduceIte, hAgree.sf]
  · simp only [updReg, reduceCtorEq, hd.2.2.2.1.symm, ↓reduceIte, hAgree.ovf]
  · simp only [updReg, reduceCtorEq, hd.2.2.2.2.2.1.symm, ↓reduceIte, hAgree.df]
  · exact hAgree.memEq

/-- Soundness of `MachineChecked.X86.Lift.liftI` for `nop`. -/
theorem liftI_nop_sound (cx : Lprog.Linked.Cx) (next : Option (Lprog.Linked.At (Option Lift.Instr)))
    (addr : BitVec 64) (sz : Nat)
    (regs : Lprog.X86.Reg → BitVec 64) (m : FlatMem) (r : X86.Regs) (xm : FlatMem)
    (hAgree : Agree regs m r xm)
    (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat) :
    liftI cx next ⟨addr, sz, some .nop⟩ = [] ∧
    ∃ regs' m' r' xm',
      runOps [] regs m = some (regs', m') ∧
      stepX86Flat bareCpu choiceAns anyAns (.move .nop) r (addr + BitVec.ofNat 64 sz) xm = some (r', xm') ∧
      Agree regs' m' r' xm' := by
  refine ⟨rfl, regs, m, { r with rip := addr + BitVec.ofNat 64 sz }, xm, rfl, rfl,
    ⟨hAgree.gpr, hAgree.cf, hAgree.zf, hAgree.sf, hAgree.ovf, hAgree.df, hAgree.memEq⟩⟩

end MachineChecked.X86.BareMachine
