/-
  MachineChecked.X86.Lift.RattleLift

  Prototype lifter directly from Rattle's formal `X86.decode` / `X86.Instr` into `Lprog.X86`.

  Advantages over the hand-written decoder in `Lift/Instr.lean`:
  * **Single trusted decoder**: uses the exact `X86.decode` proved round-trip sound in
    `X86.Proofs.Encode.RoundTrip`, eliminating hand-written prefix/ModRM/SIB decoder bugs
    (such as `66 C9` 16-bit `leave` and the off-by-one 15-byte prefix cap).
  * **Length-preserving resynchronization (`x86CodeRattle`)**: an unlifted instruction
    (e.g., SSE/AVX on a cold panic path) becomes a single-instruction `Labort` of its exact
    byte length instead of aborting disassembly of the entire rest of the function.
  * **Immediate coverage of previously blocked instructions**: `endbr64`/`endbr32` (unblocking
    CET binaries), `xadd` (8/16/32/64 + `lock`), `cmpxchg` (8/16/32/64 + `lock`), 8-bit `xchg`,
    32-bit `movsxd`, `clc`/`stc`/`cmc`, `sfence`/`lfence`/`mfence`, and non-last `REX` prefixes.
-/

import MachineChecked.X86.BareMachine
import MachineChecked.X86.FastDecode

namespace MachineChecked.X86.Lift.RattleLift

open Lprog Lprog.X86 Lprog.Build
open MachineChecked.X86.Lift MachineChecked.X86.BareMachine

/-- CPU profile enabling standard 64-bit scalar and SIMD extensions (`cmov`, CET IBT,
    BMI1/2, LZCNT, SSE..SSE4.2, AVX/AVX2). -/
abbrev liftCpu : X86.CpuModel := MachineChecked.X86.FastDecode.liftCpu

abbrev liftDialect : X86.Decode.Dialect := MachineChecked.X86.FastDecode.liftDialect

/-- Hoisted root parser for `liftDialect` so callers don't rebuild the top-level parser thunk. -/
def rootParser64 : X86.Decode.Parser X86.Instr :=
  X86.decode liftDialect

/-- Unoptimized reference decoder: upstream Rattle `X86.decode` (hoisted root), kept for A/B
    benchmarking and proof-target clarity. -/
def decodeRattleRef (bs : ByteArray) (pos : Nat) : Option (X86.Instr × Nat) :=
  runParserPrefix 32 rootParser64 bs pos 0

/-- Decode one x86-64 instruction at `pos` using the proved-equal fast Rattle decoder
    (`MachineChecked.X86.FastDecode.fastDecodeAt`), zero extra decoder TCB. -/
def decodeRattleAt (bs : ByteArray) (pos : Nat) : Option (X86.Instr × Nat) :=
  MachineChecked.X86.FastDecode.fastDecodeAt bs pos

/-- Decode one x86-64 instruction without hoisting `X86.decode liftDialect` (for benchmarking). -/
def decodeRattleUnHoisted (bs : ByteArray) (pos : Nat) : Option (X86.Instr × Nat) :=
  runParserPrefix 32 (X86.decode liftDialect) bs pos 0

/-- Formal equality between the active fast `decodeRattleAt` and upstream `decodeRattleRef`. -/
theorem decodeRattleAt_eq_ref (bs : ByteArray) (pos : Nat) :
    decodeRattleAt bs pos = decodeRattleRef bs pos :=
  MachineChecked.X86.FastDecode.fastDecodeAt_eq_decodeRattleAt bs pos

/-- Disassemble a function's bytes using Rattle's formal decoder. Every valid x86-64
    instruction (even unlifted SIMD/system instructions) advances by its exact byte length,
    so an unsupported instruction on a cold path does not kill the rest of the function. -/
def x86CodeRattle (bs : ByteArray) (addr : Nat) : Array (Linked.At (Option X86.Instr)) := Id.run do
  let mut out := #[]
  let mut pos := 0
  for _ in [0 : bs.size] do
    if pos ≥ bs.size then break
    let a := BitVec.ofNat 64 (addr + pos)
    match decodeRattleAt bs pos with
    | some (i, n) =>
      out := out.push { addr := a, size := n, instr := some i }
      pos := pos + n
    | none =>
      out := out.push { addr := a, size := bs.size - pos, instr := none }
      pos := bs.size
  return out

/-! ## Conversions from `X86.Insn` to `MachineChecked.X86.Lift` operands -/

def ofSize : X86.Size → Size
  | .b8 => .b | .b16 => .w | .b32 => .d | .b64 => .q

def ofGpr? : X86.Gpr → Option (Fin 16)
  | .rax => some 0  | .rcx => some 1  | .rdx => some 2  | .rbx => some 3
  | .rsp => some 4  | .rbp => some 5  | .rsi => some 6  | .rdi => some 7
  | .r8  => some 8  | .r9  => some 9  | .r10 => some 10 | .r11 => some 11
  | .r12 => some 12 | .r13 => some 13 | .r14 => some 14 | .r15 => some 15
  | _ => none

def ofHighByte : X86.Insn.HighByte → Fin 4
  | .ah => 0 | .ch => 1 | .dh => 2 | .bh => 3

def ofReg? {sz : X86.Size} : X86.Insn.Reg sz → Option Loc
  | .low r => (ofGpr? r).map .reg
  | .high h => some (.high (ofHighByte h))

def ofAddr? (nextRip : BitVec 64) (a : X86.Insn.Address) : Option Addr := do
  -- Bare flat model assumes 64-bit addressing and non-FS/GS segments
  if a.addressSize != .b64 then none
  if a.seg == .fs || a.seg == .gs then none
  match a.origin with
  | .rip => some { base := none, index := none, disp := nextRip + a.disp }
  | .regs base idx =>
    let b ← match base with
      | none => some none
      | some r => (ofGpr? r).map some
    let ix ← match idx with
      | none => some none
      | some ⟨r, sc⟩ => (ofGpr? r).map fun g => some (g, sc.shift)
    some { base := b, index := ix, disp := a.disp }

def ofRegMem? {sz : X86.Size} (nextRip : BitVec 64) : X86.Insn.RegMem sz → Option Loc
  | .reg r => ofReg? r
  | .mem a => (ofAddr? nextRip a).map .mem

def ofRmwDest? {sz : X86.Size} (nextRip : BitVec 64) : X86.Insn.RmwDest sz → Option Loc
  | .reg r => ofReg? r
  | .mem _ a => (ofAddr? nextRip a).map .mem

def ofRegImm? {sz : X86.Size} : X86.Insn.RegImm sz → Option Src
  | .reg r => (ofReg? r).map .loc
  | .imm v => some (.imm (v.signExtend 64))

def ofRegMemImm? {sz : X86.Size} (nextRip : BitVec 64) : X86.Insn.RegMemImm sz → Option Src
  | .reg r => (ofReg? r).map .loc
  | .mem a => (ofAddr? nextRip a).map (.loc ∘ .mem)
  | .imm v => some (.imm (v.signExtend 64))

def ofTwoOps? {sz : X86.Size} (nextRip : BitVec 64) : X86.Insn.TwoOperands sz → Option (Loc × Src)
  | .reg l r => do return (← ofReg? l, ← ofRegMemImm? nextRip r)
  | .mem l r => do return (.mem (← ofAddr? nextRip l), ← ofRegImm? r)

def ofRmwOps? {sz : X86.Size} (nextRip : BitVec 64) : X86.Insn.RmwOperands sz → Option (Loc × Src)
  | .reg l r => do return (← ofReg? l, ← ofRegMemImm? nextRip r)
  | .mem _ l r => do return (.mem (← ofAddr? nextRip l), ← ofRegImm? r)

def ofCond : X86.Insn.Cond → Cc
  | .overflow => .o | .noOverflow => .no
  | .below => .b | .aboveOrEqual => .ae
  | .equal => .e | .notEqual => .ne
  | .belowOrEqual => .be | .above => .a
  | .negative => .s | .nonNegative => .ns
  | .parityEven => .p | .parityOdd => .np
  | .less => .l | .greaterOrEqual => .ge
  | .lessOrEqual => .le | .greater => .g

def ofAluOp : X86.Insn.AluOp → Alu
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor

def ofCarryOp : X86.Insn.CarryOp → Alu
  | .adc => .adc | .sbb => .sbb

def ofUnaryOp : X86.Insn.UnaryOp → Unary
  | .inc => .inc | .dec => .dec | .neg => .neg

def ofShiftOp : X86.Insn.ShiftOp → Shift
  | .shl => .shl | .shr => .shr | .sar => .sar | .rol => .rol | .ror => .ror

def ofShiftCount : X86.Insn.ShiftCount → Count
  | .cl => .cl
  | .imm k => .imm k.toNat

def ofBtOp : X86.Insn.BtOp → BitOp
  | .bts => .bts | .btr => .btr | .btc => .btc

/-! ## Translation to `Lift.Instr` (for all existing instructions) -/

/-- Translate a Rattle `X86.Instr` into `MachineChecked.X86.Lift.Instr` when it lies in the
    existing `Lift.Instr` IR. Returns `none` for newly-lifted or unsupported instructions. -/
def toLiftInstr? (nextRip : BitVec 64) : X86.Instr → Option Lift.Instr
  | .move m =>
    match m with
    | .mov sz ops => do
      let (dst, src) ← ofTwoOps? nextRip ops
      return .mov (ofSize sz) dst src
    | .extend sign dsz dst ssz src => do
      let d ← ofGpr? dst
      let s ← ofRegMem? nextRip src
      let signed := match sign with | .signed => true | .unsigned => false
      -- `movsxd` / `movzx` / `movsx` / `cbw` / `cwde` / `cdqe`: handle all sizes uniformly!
      if dsz.size == ssz.size then
        return .mov (ofSize dsz.size) (.reg d) (.loc s)
      else
        return .movx signed (ofSize dsz.size) (ofSize ssz.size) d s
    | .cwd sz => some (.widenD (ofSize sz.size))
    | .bswap sz dst => do
      if sz == .b16 then none else return .bswap (ofSize sz.size) (← ofGpr? dst)
    | .lea sz dst src => do
      return .lea (ofSize sz.size) (← ofGpr? dst) (← ofAddr? nextRip src)
    | .cmovcc c sz (.inPlace dst) src => do
      return .cmov (ofCond c) (ofSize sz.size) (← ofGpr? dst) (← ofRegMem? nextRip src)
    | .nop => some .nop
    | .ud2 => some .ud2
    | _ => none
  | .exchange ex =>
    match ex with
    | .xchg sz l (.low r) => do
      -- Works for 16/32/64; 8-bit xchg (including high-byte regs) is lifted directly below
      if sz == .b8 then none
      else return .xchg (ofSize sz) (← ofRegMem? nextRip l) (← ofGpr? r)
    | _ => none
  | .stack st =>
    match st with
    | .push .b64 src => do return .push (← ofRegMemImm? nextRip src)
    | .pop .b64 dst => do return .pop (← ofRegMem? nextRip dst)
    | .leave .b64 => some .leave
    | _ => none
  | .arithmetic ar =>
    match ar with
    | .alu op sz (.inPlace ops) .set => do
      let (dst, src) ← ofRmwOps? nextRip ops
      return .alu (ofAluOp op) (ofSize sz) dst src
    | .withCarry op sz (.inPlace ops) => do
      let (dst, src) ← ofRmwOps? nextRip ops
      return .alu (ofCarryOp op) (ofSize sz) dst src
    | .unary op sz (.inPlace dst) .set => do
      return .unary (ofUnaryOp op) (ofSize sz) (← ofRmwDest? nextRip dst)
    | .not sz (.inPlace dst) => do
      return .unary .not (ofSize sz) (← ofRmwDest? nextRip dst)
    | .cmp sz ops => do
      let (dst, src) ← ofTwoOps? nextRip ops
      return .alu .cmp (ofSize sz) dst src
    | .test sz l r => do
      return .test (ofSize sz) (← ofRegMem? nextRip l) (← ofRegImm? r)
    | .mul sign sz src .set => do
      let signed := match sign with | .signed => true | .unsigned => false
      return .mul signed (ofSize sz) (← ofRegMem? nextRip src)
    | .imul sz (.inPlace dst) src .set => do
      let d ← ofGpr? dst
      let s ← ofRegMem? nextRip src
      return .imul (ofSize sz.size) d (.loc (.reg d)) (.loc s)
    | .imulImm sz dst src fac .set => do
      let d ← ofGpr? dst
      let s ← ofRegMem? nextRip src
      return .imul (ofSize sz.size) d (.loc s) (.imm (fac.signExtend 64))
    | .div sign sz src .set => do
      let signed := match sign with | .signed => true | .unsigned => false
      return .div signed (ofSize sz) (← ofRegMem? nextRip src)
    | _ => none
  | .shift sh =>
    match sh with
    | .shift op sz (.inPlace dst) cnt .set => do
      return .shift (ofShiftOp op) (ofSize sz) (← ofRegMem? nextRip dst) (ofShiftCount cnt)
    | .doubleShift dir sz (.inPlace dst) fill cnt .set => do
      if sz == .b16 then none
      else
        let left := match dir with | .left => true | .right => false
        return .shiftd left (ofSize sz.size) (← ofRegMem? nextRip dst) (← ofGpr? fill) (ofShiftCount cnt)
    | _ => none
  | .bitOps bo =>
    match bo with
    | .bt sz base off => do
      -- Memory + register bit offset accesses unbounded bit string (not lifted)
      match base, off with
      | .mem _, .reg _ => none
      | _, _ => return .bit .bt (ofSize sz.size) (← ofRegMem? nextRip base) (← ofRegImm? off)
    | .bitModify op sz base off => do
      match base, off with
      | .mem _ _, .reg _ => none
      | _, _ => return .bit (ofBtOp op) (ofSize sz.size) (← ofRmwDest? nextRip base) (← ofRegImm? off)
    | .scan half sz dst src => do
      let op : Scan := match half with | .low => .bsf | .high => .bsr
      return .scan op (ofSize sz.size) (← ofGpr? dst) (← ofRegMem? nextRip src)
    | .countZeros half sz dst src .set => do
      let op : Scan := match half with | .low => .tzcnt | .high => .lzcnt
      return .scan op (ofSize sz.size) (← ofGpr? dst) (← ofRegMem? nextRip src)
    | .setcc c dst => do
      return .setcc (ofCond c) (← ofRegMem? nextRip dst)
    | _ => none
  | .branch br =>
    match br with
    | .jcc c .b64 off => some (.jcc (ofCond c) (nextRip + off))
    | .jmp .b64 off => some (.jmp (nextRip + off))
    | .jmpIndirect _ .b64 tgt => do return .jmpTo (← ofRegMem? nextRip tgt)
    | .call .b64 off => some (.call (nextRip + off))
    | .callIndirect _ .b64 tgt => do return .callTo (← ofRegMem? nextRip tgt)
    | .ret .b64 popB => if popB == 0#16 then some .ret else none
    | _ => none
  | .far f =>
    match f with
    | .syscall => some .syscall
    | .int3 => some .int3
    | _ => none
  | .string s =>
    if s.addressSize != .b64 then none
    else match s.op with
    | .movs seg times =>
      if seg == .fs || seg == .gs then none
      else some (.movs (ofSize s.size) (match times with | .once => false | .counted => true))
    | .stos times =>
      some (.stos (ofSize s.size) (match times with | .once => false | .counted => true))
    | _ => none
  | .flag fl =>
    match fl with
    | .cld => some .cld
    | .std => some .std
    | _ => none
  | .cache ca =>
    match ca with
    | .pause | .sfence | .lfence | .mfence => some .nop
    | _ => none
  | .cet ce =>
    match ce with
    | .endbr64 | .endbr32 => some .nop
    | _ => none
  | _ => none

/-! ## Direct Lprog Lifting for Newly-Unlocked Instructions (`xchg` 8-bit, `xadd`, `cmpxchg`, `clc`/`stc`/`cmc`) -/

/-- Lift one Rattle-decoded `X86.Instr` into `Lprog.X86`. Handles everything in `Lift.liftI`
    plus CET `endbr64`/`endbr32`, fences, `clc`/`stc`/`cmc`, 8-bit `xchg`, `xadd`, `cmpxchg`,
    and 32-bit `movsxd`. -/
def liftRattleI (cx : Linked.Cx) (_ : Option (Linked.At (Option X86.Instr)))
    (i : Linked.At (Option X86.Instr)) : Lcmd O Reg :=
  let o (ops : List O) : Lcmd O Reg := ops.map .Lopn
  match i.instr with
  | none => [.Labort]
  | some xi =>
    match toLiftInstr? i.next xi with
    | some li =>
      liftI cx none { addr := i.addr, size := i.size, instr := some li }
    | none =>
      match xi with
      -- Flag toggles (`clc`, `stc`, `cmc`)
      | .flag .clc => o [.set .cf (num 0)]
      | .flag .stc => o [.set .cf (num 1)]
      | .flag .cmc => o [.set .cf (flip (r .cf))]
      -- 8-bit `xchg` (supports both low regs and `ah`/`ch`/`dh`/`bh` + memory!)
      | .exchange (.xchg .b8 l rreg) =>
        match ofRegMem? i.next l, ofReg? rreg with
        | some dl, some sl =>
          let (la, va) := rdLoc .b .t4 dl
          let (lb, vb) := rdLoc .b .t5 sl
          -- Write memory first if `dl` is memory so we don't clobber an address register
          match dl with
          | .mem _ => o (la ++ lb ++ [.set .t0 va, .set .t1 vb] ++ wr .b dl (r .t1) ++ wr .b sl (r .t0))
          | _      => o (la ++ lb ++ [.set .t0 va, .set .t1 vb] ++ wr .b sl (r .t0) ++ wr .b dl (r .t1))
        | _, _ => [.Labort]
      -- `xadd dst, src` (8/16/32/64, with or without `lock`):
      --   temp := dst + src; src := old_dst; dst := temp; flags := addFlags(old_dst, src)
      | .exchange (.xadd sz dst rreg) =>
        match ofRmwDest? i.next dst, ofReg? rreg with
        | some dl, some sl =>
          let s := ofSize sz
          let (la, va) := rdLoc s .t4 dl
          let (lb, vb) := rdLoc s .t5 sl
          -- Save old `dst` in `t3` (aluOps for `.add` only touches `t0` and flags).
          let body := la ++ lb ++ [.set .t3 va] ++ aluOps .add s (r .t3) vb
          match dl with
          | .mem _ => o (body ++ wr s dl (r .t0) ++ wr s sl (r .t3))
          | _      => o (body ++ wr s sl (r .t3) ++ wr s dl (r .t0))
        | _, _ => [.Labort]
      -- `cmpxchg dst, src` (8/16/32/64, with or without `lock`):
      --   cmp acc, dst (sets CF/ZF/SF/OF/PF);
      --   if ZF == 1 then dst := src (leaving RAX completely untouched!)
      --   else acc := dst (leaving memory written back unchanged / reg untouched!)
      | .exchange (.cmpxchg sz dst rreg) =>
        match ofRmwDest? i.next dst, ofReg? rreg with
        | some dl, some sl =>
          let s := ofSize sz
          let (la, va) := rdLoc s .t4 dl
          let (lb, vb) := rdLoc s .t5 sl
          -- `t3` holds old `dst`, `t2` holds `src`; `aluOps .cmp` sets flags from `low s rax - t3`.
          let cmpPart := la ++ lb ++ [.set .t3 va, .set .t2 vb] ++ aluOps .cmp s (low s (r .rax)) (r .t3)
          -- On `zf == 1`, write `t2` to `dl`; on `zf == 0`, keep old `t3` in `dl`.
          let dstWrite := wr s dl (choose (r .zf) (r .t2) (r .t3))
          -- On `zf == 0`, update accumulator (`al`/`ax`/`eax`/`rax`); on `zf == 1`, keep FULL `rax`!
          let accNew : E :=
            match s with
            | .q | .d => r .t3
            | .w => bor (band (r .rax) (bnot (ones 16))) (r .t3)
            | .b => bor (band (r .rax) (bnot (ones 8))) (r .t3)
          let accWrite : List O := [.set .rax (choose (r .zf) (r .rax) accNew)]
          -- Write `dl` first when `dl` is memory (in case `rax` is used in its address!), else
          -- if `dl` is `.reg 0` (`rax`), `zf == 1` writes `t2` (via `dstWrite`) and `zf == 0`
          -- writes `t3` (= `old rax`) — wait: for `cmpxchg eax, src` when `zf == 0`, `rax` gets
          -- zero-extended `t3`, which matches `wr .d (.reg 0) (choose zf t2 t3)`!
          match dl with
          | .reg 0 => o (cmpPart ++ dstWrite)
          | _      => o (cmpPart ++ dstWrite ++ accWrite)
        | _, _ => [.Labort]
      | _ => [.Labort]

/-- Lift an entire program decoded with `x86CodeRattle` to `Lprog`. -/
def liftRattleX86 (fns : List (Linked.Fun (Option X86.Instr))) : Lprog O Reg :=
  Linked.liftProgram liftRattleI fns

/-! ## Hybrid Fast-Path + Rattle Fallback

Runs the exhaustively-audited fast scalar decoder (`Lift.decode`) first (>2M insns/sec) and
falls back to Rattle's formal `X86.decode` only when `Lift.decode` returns `none` (`endbr64`,
`xadd`, `cmpxchg`, 8-bit `xchg`, 32-bit `movsxd`, fences, `clc`/`stc`/`cmc`, non-last `REX`,
`66 C9`, and length-preserving resynchronization past cold SIMD/AVX/system instructions). -/

inductive HybridInstr where
  | fast (i : Lift.Instr)
  | rattle (i : X86.Instr)

/-- Hybrid decode: fast path first, Rattle `X86.decode` fallback on `none`. -/
def decodeHybridAt (bs : ByteArray) (pos : Nat) (addr : BitVec 64) : Option (HybridInstr × Nat) :=
  match MachineChecked.X86.Lift.decode bs pos addr with
  | some (i, n) => some (.fast i, n)
  | none => (decodeRattleAt bs pos).map fun (xi, n) => (.rattle xi, n)

/-- Hybrid function disassembly: fast-path speed on common scalar instructions + Rattle
    coverage and exact-length resynchronization past cold SIMD/system instructions. -/
def x86CodeHybrid (bs : ByteArray) (addr : Nat) : Array (Linked.At (Option HybridInstr)) := Id.run do
  let mut out := #[]
  let mut pos := 0
  for _ in [0 : bs.size] do
    if pos ≥ bs.size then break
    let a := BitVec.ofNat 64 (addr + pos)
    match decodeHybridAt bs pos a with
    | some (i, n) =>
      out := out.push { addr := a, size := n, instr := some i }
      pos := pos + n
    | none =>
      out := out.push { addr := a, size := bs.size - pos, instr := none }
      pos := bs.size
  return out

/-- Lift one hybrid-decoded instruction into `Lprog.X86`. -/
def liftHybridI (cx : Linked.Cx) (_ : Option (Linked.At (Option HybridInstr)))
    (i : Linked.At (Option HybridInstr)) : Lcmd O Reg :=
  match i.instr with
  | none => [.Labort]
  | some (.fast li) =>
    liftI cx none { addr := i.addr, size := i.size, instr := some li }
  | some (.rattle xi) =>
    liftRattleI cx none { addr := i.addr, size := i.size, instr := some xi }

def liftHybridX86 (fns : List (Linked.Fun (Option HybridInstr))) : Lprog O Reg :=
  Linked.liftProgram liftHybridI fns

end MachineChecked.X86.Lift.RattleLift
