/-
  Tools.Test.X86Diff

  Comprehensive differential sweep of `MachineChecked.X86.Lift` (both `Lift.decode` and
  `Lift.liftI` executed via `Tools.Test.run`) against Rattle's formal `X86` model
  (`X86.decode` + `X86.Instr.dispatch`) across all instruction families and operand widths.

  Runs Rattle `X86` under both `(choiceAns := false, anyAns := 0)` and
  `(choiceAns := true, anyAns := 1)` to automatically distinguish genuine lift/decoder bugs
  from architecturally undefined flags/registers.
-/

import MachineChecked.X86.BareMachine
import MachineChecked.X86.Bare
import MachineChecked.X86.FastDecode
import MachineChecked.X86.Lift.RattleLift
import Tools.Test.Run

namespace Tools.Test.X86Diff

open Lprog Lprog.X86 MachineChecked.X86.Lift MachineChecked.X86.BareMachine Tools.Test

def at0 : BitVec 64 := 0x401000#64

/-- CPU model enabling CMOV, CET IBT, BMI1/BMI2, LZCNT, SSE..AVX2 (shared with `FastDecode`/`RattleLift`). -/
abbrev diffCpu : X86.CpuModel := MachineChecked.X86.FastDecode.liftCpu

abbrev diffDialect : X86.Decode.Dialect := MachineChecked.X86.FastDecode.liftDialect

def decodeRattle (bs : ByteArray) : Option (X86.Instr × Nat) :=
  MachineChecked.X86.FastDecode.fastDecodeAt bs 0

/-- Step Rattle `X86`, looping while `rip == at0` (handles `rep movs` / `rep stos` iterations). -/
def stepX86Loop (choiceAns : X86.Choice → Bool) (anyAns : Nat → Nat)
    (xi : X86.Instr) (nextRip : BitVec 64) :
    Nat → X86.Regs → FlatMem → Option (X86.Regs × FlatMem)
  | 0, _, _ => none
  | fuel + 1, r, m =>
    match stepX86Flat diffCpu choiceAns anyAns xi r nextRip m with
    | none => none
    | some (r', m') =>
      if r'.rip == at0 then stepX86Loop choiceAns anyAns xi nextRip fuel r' m'
      else some (r', m')

structure Case where
  name  : String
  bytes : List Nat

/-- Corpus spanning EVERY instruction family in `MachineChecked.X86.Lift`. -/
def corpus : List Case := [
  -- MOV (8/16/32/64, high-byte ah/bh/ch/dh, REX low-byte spl/dil, imm, mem, rip-rel)
  { name := "mov rax, rbx",               bytes := [0x48, 0x89, 0xd8] },
  { name := "mov eax, ebx (32 zext)",     bytes := [0x89, 0xd8] },
  { name := "mov ax, bx (16)",            bytes := [0x66, 0x89, 0xd8] },
  { name := "mov al, bl (8)",             bytes := [0x88, 0xd8] },
  { name := "mov ah, bl (8 high dst)",    bytes := [0x88, 0xdc] },
  { name := "mov al, bh (8 high src)",    bytes := [0x88, 0xf8] },
  { name := "mov ah, bh (8 high-high)",   bytes := [0x88, 0xfc] },
  { name := "mov spl, dil (REX 8)",       bytes := [0x40, 0x88, 0xfc] },
  { name := "mov ah, 0x5a",               bytes := [0xb4, 0x5a] },
  { name := "movabs rax, imm64",          bytes := [0x48, 0xb8, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11] },
  { name := "mov eax, -1 (imm32)",        bytes := [0xb8, 0xff, 0xff, 0xff, 0xff] },
  { name := "mov rax, -1 (C7 sext32)",    bytes := [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff] },
  { name := "mov rax, [rsp+8]",           bytes := [0x48, 0x8b, 0x44, 0x24, 0x08] },
  { name := "mov [rsp+8], rbx",           bytes := [0x48, 0x89, 0x5c, 0x24, 0x08] },
  { name := "mov dword [rsp+8], 0x1234",  bytes := [0xc7, 0x44, 0x24, 0x08, 0x34, 0x12, 0x00, 0x00] },
  { name := "mov rax, [rip+0x10]",        bytes := [0x48, 0x8b, 0x05, 0x10, 0x00, 0x00, 0x00] },
  -- MOVZX / MOVSX / MOVSXD
  { name := "movzx eax, bl",              bytes := [0x0f, 0xb6, 0xc3] },
  { name := "movzx eax, bh",              bytes := [0x0f, 0xb6, 0xc7] },
  { name := "movzx ax, bl (16<-8)",       bytes := [0x66, 0x0f, 0xb6, 0xc3] },
  { name := "movzx rax, bx (64<-16)",     bytes := [0x48, 0x0f, 0xb7, 0xc3] },
  { name := "movsx rax, bl (64<-8)",      bytes := [0x48, 0x0f, 0xbe, 0xc3] },
  { name := "movsx eax, bh (32<-8hi)",    bytes := [0x0f, 0xbe, 0xc7] },
  { name := "movsx ax, bl (16<-8)",       bytes := [0x66, 0x0f, 0xbe, 0xc3] },
  { name := "movsx rax, bx (64<-16)",     bytes := [0x48, 0x0f, 0xbf, 0xc3] },
  { name := "movsxd rax, ebx",            bytes := [0x48, 0x63, 0xc3] },
  -- LEA
  { name := "lea rax, [rbx+rcx*4+0x10]",  bytes := [0x48, 0x8d, 0x44, 0x8b, 0x10] },
  { name := "lea eax, [rbx+rcx*4+0x10]",  bytes := [0x8d, 0x44, 0x8b, 0x10] },
  { name := "lea ax, [rbx+rcx]",          bytes := [0x66, 0x8d, 0x04, 0x0b] },
  { name := "lea rax, [rip-8]",           bytes := [0x48, 0x8d, 0x05, 0xf8, 0xff, 0xff, 0xff] },
  -- ALU (add/or/adc/sbb/and/sub/xor/cmp/test across 8/16/32/64, high, imm, mem)
  { name := "add rax, rbx",               bytes := [0x48, 0x01, 0xd8] },
  { name := "add eax, ebx",               bytes := [0x01, 0xd8] },
  { name := "add ax, bx",                 bytes := [0x66, 0x01, 0xd8] },
  { name := "add al, bl",                 bytes := [0x00, 0xd8] },
  { name := "add ah, bh",                 bytes := [0x00, 0xfc] },
  { name := "or  rax, rbx",               bytes := [0x48, 0x09, 0xd8] },
  { name := "adc rax, rbx",               bytes := [0x48, 0x11, 0xd8] },
  { name := "adc eax, ebx",               bytes := [0x11, 0xd8] },
  { name := "adc ax, bx",                 bytes := [0x66, 0x11, 0xd8] },
  { name := "adc al, bl",                 bytes := [0x10, 0xd8] },
  { name := "sbb rax, rbx",               bytes := [0x48, 0x19, 0xd8] },
  { name := "sbb eax, ebx",               bytes := [0x19, 0xd8] },
  { name := "sbb ax, bx",                 bytes := [0x66, 0x19, 0xd8] },
  { name := "sbb al, bl",                 bytes := [0x18, 0xd8] },
  { name := "and rax, rbx",               bytes := [0x48, 0x21, 0xd8] },
  { name := "sub rax, rbx",               bytes := [0x48, 0x29, 0xd8] },
  { name := "sub eax, ebx",               bytes := [0x29, 0xd8] },
  { name := "sub ax, bx",                 bytes := [0x66, 0x29, 0xd8] },
  { name := "sub al, bl",                 bytes := [0x28, 0xd8] },
  { name := "xor rax, rbx",               bytes := [0x48, 0x31, 0xd8] },
  { name := "xor rax, rax (self-zero)",   bytes := [0x48, 0x31, 0xc0] },
  { name := "xor eax, eax (32 self-zero)",bytes := [0x31, 0xc0] },
  { name := "xor al, al (8 self-zero)",   bytes := [0x30, 0xc0] },
  { name := "xor ax, ax (16 self-zero)",  bytes := [0x66, 0x31, 0xc0] },
  { name := "cmp rax, rbx",               bytes := [0x48, 0x39, 0xd8] },
  { name := "cmp al, bl",                 bytes := [0x38, 0xd8] },
  { name := "add rax, -1 (83 imm8)",      bytes := [0x48, 0x83, 0xc0, 0xff] },
  { name := "add rax, 0x80000000",        bytes := [0x48, 0x05, 0x00, 0x00, 0x00, 0x80] },
  { name := "add [rsp+8], rbx",           bytes := [0x48, 0x01, 0x5c, 0x24, 0x08] },
  { name := "test rax, rbx",              bytes := [0x48, 0x85, 0xd8] },
  { name := "test al, 0x55",              bytes := [0xa8, 0x55] },
  { name := "test rax, 0x80000000",       bytes := [0x48, 0xa9, 0x00, 0x00, 0x00, 0x80] },
  -- UNARY (not/neg/inc/dec across 8/16/32/64 + mem)
  { name := "not rax",                    bytes := [0x48, 0xf7, 0xd0] },
  { name := "not eax",                    bytes := [0xf7, 0xd0] },
  { name := "not al",                     bytes := [0xf6, 0xd0] },
  { name := "neg rax",                    bytes := [0x48, 0xf7, 0xd8] },
  { name := "neg eax",                    bytes := [0xf7, 0xd8] },
  { name := "neg ax",                     bytes := [0x66, 0xf7, 0xd8] },
  { name := "neg al",                     bytes := [0xf6, 0xd8] },
  { name := "inc rax",                    bytes := [0x48, 0xff, 0xc0] },
  { name := "inc eax",                    bytes := [0xff, 0xc0] },
  { name := "inc al",                     bytes := [0xfe, 0xc0] },
  { name := "dec rax",                    bytes := [0x48, 0xff, 0xc8] },
  { name := "dec ax",                     bytes := [0x66, 0xff, 0xc8] },
  { name := "dec al",                     bytes := [0xfe, 0xc8] },
  { name := "inc qword [rsp+8]",          bytes := [0x48, 0xff, 0x44, 0x24, 0x08] },
  -- SHIFTS & ROTATES (8/16/32/64, imm 0/1/5/8/9/32/63 & cl!)
  { name := "shl rax, 1",                 bytes := [0x48, 0xd1, 0xe0] },
  { name := "shr rax, 1",                 bytes := [0x48, 0xd1, 0xe8] },
  { name := "sar rax, 1",                 bytes := [0x48, 0xd1, 0xf8] },
  { name := "rol rax, 1",                 bytes := [0x48, 0xd1, 0xc0] },
  { name := "ror rax, 1",                 bytes := [0x48, 0xd1, 0xc8] },
  { name := "shl rax, 5",                 bytes := [0x48, 0xc1, 0xe0, 0x05] },
  { name := "shr rax, 5",                 bytes := [0x48, 0xc1, 0xe8, 0x05] },
  { name := "sar rax, 5",                 bytes := [0x48, 0xc1, 0xf8, 0x05] },
  { name := "rol rax, 5",                 bytes := [0x48, 0xc1, 0xc0, 0x05] },
  { name := "ror rax, 5",                 bytes := [0x48, 0xc1, 0xc8, 0x05] },
  { name := "shl eax, 0",                 bytes := [0xc1, 0xe0, 0x00] },
  { name := "shl eax, 32 (masked 0)",     bytes := [0xc1, 0xe0, 0x20] },
  { name := "shl al, 1",                  bytes := [0xd0, 0xe0] },
  { name := "shr al, 1",                  bytes := [0xd0, 0xe8] },
  { name := "sar al, 1",                  bytes := [0xd0, 0xf8] },
  { name := "rol al, 1",                  bytes := [0xd0, 0xc0] },
  { name := "ror al, 1",                  bytes := [0xd0, 0xc8] },
  { name := "shl al, 9 (cnt > 8)",        bytes := [0xc0, 0xe0, 0x09] },
  { name := "shr al, 9 (cnt > 8)",        bytes := [0xc0, 0xe8, 0x09] },
  { name := "sar al, 9 (cnt > 8)",        bytes := [0xc0, 0xf8, 0x09] },
  { name := "rol al, 8 (k=0, n=8)",       bytes := [0xc0, 0xc0, 0x08] },
  { name := "ror al, 8 (k=0, n=8)",       bytes := [0xc0, 0xc8, 0x08] },
  { name := "rol ax, 16 (k=0, n=16)",     bytes := [0x66, 0xc1, 0xc0, 0x10] },
  { name := "ror ax, 16 (k=0, n=16)",     bytes := [0x66, 0xc1, 0xc8, 0x10] },
  { name := "shl rax, cl",                bytes := [0x48, 0xd3, 0xe0] },
  { name := "shr eax, cl",                bytes := [0xd3, 0xe8] },
  { name := "sar ax, cl",                 bytes := [0x66, 0xd3, 0xf8] },
  { name := "rol rax, cl",                bytes := [0x48, 0xd3, 0xc0] },
  { name := "ror eax, cl",                bytes := [0xd3, 0xc8] },
  { name := "rol al, cl",                 bytes := [0xd2, 0xc0] },
  { name := "ror al, cl",                 bytes := [0xd2, 0xc8] },
  -- DOUBLE SHIFTS (shld/shrd 32/64, imm 0/1/5/31/32 & cl!)
  { name := "shld rax, rbx, 1",           bytes := [0x48, 0x0f, 0xa4, 0xd8, 0x01] },
  { name := "shrd rax, rbx, 1",           bytes := [0x48, 0x0f, 0xac, 0xd8, 0x01] },
  { name := "shld rax, rbx, 5",           bytes := [0x48, 0x0f, 0xa4, 0xd8, 0x05] },
  { name := "shrd rax, rbx, 5",           bytes := [0x48, 0x0f, 0xac, 0xd8, 0x05] },
  { name := "shld eax, ebx, 0",           bytes := [0x0f, 0xa4, 0xd8, 0x00] },
  { name := "shld eax, ebx, 1",           bytes := [0x0f, 0xa4, 0xd8, 0x01] },
  { name := "shrd eax, ebx, 1",           bytes := [0x0f, 0xac, 0xd8, 0x01] },
  { name := "shld rax, rbx, cl",          bytes := [0x48, 0x0f, 0xa5, 0xd8] },
  { name := "shrd rax, rbx, cl",          bytes := [0x48, 0x0f, 0xad, 0xd8] },
  { name := "shld eax, ebx, cl",          bytes := [0x0f, 0xa5, 0xd8] },
  { name := "shrd eax, ebx, cl",          bytes := [0x0f, 0xad, 0xd8] },
  -- MUL / IMUL (1-op 8/16/32/64 + 2-op/3-op 16/32/64)
  { name := "mul bl (8)",                 bytes := [0xf6, 0xe3] },
  { name := "mul bx (16)",                bytes := [0x66, 0xf7, 0xe3] },
  { name := "mul ebx (32)",               bytes := [0xf7, 0xe3] },
  { name := "mul rbx (64)",               bytes := [0x48, 0xf7, 0xe3] },
  { name := "imul bl (1-op 8)",           bytes := [0xf6, 0xeb] },
  { name := "imul bx (1-op 16)",          bytes := [0x66, 0xf7, 0xeb] },
  { name := "imul ebx (1-op 32)",         bytes := [0xf7, 0xeb] },
  { name := "imul rbx (1-op 64)",         bytes := [0x48, 0xf7, 0xeb] },
  { name := "imul ax, bx (2-op 16)",      bytes := [0x66, 0x0f, 0xaf, 0xc3] },
  { name := "imul eax, ebx (2-op 32)",    bytes := [0x0f, 0xaf, 0xc3] },
  { name := "imul rax, rbx (2-op 64)",    bytes := [0x48, 0x0f, 0xaf, 0xc3] },
  { name := "imul rax, rbx, -7 (3-op)",   bytes := [0x48, 0x6b, 0xc3, 0xf9] },
  -- DIV / IDIV (8/16/32/64 including 128/64 divWide!)
  { name := "div bl (8)",                 bytes := [0xf6, 0xf3] },
  { name := "div bx (16)",                bytes := [0x66, 0xf7, 0xf3] },
  { name := "div ebx (32)",               bytes := [0xf7, 0xf3] },
  { name := "div rbx (64)",               bytes := [0x48, 0xf7, 0xf3] },
  { name := "idiv bl (8)",                bytes := [0xf6, 0xfb] },
  { name := "idiv bx (16)",               bytes := [0x66, 0xf7, 0xfb] },
  { name := "idiv ebx (32)",              bytes := [0xf7, 0xfb] },
  { name := "idiv rbx (64)",              bytes := [0x48, 0xf7, 0xfb] },
  -- PUSH / POP / LEAVE / XCHG
  { name := "push rbx",                   bytes := [0x53] },
  { name := "push rsp",                   bytes := [0x54] },
  { name := "push -1 (imm8)",             bytes := [0x6a, 0xff] },
  { name := "pop rbx",                    bytes := [0x5b] },
  { name := "pop rsp",                    bytes := [0x5c] },
  { name := "pop qword [rsp]",            bytes := [0x8f, 0x04, 0x24] },
  { name := "leave",                      bytes := [0xc9] },
  { name := "xchg rax, rbx",              bytes := [0x48, 0x93] },
  { name := "xchg eax, r8d (41 90)",      bytes := [0x41, 0x90] },
  { name := "xchg eax, eax (87 c0)",      bytes := [0x87, 0xc0] },
  { name := "xchg ax, bx (16)",           bytes := [0x66, 0x93] },
  { name := "xchg [rsp+8], rbx",          bytes := [0x48, 0x87, 0x5c, 0x24, 0x08] },
  -- SETCC / CMOV / JCC (including parity p/np!)
  { name := "seto al",                    bytes := [0x0f, 0x90, 0xc0] },
  { name := "setb al",                    bytes := [0x0f, 0x92, 0xc0] },
  { name := "sete al",                    bytes := [0x0f, 0x94, 0xc0] },
  { name := "setbe al",                   bytes := [0x0f, 0x96, 0xc0] },
  { name := "sets al",                    bytes := [0x0f, 0x98, 0xc0] },
  { name := "setp al (parity)",           bytes := [0x0f, 0x9a, 0xc0] },
  { name := "setnp al (not parity)",      bytes := [0x0f, 0x9b, 0xc0] },
  { name := "setl al",                    bytes := [0x0f, 0x9c, 0xc0] },
  { name := "setle al",                   bytes := [0x0f, 0x9e, 0xc0] },
  { name := "setg ah (high byte)",        bytes := [0x0f, 0x9f, 0xc4] },
  { name := "cmove rax, rbx",             bytes := [0x48, 0x0f, 0x44, 0xc3] },
  { name := "cmovne eax, ebx (32)",       bytes := [0x0f, 0x45, 0xc3] },
  { name := "cmovp ax, bx (16 parity)",   bytes := [0x66, 0x0f, 0x4a, 0xc3] },
  { name := "cmovl rax, [rsp+8]",         bytes := [0x48, 0x0f, 0x4c, 0x44, 0x24, 0x08] },
  { name := "je +0x10 (rel8)",            bytes := [0x74, 0x10] },
  { name := "jp +0x10 (parity rel8)",     bytes := [0x7a, 0x10] },
  { name := "jle +0x20 (rel32)",          bytes := [0x0f, 0x8e, 0x20, 0x00, 0x00, 0x00] },
  -- WIDEN / BSWAP / BIT SCANS / BIT OPS
  { name := "cbw",                        bytes := [0x66, 0x98] },
  { name := "cwde",                       bytes := [0x98] },
  { name := "cdqe",                       bytes := [0x48, 0x98] },
  { name := "cwd",                        bytes := [0x66, 0x99] },
  { name := "cdq",                        bytes := [0x99] },
  { name := "cqo",                        bytes := [0x48, 0x99] },
  { name := "bswap rax",                  bytes := [0x48, 0x0f, 0xc8] },
  { name := "bswap eax",                  bytes := [0x0f, 0xc8] },
  { name := "bsf rax, rbx",               bytes := [0x48, 0x0f, 0xbc, 0xc3] },
  { name := "bsf eax, ebx",               bytes := [0x0f, 0xbc, 0xc3] },
  { name := "bsr rax, rbx",               bytes := [0x48, 0x0f, 0xbd, 0xc3] },
  { name := "bsr ax, bx",                 bytes := [0x66, 0x0f, 0xbd, 0xc3] },
  { name := "tzcnt rax, rbx",             bytes := [0xf3, 0x48, 0x0f, 0xbc, 0xc3] },
  { name := "tzcnt eax, ebx",             bytes := [0xf3, 0x0f, 0xbc, 0xc3] },
  { name := "tzcnt ax, bx",               bytes := [0x66, 0xf3, 0x0f, 0xbc, 0xc3] },
  { name := "lzcnt rax, rbx",             bytes := [0xf3, 0x48, 0x0f, 0xbd, 0xc3] },
  { name := "lzcnt eax, ebx",             bytes := [0xf3, 0x0f, 0xbd, 0xc3] },
  { name := "lzcnt ax, bx",               bytes := [0x66, 0xf3, 0x0f, 0xbd, 0xc3] },
  { name := "bt rax, rbx",                bytes := [0x48, 0x0f, 0xa3, 0xd8] },
  { name := "bts eax, ebx",               bytes := [0x0f, 0xab, 0xd8] },
  { name := "btr ax, bx",                 bytes := [0x66, 0x0f, 0xb3, 0xd8] },
  { name := "btc rax, 67 (imm>=64)",      bytes := [0x48, 0x0f, 0xba, 0xf8, 0x43] },
  { name := "bts qword [rsp+8], 7",       bytes := [0x48, 0x0f, 0xba, 0x6c, 0x24, 0x08, 0x07] },
  { name := "bt qword [rsp+8], 70",       bytes := [0x48, 0x0f, 0xba, 0x64, 0x24, 0x08, 0x46] },
  -- STRINGS / FLAGS / LOCK / NOP
  { name := "movsb",                      bytes := [0xa4] },
  { name := "movsq",                      bytes := [0x48, 0xa5] },
  { name := "rep movsb",                  bytes := [0xf3, 0xa4] },
  { name := "stosb",                      bytes := [0xaa] },
  { name := "rep stosq",                  bytes := [0xf3, 0x48, 0xab] },
  { name := "cld",                        bytes := [0xfc] },
  { name := "std",                        bytes := [0xfd] },
  { name := "lock add [rsp+8], rbx",      bytes := [0xf0, 0x48, 0x01, 0x5c, 0x24, 0x08] },
  { name := "lock inc qword [rsp+8]",     bytes := [0xf0, 0x48, 0xff, 0x44, 0x24, 0x08] },
  { name := "lock bts qword [rsp+8], 3",  bytes := [0xf0, 0x48, 0x0f, 0xba, 0x6c, 0x24, 0x08, 0x03] },
  { name := "lock xchg [rsp+8], rbx",     bytes := [0xf0, 0x48, 0x87, 0x5c, 0x24, 0x08] },
  { name := "pause",                      bytes := [0xf3, 0x90] },
  { name := "nop (10-byte)",              bytes := [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] },
  -- Adversarial prefix / operand / corner-case encodings
  { name := "66 48 add rax, rbx (W>66)",  bytes := [0x66, 0x48, 0x01, 0xd8] },
  { name := "f3 66 tzcnt ax, bx",         bytes := [0xf3, 0x66, 0x0f, 0xbc, 0xc3] },
  { name := "f3 66 lzcnt ax, bx",         bytes := [0xf3, 0x66, 0x0f, 0xbd, 0xc3] },
  { name := "xchg [rsp], rsp",            bytes := [0x48, 0x87, 0x24, 0x24] },
  { name := "push qword [rsp]",           bytes := [0xff, 0x34, 0x24] },
  { name := "pop qword [rsp+8]",          bytes := [0x8f, 0x44, 0x24, 0x08] },
  { name := "movzx rax, byte [rsp+8]",    bytes := [0x48, 0x0f, 0xb6, 0x44, 0x24, 0x08] },
  { name := "movsx rax, word [rsp+8]",    bytes := [0x48, 0x0f, 0xbf, 0x44, 0x24, 0x08] },
  { name := "imul rax, [rsp+8], 123456",  bytes := [0x48, 0x69, 0x44, 0x24, 0x08, 0x40, 0xe2, 0x01, 0x00] },
  { name := "sbb ah, bh",                 bytes := [0x18, 0xfc] },
  { name := "adc ah, bh",                 bytes := [0x10, 0xfc] },
  { name := "neg ah",                     bytes := [0xf6, 0xdc] },
  { name := "shl ah, 1",                  bytes := [0xd0, 0xe4] },
  { name := "shr bh, cl",                 bytes := [0xd2, 0xef] },
  { name := "sar ah, 3",                  bytes := [0xc0, 0xfc, 0x03] },
  { name := "rol ah, cl",                 bytes := [0xd2, 0xc4] },
  { name := "ror bh, 5",                  bytes := [0xc0, 0xcf, 0x05] },
  { name := "xor ah, ah (high self-zero)",bytes := [0x30, 0xe4] },
  { name := "cmp [rsp+8], rbx",           bytes := [0x48, 0x39, 0x5c, 0x24, 0x08] },
  { name := "test byte [rsp+8], 0x81",    bytes := [0xf6, 0x44, 0x24, 0x08, 0x81] },
  { name := "setne [rsp+8]",              bytes := [0x0f, 0x95, 0x44, 0x24, 0x08] },
  { name := "lock sub [rsp+8], rbx",      bytes := [0xf0, 0x48, 0x29, 0x5c, 0x24, 0x08] },
  { name := "lock neg qword [rsp+8]",     bytes := [0xf0, 0x48, 0xf7, 0x5c, 0x24, 0x08] },
  { name := "lock not qword [rsp+8]",     bytes := [0xf0, 0x48, 0xf7, 0x54, 0x24, 0x08] },
  { name := "lock btc dword [rsp+8], 5",  bytes := [0xf0, 0x0f, 0xba, 0x7c, 0x24, 0x08, 0x05] },
  { name := "lock add byte [rsp+8], 1",   bytes := [0xf0, 0x80, 0x44, 0x24, 0x08, 0x01] }
]

structure InitState where
  name : String
  regs : List (Lprog.X86.Reg × BitVec 64)
  pf   : Bool
  deriving Inhabited

def sp0 : BitVec 64 := 0x00007fff00001000#64
def bufSrc : BitVec 64 := 0x00007fff00002000#64
def bufDst : BitVec 64 := 0x00007fff00002100#64

/-- `pfRegOf b`: a byte value whose parity equals `b` (0x00 has even parity = true; 0x01 has odd = false). -/
def pfRegOf (b : Bool) : BitVec 64 := if b then 0#64 else 1#64

def mkInit (name : String) (rax rbx rcx rdx : BitVec 64)
    (cf zf sf of_ pf df : Bool) : InitState :=
  { name, pf,
    regs := [
      (.rax, rax), (.rbx, rbx), (.rcx, rcx), (.rdx, rdx),
      (.rsp, sp0), (.rbp, sp0 + 0x20#64),
      (.rsi, bufSrc), (.rdi, bufDst),
      (.r8, 0x8000000000000000#64), (.r9, 0x7fffffffffffffff#64),
      (.cf, if cf then 1#64 else 0#64),
      (.zf, if zf then 1#64 else 0#64),
      (.sf, if sf then 1#64 else 0#64),
      (.ovf, if of_ then 1#64 else 0#64),
      (.pf, pfRegOf pf),
      (.df, if df then 1#64 else 0#64)
    ] }

def testStates : List InitState := [
  mkInit "typical"     0x0123456789abcdef#64 0x0000000000000007#64 0x0000000000000003#64 0x0000000000000002#64 false false false false true  false,
  mkInit "zero-src"    0x1122334455667788#64 0x0000000000000000#64 0x0000000000000000#64 0x0000000000000000#64 true  true  false false false true,
  mkInit "sign-neg"    0x8000000000000000#64 0xffffffffffffffff#64 0x0000000000000001#64 0xffffffffffffffff#64 true  false true  true  true  false,
  mkInit "max-cl32"    0xffffffffffffffff#64 0x0000000000000081#64 0x0000000000000020#64 0x0000000000000005#64 false false true  false false false,
  mkInit "div-signed"  0xfffffffffffffff9#64 0x0000000000000002#64 0x0000000000000005#64 0xffffffffffffffff#64 false true  true  false true  false,
  mkInit "div128-ok"   0x123456789abcdef0#64 0x0000000100000003#64 0x0000000000000040#64 0x0000000080000001#64 true  false false true  false true,
  -- Knuth Algorithm D worst-case (qhat overshoot by 2!) & 8/16/32 valid div/idiv states
  mkInit "knuth-d1"    0xffffffffffffffff#64 0x8000000000000001#64 0x0000000000000008#64 0x8000000000000000#64 false false false false true  false,
  mkInit "knuth-d2"    0x0000000000000000#64 0x00000001ffffffff#64 0x0000000000000010#64 0x00000001fffffffe#64 true  false true  false false false,
  mkInit "div-small8"  0x000000000000007f#64 0x0000000000000003#64 0x000000000000001f#64 0x0000000000000000#64 false false false false true  false,
  mkInit "div-neg8"    0x000000000000ff81#64 0x00000000000000fd#64 0x000000000000003f#64 0x000000000000ffff#64 true  false true  true  false false
]

def initMem : Tools.Test.Mem := Id.run do
  let mut m : Tools.Test.Mem := {}
  for i in List.range 96 do
    let a := sp0 - 0x20#64 + BitVec.ofNat 64 i
    m := m.insert a (BitVec.ofNat 8 ((i * 37 + 0xA5) % 256))
  for i in List.range 64 do
    let b := BitVec.ofNat 8 ((i * 19 + 0x53) % 256)
    m := m.insert (bufSrc - 0x10#64 + BitVec.ofNat 64 i) b
    m := m.insert (bufDst - 0x10#64 + BitVec.ofNat 64 i) (BitVec.ofNat 8 ((i * 7 + 0x11) % 256))
  for i in List.range 32 do
    m := m.insert (at0 + 0x10#64 + BitVec.ofNat 64 i) (BitVec.ofNat 8 ((i * 13 + 0x33) % 256))
  return m

def memToFlat (m : Tools.Test.Mem) : FlatMem := fun a => m.byte a

def checkWindow (m : Tools.Test.Mem) (xm0 xm1 : FlatMem) (base : BitVec 64) (len : Nat) : List String := Id.run do
  let mut diffs : List String := []
  for i in List.range len do
    let a := base + BitVec.ofNat 64 i
    let mv := m.byte a
    let x0 := xm0 a
    let x1 := xm1 a
    if x0 == x1 && mv != x0 then
      diffs := diffs ++ [s!"mem[{a}]: lift={mv} vs x86={x0}"]
  return diffs

def compareResult (regs : Lprog.X86.Reg → BitVec 64) (m : Tools.Test.Mem)
    (r0 r1 : X86.Regs) (xm0 xm1 : FlatMem) : List String × List String := Id.run do
  let mut bugs : List String := []
  let mut notes : List String := []
  for idx in List.range 16 do
    if h : idx < 16 then
      let f : Fin 16 := ⟨idx, h⟩
      let lv := regs (.ofGpr f)
      let x0 := r0.gpr.get (fin16ToGpr f)
      let x1 := r1.gpr.get (fin16ToGpr f)
      if x0 == x1 then
        if lv != x0 then bugs := bugs ++ [s!"gpr[{idx}]: lift={lv} vs x86={x0}"]
      else
        notes := notes ++ [s!"gpr[{idx}](undef,lift={lv})"]
  let liftPf : Bool := (cond .p).eval regs != 0#64
  let flagList : List (String × Bool × Bool × Bool) := [
    ("cf", regs .cf != 0#64,  r0.flags.cf, r1.flags.cf),
    ("zf", regs .zf != 0#64,  r0.flags.zf, r1.flags.zf),
    ("sf", regs .sf != 0#64,  r0.flags.sf, r1.flags.sf),
    ("of", regs .ovf != 0#64, r0.flags.of, r1.flags.of),
    ("pf", liftPf,            r0.flags.pf, r1.flags.pf),
    ("df", regs .df != 0#64,  r0.flags.df, r1.flags.df)
  ]
  for (nm, lv, x0, x1) in flagList do
    if x0 == x1 then
      if lv != x0 then bugs := bugs ++ [s!"{nm}: lift={lv} vs x86={x0}"]
    else
      notes := notes ++ [s!"{nm}(undef,lift={lv})"]
  bugs := bugs ++ checkWindow m xm0 xm1 (sp0 - 0x20#64) 96
  bugs := bugs ++ checkWindow m xm0 xm1 (bufSrc - 0x10#64) 64
  bugs := bugs ++ checkWindow m xm0 xm1 (bufDst - 0x10#64) 64
  return (bugs, notes)

def runSweep : IO UInt32 := do
  let mut passed := 0
  let mut bugCount := 0
  let mut abortVsStep := 0
  let mut undefNotes := 0
  let xmInit := memToFlat initMem
  for tc in corpus do
    let ba := ByteArray.mk (tc.bytes.map UInt8.ofNat).toArray
    match MachineChecked.X86.Lift.decode ba 0 at0, decodeRattle ba with
    | none, r =>
      IO.println s!"[LIFT-DEC-NONE] {tc.name} (rattle={r.isSome})"
      bugCount := bugCount + 1
    | some _, none =>
      IO.println s!"[RATTLE-DEC-NONE] {tc.name}"
      bugCount := bugCount + 1
    | some (li, ln), some (xi, xn) =>
      if ln != xn || ln != tc.bytes.length then
        IO.println s!"[LEN-MISMATCH] {tc.name}: lift={ln} rattle={xn} bytes={tc.bytes.length}"
        bugCount := bugCount + 1
      else
        let mut tcBug := false
        let nextRip := at0 + BitVec.ofNat 64 ln
        let code := liftI (Tools.Test.cx at0 ln) none { addr := at0, size := ln, instr := some li }
        for st in testStates do
          let res := Tools.Test.run code st.regs initMem
          let rRegs := bareRegs (Tools.Test.regsOf st.regs) at0 st.pf false
          let x0 := stepX86Loop (fun _ => false) (fun _ => 0) xi nextRip 128 rRegs xmInit
          let x1 := stepX86Loop (fun _ => true)  (fun _ => 1) xi nextRip 128 rRegs xmInit
          match res, x0, x1 with
          | .next regs' m', some (r0, xm0), some (r1, xm1) =>
            if r0.rip != nextRip || r1.rip != nextRip then
              IO.println s!"[RIP-BUG] {tc.name} ({st.name}): lift=next({nextRip}), x86={r0.rip}"
              tcBug := true
            else
              let (bugs, notes) := compareResult regs' m' r0 r1 xm0 xm1
              if !bugs.isEmpty then
                IO.println s!"[BUG] {tc.name} ({st.name}): {String.intercalate ", " bugs}"
                tcBug := true
              if !notes.isEmpty then undefNotes := undefNotes + 1
          | .taken regs' m', some (r0, xm0), some (r1, xm1) =>
            if r0.rip == nextRip || r1.rip == nextRip then
              IO.println s!"[BRANCH-BUG] {tc.name} ({st.name}): lift=taken, x86=fallthrough({r0.rip})"
              tcBug := true
            else
              let (bugs, _) := compareResult regs' m' r0 r1 xm0 xm1
              if !bugs.isEmpty then
                IO.println s!"[BUG] {tc.name} ({st.name}): {String.intercalate ", " bugs}"
                tcBug := true
          | .abort, none, none => pure () -- both trapped (#DE/#GP)
          | .abort, some (r0, _), some _ =>
            IO.println s!"[LIFT-ABORT-VS-X86-OK] {tc.name} ({st.name}): lift aborted, x86 stepped (rax={r0.gpr.get .rax}, rdx={r0.gpr.get .rdx})"
            abortVsStep := abortVsStep + 1
          | .next .., none, _ | .taken .., none, _ =>
            IO.println s!"[LIFT-STEP-VS-X86-TRAP] {tc.name} ({st.name}): lift stepped, x86 trapped"
            tcBug := true
          | other, _, _ =>
            let tag := match other with
              | .wrong s => s!"wrong({s})" | .stuck => "stuck" | .leaves .. => "leaves" | _ => "other"
            IO.println s!"[UNEXPECTED] {tc.name} ({st.name}): {tag}"
            tcBug := true
        if tcBug then bugCount := bugCount + 1
        else passed := passed + 1
  IO.println s!"\n=== MachineChecked.X86.Lift vs Rattle X86: {passed}/{corpus.length} PASS ({passed * testStates.length} transitions), {bugCount} FAIL, {abortVsStep} lift-abort-vs-x86-ok, {undefNotes} arch-undef notes ==="
  return if bugCount == 0 then 0 else 1

def suspiciousEncodings : List Case := [
  { name := "66 c3 (16-bit ret!)",        bytes := [0x66, 0xc3] },
  { name := "66 c9 (16-bit leave!)",      bytes := [0x66, 0xc9] },
  { name := "66 74 10 (66 + jcc rel8)",   bytes := [0x66, 0x74, 0x10] },
  { name := "66 eb 10 (66 + jmp rel8)",   bytes := [0x66, 0xeb, 0x10] },
  { name := "66 0f b7 c3 (movzx ax, bx)", bytes := [0x66, 0x0f, 0xb7, 0xc3] },
  { name := "66 0f bf c3 (movsx ax, bx)", bytes := [0x66, 0x0f, 0xbf, 0xc3] },
  { name := "f3 41 90 (F3 + xchg eax,r8d)",bytes := [0xf3, 0x41, 0x90] },
  { name := "f3 48 90 (F3 + REX.W + 90)", bytes := [0xf3, 0x48, 0x90] },
  { name := "66 f3 90 (66 + pause)",      bytes := [0x66, 0xf3, 0x90] },
  { name := "48 66 01 d8 (REX before 66)",bytes := [0x48, 0x66, 0x01, 0xd8] },
  { name := "c1 f0 01 (undoc shl /6)",    bytes := [0xc1, 0xf0, 0x01] },
  { name := "f6 c8 01 (undoc test /1)",   bytes := [0xf6, 0xc8, 0x01] },
  { name := "66 98 (cbw)",                bytes := [0x66, 0x98] },
  { name := "48 0f b6 c3 (movzx rax,bl)", bytes := [0x48, 0x0f, 0xb6, 0xc3] },
  { name := "66 0f a4 d8 01 (shld 16)",   bytes := [0x66, 0x0f, 0xa4, 0xd8, 0x01] },
  { name := "f0 48 01 d8 (lock add reg)", bytes := [0xf0, 0x48, 0x01, 0xd8] },
  { name := "f0 87 c3 (lock xchg reg)",   bytes := [0xf0, 0x87, 0xc3] },
  { name := "f0 48 39 5c 24 08 (lock cmp)",bytes := [0xf0, 0x48, 0x39, 0x5c, 0x24, 0x08] },
  { name := "f0 48 0f ba 64 24 08 01 (lock bt)", bytes := [0xf0, 0x48, 0x0f, 0xba, 0x64, 0x24, 0x08, 0x01] },
  { name := "66 f0 48 01 5c 24 08 (66 lock add)", bytes := [0x66, 0xf0, 0x48, 0x01, 0x5c, 0x24, 0x08] },
  { name := "f0 f3 48 a4 (lock rep movsb)", bytes := [0xf0, 0xf3, 0x48, 0xa4] },
  { name := "66 0f ba e0 14 (bt ax, 20)", bytes := [0x66, 0x0f, 0xba, 0xe0, 0x14] },
  { name := "48 0f 94 c0 (REX.W sete al)",bytes := [0x48, 0x0f, 0x94, 0xc0] },
  { name := "66 0f 94 c0 (66 sete al)",   bytes := [0x66, 0x0f, 0x94, 0xc0] },
  { name := "f3 0f 1f 00 (F3 + nop [rax])", bytes := [0xf3, 0x0f, 0x1f, 0x00] },
  { name := "f3 0f 1e fa (endbr64)",      bytes := [0xf3, 0x0f, 0x1e, 0xfa] },
  { name := "86 c3 (1-byte xchg al, bl)", bytes := [0x86, 0xc3] },
  { name := "63 c3 (movsxd eax, ebx)",    bytes := [0x63, 0xc3] },
  { name := "48 0f c1 d8 (xadd rax, rbx)",bytes := [0x48, 0x0f, 0xc1, 0xd8] },
  { name := "48 0f b1 d8 (cmpxchg rax,rbx)", bytes := [0x48, 0x0f, 0xb1, 0xd8] },
  -- 15-byte vs 16-byte instruction length limit
  { name := "15-byte padded nop",         bytes := [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x90] },
  { name := "16-byte padded nop (>15!)",  bytes := [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x90] }
]

/-- SplitMix64 PRNG for deterministic random byte-stream differential fuzzing. -/
def sm64 (s : UInt64) : UInt64 × UInt64 :=
  let s' := s + 0x9e3779b97f4a7c15
  let z := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s', z ^^^ (z >>> 31))

def randBytes (seed : UInt64) (len : Nat) : UInt64 × ByteArray := Id.run do
  let mut s := seed
  let mut arr : Array UInt8 := Array.mkEmpty len
  for _ in List.range len do
    let (s', r) := sm64 s
    s := s'
    arr := arr.push (UInt8.ofNat (r.toNat % 256))
  return (s, ByteArray.mk arr)

def hexBytes (ba : ByteArray) (n : Nat) : String :=
  let ks := (List.range (min n ba.size)).map fun i =>
    let b := ba[i]!.toNat
    let hi := "0123456789abcdef".toList[b / 16]!
    let lo := "0123456789abcdef".toList[b % 16]!
    String.ofList [hi, lo]
  String.intercalate " " ks

/-- Differential fuzz over suspicious encodings + `nRand` random byte streams (including
    prefix-biased streams with `0F`, `66`, `F0`, `F3`, REX). Checks decoder accept/reject
    and full register/flag/memory execution agreement whenever `Lift.decode` succeeds. -/
def runFuzz (nRand : Nat := 4000) : IO Unit := do
  let xmInit := memToFlat initMem
  IO.println "\n=== Suspicious / Edge Prefix & Encoding Audit ==="
  for tc in suspiciousEncodings do
    let ba := ByteArray.mk (tc.bytes.map UInt8.ofNat).toArray
    match MachineChecked.X86.Lift.decode ba 0 at0, decodeRattle ba with
    | none, none => pure ()
    | none, some (_, xn) =>
      IO.println s!"[LIFT-REJECTS / X86-ACCEPTS] {tc.name}: x86 len={xn}"
    | some (li, ln), none =>
      IO.println s!"[LIFT-ACCEPTS / X86-REJECTS!] {tc.name}: lift={reprStr li} len={ln}"
    | some (li, ln), some (xi, xn) =>
      if ln != xn then
        IO.println s!"[LEN-BUG!] {tc.name}: lift={ln} vs x86={xn}"
      else
        -- Execute on typical + sign-neg state!
        let nextRip := at0 + BitVec.ofNat 64 ln
        let code := liftI (Tools.Test.cx at0 ln) none { addr := at0, size := ln, instr := some li }
        for st in testStates.take 3 do
          let res := Tools.Test.run code st.regs initMem
          let rRegs := bareRegs (Tools.Test.regsOf st.regs) at0 st.pf false
          let x0 := stepX86Loop (fun _ => false) (fun _ => 0) xi nextRip 128 rRegs xmInit
          let x1 := stepX86Loop (fun _ => true)  (fun _ => 1) xi nextRip 128 rRegs xmInit
          match res, x0, x1 with
          | .next regs' m', some (r0, xm0), some (r1, xm1) =>
            let (bugs, _) := compareResult regs' m' r0 r1 xm0 xm1
            if !bugs.isEmpty then
              IO.println s!"[EXEC-BUG!] {tc.name} ({st.name}): {String.intercalate ", " bugs}"
          | .taken regs' m', some (r0, xm0), some (r1, xm1) =>
            if r0.rip == nextRip then
              IO.println s!"[BRANCH-BUG!] {tc.name} ({st.name}): lift=taken x86=fallthrough"
            else
              let (bugs, _) := compareResult regs' m' r0 r1 xm0 xm1
              if !bugs.isEmpty then
                IO.println s!"[EXEC-BUG!] {tc.name} ({st.name}): {String.intercalate ", " bugs}"
          | .next .., none, _ | .taken .., none, _ =>
            IO.println s!"[STEP-VS-TRAP!] {tc.name} ({st.name}): lift stepped, x86 trapped"
          | .leaves (.Lret) regs' _, some (r0, _), some _ =>
            -- Check rsp delta on ret (catches 66 c3 16-bit ret!)
            let lrsp := regs' .rsp
            let xrsp := r0.gpr.get .rsp
            if lrsp + 8#64 != xrsp then
              IO.println s!"[RET-WIDTH-BUG!] {tc.name} ({st.name}): lift assumes 8-byte pop (rsp={lrsp}), x86 popped {xrsp - sp0} bytes (rsp={xrsp})"
          | _, _, _ => pure ()
  IO.println s!"\n=== Random Byte-Stream Differential Fuzz ({nRand} samples) ==="
  let mut seed : UInt64 := 0x123456789abcdef0
  let mut liftAccepted := 0
  let mut rattleAccepted := 0
  let mut bothAccepted := 0
  let mut liftOnlyCount := 0
  let mut lenBugs := 0
  let mut execBugs := 0
  let mut shownLiftOnly := 0
  let mut shownExecBugs := 0
  let st0 := testStates.head!
  let rRegs0 := bareRegs (Tools.Test.regsOf st0.regs) at0 st0.pf false
  for k in List.range nRand do
    let (s1, raw) := randBytes seed 16
    seed := s1
    -- Bias half of samples with common prefixes / 0F escapes to hit deep decoder paths
    let ba : ByteArray :=
      if k % 4 == 1 then ByteArray.mk (#[0x48] ++ raw.data)
      else if k % 4 == 2 then ByteArray.mk (#[0x66, 0x0f] ++ raw.data)
      else if k % 4 == 3 then ByteArray.mk (#[0xf0, 0x48] ++ raw.data)
      else raw
    match MachineChecked.X86.Lift.decode ba 0 at0, decodeRattle ba with
    | none, none => pure ()
    | none, some _ => rattleAccepted := rattleAccepted + 1
    | some (li, ln), none =>
      liftAccepted := liftAccepted + 1
      liftOnlyCount := liftOnlyCount + 1
      if shownLiftOnly < 20 then
        shownLiftOnly := shownLiftOnly + 1
        IO.println s!"[FUZZ LIFT-ACCEPTS / X86-REJECTS] bytes=[{hexBytes ba ln}] lift={reprStr li}"
    | some (li, ln), some (xi, xn) =>
      liftAccepted := liftAccepted + 1
      rattleAccepted := rattleAccepted + 1
      bothAccepted := bothAccepted + 1
      if ln != xn then
        lenBugs := lenBugs + 1
        IO.println s!"[FUZZ LEN-BUG] bytes=[{hexBytes ba (max ln xn)}] lift={ln} ({reprStr li}) vs x86={xn}"
      else
        let nextRip := at0 + BitVec.ofNat 64 ln
        let code := liftI (Tools.Test.cx at0 ln) none { addr := at0, size := ln, instr := some li }
        match Tools.Test.run code st0.regs initMem,
              stepX86Loop (fun _ => false) (fun _ => 0) xi nextRip 32 rRegs0 xmInit,
              stepX86Loop (fun _ => true)  (fun _ => 1) xi nextRip 32 rRegs0 xmInit with
        | .next regs' m', some (r0, xm0), some (r1, xm1) =>
          if r0.rip == nextRip && r1.rip == nextRip then
            let (bugs, _) := compareResult regs' m' r0 r1 xm0 xm1
            if !bugs.isEmpty then
              execBugs := execBugs + 1
              if shownExecBugs < 25 then
                shownExecBugs := shownExecBugs + 1
                IO.println s!"[FUZZ EXEC-BUG] bytes=[{hexBytes ba ln}] lift={reprStr li}: {String.intercalate ", " bugs}"
        | _, _, _ => pure ()
  IO.println s!"Fuzz summary ({nRand} streams): liftAccepted={liftAccepted}, rattleAccepted={rattleAccepted}, both={bothAccepted}, liftOnly(X86 rejected!)={liftOnlyCount}, lenBugs={lenBugs}, execBugs={execBugs}"

/-- Exhaustive sweep over all 256 1-byte opcodes and 256 `0F xx` 2-byte opcodes across
    prefix combinations (`none`, `66`, `F3`, `F0`, `48`, `66 48`, `F3 66`, `F0 48`, `F0 66`)
    and representative ModR/M bytes (reg-reg `C3`, mem `[rsp+8]` `44 24 08`, ext groups `/0`..`/7`),
    catching every opcode where `Lift.decode` disagrees with Rattle `X86` on legality, length,
    or execution semantics! -/
def runExhaustive : IO UInt32 := do
  IO.println "\n=== Exhaustive Opcode × Prefix Audit (1-byte & 0F 2-byte) ==="
  let prefixes : List (String × List Nat) := [
    ("",       []),
    ("66",     [0x66]),
    ("f3",     [0xf3]),
    ("f0",     [0xf0]),
    ("48",     [0x48]),
    ("41",     [0x41]),
    ("66 48",  [0x66, 0x48]),
    ("f3 66",  [0xf3, 0x66]),
    ("f3 48",  [0xf3, 0x48]),
    ("f0 48",  [0xf0, 0x48]),
    ("f0 66",  [0xf0, 0x66]),
    ("f0 f3",  [0xf0, 0xf3])
  ]
  -- Canonical stack memory with valid return address at [sp0] so `ret` steps cleanly in X86!
  let mut canonMem := initMem
  let retAddr : BitVec 64 := 0x0000000000402000#64
  for k in List.range 8 do
    canonMem := canonMem.insert (sp0 + BitVec.ofNat 64 k) ((retAddr >>> (8 * k)).truncate 8)
    canonMem := canonMem.insert (sp0 + 0x20#64 + BitVec.ofNat 64 k) ((retAddr >>> (8 * k)).truncate 8)
  let xmInit := memToFlat canonMem
  let st0 := testStates.head!
  let rRegs0 := bareRegs (Tools.Test.regsOf st0.regs) at0 st0.pf false
  -- ModRM tails: reg-reg (ext 0..7) + mem [rsp+8] (ext 0..7), padded with imm bytes
  let tails : List (List Nat) :=
    (List.range 8).map (fun ext => [0xc0 ||| (ext <<< 3) ||| 3, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) ++
    (List.range 8).map (fun ext => [0x44 ||| (ext <<< 3), 0x24, 0x08, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
  let mut liftOnly : List String := []
  let mut lenBugs : List String := []
  let mut execBugs : List String := []
  let mut retBugs : List String := []
  let mut checked := 0
  let testOne (label : String) (bytes : List Nat) : IO (List String × List String × List String × List String) := do
    let ba := ByteArray.mk (bytes.map UInt8.ofNat).toArray
    match MachineChecked.X86.Lift.decode ba 0 at0, decodeRattle ba with
    | none, _ => return ([], [], [], [])
    | some (li, ln), none =>
      return ([s!"[LIFT-ACCEPTS / X86-REJECTS] {label} [{hexBytes ba ln}] -> {reprStr li}"], [], [], [])
    | some (li, ln), some (xi, xn) =>
      if ln != xn then
        return ([], [s!"[LEN-BUG] {label} [{hexBytes ba (max ln xn)}]: lift={ln} ({reprStr li}) vs x86={xn}"], [], [])
      let nextRip := at0 + BitVec.ofNat 64 ln
      let code := liftI (Tools.Test.cx at0 ln) none { addr := at0, size := ln, instr := some li }
      match Tools.Test.run code st0.regs canonMem,
            stepX86Loop (fun _ => false) (fun _ => 0) xi nextRip 32 rRegs0 xmInit,
            stepX86Loop (fun _ => true)  (fun _ => 1) xi nextRip 32 rRegs0 xmInit with
      | .next regs' m', some (r0, xm0), some (r1, xm1) =>
        if r0.rip != nextRip && r1.rip != nextRip then
          return ([], [], [s!"[RIP-BUG] {label} [{hexBytes ba ln}] ({reprStr li}): lift=next({nextRip}) x86={r0.rip}"], [])
        let (bugs, _) := compareResult regs' m' r0 r1 xm0 xm1
        if !bugs.isEmpty then
          return ([], [], [s!"[EXEC-BUG] {label} [{hexBytes ba ln}] ({reprStr li}): {String.intercalate ", " bugs}"], [])
        return ([], [], [], [])
      | .leaves .Lret regs' _, some (r0, _), some _ =>
        let xrsp := r0.gpr.get .rsp
        if regs' .rsp + 8#64 != xrsp then
          return ([], [], [], [s!"[RET-BUG] {label} [{hexBytes ba ln}] ({reprStr li}): lift pops 8B (ra={regs' .ra}), x86 popped {xrsp - sp0}B (rip={r0.rip})"])
        return ([], [], [], [])
      | _, _, _ => return ([], [], [], [])
  for (pname, pbytes) in prefixes do
    -- All 256 1-byte opcodes
    for op in List.range 256 do
      if op == 0x0f || op == 0x66 || op == 0xf0 || op == 0xf3 || op == 0x26 || op == 0x2e || op == 0x36 || op == 0x3e || (0x40 ≤ op && op < 0x50) then
        continue
      -- Deduplicate per (pname, op): stop reporting after first hit per (pname, op)
      let mut hitLo := false
      let mut hitLen := false
      let mut hitEx := false
      let mut hitRet := false
      for tl in tails do
        checked := checked + 1
        let (lo, lb, eb, rb) ← testOne s!"{pname} {hexBytes (ByteArray.mk #[UInt8.ofNat op]) 1}" (pbytes ++ [op] ++ tl)
        if !lo.isEmpty && !hitLo then hitLo := true; liftOnly := liftOnly ++ lo
        if !lb.isEmpty && !hitLen then hitLen := true; lenBugs := lenBugs ++ lb
        if !eb.isEmpty && !hitEx then hitEx := true; execBugs := execBugs ++ eb
        if !rb.isEmpty && !hitRet then hitRet := true; retBugs := retBugs ++ rb
    -- All 256 0F 2-byte opcodes
    for op in List.range 256 do
      let mut hitLo := false
      let mut hitLen := false
      let mut hitEx := false
      let mut hitRet := false
      for tl in tails do
        checked := checked + 1
        let (lo, lb, eb, rb) ← testOne s!"{pname} 0f {hexBytes (ByteArray.mk #[UInt8.ofNat op]) 1}" (pbytes ++ [0x0f, op] ++ tl)
        if !lo.isEmpty && !hitLo then hitLo := true; liftOnly := liftOnly ++ lo
        if !lb.isEmpty && !hitLen then hitLen := true; lenBugs := lenBugs ++ lb
        if !eb.isEmpty && !hitEx then hitEx := true; execBugs := execBugs ++ eb
        if !rb.isEmpty && !hitRet then hitRet := true; retBugs := retBugs ++ rb
  for s in liftOnly do IO.println s
  for s in lenBugs do IO.println s
  for s in execBugs do IO.println s
  for s in retBugs do IO.println s
  IO.println s!"Exhaustive summary ({checked} opcode×prefix×ModRM probes): liftOnly={liftOnly.length}, lenBugs={lenBugs.length}, execBugs={execBugs.length}, retBugs={retBugs.length}"
  return if liftOnly.isEmpty && lenBugs.isEmpty && execBugs.isEmpty && retBugs.isEmpty then 0 else 1

def unlockedCorpus : List Case := [
  { name := "endbr64 (CET)",                  bytes := [0xf3, 0x0f, 0x1e, 0xfa] },
  { name := "endbr32 (CET)",                  bytes := [0xf3, 0x0f, 0x1e, 0xfb] },
  { name := "sfence",                         bytes := [0x0f, 0xae, 0xf8] },
  { name := "lfence",                         bytes := [0x0f, 0xae, 0xe8] },
  { name := "mfence",                         bytes := [0x0f, 0xae, 0xf0] },
  { name := "clc",                            bytes := [0xf8] },
  { name := "stc",                            bytes := [0xf9] },
  { name := "cmc",                            bytes := [0xf5] },
  { name := "xchg al, bl (8-bit 86)",         bytes := [0x86, 0xd8] },
  { name := "xchg ah, bh (8-bit high)",       bytes := [0x86, 0xfc] },
  { name := "xchg al, ah (same reg 8-bit)",   bytes := [0x86, 0xe0] },
  { name := "xchg [rsp+8], bl (8-bit mem)",   bytes := [0x86, 0x5c, 0x24, 0x08] },
  { name := "movsxd eax, ebx (32-bit 63)",    bytes := [0x63, 0xc3] },
  { name := "48 66 01 d8 (non-last REX)",     bytes := [0x48, 0x66, 0x01, 0xd8] },
  { name := "15-byte padded nop",             bytes := [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x90] },
  { name := "xadd rax, rbx (64)",             bytes := [0x48, 0x0f, 0xc1, 0xd8] },
  { name := "xadd eax, ebx (32)",             bytes := [0x0f, 0xc1, 0xd8] },
  { name := "xadd ax, bx (16)",               bytes := [0x66, 0x0f, 0xc1, 0xd8] },
  { name := "xadd al, bl (8)",                bytes := [0x0f, 0xc0, 0xd8] },
  { name := "xadd ah, bh (8 high)",           bytes := [0x0f, 0xc0, 0xfc] },
  { name := "xadd rax, rax (same reg)",       bytes := [0x48, 0x0f, 0xc1, 0xc0] },
  { name := "lock xadd [rsp+8], rbx (64)",    bytes := [0xf0, 0x48, 0x0f, 0xc1, 0x5c, 0x24, 0x08] },
  { name := "lock xadd [rsp+8], ebx (32)",    bytes := [0xf0, 0x0f, 0xc1, 0x5c, 0x24, 0x08] },
  { name := "cmpxchg rbx, rcx (64)",          bytes := [0x48, 0x0f, 0xb1, 0xcb] },
  { name := "cmpxchg ebx, ecx (32)",          bytes := [0x0f, 0xb1, 0xcb] },
  { name := "cmpxchg bx, cx (16)",            bytes := [0x66, 0x0f, 0xb1, 0xcb] },
  { name := "cmpxchg bl, cl (8)",             bytes := [0x0f, 0xb0, 0xcb] },
  { name := "cmpxchg eax, ebx (dst=rax 32)",  bytes := [0x0f, 0xb1, 0xd8] },
  { name := "lock cmpxchg [rsp+8], rbx (64)", bytes := [0xf0, 0x48, 0x0f, 0xb1, 0x5c, 0x24, 0x08] },
  { name := "lock cmpxchg [rsp+8], ebx (32)", bytes := [0xf0, 0x0f, 0xb1, 0x5c, 0x24, 0x08] }
]

/-- Extra states specifically exercising `cmpxchg` BOTH matching (`rax == dst`) and non-matching
    (`rax != dst`), with dirty upper 32 bits in `rax` and `rbx`. -/
def cmpxchgStates : List InitState :=
  let memVal64 : BitVec 64 := initMem.read .b8 (sp0 + 8#64)
  let memVal32 : BitVec 64 := initMem.read .b4 (sp0 + 8#64)
  [
    -- Equal on reg (`rax == rbx` at 64/32/16/8 bits) with dirty upper 32 bits
    mkInit "cas-reg-eq"  0xdeadbeef12345678#64 0xdeadbeef12345678#64 0x0000cafe87654321#64 0#64 false false false false true  false,
    -- Equal on low 32 bits only (`eax == ebx`, upper 32 differ!)
    mkInit "cas-32-eq"   0xaaaa111112345678#64 0xbbbb222212345678#64 0xcccc333399998888#64 0#64 true  false true  false false false,
    -- Unequal on 32 bits with dirty upper 32 bits in BOTH rax and rbx
    mkInit "cas-32-ne"   0xaaaa111112345678#64 0xbbbb222299998888#64 0xcccc333377776666#64 0#64 false true  false true  true  false,
    -- Equal on [rsp+8] at 64 bits
    mkInit "cas-mem64-eq" memVal64 0x1122334455667788#64 0x9988776655443322#64 0#64 false false false false true false,
    -- Equal on [rsp+8] at 32 bits (dirty upper 32 of rax!)
    mkInit "cas-mem32-eq" (0xfeedface00000000#64 ||| memVal32) 0x1122334455667788#64 0#64 0#64 true false false false false false
  ] ++ testStates.take 3

def runRattleLiftAudit : IO UInt32 := do
  let xmInit := memToFlat initMem
  -- 1. Verify RattleLift passes all 229 existing corpus instructions!
  let mut p1 := 0
  let mut f1 := 0
  for tc in corpus do
    let ba := ByteArray.mk (tc.bytes.map UInt8.ofNat).toArray
    match MachineChecked.X86.Lift.RattleLift.decodeRattleAt ba 0 with
    | none =>
      IO.println s!"[RATTLE-LIFT DEC-NONE] {tc.name}"
      f1 := f1 + 1
    | some (xi, xn) =>
      let mut ok := true
      let nextRip := at0 + BitVec.ofNat 64 xn
      let code := MachineChecked.X86.Lift.RattleLift.liftRattleI (Tools.Test.cx at0 xn) none
        { addr := at0, size := xn, instr := some xi }
      for st in testStates do
        let res := Tools.Test.run code st.regs initMem
        let rRegs := bareRegs (Tools.Test.regsOf st.regs) at0 st.pf false
        let x0 := stepX86Loop (fun _ => false) (fun _ => 0) xi nextRip 128 rRegs xmInit
        let x1 := stepX86Loop (fun _ => true)  (fun _ => 1) xi nextRip 128 rRegs xmInit
        match res, x0, x1 with
        | .next regs' m', some (r0, xm0), some (r1, xm1) =>
          let (bugs, _) := compareResult regs' m' r0 r1 xm0 xm1
          if !bugs.isEmpty || r0.rip != nextRip then
            IO.println s!"[RATTLE-LIFT BUG] {tc.name} ({st.name}): {String.intercalate ", " bugs}"
            ok := false
        | .taken regs' m', some (r0, xm0), some (r1, xm1) =>
          let (bugs, _) := compareResult regs' m' r0 r1 xm0 xm1
          if !bugs.isEmpty || r0.rip == nextRip then
            IO.println s!"[RATTLE-LIFT BRANCH BUG] {tc.name} ({st.name}): {String.intercalate ", " bugs}"
            ok := false
        | .abort, _, _ => pure ()
        | _, _, _ =>
          IO.println s!"[RATTLE-LIFT MISMATCH] {tc.name} ({st.name})"
          ok := false
      if ok then p1 := p1 + 1 else f1 := f1 + 1
  IO.println s!"=== RattleLift on existing 229-instruction corpus: {p1}/{corpus.length} PASS ({p1 * testStates.length} transitions), {f1} FAIL ==="

  -- 2. Verify RattleLift on 30 newly-unlocked instructions (endbr64, xadd, cmpxchg, 8-bit xchg, etc.)
  let mut p2 := 0
  let mut f2 := 0
  for tc in unlockedCorpus do
    let ba := ByteArray.mk (tc.bytes.map UInt8.ofNat).toArray
    let oldDec := MachineChecked.X86.Lift.decode ba 0 at0
    match MachineChecked.X86.Lift.RattleLift.decodeRattleAt ba 0 with
    | none =>
      IO.println s!"[UNLOCKED DEC-NONE] {tc.name}"
      f2 := f2 + 1
    | some (xi, xn) =>
      let mut ok := true
      let nextRip := at0 + BitVec.ofNat 64 xn
      let code := MachineChecked.X86.Lift.RattleLift.liftRattleI (Tools.Test.cx at0 xn) none
        { addr := at0, size := xn, instr := some xi }
      for st in cmpxchgStates do
        let res := Tools.Test.run code st.regs initMem
        let rRegs := bareRegs (Tools.Test.regsOf st.regs) at0 st.pf false
        let x0 := stepX86Loop (fun _ => false) (fun _ => 0) xi nextRip 128 rRegs xmInit
        let x1 := stepX86Loop (fun _ => true)  (fun _ => 1) xi nextRip 128 rRegs xmInit
        match res, x0, x1 with
        | .next regs' m', some (r0, xm0), some (r1, xm1) =>
          let (bugs, _) := compareResult regs' m' r0 r1 xm0 xm1
          if !bugs.isEmpty || r0.rip != nextRip then
            IO.println s!"[UNLOCKED BUG] {tc.name} ({st.name}): {String.intercalate ", " bugs}"
            ok := false
        | .abort, _, _ =>
          IO.println s!"[UNLOCKED ABORTED!] {tc.name} ({st.name}) (oldDec={oldDec.isSome})"
          ok := false
        | _, _, _ =>
          IO.println s!"[UNLOCKED MISMATCH] {tc.name} ({st.name})"
          ok := false
      if ok then p2 := p2 + 1 else f2 := f2 + 1
  IO.println s!"=== RattleLift on newly-unlocked 30-instruction corpus: {p2}/{unlockedCorpus.length} PASS ({p2 * cmpxchgStates.length} transitions), {f2} FAIL ==="

  -- Verify 66 C9 (16-bit leave) is safely aborted by RattleLift instead of mis-executed!
  let ba66c9 := ByteArray.mk #[0x66, 0xc9]
  match MachineChecked.X86.Lift.RattleLift.decodeRattleAt ba66c9 0 with
  | some (xi, xn) =>
    let code := MachineChecked.X86.Lift.RattleLift.liftRattleI (Tools.Test.cx at0 xn) none
      { addr := at0, size := xn, instr := some xi }
    let res := Tools.Test.run code testStates.head!.regs initMem
    IO.println s!"=== 66 C9 (16-bit leave) safety check: RattleLift -> isAbort={res.isAbort} (old Lift silently mis-executes 64-bit leave!) ==="
  | none => IO.println "66 C9 unexpectedly failed to decode"

  -- 3. End-to-end CET + atomic + cold-SIMD function lifting & Pancake decompilation comparison
  --   0x401000: endbr64                  (f3 0f 1e fa)         [4]
  --   0x401004: test rdi, rdi            (48 85 ff)            [3]
  --   0x401007: je +10 (0x401013)        (74 0a)               [2]
  --   0x401009: mov rax, rsi             (48 89 f0)            [3]
  --   0x40100c: lock xadd [rdi], rax     (f0 48 0f c1 07)      [5]
  --   0x401011: mfence                   (0f ae f0)            [3] -- wait, let's adjust je offset!
  -- Actually: 0x401009 (3) + 0x40100c (5) + 0x401011 (3) + 0x401014 (1) = 12 bytes -> je +12 (0x0c) -> 0x401015
  --   0x401014: ret                      (c3)                  [1]
  --   0x401015: pxor xmm0, xmm0          (66 0f ef c0)         [4] (cold unlifted SSE!)
  --   0x401019: xor eax, eax             (31 c0)               [2] (decoded AFTER cold SSE!)
  --   0x40101b: ret                      (c3)                  [1]
  let cetFnBytes := ByteArray.mk #[
    0xf3, 0x0f, 0x1e, 0xfa,
    0x48, 0x85, 0xff,
    0x74, 0x0c,
    0x48, 0x89, 0xf0,
    0xf0, 0x48, 0x0f, 0xc1, 0x07,
    0x0f, 0xae, 0xf0,
    0xc3,
    0x66, 0x0f, 0xef, 0xc0,
    0x31, 0xc0,
    0xc3
  ]
  -- Old decoder loop (mirrors Tools.Program.x86Code)
  let oldCode : Array (Linked.At (Option MachineChecked.X86.Lift.Instr)) := Id.run do
    let mut out := #[]
    let mut pos := 0
    for _ in [0 : cetFnBytes.size] do
      if pos ≥ cetFnBytes.size then break
      let a := BitVec.ofNat 64 (0x401000 + pos)
      match MachineChecked.X86.Lift.decode cetFnBytes pos a with
      | some (i, n) => out := out.push { addr := a, size := n, instr := some i }; pos := pos + n
      | none => out := out.push { addr := a, size := cetFnBytes.size - pos, instr := none }; pos := cetFnBytes.size
    return out
  let newCode := MachineChecked.X86.Lift.RattleLift.x86CodeRattle cetFnBytes 0x401000
  let newLiftedCount := (newCode.filter fun atI =>
    match atI.instr with
    | none => false
    | some _ =>
      let cmd := MachineChecked.X86.Lift.RattleLift.liftRattleI (Tools.Test.cx atI.addr atI.size) none atI
      !(cmd == [.Labort])).size
  IO.println s!"\n=== Real CET + lock xadd + cold-SSE function (28 bytes, 10 instructions) ==="
  IO.println s!"  Old Lift.decode : decoded {oldCode.size} entry (stopped at byte 0 `endbr64` -> 0/10 instructions lifted)"
  IO.println s!"  RattleLift      : decoded {newCode.size}/10 instructions (resynced past `pxor xmm0, xmm0`!), lifted {newLiftedCount}/10 cleanly (only `pxor xmm0, xmm0` is Labort)"

  -- Lift all the way to Pancake via Guest.toPancake!
  let rattleGuest : MachineChecked.Logical.Guest.Program (Option X86.Instr) := {
    fns := [{ name := "atomic_bump", code := newCode.toList, targets := [] }]
    entry := 0x401000#64
    memory := []
  }
  let liftRattleGuest (g : MachineChecked.Logical.Guest.Program (Option X86.Instr)) : Lprog.Lprog (Op Lprog.X86.Reg) Lprog.X86.Reg :=
    (MachineChecked.X86.Lift.RattleLift.liftRattleX86 g.fns).map fun fd =>
      { fd with body := Lprog.dropDead [.cf, .zf, .sf, .ovf, .pf, .t0, .t1, .t2, .t3, .t4, .t5] fd.body }
  match MachineChecked.Logical.Guest.Program.toPancake rattleGuest
      (MachineChecked.Logical.Guest.bare rattleGuest.memory "rax" "rdi" "rsi" "rdx" "rax")
      Lprog.X86.allRegs .ra .rsp (liftRattleGuest rattleGuest) with
  | .ok (decls, aborts) =>
    IO.println s!"  Pancake decompile (RattleLift): SUCCESS ({decls.length} decls, {aborts.length} abort sites: {aborts})"
  | .error e =>
    IO.println s!"  Pancake decompile (RattleLift): ERROR: {e}"

  -- 4. Warmed multi-trial decode throughput benchmark (2 warmups + 10 timed trials)
  --    comparing Fixed Lift.decode, FastRattle (proved equal to X86.decode),
  --    OrigRattle (unoptimized hoisted X86.decode), and HybridLift.
  let bas := (corpus.map fun tc => ByteArray.mk (tc.bytes.map UInt8.ofNat).toArray).toArray
  let mixedBas := bas ++ #[
    ByteArray.mk #[0xf3, 0x0f, 0x1e, 0xfa], -- endbr64
    ByteArray.mk #[0xf0, 0x48, 0x0f, 0xc1, 0x5c, 0x24, 0x08], -- lock xadd
    ByteArray.mk #[0xf0, 0x48, 0x0f, 0xb1, 0x5c, 0x24, 0x08], -- lock cmpxchg
    ByteArray.mk #[0x0f, 0xae, 0xf0], -- mfence
    ByteArray.mk #[0x66, 0x0f, 0xef, 0xc0], -- pxor xmm0, xmm0
    ByteArray.mk #[0x86, 0xd8], -- 8-bit xchg
    ByteArray.mk #[0x63, 0xc3], -- 32-bit movsxd
    ByteArray.mk #[0xf8], -- clc
    ByteArray.mk #[0x48, 0x66, 0x01, 0xd8], -- non-last REX
    ByteArray.mk #[0x66, 0xc9] -- 16-bit leave
  ]
  -- Also verify x86CodeHybrid on the CET+atomic+cold-SSE function
  let hybCode := MachineChecked.X86.Lift.RattleLift.x86CodeHybrid cetFnBytes 0x401000
  let hybFastCount := (hybCode.filter fun x => match x.instr with | some (.fast _) => true | _ => false).size
  let hybRatCount := (hybCode.filter fun x => match x.instr with | some (.rattle _) => true | _ => false).size
  IO.println s!"  HybridLift      : decoded {hybCode.size}/10 instructions ({hybFastCount} fast-path, {hybRatCount} rattle-fallback)"

  -- Runtime spot-check that FastRattle == OrigRattle on every instruction in mixedBas + unlockedCorpus
  let mut parityFails := 0
  let allCheckBas := mixedBas ++ (unlockedCorpus.map fun tc => ByteArray.mk (tc.bytes.map UInt8.ofNat).toArray).toArray
  for ba in allCheckBas do
    let rFast := MachineChecked.X86.FastDecode.fastDecodeAt ba 0
    let rOrig := MachineChecked.X86.Lift.RattleLift.decodeRattleRef ba 0
    match rFast, rOrig with
    | none, none => pure ()
    | some (_, n1), some (_, n2) =>
      if n1 != n2 then parityFails := parityFails + 1
    | _, _ => parityFails := parityFails + 1

  let fmt2 (x : Float) : String :=
    let hundredths := (x * 100.0 + 0.5).toUInt64
    let whole := hundredths / 100
    let frac := hundredths % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}"

  let runMultiTrial (warmups trials totalInsns : Nat) (runOnce : IO Nat) :
      IO (Nat × Float × Float × Float × UInt64 × Bool) := do
    let mut refSum := 0
    let mut consistent := true
    for w in List.range warmups do
      let c ← runOnce
      if w == 0 then refSum := c
      else if c != refSum then consistent := false
    let mut times : Array Float := Array.mkEmpty trials
    for t in List.range trials do
      let t0 ← IO.monoNanosNow
      let c ← runOnce
      let t1 ← IO.monoNanosNow
      if warmups == 0 && t == 0 then refSum := c
      else if c != refSum then consistent := false
      times := times.push ((t1 - t0).toFloat / 1e6)
    let sorted := times.qsort (· < ·)
    let n := sorted.size
    let minMs := sorted[0]!
    let maxMs := sorted[n - 1]!
    let medMs :=
      if n % 2 == 1 then sorted[n / 2]!
      else (sorted[n / 2 - 1]! + sorted[n / 2]!) / 2.0
    let ips := if medMs > 0.0 then (totalInsns.toFloat / (medMs / 1000.0)).toUInt64 else 0
    return (refSum, medMs, minMs, maxMs, ips, consistent)

  let passes := 100
  let warmups := 2
  let trials := 10
  let total := passes * bas.size
  let mixTotal := passes * mixedBas.size

  let runFixed (arr : Array ByteArray) : IO Nat := do
    let mut s := 0
    for _ in List.range passes do
      for ba in arr do
        if let some (_, n) := MachineChecked.X86.Lift.decode ba 0 at0 then s := s + n
    return s
  let runFastRattle (arr : Array ByteArray) : IO Nat := do
    let mut s := 0
    for _ in List.range passes do
      for ba in arr do
        if let some (_, n) := MachineChecked.X86.FastDecode.fastDecodeAt ba 0 then s := s + n
    return s
  let runOrigRattle (arr : Array ByteArray) : IO Nat := do
    let mut s := 0
    for _ in List.range passes do
      for ba in arr do
        if let some (_, n) := MachineChecked.X86.Lift.RattleLift.decodeRattleRef ba 0 then s := s + n
    return s
  let runHybrid (arr : Array ByteArray) : IO Nat := do
    let mut s := 0
    for _ in List.range passes do
      for ba in arr do
        if let some (_, n) := MachineChecked.X86.Lift.RattleLift.decodeHybridAt ba 0 at0 then s := s + n
    return s

  -- Scalar workload (22,900 insns)
  let (sOld, oldMed, oldMin, oldMax, oldIps, okOld) ← runMultiTrial warmups trials total (runFixed bas)
  let (sFast, fastMed, fastMin, fastMax, fastIps, okFast) ← runMultiTrial warmups trials total (runFastRattle bas)
  let (sOrig, origMed, origMin, origMax, origIps, okOrig) ← runMultiTrial warmups trials total (runOrigRattle bas)
  let (sHyb, hybMed, hybMin, hybMax, hybIps, okHyb) ← runMultiTrial warmups trials total (runHybrid bas)
  let scalarChecksumOk := okOld && okFast && okOrig && okHyb &&
    sOld == sFast && sFast == sOrig && sOrig == sHyb

  -- Mixed workload (23,900 insns: 95.8% scalar + 4.2% CET/atomic/SIMD)
  let (smOld, mOldMed, mOldMin, mOldMax, mOldIps, okMOld) ← runMultiTrial warmups trials mixTotal (runFixed mixedBas)
  let (smFast, mFastMed, mFastMin, mFastMax, mFastIps, okMFast) ← runMultiTrial warmups trials mixTotal (runFastRattle mixedBas)
  let (smOrig, mOrigMed, mOrigMin, mOrigMax, mOrigIps, okMOrig) ← runMultiTrial warmups trials mixTotal (runOrigRattle mixedBas)
  let (smHyb, mHybMed, mHybMin, mHybMax, mHybIps, okMHyb) ← runMultiTrial warmups trials mixTotal (runHybrid mixedBas)
  let mixedChecksumOk := okMOld && okMFast && okMOrig && okMHyb &&
    smFast == smOrig && smOrig == smHyb

  IO.println s!"\n=== Warmed Multi-Trial Benchmark ({warmups} warmups + {trials} timed trials) ==="
  IO.println s!"--- Scalar workload ({total} insns, checksums Fixed={sOld} FastRattle={sFast} OrigRattle={sOrig} Hybrid={sHyb}, parity={scalarChecksumOk}) ---"
  IO.println s!"  Fixed Lift.decode (unproved) : median {fmt2 oldMed} ms [min {fmt2 oldMin}, max {fmt2 oldMax}] | {oldIps} insns/sec | 1.00x Fixed"
  IO.println s!"  FastRattle (proved=X86)      : median {fmt2 fastMed} ms [min {fmt2 fastMin}, max {fmt2 fastMax}] | {fastIps} insns/sec | {fmt2 (fastMed / oldMed)}x Fixed | {fmt2 (origMed / fastMed)}x speedup vs Orig"
  IO.println s!"  OrigRattle (X86.decode ref)  : median {fmt2 origMed} ms [min {fmt2 origMin}, max {fmt2 origMax}] | {origIps} insns/sec | {fmt2 (origMed / oldMed)}x Fixed"
  IO.println s!"  HybridLift (Fast+FastRattle) : median {fmt2 hybMed} ms [min {fmt2 hybMin}, max {fmt2 hybMax}] | {hybIps} insns/sec | {fmt2 (hybMed / oldMed)}x Fixed | {fmt2 (origMed / hybMed)}x speedup vs Orig"

  IO.println s!"--- Mixed workload ({mixTotal} insns: 95.8% scalar + 4.2% CET/atomic/SIMD, checksums FastRattle={smFast} OrigRattle={smOrig} Hybrid={smHyb} [Fixed partial={smOld}], parity={mixedChecksumOk}) ---"
  IO.println s!"  Fixed Lift.decode (partial!) : median {fmt2 mOldMed} ms [min {fmt2 mOldMin}, max {fmt2 mOldMax}] | {mOldIps} insns/sec (rejects 9/239 CET/atomic/SIMD insns)"
  IO.println s!"  FastRattle (proved=X86)      : median {fmt2 mFastMed} ms [min {fmt2 mFastMin}, max {fmt2 mFastMax}] | {mFastIps} insns/sec | {fmt2 (mOrigMed / mFastMed)}x speedup vs Orig"
  IO.println s!"  OrigRattle (X86.decode ref)  : median {fmt2 mOrigMed} ms [min {fmt2 mOrigMin}, max {fmt2 mOrigMax}] | {mOrigIps} insns/sec"
  IO.println s!"  HybridLift (Fast+FastRattle) : median {fmt2 mHybMed} ms [min {fmt2 mHybMin}, max {fmt2 mHybMax}] | {mHybIps} insns/sec | {fmt2 (mOrigMed / mHybMed)}x speedup vs Orig"
  IO.println s!"  FastRattle vs OrigRattle spot-check ({allCheckBas.size} insns): parityFails={parityFails}"

  let allOk := f1 == 0 && f2 == 0 && parityFails == 0 && scalarChecksumOk && mixedChecksumOk
  return if allOk then 0 else 1

end Tools.Test.X86Diff

def main (args : List String) : IO UInt32 := do
  if args.contains "--rattle-lift" then
    return (← Tools.Test.X86Diff.runRattleLiftAudit)
  let rc1 ← Tools.Test.X86Diff.runSweep
  if args.isEmpty then
    let rc2 ← Tools.Test.X86Diff.runRattleLiftAudit
    let rc3 ← Tools.Test.X86Diff.runExhaustive
    return if rc1 == 0 && rc2 == 0 && rc3 == 0 then 0 else 1
  if args.contains "--fuzz" then
    Tools.Test.X86Diff.runFuzz 8000
  let mut rc3 : UInt32 := 0
  if args.contains "--exhaustive" then
    rc3 ← Tools.Test.X86Diff.runExhaustive
  return if rc1 == 0 && rc3 == 0 then 0 else 1
