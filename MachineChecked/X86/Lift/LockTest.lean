import MachineChecked.X86.Lift.Instr

/-!
# Tests for the `lock` prefix (`F0`)

`lock` is accepted only where the processor accepts it: on an instruction that reads, changes
and writes back a memory operand. With the prefix such an instruction decodes to the same
`Instr` as without it, one byte longer. Everywhere else the decoder refuses, as the processor
would raise `#UD`.

`cmpxchg` and `xadd`, which also take `lock`, are not instructions this decoder knows, so they
are refused with or without the prefix.
-/

namespace MachineChecked.X86.Lift.LockTest

/-- `decode` at address 0 of the given bytes. -/
def dec (bs : List UInt8) : Option (Instr × Nat) := decode ⟨bs.toArray⟩ 0 0

/-- With `F0` in front, the bytes decode to the same instruction, one byte longer. -/
def lockedSame (bs : List UInt8) : Bool :=
  match dec bs, dec (0xF0 :: bs) with
  | some (i, n), some (j, m) => i == j && m == n + 1
  | _, _ => false

/-- The bytes decode without `F0` and are refused with it. -/
def lockRefused (bs : List UInt8) : Bool := (dec bs).isSome && (dec (0xF0 :: bs)).isNone

/-! ## Accepted: read-modify-write of memory -/

#guard lockedSame [0xFF, 0x0F]                    -- decl (%rdi): Lean's reference-count decrement
#guard lockedSame [0xFF, 0x07]                    -- incl (%rdi)
#guard lockedSame [0x48, 0xFF, 0x0F]              -- decq (%rdi)
#guard lockedSame [0x83, 0x2F, 0x01]              -- subl $1, (%rdi)
#guard lockedSame [0x48, 0x01, 0x07]              -- addq %rax, (%rdi)
#guard lockedSame [0x09, 0x07]                    -- orl %eax, (%rdi)
#guard lockedSame [0x21, 0x07]                    -- andl %eax, (%rdi)
#guard lockedSame [0x31, 0x07]                    -- xorl %eax, (%rdi)
#guard lockedSame [0xF7, 0x17]                    -- notl (%rdi)
#guard lockedSame [0xF7, 0x1F]                    -- negl (%rdi)
#guard lockedSame [0x87, 0x07]                    -- xchgl %eax, (%rdi)
#guard lockedSame [0x0F, 0xBA, 0x2F, 0x03]        -- btsl $3, (%rdi)
#guard lockedSame [0x0F, 0xBA, 0x37, 0x03]        -- btrl $3, (%rdi)
#guard lockedSame [0x0F, 0xBA, 0x3F, 0x03]        -- btcl $3, (%rdi)

/-! ## Refused: the destination is a register -/

#guard lockRefused [0xFF, 0xCF]                   -- decl %edi
#guard lockRefused [0x83, 0xEF, 0x01]             -- subl $1, %edi
#guard lockRefused [0x01, 0xC7]                   -- addl %eax, %edi
#guard lockRefused [0x03, 0x07]                   -- addl (%rdi), %eax: memory is only read
#guard lockRefused [0x87, 0xC7]                   -- xchgl %eax, %edi
#guard lockRefused [0x0F, 0xBA, 0xEF, 0x03]       -- btsl $3, %edi

/-! ## Refused: memory is not written, or the instruction never takes `lock` -/

#guard lockRefused [0x83, 0x3F, 0x01]             -- cmpl $1, (%rdi)
#guard lockRefused [0x39, 0x07]                   -- cmpl %eax, (%rdi)
#guard lockRefused [0x0F, 0xBA, 0x27, 0x03]       -- btl $3, (%rdi)
#guard lockRefused [0x85, 0x07]                   -- testl %eax, (%rdi)
#guard lockRefused [0x89, 0x07]                   -- movl %eax, (%rdi)
#guard lockRefused [0x8B, 0x07]                   -- movl (%rdi), %eax
#guard lockRefused [0x8D, 0x07]                   -- leal (%rdi), %eax
#guard lockRefused [0xD1, 0x27]                   -- shll (%rdi)
#guard lockRefused [0x90]                         -- nop
#guard lockRefused [0xC3]                         -- ret

/-! ## Not decoded at all, with or without the prefix -/

#guard (dec [0x0F, 0xB1, 0x07]).isNone            -- cmpxchgl %eax, (%rdi)
#guard (dec [0xF0, 0x0F, 0xB1, 0x07]).isNone
#guard (dec [0x0F, 0xC1, 0x07]).isNone            -- xaddl %eax, (%rdi)
#guard (dec [0xF0, 0x0F, 0xC1, 0x07]).isNone

end MachineChecked.X86.Lift.LockTest
