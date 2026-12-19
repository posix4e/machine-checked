module

public import X86.Model
public import X86.Decode.Encodable
public import X86.Proofs.Bare
public import X86.Proofs.Subset
public import X86.Theory.Theorems

/-!
The x86-64 semantics: Anthropic Rattle's formal x86-64 model (`x86-model/x86/lean`,
Apache-2.0). Unlike Kraken (which operated on assembly without a byte decoder),
`X86` decodes and steps directly over raw x86-64 machine-code bytes (`X86.decode`,
`X86.x86Isa`, `X86.x86Within`), placing x86-64 on the same byte-level ELF trust
ladder as RISC-V (`riscv-zkvm`) and AArch64 (`arm64-semantics`).

Only the semantics core (`X86.Model`, `X86.Decode.Encodable`, `X86.Proofs.Bare`,
`X86.Proofs.Subset`, `X86.Theory.Theorems`) is imported — not the heavy encoder
round-trip proof suite (`X86.Proofs.Encode.*`) or examples.
-/
