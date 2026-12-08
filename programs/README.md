# programs/

Our Solana programs. Each is a standalone `lsk` project that builds on the kit in this repo
(`require lean-solana-kit path = "../.."`), proven source-level here and bytecode-level on a big machine.

```
programs/<name>/
  <Name>.lean        the program (import Kit)
  SolanaOS/          source specs: exact final state, nonzero exit
  Proof/             refine_auto: compiled ELF ⊑ Lean source (Built/ = the build as a Lean def)
  lakefile.toml      requires the kit by path; libs <Name>, SolanaOS, Proof
  lean-toolchain     leanprover/lean4:v4.36.0
```

- Source + specs (normal machine): `lake build <Name> SolanaOS.<Name>Spec SolanaOS.<Name>NZ`
- Bytecode proof (big machine — see solana-os-lean-programs/LAUNCH.md): `lake build Proof`

Programs: `airdrop` (claim-ticket airdrop), `ptoken` (minimal self-contained token).
Cross-program properties (e.g. Conservation across two programs) don't live in a single program project.
