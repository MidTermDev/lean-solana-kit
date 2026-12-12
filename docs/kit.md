# Kit

Proven building blocks for Solana programs written in Lean and compiled to sBPF by
[lean-svm](https://github.com/aeyakovenko/lean-svm). Each block is an ordinary `SolanaM` definition, so it
compiles with the rest of the program, plus a theorem saying exactly what it does. Every theorem rests on Lean's
three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Use it

For a new project, follow [Getting started](getting-started.md). The counter and System transfer templates
already include Kit. For an existing project, add this dependency to `lakefile.toml`.

```toml
[[require]]
name = "lean-solana-kit"
git = "https://github.com/Lean-Client/lean-solana-kit"
rev = "v0.2.0"
```

Use Lean 4.36.0 as specified in [`lean-toolchain`](../lean-toolchain). Add `import Kit` to your Lean
module. This brings in lean-svm (revision `0b534f9`) and its `lean-svm build` compiler. The bytecode prover
in [`Spec/`](../Spec/) builds only when imported. Run these commands from the project root to update
the dependency and check Kit's proofs.

```sh
lake update lean-solana-kit
lake build Kit
```

lean-svm compiles a restricted subset of Lean. Follow the [counter](../templates/program/Program.lean)
and write `SolanaM` do-blocks using `@[inline]` helpers.

## Writing a proof with Kit

A program is a chain of `SolanaM` steps. The counter theorem describes a successful run (`prog s = .ok u s'`).
In this excerpt, `bind_ok` splits off the first step. Each check's `_ok` theorem gives a fact and an equality
showing the state stayed the same. Use `rw` to continue in that state.

```lean
theorem add_ok … (h : add counter user progId amt s = .ok u s') : … := by
  unfold add at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h                                   -- a read: the value is `s.readU64 p`
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨m, s1, h1, h⟩ := bind_ok h; obtain ⟨hm, _, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  …
```

Give each step's facts their own names (`subst` reorders hypotheses, and a reused `h` comes back as the wrong
one). See the [complete proof](../templates/program/Program.lean) and
[larger examples](https://github.com/Lean-Client/lean-amm/tree/main/RefProgs). Use `bind_ok`, `bind_apply`
and the `_eq`/`_ok` theorems. Avoid letting `simp` unfold `SolanaM.bind` itself.

## Blocks

`s` is the machine state before a step, `s'` after. "Changes nothing" means `s' = s`.

| Block | File | Guarantee |
|---|---|---|
| `requireSigner acc` | Checks | succeeds exactly when the account's signer flag is set; changes nothing (`requireSigner_eq`) |
| `requireWritable acc` | Checks | succeeds exactly when the writable flag is set; changes nothing |
| `requireKey acc k` | Checks | succeeds exactly when the account's key equals the 32 bytes at `k`; changes nothing |
| `requireOwner acc k` | Checks | succeeds exactly when the account's owner equals the key at `k`; changes nothing |
| `requireDistinct a b` | Checks | succeeds exactly when the two keys differ; changes nothing |
| `checkedAdd64`, `checkedSub64`, `checkedMul64` | Math | succeed exactly when the true result fits in 64 bits, and return it; change nothing |
| `mulDiv64_ok`, `mulDiv64Ceil_ok` | Math | lean-svm's 128-bit multiply-and-divide returns ⌊a·b/d⌋ (⌈a·b/d⌉), writing only 8 bytes below the stack pointer |
| `moveLamports src dst amt` | Lamports | takes exactly `amt` from `src`, gives it to `dst`, total unchanged, no other byte written; a failure names its cause and changes nothing |
| `copyKey dst src` | Keys | the key at `dst` becomes the key at `src`; no byte outside the 32 written changes |
| `createProgramAddress` | Pda | Solana's `create_program_address` (SHA-256, off-curve test), checked against the CLI |
| `sysInvokeSignedC_signer_derived` | Pda | under `AgaveSigners`, a successful call's signer the caller does not hold is derived from the seeds passed |
| `authority_signed_by_seeds` | Pda | the same, for an authority that did not sign the transaction |
| `tokenTransferChecked_ok` | TokenCall | under `TransferCheckedSpecFor P`, lean-svm's call moves exactly the amount between the two balances and checks mint, owner, decimals; nothing else changes but 376 bytes of stack |
| `tokenTransferCheckedSigned_ok` | TokenCall | the same with PDA seeds (448 bytes of stack); under `AgaveSigners`, the authority is the seeds' address unless it signed |
| `transferTokens`, `transferTokensSigned` | TokenCall | the two calls, first checking the program is SPL Token |
| `tokenMintToSigned_ok`, `tokenBurn_ok` | TokenMint | under `MintToSpec` / `BurnSpec`, supply and balance move by exactly the amount; mint authority (or owner) checked; signed mint only through the seeds |
| `systemAllocateSigned_ok` | System | under `AllocateZeroSpec`, a zero-byte allocation writes only its stack; under `AgaveSigners`, it proves the account is the seeds' address |

Supporting lemmas: `Step` (stepping through `SolanaM`, `Atomic`/`ReadOnly`: a sequence of checks ending in an
atomic step does all its writes or none), `Mem` (word reads and writes, kernel-checked), `MulDiv` (lean-svm's
multiply-and-divide re-proven without `bv_decide`).

## Hypotheses

The blocks that call other programs need assumptions about them, because lean-svm hands calls to a handler
(`SvmState.cpiHandler`) about which nothing is known. They are stated as properties of that handler:

| Hypothesis | Models |
|---|---|
| `TransferCheckedSpecFor P h K` | the token program with id `K`: a successful `TransferChecked` of a mint satisfying `P` checked mint, owner, decimals, balance, and moved exactly the amount (`TransferCheckedSpec` = every mint) |
| `MintToSpec`, `BurnSpec` | the token program's `MintTo` and `Burn`: authority checked, supply and balance moved by exactly the amount |
| `AllocateZeroSpec` | the System program: a zero-byte `Allocate` changes nothing but its own account record |
| `AgaveSigners h cs id` | Agave's runtime: a call succeeds only if every account it asks to sign is a signer of the caller (`cs`) or derived from the seeds passed with program id `id` |

They describe the common case of what Agave and the real programs do; lean-amm's `RefineRuntime.handler` implements
the same rules executably and agreed with Agave on its refinement cases. They are assumptions, not theorems about
those programs, and a handler meeting one refuses what it does not describe, where the real program may succeed.
For `TransferCheckedSpecFor`, SPL Token also accepts a transfer signed by a delegate, a transfer from an account to
itself (with no change), and moves lamports for native (wrapped SOL) accounts: a theorem under the spec does not
cover a run that makes such a call.

The call blocks also assume where the loader put things, as hypotheses of each theorem:

* `AboveStack sp a`: the account lies above the stack pointer with 16 MiB before the end of memory;
* `Apart p q`: the two 8-byte balances do not overlap (distinct keys are not enough: keys are data);
* the stack has the bytes the call uses; token account data within Solana's 10 MiB.

## Examples

Start with the [counter and its proof](../templates/program/Program.lean) or the
[System transfer](../templates/cpi/Program.lean) generated by `lsk new payment --cpi`.
The [Lean AMM v1 reference programs](https://github.com/Lean-Client/lean-amm/tree/main/RefProgs)
illustrate more involved proofs.

| Example | Property to look for |
|---|---|
| [Vault](https://github.com/Lean-Client/lean-amm/blob/main/RefProgs/Vault.lean) | Only the stored owner withdraws. The transfer conserves lamports and leaves other bytes unchanged. |
| [Escrow](https://github.com/Lean-Client/lean-amm/blob/main/RefProgs/Escrow.lean) | Funds go to the taker with the maker's signature or back with the taker's. |
| [Token vault](https://github.com/Lean-Client/lean-amm/blob/main/RefProgs/TokenVault.lean) | Only the stored owner withdraws. The PDA signs through the program's seeds under the stated handler assumptions. |

The [LiteSVM harness](https://github.com/Lean-Client/lean-amm/tree/main/tests/refprogs) runs all three
reference programs and uses the SPL Token program for the token vault. From the **lean-amm** repository root,
build the files the harness expects, then run the tests.

```sh
lake build RefProgs
mkdir -p build
lake exe lean-svm build RefProgs.Vault RefProgs.Vault.entrypoint -o build/refvault.so
lake exe lean-svm build RefProgs.Escrow RefProgs.Escrow.entrypoint -o build/refescrow.so
lake exe lean-svm build RefProgs.TokenVault RefProgs.TokenVault.entrypoint -o build/reftokenvault.so
cargo run --release --manifest-path tests/refprogs/Cargo.toml
```

The [AMM v1 proofs](https://github.com/Lean-Client/lean-amm/tree/main/AmmProofs) include arithmetic results.
The handwritten [`amm_refines_cpi` theorem](https://github.com/Lean-Client/lean-amm/blob/main/AmmSpec/Amm/AmmFinal.lean)
compares the v1 build with its source on completed runs for the listed inputs under three assumptions about
calls. Whole-instruction fund movements have test coverage. See the separate
[evidence for deployed AMM v2](https://proofs.leanclient.app/amm-v2).
