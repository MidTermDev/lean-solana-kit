# Lean Solana Kit

Write a Solana program in Lean 4, test its compiled code in LiteSVM, and check theorems about the source.
For small programs, `lsk prove` can also prove that the compiled code matches the source on runs that finish.

[Getting started](docs/getting-started.md) · [Kit reference](docs/kit.md) · [Prover coverage](Spec/AUTO.md) · [Releases](CHANGELOG.md)

## Run the counter locally

Start in a directory where you can create `lean-solana-kit/` and `hello/`. CI uses x86-64 Linux. macOS is untested.
Install Git, curl, a POSIX shell, Node.js 18+ for `lsk prove`, and Rust 1.97.1+ via [rustup](https://rustup.rs)
for `lsk test`. If you already have [elan](https://github.com/leanprover/elan), skip the first line.

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export LSK_GIT=https://github.com/Lean-Client/lean-solana-kit
git clone --branch v0.2.0 "$LSK_GIT"
export PATH="$HOME/.elan/bin:$PWD/lean-solana-kit/bin:$PATH"
lsk new hello && cd hello
lsk test
lsk prove
```

The tag matches the dependency pinned by `lsk new`. Setting `LSK_GIT` makes that release write the Lean-Client
URL into `hello/lakefile.toml`. The first run fetches Lean 4.36.0 and compiles LiteSVM, which can take several minutes.
Both commands build `build/hello.so`. Expect four passing tests and `bytecode: PROVEN` for the unchanged counter.

Open [`Program.lean`](templates/program/Program.lean) to compare the counter's `add` function with the `add_ok`
theorem. Change the [LiteSVM tests](templates/program/tests/src/main.rs) to exercise another input and rerun
`lsk test`. For an example that calls the System program, run `lsk new payment --cpi` from the parent directory.

## Where to go next

* [`bin/lsk`](bin/lsk) provides `new`, `build`, `test`, `prove`, `deploy` and `verify`. The last two print
  instructions. The [walkthrough](docs/getting-started.md) covers optional deployment and verified builds.
* [Kit](docs/kit.md) pairs each `SolanaM` building block with a theorem. Start with account checks, checked
  arithmetic, lamport transfers, 128-bit multiply-and-divide, PDAs, and token and System program calls.
* [`Spec/`](Spec/) defines sBPF v3, refinement and the `refine_auto` tactic for proving refinement automatically.

The kit uses [lean-svm](https://github.com/aeyakovenko/lean-svm), Anatoly Yakovenko's Lean-to-sBPF compiler.
The kit's theorems rely only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What `lsk prove` proves

The counter's theorem is `Refines Built.hello Program.entrypoint`. Whenever the compiled program finishes
in the kit's [sBPF v3 model](Spec/Sbpf.lean), the Lean source exits with the same code and leaves the same
bytes in the input region (accounts and instruction data). Properties you prove about those results in the
source therefore carry over to completed runs of the compiled program.

Tests compare the model with Agave through Lean Client's model and conformance fixtures. Equivalence to Agave
remains unproven. The model omits compute metering and memory faults, so the theorem excludes runs that abort
for those reasons.

The prover handles both templates and small programs using account checks, arithmetic, account data
reads and writes, lean-svm's account walk and multiply-and-divide, and certain calls to other programs.
Most loops, large programs and some Kit blocks are [outside its scope](Spec/AUTO.md). If you see
`bytecode: NOT PROVEN`, the compiled program has no refinement proof from this run. Run `lsk test`
separately to exercise it in LiteSVM.

Programs that call other programs through lean-svm's helpers can also have a refinement proof. The
[`--cpi` template](templates/cpi/Program.lean) makes a System transfer. A [25-line SPL transfer example](tests/cpi/Tok.lean)
uses both authority signatures and PDA seeds. These proofs depend on two explicit assumptions in
`RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler) …`.

* [`InputLaidOut`](Spec/Layout.lean) requires the runtime's input layout.
* [`CpiSeesContents`](Spec/Cpi.lean) assumes the runtime answers a call based on its contents and
  the accounts' bytes, independently of where the caller stored the call structures on its stack. Agave checks
  alignment, writable memory and placement below the accounts. A failed check aborts the transaction. The
  assumption concerns Agave with these checks omitted for completed runs. The argument comes from reading
  Agave's code, and remains unproven. [`Spec/CpiSees.lean`](Spec/CpiSees.lean) proves it of
  every handler that answers from what the called program is given, including models of a System transfer and an
  SPL Token transfer that move lamports and change account data. The default lean-svm handler fails this condition.

The theorem compares two executions making the same call. It leaves the called program's behavior unspecified.
[Recorded proof checks](Spec/AUTO.md#programs) took about 30 seconds and 3.5 GB of memory for the `--cpi`
template and about 5 minutes and 19 GB for the SPL transfer example.

[CHANGELOG.md](CHANGELOG.md) records what changed between versions, including the correction of `CpiSeesContents`
in v0.2.0.

## Lean AMM example

[Lean AMM v1](https://github.com/Lean-Client/lean-amm) uses Kit's theorems and sBPF semantics.
It includes [arithmetic proofs](https://github.com/Lean-Client/lean-amm/tree/main/AmmProofs).
The handwritten [`amm_refines_cpi` proof](https://github.com/Lean-Client/lean-amm/blob/main/AmmSpec/Amm/AmmFinal.lean)
compares exit codes and account bytes for completed runs on the inputs listed in `AmmIx`. It assumes three
properties of runtime calls, argued from Agave's code and still unproven. Tests cover how whole instructions
move funds. A proof of those fund movements remains open. The refinement proof applies to the v1 build only. See the [deployed AMM v2 evidence](https://proofs.leanclient.app/amm-v2)
for the separate v2 program.

## Lean Client projects

Browse the [Lean-Client organization](https://github.com/Lean-Client) and [project documentation](https://leanclient.app/docs).
Proofs and verified builds do not replace an independent review.

| Repository | What to explore |
|---|---|
| [lean-solana-kit](https://github.com/Lean-Client/lean-solana-kit) | [Counter](templates/program/Program.lean), [System transfer](templates/cpi/Program.lean) and [Kit reference](docs/kit.md) |
| [lean-Solana-client](https://github.com/Lean-Client/lean-Solana-client) | [Validator](https://leanclient.app/#node), [`leanc` compiler](https://github.com/Lean-Client/lean-Solana-client/tree/main/leanc) and [Lean Verify](https://github.com/Lean-Client/lean-Solana-client/tree/main/verify) |
| [lean-amm](https://github.com/Lean-Client/lean-amm) | Token exchange, launch curves and [reference programs](https://github.com/Lean-Client/lean-amm/tree/main/RefProgs) |
| [lean-proofs](https://github.com/Lean-Client/lean-proofs) | [Proof directory](https://proofs.leanclient.app), farms and proof bounties |
| [lean-launch](https://github.com/Lean-Client/lean-launch) | Solana presale program and its Lean proofs |

Apache-2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)).
