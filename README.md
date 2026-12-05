# Lean Solana Kit

Write Solana programs in Lean, prove what they do, and, for small programs today, prove the compiled program does it too.

```sh
lsk new hello && cd hello
lsk build      # Lean checks the proofs in your program, then lean-svm compiles it
lsk test       # runs it in LiteSVM, a test runtime built from Agave's code
lsk prove      # what each theorem rests on; then the compiled bytes proven against the Lean source
lsk deploy     # prints the deploy commands for a fresh wallet (runs nothing)
lsk verify ID  # prints the steps for a verified build (runs nothing)
```

**[Getting started](docs/getting-started.md)**: from nothing to a tested starter program with its proofs, and the steps to deploy and verify it.

## The Lean Client project

[Lean Client](https://leanclient.app) is open-source software for Solana, built around Lean 4. It has five parts, in three repositories. Each part, one level deeper: **[leanclient.app/docs](https://leanclient.app/docs)**

| Part | What it is | Code | Open it |
|---|---|---|---|
| **The validator** | A Solana validator client written in Lean 4. A public node runs it on mainnet | [lean-Solana-client](https://github.com/MidTermDev/lean-Solana-client) | [the public node](https://leanclient.app/#node) |
| **The compiler** (`leanc`) | Our own compiler, from a subset of Lean 4 to a Linux program. It builds the validator | [lean-Solana-client, `leanc/`](https://github.com/MidTermDev/lean-Solana-client/tree/main/leanc) | [docs](https://leanclient.app/docs#compiler) |
| **Lean Solana Kit** | For writing Solana programs in Lean: building blocks that come with theorems, and the `lsk` command | [lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit) | [docs](https://leanclient.app/docs#kit) |
| **Lean AMM** | A token exchange and launchpad on Solana mainnet. Its on-chain program is written in Lean | [lean-amm](https://github.com/MidTermDev/lean-amm) | [amm.leanclient.app](https://amm.leanclient.app) |
| **Lean Verify** | Verified builds for Solana programs written in Lean | [lean-Solana-client, `verify/`](https://github.com/MidTermDev/lean-Solana-client/tree/main/verify) | [leanclient.app/verify](https://leanclient.app/verify) |

**You are here:** Lean Solana Kit.

The kit and Lean AMM build on [lean-svm](https://github.com/aeyakovenko/lean-svm), Anatoly Yakovenko's Lean-to-sBPF compiler. Proofs and verified builds are not an audit.

## Install

You need Linux on x86-64 (what CI runs; macOS untested), git, curl, a POSIX shell, Node.js 18+ (for `lsk prove`) and
Rust 1.97.1+ from [rustup](https://rustup.rs) (for `lsk test`, which compiles LiteSVM on its first run). Lean 4.36.0
comes through [elan](https://github.com/leanprover/elan), Lean's installer; the Solana CLI 4.x is needed only to deploy.

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
git clone --branch v0.1.3 https://github.com/MidTermDev/lean-solana-kit
export PATH="$HOME/.elan/bin:$PWD/lean-solana-kit/bin:$PATH"
lsk new hello && cd hello && lsk test && lsk prove   # about 5 minutes the first time; ends "bytecode: PROVEN"
```

Clone the tag `lsk new` pins (`v0.1.3`), so that `lsk` and the kit a new project requires are the same version.

## What's in it

* **Kit** ([reference](docs/kit.md)): building blocks for programs (signer, writable, owner and key checks;
  overflow-checked math; lamport moves; 128-bit multiply-and-divide; PDAs; token and system calls), each an ordinary
  `SolanaM` definition plus a theorem saying exactly what it does.
* **`lsk`** (`bin/lsk`): one tool with six steps: `new`, `build`, `test`, `prove`, `deploy`, `verify`. The last two
  print the commands and you run them.
* **A template** (`templates/program`): a counter built from Kit, its proof, and a LiteSVM test.
* **The prover** (`Spec/`): sBPF v3 as a Lean definition, what "a build refines its source" means, and
  `refine_auto`, a tactic that proves it for a build with no proof written by hand.

Every theorem rests on Lean's three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## What `lsk prove` proves

For a program within the prover's reach, `Refines Built.hello Program.entrypoint`: on every input on which the
compiled program finishes, the Lean source exits with the same code and leaves the same bytes in the accounts. So
what you proved of the source holds of the bytes you deploy.

Today the prover proves the starter program and small programs like it. It does not yet handle calls to other
programs (token transfers, PDA signing), most loops, or every Kit block;
for those, `lsk prove` says `bytecode: NOT PROVEN` and the program is tested, not proven. What it covers and why is
in [`Spec/AUTO.md`](Spec/AUTO.md). Theorems are about runs that finish: the compute meter and memory faults are
outside the model.

## Built with it

[Lean AMM](https://github.com/MidTermDev/lean-amm), live on Solana mainnet, uses Kit's theorems and this repository's
sBPF semantics in its proofs. Its bytecode proof was written by hand.

Apache-2.0 (`LICENSE`, `NOTICE`).
