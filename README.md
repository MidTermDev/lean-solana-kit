# Lean Solana Kit

Write Solana programs in Lean, prove what they do, and prove the compiled program does it too.

```sh
lsk new hello && cd hello
lsk build      # Lean's kernel checks every proof; lean-svm compiles to sBPF
lsk test       # runs the program in LiteSVM, Agave's runtime
lsk prove      # what each theorem rests on; then the compiled bytes proven against the Lean source
lsk deploy     # prints the deploy commands for a fresh wallet (runs nothing)
lsk verify ID  # prints the steps for Solscan's verified mark (runs nothing)
```

**[Getting started](docs/getting-started.md)**: from nothing to a proven, deployed, verified program.

## Install

You need Linux on x86-64 (what CI runs; macOS untested), git, curl, a POSIX shell, Node.js 18+ (for `lsk prove`) and
Rust 1.97.1+ from [rustup](https://rustup.rs) (for `lsk test`, which compiles LiteSVM on its first run). Lean 4.36.0
comes through [elan](https://github.com/leanprover/elan), Lean's installer; the Solana CLI 4.x is needed only to deploy.

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
git clone --branch v0.2.0 https://github.com/MidTermDev/lean-solana-kit
export PATH="$HOME/.elan/bin:$PWD/lean-solana-kit/bin:$PATH"
lsk new hello && cd hello && lsk test && lsk prove   # about 5 minutes the first time; ends "bytecode: PROVEN"
```

Clone the tag `lsk new` pins (`v0.2.0`), so that `lsk` and the kit a new project requires are the same version.

## What's in it

* **Kit** ([reference](docs/kit.md)): building blocks for programs (signer, writable, owner and key checks;
  overflow-checked math; lamport moves; 128-bit multiply-and-divide; PDAs; token and system calls), each an ordinary
  `SolanaM` definition plus a theorem saying exactly what it does.
* **`lsk`** (`bin/lsk`): one command from a new project to a verified deployment.
* **Two templates**: `templates/program` (`lsk new <name>`), a counter built from Kit, its proof, and a LiteSVM
  test; `templates/cpi` (`lsk new <name> --cpi`), a payment through the System program.
* **The prover** (`Spec/`): sBPF v3 as a Lean definition, what "a build refines its source" means, and
  `refine_auto`, a tactic that proves it for a build with no proof written by hand.

Every theorem rests on Lean's three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## What `lsk prove` proves

For a program within the prover's reach, `Refines Built.hello Program.entrypoint`: on every input on which the
compiled program finishes, the Lean source exits with the same code and leaves the same bytes in the input region
(the accounts and the instruction data). So what you proved of the source about its exit code and the accounts
also holds of every run of the compiled program that finishes, as the kit's Lean description of sBPF v3
([`Spec/Sbpf.lean`](Spec/Sbpf.lean)) runs it. That description is tested against Agave (through leanClient's model
and its conformance fixtures), not proven equal to it. It has no compute meter and no memory faults: runs that fail
or run out of compute are outside the theorem.

Today the prover handles account checks, arithmetic, account data reads and writes, lean-svm's account walk and its
multiply-and-divide. It does not yet handle most loops or large programs; for those, `lsk prove` says
`bytecode: NOT PROVEN` and the program is tested, not proven. What it covers and why is in
[`Spec/AUTO.md`](Spec/AUTO.md).

A program that calls other programs through lean-svm's helpers (System transfers; SPL token transfers, signed by
the authority or by PDA seeds) can be proven the same way if it is within reach (the `--cpi` template and a
25-line SPL transfer program in tests/cpi are), under two assumptions written in its theorem
(`RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler) …`):

* `InputLaidOut` ([`Spec/Layout.lean`](Spec/Layout.lean)): the input is laid out as the runtime lays it out.
* `CpiSeesContents` ([`Spec/Cpi.lean`](Spec/Cpi.lean)): the runtime answers a call from what the call contains and
  the accounts' bytes, not from where in its stack the caller kept the call's structures. Agave does check where
  they lie (alignment, writable memory, below the accounts) and refuses a call that fails, which aborts the
  transaction; so the assumption is about Agave without these checks, which answers every call of a completed run
  as Agave did. It is argued from Agave's code, not proven. [`Spec/CpiSees.lean`](Spec/CpiSees.lean) proves it of
  every handler that answers from what the called program is given, including models of a System transfer and an
  SPL Token transfer that move lamports and change account data; it is false of lean-svm's default handler.

The theorem compares the build with the source, both making the same call; it says nothing of what the called
program does. These proofs cost more: the `--cpi` template about 30 s and 3.5 GB of memory, a 25-line SPL transfer
program (tests/cpi) about 5 minutes and 19 GB.

[CHANGELOG.md](CHANGELOG.md) records what changed between versions, including the correction of `CpiSeesContents`
in v0.2.0.

## Built with it

[Lean AMM](https://github.com/MidTermDev/lean-amm), live on Solana mainnet, is built with Kit's blocks. Its
arithmetic is proven. Its compiled program is proven to return what its Lean source returns and leave the same
account bytes on every run that finishes, for the inputs its theorem lists, assuming three stated properties of how
the runtime handles calls to other programs (argued from Agave's code, not proven). That proof was written by hand,
with this repository's sBPF semantics. What each whole instruction does with funds is tested, not proven.

Apache-2.0 (`LICENSE`, `NOTICE`).
