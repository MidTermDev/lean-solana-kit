# Changelog

## v0.2.0

### Correction: the assumption about calls to other programs

Every theorem the kit proves about a program that calls another program (`sol_invoke_signed_c`) assumes
`CpiSeesContents` (Spec/Cpi.lean) of the runtime's call handler: a call is answered from what it contains and the
accounts' bytes, not from where in its stack the caller kept the call's structures. Lean AMM's bytecode theorem
assumes it too.

**What was wrong.** As released in v0.1.0 to v0.1.3, the property was stated too strongly for any realistic handler
to have it. It compared two calls given as arbitrary values rather than decoded from memory, and asked for the same
new account lengths read wherever the second call's account infos claimed to lie. Lean's kernel confirms that a
handler which refuses every call and hands the caller's memory back does not have it, and neither does lean-svm's
model of the System and SPL Token programs; the review found that only a handler whose proposed memory repeats one
constant word over the whole input region can have it. A theorem assuming it therefore said nothing about any run
that makes a call under a realistic runtime. Each proof was correct; what the statements said was much less than we
claimed.

**What changed.** `CpiSeesContents` now speaks of two calls decoded from memory as `sol_invoke_signed_c` decodes
them, with both calls' account infos below the input region. The new property asks strictly less than the old one,
so every theorem that assumes it says more. The proofs check against it with no proof changed: the kit's
`refine_auto` for the `--cpi` template and tests/cpi, and Lean AMM's proofs, whose program is unchanged.
`InputLaidOut` (Spec/Layout.lean) also admits an input with no accounts.

**What is shown of it now** (Spec/CpiSees.lean, kernel-checked):

* It holds of every handler that answers from what the called program is given (`content_sees`), and so of models
  of a System `Transfer` and of an SPL Token `TransferChecked`, each with that program's checks, which on concrete
  calls move lamports (5000 → 4993) and change two accounts' data (1000 → 700, 50 → 350) (`sys_moves`,
  `token_moves`). It holds of the handler that refuses every call (`refuse_sees`).
* It is false of lean-svm's `defaultCpiHandler`, for two reasons (`default_not_sees_overlap`,
  `default_not_sees_wrap`). A theorem assuming it says nothing about runs under that handler.
* Agave checks where a call's structures lie (alignment, writable memory, below the input region) and refuses a
  call that fails. Such a refusal aborts the transaction, so the property is assumed of Agave without these checks,
  which answers every call of a completed run as Agave did. That Agave has it in that sense is argued from its
  code, not proven.

The documents now say this. They also say that the kit's sBPF semantics are tested against Agave, not proven equal
to it, and that `TransferCheckedSpec` (Kit/Token.lean) does not describe three things SPL Token does: transfers
signed by a delegate, transfers from an account to itself, and native accounts. Lean AMM's description in the README
now says what its proof covers.

### Also

* `lsk prove` checks the bytecode theorem's axioms and names both assumptions of a program with calls.
* `lsk new --cpi` (templates/cpi): a payment through the System program, proven automatically; CI proves it.
* tests/cpi: two programs with calls (a System transfer then account data; SPL token transfers with and without PDA
  seeds), proven automatically (`tests/cpi/prove.sh`).

## v0.1.3

Proof generation reads the build's folder from `BUILT_DIR`; CI builds Kit and Spec and proves a new project; README
Install section.

## v0.1.2

The `Spec` library lists its modules one by one, so a project requiring the kit can keep its own `Spec/` modules.

## v0.1.1

The prover handles key comparisons, `zeroWords`, both account-walk shapes and inputs as the runtime lays them out
(`laid_out`).

## v0.1.0

Kit (proven building blocks), `lsk` (new, build, test, prove, deploy, verify), a template program, and
`refine_auto`, which proves a build refines its Lean source.
