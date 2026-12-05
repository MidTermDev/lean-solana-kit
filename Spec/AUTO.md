# Refinement proofs with no proof by hand

`make autoproof` builds each program in `AUTO` (Makefile) with lean-svm, writes `Spec/Built/<name>.lean`
(scripts/spec-gen.mjs: the instruction words, decoded and checked by the kernel), then
`Spec/Auto/<name>.lean` (scripts/proof-gen.mjs: the theorem and the facts about this build the tactic needs),
and has Lean's kernel check

    theorem <name>_refines : Refines Built.<name> <Module>.entrypoint := by refine_auto …

`Refines` (Spec/Refine.lean) has no hypotheses beyond `Loaded` (constants at 0, the source's stack at the
build's first frame): on every input, whenever the build finishes, the source exits with the same code and leaves
every byte of the input region as the build did. Standard axioms only (propext, Classical.choice, Quot.sound).
A build that calls other programs is proven under two stated assumptions instead (below, "Calls of other programs"):

    theorem <name>_refines : RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler)
      Built.<name> <Module>.entrypoint := by refine_auto … cpi_calls

## What the generator finds in the build

* lean-svm's account walk (`skipAccounts`, any registers): a `SkipLoopAt` fact per loop (13 instructions), or
  `SkipLoop2At` (its other shape, 14), or, where `nextCursor` is compiled as a function of its own (larger builds:
  the AMM, the CPI examples), `SkipCallFact` (the 7-instruction loop calling it and the function, Spec/SkipCall.lean)
  and a `NextCallAt` fact for each other call of it.
* lean-svm's `zeroWords` (its tail call a 7-instruction loop, any registers): a `ZeroLoopAt` fact
  (Spec/ZeroWords.lean).
* lean-svm's multiply-and-divide callee and its 64-step division loop (`SlowAt`, `DivLoopAt`, patterns read from
  Spec/MulDiv.lean).
* lean-svm's inline 32-byte key comparison (`pubkeyEq`: four word compares leaving early to one end with a flag,
  any registers): a `KeyEqAt` fact (Spec/KeyEq.lean).
* Every branch whose two paths meet again (a diamond, diamonds inside allowed): branch ↦ meeting point.
* Every `sol_invoke_signed_c` (`syscall 0xa22b9c85`): an `InvokeAt` fact (Spec/Cpi.lean); the theorem is then the
  `cpi_calls` one.

Each fact is checked by the kernel (`simp [SkipLoopAt]` over the per-instruction lemmas); the generator is not
trusted.

## What `refine_auto` does (Spec/Auto.lean, Spec/AutoMem.lean)

1. Steps the build symbolically from its entry (`halts_iff`), the registers kept as eleven values (`R`).
2. At an account walk: `skip_loop_set` (the cursor becomes a variable `w` with `skipV … = w`).
   At a walk calling `nextCursor`: `skip_call` (as `skip_loop_set`). At another call of it: `next_call` (`r0`
   becomes `nextAcc …`, then a cursor variable as at a join).
   At a `zeroWords` loop: `zero_loop` (the memory becomes `zw env base off n`, the source's `zeroWords_apply`).
   At a key comparison: `key_eq` (the flag becomes `if keyEqB … then 1 else 0`, `keyEqB` the source's
   `pubkeyEq` result by `pubkeyEq_eq`).
   At a call into mulDiv128Slow: `slow_call`, a case split on Kit's copy of the source's result.
   At a call of another program: `invoke_step` (its code and memory become variables `rc`, `M`, with the call they
   came from as `hI`).
   At a branch that meets again: `halts_join` (one run past it; a cursor `if dup then … else …` becomes a
   variable). Any other branch: split on the jump's condition.
3. At each exit: the source run on the same memory with the build's path facts (the account cursors kept as
   variables: the facts `(if … = 255 then … else …) = c` first rewritten by the others, then used to rewrite the
   source's own cursors as it computes them; failing that, the cursors put back) — lazily (each definition unfolds
   by a propositional rewrite only where the run has got to), splitting a test of the source the facts do not
   settle; then the memories compared from the input region up (`Agree`: scratch below it dropped on either side,
   the same write peeled off both), contradictory paths closed by `omega`. Where the source calls another program,
   its call is answered as the build's was (`src_invoke`, below), and the run goes on.

## Programs

| program | result | check time |
|---|---|---|
| lean-svm Noop | proven automatically | 1 s |
| lean-svm Counter | proven automatically | 5 s |
| lean-svm HashCheck (sha256, clock syscalls, stack buffers) | proven automatically | 3 s |
| RefProgs.CallTest (internal call, scratch at different stack addresses) | proven automatically | 1 s |
| RefProgs.MulDivTest (mulDiv128Slow call, 64-step division loop) | proven automatically | 2 s |
| RefProgs.ZeroTest (`zeroWords` over an account's data, the walk's other shape) | proven automatically | 1 s |
| RefProgs.WalkTest (`parse4`: `nextCursor` a function, called inline and in the walk) | proven automatically | 2 s |
| lean-svm Vault (three key comparisons, lamport transfer, log) | proven automatically | 6 s |
| templates/program (`lsk new`: Kit's checks, `parseStrict2`) | proven automatically (`lsk prove`) | 13 s |
| templates/cpi (`lsk new --cpi`: Kit's checks, `checkSystemProg`, `systemTransfer`) | proven automatically, `cpi_calls` (`lsk prove`) | 27 s |
| SPL transfer test (Kit's `transferTokens`, and `transferTokensSigned` with PDA seeds; `parseStrict5`) | proven automatically, `cpi_calls` | 5 min |
| tally test (`systemTransfer`, then the source reads and writes an account's data; `requireOwner`, `parseStrict4`) | proven automatically, `cpi_calls` | 48 s |
| CompilerRegression, DutchAuction (Lending, BondingCurve not tried) | not handled (below) | |

## Inputs as the runtime lays them out

`node scripts/proof-gen.mjs NAME MODULE NS laid_out` states `RefinesOn InputLaidOut` instead of `Refines`
(Spec/Layout.lean): the first account is not a duplicate, every cursor of the account walk lies in the input region
and every account's data is at most 10 MiB, as for every input the runtime serializes. At each exit `refine_auto`
then derives, from the build's walk, that the instruction data lies past the first account's data (`ix_above`), and
reads past writes the numbers keep apart see the memory before them (Spec/Far.lean, discharged by `omega`), in the
build's facts and as the source runs. No program in `AUTO` needs it yet; CompilerRegression does (below).

## Calls of other programs

A build with a `sol_invoke_signed_c` is proven as `RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents
env.cpiHandler)`. The two assumptions, stated in the theorem:

* `InputLaidOut env` (Spec/Layout.lean, above): the input is as the runtime serializes it.
* `CpiSeesContents env.cpiHandler` (Spec/Cpi.lean): on memories agreeing from the input region up, two invocations
  with the same contents (`cpiView`: the program id's bytes, each meta's key bytes and flags, the data bytes, each
  account info's fields but its own address, the seeds' bytes) whose account infos point where the runtime lays
  accounts out (`SerialInfo`) get the same code, the same memory from the input region up and the same new lengths.
  This is argued from Agave's `cpi_common` (Spec/Cpi.lean's module doc), not proven. Nothing is assumed about what
  the called program does: the theorem holds whatever the System or Token program does with the call.

How (Spec/Cpi.lean, Spec/Auto.lean):

* The build's call: `invoke_step` makes its code and memory variables (`rc`, `M`), the call kept as `hI`.
* The source's call (`srcCpi`, when the source run reaches `sysInvokeSignedC … S`): `src_invoke` answers it as the
  build's first call not yet used, from `invoke_agree`, giving the same `rc` and a memory `M'` with `hA : Agree M' M`.
  Its premises: the memories before the calls agree from the input region up (`agree_tac'`); the two `cpiView`s are
  equal (`cpi_view`: each pointer read back from the stack buffer its side wrote, each read of the input region taken
  past the other's stack stores to the memory before them, stack bytes such as the data and the seeds evaluated);
  the source's infos are `SerialInfo` (`omega` on the accounts' places).
* The accounts' places (`cursorRegions`): each cursor the build kept as a variable is `skipV env 0x400000008 k` for
  its `k`, hence in the input region by `InputLaidOut`; a walk on a memory with spilled registers is the walk on the
  input (`skipV_agree`); the build's facts read past its stack stores (`farFacts`, key comparisons too).
* Reads past stores are decided without `omega` (`cpi_far`): two numerals by evaluation, an account's field `c + k`
  against the stack from `c`'s region facts (`far_input`).
* After a call, the source's reads of the input region are the build's (`agree_reads`, by `hA`).

lean-svm's call helpers are unfolded as the source runs (`libDefs`): `systemTransfer`, `tokenTransferChecked`,
`tokenTransferCheckedSigned` (through the private `cpiExecTransferChecked`), `tokenMintToSigned`, `tokenBurn`,
`systemAllocateSigned`, `systemAssignSigned`, `tokenInitializeAccount3`, the program-id checks, and Kit's
`transferTokens` / `transferTokensSigned`. Only the System transfer and `TransferChecked` (with and without seeds) are
exercised by the programs above.

## Not handled

* **CompilerRegression** (`laid_out`): stepping reaches its 6 exits; the 5 refusals close in under 1 s each. The
  success exit: with the layout facts the source evaluates in ~15 s to 12 paths (zero divisor or not, saturating
  subtraction), with no test left that the build's facts do not settle. What is left is comparing the memories,
  which as the tactic stands takes over 40 minutes and does not finish: the goal is ~500 kB (the walk's value put
  back by `subst_vars`, the source's byte-by-byte `memset` of 40 + 32 + 20 bytes against the build's 8- and 4-byte
  stores, `memcmpLoop` over 32 stack bytes written in different widths, the clock and sha256 buffers). Needed: keep
  the walk's value a variable in the comparison, evaluate stack-only computations (`memcmpLoop` at constant
  addresses) before comparing, a write-splitting normal form for constant stores (`writeU64 a c` as 8 byte writes),
  the 32-bit lemmas in the tactic's simp sets (Spec/Alu32.lean has `sext32_and` and `add32`/`mul32` + `mov32` as
  the source's widened `UInt32` sum and product; sub, div and mod still to write).
* **Large CPI programs** (DutchAuction; Lending and BondingCurve are of the same size and were not tried): the
  calls themselves are handled now (above), but DutchAuction's run is too long for practical checking: stepping the
  build to its exits takes ~15 min and ~30 GB (spec-gen's module for its 937 instructions alone takes ~25 GB to
  check), and of its 258 exits the second already ran over 13 minutes in the source's evaluation (a refusal path
  through the handlers' branches) before the 30-minute cap. Needed: per-handler proofs (each `@[noinline]` handler
  proven once as a function, as Spec/Callee.lean does for small callees, instead of re-stepping it at every exit), and
  a cheaper source evaluation on long refusal paths.
