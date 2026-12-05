import Kit

/-! A test of the prover (tests/cpi/prove.sh), not a program to deploy: a call of another program, then reads and
writes of an account's data after it. -/

namespace Tally

open LeanSVM Kit LeanSVM.CPI

/-- Pay through the System program, then add the amount to a tally (account 3's first data word). -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (payer, dest, sys, tally, ix, progId) ← Input.parseStrict4 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let amt ← loadU64 ix.ptr 0
  requireSigner payer
  requireWritable tally
  requireOwner tally progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen tally) == 8) Err.invalidAccountData
  checkSystemProg sys
  systemTransfer sys payer dest amt
  let n ← AccountView.readDataU64 tally 0
  AccountView.writeDataU64 tally 0 (n + amt)

end Tally
