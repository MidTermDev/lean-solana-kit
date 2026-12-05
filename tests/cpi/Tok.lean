import Kit

/-! A test of the prover (tests/cpi/prove.sh), not a program to deploy: SPL token transfers through Kit's
`transferTokens` and, with PDA seeds, `transferTokensSigned`. -/

namespace Tok

open LeanSVM Kit LeanSVM.CPI

/-- Accounts: source, mint, destination (token accounts and their mint), authority, the token program.
Data: op (0: the authority signs; 1: the authority is this program's PDA `["vault", mint, bump]`), decimals,
bump, amount (u64). -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (src, mint, dst, auth, tok, ix, _) ← Input.parseStrict5 input
  SolanaM.require (ix.len == 11) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  let dec ← loadU8 ix.ptr 1
  let bump ← loadU8 ix.ptr 2
  let amt ← loadU64 ix.ptr 3
  requireWritable src
  requireWritable dst
  if op == 0 then
    requireSigner auth
    transferTokens tok src mint dst auth amt dec
  else
    transferTokensSigned tok src mint dst auth amt dec 0x746c6176 (AccountView.keyPtr mint) bump

end Tok
