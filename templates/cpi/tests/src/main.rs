// The program in LiteSVM (Agave's runtime): cargo run --release --manifest-path tests/Cargo.toml -- build/<name>.so
use {
    litesvm::LiteSVM,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

fn main() {
    let so = std::env::args().nth(1).expect("usage: program-tests <program.so>");
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let fee_payer = Keypair::new();
    svm.airdrop(&fee_payer.pubkey(), 10_000_000_000).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 5_000_000_000).unwrap();
    let dest = Address::new_unique();
    svm.airdrop(&dest, 1_000_000_000).unwrap();
    let system = Address::new_from_array([0; 32]);

    let mut send = |amt: u64, signs: bool, sys: Address, dest_writable: bool| {
        let ix = Instruction { program_id: program, data: amt.to_le_bytes().to_vec(),
            accounts: vec![AccountMeta { pubkey: payer.pubkey(), is_signer: signs, is_writable: true },
                AccountMeta { pubkey: dest, is_signer: false, is_writable: dest_writable },
                AccountMeta::new_readonly(sys, false)] };
        let signers: Vec<&Keypair> = if signs { vec![&fee_payer, &payer] } else { vec![&fee_payer] };
        let tx = Transaction::new(&signers, Message::new(&[ix], Some(&fee_payer.pubkey())), svm.latest_blockhash());
        let ok = svm.send_transaction(tx).is_ok();
        svm.expire_blockhash();
        (ok, svm.get_balance(&dest).unwrap())
    };
    let mut pass = true;
    let mut check = |name: &str, c: bool| { println!("{} {name}", if c { "ok  " } else { "FAIL" }); pass &= c; };
    check("pays 7 lamports", send(7, true, system, true) == (true, 1_000_000_007));
    check("refused without the payer's signature", send(1, false, system, true) == (false, 1_000_000_007));
    check("refused when the recipient is not writable", send(1, true, system, false) == (false, 1_000_000_007));
    check("refused when account 2 is not the System program", send(1, true, program, true) == (false, 1_000_000_007));
    check("refused beyond the payer's balance", send(6_000_000_000, true, system, true) == (false, 1_000_000_007));
    std::process::exit(if pass { 0 } else { 1 });
}
