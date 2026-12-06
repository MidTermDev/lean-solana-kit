import Spec.Cpi

/-!
# Which handlers see only what a called program sees

`CpiSeesContents` (Spec/Cpi.lean) is assumed of the runtime by every theorem about a build that calls another
program. Proven here:

* `refuse_sees`: the handler that refuses every call and hands the memory back has it.
* `content_sees`: every handler whose answer is a function of what the called program is given (the call's
  `cpiView` and the bytes from the input region up), and which writes each account's new length into its info's
  own `data_len` field as Agave does, has it (`contentHandler F`, for any `F`). No choice of the definition's
  quantifiers (two calls sharing memory, no infos, duplicate infos, infos overlapping the instruction, addresses
  near the top of memory) refutes such a handler. It admits handlers Agave could never be, too (a constant answer,
  say): the property is an assumption about how a handler reads a call, not a model of the runtime.
* Two such handlers, each a model of a real call in its common case, run on a concrete input:
  `sysHandler`, the System program's `Transfer` with that program's checks (`sys_moves`: 5000 → 4993 and
  1000 → 1007 lamports; `sys_refuses_unsigned`), and `tokenHandler`, SPL Token's `TransferChecked` with that
  program's checks, which changes two accounts' data (`token_moves`: 1000 → 700 and 50 → 350; `token_refused`).
  So the property admits successful calls that move lamports and change account data. Both take the signature
  from the caller's own serialized signer flag (no PDA seeds) and refuse what they do not model (for the token
  transfer: delegates, multisig authorities, native accounts, Token-2022). They are not Agave.

Not having it:

* lean-svm's `defaultCpiHandler` (its model of the System and SPL Token programs), for two reasons:
  `default_not_sees_overlap`: its System `Assign` copies the new owner from the instruction data byte by byte while
  it writes the owner field, so data lying in the account itself gives another owner than the same bytes in the
  stack (Agave copies the instruction into owned memory first); `default_not_sees_wrap`: its `TransferChecked`
  reads the balance of an account whose key lies 144 bytes below 2^64 at an address that wraps to 0, below the
  input region (no input the runtime serializes puts an account there). So a theorem assuming `CpiSeesContents`
  says nothing about runs under lean-svm's default handler.
* Agave itself, as far as its checks of where the call's structures lie go: see Spec/Cpi.lean's module doc.
-/

namespace Spec
open LeanSVM

/-- A decoded info's length is the word at its own address + 16. -/
theorem decode_lens (m : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64),
    newLens m (decodeCpiInfos m p n) = (decodeCpiInfos m p n).map (·.dataLen)
  | 0, _ => rfl
  | n + 1, p => by
    simp only [decodeCpiInfos, newLens, List.map_cons, List.cons.injEq, true_and]
    exact decode_lens m n (p + 56)

/-- A handler that refuses every call and hands the memory back has the property. -/
theorem refuse_sees : CpiSeesContents (fun m _ => (1, m)) := by
  intro m1 m2 ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2; dsimp only; intro hag hv _ _
  refine ⟨rfl, hag, ?_⟩
  have h4 := congrArg (fun x => x.2.2.2.1.map (fun v => v.2.2.1)) hv
  simp only [cpiView, List.map_map] at h4
  show newLens m1 (decodeCpiInfos m1 ip1 il1.toNat) = newLens m2 (decodeCpiInfos m2 ip2 il2.toNat)
  rw [decode_lens, decode_lens]
  exact h4

theorem mr64_congr2 {m1 m2 : UInt64 → UInt8} {x y : UInt64}
    (h : ∀ k : Nat, k < 8 → m1 (x + UInt64.ofNat k) = m2 (y + UInt64.ofNat k)) : memReadU64 m1 x = memReadU64 m2 y := by
  have a : ∀ (z : UInt64) (k : Nat), z + 4 + UInt64.ofNat k = z + UInt64.ofNat (4 + k) := fun z k => by
    rw [UInt64.add_assoc, UInt64.ofNat_add]; rfl
  have e0 : m1 x = m2 y := by simpa using h 0 (by decide)
  have e1 : m1 (x + 1) = m2 (y + 1) := h 1 (by decide)
  have e2 : m1 (x + 2) = m2 (y + 2) := h 2 (by decide)
  have e3 : m1 (x + 3) = m2 (y + 3) := h 3 (by decide)
  have e4 : m1 (x + 4) = m2 (y + 4) := h 4 (by decide)
  have e5 : m1 (x + 4 + 1) = m2 (y + 4 + 1) := by have := h 5 (by decide); rwa [← a x 1, ← a y 1] at this
  have e6 : m1 (x + 4 + 2) = m2 (y + 4 + 2) := by have := h 6 (by decide); rwa [← a x 2, ← a y 2] at this
  have e7 : m1 (x + 4 + 3) = m2 (y + 4 + 3) := by have := h 7 (by decide); rwa [← a x 3, ← a y 3] at this
  unfold memReadU64 memReadU32
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-! ## Every handler that answers from what the called program is given -/

/-- What `cpiView` returns. -/
abbrev View := List UInt8 × List (List UInt8 × UInt8 × UInt8) × List UInt8 ×
  List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Bool × Bool) × List (List (List UInt8))

/-- The bytes from the input region up; zero below. -/
def upper (m : UInt64 → UInt8) : UInt64 → UInt8 := fun a => if inputStart.toNat ≤ a.toNat then m a else 0

/-- Write the new length of the `k`-th, `k+1`-th, ... info into each info's own `data_len` field. -/
def writeLens (m : UInt64 → UInt8) : List CpiAccountInfo → Nat → (Nat → UInt64) → (UInt64 → UInt8)
  | [], _, _ => m
  | i :: r, k, f => writeLens (M.w64 m (i.infoPtr + 16) (f k)) r (k + 1) f

/-- The handler of a callee `F` given only contents: `F` answers a code, the new bytes from the input region up and
each info's new length (by its place in the call); the lengths are written into the infos' own fields, as Agave's
`update_caller_account` does. -/
def contentHandler (F : View → (UInt64 → UInt8) → UInt64 × (UInt64 → UInt8) × (Nat → UInt64))
    (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  ((F (cpiView m inv) (upper m)).1,
    fun a => if inputStart.toNat ≤ a.toNat then (F (cpiView m inv) (upper m)).2.1 a
      else writeLens m inv.infos 0 (F (cpiView m inv) (upper m)).2.2 a)

def lensFrom (f : Nat → UInt64) : Nat → Nat → List UInt64
  | _, 0 => []
  | k, n + 1 => f k :: lensFrom f (k + 1) n

theorem decode_length (m : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64), (decodeCpiInfos m p n).length = n
  | 0, _ => rfl
  | n + 1, p => by simp only [decodeCpiInfos, List.length_cons, decode_length m n (p + 56)]

/-- Infos decoded below the input region lie at or above where the array starts (no wrap). -/
theorem decode_ge (m : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64),
    (∀ i ∈ decodeCpiInfos m p n, i.infoPtr.toNat + 24 ≤ inputStart.toNat) →
    ∀ i ∈ decodeCpiInfos m p n, p.toNat ≤ i.infoPtr.toNat
  | 0, _, _ => by intro i hi; cases hi
  | n + 1, p, h => by
    intro i hi
    simp only [decodeCpiInfos, List.mem_cons] at hi h
    rcases hi with rfl | hi
    · exact Nat.le_refl _
    · have h0 := h _ (Or.inl rfl)
      have := decode_ge m n (p + 56) (fun j hj => h j (Or.inr hj)) i hi
      have e : (p + 56).toNat = p.toNat + 56 := by
        rw [UInt64.toNat_add]; simp only [inputStart, UInt64.reduceToNat] at h0 ⊢; omega
      omega

theorem writeLens_frame : ∀ (l : List CpiAccountInfo) (m0 : UInt64 → UInt8) (k : Nat) (f : Nat → UInt64) (q : UInt64),
    (∀ j ∈ l, Far q 8 (j.infoPtr + 16) 8) → memReadU64 (writeLens m0 l k f) q = memReadU64 m0 q
  | [], _, _, _, _, _ => rfl
  | j :: r, m0, k, f, q, h => by
    show memReadU64 (writeLens (M.w64 m0 (j.infoPtr + 16) (f k)) r (k + 1) f) q = _
    rw [writeLens_frame r _ _ _ q (fun x hx => h x (List.mem_cons_of_mem _ hx)), r64w64_far (h j List.mem_cons_self)]

/-- Reading the lengths back: each info's field holds its own new length. -/
theorem readback (m : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64) (m0 : UInt64 → UInt8) (k : Nat) (f : Nat → UInt64),
    (∀ i ∈ decodeCpiInfos m p n, i.infoPtr.toNat + 24 ≤ inputStart.toNat) →
    newLens (writeLens m0 (decodeCpiInfos m p n) k f) (decodeCpiInfos m p n) = lensFrom f k n
  | 0, _, _, _, _, _ => rfl
  | n + 1, p, m0, k, f, h => by
    have h' := h
    simp only [decodeCpiInfos, List.mem_cons, forall_eq_or_imp] at h'
    have h0 : p.toNat + 24 ≤ inputStart.toNat := h'.1
    have hr : ∀ i ∈ decodeCpiInfos m (p + 56) n, i.infoPtr.toNat + 24 ≤ inputStart.toNat :=
      fun i hi => h i (by simp only [decodeCpiInfos, List.mem_cons]; exact Or.inr hi)
    have e : (p + 56).toNat = p.toNat + 56 := by
      rw [UInt64.toNat_add]; simp only [inputStart, UInt64.reduceToNat] at h0 ⊢; omega
    have far : ∀ j ∈ decodeCpiInfos m (p + 56) n, Far (p + 16) 8 (j.infoPtr + 16) 8 := by
      intro j hj
      have h1 := decode_ge m n (p + 56) hr j hj
      have h2 := hr j hj
      unfold Far
      rw [UInt64.toNat_add, UInt64.toNat_add]
      simp only [inputStart, UInt64.reduceToNat] at h0 h2 ⊢
      omega
    simp only [decodeCpiInfos, writeLens, newLens, List.map_cons, lensFrom]
    congr 1
    · rw [writeLens_frame _ _ _ _ _ far, mr64_w64_same]
    · exact readback m n (p + 56) _ (k + 1) f hr

theorem newLens_upper (X Y : UInt64 → UInt8) (l : List CpiAccountInfo)
    (h : ∀ i ∈ l, i.infoPtr.toNat + 24 ≤ inputStart.toNat) :
    newLens (fun a => if inputStart.toNat ≤ a.toNat then X a else Y a) l = newLens Y l := by
  apply List.map_congr_left; intro i hi
  apply mr64_congr2; intro k hk
  have h0 := h i hi
  have : ¬ inputStart.toNat ≤ (i.infoPtr + 16 + UInt64.ofNat k).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]
    simp only [inputStart, UInt64.reduceToNat, UInt64.toNat_ofNat'] at h0 ⊢
    omega
  simp only [this, ite_false]

/-- **Every callee that answers from what it is given has the property.** -/
theorem content_sees (F : View → (UInt64 → UInt8) → UInt64 × (UInt64 → UInt8) × (Nat → UInt64)) :
    CpiSeesContents (contentHandler F) := by
  intro m1 m2 ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2; dsimp only; intro hag hv hser hs2
  have hu : upper m1 = upper m2 := funext fun a => by
    unfold upper; split
    · exact hag a ‹_›
    · rfl
  have hs1 : ∀ i ∈ (decodeCpiInvocation m1 ix1 ip1 il1 sp1 sl1).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat :=
    fun i hi => (hser i hi).2.2.2.2.2
  have hlen : il1.toNat = il2.toNat := by
    have := congrArg (fun x => x.2.2.2.1.length) hv
    simpa [cpiView, decodeCpiInvocation, decode_length] using this
  unfold contentHandler
  simp only [hv, hu]
  refine ⟨trivial, fun a ha => by simp only [ha, ite_true], ?_⟩
  rw [newLens_upper _ _ _ hs1, newLens_upper _ _ _ hs2]
  show newLens (writeLens m1 (decodeCpiInfos m1 ip1 il1.toNat) 0 _) (decodeCpiInfos m1 ip1 il1.toNat) =
    newLens (writeLens m2 (decodeCpiInfos m2 ip2 il2.toNat) 0 _) (decodeCpiInfos m2 ip2 il2.toNat)
  rw [readback m1 _ _ _ _ _ hs1, readback m2 _ _ _ _ _ hs2, hlen]

/-! ## A System transfer and an SPL Token transfer, with their programs' checks -/

/-- An account info as a called program sees it (`infoView`): key, lamports, length, data, owner, signer, writable. -/
abbrev InfoV := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Bool × Bool
def InfoV.key (i : InfoV) : UInt64 := i.1
def InfoV.lam (i : InfoV) : UInt64 := i.2.1
def InfoV.len (i : InfoV) : UInt64 := i.2.2.1
def InfoV.data (i : InfoV) : UInt64 := i.2.2.2.1
def InfoV.owner (i : InfoV) : UInt64 := i.2.2.2.2.1

/-- As Agave matches an instruction account: the first account info whose key (read through its pointer) is it. -/
def findInfo (R : UInt64 → UInt8) (infos : List InfoV) (key : List UInt8) : Option InfoV :=
  infos.find? fun i => bytesAt R i.key 32 == key

/-- The caller's own privileges on an account, as the runtime serialized them (the entry's bytes 1 and 2; the key
at byte 8). -/
def callerSigner (R : UInt64 → UInt8) (i : InfoV) : Bool := R (i.key - 7) != 0
def callerWritable (R : UInt64 → UInt8) (i : InfoV) : Bool := R (i.key - 6) != 0

def le64 (l : List UInt8) : UInt64 := l.foldr (fun b acc => (acc <<< 8) ||| b.toUInt64) 0

/-- The System program's `Transfer`: the program id is the System program's (32 zero bytes); the data starts
`2, 0, 0, 0` and holds the amount in bytes 4..11; the payer is asked as signer and writable, the payee as writable,
and the caller holds these privileges; the payer is owned by the System program and carries no data, and holds the
amount; the payee's balance does not overflow. Then the lamports move, payer first. -/
def sysF (v : View) (R : UInt64 → UInt8) : UInt64 × (UInt64 → UInt8) × (Nat → UInt64) :=
  let keep : Nat → UInt64 := fun k => (v.2.2.2.1[k]?.map InfoV.len).getD 0
  let refuse (c : UInt64) : UInt64 × (UInt64 → UInt8) × (Nat → UInt64) := (c, R, keep)
  if v.1 != List.replicate 32 0 then refuse 1 else
  match v.2.2.1, v.2.1 with
  | 2 :: 0 :: 0 :: 0 :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: _, (fk, fw, fs) :: (tk, tw, _) :: _ =>
    if fs != 1 || fw != 1 || tw != 1 then refuse 2 else
    match findInfo R v.2.2.2.1 fk, findInfo R v.2.2.2.1 tk with
    | some f, some t =>
      if !callerSigner R f || !callerWritable R f || !callerWritable R t then refuse 3
      else if bytesAt R f.owner 32 != List.replicate 32 0 then refuse 4
      else if f.len != 0 then refuse 5
      else
        let amt := le64 [a0, a1, a2, a3, a4, a5, a6, a7]
        let fLam := memReadU64 R f.lam
        if fLam < amt then refuse 6 else
        let R1 := M.w64 R f.lam (fLam - amt)
        let tLam := memReadU64 R1 t.lam
        if tLam + amt < tLam then refuse 7 else
        (0, M.w64 R1 t.lam (tLam + amt), keep)
    | _, _ => refuse 8
  | _, _ => refuse 9

def sysHandler := contentHandler sysF

theorem sys_sees : CpiSeesContents sysHandler := content_sees sysF

/-- SPL Token's program id. -/
def tokenKey : List UInt8 := [6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180,
  133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169]

/-- SPL Token's `TransferChecked`: the program id is SPL Token's; the data is `12`, the amount, the decimals; four
instruction accounts (source writable, mint, destination writable, authority signer), whose privileges the caller
holds; the three token accounts are owned by SPL Token, of the right sizes, initialized (not frozen), not native;
source and destination are of the mint passed, the source's owner is the authority, the decimals are the mint's,
the source holds the amount and the destination does not overflow. Then the amount moves between the two
accounts' data (bytes 64..71). -/
def tokF (v : View) (R : UInt64 → UInt8) : UInt64 × (UInt64 → UInt8) × (Nat → UInt64) :=
  let keep : Nat → UInt64 := fun k => (v.2.2.2.1[k]?.map InfoV.len).getD 0
  let refuse (c : UInt64) : UInt64 × (UInt64 → UInt8) × (Nat → UInt64) := (c, R, keep)
  if v.1 != tokenKey then refuse 1 else
  match v.2.2.1, v.2.1 with
  | [12, a0, a1, a2, a3, a4, a5, a6, a7, dec], (sk, sw, _) :: (mk, _, _) :: (dk, dw, _) :: (ak, _, asg) :: _ =>
    if sw != 1 || dw != 1 || asg != 1 then refuse 2 else
    match findInfo R v.2.2.2.1 sk, findInfo R v.2.2.2.1 mk, findInfo R v.2.2.2.1 dk, findInfo R v.2.2.2.1 ak with
    | some s, some mi, some d, some a =>
      if !callerWritable R s || !callerWritable R d || !callerSigner R a then refuse 3
      else if bytesAt R s.owner 32 != tokenKey || bytesAt R d.owner 32 != tokenKey || bytesAt R mi.owner 32 != tokenKey then
        refuse 4
      else if s.len != 165 || d.len != 165 || mi.len != 82 then refuse 5
      else if R (s.data + 108) != 1 || R (d.data + 108) != 1 || R (mi.data + 45) != 1 then refuse 6
      else if R (s.data + 109) != 0 || R (d.data + 109) != 0 then refuse 14
      else if bytesAt R s.data 32 != mk || bytesAt R d.data 32 != mk then refuse 7
      else if bytesAt R (s.data + 32) 32 != ak then refuse 8
      else if R (mi.data + 44) != dec then refuse 9
      else
        let amt := le64 [a0, a1, a2, a3, a4, a5, a6, a7]
        let sAmt := memReadU64 R (s.data + 64)
        if sAmt < amt then refuse 10 else
        let R1 := M.w64 R (s.data + 64) (sAmt - amt)
        let dAmt := memReadU64 R1 (d.data + 64)
        if dAmt + amt < dAmt then refuse 11 else
        (0, M.w64 R1 (d.data + 64) (dAmt + amt), keep)
    | _, _, _, _ => refuse 12
  | _, _ => refuse 13

def tokenHandler := contentHandler tokF

theorem token_sees : CpiSeesContents tokenHandler := content_sees tokF

instance (i : CpiAccountInfo) : Decidable (SerialInfo i) := by unfold SerialInfo; infer_instance

/-! ### The two run on concrete calls, through `sysInvokeSignedC` -/

/-- A System transfer of 7 lamports: the payer's entry at 0x400000008 (signer and writable as given, owned by the
System program, no data), the payee's at 0x400003000 (writable, 1000 lamports); the instruction at 0x1000 (program
id at 0x2000, two metas at 0x1100, data at 0x1200), the account infos at 0x3000. -/
def sysMem (payerSigner payerWritable : UInt8) (payerLam : UInt64) : UInt64 → UInt8 :=
  let p0 : UInt64 := 0x400000008
  let p1 : UInt64 := 0x400003000
  let m : UInt64 → UInt8 := fun _ => 0
  let m := memWriteU64 m 0x400000000 2
  let m := memWriteU8 (memWriteU8 (memWriteU8 (memWriteU8 m p0 0xFF) (p0 + 1) payerSigner) (p0 + 2) payerWritable) (p0 + 8) 0x11
  let m := memWriteU64 m (p0 + 72) payerLam
  let m := memWriteU8 (memWriteU8 (memWriteU8 m p1 0xFF) (p1 + 2) 1) (p1 + 8) 0x22
  let m := memWriteU64 m (p1 + 72) 1000
  let m := memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 m 0x1000 0x2000) 0x1008 0x1100) 0x1010 2)
    0x1018 0x1200) 0x1020 12
  let m := memWriteU8 (memWriteU8 (memWriteU64 m 0x1100 (p0 + 8)) 0x1108 1) 0x1109 1
  let m := memWriteU8 (memWriteU64 m 0x1110 (p1 + 8)) 0x1118 1
  let m := memWriteU8 (memWriteU8 m 0x1200 2) 0x1204 7
  let info (m : UInt64 → UInt8) (p e : UInt64) (sg wr : UInt8) : UInt64 → UInt8 :=
    memWriteU8 (memWriteU8 (memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 m p (e + 8)) (p + 8) (e + 72))
      (p + 16) 0) (p + 24) (e + 88)) (p + 32) (e + 40)) (p + 48) sg) (p + 49) wr
  let m := info m 0x3000 p0 payerSigner payerWritable
  info m 0x3038 p1 0 1

/-- The code and the two balances after the call. -/
def sysRun (sg wr : UInt8) : UInt64 × UInt64 × UInt64 :=
  match sysInvokeSignedC 0x1000 0x3000 2 0 0 { mem := sysMem sg wr 5000, cpiHandler := sysHandler } with
  | .ok rc t => (rc, t.readU64 (0x400000008 + 72), t.readU64 (0x400003000 + 72))
  | _ => (999, 0, 0)

theorem sys_serial : ∀ i ∈ (decodeCpiInvocation (sysMem 1 1 5000) 0x1000 0x3000 2 0 0).infos, SerialInfo i := by
  decide

set_option maxRecDepth 1000000 in
/-- Signed by a writable payer: code 0, the payer 5000 → 4993, the payee 1000 → 1007. -/
theorem sys_moves : sysRun 1 1 = (0, 4993, 1007) := by decide +kernel

set_option maxRecDepth 1000000 in
/-- A payer that neither signed nor is writable: refused, nothing moves. -/
theorem sys_refuses_unsigned : sysRun 0 0 = (3, 5000, 1000) := by decide +kernel

/-- SPL Token's id, as four words at `p`. -/
def wTokenKey (m : UInt64 → UInt8) (p : UInt64) : UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 m p 0x93a165d7e1f6dd06) (p + 8) 0xac79ebce46e1cbd9)
    (p + 16) 0x91375b5fed85b41c) (p + 24) 0xa900ff7e85f58c3a

/-- A `TransferChecked` of 300 (decimals 6): the source token account's entry at 0x400000008 (1000 tokens), the mint
at 0x400003000, the destination at 0x400006000 (50 tokens), the authority at 0x400009000 (signer when `sg` is 1);
the instruction at 0x1000 (SPL Token's id at 0x2000, four metas at 0x1100, data at 0x1200), the infos at 0x3000. -/
def tokenMem (sg : UInt8) : UInt64 → UInt8 :=
  let e0 : UInt64 := 0x400000008
  let e1 : UInt64 := 0x400003000
  let e2 : UInt64 := 0x400006000
  let e3 : UInt64 := 0x400009000
  let m : UInt64 → UInt8 := fun _ => 0
  let m := memWriteU64 m 0x400000000 4
  let m := memWriteU8 (memWriteU8 (memWriteU8 m e0 0xFF) (e0 + 2) 1) (e0 + 8) 1
  let m := memWriteU64 (wTokenKey m (e0 + 40)) (e0 + 80) 165
  let m := memWriteU8 (memWriteU8 m (e0 + 88) 2) (e0 + 88 + 32) 4
  let m := memWriteU8 (memWriteU64 m (e0 + 88 + 64) 1000) (e0 + 88 + 108) 1
  let m := memWriteU8 (memWriteU8 m e1 0xFF) (e1 + 8) 2
  let m := memWriteU64 (wTokenKey m (e1 + 40)) (e1 + 80) 82
  let m := memWriteU8 (memWriteU8 m (e1 + 88 + 44) 6) (e1 + 88 + 45) 1
  let m := memWriteU8 (memWriteU8 (memWriteU8 m e2 0xFF) (e2 + 2) 1) (e2 + 8) 3
  let m := memWriteU64 (wTokenKey m (e2 + 40)) (e2 + 80) 165
  let m := memWriteU8 m (e2 + 88) 2
  let m := memWriteU8 (memWriteU64 m (e2 + 88 + 64) 50) (e2 + 88 + 108) 1
  let m := memWriteU8 (memWriteU8 (memWriteU8 m e3 0xFF) (e3 + 1) sg) (e3 + 8) 4
  let m := wTokenKey m 0x2000
  let m := memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 m 0x1000 0x2000) 0x1008 0x1100) 0x1010 4)
    0x1018 0x1200) 0x1020 10
  let m := memWriteU8 (memWriteU64 m 0x1100 (e0 + 8)) 0x1108 1
  let m := memWriteU64 m 0x1110 (e1 + 8)
  let m := memWriteU8 (memWriteU64 m 0x1120 (e2 + 8)) 0x1128 1
  let m := memWriteU8 (memWriteU64 m 0x1130 (e3 + 8)) 0x1139 1
  let m := memWriteU8 (memWriteU8 (memWriteU8 (memWriteU8 m 0x1200 12) 0x1201 0x2C) 0x1202 0x01) 0x1209 6
  let info (m : UInt64 → UInt8) (p e len : UInt64) (sg wr : UInt8) : UInt64 → UInt8 :=
    memWriteU8 (memWriteU8 (memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 m p (e + 8)) (p + 8) (e + 72))
      (p + 16) len) (p + 24) (e + 88)) (p + 32) (e + 40)) (p + 48) sg) (p + 49) wr
  let m := info m 0x3000 e0 165 0 1
  let m := info m 0x3038 e1 82 0 0
  let m := info m 0x3070 e2 165 0 1
  info m 0x30A8 e3 0 1 0

/-- The code, the two balances and the source's length (in the account and in its info) after the call. -/
def tokenRun (sg : UInt8) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  match sysInvokeSignedC 0x1000 0x3000 4 0 0 { mem := tokenMem sg, cpiHandler := tokenHandler } with
  | .ok rc t => (rc, t.readU64 (0x400000008 + 88 + 64), t.readU64 (0x400006000 + 88 + 64), t.readU64 (0x400000008 + 80),
      t.readU64 0x3010)
  | _ => (999, 0, 0, 0, 0)

set_option maxRecDepth 1000000 in
theorem token_serial : ∀ i ∈ (decodeCpiInvocation (tokenMem 1) 0x1000 0x3000 4 0 0).infos, SerialInfo i := by decide

set_option maxRecDepth 1000000 in
/-- Signed by the source's owner: code 0, the source's balance 1000 → 700, the destination's 50 → 350 (account data
changed), the lengths kept. -/
theorem token_moves : tokenRun 1 = (0, 700, 350, 165, 165) := by decide +kernel

set_option maxRecDepth 1000000 in
/-- Without the authority's signature: refused, nothing moves. -/
theorem token_refused : tokenRun 0 = (3, 1000, 50, 165, 165) := by decide +kernel

/-! ## lean-svm's `defaultCpiHandler` does not have the property -/

/-- One memory, two System `Assign` calls with the same 36 bytes of data: the first's at 0x400000023, inside the one
account's key and owner fields (key at 0x400000008, owner at 0x400000028), the second's at 0x5000, in the stack. -/
def assignMem : UInt64 → UInt8 :=
  let m := memWriteU64 (fun _ => 0) 0x1000 0x2000
  let m := memWriteU64 m 0x1018 0x400000023
  let m := memWriteU64 m 0x1020 36
  let m := memWriteU64 m 0x1100 0x2000
  let m := memWriteU64 m 0x1118 0x5000
  let m := memWriteU64 m 0x1120 36
  let m := memWriteU64 m 0x3000 0x400000008
  let m := memWriteU64 m 0x3008 0x400000048
  let m := memWriteU64 m 0x3018 0x400000058
  let m := memWriteU64 m 0x3020 0x400000028
  let m := memWriteU8 m 0x3031 1
  let m := memWriteU8 m 0x400000023 1
  let m := memWriteU8 m 0x400000027 0xAA
  let m := memWriteU8 m 0x400000028 0xBB
  let m := memWriteU8 m 0x5000 1
  let m := memWriteU8 m 0x5004 0xAA
  memWriteU8 m 0x5005 0xBB

/-- Both `Assign`s succeed and write different owners: the handler copies the owner from the data while writing
the owner field. -/
theorem default_not_sees_overlap : ¬ CpiSeesContents defaultCpiHandler := by
  intro hH
  have hv : cpiView assignMem (decodeCpiInvocation assignMem 0x1000 0x3000 1 0 0) =
      cpiView assignMem (decodeCpiInvocation assignMem 0x1100 0x3000 1 0 0) := by
    unfold cpiView
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · decide
    · decide
    · decide
    · rfl
    · decide
  have h := (hH assignMem assignMem 0x1000 0x3000 1 0 0 0x1100 0x3000 1 0 0 (fun _ _ => rfl) hv (by decide)
    (by decide)).2.1 0x400000029 (by decide)
  have r : (defaultCpiHandler assignMem (decodeCpiInvocation assignMem 0x1000 0x3000 1 0 0)).2 0x400000029 = 0xAA ∧
      (defaultCpiHandler assignMem (decodeCpiInvocation assignMem 0x1100 0x3000 1 0 0)).2 0x400000029 = 0xBB := by
    decide
  rw [r.1, r.2] at h
  exact absurd h (by decide)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
/-- A `TransferChecked` of 50 whose source account's key lies 144 bytes below 2^64 (the infos at 0x3000, the
instruction at 0x1000, SPL Token's id at 0x2000, the data at 0x5000), and `b0` at address 0, where the source's
balance is read after wrapping. -/
def wrapMem (b0 : UInt8) : UInt64 → UInt8 :=
  let m := wTokenKey (fun _ => 0) 0x2000
  let m := memWriteU64 m 0x1000 0x2000
  let m := memWriteU64 m 0x1018 0x5000
  let m := memWriteU64 m 0x1020 10
  let m := memWriteU8 m 0x5000 12
  let m := memWriteU8 m 0x5001 50
  let m := memWriteU64 m 0x3000 0xFFFFFFFFFFFFFF70
  let m := memWriteU64 m 0x3008 0xFFFFFFFFFFFFFFB0
  let m := memWriteU64 m 0x3018 0xFFFFFFFFFFFFFFC0
  let m := memWriteU64 m 0x3020 0xFFFFFFFFFFFFFF90
  let m := memWriteU8 m 0x3031 1
  let m := memWriteU64 m 0x3038 0x400000008
  let m := memWriteU64 m 0x3040 0x400000048
  let m := memWriteU64 m 0x3050 0x400000058
  let m := memWriteU64 m 0x3058 0x400000028
  let m := memWriteU64 m 0x3070 0x400010008
  let m := memWriteU64 m 0x3078 0x400010048
  let m := memWriteU64 m 0x3088 0x400010058
  let m := memWriteU64 m 0x3090 0x400010028
  let m := memWriteU8 m 0x30A1 1
  let m := memWriteU64 m 0x30A8 0x400020008
  let m := memWriteU64 m 0x30B0 0x400020048
  let m := memWriteU64 m 0x30C0 0x400020058
  let m := memWriteU64 m 0x30C8 0x400020028
  memWriteU8 m 0 b0

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
/-- The two memories agree from the input region up, the calls are the same, and one succeeds, the other is
refused: the handler read below the input region. -/
theorem default_not_sees_wrap : ¬ CpiSeesContents defaultCpiHandler := by
  intro hH
  have agree : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → wrapMem 100 a = wrapMem 0 a := by
    intro a ha
    have hne : (a == 0) = false := by
      have : a ≠ 0 := fun h => by subst h; revert ha; decide
      simpa using this
    simp only [wrapMem, memWriteU8, hne]
    rfl
  have hv : cpiView (wrapMem 100) (decodeCpiInvocation (wrapMem 100) 0x1000 0x3000 4 0 0) =
      cpiView (wrapMem 0) (decodeCpiInvocation (wrapMem 0) 0x1000 0x3000 4 0 0) := by
    unfold cpiView
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · decide
    · decide
    · decide
    · decide
    · decide
  have h := (hH (wrapMem 100) (wrapMem 0) 0x1000 0x3000 4 0 0 0x1000 0x3000 4 0 0 agree hv (by decide) (by decide)).1
  have r : (defaultCpiHandler (wrapMem 100) (decodeCpiInvocation (wrapMem 100) 0x1000 0x3000 4 0 0)).1 = 0 ∧
      (defaultCpiHandler (wrapMem 0) (decodeCpiInvocation (wrapMem 0) 0x1000 0x3000 4 0 0)).1 = 1 := by decide
  rw [r.1, r.2] at h
  exact absurd h (by decide)

end Spec
