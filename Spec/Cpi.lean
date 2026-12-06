import Spec.Calls
import Spec.AutoMem
import Spec.Far
import Spec.Layout
import Spec.KeyEq

/-!
# What a called program sees

`sol_invoke_signed_c` gives the CPI handler (`SvmState.cpiHandler`) the whole memory and an invocation made of
raw pointers: to the instruction's program id, account metas and data, to the account infos, to the signer
seeds. A build and its source lay these out at different addresses (each in its own stack buffers), so the two
can agree only for a handler that looks through the pointers rather than at them:

`CpiSeesContents h`: take two memories equal from `inputStart` up (the accounts) and two calls decoded from them
(`decodeCpiInvocation`, as `sol_invoke_signed_c` does) with the same contents (`cpiView`: the program id's 32 bytes;
each meta's key bytes and flags; the data bytes; each account info's fields but its own address; the seeds' bytes),
the account infos of both lying below the input region (in the callers' stacks) and pointing into it as Agave lays
an account out there (`SerialInfo`). Then `h` answers the same code, proposes the same memory from `inputStart` up,
and the same new length for each account info.

Why it is assumed of Agave's runtime: `cpi_common` translates the instruction (program id, metas by the keys they
point to, data bytes) and the signer seeds into owned values, matches the account infos to the caller's accounts by
key, and runs the callee on the accounts' bytes; what comes back is written into the accounts, and each info's
`data_len` field is updated with the account's new length. The bytes an account info points to (its key, lamports,
owner and data) are read through its pointers; `SerialInfo` puts them in the input region, where the two memories
agree. What else the callee's run depends on (its code, the sysvars, the transaction's other accounts) is not in
the caller's memory at all, and is the same for the two runs being compared. Without `SerialInfo` the property
would fail: an info pointing into the stack makes Agave read bytes the two memories need not share. It would fail
too with an info lying in the input region: the new length written into it would be a difference there.

Agave also checks where the call's structures lie, and with these checks it does not have the property as stated:
it refuses a call whose account-info array is misaligned or reaches the input region, whose infos' `data_len`
fields are not writable, or whose instruction, metas or seeds are misaligned (solana-program-runtime 4.4.1,
`cpi.rs`), so the same contents at two places can get two answers. A refusal there is a syscall error that aborts
the whole transaction, as a failing callee and the memory faults outside the model do. So the handler
the theorems assume stands for Agave without these pointer checks: on a run that completes, every call passed
them and was answered as by that handler. That this handler has `CpiSeesContents` is argued from Agave's code, not
proven (Agave has no formal semantics).

One more difference between lean-svm and Agave: lean-svm lets a call's writes reach an account when its info's
`is_writable` byte says so (`cpiAccountWritable`); Agave decides by the instruction account's privilege
(`update_caller_account_info`). The build and the source of a theorem share lean-svm's rule, so the comparison is
unaffected; a claim about which bytes a call may change holds of Agave for programs that pass infos whose writable
byte is the account's privilege.

It is an assumption about the handler, stated in every theorem that uses it. Spec/CpiSees.lean proves it of every
handler that answers from what the called program is given (`content_sees`), of models of a System transfer and of
an SPL Token `TransferChecked` that move lamports and change account data on concrete calls (`sys_moves`,
`token_moves`), and of the handler that refuses every call (`refuse_sees`). It is false of lean-svm's
`defaultCpiHandler` (its model of the System and SPL Token programs), for two reasons proven there
(`default_not_sees_overlap`, `default_not_sees_wrap`): a theorem assuming it says nothing about runs under that
handler.

`invoke_agree`: two calls of `sysInvokeSignedC` on memories agreeing from `inputStart` up, with invocations of
the same contents and account infos in the stack pointing into the input region (`SerialInfo`), return the same
code and leave memories agreeing from `inputStart` up.
-/

namespace Spec
open LeanSVM

/-- `n` bytes from `p`. -/
def bytesAt (mem : UInt64 → UInt8) (p : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => mem (p + i.toUInt64)

/-! What `cpiView` reads, the memory alone (`M.w*`), for `refine_auto`: a read past a write the numbers keep apart
(`Far`) is a read of the memory before it; a read where a word was written, that word; a stack buffer, byte by byte. -/

section far
variable {m : UInt64 → UInt8} {a x : UInt64}
theorem mw8_far {v : UInt8} (h : Far x 1 a 1) : M.w8 m a v x = m x := r8_w8_far (s := { mem := m }) h
theorem r64w8_far {v : UInt8} (h : Far x 8 a 1) : memReadU64 (M.w8 m a v) x = memReadU64 m x :=
  r64_w8_far (s := { mem := m }) h
theorem bytesAt_w8_far {v : UInt8} {n : Nat} (h : Far x n a 1) : bytesAt (M.w8 m a v) x n = bytesAt m x n :=
  List.map_congr_left fun _ hi => mem_w8_ne { mem := m } _ _ _ (by simpa using far_ne h (List.mem_range.mp hi) (j := 0) (by decide))
theorem mw16_far {v : UInt16} (h : Far x 1 a 2) : M.w16 m a v x = m x := r8_w16_far (s := { mem := m }) h
theorem r64w16_far {v : UInt16} (h : Far x 8 a 2) : memReadU64 (M.w16 m a v) x = memReadU64 m x :=
  r64_w16_far (s := { mem := m }) h
theorem bytesAt_w16_far {v : UInt16} {n : Nat} (h : Far x n a 2) : bytesAt (M.w16 m a v) x n = bytesAt m x n :=
  List.map_congr_left fun _ hi => mem_w16_far { mem := m } _ _ _ fun _ hj => far_ne h (List.mem_range.mp hi) hj
theorem mw32_far {v : UInt32} (h : Far x 1 a 4) : M.w32 m a v x = m x := r8_w32_far (s := { mem := m }) h
theorem r64w32_far {v : UInt32} (h : Far x 8 a 4) : memReadU64 (M.w32 m a v) x = memReadU64 m x :=
  r64_w32_far (s := { mem := m }) h
theorem bytesAt_w32_far {v : UInt32} {n : Nat} (h : Far x n a 4) : bytesAt (M.w32 m a v) x n = bytesAt m x n :=
  List.map_congr_left fun _ hi => mem_w32_far { mem := m } _ _ _ fun _ hj => far_ne h (List.mem_range.mp hi) hj
theorem mw64_far {v : UInt64} (h : Far x 1 a 8) : M.w64 m a v x = m x := r8_w64_far (s := { mem := m }) h
theorem r64w64_far {v : UInt64} (h : Far x 8 a 8) : memReadU64 (M.w64 m a v) x = memReadU64 m x :=
  r64_w64_far (s := { mem := m }) h
theorem bytesAt_w64_far {v : UInt64} {n : Nat} (h : Far x n a 8) : bytesAt (M.w64 m a v) x n = bytesAt m x n :=
  List.map_congr_left fun _ hi => mem_w64_far { mem := m } _ _ _ fun _ hj => far_ne h (List.mem_range.mp hi) hj
/-- A read at `c + k` in the input region (`c` with room past it) is far from a write below it. -/
theorem far_input {c k a : UInt64} {n m : Nat} (h1 : 17179869184 ≤ c.toNat) (h2 : c.toNat + 16777216 < 18446744073709551616)
    (hk : k.toNat + n ≤ 16777216) (ha : a.toNat + m ≤ 17179869184) : Far (c + k) n a m := by
  unfold Far; rw [UInt64.toNat_add]; have := a.toNat_lt; omega
theorem far_input' {c k a : UInt64} {n m : Nat} (h1 : 17179869184 ≤ c.toNat)
    (h2 : c.toNat + 16777216 < 18446744073709551616) (hk : k.toNat + n ≤ 16777216) (ha : a.toNat + m ≤ 17179869184) :
    Far (k + c) n a m := UInt64.add_comm c k ▸ far_input h1 h2 hk ha
/-- Two numerals far apart. -/
theorem far_lit {x a n m : Nat} (hx : x < 2 ^ 64) (ha : a < 2 ^ 64)
    (h : (x + n ≤ a ∨ a + m ≤ x) ∧ x + n ≤ 2 ^ 64 ∧ a + m ≤ 2 ^ 64) :
    Far (OfNat.ofNat x) n (OfNat.ofNat a) m := by
  unfold Far
  have e1 : (OfNat.ofNat x : UInt64).toNat = x := by show (UInt64.ofNat x).toNat = x; simp [Nat.mod_eq_of_lt hx]
  have e2 : (OfNat.ofNat a : UInt64).toNat = a := by show (UInt64.ofNat a).toNat = a; simp [Nat.mod_eq_of_lt ha]
  rw [e1, e2]; exact h
theorem far_input0 {c a : UInt64} {n m : Nat} (h1 : 17179869184 ≤ c.toNat) (h2 : c.toNat + 16777216 < 18446744073709551616)
    (hn : n ≤ 16777216) (ha : a.toNat + m ≤ 17179869184) : Far c n a m := by
  unfold Far; have := a.toNat_lt; omega
theorem mr64_w64_same {v : UInt64} : memReadU64 (M.w64 m a v) a = v := r64_w64_same m a v
theorem w8_at {v : UInt8} : M.w8 m a v x = if x == a then v else m x := rfl
theorem w16_at {v : UInt16} : M.w16 m a v x = M.w8 (M.w8 m a v.toUInt8) (a + 1) (v >>> 8).toUInt8 x := rfl
theorem w32_at {v : UInt32} : M.w32 m a v x = M.w16 (M.w16 m a v.toUInt16) (a + 2) (v >>> 16).toUInt16 x := rfl
theorem w64_at {v : UInt64} : M.w64 m a v x = M.w32 (M.w32 m a v.toUInt32) (a + 4) (v >>> 32).toUInt32 x := rfl
theorem bytesAt_zero : bytesAt m x 0 = [] := rfl
theorem toU64_lit (n : Nat) : n.toUInt64 = UInt64.ofNat n := rfl
theorem rd64_mem (s : SvmState) (p : UInt64) : s.readU64 p = memReadU64 s.mem p := rfl
theorem rd8_mem (s : SvmState) (p : UInt64) : s.readU8 p = s.mem p := rfl
theorem bytesAt_succ (m : UInt64 → UInt8) (x : UInt64) (n : Nat) :
    bytesAt m x (n + 1) = m x :: bytesAt m (x + 1) n := by
  unfold bytesAt; rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left; intro i _; simp only [Function.comp]
    congr 1; rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp; simp; omega
theorem bytesAt_w8_succ {v : UInt8} {n : Nat} :
    bytesAt (M.w8 m a v) x (n + 1) = M.w8 m a v x :: bytesAt (M.w8 m a v) (x + 1) n := bytesAt_succ _ _ _
theorem bytesAt_w16_succ {v : UInt16} {n : Nat} :
    bytesAt (M.w16 m a v) x (n + 1) = M.w16 m a v x :: bytesAt (M.w16 m a v) (x + 1) n := bytesAt_succ _ _ _
theorem bytesAt_w32_succ {v : UInt32} {n : Nat} :
    bytesAt (M.w32 m a v) x (n + 1) = M.w32 m a v x :: bytesAt (M.w32 m a v) (x + 1) n := bytesAt_succ _ _ _
theorem bytesAt_w64_succ {v : UInt64} {n : Nat} :
    bytesAt (M.w64 m a v) x (n + 1) = M.w64 m a v x :: bytesAt (M.w64 m a v) (x + 1) n := bytesAt_succ _ _ _
end far

/-- Each 16-byte `SolAccountMeta`: its key's bytes, writable and signer flags. -/
def metaView (mem : UInt64 → UInt8) (metasPtr metasLen : UInt64) : List (List UInt8 × UInt8 × UInt8) :=
  (List.range metasLen.toNat).map fun i =>
    let m := metasPtr + 16 * i.toUInt64
    (bytesAt mem (memReadU64 mem m) 32, mem (m + 8), mem (m + 9))

/-- Each signer's seeds (`SolSignerSeedsC` array of `SolSignerSeedC` arrays): their bytes. -/
def seedView (mem : UInt64 → UInt8) (seedsPtr seedsLen : UInt64) : List (List (List UInt8)) :=
  (List.range seedsLen.toNat).map fun i =>
    let ss := seedsPtr + 16 * i.toUInt64
    (List.range (memReadU64 mem (ss + 8)).toNat).map fun j =>
      let sd := memReadU64 mem ss + 16 * j.toUInt64
      bytesAt mem (memReadU64 mem sd) (memReadU64 mem (sd + 8)).toNat

/-- An account info, but for its own address. -/
def infoView (i : CpiAccountInfo) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Bool × Bool :=
  (i.keyPtr, i.lamportsPtr, i.dataLen, i.dataPtr, i.ownerPtr, i.isSigner, i.isWritable)

/-- What a called program sees of an invocation. -/
def cpiView (mem : UInt64 → UInt8) (inv : CpiInvocation) :=
  (bytesAt mem inv.progKeyPtr 32, metaView mem inv.metasPtr inv.metasLen, bytesAt mem inv.dataPtr inv.dataLen.toNat,
    inv.infos.map infoView, seedView mem inv.seedsPtr inv.seedsLen)

/-- The new lengths a proposal gives the account infos (read from each info's `data_len` field). -/
def newLens (p : UInt64 → UInt8) (infos : List CpiAccountInfo) : List UInt64 :=
  infos.map fun i => memReadU64 p (i.infoPtr + 16)

/-- An account info pointing where Agave serializes an account at `a` in the input region: key at `a + 8`, owner
at `a + 40`, lamports at `a + 72` (the data length word follows at `a + 80`), data at `a + 88`, with no wrap past
2^64; the info itself lies below the input region (in the caller's stack). Every info the AMM passes is of this
form: it builds each from an account's address found by walking the input. -/
def SerialInfo (i : CpiAccountInfo) : Prop :=
  i.ownerPtr = i.keyPtr + 32 ∧ i.lamportsPtr = i.keyPtr + 64 ∧ i.dataPtr = i.keyPtr + 80 ∧
    inputStart.toNat ≤ i.keyPtr.toNat ∧ i.keyPtr.toNat + 128 < 2 ^ 64 ∧ i.infoPtr.toNat + 24 ≤ inputStart.toNat

/-- Account info `i`'s data length word (8 bytes past its lamports) holds the length the info gives, and no account
info of a different account may write any of its bytes: Agave writes it only as `i`'s account's new length. -/
def OwnLenWord (m p : UInt64 → UInt8) (infos : List CpiAccountInfo) (i : CpiAccountInfo) : Prop :=
  memReadU64 m (i.lamportsPtr + 8) = i.dataLen ∧
    ∀ j ∈ infos, j.lamportsPtr ≠ i.lamportsPtr → ∀ k : UInt64, k < 8 →
      cpiAccountWritable p j (i.lamportsPtr + 8 + k) = false

/-- The handler sees only what a called program sees: on memories agreeing from `inputStart` up and two calls
decoded from them with the same `cpiView`, the first's infos `SerialInfo` and the second's below the input region
(they point where the first's do, by `cpiView`): the same code, the same proposal from `inputStart` up, and the
same new lengths. Assumed of the runtime (Agave without its pointer checks), argued, not proven (see the module
doc); Spec/CpiSees.lean proves which handlers have it. -/
def CpiSeesContents (h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : Prop :=
  ∀ (m1 m2 : UInt64 → UInt8) (ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2 : UInt64),
    let inv1 := decodeCpiInvocation m1 ix1 ip1 il1 sp1 sl1
    let inv2 := decodeCpiInvocation m2 ix2 ip2 il2 sp2 sl2
    (∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1 a = m2 a) → cpiView m1 inv1 = cpiView m2 inv2 →
    (∀ i ∈ inv1.infos, SerialInfo i) → (∀ i ∈ inv2.infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat) →
    (h m1 inv1).1 = (h m2 inv2).1 ∧ (∀ a : UInt64, inputStart.toNat ≤ a.toNat → (h m1 inv1).2 a = (h m2 inv2).2 a) ∧
    newLens (h m1 inv1).2 inv1.infos = newLens (h m2 inv2).2 inv2.infos

theorem accountWritable_eq {p1 p2 : UInt64 → UInt8} {i1 i2 : CpiAccountInfo} {a : UInt64}
    (hv : infoView i1 = infoView i2) (hl : memReadU64 p1 (i1.infoPtr + 16) = memReadU64 p2 (i2.infoPtr + 16))
    (ha : inputStart.toNat ≤ a.toNat) (h1 : i1.infoPtr.toNat + 24 ≤ inputStart.toNat)
    (h2 : i2.infoPtr.toNat + 24 ≤ inputStart.toNat) :
    cpiAccountWritable p1 i1 a = cpiAccountWritable p2 i2 a := by
  simp only [infoView, Prod.mk.injEq] at hv
  obtain ⟨-, el, ed, edp, eo, -, ew⟩ := hv
  have off : ∀ (q : UInt64), q.toNat + 24 ≤ inputStart.toNat → ¬ (a - (q + 16) < 8) := by
    intro q hq hlt
    have := UInt64.lt_iff_toNat_lt.mp hlt
    rw [UInt64.toNat_sub_of_le] at this
    · rw [UInt64.toNat_add] at this; simp at this; omega
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_add]; simp; omega
  unfold cpiAccountWritable
  simp only [el, ed, edp, eo, ew, hl, off _ h1, off _ h2, decide_false, Bool.or_false]

theorem addrWritable_eq {p1 p2 : UInt64 → UInt8} {a : UInt64} (ha : inputStart.toNat ≤ a.toNat) :
    ∀ (is1 is2 : List CpiAccountInfo), is1.map infoView = is2.map infoView → newLens p1 is1 = newLens p2 is2 →
    (∀ i ∈ is1, i.infoPtr.toNat + 24 ≤ inputStart.toNat) → (∀ i ∈ is2, i.infoPtr.toNat + 24 ≤ inputStart.toNat) →
    cpiAddrWritable p1 is1 a = cpiAddrWritable p2 is2 a
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hv, _, _, _ => by simp at hv
  | _ :: _, [], hv, _, _, _ => by simp at hv
  | i1 :: r1, i2 :: r2, hv, hl, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq, newLens] at hv hl
    unfold cpiAddrWritable
    simp only [List.any_cons]
    rw [accountWritable_eq hv.1 hl.1 ha (h1 i1 (by simp)) (h2 i2 (by simp))]
    congr 1
    exact addrWritable_eq ha r1 r2 hv.2 hl.2 (fun i hi => h1 i (by simp [hi])) (fun i hi => h2 i (by simp [hi]))

/-- Two invocations with the same contents, on memories agreeing from `inputStart` up: the same code, and
memories still agreeing from `inputStart` up (nothing else of the states changes). -/
theorem invoke_agree {s1 s2 : SvmState} {ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2 : UInt64}
    (hH : CpiSeesContents s1.cpiHandler) (hh : s1.cpiHandler = s2.cpiHandler) (hag : AgreeFrom inputStart s1 s2)
    (hpre : (ix1 == 0 || (il1 != 0 && ip1 == 0) || il1 > 255) = (ix2 == 0 || (il2 != 0 && ip2 == 0) || il2 > 255))
    (hv : cpiView s1.mem (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1) =
      cpiView s2.mem (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2))
    (hser : ∀ i ∈ (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos, SerialInfo i)
    (hs1 : ∀ i ∈ (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat)
    (hs2 : ∀ i ∈ (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat) :
    ∃ rc t1 t2, sysInvokeSignedC ix1 ip1 il1 sp1 sl1 s1 = .ok rc t1 ∧ sysInvokeSignedC ix2 ip2 il2 sp2 sl2 s2 = .ok rc t2 ∧
      AgreeFrom inputStart t1 t2 ∧ { s1 with mem := t1.mem } = t1 ∧ { s2 with mem := t2.mem } = t2 := by
  unfold sysInvokeSignedC
  rw [hpre]
  split
  · exact ⟨1, s1, s2, rfl, rfl, hag, rfl, rfl⟩
  · obtain ⟨hrc, hmem, hlen⟩ := hH s1.mem s2.mem ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2 hag hv hser hs2
    have hv4 := congrArg (fun x => x.2.2.2.1) hv
    have key : ∀ r1 r2 : UInt64 × (UInt64 → UInt8), r1.1 = r2.1 →
        (∀ a : UInt64, inputStart.toNat ≤ a.toNat → r1.2 a = r2.2 a) →
        newLens r1.2 (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos =
          newLens r2.2 (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos →
        ∃ rc t1 t2,
          (if (r1.1 != 0) = true then SvmStep.ok r1.1 s1 else SvmStep.ok 0 { s1 with mem := (fun a =>
            if (cpiAddrWritable r1.2 (decodeCpiInvocation s1.mem ix1 ip1 il1 sp1 sl1).infos a = true) then r1.2 a
            else s1.mem a) }) = .ok rc t1 ∧
          (if (r2.1 != 0) = true then SvmStep.ok r2.1 s2 else SvmStep.ok 0 { s2 with mem := (fun a =>
            if (cpiAddrWritable r2.2 (decodeCpiInvocation s2.mem ix2 ip2 il2 sp2 sl2).infos a = true) then r2.2 a
            else s2.mem a) }) = .ok rc t2 ∧
          AgreeFrom inputStart t1 t2 ∧ { s1 with mem := t1.mem } = t1 ∧ { s2 with mem := t2.mem } = t2 := by
      rintro ⟨rc1, p1⟩ ⟨rc2, p2⟩ hrc hmem hlen
      simp only at hrc hmem hlen ⊢
      subst hrc
      split
      · exact ⟨_, s1, s2, rfl, rfl, hag, rfl, rfl⟩
      · refine ⟨0, _, _, rfl, rfl, ?_, rfl, rfl⟩
        intro a ha
        simp only
        rw [addrWritable_eq ha _ _ hv4 hlen hs1 hs2]
        split
        · exact hmem a ha
        · exact hag a ha
    exact key _ _ (hrc.trans (by rw [hh])) (fun a ha => (hmem a ha).trans (by rw [hh])) (hlen.trans (by rw [hh]))

/-! ## A call of another program in a build and in its source, for `refine_auto` -/

/-- The account after one in the input region reads only the input region. -/
theorem nextAcc_agree {m s : SvmState} {x : UInt64} (hag : Agree m.mem s.mem) (hx : InRegion x) :
    nextAcc m x = nextAcc s x := by
  obtain ⟨h1, h2⟩ := hx
  have hb : ∀ k : Nat, k < 88 → m.mem (x + UInt64.ofNat k) = s.mem (x + UInt64.ofNat k) := fun k hk =>
    hag _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]; simp; omega)
  have h8 : m.readU8 x = s.readU8 x := by have := hb 0 (by omega); simp at this; exact this
  have h80 : m.readU64 (x + 80) = s.readU64 (x + 80) := Kit.readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    have e := hb (80 + k.toNat) (by omega)
    rwa [show x + UInt64.ofNat (80 + k.toNat) = x + 80 + k by
      rw [UInt64.add_assoc]; congr 1] at e
  unfold nextAcc; rw [h8, h80]

/-- lean-svm's account walk on a memory agreeing with a laid-out input from the input region up (the build's, past
stores of its stack): the same walk. -/
theorem skipV_agree {m s : SvmState} (hP : InputLaidOut s) (hag : Agree m.mem s.mem) :
    ∀ (n j : Nat) (c : UInt64), skipV s 0x400000008 j = c → j + n ≤ (s.readU64 0x400000000).toNat →
      skipV m c n = skipV s c n
  | 0, _, _, _, _ => rfl
  | n + 1, j, c, hc, hn => by
    have hr := (hP.2 j (by omega)).1
    rw [hc] at hr
    show skipV m (nextAcc m c) n = skipV s (nextAcc s c) n
    rw [nextAcc_agree hag hr]
    exact skipV_agree hP hag n (j + 1) _ (by rw [skipV_succ', hc]) (by omega)


/-- A key comparison reads 32 bytes at each key: past stores the numbers keep apart, the memory before them. -/
theorem keyEqB_congr {s t : SvmState} {p q : UInt64} (hp : ∀ i < 32, t.mem (p + UInt64.ofNat i) = s.mem (p + UInt64.ofNat i))
    (hq : ∀ i < 32, t.mem (q + UInt64.ofNat i) = s.mem (q + UInt64.ofNat i)) : keyEqB t p q = keyEqB s p q := by
  have r : ∀ x : UInt64, (∀ i < 32, t.mem (x + UInt64.ofNat i) = s.mem (x + UInt64.ofNat i)) → ∀ o : Nat, o + 8 ≤ 32 →
      t.readU64 (x + UInt64.ofNat o) = s.readU64 (x + UInt64.ofNat o) := fun x hx o ho =>
    read64_congr fun i hi => by
      have := hx (o + i) (by omega)
      rwa [UInt64.ofNat_add, ← UInt64.add_assoc] at this
  have r0 : ∀ x, (∀ i < 32, t.mem (x + UInt64.ofNat i) = s.mem (x + UInt64.ofNat i)) → t.readU64 x = s.readU64 x :=
    fun x hx => by simpa using r x hx 0 (by decide)
  unfold keyEqB
  rw [r0 p hp, r0 q hq, show p + 8 = p + UInt64.ofNat 8 from rfl, show q + 8 = q + UInt64.ofNat 8 from rfl,
    show p + 16 = p + UInt64.ofNat 16 from rfl, show q + 16 = q + UInt64.ofNat 16 from rfl,
    show p + 24 = p + UInt64.ofNat 24 from rfl, show q + 24 = q + UInt64.ofNat 24 from rfl,
    r p hp 8 (by decide), r q hq 8 (by decide), r p hp 16 (by decide), r q hq 16 (by decide),
    r p hp 24 (by decide), r q hq 24 (by decide)]
theorem keyEqB_w8 {s : SvmState} {a p q : UInt64} {v : UInt8} (hp : Far p 32 a 1) (hq : Far q 32 a 1) :
    keyEqB (s.writeU8 a v) p q = keyEqB s p q :=
  keyEqB_congr (fun _ hi => mem_w8_ne _ _ _ _ (by simpa using far_ne hp hi (j := 0) (by decide))) (fun _ hi => mem_w8_ne _ _ _ _ (by simpa using far_ne hq hi (j := 0) (by decide)))
theorem keyEqB_w16 {s : SvmState} {a p q : UInt64} {v : UInt16} (hp : Far p 32 a 2) (hq : Far q 32 a 2) :
    keyEqB (s.writeU16 a v) p q = keyEqB s p q :=
  keyEqB_congr (fun _ hi => mem_w16_far _ _ _ _ fun _ hj => far_ne hp hi hj) (fun _ hi => mem_w16_far _ _ _ _ fun _ hj => far_ne hq hi hj)
theorem keyEqB_w32 {s : SvmState} {a p q : UInt64} {v : UInt32} (hp : Far p 32 a 4) (hq : Far q 32 a 4) :
    keyEqB (s.writeU32 a v) p q = keyEqB s p q :=
  keyEqB_congr (fun _ hi => mem_w32_far _ _ _ _ fun _ hj => far_ne hp hi hj) (fun _ hi => mem_w32_far _ _ _ _ fun _ hj => far_ne hq hi hj)
theorem keyEqB_w64 {s : SvmState} {a p q : UInt64} {v : UInt64} (hp : Far p 32 a 8) (hq : Far q 32 a 8) :
    keyEqB (s.writeU64 a v) p q = keyEqB s p q :=
  keyEqB_congr (fun _ hi => mem_w64_far _ _ _ _ fun _ hj => far_ne hp hi hj) (fun _ hi => mem_w64_far _ _ _ _ fun _ hj => far_ne hq hi hj)

/-! After the calls, the source's memory `M'` agrees with the build's `M` from the input region up (`hA`): its reads
there are the build's (`Far x n 0 17179869184`: the bytes read lie in the input region). -/

theorem agree_at {m n : UInt64 → UInt8} {x : UInt64} {k : Nat} (hA : Agree m n) (h : Far x k 0 17179869184) :
    ∀ i < k, m (x + UInt64.ofNat i) = n (x + UInt64.ofNat i) := fun i hi => hA _ (by
  obtain ⟨h1 | h1, h2, -⟩ := h <;> simp at h1
  all_goals (rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]; simp; omega))
theorem agree_byte {m n : UInt64 → UInt8} {x : UInt64} (hA : Agree m n) (h : Far x 1 0 17179869184) : m x = n x := by
  simpa using agree_at hA h 0 (by decide)
theorem agree_r64 {m n : UInt64 → UInt8} {x : UInt64} (hA : Agree m n) (h : Far x 8 0 17179869184) :
    M.r64 m x = M.r64 n x := read64_congr (s := { mem := n }) (s' := { mem := m }) (agree_at hA h)
theorem agree_mr64 {m n : UInt64 → UInt8} {x : UInt64} (hA : Agree m n) (h : Far x 8 0 17179869184) :
    memReadU64 m x = memReadU64 n x := agree_r64 hA h
theorem agree_bytesAt {m n : UInt64 → UInt8} {x : UInt64} {k : Nat} (hA : Agree m n) (h : Far x k 0 17179869184) :
    bytesAt m x k = bytesAt n x k :=
  List.map_congr_left fun i hi => agree_at hA h i (List.mem_range.mp hi)

/-- The build calls `sol_invoke_signed_c` at `pc`. -/
def InvokeAt (is : Array Insn) (pc : Nat) : Prop := is.getD pc .bad = .syscall 0xa22b9c85

theorem invoke_ok (ix ip il sp sl : UInt64) (s : SvmState) :
    ∃ rc M, sysInvokeSignedC ix ip il sp sl s = .ok rc { s with mem := M } := by
  unfold sysInvokeSignedC
  split
  · exact ⟨1, s.mem, rfl⟩
  · dsimp only
    split
    · exact ⟨_, s.mem, rfl⟩
    · exact ⟨_, _, rfl⟩

/-- The build's call as one step: its code `rc` and memory `M` kept as variables, with the call they came from. -/
theorem invoke_step {is : Array Insn} {pc : Nat} (hi : InvokeAt is pc) {reg : Nat → UInt64} {fr : List Frame}
    {env : SvmState} {o : Out} (h : Halts is ⟨reg, pc, fr, env⟩ o) :
    ∃ rc M, sysInvokeSignedC (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) env = .ok rc { env with mem := M } ∧
      Halts is ⟨set reg 0 rc, pc + 1, fr, { env with mem := M }⟩ o := by
  obtain ⟨rc, M, hI⟩ := invoke_ok (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) env
  refine ⟨rc, M, hI, ?_⟩
  rw [halts_iff] at h
  unfold InvokeAt at hi
  simpa [step, hi, syscall, hI] using h

/-- The source's call answered as the build's was (`hI`): under `CpiSeesContents`, on memories agreeing from the
input region up, with invocations of the same contents whose account infos are `SerialInfo`, the same code and a
memory `M'` that agrees with the build's `M` from the input region up. -/
theorem src_invoke {sv e : SvmState} {M : UInt64 → UInt8} {rc ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2 : UInt64}
    (hI : sysInvokeSignedC ix2 ip2 il2 sp2 sl2 e = .ok rc { e with mem := M })
    (hH : CpiSeesContents sv.cpiHandler) (hh : sv.cpiHandler = e.cpiHandler) (hag : Agree sv.mem e.mem)
    (hpre : (ix1 == 0 || (il1 != 0 && ip1 == 0) || il1 > 255) = (ix2 == 0 || (il2 != 0 && ip2 == 0) || il2 > 255))
    (hv : cpiView sv.mem (decodeCpiInvocation sv.mem ix1 ip1 il1 sp1 sl1) =
      cpiView e.mem (decodeCpiInvocation e.mem ix2 ip2 il2 sp2 sl2))
    (hser : ∀ i ∈ (decodeCpiInvocation sv.mem ix1 ip1 il1 sp1 sl1).infos, SerialInfo i)
    (hs2 : ∀ i ∈ (decodeCpiInvocation e.mem ix2 ip2 il2 sp2 sl2).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat) :
    ∃ M', sysInvokeSignedC ix1 ip1 il1 sp1 sl1 sv = .ok rc { sv with mem := M' } ∧ Agree M' M := by
  obtain ⟨rc', t1, t2, h1, h2, hA, e1, -⟩ := invoke_agree (s1 := sv) (s2 := e) hH hh (fun x hx => hag x hx) hpre hv hser
    (fun i hi => (hser i hi).2.2.2.2.2) hs2
  rw [hI] at h2
  cases h2
  refine ⟨t1.mem, by rw [h1, e1], fun x hx => hA x hx⟩

end Spec
