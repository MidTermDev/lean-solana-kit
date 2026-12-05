import Spec.Cpi

/-!
# Handlers that see only what a called program sees

`CpiSeesContents` (Spec/Cpi.lean) is assumed of the runtime by every theorem about a build that calls another
program. Two handlers that have it, so the assumption is not empty and admits a call that changes accounts:

* `refuse_sees`: the handler that refuses every call and hands the memory back.
* `pay_sees`: `payHandler`, which moves lamports from the first account to the second as the System program's
  Transfer does (the amount read from the instruction data, refused if the payer has too little).

Not proven here: that lean-svm's `defaultCpiHandler` has it.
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

/-- A handler that moves lamports as the System program's Transfer does: from the first info's account to the
second's, the amount in the data's bytes 4..11; refused if the first has too little. -/
def payHandler (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  match inv.infos with
  | src :: dst :: _ =>
    if inv.dataLen < 12 then (1, m)
    else if memReadU64 m src.lamportsPtr < memReadU64 m (inv.dataPtr + 4) then (1, m)
    else
      (0, M.w64 (M.w64 m src.lamportsPtr (memReadU64 m src.lamportsPtr - memReadU64 m (inv.dataPtr + 4))) dst.lamportsPtr
        (memReadU64 (M.w64 m src.lamportsPtr (memReadU64 m src.lamportsPtr - memReadU64 m (inv.dataPtr + 4))) dst.lamportsPtr +
          memReadU64 m (inv.dataPtr + 4)))
  | _ => (1, m)

theorem bytesAt_get {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64} {n : Nat} (h : bytesAt m1 p1 n = bytesAt m2 p2 n)
    (i : Nat) (hi : i < n) : m1 (p1 + UInt64.ofNat i) = m2 (p2 + UInt64.ofNat i) := by
  have := congrArg (fun l => l[i]?) h
  simpa [bytesAt, hi] using this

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

/-- A handler that moves lamports has the property. -/
theorem pay_sees : CpiSeesContents payHandler := by
  intro m1 m2 ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2; dsimp only; intro hag hv hser hs2
  have L1 := decode_lens m1 il1.toNat ip1
  have L2 := decode_lens m2 il2.toNat ip2
  change newLens m1 (decodeCpiInvocation m1 ix1 ip1 il1 sp1 sl1).infos = _ at L1
  change newLens m2 (decodeCpiInvocation m2 ix2 ip2 il2 sp2 sl2).infos = _ at L2
  change _ = (decodeCpiInvocation m1 ix1 ip1 il1 sp1 sl1).infos.map (·.dataLen) at L1
  change _ = (decodeCpiInvocation m2 ix2 ip2 il2 sp2 sl2).infos.map (·.dataLen) at L2
  generalize decodeCpiInvocation m1 ix1 ip1 il1 sp1 sl1 = I1 at *
  generalize decodeCpiInvocation m2 ix2 ip2 il2 sp2 sl2 = I2 at *
  have hA : Agree m1 m2 := fun x hx => hag x (by have := UInt64.le_iff_toNat_le.mp hx; simpa [inputStart] using this)
  have hinfo : I1.infos.map infoView = I2.infos.map infoView := congrArg (fun x => x.2.2.2.1) hv
  have hdata : bytesAt m1 I1.dataPtr I1.dataLen.toNat = bytesAt m2 I2.dataPtr I2.dataLen.toNat :=
    congrArg (fun x => x.2.2.1) hv
  have hdl : I1.dataLen = I2.dataLen := by
    have := congrArg List.length hdata; simp [bytesAt] at this; exact UInt64.toNat_inj.mp this
  have hlens : I1.infos.map (·.dataLen) = I2.infos.map (·.dataLen) := by
    have := congrArg (List.map (fun v => v.2.2.1)) hinfo
    simp only [List.map_map] at this; exact this
  have refuse : ((1 : UInt64), m1).1 = ((1 : UInt64), m2).1 ∧
      (∀ a : UInt64, inputStart.toNat ≤ a.toNat → ((1 : UInt64), m1).2 a = ((1 : UInt64), m2).2 a) ∧
      newLens ((1 : UInt64), m1).2 I1.infos = newLens ((1 : UInt64), m2).2 I2.infos := ⟨rfl, hag, by rw [L1, L2, hlens]⟩
  rcases e1 : I1.infos with _ | ⟨s1, _ | ⟨d1, r1⟩⟩ <;> rcases e2 : I2.infos with _ | ⟨s2, _ | ⟨d2, r2⟩⟩ <;>
    rw [e1, e2] at hinfo <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at hinfo <;>
    (rw [e1] at L1 hser; rw [e2] at L2 hs2; rw [e1, e2] at hlens refuse)
  · have p1 : payHandler m1 I1 = (1, m1) := by simp only [payHandler, e1]
    have p2 : payHandler m2 I2 = (1, m2) := by simp only [payHandler, e2]
    rw [p1, p2]; exact refuse
  · have p1 : payHandler m1 I1 = (1, m1) := by simp only [payHandler, e1]
    have p2 : payHandler m2 I2 = (1, m2) := by simp only [payHandler, e2]
    rw [p1, p2]; exact refuse
  · obtain ⟨hs, hd, -⟩ := hinfo
    simp only [infoView, Prod.mk.injEq] at hs hd
    obtain ⟨-, hsl, -⟩ := hs
    obtain ⟨-, hdl', -⟩ := hd
    -- the lamports of the two accounts lie in the input region
    have reg : ∀ k : CpiAccountInfo, SerialInfo k → Far k.lamportsPtr 8 0 17179869184 := by
      rintro k ⟨-, e, -, h1, h2, -⟩
      refine ⟨Or.inr ?_, ?_, by decide⟩ <;> rw [e, UInt64.toNat_add] <;> simp only [inputStart, UInt64.reduceToNat] at * <;> omega
    have rs := reg s1 (hser s1 (by simp))
    have rd := reg d1 (hser d1 (by simp))
    by_cases hlt : I1.dataLen < 12
    · have p1 : payHandler m1 I1 = (1, m1) := by simp only [payHandler, e1, hlt, ite_true]
      have p2 : payHandler m2 I2 = (1, m2) := by simp only [payHandler, e2, ← hdl, hlt, ite_true]
      rw [p1, p2]; exact refuse
    · have h12 : 12 ≤ I1.dataLen.toNat := by
        have := UInt64.not_lt.mp hlt; exact UInt64.le_iff_toNat_le.mp this
      have hdata' := hdata
      rw [← hdl] at hdata'
      have hamt : memReadU64 m1 (I1.dataPtr + 4) = memReadU64 m2 (I2.dataPtr + 4) := mr64_congr2 fun k hk => by
        have := bytesAt_get hdata' (4 + k) (by omega)
        rwa [UInt64.ofNat_add, ← UInt64.add_assoc, ← UInt64.add_assoc] at this
      have hsrc : memReadU64 m1 s1.lamportsPtr = memReadU64 m2 s1.lamportsPtr := agree_mr64 hA rs
      by_cases hl : memReadU64 m1 s1.lamportsPtr < memReadU64 m1 (I1.dataPtr + 4)
      · have p1 : payHandler m1 I1 = (1, m1) := by simp only [payHandler, e1, hlt, hl, ite_true, ite_false]
        have p2 : payHandler m2 I2 = (1, m2) := by
          simp only [payHandler, e2, ← hdl, ← hamt, ← hsl, ← hsrc, hlt, hl, ite_true, ite_false]
        rw [p1, p2]; exact refuse
      · have hA1 : Agree (M.w64 m1 s1.lamportsPtr (memReadU64 m1 s1.lamportsPtr - memReadU64 m1 (I1.dataPtr + 4)))
            (M.w64 m2 s1.lamportsPtr (memReadU64 m1 s1.lamportsPtr - memReadU64 m1 (I1.dataPtr + 4))) := agree_w64 rfl rfl hA
        have hdst := agree_mr64 hA1 rd
        have p1 : payHandler m1 I1 = (0, M.w64 (M.w64 m1 s1.lamportsPtr (memReadU64 m1 s1.lamportsPtr - memReadU64 m1 (I1.dataPtr + 4))) d1.lamportsPtr
            (memReadU64 (M.w64 m1 s1.lamportsPtr (memReadU64 m1 s1.lamportsPtr - memReadU64 m1 (I1.dataPtr + 4))) d1.lamportsPtr +
              memReadU64 m1 (I1.dataPtr + 4))) := by simp only [payHandler, e1, hlt, hl, ite_false]
        have p2 : payHandler m2 I2 = (0, M.w64 (M.w64 m2 s1.lamportsPtr (memReadU64 m1 s1.lamportsPtr - memReadU64 m1 (I1.dataPtr + 4))) d1.lamportsPtr
            (memReadU64 (M.w64 m1 s1.lamportsPtr (memReadU64 m1 s1.lamportsPtr - memReadU64 m1 (I1.dataPtr + 4))) d1.lamportsPtr +
              memReadU64 m1 (I1.dataPtr + 4))) := by
          simp only [payHandler, e2, ← hdl, ← hamt, ← hsl, ← hdl', ← hsrc, hlt, hl, ite_false]
          rw [← hdst]
        rw [p1, p2]
        have hA2 := agree_w64 (a := d1.lamportsPtr) (v := memReadU64 (M.w64 m1 s1.lamportsPtr (memReadU64 m1 s1.lamportsPtr - memReadU64 m1 (I1.dataPtr + 4))) d1.lamportsPtr +
              memReadU64 m1 (I1.dataPtr + 4)) rfl rfl hA1
        refine ⟨rfl, fun a ha => hA2 a (UInt64.le_iff_toNat_le.mpr (by simpa [inputStart] using ha)), ?_⟩
        -- the infos' own length words lie below the input region: untouched by the two writes
        have keep : ∀ (m : UInt64 → UInt8) (v w : UInt64) (l : List CpiAccountInfo),
            (∀ i ∈ l, i.infoPtr.toNat + 24 ≤ inputStart.toNat) →
            newLens (M.w64 (M.w64 m s1.lamportsPtr v) d1.lamportsPtr w) l = newLens m l := by
          intro m v w l hl
          apply List.map_congr_left; intro i hi
          have hi' := hl i hi
          have far : ∀ q : UInt64, Far q 8 0 17179869184 → Far (i.infoPtr + 16) 8 q 8 := by
            rintro q ⟨hq | hq, hq2, -⟩ <;> simp only [UInt64.reduceToNat] at hq
            · omega
            · refine ⟨Or.inl ?_, ?_, hq2⟩ <;> rw [UInt64.toNat_add] <;> simp only [inputStart, UInt64.reduceToNat] at * <;> omega
          rw [r64w64_far (far _ rd), r64w64_far (far _ rs)]
        dsimp only
        rw [keep m1 _ _ _ (fun i hi => (hser i hi).2.2.2.2.2), keep m2 _ _ _ hs2, L1, L2, hlens]

end Spec
