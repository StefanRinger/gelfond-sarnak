import GelfondSarnak.PisotNumeration.CCubeKGoodMain

/-!
# Regular bases are good (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: the forward and changed domains of
`CCubeKGood` with the translations `t_v` make every regular base good in the sense of
`CCubeOrbit` (`ccubeK_good`): along every allowed orbit the types flip exactly and
`G(x' + t_v) = G(x') e(a_v)` at forward points, `a_v = θ₀ ∑_ω (−1)^{|ω|}(ΣP'_{vω} − ΣP_{vω})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {r J N : ℕ}

theorem ccubeK_typ_range {X : Type*} {fw bw : Fin N → Set X} (x : X) (v : Fin N) :
    ccubeTyp fw bw x v = -1 ∨ ccubeTyp fw bw x v = 0 ∨ ccubeTyp fw bw x v = 1 := by
  unfold ccubeTyp; split_ifs <;> simp

/-- Paper: c:cube (goodness of regular bases). -/
theorem ccubeK_good (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {W : ℕ} {D : CCubeKData J N}
    (hD : CCubeKValid β W D) (hr : 0 < r) (hJ : 1 ≤ J)
    (hex : ∀ q : CTorV β, (ccubeWords (2 * W) q).Nonempty) (θ : Fin r → ℝ)
    {c : Fin r → CTorV β} {y : Fin J → CTorV β} {x : CTorV β}
    (hreg : CCubeKReg β J₀ a ε c₀ W D c y x) :
    CCubeGood (ccubeKTrans D) (ccubeKFw W D c y) (ccubeKBw W D c y)
      (ccubeProd (ccubeZs W) θ c y) (ccubeKPh (θ ⟨0, hr⟩) D) x := by
  classical
  have hd : ∀ v, Disjoint (ccubeKFw W D c y v) (ccubeKBw W D c y v) :=
    ccubeK_dom_disj hD hr hex c y
  -- the type identity for every allowed step
  have htypes : ∀ η ∈ ccubeSigns N, CCubeAllowed (ccubeKFw W D c y) (ccubeKBw W D c y) x η →
      ∀ v, ccubeTyp (ccubeKFw W D c y) (ccubeKBw W D c y) (ccubeShift (ccubeKTrans D) x η) v =
        ccubeTyp (ccubeKFw W D c y) (ccubeKBw W D c y) x v - 2 * η v := by
    intro η hη hal v
    rcases ccubeK_sign_cases hη v with h | h | h
    · have hb : x ∈ ccubeKBw W D c y v := by
        rcases hal v with h' | ⟨h', -⟩ | ⟨-, h'⟩
        · rw [h] at h'; exact absurd h' (by norm_num)
        · rw [h] at h'; exact absurd h' (by norm_num)
        · exact h'
      have hf' := ccubeK_dom_moved hP hmark hD hex hreg hη hal v true (by simp [h]) hb
      rw [ccube_typ_fw hf', ccube_typ_bw hd hb, h]; norm_num
    · unfold ccubeTyp
      rw [ccubeK_dom_pres hP hmark hD hex hreg hη hal v h true,
        ccubeK_dom_pres hP hmark hD hex hreg hη hal v h false, h]
      ring
    · have hf : x ∈ ccubeKFw W D c y v := by
        rcases hal v with h' | ⟨-, h'⟩ | ⟨h', -⟩
        · rw [h] at h'; exact absurd h' (by norm_num)
        · exact h'
        · rw [h] at h'; exact absurd h' (by norm_num)
      have hb' := ccubeK_dom_moved hP hmark hD hex hreg hη hal v false (by simp [h]) hf
      rw [ccube_typ_bw hd hb', ccube_typ_fw hf, h]; norm_num
  intro η hη hal
  refine ⟨htypes η hη hal, ?_⟩
  -- the phase identity
  intro v hv'
  set x' := ccubeShift (ccubeKTrans D) x η with hx'
  have ht := htypes η hη hal v
  rw [ccube_typ_fw hv'] at ht
  have hcase : (η v = 0 ∧ x ∈ ccubeKFw W D c y v) ∨ (η v = -1 ∧ x ∈ ccubeKBw W D c y v) := by
    rcases ccubeK_sign_cases hη v with h | h | h
    · rw [h] at ht
      have : ccubeTyp (ccubeKFw W D c y) (ccubeKBw W D c y) x v = -1 := by linarith
      exact Or.inr ⟨h, ccube_typ_eq_neg_one.1 this |>.2⟩
    · rw [h] at ht
      have : ccubeTyp (ccubeKFw W D c y) (ccubeKBw W D c y) x v = 1 := by linarith
      exact Or.inl ⟨h, ccube_typ_eq_one.1 this⟩
    · rw [h] at ht
      rcases ccubeK_typ_range (fw := ccubeKFw W D c y) (bw := ccubeKBw W D c y) x v with
        h' | h' | h' <;> rw [h'] at ht <;> norm_num at ht
  set η' := η + Pi.single v 1 with hη'
  have hη'v : η' v = η v + 1 := by simp [hη']
  have hη'w : ∀ w, w ≠ v → η' w = η w := fun w hw => by simp [hη', hw]
  have hη'mem : η' ∈ ccubeSigns N := by
    rw [ccube_mem_signs]
    intro w
    by_cases hw : w = v
    · subst hw; rw [hη'v]; rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    · rw [hη'w w hw]; exact ccube_mem_signs.1 hη w
  have hal' : CCubeAllowed (ccubeKFw W D c y) (ccubeKBw W D c y) x η' := by
    intro w
    by_cases hw : w = v
    · subst hw; rw [hη'v]
      rcases hcase with ⟨h, hf⟩ | ⟨h, -⟩
      · exact Or.inr (Or.inl ⟨by simp [h], hf⟩)
      · exact Or.inl (by simp [h])
    · rw [hη'w w hw]; exact hal w
  have hx't : x' + ccubeKTrans D v = ccubeShift (ccubeKTrans D) x η' := by
    rw [hx', hη', ← ccube_shift_add, ccube_shift_single, one_smul]
  -- the change at `v` for each vertex
  set X : (Fin J → Bool) → Fin r → ℕ × List ℕ × List ℕ := fun ω j =>
    if j.val = 0 then D.ref v ω else ccubeKExtCh W D c y x v j (decide (η v = 0)) with hX
  have hXband : ∀ ω j, CCubeKBand β (2 * W) D v (X ω j) := by
    intro ω j
    by_cases hj : j.val = 0
    · simp only [hX, hj, ↓reduceIte]; exact hD.1 v ω
    · simp only [hX, hj, ↓reduceIte]
      refine hD.2.1 v _ (ccubeK_extCh_spec (b := decide (η v = 0)) ?_ hj).1
      rcases hcase with ⟨h, hf⟩ | ⟨h, hb⟩
      · simpa [h] using hf
      · simpa [h] using hb
  have hX12 : ∀ ω j,
      (∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x' ω j), CCubeHas (X ω j).1 (X ω j).2.1 w) ∧
      ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x' ω j + ccubeKTrans D v),
        CCubeHas (X ω j).1 (X ω j).2.2 w := by
    intro ω j
    rw [← ccubeK_vtx_add, hx't]
    have hst := ccubeK_step hP hmark hD hex hreg hη hal ω j
    have hst' := ccubeK_step hP hmark hD hex hreg hη'mem hal' ω j
    rcases hcase with ⟨h, hf⟩ | ⟨h, hb⟩
    · -- `η_v = 0`: unchanged at `x'`, moved forward at `η'`
      have hη'1 : η' v = 1 := by rw [hη'v, h]; rfl
      refine ⟨?_, ?_⟩
      · refine (hst.2 v h _ _ (hXband ω j).2.1 (hXband ω j).2.2.1).2 fun w hw => ?_
        by_cases hj : j.val = 0
        · have := hf.1 j hj ω w hw
          simpa [hX, hj] using this
        · have := (ccubeK_extCh_spec hf hj).2 ω w hw
          simpa [hX, hj, h] using this
      · intro w hw
        have := hst'.1 v (by rw [hη'1]; norm_num) w hw
        by_cases hj : j.val = 0
        · simpa [ccubeKCh, hη'1, hX, hj] using this
        · simpa [ccubeKCh, hη'1, hX, hj, h] using this
    · -- `η_v = −1`: moved backward at `x'`, unchanged at `η'`
      have hη'0 : η' v = 0 := by rw [hη'v, h]; rfl
      refine ⟨?_, ?_⟩
      · intro w hw
        have := hst.1 v (by rw [h]; norm_num) w hw
        by_cases hj : j.val = 0
        · simpa [ccubeKCh, h, hX, hj, ccubeKRev] using this
        · simpa [ccubeKCh, h, hX, hj, ccubeKRev] using this
      · have hlen : (X ω j).1 + (X ω j).2.2.length ≤ D.hi v := by
          rw [(hXband ω j).1.2.2.1]; exact (hXband ω j).2.2.1
        refine (hst'.2 v hη'0 _ _ (hXband ω j).2.1 hlen).2 fun w hw => ?_
        by_cases hj : j.val = 0
        · have := hb.1 j hj ω w hw
          simpa [hX, hj] using this
        · have := (ccubeK_extCh_spec hb hj).2 ω w hw
          simpa [hX, hj, h] using this
  -- the digit sums
  set k : (Fin J → Bool) → Fin r → ℤ := fun ω j =>
    (((X ω j).2.2.sum : ℕ) : ℤ) - (((X ω j).2.1.sum : ℕ) : ℤ) with hk
  have hZ : ∀ ω j, ccubeZs W (ccubeVertex (x' + ccubeKTrans D v) y ω + c j) =
      ccubeZs W (ccubeVertex x' y ω + c j) + k ω j := by
    intro ω j
    obtain ⟨⟨hg, hg', hlen, hpn⟩, hlo, hhi, hδ⟩ := hXband ω j
    have htr : ccubeKTrans (β := β) D v = ccubeKTr (X ω j).1 (X ω j).2.1 (X ω j).2.2 := by
      unfold ccubeKTrans ccubeKTr; rw [← hδ]; rfl
    have e1 : ccubeVertex (x' + ccubeKTrans D v) y ω + c j =
        ccubeKVtx c y x' ω j + ccubeKTrans D v := ccubeK_vtx_add c y x' _ ω j
    rw [e1, htr]
    have := ccubeK_zs_tr hP hg hg' hlen ((hD.2.2.2.1 v).1.trans hlo) hpn (hex _) (hX12 ω j).1
      (by rw [← htr]; exact (hX12 ω j).2)
    rw [this, hk]; unfold ccubeKVtx; ring
  have hph := ccubeK_prod_phase hr hJ (ccubeZs W) θ c y x' (x' + ccubeKTrans D v) k
    (fun j => k (fun _ => false) j) hZ (fun ω j hj => by simp [hk, hX, hj])
  rw [hph]
  congr 2

end GelfondSarnak.PisotNumeration
