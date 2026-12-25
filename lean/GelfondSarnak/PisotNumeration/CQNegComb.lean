import GelfondSarnak.PisotNumeration.CQNegPhi
import GelfondSarnak.PisotNumeration.CCubeKPhase
import GelfondSarnak.PisotNumeration.CCubeOrbit

/-!
# Combining the two readings (`c:quadratic-cube`)

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "A local change replaces a
legal word … Greedy uniqueness makes the replacement injective, with torus displacement `u` …
The reverse has displacement `−u`. … For fixed directions, swap the old and new tuples by base
translation `u_k` or `−u_k` and fix the complement. … the reverse rule gives a Haar-preserving
involution. Disjoint windows preserve every other test, so the involutions commute."

The paired cube product is the product of the cube product of the first reading at `x` and the
cube product of the second reading at `Φx` (offsets `Φc_j`, directions `Φy_i`)
(`cqn_prod_split`). A paired change at a centre is a change of the first reading at `x` together
with a change of the second reading at `Φx`; the paired forward (changed) domain is the
intersection of the two forward (changed) domains. `cqn_good_comb`: if `x` is good for the first
reading and `Φx` is good for the second (with the translations `Φ t_v`), then `x` is good for the
paired structure, with the sum of the phases.

Also: `Φ` is additive, continuous and Haar measure preserving (`cqn_phi_mp`), and so is the
reflection `ε𝓡` (`cqn_refl_mp`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

/-! ### The abstract combination -/

section comb

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {N : ℕ}

theorem cqn_shift_map (Φ : X →+ Y) (t : Fin N → X) (x : X) (η : Fin N → ℤ) :
    Φ (ccubeShift t x η) = ccubeShift (fun v => Φ (t v)) (Φ x) η := by
  unfold ccubeShift
  rw [map_add, map_sum]
  simp_rw [map_zsmul]

/-- Paper: c:quadratic-cube (paired changes). Goodness of both readings gives goodness of the
paired structure. -/
theorem cqn_good_comb (Φ : X →+ Y) {t : Fin N → X} {fw bw : Fin N → Set X}
    {fw' bw' : Fin N → Set Y} {G : X → ℂ} {G' : Y → ℂ} {a a' : Fin N → ℝ} {x : X}
    (hd : ∀ v, Disjoint (fw v) (bw v)) (hd' : ∀ v, Disjoint (fw' v) (bw' v))
    (hg : CCubeGood t fw bw G a x) (hg' : CCubeGood (fun v => Φ (t v)) fw' bw' G' a' (Φ x)) :
    CCubeGood t (fun v => fw v ∩ Φ ⁻¹' fw' v) (fun v => bw v ∩ Φ ⁻¹' bw' v)
      (fun z => G z * G' (Φ z)) (a + a') x := by
  classical
  intro η hη hal
  have hal1 : CCubeAllowed fw bw x η := fun v => by
    rcases hal v with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2.1⟩)
    · exact Or.inr (Or.inr ⟨h1, h2.1⟩)
  have hal2 : CCubeAllowed fw' bw' (Φ x) η := fun v => by
    rcases hal v with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2.2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2.2⟩)
  obtain ⟨ht1, hph1⟩ := hg η hη hal1
  obtain ⟨ht2, hph2⟩ := hg' η hη hal2
  set x' := ccubeShift t x η with hx'
  have hΦx' : Φ x' = ccubeShift (fun v => Φ (t v)) (Φ x) η := cqn_shift_map Φ t x η
  rw [← hΦx'] at ht2 hph2
  have hdC : ∀ v, Disjoint (fw v ∩ Φ ⁻¹' fw' v) (bw v ∩ Φ ⁻¹' bw' v) := fun v =>
    Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left (hd v)
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · rcases ccube_mem_signs.1 hη v with h | h | h
    · -- `η_v = −1`: from the changed to the forward domain
      have hb : x ∈ bw v ∩ Φ ⁻¹' bw' v := by
        rcases hal v with h' | ⟨h', -⟩ | ⟨-, h'⟩
        · rw [h] at h'; exact absurd h' (by norm_num)
        · rw [h] at h'; exact absurd h' (by norm_num)
        · exact h'
      have e1 := ht1 v
      have e2 := ht2 v
      rw [ccube_typ_bw hd hb.1, h] at e1
      rw [ccube_typ_bw hd' hb.2, h] at e2
      have f1 : x' ∈ fw v := ccube_typ_eq_one.1 (by rw [e1]; norm_num)
      have f2 : Φ x' ∈ fw' v := ccube_typ_eq_one.1 (by rw [e2]; norm_num)
      rw [ccube_typ_fw (show x' ∈ fw v ∩ Φ ⁻¹' fw' v from ⟨f1, f2⟩), ccube_typ_bw hdC hb, h]
      norm_num
    · -- `η_v = 0`: unchanged
      have e1 := ht1 v
      have e2 := ht2 v
      rw [h, mul_zero, sub_zero] at e1 e2
      obtain ⟨a1, b1⟩ := ccube_mem_of_typ hd e1
      obtain ⟨a2, b2⟩ := ccube_mem_of_typ hd' e2
      rw [h, mul_zero, sub_zero]
      unfold ccubeTyp
      simp only [Set.mem_inter_iff, Set.mem_preimage, a1, b1, a2, b2]
    · -- `η_v = 1`: from the forward to the changed domain
      have hf : x ∈ fw v ∩ Φ ⁻¹' fw' v := by
        rcases hal v with h' | ⟨-, h'⟩ | ⟨h', -⟩
        · rw [h] at h'; exact absurd h' (by norm_num)
        · exact h'
        · rw [h] at h'; exact absurd h' (by norm_num)
      have e1 := ht1 v
      have e2 := ht2 v
      rw [ccube_typ_fw hf.1, h] at e1
      rw [ccube_typ_fw hf.2, h] at e2
      have f1 : x' ∈ bw v := (ccube_typ_eq_neg_one.1 (by rw [e1]; norm_num)).2
      have f2 : Φ x' ∈ bw' v := (ccube_typ_eq_neg_one.1 (by rw [e2]; norm_num)).2
      rw [ccube_typ_bw hdC (show x' ∈ bw v ∩ Φ ⁻¹' bw' v from ⟨f1, f2⟩), ccube_typ_fw hf, h]
      norm_num
  · simp only
    rw [map_add, hph1 v hv.1, hph2 v hv.2, Pi.add_apply, ccubeK_eR_add]
    ring

end comb

/-! ### Facts on `Φ` -/

variable (q : CQuadData)

theorem cqn_refl_sq : cqnRefl q * cqnRefl q = 1 := by
  ext i k
  rw [Matrix.mul_apply, cqn_sum]
  rcases cqn_cases q i with rfl | rfl <;> rcases cqn_cases q k with rfl | rfl <;>
    simp [cqnRefl, cqn_ne q, (cqn_ne q).symm]

theorem cqn_refl_det : (cqnRefl q).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (cqn_refl_sq q)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem cqn_ainv_det : (calgAinvN q.β).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (calgAinvN_mul (β := q.β))
  rw [Matrix.det_mul, h, zero_mul, cqn_calgN, Nat.cast_one, one_smul, Matrix.det_one] at this
  exact zero_ne_one this

theorem cqn_phi_det (W : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (s • (calgAinvN q.β ^ (3 * W + 1) * cqnRefl q)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_pow]
  refine mul_ne_zero (pow_ne_zero _ (by rcases hs with rfl | rfl <;> norm_num))
    (mul_ne_zero (pow_ne_zero _ (cqn_ainv_det q)) (cqn_refl_det q))

/-- `Φ` is Haar measure preserving. -/
theorem cqn_phi_mp (W : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    MeasurePreserving (cqnPhi q W s) volume volume :=
  ctorTor_endo_measurePreserving _ (cqn_phi_det q W hs)

theorem cqn_phi_measurable (W : ℕ) (s : ℤ) : Measurable (cqnPhi q W s) :=
  (ctorEndo_continuous _).measurable

/-- The reflection `ε𝓡` is Haar measure preserving. -/
theorem cqn_refl_mp {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    MeasurePreserving (ctorEndo (ε • cqnRefl q)) volume volume := by
  refine ctorTor_endo_measurePreserving _ ?_
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by rcases hε with rfl | rfl <;> norm_num)) (cqn_refl_det q)

/-- `Φ` as an additive map. -/
def cqnPhiHom (W : ℕ) (s : ℤ) : CTorV q.β →+ CTorV q.β :=
  ctorEndoHom (s • (calgAinvN q.β ^ (3 * W + 1) * cqnRefl q))

theorem cqnPhiHom_apply (W : ℕ) (s : ℤ) (x : CTorV q.β) : cqnPhiHom q W s x = cqnPhi q W s x :=
  rfl

theorem cqn_phi_vertex (W : ℕ) (s : ℤ) {J : ℕ} (x : CTorV q.β) (y : Fin J → CTorV q.β)
    (ω : Fin J → Bool) (c : CTorV q.β) :
    cqnPhi q W s (ccubeVertex x y ω + c) =
      ccubeVertex (cqnPhi q W s x) (fun i => cqnPhi q W s (y i)) ω + cqnPhi q W s c := by
  rw [← cqnPhiHom_apply, map_add]
  unfold ccubeVertex
  rw [map_add, map_sum]
  simp_rw [apply_ite (cqnPhiHom q W s), map_zero, cqnPhiHom_apply]

/-- Paper: c:quadratic-cube. The paired cube product splits into the cube products of the two
readings. -/
theorem cqn_prod_split (W : ℕ) (s : ℤ) (Z : CTorV q.β → ℤ) {r J : ℕ} (θ : Fin r → ℝ)
    (c : Fin r → CTorV q.β) (y : Fin J → CTorV q.β) (x : CTorV q.β) :
    ccubeProd (cqnPair q W s Z) θ c y x =
      ccubeProd Z θ c y x *
        ccubeProd Z θ (fun j => cqnPhi q W s (c j)) (fun i => cqnPhi q W s (y i))
          (cqnPhi q W s x) := by
  unfold ccubeProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [← ccubeK_conj_mul]
  congr 1
  unfold ccubeF
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← ccubeK_eR_add, cqnPair, cqn_phi_vertex]
  congr 1
  push_cast
  ring

end GelfondSarnak.PisotNumeration
