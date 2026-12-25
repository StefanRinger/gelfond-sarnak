import GelfondSarnak.PisotNumeration.CCubeReduce

/-!
# The phase of a base translation on the cube product (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Every external digit increment is then
the same at all its vertices and cancels. The reference alternating increment is exactly
`mθ₀`."

If the base translation `x ↦ x'` changes the digit sum at the vertex `(ω, j)` by `k(ω, j)`, and
for every external offset `j ≠ 0` the change does not depend on `ω`, then
`G(x') = G(x) · e(θ₀ ∑_ω (−1)^{|ω|} k(ω, 0))` (`ccubeK_prod_phase`), since
`∑_ω (−1)^{|ω|} = 0` for `J ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

/-- The sign `(−1)^{|ω|}`. -/
def ccubeKSign {J : ℕ} (ω : Fin J → Bool) : ℝ := if Even (ccubeWeight ω) then 1 else -1

theorem ccubeK_eR_add (a b : ℝ) : eR (a + b) = eR a * eR b := by
  unfold eR; rw [← Complex.exp_add]; push_cast; ring_nf

theorem ccubeK_conj_eR (t : ℝ) : (starRingEnd ℂ) (eR t) = eR (-t) := by
  unfold eR
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem ccubeK_conj_eR' (n : ℕ) (t : ℝ) :
    ccubeConj n (eR t) = eR ((if Even n then 1 else -1) * t) := by
  unfold ccubeConj
  split_ifs
  · simp
  · rw [ccubeK_conj_eR]; congr 1; ring

theorem ccubeK_conj_mul (n : ℕ) (z w : ℂ) : ccubeConj n (z * w) = ccubeConj n z * ccubeConj n w := by
  unfold ccubeConj; split_ifs <;> simp

theorem ccubeK_conj_prod {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℂ) :
    ccubeConj n (∏ i ∈ s, f i) = ∏ i ∈ s, ccubeConj n (f i) := by
  unfold ccubeConj; split_ifs <;> simp

theorem ccubeK_prod_eR {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, eR (f i) = eR (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eR]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ccubeK_eR_add]

theorem ccubeK_sign_eq {J : ℕ} (ω : Fin J → Bool) :
    ccubeKSign ω = ∏ i, (if ω i = true then (-1 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  unfold ccubeKSign ccubeWeight
  split_ifs with h
  · rw [h.neg_one_pow]
  · rw [Nat.not_even_iff_odd] at h; rw [h.neg_one_pow]

/-- `∑_ω (−1)^{|ω|} = 0` for `J ≥ 1`. -/
theorem ccubeK_sum_sign {J : ℕ} (hJ : 1 ≤ J) : ∑ ω : Fin J → Bool, ccubeKSign ω = 0 := by
  simp_rw [ccubeK_sign_eq]
  rw [← Fintype.prod_sum (fun (_ : Fin J) (b : Bool) => if b = true then (-1 : ℝ) else 1)]
  refine Finset.prod_eq_zero (i := ⟨0, hJ⟩) (Finset.mem_univ _) ?_
  simp

theorem ccubeK_vertex_add {J : ℕ} {β : ℝ} [Fact (IsIntegral ℤ β)] (x t : CTorV β)
    (y : Fin J → CTorV β) (ω : Fin J → Bool) :
    ccubeVertex (x + t) y ω = ccubeVertex x y ω + t := by
  unfold ccubeVertex; abel

/-- Paper: c:cube (the phase identity). -/
theorem ccubeK_prod_phase {β : ℝ} [Fact (IsIntegral ℤ β)] {r J : ℕ} (hr : 0 < r) (hJ : 1 ≤ J)
    (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (x x' : CTorV β) (k : (Fin J → Bool) → Fin r → ℤ) (K : Fin r → ℤ)
    (hk : ∀ ω j, Z (ccubeVertex x' y ω + c j) = Z (ccubeVertex x y ω + c j) + k ω j)
    (hK : ∀ ω j, j.val ≠ 0 → k ω j = K j) :
    ccubeProd Z θ c y x' =
      ccubeProd Z θ c y x * eR (θ ⟨0, hr⟩ * ∑ ω, ccubeKSign ω * (k ω ⟨0, hr⟩ : ℝ)) := by
  classical
  have hsplit : ∀ ω, ccubeF Z θ c (ccubeVertex x' y ω) =
      ccubeF Z θ c (ccubeVertex x y ω) * eR (∑ j, θ j * (k ω j : ℝ)) := by
    intro ω
    unfold ccubeF
    rw [← ccubeK_prod_eR, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hk ω j, ← ccubeK_eR_add]; congr 1; push_cast; ring
  unfold ccubeProd
  simp_rw [hsplit, ccubeK_conj_mul, Finset.prod_mul_distrib, ccubeK_conj_eR', ccubeK_prod_eR]
  congr 2
  -- the exponent
  obtain ⟨K', hK'⟩ : ∃ K' : Fin r → ℝ, K' = fun j => if j.val = 0 then 0 else θ j * (K j : ℝ) :=
    ⟨_, rfl⟩
  have h1 : ∀ ω, ∑ j, θ j * (k ω j : ℝ) = θ ⟨0, hr⟩ * (k ω ⟨0, hr⟩ : ℝ) + ∑ j, K' j := by
    intro ω
    have : ∀ j, θ j * (k ω j : ℝ) =
        (if j = ⟨0, hr⟩ then θ ⟨0, hr⟩ * (k ω ⟨0, hr⟩ : ℝ) else 0) + K' j := by
      intro j
      by_cases hj : j.val = 0
      · have : j = ⟨0, hr⟩ := Fin.ext hj
        rw [this, ite_eq_left rfl, hK']
        simp
      · have hne : j ≠ ⟨0, hr⟩ := fun h => hj (by rw [h])
        rw [ite_eq_right hne, hK']
        dsimp only
        rw [ite_eq_right hj, zero_add, hK ω j hj]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  simp_rw [h1]
  have h2 : ∑ ω : Fin J → Bool, (if Even (ccubeWeight ω) then (1 : ℝ) else -1) *
      (θ ⟨0, hr⟩ * (k ω ⟨0, hr⟩ : ℝ) + ∑ j, K' j) =
      θ ⟨0, hr⟩ * ∑ ω, ccubeKSign ω * (k ω ⟨0, hr⟩ : ℝ) +
        (∑ j, K' j) * ∑ ω : Fin J → Bool, ccubeKSign ω := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold ccubeKSign; ring
  rw [h2, ccubeK_sum_sign hJ, mul_zero, add_zero]

end GelfondSarnak.PisotNumeration
