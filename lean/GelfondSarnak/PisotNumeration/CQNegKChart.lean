import GelfondSarnak.PisotNumeration.CQNegKProg

/-!
# Charts of the two readings in `c:quadratic-cube`

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "In centre coordinates
`z = M^{−k}y`, both readings `z, 𝓡z` therefore receive the displacement `u = (−1, 0)`."

The centre lift `Y` (at the centre depth) has the first chart point `M^{−K₁}Y` and the second
chart point `ψ(M^{−K₁}Y)`, `ψ = cqnPsi ((−1)^{K₂}) (K₁ + K₂)`. This file proves

* `cqnk_chart₁`: `A^{K−k} M^{−K} Y = M^{−k} Y` (a change robust at depth `k` is seen at the
  chart depth `K − k` above the chart);
* `cqnk_chart₂`: `A^{K₂−k'} ψ(M^{−K₁}Y) = M^{−k'} 𝓡 Y` (the second chart is the chart of the
  reflected centre `𝓡Y`);
* `cqnk_ref_point`: a change robust at the image of one chart point gives the reference window
  of a vertex weight;
* bounds for the real actions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable (q : CQuadData)

theorem cqnk_chart₁ {k K : ℕ} (hk : k ≤ K) (Y : Fin (dimP q.β) → ℝ) :
    Amul^[K - k] (cqnAct q (calgAinvN q.β ^ K) Y) = cqnAct q (calgAinvN q.β ^ k) Y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have hb := q.beta_pos.ne'
  have hg := cqn_gamma_ne q
  refine cqn_vec_ext q ?_ ?_
  · rw [cqn_phys_Amul_iter, cqn_phys_Ainv_pow, cqn_phys_Ainv_pow, pow_add]; field_simp
  · rw [cqnC_Amul_iter, cqnC_Ainv_pow, cqnC_Ainv_pow, pow_add]; field_simp

theorem cqnk_chart₂ (hq : q.σ = -1) {K₁ K₂ k' : ℕ} (hk : k' ≤ K₂) (Y : Fin (dimP q.β) → ℝ) :
    Amul^[K₂ - k'] (cqnPsi q ((-1) ^ K₂) (K₁ + K₂) (cqnAct q (calgAinvN q.β ^ K₁) Y)) =
      cqnAct q (calgAinvN q.β ^ k') (cqnAct q (cqnRefl q) Y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have hb := q.beta_pos.ne'
  have hg0 := cqn_gamma_ne q
  have hgam : q.γ = -1 / q.β := q.neg_gamma hq
  have hbg : q.β * q.γ = -1 := by rw [hgam]; field_simp
  have hpm : ∀ n : ℕ, ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  have hbgn : ∀ n : ℕ, q.β ^ n * q.γ ^ n = (-1) ^ n := fun n => by rw [← mul_pow, hbg]
  unfold cqnPsi
  refine cqn_vec_ext q ?_ ?_
  · rw [cqn_phys_Amul_iter, cqnAct_smul, cqn_phys_smul, cqn_phys_refl, cqnC_Amul_iter,
      cqnC_Ainv_pow, cqn_phys_Ainv_pow, cqn_phys_refl]
    push_cast
    have f : q.β ^ (k' + d) * q.γ ^ (k' + d) = (-1) ^ k' * (-1) ^ d := by rw [hbgn, pow_add]
    have e2 := hpm (k' + d)
    rw [pow_add] at e2
    rw [pow_add]
    field_simp
    linear_combination (-(cqnC q Y) * q.γ ^ K₁ * ((-1) ^ k' * (-1) ^ d)) * f +
      (-(cqnC q Y) * q.γ ^ K₁) * e2
  · rw [cqnC_Amul_iter, cqnAct_smul, cqnC_smul, cqnC_refl, cqn_phys_Amul_iter,
      cqn_phys_Ainv_pow, cqnC_Ainv_pow, cqnC_refl]
    push_cast
    have f : q.β ^ (k' + d) * q.γ ^ (k' + d) = (-1) ^ k' * (-1) ^ d := by rw [hbgn, pow_add]
    have e2 := hpm (k' + d)
    rw [pow_add] at e2
    rw [pow_add]
    field_simp
    linear_combination (-(phys q.β Y) * q.β ^ K₁ * ((-1) ^ k' * (-1) ^ d)) * f +
      (-(phys q.β Y) * q.β ^ K₁) * e2

/-! ### Linearity and bounds -/

theorem cqnk_Amul_nsmul (h n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    Amul^[h] (n • l) = n • Amul^[h] l := by
  induction n with
  | zero =>
    simp only [zero_smul]
    induction h with
    | zero => rfl
    | succ h ih =>
      rw [Function.iterate_succ_apply']
      rw [ih]
      funext i; simp [Amul]
  | succ n ih => rw [succ_nsmul, ctorTor_Amul_iter_add, ih, succ_nsmul]

theorem cqnk_act_add (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ)
    (l m : Fin (dimP q.β) → ℝ) : cqnAct q M (l + m) = cqnAct q M l + cqnAct q M m := by
  unfold cqnAct; rw [Matrix.mulVec_add]

theorem cqnk_act_nsmul (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ) (n : ℕ)
    (l : Fin (dimP q.β) → ℝ) : cqnAct q M (n • l) = n • cqnAct q M l := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, cqnk_act_smul, Nat.cast_smul_eq_nsmul]

theorem cqnk_psi_nsmul (ε : ℤ) (δ n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    cqnPsi q ε δ (n • l) = n • cqnPsi q ε δ l := by
  unfold cqnPsi; rw [cqnk_Amul_nsmul, cqnk_act_nsmul]

/-- The real action of an integer matrix is bounded. -/
theorem cqnk_act_bound (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin (dimP q.β) → ℝ) (s : ℝ), (∀ k, |l k| ≤ s) →
      ∀ k, |cqnAct q M l k| ≤ C * s := by
  refine ⟨∑ k, ∑ j, |(M k j : ℝ)|, by positivity, fun l s hl k => ?_⟩
  have hs : 0 ≤ s := (abs_nonneg _).trans (hl (cqnI0 q))
  simp only [cqnAct, Matrix.mulVec, dotProduct, Matrix.map_apply]
  calc |∑ j, (M k j : ℝ) * l j| ≤ ∑ j, |(M k j : ℝ) * l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(M k j : ℝ)| * s := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hl j) (abs_nonneg _)
    _ = (∑ j, |(M k j : ℝ)|) * s := by rw [Finset.sum_mul]
    _ ≤ (∑ k, ∑ j, |(M k j : ℝ)|) * s := by
        refine mul_le_mul_of_nonneg_right ?_ hs
        exact Finset.single_le_sum (f := fun k => ∑ j, |(M k j : ℝ)|)
          (fun k _ => by positivity) (Finset.mem_univ k)

/-! ### Reference windows from robust changes -/

/-- Paper: c:quadratic-cube (a reference window from a robust change at a chart point). -/
theorem cqnk_ref_point {X : Fin (dimP q.β) → ℝ} {R σ : ℝ} {hh n₀ : ℕ}
    {e : ℕ × List ℕ × List ℕ} (he : e.1 + e.2.1.length ≤ n₀)
    (hrob : ∀ p' : CTorV q.β, (∀ i, dist (p' i) (ctorProj (Amul^[hh] X) i) < σ) →
      ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w)
    (hmarg : ∀ e' : Fin (dimP q.β) → ℝ, (∀ k, |e' k| < R) → ∀ k, |(Amul^[hh] e') k| < σ)
    {len : ℕ} (hlen : hh + n₀ ≤ len) :
    ∀ (p : CTorV q.β) (m n : ℕ) (yy : Fin (dimP q.β) → ℝ), (∀ k, |yy k - X k| < R) →
      (ctorA q.β)^[m] p = ctorProj yy → m + len ≤ n →
      ∀ w ∈ ccubeWords n p, CCubeHas (m + (ccubeLSh hh e).1) (ccubeLSh hh e).2.1 w := by
  intro p m n yy hyy hp hmn w hw
  have hP := q.isPisot
  set e' : Fin (dimP q.β) → ℝ := yy - X with he'
  have hpt : (ctorA q.β)^[m + hh] p =
      ctorProj (Amul^[hh] X) + ctorProj (Amul^[hh] e') := by
    rw [Nat.add_comm, Function.iterate_add_apply, hp, ctorA_iterate_proj, ← ctorProj_add,
      ← ctorTor_Amul_iter_add]
    congr 2
    simp only [he']; abel
  have hw' : ∀ w' ∈ ccubeWords n₀ ((ctorA q.β)^[m + hh] p), CCubeHas e.1 e.2.1 w' := by
    refine hrob _ fun k => ?_
    rw [hpt]
    exact (ccubeL_dist_proj _ _ k).trans_lt (hmarg e' (fun k => by simpa [he'] using hyy k) k)
  have := ccubeL_has_of_restrict hP (show m + hh + n₀ ≤ n by omega) he hw' w hw
  simpa [ccubeLSh, Nat.add_assoc] using this

end GelfondSarnak.PisotNumeration
