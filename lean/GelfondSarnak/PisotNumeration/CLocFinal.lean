import GelfondSarnak.PisotNumeration.CLocHolder
import GelfondSarnak.PisotNumeration.CLocTreeHyp

/-!
# The last step of the local theorem

Paper, c:pisot-local (proof), the last sentence: "Hölder over the bounded data mass and the
fixed number of copies gives the assertion." (`cloc_final`), and the trivial bound of the
original mean (`cloc_originalMean_norm_le`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-- Hölder and a fixed root: if `X^p ≤ Y` on data of positive mass and `∑ m Y ≤ K Q^{-a}`,
then `∑ m X ≤ (M₀^{p−1} K)^{1/p} Q^{-a/p}`. -/
theorem cloc_final {ι : Type} [Fintype ι] (m X Y : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hX : ∀ i, 0 ≤ X i) {p : ℕ} (hp : 1 ≤ p) (hXY : ∀ i, 0 < m i → X i ^ p ≤ Y i)
    {M₀ K Q a : ℝ} (hM₀ : 0 ≤ M₀) (hM : ∑ i, m i ≤ M₀) (hK : 0 ≤ K) (hQ : 0 < Q)
    (hY : ∑ i, m i * Y i ≤ K * Q ^ (-a)) :
    ∑ i, m i * X i ≤ (M₀ ^ (p - 1) * K) ^ (1 / (p : ℝ)) * Q ^ (-(a / p)) := by
  have hS : 0 ≤ ∑ i, m i * X i := Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (hX i)
  refine cloc_root hS (mul_nonneg (pow_nonneg hM₀ _) hK) hQ hp ?_
  have h1 := cloc_holder m X hm hX p hp
  have h2 : ∑ i, m i * X i ^ p ≤ ∑ i, m i * Y i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hm i).lt_or_eq with h | h
    · exact mul_le_mul_of_nonneg_left (hXY i h) (hm i)
    · rw [← h, zero_mul, zero_mul]
  have hM0 : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hm i
  calc (∑ i, m i * X i) ^ p ≤ (∑ i, m i) ^ (p - 1) * ∑ i, m i * X i ^ p := h1
    _ ≤ M₀ ^ (p - 1) * (K * Q ^ (-a)) := by
        refine mul_le_mul (pow_le_pow_left₀ hM0 hM _) (h2.trans hY)
          (Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (pow_nonneg (hX i) _))
          (pow_nonneg hM₀ _)
    _ = M₀ ^ (p - 1) * K * Q ^ (-a) := by ring

/-- A uniform mean of values of modulus at most one has modulus at most one. -/
theorem cloc_cupMean_norm_le (M : ℕ) (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖cupMean M f‖ ≤ 1 := by
  unfold cupMean
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ n ∈ Finset.Icc 1 M, f (n : ℤ)‖ ≤ M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 M, ‖f (n : ℤ)‖ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hf _
      _ = M := by simp
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [inv_mul_le_iff₀ hM', mul_one]
  exact h

/-- The original mean of bounded factors has modulus at most one. -/
theorem cloc_originalMean_norm_le {ι : Type} [Fintype ι] {ng nS d : ℕ} (N2 T dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ) (grp : ι → Fin ng)
    (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ) (hf : ∀ b j y, ‖f b j y‖ ≤ 1)
    (Fl : Fin ng → Fin nS → ℝ → ℂ) (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1) :
    ‖cupOriginalMean N2 T dst tw P grp v f Fl‖ ≤ 1 := by
  unfold cupOriginalMean
  refine cloc_cupMean_norm_le _ _ fun x => cloc_cupMean_norm_le _ _ fun t => ?_
  rw [norm_mul, norm_mul, norm_e, one_mul]
  have h1 : ∀ (X : Type) [Fintype X] (g : X → ℂ), (∀ x, ‖g x‖ ≤ 1) → ‖∏ x, g x‖ ≤ 1 :=
    fun X _ g hg => by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x _ => hg x
  refine mul_le_one₀ (h1 _ _ fun i => h1 _ _ fun j => hFl _ _ _) (norm_nonneg _)
    (h1 _ _ fun b => h1 _ _ fun j => hf _ _ _)

end GelfondSarnak.PisotNumeration
