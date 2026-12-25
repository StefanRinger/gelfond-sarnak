import GelfondSarnak.Morphic.ZeroFreqBand

/-!
# Frequency zero: the twisted mean vanishes at minimizers `|t| ≥ 1`

Paper, proof of Lemma d:short-projected: "If `|t| ≥ 1`, the second factor tends to zero.
Otherwise a nonvanishing twisted mean up to either `X` or `2X`, by the Halász theorem
[Halasz, p. 2, (1.2)], gives bounded distance of `f_j` to `n^{i(t+v)}` for some
`|v| ≤ log(2X)`. Equation (d:unique-twist) forces `|t+v| < 1`. This is an admissible candidate
for the minimizing distance at `X`, contradicting the same equation at the minimizer `|t| ≥ 1`."

`TwistMeanSmall`: for every `η > 0` there is `B` such that, whenever the distances
  `∑_{p≤X}(1 − Re f(p)p^{−is})/p` are at least `B` for `1 ≤ |s| ≤ 2X` (the content of
  (d:unique-twist) for large `j`), a minimizer `t` of these distances on `|t| ≤ X` with
  `|t| ≥ 1` has `|X⁻¹∑_{X<n≤2X} f(n)n^{−it}| < η`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open scoped BigOperators

/-- `n ↦ f(n)n^{−it}`. -/
def twistBy (f : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  f n * Complex.exp (((-(t * Real.log n)) : ℝ) * Complex.I)

theorem norm_twistBy_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℝ) (n : ℕ) :
    ‖twistBy f t n‖ ≤ 1 := by
  rw [twistBy, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hf n

theorem twistBy_one {f : ℕ → ℂ} (hf1 : f 1 = 1) (t : ℝ) : twistBy f t 1 = 1 := by
  simp [twistBy, hf1]

theorem coprimeMultiplicative_twistBy {f : ℕ → ℂ} (hf : CoprimeMultiplicative f) (t : ℝ) :
    CoprimeMultiplicative (twistBy f t) := by
  intro m n hm hn hmn
  have hl : Real.log ((m * n : ℕ) : ℝ) = Real.log m + Real.log n := by
    push_cast
    exact Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')
  rw [twistBy, twistBy, twistBy, hf m n hm hn hmn, hl]
  have e : Complex.exp (((-(t * (Real.log m + Real.log n))) : ℝ) * Complex.I) =
      Complex.exp (((-(t * Real.log m)) : ℝ) * Complex.I) *
        Complex.exp (((-(t * Real.log n)) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]; ring

theorem mrDistSq_twistBy (x : ℝ) (f : ℕ → ℂ) (t y : ℝ) :
    mrDistSq x (twistBy f t) y = mrDistSq x f (t + y) := by
  unfold mrDistSq
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 3
  rw [twistBy, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem mrDistSq_term_nonneg {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (s : ℝ) (p : ℕ) :
    0 ≤ (1 - (f p * Complex.exp (((-(s * Real.log p)) : ℝ) * Complex.I)).re) / p := by
  refine div_nonneg ?_ (Nat.cast_nonneg p)
  have h1 := Complex.re_le_norm (f p * Complex.exp (((-(s * Real.log p)) : ℝ) * Complex.I))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
  linarith [hf p]

theorem mrDistSq_mono {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (s : ℝ) {X x : ℝ} (hXx : X ≤ x) :
    mrDistSq X f s ≤ mrDistSq x f s := by
  unfold mrDistSq
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => mrDistSq_term_nonneg hf s p
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  refine ⟨?_, hp.2⟩
  have : ⌊X⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hXx
  omega

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- Paper, proof of Lemma d:short-projected, case `|t| ≥ 1`: the twisted mean
is small for all large `X`. It is proved from `halasz_general_mean_value` of `LambertDigits`
(`twistMeanSmall_holds`). -/
def TwistMeanSmall : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B X₁ : ℝ, ∀ (f : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) → CoprimeMultiplicative f →
    f 1 = 1 → ∀ (X t : ℝ), X₁ ≤ X → 2 ≤ X → |t| ≤ X →
      (∀ s : ℝ, |s| ≤ X → mrDistSq X f t ≤ mrDistSq X f s) → 1 ≤ |t| →
        (∀ s : ℝ, 1 ≤ |s| → |s| ≤ 2 * X → B ≤ mrDistSq X f s) → ‖mrMean f X t‖ < η

end

end GelfondSarnak.Morphic
