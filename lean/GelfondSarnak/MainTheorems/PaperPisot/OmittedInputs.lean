import GelfondSarnak.PisotOrbits.Statements

/-!
# Character sums with the initially negative inputs omitted

The character estimates of the Pisot part of the paper (`master:C` (i), `c:pisot-character`,
`c:rank-character`, `c:ostrowski-character`, `c:quadratic-character`) sum over the `n` of an
interval and a progression, with the scores read at the inputs `P(n + j) + b_j`. The paper
omits the boundedly many `n` at which such an input is negative. The proved estimates
(`PisotNumeration.CCharScoreBound`) instead give every score the value `0` at negative inputs and keep
all `n`. This file proves that both conventions give the same estimate, and that a score may be
changed by an additive constant on the nonnegative inputs:

* `charScoreBoundOmitAt_of_at`: the estimate with the `n` having a negative input omitted,
  `CCharScoreBoundOmitAt`, from the estimate `PisotOrbits.CCharScoreBoundAt` over all `n`;
* `charScoreBoundAt_of_shift`: if `z = z' + d` on the nonnegative integers, the estimate for
  `z'` gives the estimate for `z` (the constant contributes the unimodular factor
  `e(d ∑_j θ_j)` once all inputs are nonnegative).

In both cases the two sums differ by the terms with `n` below a fixed `N₀`, which are bounded
independently of `X`; the exponent is replaced by `min c₂ 1`, so that this bounded difference is
absorbed by `X log⁶(2X) X^{-c₂ ‖D_z θ‖²} ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.PaperPisot

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotOrbits GelfondSarnak.Targets

/-! ## Elementary facts -/

/-- Every standard weight is bounded by `n + 1` at `n`. -/
theorem abs_weight_value_le (w : ArithmeticWeight) (n : ℕ) : |w.value n| ≤ (n : ℝ) + 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  cases w with
  | unit =>
    simp only [ArithmeticWeight.value]
    split_ifs
    · rw [abs_zero]; linarith
    · rw [abs_one]; linarith
  | prime =>
    simp only [ArithmeticWeight.value]
    split_ifs
    · rw [abs_one]; linarith
    · rw [abs_zero]; linarith
  | vonMangoldt =>
    simp only [ArithmeticWeight.value]
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have h2 := Real.log_le_self hn
    linarith
  | moebius =>
    simp only [ArithmeticWeight.value]
    have h : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    linarith
  | liouville =>
    simp only [ArithmeticWeight.value]
    have h : |((ArithmeticFunction.liouville n : ℤ) : ℝ)| ≤ 1 := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [ArithmeticFunction.liouville_apply hn0]
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
    linarith

theorem norm_eR_eq_one (t : ℝ) : ‖eR t‖ = 1 := by
  rw [eR, Complex.norm_exp]
  simp

theorem eR_add_eq (x y : ℝ) : eR (x + y) = eR x * eR y := by
  unfold eR
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A polynomial of positive degree with positive leading coefficient, integer valued on the
naturals, is nonnegative from some point on. -/
theorem intEval_nonneg_eventually {P : Polynomial ℚ} (hP : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 ≤ intEval P n := by
  set R : Polynomial ℝ := P.map (algebraMap ℚ ℝ)
  have hdeg' : 0 < R.degree := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hlc : 0 ≤ R.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective]
    simpa using (show (0 : ℝ) ≤ (P.leadingCoeff : ℝ) by exact_mod_cast hlead.le)
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hdeg' hlc).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop (0 : ℝ)))
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  simp only [Function.comp] at h2
  obtain ⟨m, hm⟩ := hP n
  have hI : intEval P n = m := by unfold intEval; rw [hm]; simp
  have hR : R.eval (n : ℝ) = (m : ℝ) := by
    simp only [R]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast, hm]; simp
  rw [hI]
  have : (0 : ℝ) ≤ (m : ℝ) := hR ▸ h2
  exact_mod_cast this

/-- Two finite sums whose terms agree, up to one unimodular factor, from `N₀` on differ by at
most twice the sum of the term bounds below `N₀`. -/
theorem norm_sum_le_of_eventually_eq {I : Finset ℕ} {t t' : ℕ → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    {N₀ : ℕ} (hev : ∀ n, N₀ ≤ n → t n = u * t' n) {B : ℕ → ℝ}
    (ht : ∀ n, ‖t n‖ ≤ B n) (ht' : ∀ n, ‖t' n‖ ≤ B n) :
    ‖∑ n ∈ I, t n‖ ≤ ‖∑ n ∈ I, t' n‖ + 2 * ∑ n ∈ Finset.range N₀, B n := by
  have hsplit : ∑ n ∈ I, t n = ∑ n ∈ I, (t n - u * t' n) + u * ∑ n ∈ I, t' n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h1 : ‖∑ n ∈ I, (t n - u * t' n)‖ ≤ ∑ n ∈ Finset.range N₀, 2 * B n := by
    calc ‖∑ n ∈ I, (t n - u * t' n)‖ ≤ ∑ n ∈ I, ‖t n - u * t' n‖ := norm_sum_le _ _
      _ = ∑ n ∈ I.filter (· < N₀), ‖t n - u * t' n‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs with h
          · rfl
          · rw [hev n (not_lt.1 h), sub_self, norm_zero]
      _ ≤ ∑ n ∈ Finset.range N₀, ‖t n - u * t' n‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
          intro n hn
          exact Finset.mem_range.2 (Finset.mem_filter.1 hn).2
      _ ≤ ∑ n ∈ Finset.range N₀, 2 * B n := by
          refine Finset.sum_le_sum fun n _ => ?_
          calc ‖t n - u * t' n‖ ≤ ‖t n‖ + ‖u * t' n‖ := norm_sub_le _ _
            _ = ‖t n‖ + ‖t' n‖ := by rw [norm_mul, hu, one_mul]
            _ ≤ 2 * B n := by linarith [ht n, ht' n]
  rw [hsplit]
  calc ‖∑ n ∈ I, (t n - u * t' n) + u * ∑ n ∈ I, t' n‖
      ≤ ‖∑ n ∈ I, (t n - u * t' n)‖ + ‖u * ∑ n ∈ I, t' n‖ := norm_add_le _ _
    _ ≤ ∑ n ∈ Finset.range N₀, 2 * B n + ‖∑ n ∈ I, t' n‖ := by
        rw [norm_mul, hu, one_mul]; linarith
    _ = ‖∑ n ∈ I, t' n‖ + 2 * ∑ n ∈ Finset.range N₀, B n := by
        rw [← Finset.mul_sum]; ring

/-- `1 ≤ X log⁶(2X) X^{-c ‖t‖²}` for `X ≥ 2` and `0 < c ≤ 1`. -/
theorem one_le_char_scale {X c t : ℝ} (hX : 2 ≤ X) (hc1 : c ≤ 1) :
    1 ≤ X * Real.log (2 * X) ^ 6 * X ^ (-(c * distZ t ^ 2)) := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hd0 : 0 ≤ distZ t := abs_nonneg _
  have hd1 : distZ t ≤ 1 / 2 := abs_sub_round t
  have hcd : c * distZ t ^ 2 ≤ 1 := by
    have : distZ t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hpow : X ^ (-1 : ℝ) ≤ X ^ (-(c * distZ t ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  rw [Real.rpow_neg_one] at hpow
  have hlog : 1 ≤ Real.log (2 * X) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hlog6 : 1 ≤ Real.log (2 * X) ^ 6 := one_le_pow₀ hlog
  have hZ : 0 ≤ X ^ (-(c * distZ t ^ 2)) := Real.rpow_nonneg hX0.le _
  calc (1 : ℝ) = X * X⁻¹ := (mul_inv_cancel₀ hX0.ne').symm
    _ ≤ X * X ^ (-(c * distZ t ^ 2)) := mul_le_mul_of_nonneg_left hpow hX0.le
    _ = X * 1 * X ^ (-(c * distZ t ^ 2)) := by ring
    _ ≤ X * Real.log (2 * X) ^ 6 * X ^ (-(c * distZ t ^ 2)) := by gcongr

/-- A bounded additive error is absorbed by the character bound after replacing the exponent
`c₂` by `min c₂ 1`. -/
theorem absorb_bounded_error {X C K c₂ t x y : ℝ} (hX : 2 ≤ X) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hxy : x ≤ y + K)
    (hy : y ≤ C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * distZ t ^ 2))) :
    x ≤ (C + K) * X * Real.log (2 * X) ^ 6 * X ^ (-(min c₂ 1 * distZ t ^ 2)) := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set G := X * Real.log (2 * X) ^ 6 * X ^ (-(min c₂ 1 * distZ t ^ 2)) with hG
  have hG1 : 1 ≤ G := one_le_char_scale hX (min_le_right _ _)
  have hmono : X ^ (-(c₂ * distZ t ^ 2)) ≤ X ^ (-(min c₂ 1 * distZ t ^ 2)) := by
    refine Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hy' : y ≤ C * G := by
    refine hy.trans ?_
    rw [hG]
    have : 0 ≤ C * X * Real.log (2 * X) ^ 6 := by positivity
    calc C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * distZ t ^ 2))
        ≤ C * X * Real.log (2 * X) ^ 6 * X ^ (-(min c₂ 1 * distZ t ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono this
      _ = C * (X * Real.log (2 * X) ^ 6 * X ^ (-(min c₂ 1 * distZ t ^ 2))) := by ring
  have hK' : K ≤ K * G := le_mul_of_one_le_right hK hG1
  calc x ≤ y + K := hxy
    _ ≤ C * G + K * G := add_le_add hy' hK'
    _ = (C + K) * X * Real.log (2 * X) ^ 6 * X ^ (-(min c₂ 1 * distZ t ^ 2)) := by
        rw [hG]; ring

/-! ## The estimate with the initially negative inputs omitted -/

open Classical in
/-- The estimate eq:main-pisot-character with a given exponent `c₂`, the `n` at which some input
`P(n + j) + b_j` (`j ∈ S`) is negative being omitted from the sum; otherwise the quantifiers of
`PisotOrbits.CCharScoreBoundAt`. -/
def CCharScoreBoundOmitAt (z : ℤ → ℤ) (Dz : ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (k : ℕ)
    (c₂ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
      1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q : Polynomial ℝ), Q.natDegree ≤ k →
        ∀ j₀ ∈ S,
          ‖∑ n ∈ (cut.indices ⌊X⌋₊).filter (fun n => ∀ j ∈ S, 0 ≤ intEval P (n + j) + b j),
              (w.value n : ℂ) *
                eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (z (intEval P (n + j) + b j) : ℝ))‖ ≤
            C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * distZ ((Dz : ℝ) * θ j₀) ^ 2))

/-- The estimate eq:main-pisot-character with the initially negative inputs omitted, for some
exponent `c₂ > 0`. -/
def CCharScoreBoundOmit (z : ℤ → ℤ) (Dz : ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (k : ℕ) :
    Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ CCharScoreBoundOmitAt z Dz P S k c₂

/-- The weight bound for one term of the character sum. -/
theorem norm_charTerm_le (w : ArithmeticWeight) (n : ℕ) (t : ℝ) :
    ‖(w.value n : ℂ) * eR t‖ ≤ (n : ℝ) + 1 := by
  rw [norm_mul, norm_eR_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_weight_value_le w n

/-- Omitting the `n` with a negative input: the estimate over all `n` gives the estimate over
the `n` whose inputs are all nonnegative, with the exponent `min c₂ 1`. -/
theorem charScoreBoundOmitAt_of_at {z : ℤ → ℤ} {Dz : ℕ} {P : Polynomial ℚ}
    (hP : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {S : Finset ℕ} {k : ℕ} {c₂ : ℝ} (H : CCharScoreBoundAt z Dz P S k c₂) :
    CCharScoreBoundOmitAt z Dz P S k (min c₂ 1) := by
  classical
  obtain ⟨C, hC0, hC⟩ := H
  obtain ⟨N₀, hN₀⟩ := intEval_nonneg_eventually hP hP1 hlead
  set K : ℝ := 2 * ∑ n ∈ Finset.range N₀, ((n : ℝ) + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C + K, by positivity, fun X hX w cut h1 h2 b θ Q hQ j₀ hj₀ => ?_⟩
  refine absorb_bounded_error hX hC0 hK0 ?_ (hC X hX w cut h1 h2 b θ Q hQ j₀ hj₀)
  rw [Finset.sum_filter]
  refine norm_sum_le_of_eventually_eq (u := 1) norm_one (N₀ := N₀) ?_
    (B := fun n => (n : ℝ) + 1) ?_ ?_
  · intro n hn
    have hcond : ∀ j ∈ S, 0 ≤ intEval P (n + j) + b j := fun j _ => by
      have := hN₀ (n + j) (by omega)
      have hb : (0 : ℤ) ≤ (b j : ℤ) := Int.natCast_nonneg _
      linarith
    split_ifs
    rw [one_mul]
  · intro n
    split_ifs
    · exact norm_charTerm_le w n _
    · rw [norm_zero]; positivity
  · intro n
    exact norm_charTerm_le w n _

/-- Omitting the `n` with a negative input, for the estimate with some exponent. -/
theorem charScoreBoundOmit_of_bound {z : ℤ → ℤ} {Dz : ℕ} {P : Polynomial ℚ}
    (hP : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {S : Finset ℕ} {k : ℕ} (H : CCharScoreBound z Dz P S k) : CCharScoreBoundOmit z Dz P S k := by
  obtain ⟨c₂, hc₂, H⟩ := H
  exact ⟨min c₂ 1, lt_min hc₂ one_pos, charScoreBoundOmitAt_of_at hP hP1 hlead H⟩

/-! ## Changing a score by a constant on the nonnegative inputs -/

/-- If `z = z' + d` on the nonnegative integers, the estimate for `z'` gives the estimate for
`z`, with the exponent `min c₂ 1`. -/
theorem charScoreBoundAt_of_shift {z z' : ℤ → ℤ} (d : ℤ) (hz : ∀ v : ℤ, 0 ≤ v → z v = z' v + d)
    {Dz : ℕ} {P : Polynomial ℚ} (hP : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {S : Finset ℕ} {k : ℕ} {c₂ : ℝ}
    (H : CCharScoreBoundAt z' Dz P S k c₂) : CCharScoreBoundAt z Dz P S k (min c₂ 1) := by
  obtain ⟨C, hC0, hC⟩ := H
  obtain ⟨N₀, hN₀⟩ := intEval_nonneg_eventually hP hP1 hlead
  set K : ℝ := 2 * ∑ n ∈ Finset.range N₀, ((n : ℝ) + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C + K, by positivity, fun X hX w cut h1 h2 b θ Q hQ j₀ hj₀ => ?_⟩
  refine absorb_bounded_error hX hC0 hK0 ?_ (hC X hX w cut h1 h2 b θ Q hQ j₀ hj₀)
  refine norm_sum_le_of_eventually_eq (u := eR ((d : ℝ) * ∑ j ∈ S, θ j))
    (norm_eR_eq_one _) (N₀ := N₀) ?_ (B := fun n => (n : ℝ) + 1)
    (fun n => norm_charTerm_le w n _) (fun n => norm_charTerm_le w n _)
  intro n hn
  have hsum : ∑ j ∈ S, θ j * (z (intEval P (n + j) + b j) : ℝ) =
      ∑ j ∈ S, θ j * (z' (intEval P (n + j) + b j) : ℝ) + (d : ℝ) * ∑ j ∈ S, θ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnn : 0 ≤ intEval P (n + j) + b j := by
      have := hN₀ (n + j) (by omega)
      have hb : (0 : ℤ) ≤ (b j : ℤ) := Int.natCast_nonneg _
      linarith
    rw [hz _ hnn]
    push_cast
    ring
  rw [hsum, ← add_assoc, eR_add_eq]
  ring

end GelfondSarnak.MainTheorems.PaperPisot
