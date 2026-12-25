import GelfondSarnak.Arithmetic.TypeI

/-! Elementary square counting for the first Liouville term. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- The positive squares up to `N` inject into the positive square roots up to `sqrt N`. -/
theorem positiveSquares_card_le (N : ℕ) :
    ((Finset.Icc 1 N).filter IsSquare).card ≤ Nat.sqrt N := by
  classical
  have hcard : ((Finset.Icc 1 N).filter IsSquare).card ≤ (Finset.Icc 1 (Nat.sqrt N)).card := by
    apply Finset.card_le_card_of_injOn Nat.sqrt
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn, hsquare⟩
      have hnpositive : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
      exact Finset.mem_Icc.mpr ⟨by have := Nat.sqrt_pos.mpr hnpositive; omega,
        Nat.sqrt_le_sqrt (Finset.mem_Icc.mp hn).2⟩
    · intro a ha b hb heq
      rcases (Finset.mem_filter.mp ha).2 with ⟨u, hu⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨v, hv⟩
      rw [hu, hv, Nat.sqrt_eq, Nat.sqrt_eq] at heq
      simpa only [hu, hv, heq]
  simpa using hcard

/-- Paper: a:weight-transfer.
The positive-square arithmetic function has total mass at most the real square root. -/
theorem squareIndicator_norm_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖(squareIndicator : ArithmeticFunction ℂ) n‖) ≤
      Real.sqrt (N : ℝ) := by
  classical
  have heq : (∑ n ∈ Finset.Icc 1 N, ‖(squareIndicator : ArithmeticFunction ℂ) n‖) =
      (((Finset.Icc 1 N).filter IsSquare).card : ℝ) := by
    have hcard : (((Finset.Icc 1 N).filter IsSquare).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, if IsSquare n then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hcard]
    apply Finset.sum_congr rfl
    intro n hn
    have hnzero : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    change ‖((if n = 0 then 0 else if IsSquare n then 1 else 0 : ℤ) : ℂ)‖ = _
    by_cases hsquare : IsSquare n <;> simp [hnzero, hsquare]
  rw [heq]
  exact (by exact_mod_cast positiveSquares_card_le N :
    (((Finset.Icc 1 N).filter IsSquare).card : ℝ) ≤ (Nat.sqrt N : ℝ)).trans
      Real.nat_sqrt_le_real_sqrt

/-- Paper: a:weight-transfer.
A coarse square-counting bound suffices at the transfer's prescribed cutoff. -/
theorem lowMobius_square_convolution_bound {X U : ℝ} (hX : 1 ≤ X) (hU : 0 ≤ U)
    (interval : SummationInterval X) (f : ℕ → ℂ) (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ interval.indices,
      (lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        (squareIndicator : ArithmeticFunction ℂ)) n * f n‖ ≤ U * Real.sqrt (2 * X) := by
  classical
  rw [interval_convolution_sum hX]
  let N := ⌊2 * X⌋₊
  have hNle : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hinner (m : ℕ) :
      ‖∑ n ∈ Finset.Icc 1 N,
          lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m *
            (squareIndicator : ArithmeticFunction ℂ) n *
            (if m * n ∈ interval.indices then f (m * n) else 0)‖ ≤
        if (m : ℝ) ≤ U then Real.sqrt (2 * X) else 0 := by
    by_cases hm : (m : ℝ) ≤ U
    · rw [if_pos hm]
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 N,
            ‖lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m *
              (squareIndicator : ArithmeticFunction ℂ) n *
                (if m * n ∈ interval.indices then f (m * n) else 0)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖(squareIndicator : ArithmeticFunction ℂ) n‖ := by
          apply Finset.sum_le_sum
          intro n _
          rw [norm_mul, norm_mul]
          have hA := (norm_lowerPart_le U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m).trans
            (norm_moebius_le_one m)
          have hf : ‖if m * n ∈ interval.indices then f (m * n) else (0 : ℂ)‖ ≤ 1 := by
            split_ifs
            · exact bounded _
            · simp
          exact (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (norm_nonneg _) hA) (norm_nonneg _)).trans
              (mul_le_of_le_one_right (norm_nonneg _) hf)
        _ ≤ Real.sqrt (N : ℝ) := squareIndicator_norm_sum_le N
        _ ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt hNle
    · simp [hm, lowerPart_eq_zero_of_lt U _ m (lt_of_not_ge hm)]
  change ‖∑ m ∈ Finset.Icc 1 N, _‖ ≤ _
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 N,
        lowerPart U (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m *
          (squareIndicator : ArithmeticFunction ℂ) n *
          (if m * n ∈ interval.indices then f (m * n) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 N, if (m : ℝ) ≤ U then Real.sqrt (2 * X) else 0 :=
      Finset.sum_le_sum (fun m _ => hinner m)
    _ = (((Finset.Icc 1 N).filter (fun m : ℕ => (m : ℝ) ≤ U)).card : ℝ) * Real.sqrt (2 * X) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (⌊U⌋₊ : ℝ) * Real.sqrt (2 * X) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hsubset : (Finset.Icc 1 N).filter (fun m : ℕ => (m : ℝ) ≤ U) ⊆ Finset.Icc 1 ⌊U⌋₊ := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm, hmU⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, Nat.le_floor hmU⟩
      exact_mod_cast (by simpa using Finset.card_le_card hsubset :
        ((Finset.Icc 1 N).filter (fun m : ℕ => (m : ℝ) ≤ U)).card ≤ ⌊U⌋₊)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hU) (Real.sqrt_nonneg _)

/-- The prescribed saving is large enough to absorb the coarse square count. -/
theorem square_count_absorbed {X U E : ℝ} (hX : 1 ≤ X)
    (hU : U ≤ X ^ (1 / 4 : ℝ)) (hE : X ^ (-1 / 4 : ℝ) ≤ E) :
    U * Real.sqrt (2 * X) ≤ 2 * X * E := by
  have hXpos : 0 < X := by linarith
  have hsqrt : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hXpos.le]
  calc
    _ ≤ X ^ (1 / 4 : ℝ) * Real.sqrt (2 * X) :=
      mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg _)
    _ ≤ X ^ (1 / 4 : ℝ) * (2 * Real.sqrt X) :=
      mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hXpos.le _)
    _ = 2 * X * X ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hfirst := Real.rpow_add hXpos (1 / 4 : ℝ) (1 / 2 : ℝ)
      have hsecond := Real.rpow_add hXpos (1 : ℝ) (-1 / 4 : ℝ)
      norm_num at hfirst hsecond
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)

end
end Arithmetic
end GelfondSarnak
