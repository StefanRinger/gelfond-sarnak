import GelfondSarnak.Power.PhaseKernel

/-! # A proved finite first derivative test via summation by parts -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open scoped BigOperators

/-- Paper: b:sp-analytic. The exact finite summation-by-parts identity retains both endpoints. -/
theorem finite_phase_summation_by_parts (z kernel : ℕ → ℂ) (L : ℕ)
    (hstep : ∀ n ≤ L, z n = (z n - z (n + 1)) * kernel n) :
    ∑ n ∈ Finset.range (L + 1), z n =
      z 0 * kernel 0 - z (L + 1) * kernel L +
        ∑ n ∈ Finset.range L, z (n + 1) * (kernel (n + 1) - kernel n) := by
  induction L with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Finset.range_zero, Finset.sum_empty, add_zero]
    have h := hstep 0 (by omega)
    linear_combination h
  | succ L ih =>
    have hold := ih (fun n hn => hstep n (by omega))
    have hlast := hstep (L + 1) (by omega)
    rw [Finset.sum_range_succ (f := z), Finset.sum_range_succ (f := fun n =>
      z (n + 1) * (kernel (n + 1) - kernel n)), hold]
    linear_combination hlast

/-- Paper: b:sp-analytic. A bounded summand pays only the kernel endpoints and its finite variation.
-/
theorem norm_phase_sum_le_variation (z kernel : ℕ → ℂ) (L : ℕ)
    (hnorm : ∀ n ≤ L + 1, ‖z n‖ ≤ 1)
    (hstep : ∀ n ≤ L, z n = (z n - z (n + 1)) * kernel n) :
    ‖∑ n ∈ Finset.range (L + 1), z n‖ ≤
      ‖kernel 0‖ + ‖kernel L‖ + ∑ n ∈ Finset.range L, ‖kernel (n + 1) - kernel n‖ := by
  rw [finite_phase_summation_by_parts z kernel L hstep]
  have hend0 : ‖z 0 * kernel 0‖ ≤ ‖kernel 0‖ := by
    rw [norm_mul]
    nlinarith [hnorm 0 (by omega), norm_nonneg (kernel 0)]
  have hendL : ‖z (L + 1) * kernel L‖ ≤ ‖kernel L‖ := by
    rw [norm_mul]
    nlinarith [hnorm (L + 1) le_rfl, norm_nonneg (kernel L)]
  have hmid : ‖∑ n ∈ Finset.range L, z (n + 1) * (kernel (n + 1) - kernel n)‖ ≤
      ∑ n ∈ Finset.range L, ‖kernel (n + 1) - kernel n‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro n hn
    rw [norm_mul]
    have h := hnorm (n + 1) (by have := Finset.mem_range.mp hn; omega)
    nlinarith [norm_nonneg (kernel (n + 1) - kernel n)]
  have hends := (norm_sub_le (z 0 * kernel 0) (z (L + 1) * kernel L)).trans
    (add_le_add hend0 hendL)
  exact (norm_add_le _ _).trans (add_le_add hends hmid)

/-- Paper: b:sp-analytic. The total kernel variation is uniformly controlled for either monotonicity
direction. -/
theorem phaseKernel_variation_bound (u : ℕ → ℝ) (L : ℕ) {gap : ℝ} (hgap : 0 < gap)
    (hu : ∀ n ≤ L, gap ≤ u n ∧ u n ≤ 1 / 2)
    (hmono : MonotoneOn u (Set.Icc 0 L) ∨ AntitoneOn u (Set.Icc 0 L)) :
    ∑ n ∈ Finset.range L, ‖phaseKernel (u (n + 1)) - phaseKernel (u n)‖ ≤
      Real.pi / 8 * (1 / gap) := by
  have hpos (n : ℕ) (hn : n ≤ L) : 0 < u n := hgap.trans_le (hu n hn).1
  rcases hmono with hmono | hmono
  · have hsum : (∑ n ∈ Finset.range L, ‖phaseKernel (u (n + 1)) - phaseKernel (u n)‖) ≤
        ∑ n ∈ Finset.range L, Real.pi / 8 * (1 / u n - 1 / u (n + 1)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_range.mp hn
      exact norm_phaseKernel_sub_le (hpos n (by omega))
        (hmono ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)) (hu (n + 1) (by omega)).2
    rw [← Finset.mul_sum, Finset.sum_range_sub'] at hsum
    have hinv := one_div_le_one_div_of_le hgap (hu 0 (by omega)).1
    have hlast : 0 ≤ 1 / u L := le_of_lt (one_div_pos.mpr (hpos L le_rfl))
    nlinarith [Real.pi_pos]
  · have hsum : (∑ n ∈ Finset.range L, ‖phaseKernel (u (n + 1)) - phaseKernel (u n)‖) ≤
        ∑ n ∈ Finset.range L, Real.pi / 8 * (1 / u (n + 1) - 1 / u n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_range.mp hn
      rw [norm_sub_rev]
      exact norm_phaseKernel_sub_le (hpos (n + 1) (by omega))
        (hmono ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)) (hu n (by omega)).2
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun n => 1 / u n) L] at hsum
    have hinv := one_div_le_one_div_of_le hgap (hu L le_rfl).1
    have hfirst : 0 ≤ 1 / u 0 := le_of_lt (one_div_pos.mpr (hpos 0 (by omega)))
    nlinarith [Real.pi_pos]

/-- Paper: b:sp-analytic. The first derivative sum bound is proved from the original monotone phase
increments. -/
theorem first_derivative_sum_bound (P : ℕ → ℝ) (L : ℕ) {gap : ℝ} (hgap : 0 < gap)
    (hinc : ∀ n ≤ L, gap ≤ P (n + 1) - P n ∧ P (n + 1) - P n ≤ 1 / 2)
    (hmono : MonotoneOn (fun n => P (n + 1) - P n) (Set.Icc 0 L) ∨
      AntitoneOn (fun n => P (n + 1) - P n) (Set.Icc 0 L)) :
    ‖∑ n ∈ Finset.range (L + 1), e (P n)‖ ≤ 1 / gap := by
  let u := fun n => P (n + 1) - P n
  have hstep (n : ℕ) (hn : n ≤ L) :
      e (P n) = (e (P n) - e (P (n + 1))) * phaseKernel (u n) := by
    have hden := phaseKernel_denominator_ne_zero (hgap.trans_le (hinc n hn).1) (hinc n hn).2
    have he : e (P (n + 1)) = e (P n) * e (u n) := by
      rw [← e_add]
      congr 1
      dsimp only [u]
      ring
    rw [he]
    unfold phaseKernel
    change 1 - e (u n) ≠ 0 at hden
    field_simp [hden]
  have hnorm := norm_phase_sum_le_variation (fun n => e (P n)) (fun n => phaseKernel (u n)) L
    (fun n hn => by rw [norm_e]) hstep
  have hvar := phaseKernel_variation_bound u L hgap hinc hmono
  have hend0 := norm_phaseKernel_le (hgap.trans_le (hinc 0 (by omega)).1) (hinc 0 (by omega)).2
  have hendL := norm_phaseKernel_le (hgap.trans_le (hinc L le_rfl).1) (hinc L le_rfl).2
  have hinv0 : 1 / (4 * u 0) ≤ 1 / (4 * gap) :=
    one_div_le_one_div_of_le (by positivity) (by dsimp only [u]; nlinarith [(hinc 0 (by omega)).1])
  have hinvL : 1 / (4 * u L) ≤ 1 / (4 * gap) :=
    one_div_le_one_div_of_le (by positivity) (by dsimp only [u]; nlinarith [(hinc L le_rfl).1])
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hrecip : 0 ≤ 1 / gap := (one_div_pos.mpr hgap).le
  have hsmall : Real.pi / 8 * (1 / gap) ≤ 1 / (2 * gap) := by
    calc
      Real.pi / 8 * (1 / gap) ≤ (4 : ℝ) / 8 * (1 / gap) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpi (by norm_num)) hrecip
      _ = 1 / (2 * gap) := by ring
  have heq : 1 / (4 * gap) + 1 / (4 * gap) + 1 / (2 * gap) = 1 / gap := by ring
  change ‖∑ n ∈ Finset.range (L + 1), e (P n)‖ ≤ _
  have h0 : ‖phaseKernel (u 0)‖ ≤ 1 / (4 * gap) := hend0.trans hinv0
  have hL : ‖phaseKernel (u L)‖ ≤ 1 / (4 * gap) := hendL.trans hinvL
  linarith

end GelfondSarnak.PowerTransfer
