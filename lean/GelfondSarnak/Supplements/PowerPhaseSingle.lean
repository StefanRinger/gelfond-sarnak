import GelfondSarnak.Supplements.PowerPhaseTypes
import GelfondSarnak.Supplements.LogProgressions
import GelfondSarnak.Power.SingleAsymptotic

/-!
# Paper: `b:power-phase-single`

Lemma `b:power-phase-single` (Single shifted powers), `appendices/integer-laws.tex`:

* Integers: from `PowerTransfer.power_phase_single_unweighted` (eventual bound `2 X^{1-δ₁}`,
  uniform in the amplitude band and in the intervals), with the trivial bound below the
  threshold.
* Primes: the common weight transfer (`Arithmetic.common_weight_transfer`, Prop.
  `a:weight-transfer`) with the Type-I and Type-II estimates of `PowerPhaseTypes.lean` gives
  `≪ X^{1-κ/16} log^6(2X)`, hence `≪ X^{1-δ}/log X` for `δ ≤ κ/32`.

The final `δ = min(δ₁, κ/32)` depends only on `c`.
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped BigOperators

namespace GelfondSarnak.Supplements

open PowerTransfer

/-- Paper: `b:power-phase-single`, proof (primes). For large `X`, the prime sum is at most
`204800 · 4 · X · X^{-κ/16} · log^6(2X)`. -/
theorem pp_prime_bound {c : ℝ} (hc : 1 < c) (hnon : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (α j : ℝ) (hα : α ≠ 0) :
    ∀ᶠ X : ℝ in atTop, ∀ I : Arithmetic.SummationInterval X,
      ‖∑ p ∈ I.indices.filter Nat.Prime, ppPhase c α j p‖ ≤
        204800 * 4 * X * X ^ (-(ppKappa c / 16)) * Real.log (2 * X) ^ 6 := by
  filter_upwards [eventually_ge_atTop (3 : ℝ), pp_typeI hc hnon α j hα,
    pp_typeII hc hnon α j hα] with X hX hI hII
  intro I
  have hXone : 1 ≤ X := by linarith
  have hκ := ppKappa_pos c
  have hκle := ppKappa_le c
  have hU : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hXone (by norm_num)
  have hE : X ^ (-1 / 4 : ℝ) ≤ X ^ (-(ppKappa c / 16)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
  have hE1 : X ^ (-(ppKappa c / 16)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hXone (by linarith)
  have h := (Arithmetic.common_weight_transfer hX hU le_rfl hE hE1 (by norm_num)
    (fun n => (norm_ppPhase c α j n).le) hI hII).2 .prime (by decide) I
  have hsum : Arithmetic.weightedIntervalSum (ppPhase c α j) I .prime =
      ∑ p ∈ I.indices.filter Nat.Prime, ppPhase c α j p := by
    unfold Arithmetic.weightedIntervalSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Targets.ArithmeticWeight.value]
    split_ifs <;> simp
  rw [← hsum]
  exact h

/-- Paper: `b:power-phase-single` (Single shifted powers). Fix a nonintegral `c > 1`. There is
`δ > 0` depending only on `c` such that for every real `j`:
`|∑_{n ∈ I} e(α (n + j)^c)| ≪_{c,j} X^{1-δ}` uniformly for `X^{-1/5} ≤ |α| ≤ X^{1/5}` and
`I ⊆ [X, 2X)`, and `|∑_{p ∈ I} e(α (p + j)^c)| ≪_{c,j,α} X^{1-δ}/log X` for fixed `α ≠ 0`. -/
theorem powerPhaseSingleStatement_holds : PowerPhaseSingleStatement := by
  intro c hc hcz
  have hnon : c ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, hz⟩
    exact hcz z hz.symm
  obtain ⟨δ₁, hδ₁, hint⟩ := power_phase_single_unweighted hc hnon
  have hκ := ppKappa_pos c
  have hκle := ppKappa_le c
  set δ := min δ₁ (ppKappa c / 32) with hδ
  have hδpos : 0 < δ := lt_min hδ₁ (by positivity)
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδκ : δ ≤ ppKappa c / 32 := min_le_right _ _
  have hδle1 : δ ≤ 1 := hδκ.trans (by linarith)
  refine ⟨δ, hδpos, fun j => ⟨?_, ?_⟩⟩
  · -- integers
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hint j)
    refine ⟨3 + |X₀|, by positivity, ?_⟩
    intro X hX2 α hαl hαu I
    have hX : 0 < X := by linarith
    have hXone : 1 ≤ X := by linarith
    have hXδ : 1 ≤ X ^ (1 - δ) := Real.one_le_rpow hXone (by linarith)
    have hC : (0 : ℝ) ≤ 3 + |X₀| := by positivity
    by_cases hXX₀ : X₀ ≤ X
    · by_cases hne : I.indices.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
        positivity
      have hsum : ∑ n ∈ I.indices, e (α * ((n : ℝ) + j) ^ c) =
          intervalSum (I.indices.min' hne : ℤ) (I.indices.max' hne + 1 - I.indices.min' hne)
            (fun y : ℤ => e (α * ((y : ℝ) + j) ^ c)) := by
        rw [← pp_sum_eq_intervalSum I.indices I.orderConnected hne]
        apply Finset.sum_congr rfl
        intro n _
        simp only [Int.cast_natCast]
      rw [hsum]
      have ha := I.lower _ (Finset.min'_mem _ hne)
      have hb := I.upper _ (Finset.max'_mem _ hne)
      have hLc := pp_length_cast I.indices hne
      have h := hX₀ X hXX₀ α (I.indices.min' hne : ℤ) _ (by rw [Int.cast_natCast]; exact ha)
        (by rw [Int.cast_natCast, hLc]; linarith) hαl hαu
      have hpow : X ^ (1 - δ₁) ≤ X ^ (1 - δ) :=
        Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
      calc _ ≤ 2 * X ^ (1 - δ₁) := h
        _ ≤ 2 * X ^ (1 - δ) := by linarith
        _ ≤ (3 + |X₀|) * X ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg X₀]) (by linarith)
    · have hXlt : X < X₀ := lt_of_not_ge hXX₀
      calc ‖∑ n ∈ I.indices, e (α * ((n : ℝ) + j) ^ c)‖ ≤ I.indices.card :=
            pp_norm_sum_le_card _ _ (fun n => (norm_e _).le)
        _ ≤ X + 1 := pp_card_le hX.le I
        _ ≤ (3 + |X₀|) * 1 := by have := le_abs_self X₀; linarith
        _ ≤ (3 + |X₀|) * X ^ (1 - δ) := mul_le_mul_of_nonneg_left hXδ hC
  · -- primes
    intro α hα
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (pp_prime_bound hc hnon α j hα)
    obtain ⟨X₂, _, hX₂⟩ := exists_logTwo_rpow_le 7 (ppKappa c / 32) (by norm_num)
      (by positivity)
    set X₃ := max (max X₁ X₂) 2 with hX₃
    have hX₃2 : 2 ≤ X₃ := le_max_right _ _
    have hlogX₃ : 0 < Real.log X₃ := Real.log_pos (by linarith)
    have hC : 0 ≤ (X₃ + 1) * Real.log X₃ := by positivity
    refine ⟨819200 + (X₃ + 1) * Real.log X₃, by positivity, ?_⟩
    intro X hX2 I
    have hX : 0 < X := by linarith
    have hXone : 1 ≤ X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have hXδ : 1 ≤ X ^ (1 - δ) := Real.one_le_rpow hXone (by linarith)
    change ‖∑ p ∈ I.indices.filter Nat.Prime, ppPhase c α j p‖ ≤ _
    rw [le_div_iff₀ hlogX]
    by_cases hXX₃ : X₃ ≤ X
    · have h1 := hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXX₃) I
      have h2 := hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXX₃)
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      have hlog2 : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX (by linarith)
      have hlog2pos : 0 < Real.log (2 * X) := lt_of_lt_of_le hlogX hlog2
      have hXexp : X * X ^ (-(ppKappa c / 16)) * X ^ (ppKappa c / 32) ≤ X ^ (1 - δ) := by
        have heq : X * X ^ (-(ppKappa c / 16)) * X ^ (ppKappa c / 32) =
            X ^ (1 - ppKappa c / 32) := by
          rw [show (1 - ppKappa c / 32 : ℝ) = 1 + -(ppKappa c / 16) + ppKappa c / 32 by ring,
            Real.rpow_add hX, Real.rpow_add hX, Real.rpow_one]
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
      have hXk : 0 ≤ X ^ (-(ppKappa c / 16)) := Real.rpow_nonneg hX.le _
      calc ‖∑ p ∈ I.indices.filter Nat.Prime, ppPhase c α j p‖ * Real.log X
          ≤ (204800 * 4 * X * X ^ (-(ppKappa c / 16)) * Real.log (2 * X) ^ 6) * Real.log X :=
            mul_le_mul_of_nonneg_right h1 hlogX.le
        _ ≤ (204800 * 4 * X * X ^ (-(ppKappa c / 16)) * Real.log (2 * X) ^ 6) *
            Real.log (2 * X) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = 819200 * (X * X ^ (-(ppKappa c / 16))) * Real.log (2 * X) ^ 7 := by ring
        _ ≤ 819200 * (X * X ^ (-(ppKappa c / 16))) * X ^ (ppKappa c / 32) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 819200 * (X * X ^ (-(ppKappa c / 16)) * X ^ (ppKappa c / 32)) := by ring
        _ ≤ 819200 * X ^ (1 - δ) := mul_le_mul_of_nonneg_left hXexp (by norm_num)
        _ ≤ (819200 + (X₃ + 1) * Real.log X₃) * X ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have hXlt : X < X₃ := lt_of_not_ge hXX₃
      have hcard : ‖∑ p ∈ I.indices.filter Nat.Prime, ppPhase c α j p‖ ≤ X + 1 := by
        refine (pp_norm_sum_le_card _ _ (fun n => (norm_ppPhase c α j n).le)).trans ?_
        refine le_trans ?_ (pp_card_le hX.le I)
        exact_mod_cast Finset.card_filter_le _ _
      have hlogle : Real.log X ≤ Real.log X₃ := Real.log_le_log hX hXlt.le
      calc ‖∑ p ∈ I.indices.filter Nat.Prime, ppPhase c α j p‖ * Real.log X
          ≤ (X₃ + 1) * Real.log X₃ :=
            mul_le_mul (by linarith) hlogle hlogX.le (by linarith)
        _ ≤ (819200 + (X₃ + 1) * Real.log X₃) * 1 := by linarith
        _ ≤ (819200 + (X₃ + 1) * Real.log X₃) * X ^ (1 - δ) :=
            mul_le_mul_of_nonneg_left hXδ (by positivity)

end GelfondSarnak.Supplements
