import GelfondSarnak.AutomaticOrbits.Statements
import GelfondSarnak.Transfer.PolynomialWeightProgressions
import GelfondSarnak.Transfer.PolynomialDyadicSummation
import GelfondSarnak.Transfer.PolynomialDyadicCuts
import GelfondSarnak.Transfer.PolynomialDyadicBookkeeping
import GelfondSarnak.Transfer.WindowArithmeticConnection
import GelfondSarnak.Transfer.PolynomialArithmeticNorm
import GelfondSarnak.Transfer.PolynomialJointArithmetic
import GelfondSarnak.Transfer.OuterPowerSaving

/-!
# The arithmetic closing of `b:z1-comparison`

Paper: `appendices/integer-automata.tex`, §`b:comparison-reduction` and the paragraph
"Closing the comparison".

This file contains the purely arithmetic part of the proof of Proposition `b:z1-comparison`:

* generic lemmas: dyadic completion on `[1, X]` with shifts that are polynomially large in the top
  scale (`cmp_dyadic_closing`), the five weights on a dyadic block from Type-I/II estimates
  (`cmp_block_of_bilinear`), and Type II from row correlations off a bad set of pairs;
* the telescoping of `∏ A_a − ∏ V_{A_a}` into products `fdProduct` with exactly one balanced factor;
* the scalar part in degree at least two, which is the digit-weight estimate
  `Transfer.exists_polynomial_weight_progression_estimates` (one base, one position, the additive
  shift `b` as a polynomially large constant coefficient);
* the reduction `zOneComparison_of_leaves` of `ZOneComparisonStatement` to two statements:
  `CmpSelCorrelationStatement` (Type-I sums and Type-II row correlations of the telescoped
  automatic products) and `CmpScalarAffineBilinearStatement` (Type-I/II estimates for an active
  scalar digit character along an affine input).

The two statements are hypotheses of the `…_of` theorems below; they are proved in
`AutomaticOrbits/CompareFinal.lean`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Arithmetic Transfer

/-! ## Generic analytic lemmas -/

/-- The character `eR` is the character `e` (copy of `PisotNumeration.eR_eq_e`, to avoid importing
`PisotNumeration.CAperPhase`). -/
theorem cmp_eR_eq_e (t : ℝ) : eR t = e t := by
  rw [eR, e_eq_exp]
  congr 1
  push_cast
  ring

/-- A power of `1 + log (2X)` is absorbed by any positive power of `X`. -/
theorem cmp_log_pow_le {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X → (1 + Real.log (2 * X)) ^ m ≤ K * X ^ ε := by
  set δ : ℝ := min 1 (ε / (m + 1)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hmδ : (m : ℝ) * δ ≤ ε := by
    have h1 : δ ≤ ε / (m + 1) := min_le_right _ _
    have h2 : (m : ℝ) * δ ≤ (m + 1) * δ := by nlinarith
    have h3 : ((m : ℝ) + 1) * δ ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    linarith
  refine ⟨(1 + 2 / δ) ^ m, by positivity, ?_⟩
  intro X hX
  have hX0 : 0 ≤ X := by linarith
  have hXδ : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ.le
  have hlog : Real.log (2 * X) ≤ (2 * X) ^ δ / δ :=
    Real.log_le_rpow_div (by linarith) hδ
  have hpow2 : (2 * X) ^ δ ≤ 2 * X ^ δ := by
    rw [Real.mul_rpow (by norm_num) hX0]
    have : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hX0 _)
  have hbase : 1 + Real.log (2 * X) ≤ (1 + 2 / δ) * X ^ δ := by
    have h1 : Real.log (2 * X) ≤ 2 * X ^ δ / δ :=
      hlog.trans (div_le_div_of_nonneg_right hpow2 hδ.le)
    have h2 : 2 * X ^ δ / δ = (2 / δ) * X ^ δ := by ring
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log (2 * X) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
    linarith
  calc (1 + Real.log (2 * X)) ^ m ≤ ((1 + 2 / δ) * X ^ δ) ^ m :=
        pow_le_pow_left₀ hlog0 hbase m
    _ = (1 + 2 / δ) ^ m * (X ^ δ) ^ m := mul_pow _ _ _
    _ = (1 + 2 / δ) ^ m * X ^ ((m : ℝ) * δ) := by
        rw [← Real.rpow_mul_natCast hX0, mul_comm δ]
    _ ≤ (1 + 2 / δ) ^ m * X ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hX hmδ

/-- The global progression sum is the exact sum of its residue-filtered dyadic blocks
(copy of `Transfer.globalWeightedSum_eq_originalDyadicCuts` for an arbitrary sequence). -/
theorem cmp_cutSum_eq_dyadic (g : ℕ → ℂ) (cut : ProgressionCut) (w : ArithmeticWeight)
    (N : ℕ) :
    ∑ n ∈ cut.indices N, (w.value n : ℂ) * g n =
      ∑ k ∈ dyadicLevels N, progressionWeightedIntervalSum g (originalDyadicCut cut N k) w
        cut.modulus (cut.residue : ZMod cut.modulus) := by
  symm
  simp only [progressionWeightedIntervalSum, originalDyadicCut_residue_indices]
  apply Finset.sum_fiberwise_of_maps_to
  intro n hn
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))

/-- Trivial bound for a global progression sum of a sequence bounded by one. -/
theorem cmp_cutSum_trivial (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (cut : ProgressionCut)
    (w : ArithmeticWeight) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ n ∈ cut.indices N, (w.value n : ℂ) * g n‖ ≤ (N : ℝ) * (1 + Real.log (2 * N)) := by
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc ‖∑ n ∈ cut.indices N, (w.value n : ℂ) * g n‖
      ≤ ∑ n ∈ cut.indices N, ‖(w.value n : ℂ) * g n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ cut.indices N, (1 + Real.log (2 * N)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hnReal : (n : ℝ) ≤ 2 * (N : ℝ) := by
          have : (n : ℝ) ≤ N := by exact_mod_cast hnN
          linarith
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hg n)).trans
          (norm_arithmeticWeight_le_log hNreal w n hnReal)
    _ = ((cut.indices N).card : ℝ) * (1 + Real.log (2 * N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (1 + Real.log (2 * N)) := by
        apply mul_le_mul_of_nonneg_right _
          (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith); linarith)
        have hcard : (cut.indices N).card ≤ N := by
          calc (cut.indices N).card ≤ (Finset.Icc 1 N).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = N := by simp
        exact_mod_cast hcard

/-- Paper: `b:z1-comparison`, last paragraph of "Closing the comparison". Dyadic completion
on `[1, X]` for a family of sequences bounded by one whose parameters have a size that is
polynomially large in the top scale `X`. Blocks below `√X` are estimated trivially; at each
remaining dyadic scale `X'` the size is at most `X'^{3B}`. -/
theorem cmp_dyadic_closing {ι : Type*} (g : ι → ℕ → ℂ) (size : ι → ℝ)
    (hg : ∀ i n, ‖g i n‖ ≤ 1) {B η C X₀ : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hC : 0 ≤ C)
    (hblock : ∀ X : ℝ, X₀ ≤ X → ∀ i, size i ≤ X ^ (3 * B) →
      ∀ (interval : SummationInterval X) (d : ℕ) [NeZero d] (r : ZMod d)
        (w : ArithmeticWeight),
        ‖progressionWeightedIntervalSum (g i) interval w d r‖ ≤ C * X ^ (1 - η)) :
    ∃ η' C' : ℝ, 0 < η' ∧ (∀ X : ℝ, 2 ≤ X → ∀ i, size i ≤ X ^ B →
      ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * g i n‖ ≤ C' * X ^ (1 - η')) ∧
      0 ≤ C' := by
  set η₁ : ℝ := min η (1 / 4) with hη₁def
  have hη₁ : 0 < η₁ := lt_min hη (by norm_num)
  have hη₁le : η₁ ≤ 1 / 4 := min_le_right _ _
  have hη₁η : η₁ ≤ η := min_le_left _ _
  set s : ℝ := 1 - η₁ with hsdef
  have hs : 3 / 4 ≤ s := by rw [hsdef]; linarith
  have hsOne : s ≤ 1 := by rw [hsdef]; linarith
  set X₁ : ℝ := max X₀ 2 with hX₁def
  have hX₁two : 2 ≤ X₁ := le_max_right _ _
  obtain ⟨K, hK, hKbound⟩ := cmp_log_pow_le (show 0 < η₁ / 2 by positivity) 1
  -- constant for small top scales
  set K₀ : ℝ := X₁ ^ 2 * (1 + Real.log (2 * X₁ ^ 2)) with hK₀def
  have hK₀ : 0 ≤ K₀ := by
    have : (1 : ℝ) ≤ 2 * X₁ ^ 2 := by nlinarith
    have := Real.log_nonneg this
    positivity
  set C₁ : ℝ := polynomialDyadicConstant * (C + 2 * K) with hC₁def
  have hC₁ : 0 ≤ C₁ := mul_nonneg polynomialDyadicConstant_pos.le (by positivity)
  refine ⟨η₁ / 2, K₀ + C₁, by positivity, ?_, by linarith⟩
  intro X hX i hi w cut
  set N : ℕ := ⌊X⌋₊ with hNdef
  have hX0 : 0 ≤ X := by linarith
  have hNle : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hNlt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hNtwo : 2 ≤ N := by
    rw [hNdef]; exact Nat.le_floor (by exact_mod_cast hX)
  have hNone : 1 ≤ N := by omega
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hNtwo
  have hXpow : 1 ≤ X ^ (1 - η₁ / 2) := Real.one_le_rpow (by linarith) (by linarith)
  by_cases hsmall : (N : ℝ) < X₁ ^ 2
  · -- the whole sum is trivially bounded by a constant
    have htriv := cmp_cutSum_trivial (g i) (hg i) cut w N hNone
    have hbound : (N : ℝ) * (1 + Real.log (2 * N)) ≤ K₀ := by
      rw [hK₀def]
      apply mul_le_mul hsmall.le _ (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith); linarith) (by positivity)
      have : Real.log (2 * N) ≤ Real.log (2 * X₁ ^ 2) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    calc _ ≤ K₀ := htriv.trans hbound
      _ ≤ K₀ * X ^ (1 - η₁ / 2) := le_mul_of_one_le_right hK₀ hXpow
      _ ≤ (K₀ + C₁) * X ^ (1 - η₁ / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · replace hsmall := not_lt.mp hsmall
    rw [cmp_cutSum_eq_dyadic]
    set W : ℝ := 1 + Real.log (2 * N) with hWdef
    have hW : 0 ≤ W := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith); rw [hWdef]; linarith
    have hsum := dyadic_sum_of_large_block_saving N hNone s C W hs hsOne hC hW
      (fun k => progressionWeightedIntervalSum (g i) (originalDyadicCut cut N k) w
        cut.modulus (cut.residue : ZMod cut.modulus))
      (by
        intro k hk _
        have hscale := dyadic_scale_bounds N hNone k hk
        have hNZ : NeZero cut.modulus := ⟨by have := cut.modulus_pos; omega⟩
        apply progression_interval_trivial_bound hscale.1 hW
        intro n hn
        have hn' := (Finset.mem_filter.mp hn).2.1
        have hnReal : (n : ℝ) ≤ 2 * (N : ℝ) := by
          have : (n : ℝ) ≤ N := by exact_mod_cast hn'
          linarith
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hg i n)).trans
          (norm_arithmeticWeight_le_log (by linarith) w n hnReal))
      (by
        intro k hk hlarge
        have hscale := dyadic_scale_bounds N hNone k hk
        set Xk : ℝ := (2 : ℝ) ^ k with hXkdef
        have hXkpos : 0 < Xk := by positivity
        have hrootX₁ : X₁ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (N : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num] at hsmall
          exact (pow_le_pow_iff_left₀ (by linarith) (Real.rpow_nonneg (by linarith) _)
            (by norm_num)).mp hsmall
        have hXk₁ : X₁ ≤ Xk := hrootX₁.trans hlarge
        have hXk₀ : X₀ ≤ Xk := (le_max_left _ _).trans hXk₁
        have hXktwo : 2 ≤ Xk := hX₁two.trans hXk₁
        -- the shift size at this scale
        have hNsq : (N : ℝ) ≤ Xk ^ 2 := by
          have h := mul_self_le_mul_self (Real.rpow_nonneg (by linarith) _) hlarge
          rw [← Real.rpow_add (by linarith)] at h
          norm_num at h
          nlinarith [h]
        have hXbound : X ≤ 2 * Xk ^ 2 := by nlinarith
        have hsize : size i ≤ Xk ^ (3 * B) := by
          calc size i ≤ X ^ B := hi
            _ ≤ (2 * Xk ^ 2) ^ B := Real.rpow_le_rpow hX0 hXbound hB
            _ = 2 ^ B * (Xk ^ (2 : ℝ)) ^ B := by
                rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_two]
            _ = 2 ^ B * Xk ^ (2 * B) := by
                rw [← Real.rpow_mul hXkpos.le]
            _ ≤ Xk ^ B * Xk ^ (2 * B) := by
                apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXkpos.le _)
                exact Real.rpow_le_rpow (by norm_num) hXktwo hB
            _ = Xk ^ (3 * B) := by
                rw [← Real.rpow_add hXkpos]; ring_nf
        have hNZ : NeZero cut.modulus := ⟨by have := cut.modulus_pos; omega⟩
        have h := hblock Xk hXk₀ i hsize (originalDyadicCut cut N k) cut.modulus
          (cut.residue : ZMod cut.modulus) w
        refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hsdef]; linarith))
    have hlogW : W ≤ K * X ^ (η₁ / 2) := by
      have h := hKbound X (by linarith)
      rw [pow_one] at h
      have : Real.log (2 * N) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
      rw [hWdef]; linarith
    have hNs : (N : ℝ) ^ s ≤ X ^ s := Real.rpow_le_rpow (by linarith) hNle (by linarith)
    have hXs : X ^ s ≤ X ^ (1 - η₁ / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hsdef]; linarith)
    have hsplit : X ^ s * X ^ (η₁ / 2) = X ^ (1 - η₁ / 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; rw [hsdef]; ring
    have hXη : 1 ≤ X ^ (η₁ / 2) := Real.one_le_rpow (by linarith) (by positivity)
    refine hsum.trans ?_
    calc polynomialDyadicConstant * (C + 2 * W) * (N : ℝ) ^ s
        ≤ polynomialDyadicConstant * (C * X ^ (η₁ / 2) + 2 * (K * X ^ (η₁ / 2))) * X ^ s := by
          apply mul_le_mul _ hNs (Real.rpow_nonneg (by linarith) _) (by
            apply mul_nonneg polynomialDyadicConstant_pos.le; positivity)
          apply mul_le_mul_of_nonneg_left _ polynomialDyadicConstant_pos.le
          have : C ≤ C * X ^ (η₁ / 2) := le_mul_of_one_le_right hC hXη
          linarith
      _ = C₁ * (X ^ s * X ^ (η₁ / 2)) := by rw [hC₁def]; ring
      _ = C₁ * X ^ (1 - η₁ / 2) := by rw [hsplit]
      _ ≤ (K₀ + C₁) * X ^ (1 - η₁ / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- Paper: `b:z1-comparison`, "Closing the comparison" (Proposition `a:weight-transfer`).
Type-I/II estimates uniform in a linear phase give all five weights on every subinterval of
`[X, 2X)` and every progression, with the logarithmic loss absorbed. -/
theorem cmp_block_of_bilinear {c ρ C : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4) (hρ : 0 < ρ)
    (hρ4 : ρ ≤ 1 / 4) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 3 ≤ X → ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
      (∀ θ : ℝ, TypeIEstimate X (X ^ c) (X ^ (-ρ)) C (fun n => g n * e (θ * (n : ℝ)))) →
      (∀ θ : ℝ, TypeIIEstimate X (X ^ c) (X ^ (-ρ)) C (fun n => g n * e (θ * (n : ℝ)))) →
      ∀ (interval : SummationInterval X) (d : ℕ) [NeZero d] (r : ZMod d)
        (w : ArithmeticWeight),
        ‖progressionWeightedIntervalSum g interval w d r‖ ≤ K * X ^ (1 - ρ / 2) := by
  obtain ⟨L, hL, hLbound⟩ := cmp_log_pow_le (show 0 < ρ / 2 by positivity) 6
  refine ⟨204800 * C * (1 + L), by positivity, ?_⟩
  intro X hX g hg typeI typeII interval d hd r w
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hU : 1 ≤ X ^ c := Real.one_le_rpow hX1 hc.le
  have hUX : X ^ c ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hc4
  have hE : X ^ (-1 / 4 : ℝ) ≤ X ^ (-ρ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hEupper : X ^ (-ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have h := common_weight_transfer_progressions hX hU hUX hE hEupper hC hg typeI typeII
    interval d r
  have hsplit : X * X ^ (-ρ) * X ^ (ρ / 2) = X ^ (1 - ρ / 2) := by
    have hXpos : 0 < X := by linarith
    calc X * X ^ (-ρ) * X ^ (ρ / 2) = X ^ (1 : ℝ) * X ^ (-ρ) * X ^ (ρ / 2) := by
          rw [Real.rpow_one]
      _ = X ^ ((1 : ℝ) + -ρ + ρ / 2) := by
          rw [Real.rpow_add hXpos, Real.rpow_add hXpos]
      _ = X ^ (1 - ρ / 2) := by congr 1; ring
  have hlog6 : Real.log (2 * X) ^ 6 ≤ L * X ^ (ρ / 2) := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
    exact (pow_le_pow_left₀ hlog (by linarith) 6).trans (hLbound X hX1)
  have hXρ : 1 ≤ X ^ (ρ / 2) := Real.one_le_rpow hX1 (by positivity)
  have hbase : 0 ≤ X * X ^ (-ρ) := mul_nonneg hX0 (Real.rpow_nonneg hX0 _)
  by_cases hw : w = .unit
  · subst hw
    calc _ ≤ C * X * X ^ (-ρ) := h.1
      _ ≤ 204800 * C * (1 + L) * (X * X ^ (-ρ) * X ^ (ρ / 2)) := by
          have : C * X * X ^ (-ρ) = C * (X * X ^ (-ρ)) * 1 := by ring
          rw [this]
          have h1 : C ≤ 204800 * C * (1 + L) := by nlinarith
          calc C * (X * X ^ (-ρ)) * 1 ≤ (204800 * C * (1 + L)) * (X * X ^ (-ρ)) * X ^ (ρ / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 hbase) hXρ zero_le_one
                  (by positivity)
            _ = _ := by ring
      _ = _ := by rw [hsplit]
  · calc _ ≤ 204800 * C * X * X ^ (-ρ) * Real.log (2 * X) ^ 6 := h.2 w hw
      _ ≤ 204800 * C * X * X ^ (-ρ) * (L * X ^ (ρ / 2)) :=
          mul_le_mul_of_nonneg_left hlog6 (by positivity)
      _ ≤ 204800 * C * (1 + L) * (X * X ^ (-ρ) * X ^ (ρ / 2)) := by
          have : 204800 * C * X * X ^ (-ρ) * (L * X ^ (ρ / 2)) =
              204800 * C * L * (X * X ^ (-ρ) * X ^ (ρ / 2)) := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
      _ = _ := by rw [hsplit]

/-- Paper: `b:z1-comparison` (norm transfer of `b:digital-estimate`). Type-II correlations
with a power saving off a bad set of pairs of relative density `X^{-ρ}` give the genuine
Type-II estimate with saving `X^{-ρ/2}`. -/
theorem cmp_typeII_of_correlation {X U ρ D : ℝ} (hX : 1 ≤ X) (hD : 0 ≤ D)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hpairs : ∀ (interval : SummationInterval X) (Mb Y : ℕ),
      1 ≤ Mb → 1 ≤ Y → U / 2 < (Mb : ℝ) → U / 2 < (Y : ℝ) →
      X / 4 < (Mb : ℝ) * (Y : ℝ) → (Mb : ℝ) * (Y : ℝ) < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ D * (Mb : ℝ) ^ 2 * X ^ (-ρ) ∧
        ∀ m₁ ∈ Finset.Ico Mb (2 * Mb), ∀ m₂ ∈ Finset.Ico Mb (2 * Mb), (m₁, m₂) ∉ bad →
          ‖rowCorrelation (Finset.Ico Y (2 * Y))
            (productCutoffKernel g (interval.indices : Set ℕ)) m₁ m₂‖ ≤
            D * (Y : ℝ) * X ^ (-ρ)) :
    TypeIIEstimate X U (X ^ (-(ρ / 2))) (D + D) g := by
  have hX0 : 0 ≤ X := by linarith
  have hsq : (X ^ (-(ρ / 2))) ^ 2 = X ^ (-ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]; congr 1; push_cast; ring
  apply typeIIEstimate_of_original_correlation_bounds g (Real.rpow_nonneg hX0 _) hD hD hg
  intro interval Mb Y hM hY hMU hYU hXY hYX
  obtain ⟨bad, hbad, hgood⟩ := hpairs interval Mb Y hM hY hMU hYU hXY hYX
  refine ⟨bad, ?_, ?_⟩
  · rw [hsq]; linarith [hbad]
  · intro m₁ hm₁ m₂ hm₂ hnot
    rw [hsq]
    exact hgood m₁ hm₁ m₂ hm₂ hnot


/-! ## The concrete sequences of `b:z1-comparison` -/

section Concrete

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a) {S : Fin t → Type}
  [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] {M : ∀ a, Automaton (q a) (S a)}
  (F : ∀ a, ResetFrame (M a))

/-- Paper: §`b:comparison-reduction`. A telescoped term of `∏ A_a − ∏ V_{A_a}` (one balanced
factor in the base `sel`, every other factor ordinary or structured), normalized by one half
and multiplied by the polynomial phase `e(Q(n))`. -/
def cmpSelSeq (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (P : Polynomial ℚ) (b : Fin t → ℤ) (Q : Polynomial ℝ) (n : ℕ) : ℂ :=
  (1 / 2 : ℂ) * fdProduct hq F sel structured o P b n * e (Q.eval (n : ℝ))

/-- An ordinary output is bounded by one. -/
theorem cmp_norm_lsdOutput_le {q : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (A : Automaton q S) (hq : 2 ≤ q) (o : S → ℂ) (ho : ∀ s, ‖o s‖ ≤ 1) (y : ℕ) :
    ‖A.lsdOutput hq o y‖ ≤ 1 := ho _

/-- A structured output is bounded by one. -/
theorem cmp_norm_structured_le {q : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {A : Automaton q S} (F : ResetFrame A) (hq : 2 ≤ q) (o : S → ℂ)
    (ho : ∀ s, ‖o s‖ ≤ 1) (y : ℕ) : ‖autStructuredMean F hq o y‖ ≤ 1 :=
  F.norm_paddedWordMean_le hq _ o 1 ho _

/-- `‖fdProduct‖ ≤ 2` for output rows of modulus at most one. -/
theorem cmp_norm_fdProduct_le (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (P : Polynomial ℚ) (b : Fin t → ℤ) (n : ℕ) :
    ‖fdProduct hq F sel structured o P b n‖ ≤ 2 := by
  unfold fdProduct
  split_ifs
  · rw [norm_mul, norm_prod]
    have h1 : ‖autBalanced (F sel) (hq sel) (o sel) (intEval P n + b sel).toNat‖ ≤ 2 := by
      unfold autBalanced
      refine (norm_sub_le _ _).trans ?_
      have := cmp_norm_lsdOutput_le (M sel) (hq sel) (o sel) (ho sel)
        (intEval P n + b sel).toNat
      have := cmp_norm_structured_le (F sel) (hq sel) (o sel) (ho sel)
        (intEval P n + b sel).toNat
      linarith
    have h2 : ∏ a ∈ Finset.univ.erase sel,
        ‖(if structured a then autStructuredMean (F a) (hq a) (o a) (intEval P n + b a).toNat
          else (M a).lsdOutput (hq a) (o a) (intEval P n + b a).toNat)‖ ≤ 1 := by
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro a _
      split_ifs
      · exact cmp_norm_structured_le (F a) (hq a) (o a) (ho a) _
      · exact cmp_norm_lsdOutput_le (M a) (hq a) (o a) (ho a) _
    calc _ ≤ 2 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
          (by norm_num)
      _ = 2 := by norm_num
  · simp

/-- The telescoped selected sequence is bounded by one. -/
theorem cmp_norm_selSeq_le (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (P : Polynomial ℚ) (b : Fin t → ℤ) (Q : Polynomial ℝ)
    (n : ℕ) : ‖cmpSelSeq hq F sel structured o P b Q n‖ ≤ 1 := by
  unfold cmpSelSeq
  rw [norm_mul, norm_mul, norm_e, mul_one]
  have := cmp_norm_fdProduct_le hq F sel structured o ho P b n
  have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h]; linarith

/-- Multiplying by a linear phase is a change of the twist. -/
theorem cmp_selSeq_mul_phase (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (P : Polynomial ℚ) (b : Fin t → ℤ) (Q : Polynomial ℝ) (θ : ℝ) :
    (fun n => cmpSelSeq hq F sel structured o P b Q n * e (θ * (n : ℝ))) =
      cmpSelSeq hq F sel structured o P b (Q + Polynomial.C θ * Polynomial.X) := by
  funext n
  simp only [cmpSelSeq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, e_add]
  ring

end Concrete

/-- The degree of a twist after adding a linear phase. -/
theorem cmp_natDegree_add_linear {Q : Polynomial ℝ} {k : ℕ} (hQ : Q.natDegree ≤ k) (θ : ℝ) :
    (Q + Polynomial.C θ * Polynomial.X).natDegree ≤ max k 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le_max hQ ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le)

/-- Paper: §`b:comparison-reduction`, "Telescope first". -/
theorem cmp_telescope {t : ℕ} (A V : Fin t → ℂ) :
    ∏ a, A a - ∏ a, V a =
      ∑ sel, (A sel - V sel) * ∏ a ∈ Finset.univ.erase sel, (if sel < a then V a else A a) := by
  have key : ∀ i : Fin t, ∏ a ∈ Finset.univ.erase i, (if i < a then V a else A a) =
      (∏ j ∈ Finset.univ.filter (· < i), A j) * ∏ j ∈ Finset.univ.filter (i < ·), V j := by
    intro i
    have hsplit : Finset.univ.erase i =
        Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      exact lt_asymm h1 h2
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [not_lt.mpr ha.le]
    · apply Finset.prod_congr rfl
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [ha]
  have h := Finset.prod_add_ordered Finset.univ V (fun i => A i - V i)
  simp only [add_sub_cancel] at h
  rw [h, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [key i]
  ring


/-- Paper: `b:z1-comparison`, scalar clause. An active scalar digit character at the shifted
input, with its zero extension and the twist `e(Q(n))`. -/
def cmpScalarSeq (q : ℕ) (wt : ℕ → ℝ) (P : Polynomial ℚ) (b : ℤ) (Q : Polynomial ℝ)
    (n : ℕ) : ℂ :=
  digitCharZ q wt (intEval P n + b) * e (Q.eval (n : ℝ))

theorem cmp_norm_scalarSeq_le (q : ℕ) (wt : ℕ → ℝ) (P : Polynomial ℚ) (b : ℤ)
    (Q : Polynomial ℝ) (n : ℕ) : ‖cmpScalarSeq q wt P b Q n‖ ≤ 1 := by
  unfold cmpScalarSeq digitCharZ
  rw [norm_mul, norm_e, mul_one]
  split_ifs
  · rw [norm_digitCharacter]
  · simp

theorem cmp_scalarSeq_mul_phase (q : ℕ) (wt : ℕ → ℝ) (P : Polynomial ℚ) (b : ℤ)
    (Q : Polynomial ℝ) (θ : ℝ) :
    (fun n => cmpScalarSeq q wt P b Q n * e (θ * (n : ℝ))) =
      cmpScalarSeq q wt P b (Q + Polynomial.C θ * Polynomial.X) := by
  funext n
  simp only [cmpScalarSeq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, e_add]
  ring

/-! ## The intermediate statements -/

/-- Paper: §`b:comparison-reduction`, output of the reduction to local data ("We prove
cancellation on every interval `J` of the inner variable from the product cutoffs, of length
`O(Y)`, in the Type II case off `O(M² X^{-δ})` pairs").

For every telescoped term `cmpSelSeq` (selected base `sel`, every other factor ordinary or
structured according to `structured`) the Type-I sums at all multipliers `m ≤ U²`, `U = X^c`,
and all Type-II row correlations over the complete box, off a bad set of pairs of density
`X^{-ρ}`, have a power saving. The constants precede the scale, the shifts `|b_a| ≤ X^{B₀}`,
the output rows (modulus at most one, invariant under the zero step), the twist of degree at
most `k`, the intervals and the boxes. The bad set may depend on all of them. -/
def CmpSelCorrelationStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
  ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)),
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ, ∀ (sel : Fin t) (structured : Fin t → Bool),
  ∃ c ρ D X₀ : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < ρ ∧ 0 ≤ D ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
    ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
    ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
      TypeIEstimate X (X ^ c) (X ^ (-ρ)) D (cmpSelSeq hq F sel structured o P b Q) ∧
      ∀ (interval : SummationInterval X) (Mb Y : ℕ), 1 ≤ Mb → 1 ≤ Y →
        X ^ c / 2 < (Mb : ℝ) → X ^ c / 2 < (Y : ℝ) →
        X / 4 < (Mb : ℝ) * (Y : ℝ) → (Mb : ℝ) * (Y : ℝ) < 2 * X →
        ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ D * (Mb : ℝ) ^ 2 * X ^ (-ρ) ∧
          ∀ m₁ ∈ Finset.Ico Mb (2 * Mb), ∀ m₂ ∈ Finset.Ico Mb (2 * Mb), (m₁, m₂) ∉ bad →
            ‖rowCorrelation (Finset.Ico Y (2 * Y))
              (productCutoffKernel (cmpSelSeq hq F sel structured o P b Q)
                (interval.indices : Set ℕ)) m₁ m₂‖ ≤ D * (Y : ℝ) * X ^ (-ρ)

/-- Paper: `b:z1-comparison` on one dyadic block `[X, 2X)`: all five weights, every
subinterval and every progression, for every telescoped term. -/
def CmpSelBlockStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
  ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)),
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ, ∀ (sel : Fin t) (structured : Fin t → Bool),
  ∃ η C X₀ : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
    ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
    ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
    ∀ (interval : SummationInterval X) (d : ℕ) [NeZero d] (r : ZMod d)
      (w : ArithmeticWeight),
      ‖progressionWeightedIntervalSum (cmpSelSeq hq F sel structured o P b Q) interval w d r‖ ≤
        C * X ^ (1 - η)

/-- Paper: `b:z1-comparison`, scalar clause, for affine inputs (§`b:affine-models`): Type-I/II
estimates uniform in the shift `|b| ≤ X^{B₀}` and the twist of degree at most `k`. -/
def CmpScalarAffineBilinearStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
  ∀ P : Polynomial ℚ, IntegerValued P → P.natDegree = 1 → 0 < P.leadingCoeff →
  ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ,
  ∃ c ρ C X₀ : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 1 ≤ C ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ → ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
      TypeIEstimate X (X ^ c) (X ^ (-ρ)) C (cmpScalarSeq q wt P b Q) ∧
      TypeIIEstimate X (X ^ c) (X ^ (-ρ)) C (cmpScalarSeq q wt P b Q)

/-- Paper: `b:z1-comparison`, scalar clause, on one dyadic block. -/
def CmpScalarBlockStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ,
  ∃ η C X₀ : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ → ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
    ∀ (interval : SummationInterval X) (d : ℕ) [NeZero d] (r : ZMod d)
      (w : ArithmeticWeight),
      ‖progressionWeightedIntervalSum (cmpScalarSeq q wt P b Q) interval w d r‖ ≤
        C * X ^ (1 - η)

/-! ## The reduction chain -/

/-- Paper: "Closing the comparison", Type-I/II part. -/
theorem cmpSelBlock_of_correlation (h : CmpSelCorrelationStatement) : CmpSelBlockStatement := by
  intro t q hq hind S _ _ M F P hPint hdeg hlc B₀ hB₀ k sel structured
  obtain ⟨c, ρ, D, X₀, hc, hc4, hρ, hD, hest⟩ :=
    h t q hq hind S M F P hPint hdeg hlc B₀ hB₀ (max k 1) sel structured
  set ρ' : ℝ := min (ρ / 2) (1 / 4) with hρ'def
  have hρ' : 0 < ρ' := lt_min (by positivity) (by norm_num)
  have hρ'4 : ρ' ≤ 1 / 4 := min_le_right _ _
  have hρ'2 : ρ' ≤ ρ / 2 := min_le_left _ _
  set C' : ℝ := max 1 (D + D) with hC'def
  have hC' : 1 ≤ C' := le_max_left _ _
  obtain ⟨K, hK, hKbound⟩ := cmp_block_of_bilinear hc hc4 hρ' hρ'4 hC'
  refine ⟨ρ' / 2, K, max X₀ 3, by positivity, hK.le, ?_⟩
  intro X hX b hb o ho hzero Q hQ interval d hd r w
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX0 : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hXnn : 0 ≤ X := by linarith
  apply hKbound X hX3 _ (cmp_norm_selSeq_le hq F sel structured o ho P b Q)
  · intro θ
    rw [cmp_selSeq_mul_phase]
    have := (hest X hX0 b hb o ho hzero _ (cmp_natDegree_add_linear hQ θ)).1
    exact typeIEstimate_mono_original_parameters hXnn (Real.rpow_nonneg hXnn _) le_rfl
      (Real.rpow_nonneg hXnn _)
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) hD
      ((le_max_right 1 (D + D)).trans' (by linarith)) this
  · intro θ
    rw [cmp_selSeq_mul_phase]
    have h2 := cmp_typeII_of_correlation hX1 hD _
      (cmp_norm_selSeq_le hq F sel structured o ho P b _)
      (hest X hX0 b hb o ho hzero _ (cmp_natDegree_add_linear hQ θ)).2
    exact typeIIEstimate_mono_original_parameters (Real.rpow_nonneg hXnn _)
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (le_max_right _ _) h2


/-- One base, one position: the global data for the scalar clause. -/
def cmpScalarData (q : ℕ) (hq : 2 ≤ q) (k : ℕ) : GlobalData where
  bases :=
    { count := 1
      count_pos := le_rfl
      base := fun _ => q
      base_ge_two := fun _ => hq
      distinct := fun a b _ => Subsingleton.elim a b }
  positionCount := fun _ => 1
  positionCount_pos := fun _ => le_rfl
  twistDegree := max k 1
  twistDegree_pos := le_max_right _ _

/-- The shifted real polynomial `P + b` of the scalar clause. -/
def cmpShiftedPoly (P : Polynomial ℚ) (b : ℤ) : Polynomial ℝ :=
  P.map (Rat.castHom ℝ) + Polynomial.C (b : ℝ)

theorem cmp_floor_shiftedPoly {P : Polynomial ℚ} (hP : IntegerValued P) (b : ℤ) (n : ℕ) :
    Int.floor ((cmpShiftedPoly P b).eval (n : ℝ)) = intEval P n + b := by
  obtain ⟨m, hm⟩ := hP n
  have heval : (cmpShiftedPoly P b).eval (n : ℝ) = ((m + b : ℤ) : ℝ) := by
    simp only [cmpShiftedPoly, Polynomial.eval_add, Polynomial.eval_intCast,
      Polynomial.eval_natCast_map, hm, map_intCast]
    push_cast; ring
  rw [heval, Int.floor_intCast, intEval, hm, Int.floor_intCast]

/-- The digit-weight phase of the single-base data is the scalar sequence. -/
theorem cmp_digitWeightPhase_eq (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (wt : ℕ → ℝ)
    {P : Polynomial ℚ} (hP : IntegerValued P) (b : ℤ) (Q : Polynomial ℝ) :
    digitWeightGlobalPhase (cmpScalarData q hq k) (cmpShiftedPoly P b).eval (fun _ _ => 0)
      (fun _ _ => wt) Q = cmpScalarSeq q wt P b Q := by
  funext n
  simp only [digitWeightGlobalPhase, cmpScalarSeq, digitCharZ, nonnegativeArgument,
    Nat.add_zero, cmp_floor_shiftedPoly hP]
  have hcard : Fintype.card (OriginalMergeLabel (cmpScalarData q hq k)) = 1 := by
    simp only [OriginalMergeLabel, Fintype.card_sigma]
    rfl
  by_cases hpos : 0 ≤ intEval P n + b
  · have hall : ∀ (a : Fin (cmpScalarData q hq k).bases.count)
        (j : Fin ((cmpScalarData q hq k).positionCount a)), 0 ≤ intEval P n + b :=
      fun _ _ => hpos
    rw [if_pos hall, if_pos hpos]
    have hconst : ∀ x : OriginalMergeLabel (cmpScalarData q hq k),
        digitCharacter ((cmpScalarData q hq k).bases.base x.fst) wt (intEval P n + b).toNat =
          digitCharacter q wt (intEval P n + b).toNat := fun _ => rfl
    simp only [hconst]
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one, mul_comm]
  · have hnot : ¬ ∀ (a : Fin (cmpScalarData q hq k).bases.count)
        (j : Fin ((cmpScalarData q hq k).positionCount a)), 0 ≤ intEval P n + b :=
      fun h => hpos (h ⟨0, by simp [cmpScalarData]⟩ ⟨0, by simp [cmpScalarData]⟩)
    rw [if_neg hnot, if_neg hpos, zero_mul]

/-- Paper: `b:z1-comparison`, scalar clause in degree at least two. This is the digit-weight
estimate of the coefficient-uniform digital estimate (`b:sp-pol` with one position and the shift
`b` as the constant coefficient, `|b| ≤ X^{B₀}`). -/
theorem cmpScalarBlock_deg_two (q : ℕ) (hq : 2 ≤ q) (wt : ℕ → ℝ) (hw0 : wt 0 = 0)
    (hΓ : 0 < carryDefect q wt) (P : Polynomial ℚ) (hPint : IntegerValued P)
    (hdeg : 2 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) (B₀ : ℝ) (hB₀ : 0 < B₀) (k : ℕ) :
    ∃ η C X₀ : ℝ, 0 < η ∧ 0 ≤ C ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ → ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
      ∀ (interval : SummationInterval X) (d : ℕ) [NeZero d] (r : ZMod d)
        (w : ArithmeticWeight),
        ‖progressionWeightedIntervalSum (cmpScalarSeq q wt P b Q) interval w d r‖ ≤
          C * X ^ (1 - η) := by
  set data := cmpScalarData q hq k with hdata
  let star : Fin data.bases.count := ⟨0, by simp [data, cmpScalarData]⟩
  let ref : Fin (data.positionCount star) := ⟨0, by simp [data, cmpScalarData]⟩
  have hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star) := by
    intro a ha
    have h1 := a.isLt
    have h2 := star.isLt
    change a.val < 1 at h1
    change star.val < 1 at h2
    exact absurd (Fin.ext (by omega)) ha
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have hlcR : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlc
  obtain ⟨b0, hb0, _, hcommon⟩ := exists_polynomial_weight_progression_estimates data
    P.natDegree hdeg star ref hindep hp hpdvd (P.leadingCoeff : ℝ) (B₀ + 1) hlcR
  obtain ⟨ε, gain, C, hε, _, hgain, hgain8, hC, hev⟩ := hcommon b0 hb0 le_rfl
  set Γ := carryDefect q wt with hΓdef
  have hΓ2 : Γ ≤ 2 := carryDefect_le_two q wt
  set cstar : ℝ := ∑ i ∈ Finset.range P.natDegree, |(P.coeff i : ℝ)| with hcstar
  have hev2 : ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ (P.leadingCoeff : ℝ) ≤ X ^ ε ∧ cstar + 1 ≤ X :=
    (eventually_ge_atTop 1).and (((tendsto_rpow_atTop hε).eventually
      (eventually_ge_atTop _)).and (eventually_ge_atTop _))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hev.and hev2)
  set η : ℝ := gain * Γ / 2 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨K, hK, hKbound⟩ := cmp_log_pow_le hη 6
  refine ⟨η, 204800 * C * (1 + K), X₀, hη, by positivity, ?_⟩
  intro X hX b hb Q hQ interval d hd r w
  obtain ⟨hest, hX1, hlcX, hcX⟩ := hX₀ X hX
  have hXnn : 0 ≤ X := by linarith
  set P' := cmpShiftedPoly P b with hP'def
  have hP'deg : P'.natDegree = P.natDegree := by
    rw [hP'def, cmpShiftedPoly, Polynomial.natDegree_add_C, Polynomial.natDegree_map]
  have hcoeff : ∀ i, P'.coeff i = (P.coeff i : ℝ) + if i = 0 then (b : ℝ) else 0 := by
    intro i
    rw [hP'def, cmpShiftedPoly, Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C]
    rfl
  have hP'lead : P'.coeff P.natDegree = (P.leadingCoeff : ℝ) := by
    rw [hcoeff, if_neg (by omega), add_zero]; rfl
  have hP'coef : ∀ i < P.natDegree, |P'.coeff i| ≤ X ^ (B₀ + 1) := by
    intro i hi
    rw [hcoeff]
    have hci : |(P.coeff i : ℝ)| ≤ cstar :=
      Finset.single_le_sum (f := fun i => |(P.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hi)
    have hXB : 1 ≤ X ^ B₀ := Real.one_le_rpow hX1 hB₀.le
    have hsplit : X ^ (B₀ + 1) = X ^ B₀ * X := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    rw [hsplit]
    calc |(P.coeff i : ℝ) + if i = 0 then (b : ℝ) else 0|
        ≤ |(P.coeff i : ℝ)| + |if i = 0 then (b : ℝ) else 0| := abs_add_le _ _
      _ ≤ cstar + X ^ B₀ := by
          apply add_le_add hci
          split_ifs
          · exact hb
          · simp only [abs_zero]; exact (zero_le_one.trans hXB)
      _ ≤ X ^ B₀ * X := by nlinarith
  have hmain := hest P' hP'deg (by rw [hP'lead]) (by rw [hP'lead]; exact hlcX) hP'coef
    (fun _ _ => 0)
    (fun a x y _ => by
      apply Fin.ext
      have h1 := x.isLt
      have h2 := y.isLt
      change x.val < 1 at h1
      change y.val < 1 at h2
      omega)
    (fun _ _ => by simp only [Nat.cast_zero]; exact Real.rpow_nonneg hXnn _) Q
    (hQ.trans (le_max_left _ _)) (fun _ _ => wt) (fun _ _ => hw0) interval d r
  have heq : digitWeightGlobalPhase data P'.eval (fun _ _ => 0) (fun _ _ => wt) Q =
      cmpScalarSeq q wt P b Q := cmp_digitWeightPhase_eq q hq k wt hPint b Q
  have hΓeq : carryDefect (data.bases.base star) wt = Γ := rfl
  have hexp : -gain * Γ = -(2 * η) := by rw [hηdef]; ring
  obtain ⟨hunit, hnonunit⟩ := hmain
  rw [heq, hΓeq, hexp] at hunit
  simp only [heq, hΓeq, hexp] at hnonunit
  have hsplit : X * X ^ (-(2 * η)) * X ^ η = X ^ (1 - η) := by
    have hXpos : 0 < X := by linarith
    calc X * X ^ (-(2 * η)) * X ^ η = X ^ (1 : ℝ) * X ^ (-(2 * η)) * X ^ η := by
          rw [Real.rpow_one]
      _ = X ^ ((1 : ℝ) + -(2 * η) + η) := by rw [Real.rpow_add hXpos, Real.rpow_add hXpos]
      _ = X ^ (1 - η) := by congr 1; ring
  have hXη : 1 ≤ X ^ η := Real.one_le_rpow hX1 hη.le
  have hbase : 0 ≤ X * X ^ (-(2 * η)) := mul_nonneg hXnn (Real.rpow_nonneg hXnn _)
  by_cases hw : w = .unit
  · subst hw
    calc _ ≤ C * X * X ^ (-(2 * η)) := hunit
      _ = C * (X * X ^ (-(2 * η))) * 1 := by ring
      _ ≤ (204800 * C * (1 + K)) * (X * X ^ (-(2 * η))) * X ^ η :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hbase) hXη zero_le_one
            (by positivity)
      _ = _ := by rw [mul_assoc, hsplit]
  · have hlog6 : Real.log (2 * X) ^ 6 ≤ K * X ^ η := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
      exact (pow_le_pow_left₀ hlog (by linarith) 6).trans (hKbound X hX1)
    calc _ ≤ 204800 * C * X * X ^ (-(2 * η)) * Real.log (2 * X) ^ 6 := hnonunit w hw
      _ ≤ 204800 * C * X * X ^ (-(2 * η)) * (K * X ^ η) :=
          mul_le_mul_of_nonneg_left hlog6 (by positivity)
      _ = (204800 * C * K) * (X * X ^ (-(2 * η)) * X ^ η) := by ring
      _ ≤ (204800 * C * (1 + K)) * (X * X ^ (-(2 * η)) * X ^ η) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
      _ = _ := by rw [hsplit]


/-- Paper: `b:z1-comparison`, scalar clause on dyadic blocks, in every degree. -/
theorem cmpScalarBlock_of_affine (h : CmpScalarAffineBilinearStatement) :
    CmpScalarBlockStatement := by
  intro q hq wt hw0 hΓ P hPint hdeg hlc B₀ hB₀ k
  rcases Nat.lt_or_ge P.natDegree 2 with hlt | hge
  · have hdeg1 : P.natDegree = 1 := by omega
    obtain ⟨c, ρ, C, X₀, hc, hc4, hρ, hρ4, hC, hest⟩ :=
      h q hq wt hw0 hΓ P hPint hdeg1 hlc B₀ hB₀ (max k 1)
    obtain ⟨K, hK, hKbound⟩ := cmp_block_of_bilinear hc hc4 hρ hρ4 hC
    refine ⟨ρ / 2, K, max X₀ 3, by positivity, hK.le, ?_⟩
    intro X hX b hb Q hQ interval d hd r w
    have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
    have hX0 : X₀ ≤ X := (le_max_left _ _).trans hX
    apply hKbound X hX3 _ (cmp_norm_scalarSeq_le q wt P b Q)
    · intro θ
      rw [cmp_scalarSeq_mul_phase]
      exact (hest X hX0 b hb _ (cmp_natDegree_add_linear hQ θ)).1
    · intro θ
      rw [cmp_scalarSeq_mul_phase]
      exact (hest X hX0 b hb _ (cmp_natDegree_add_linear hQ θ)).2
  · exact cmpScalarBlock_deg_two q hq wt hw0 hΓ P hPint hge hlc B₀ hB₀ k

/-- The pointwise telescoping identity behind §`b:comparison-reduction`. -/
theorem cmp_diff_eq_sum_sel {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a) {S : Fin t → Type}
    [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] {M : ∀ a, Automaton (q a) (S a)}
    (F : ∀ a, ResetFrame (M a)) (o : ∀ a, S a → ℂ) (P : Polynomial ℚ) (b : Fin t → ℤ)
    (Q : Polynomial ℝ) (n : ℕ) :
    (if ∀ a, 0 ≤ intEval P n + b a then
      e (Q.eval (n : ℝ)) *
        (∏ a, (M a).lsdOutput (hq a) (o a) (intEval P n + b a).toNat -
          ∏ a, autStructuredMean (F a) (hq a) (o a) (intEval P n + b a).toNat) else 0) =
      ∑ sel, 2 * cmpSelSeq hq F sel (fun a => decide (sel < a)) o P b Q n := by
  by_cases hpos : ∀ a, 0 ≤ intEval P n + b a
  · rw [if_pos hpos, cmp_telescope, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro sel _
    simp only [cmpSelSeq, fdProduct, if_pos hpos, autBalanced, decide_eq_true_eq]
    ring
  · rw [if_neg hpos]
    symm
    apply Finset.sum_eq_zero
    intro sel _
    simp only [cmpSelSeq, fdProduct, if_neg hpos]
    ring

/-- `t ≤ X^t` for `X ≥ 2`, in the form used for the shift sizes. -/
theorem cmp_card_le_rpow {X : ℝ} (hX : 2 ≤ X) (t : ℕ) : (t : ℝ) ≤ X ^ (t : ℝ) := by
  rw [Real.rpow_natCast]
  have h1 : (t : ℝ) < 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ t ≤ X ^ t := pow_le_pow_left₀ (by norm_num) hX t
  linarith

/-- Paper: `b:z1-comparison`, "Closing the comparison": the proposition follows from its
dyadic-block forms. -/
theorem zOneComparison_of_blocks (h1 : CmpSelBlockStatement) (h2 : CmpScalarBlockStatement) :
    ZOneComparisonStatement := by
  refine ⟨?_, ?_⟩
  · intro t q hq hind S _ _ M F P hPint hdeg hlc B₀ hB₀ k
    let ι := {p : (Fin t → ℤ) × (∀ a, S a → ℂ) × Polynomial ℝ //
      (∀ a s, ‖p.2.1 a s‖ ≤ 1) ∧
      (∀ a s, p.2.1 a ((M a).step ⟨0, by have := hq a; omega⟩ s) = p.2.1 a s) ∧
      p.2.2.natDegree ≤ k}
    let size : ι → ℝ := fun i => ∑ a, |((i.1.1 a : ℤ) : ℝ)|
    set B : ℝ := B₀ + t with hBdef
    have hB : 0 ≤ B := by positivity
    have hsel : ∀ sel : Fin t, ∃ η' C' : ℝ, 0 < η' ∧
        (∀ X : ℝ, 2 ≤ X → ∀ i : ι, size i ≤ X ^ B →
          ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
            ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
              cmpSelSeq hq F sel (fun a => decide (sel < a)) i.1.2.1 P i.1.1 i.1.2.2 n‖ ≤
              C' * X ^ (1 - η')) ∧ 0 ≤ C' := by
      intro sel
      obtain ⟨η, C, X₀, hη, hC, hblk⟩ := h1 t q hq hind S M F P hPint hdeg hlc (3 * B)
        (by positivity) k sel (fun a => decide (sel < a))
      apply cmp_dyadic_closing
        (fun (i : ι) n => cmpSelSeq hq F sel (fun a => decide (sel < a)) i.1.2.1 P i.1.1
          i.1.2.2 n) size
        (fun i n => cmp_norm_selSeq_le hq F sel _ i.1.2.1 i.2.1 P i.1.1 i.1.2.2 n) hB hη hC
      intro X hX i hi interval d hd r w
      refine hblk X hX i.1.1 (fun a => ?_) i.1.2.1 i.2.1 i.2.2.1 i.1.2.2 i.2.2.2 interval d r w
      exact (Finset.single_le_sum (f := fun a => |((i.1.1 a : ℤ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans hi
    choose η' C' hη' hbound hC' using hsel
    refine ⟨finiteStageGain η', ∑ sel, 2 * C' sel, finiteStageGain_pos η' hη', ?_⟩
    intro X hX b hb o ho hzero w cut _ Q hQ
    have hX1 : 1 ≤ X := by linarith
    let i : ι := ⟨(b, o, Q), ho, hzero, hQ⟩
    have hsize : size i ≤ X ^ B := by
      calc size i = ∑ a, |((b a : ℤ) : ℝ)| := rfl
        _ ≤ ∑ _a : Fin t, X ^ B₀ := Finset.sum_le_sum (fun a _ => hb a)
        _ = (t : ℝ) * X ^ B₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        _ ≤ X ^ (t : ℝ) * X ^ B₀ :=
            mul_le_mul_of_nonneg_right (cmp_card_le_rpow hX t) (Real.rpow_nonneg (by linarith) _)
        _ = X ^ B := by rw [hBdef, ← Real.rpow_add (by linarith), add_comm]
    have hsum : ∑ n ∈ (cut.indices ⌊X⌋₊).filter (fun n => ∀ a, 0 ≤ intEval P n + b a),
        (w.value n : ℂ) * eR (Q.eval (n : ℝ)) *
          (∏ a, (M a).lsdOutput (hq a) (o a) (intEval P n + b a).toNat -
            ∏ a, autStructuredMean (F a) (hq a) (o a) (intEval P n + b a).toNat) =
        ∑ sel, 2 * ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
          cmpSelSeq hq F sel (fun a => decide (sel < a)) o P b Q n := by
      rw [Finset.sum_filter]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      have hpt := cmp_diff_eq_sum_sel hq F o P b Q n
      rw [cmp_eR_eq_e]
      by_cases hpos : ∀ a, 0 ≤ intEval P n + b a
      · rw [if_pos hpos] at hpt ⊢
        rw [mul_assoc, hpt, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro sel _
        ring
      · rw [if_neg hpos] at hpt ⊢
        have hz : ∑ sel, (2 : ℂ) * ((w.value n : ℂ) *
            cmpSelSeq hq F sel (fun a => decide (sel < a)) o P b Q n) =
            (w.value n : ℂ) * ∑ sel, 2 * cmpSelSeq hq F sel (fun a => decide (sel < a)) o P b Q n := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro sel _; ring
        rw [hz, ← hpt, mul_zero]
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro sel _
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (hbound sel X hX i hsize w cut).trans ?_
    apply mul_le_mul_of_nonneg_left _ (hC' sel)
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [finiteStageGain_le η' sel])
  · intro q hq wt hw0 hΓ P hPint hdeg hlc B₀ hB₀ k
    let ι := {p : ℤ × Polynomial ℝ // p.2.natDegree ≤ k}
    let size : ι → ℝ := fun i => |((i.1.1 : ℤ) : ℝ)|
    obtain ⟨η, C, X₀, hη, hC, hblk⟩ := h2 q hq wt hw0 hΓ P hPint hdeg hlc (3 * B₀)
      (by positivity) k
    obtain ⟨η', C', hη', hbound, _⟩ := cmp_dyadic_closing
      (fun (i : ι) n => cmpScalarSeq q wt P i.1.1 i.1.2 n) size
      (fun i n => cmp_norm_scalarSeq_le q wt P i.1.1 i.1.2 n) hB₀.le hη hC
      (fun X hX i hi interval d hd r w => hblk X hX i.1.1 hi i.1.2 i.2 interval d r w)
    refine ⟨η', C', hη', ?_⟩
    intro X hX b hb w cut _ Q hQ
    have h := hbound X hX ⟨(b, Q), hQ⟩ hb w cut
    refine le_of_eq_of_le ?_ h
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    simp only [cmpScalarSeq, digitCharZ, cmp_eR_eq_e]
    split_ifs <;> ring

/-- Paper: `b:z1-comparison`. The proposition follows from two statements: Type-I/II
correlations of the telescoped automatic products, and Type-I/II estimates for an active
scalar digit character along affine inputs. -/
theorem zOneComparison_of_leaves (h1 : CmpSelCorrelationStatement)
    (h2 : CmpScalarAffineBilinearStatement) : ZOneComparisonStatement :=
  zOneComparison_of_blocks (cmpSelBlock_of_correlation h1) (cmpScalarBlock_of_affine h2)


end GelfondSarnak.AutomaticOrbits
