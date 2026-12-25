import GelfondSarnak.SpectralGap.BinLacunary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Simultaneous lacunary deviations on all level intervals

A union bound over finitely many frequency families and all intervals in `[0, K]`, together with
the small divisor events of the invariant section.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- A square is absorbed by an arbitrarily small exponential. -/
theorem bin_sq_le_exp (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ((K : ℝ) + 1) ^ 2 ≤ C * Real.exp (κ * K) := by
  refine ⟨2 / κ ^ 2 * Real.exp κ, by positivity, ?_⟩
  intro K
  have h := Real.quadratic_le_exp_of_nonneg (x := κ * (K + 1)) (by positivity)
  have h2 : (κ * (K + 1)) ^ 2 / 2 ≤ Real.exp κ * Real.exp (κ * K) := by
    rw [← Real.exp_add]
    have h0 : 0 ≤ κ * ((K : ℝ) + 1) := by positivity
    calc _ ≤ Real.exp (κ * (K + 1)) := by linarith
      _ = _ := by ring_nf
  calc ((K : ℝ) + 1) ^ 2 = 2 / κ ^ 2 * ((κ * (K + 1)) ^ 2 / 2) := by field_simp
    _ ≤ 2 / κ ^ 2 * (Real.exp κ * Real.exp (κ * K)) := by gcongr
    _ = _ := by ring

/-- The character is separated from one by the distance to the origin. -/
theorem bin_norm_le_one_sub (t : FrequencyCircle) : 4 * ‖t‖ ≤ ‖(1 : ℂ) - fourier 1 t‖ := by
  induction t using QuotientAddGroup.induction_on with
  | H y =>
  let x : ℝ := y - round y
  have hyx : ((y : ℝ) : FrequencyCircle) = ((x : ℝ) : FrequencyCircle) := by
    have : ((round y : ℝ) : FrequencyCircle) = 0 := by
      have := AddCircle.coe_eq_zero_iff (1 : ℝ) (x := (round y : ℝ))
      rw [this]; exact ⟨round y, by simp⟩
    simp only [x, AddCircle.coe_sub, this, sub_zero]
  have hx : |x| ≤ 1 / 2 := abs_sub_round y
  change 4 * ‖((y : ℝ) : FrequencyCircle)‖ ≤ ‖(1 : ℂ) - fourier 1 ((y : ℝ) : FrequencyCircle)‖
  rw [hyx, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hx),
    fourier_coe_apply, norm_sub_rev]
  have he : (2 * Real.pi * Complex.I * (1 : ℤ) * x / (1 : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h2 : (2 * Real.pi * x / 2) = Real.pi * x := by ring
  rw [h2]
  have h3 := Real.mul_abs_le_abs_sin (x := Real.pi * x) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos] at h3
  have h4 : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp
  linarith

/-- The small divisor set on the circle has measure at most its width. -/
theorem bin_circle_small_divisor (ε : ℝ) (hε : 0 ≤ ε) :
    circleHaar.real {t : FrequencyCircle | ‖(1 : ℂ) - fourier 1 t‖ < ε} ≤ ε := by
  have hsub : {t : FrequencyCircle | ‖(1 : ℂ) - fourier 1 t‖ < ε} ⊆
      Metric.closedBall (0 : FrequencyCircle) (ε / 4) := by
    intro t ht
    have := bin_norm_le_one_sub t
    simp only [Set.mem_ofPred_eq] at ht
    rw [mem_closedBall_zero_iff]; linarith
  have hvol : circleHaar = (volume : Measure FrequencyCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp [circleHaar]
  refine (measureReal_mono hsub).trans ?_
  rw [hvol, Measure.real, AddCircle.volume_closedBall]
  refine (ENNReal.toReal_ofReal (by positivity)).le.trans ?_
  exact (min_le_right _ _).trans (by linarith)

/-- A frequency sequence that eventually grows by a factor three along one real functional. -/
def EventuallyLacunary {Γ : Type*} [AddCommGroup Γ] (n : ℕ → Γ) : Prop :=
  ∃ (ℓ : Γ →+ ℝ) (J : ℕ), ∀ j, J ≤ j → 0 < |ℓ (n j)| ∧ 3 * |ℓ (n j)| ≤ |ℓ (n (j + 1))|

namespace BinCharacterBase

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {Γ : Type*} [AddCommGroup Γ] (B : BinCharacterBase μ Γ)
variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

/-- Paper: e:binary-proof. Simultaneous exponential deviations with the required
quantifiers: one exceptional set for all intervals in `[J, K]`. -/
theorem lacunary_simultaneous {ι : Type*} (P : Finset ι) (c : ι → ℂ) (n : ι → ℕ → Γ)
    (h : ∀ p ∈ P, EventuallyLacunary (n p)) :
    ∃ J : ℕ, ∀ η : ℝ, 0 < η → ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ K : ℕ,
      ∃ E : Set X, MeasurableSet E ∧ μ.real E ≤ C * Real.exp (-κ * K) ∧
        ∀ x ∉ E, ∀ i m : ℕ, J ≤ i → i + m ≤ K →
          ∑ p ∈ P, ∑ r ∈ Finset.range m, B.term (c p) (n p (i + r)) x ≤ η * K := by
  classical
  choose! ℓ J hJ using h
  refine ⟨P.sup J, ?_⟩
  intro η hη
  let U : ℝ := 1 + ∑ p ∈ P, ‖c p‖
  have hU : 0 < U := by have : 0 ≤ ∑ p ∈ P, ‖c p‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
                        positivity
  let ν : ℝ := η / (P.card + 1)
  have hν : 0 < ν := by positivity
  obtain ⟨κ, hκ, hdev⟩ := B.measure_sum_ge_le U ν hU hν
  obtain ⟨C, hC, hsq⟩ := bin_sq_le_exp (κ / 2) (by positivity)
  refine ⟨(P.card + 1) * C, κ / 2, by positivity, by positivity, ?_⟩
  intro K
  let J₀ := P.sup J
  let F : ι × ℕ × ℕ → Set X := fun q =>
    {x | ν * K ≤ ∑ r ∈ Finset.range q.2.2, B.term (c q.1) (n q.1 (J₀ + q.2.1 + r)) x}
  let I : Finset (ι × ℕ × ℕ) := P ×ˢ (Finset.range (K + 1) ×ˢ Finset.range (K + 1))
  refine ⟨⋃ q ∈ I, F q, ?_, ?_, ?_⟩
  · apply Finset.measurableSet_biUnion
    intro q _
    exact (isClosed_le continuous_const
      (continuous_finsetSum _ (fun r _ => B.continuous_term _ _))).measurableSet
  · have hF : ∀ q ∈ I, μ.real (F q) ≤ Real.exp (-κ * K) := by
      rintro ⟨p, i, m⟩ hq
      simp only [I, Finset.mem_product, Finset.mem_range] at hq
      obtain ⟨hp, hi, hm⟩ := hq
      apply hdev (c p) (fun r => n p (J₀ + i + r)) (ℓ p) _ _ m K (by omega)
      · have := Finset.single_le_sum (f := fun p => ‖c p‖) (fun _ _ => norm_nonneg _) hp
        simp only [U]; linarith
      · have hle : ∀ r, J p ≤ J₀ + i + r := fun r => by
          have := Finset.le_sup (f := J) hp
          simp only [J₀]; omega
        intro m
        exact (lacunary_sum_lt (fun r => |ℓ p (n p (J₀ + i + r))|)
          (hJ p hp _ (hle 0)).1 (fun r => (hJ p hp _ (hle r)).2) m).2
    calc μ.real (⋃ q ∈ I, F q) ≤ ∑ q ∈ I, μ.real (F q) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ I, Real.exp (-κ * K) := Finset.sum_le_sum hF
      _ = P.card * ((K : ℝ) + 1) ^ 2 * Real.exp (-κ * K) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [I, Finset.card_product, Finset.card_range]
        push_cast; ring
      _ ≤ (P.card + 1) * (C * Real.exp (κ / 2 * K)) * Real.exp (-κ * K) := by
        have := hsq K
        gcongr; linarith
      _ = (P.card + 1) * C * Real.exp (-(κ / 2) * K) := by
        rw [mul_assoc _ _ (Real.exp (-κ * K)), mul_assoc C, ← Real.exp_add]
        ring_nf
  · intro x hx i m hi him
    have hterm : ∀ p ∈ P, ∑ r ∈ Finset.range m, B.term (c p) (n p (i + r)) x ≤ ν * K := by
      intro p hp
      by_contra hcon
      apply hx
      simp only [Set.mem_iUnion]
      refine ⟨(p, i - J₀, m), ?_, ?_⟩
      · simp only [I, Finset.mem_product, Finset.mem_range]
        exact ⟨hp, by omega, by omega⟩
      · change ν * K ≤ ∑ r ∈ Finset.range m, B.term (c p) (n p (J₀ + (i - J₀) + r)) x
        rw [Nat.add_sub_cancel' hi]
        exact (not_le.mp hcon).le
    calc _ ≤ ∑ _p ∈ P, ν * K := Finset.sum_le_sum hterm
      _ = P.card * ν * K := by simp [mul_assoc]
      _ ≤ (P.card + 1) * ν * K := by gcongr; linarith
      _ = η * K := by simp only [ν]; field_simp

/-- Paper: e:binary-proof. The small divisor events of the invariant section. -/
theorem small_divisors (n : ℕ → Γ) (hn : ∀ j, n j ≠ 0) (η : ℝ) (hη : 0 < η) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ K : ℕ,
      ∃ E : Set X, MeasurableSet E ∧ μ.real E ≤ C * Real.exp (-κ * K) ∧
        ∀ x ∉ E, ∀ j : ℕ, j ≤ K → Real.exp (-η * K) ≤ ‖1 - B.char (n j) x‖ := by
  classical
  obtain ⟨C, hC, hsq⟩ := bin_sq_le_exp (η / 2) (by positivity)
  refine ⟨C, η / 2, hC, by positivity, ?_⟩
  intro K
  let F : ℕ → Set X := fun j => {x | ‖1 - B.char (n j) x‖ < Real.exp (-η * K)}
  refine ⟨⋃ j ∈ Finset.range (K + 1), F j, ?_, ?_, ?_⟩
  · apply Finset.measurableSet_biUnion
    intro j _
    exact (isOpen_lt (continuous_const.sub (B.continuous_char _)).norm
      continuous_const).measurableSet
  · have hF : ∀ j ∈ Finset.range (K + 1), μ.real (F j) ≤ Real.exp (-η * K) := by
      intro j _
      have hmp := B.pair_mp (n j) (hn j)
      have h := bin_circle_small_divisor (Real.exp (-η * K)) (Real.exp_pos _).le
      have hmeas : MeasurableSet {t : FrequencyCircle | ‖(1 : ℂ) - fourier 1 t‖ <
          Real.exp (-η * K)} :=
        (isOpen_lt (continuous_const.sub (fourier 1).continuous).norm
          continuous_const).measurableSet
      rw [Measure.real, ← hmp.measure_preimage hmeas.nullMeasurableSet] at h
      exact h
    calc μ.real (⋃ j ∈ Finset.range (K + 1), F j) ≤ ∑ j ∈ Finset.range (K + 1), μ.real (F j) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (K + 1), Real.exp (-η * K) := Finset.sum_le_sum hF
      _ = ((K : ℝ) + 1) * Real.exp (-η * K) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; push_cast; ring
      _ ≤ ((K : ℝ) + 1) ^ 2 * Real.exp (-η * K) := by
        have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        gcongr; nlinarith
      _ ≤ C * Real.exp (η / 2 * K) * Real.exp (-η * K) := by gcongr; exact hsq K
      _ = C * Real.exp (-(η / 2) * K) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
  · intro x hx j hj
    by_contra hcon
    apply hx
    simp only [Set.mem_iUnion]
    exact ⟨j, Finset.mem_range.mpr (by omega), not_le.mp hcon⟩

end BinCharacterBase

end GelfondSarnak.Spectral
