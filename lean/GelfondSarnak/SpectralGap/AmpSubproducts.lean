import GelfondSarnak.SpectralGap.AmpAbstract
import GelfondSarnak.Spectral.AdditiveCocycle

/-!
# Simultaneous subproduct bounds from exact expectations

Paper: e:line, second half. The original Fourier products over all level intervals are covered by
complete blocks of the finite certificate length. One exceptional set works for all intervals.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators
open MeasureTheory

variable {d : ℕ}

theorem ampContinuous_product (σ : Substitution (Fin d)) (n : ℕ) :
    Continuous (fun z => additiveFourierProduct σ n z) := by
  refine continuous_matrix fun i j => ?_
  exact continuous_wordFourier
    (fun (z : Fin d → FrequencyCircle) a => (fourier 1 (z a) : ℂ))
    (fun a => (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply a)) _ j

theorem ampContinuous_norm (σ : Substitution (Fin d)) (n : ℕ) :
    Continuous (fun z => frobeniusNorm (additiveFourierProduct σ n z)) := by
  have h := ampContinuous_product σ n
  unfold frobeniusNorm
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (h.matrix_elem i j).norm.pow 2

theorem ampContinuous_action (σ : Substitution (Fin d)) (n : ℕ) :
    Continuous ((incidenceTorusAction σ)^[n]) := by
  apply Continuous.iterate
  refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_apply j).nsmul _

theorem ampUniform_bound (σ : Substitution (Fin d)) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ m ≤ N, ∀ z, frobeniusNorm (additiveFourierProduct σ m z) ≤ D := by
  have h1 : ∀ m, ∃ D : ℝ, ∀ z, frobeniusNorm (additiveFourierProduct σ m z) ≤ D := by
    intro m
    obtain ⟨D, hD⟩ := (isCompact_range (ampContinuous_norm σ m)).bddAbove
    exact ⟨D, fun z => hD ⟨z, rfl⟩⟩
  choose D hD using h1
  refine ⟨1 + ∑ m ∈ Finset.range (N + 1), |D m|, ?_, fun m hm z => ?_⟩
  · have : 0 ≤ ∑ m ∈ Finset.range (N + 1), |D m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h2 := Finset.single_le_sum (f := fun m => |D m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have h3 := hD m z
    have h4 := le_abs_self (D m)
    linarith

/-- Submultiplicativity over complete blocks. -/
theorem ampBlocks (σ : Substitution (Fin d)) (h : ℕ) (L D : ℝ)
    (G : (Fin d → FrequencyCircle) → ℝ) (hG0 : ∀ z, 0 < G z)
    (hG : ∀ z, frobeniusNorm (additiveFourierProduct σ h z) ≤ Real.exp (L * h) * G z)
    (hD : ∀ z, frobeniusNorm (additiveFourierProduct σ 0 z) ≤ D) (N : ℕ)
    (z : Fin d → FrequencyCircle) :
    frobeniusNorm (additiveFourierProduct σ (h * N) z) ≤
      D * (Real.exp (L * (h * N : ℕ)) *
        ∏ j ∈ Finset.range N, G ((incidenceTorusAction σ)^[h * j] z)) := by
  induction N with
  | zero => simpa using hD z
  | succ N ih =>
    rw [mul_add, mul_one, additiveFourierProduct_add, Finset.prod_range_succ]
    refine (frobeniusNorm_mul_le _ _).trans ?_
    refine (mul_le_mul (hG _) ih (frobeniusNorm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (hG0 _).le)).trans (le_of_eq ?_)
    push_cast
    rw [mul_add L, Real.exp_add]
    ring

/-- Paper: e:line. Complete blocks aligned with absolute multiples of `h`. -/
theorem ampAligned (σ : Substitution (Fin d)) (h : ℕ) (hh : 1 ≤ h) (L D : ℝ) (hD1 : 1 ≤ D)
    (j₀ : ℕ) (G : (Fin d → FrequencyCircle) → ℝ) (hG0 : ∀ z, 0 < G z)
    (hG : ∀ z, frobeniusNorm (additiveFourierProduct σ h z) ≤ Real.exp (L * h) * G z)
    (hD : ∀ m ≤ h * (j₀ + 3), ∀ z, frobeniusNorm (additiveFourierProduct σ m z) ≤ D)
    (w : Fin d → FrequencyCircle) (i m : ℕ) :
    ∃ j₁ j₂ : ℕ, j₀ ≤ j₁ ∧ j₁ ≤ j₂ ∧ j₂ ≤ i + m + j₀ ∧ h * (j₂ - j₁) ≤ m ∧
      frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] w)) ≤
        D ^ 3 * (Real.exp (L * (h * (j₂ - j₁) : ℕ)) *
          ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] w)) := by
  have hD0 : 0 ≤ D := by linarith
  rcases le_or_gt m (h * (j₀ + 3)) with hm | hm
  · refine ⟨j₀, j₀, le_rfl, le_rfl, by omega, by simp, ?_⟩
    simp only [Nat.sub_self, mul_zero, Nat.cast_zero, Real.exp_zero, Finset.Ico_self,
      Finset.prod_empty, mul_one]
    exact (hD m hm _).trans (le_self_pow₀ hD1 (by norm_num))
  · have e1 := Nat.div_add_mod i h
    have e2 := Nat.mod_lt i (by omega : 0 < h)
    have e3 := Nat.div_add_mod (i + m) h
    have e4 := Nat.mod_lt (i + m) (by omega : 0 < h)
    set j₁ := i / h + 1 + j₀ with hj₁
    generalize hj₂ : (i + m) / h = j₂ at e3
    have h1 : h * j₁ = h * (i / h) + h + h * j₀ := by rw [hj₁]; ring
    have h2 : h * (j₀ + 3) = h * j₀ + 3 * h := by ring
    have hle : j₁ ≤ j₂ := by
      by_contra hcon
      push Not at hcon
      have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hcon)
      rw [Nat.succ_eq_add_one, mul_add, mul_one] at this
      omega
    have h3 : h * j₁ ≤ h * j₂ := Nat.mul_le_mul_left h hle
    have h4 : h * (j₂ - j₁) = h * j₂ - h * j₁ := Nat.mul_sub _ _ _
    have h5 : j₂ ≤ h * j₂ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨j₁, j₂, Nat.le_add_left _ _, hle, by omega, by omega, ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, h * j₁ = i + p := Nat.exists_eq_add_of_le (by omega)
    obtain ⟨r, hr⟩ : ∃ r, m = p + (h * (j₂ - j₁) + r) := ⟨m - p - h * (j₂ - j₁), by omega⟩
    have hp' : p ≤ h * (j₀ + 3) := by omega
    have hr' : r ≤ h * (j₀ + 3) := by omega
    conv_lhs => rw [hr]
    have hit : (incidenceTorusAction σ)^[p] ((incidenceTorusAction σ)^[i] w) =
        (incidenceTorusAction σ)^[h * j₁] w := by
      rw [← Function.iterate_add_apply, hp, add_comm p i]
    rw [additiveFourierProduct_add, additiveFourierProduct_add, hit]
    have hprod : ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] w) =
        ∏ j ∈ Finset.range (j₂ - j₁),
          G ((incidenceTorusAction σ)^[h * j] ((incidenceTorusAction σ)^[h * j₁] w)) := by
      rw [Finset.prod_Ico_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Function.iterate_add_apply]
      congr 3
      ring
    rw [hprod]
    have hb := ampBlocks σ h L D G hG0 hG (hD 0 (Nat.zero_le _)) (j₂ - j₁)
      ((incidenceTorusAction σ)^[h * j₁] w)
    set Q := Real.exp (L * (h * (j₂ - j₁) : ℕ)) * ∏ j ∈ Finset.range (j₂ - j₁),
          G ((incidenceTorusAction σ)^[h * j] ((incidenceTorusAction σ)^[h * j₁] w))
    refine (frobeniusNorm_mul_le _ _).trans ?_
    refine (mul_le_mul ((frobeniusNorm_mul_le _ _).trans
      (mul_le_mul (hD r hr' _) hb (frobeniusNorm_nonneg _) hD0)) (hD p hp' _)
      (frobeniusNorm_nonneg _) ?_).trans (le_of_eq (by ring))
    exact mul_nonneg hD0 ((frobeniusNorm_nonneg _).trans hb)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A quadratic factor is absorbed by half of an exponential rate. -/
theorem ampQuadratic_absorb (τ : ℝ) (hτ : 0 < τ) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ((K + b : ℕ) : ℝ) ^ 2 * Real.exp (-(τ * K)) ≤
      C * Real.exp (-(τ / 2) * K) := by
  refine ⟨(4 / τ) ^ 2 * Real.exp (τ / 2 * b), by positivity, fun K => ?_⟩
  have h1 : τ / 4 * ((K + b : ℕ) : ℝ) ≤ Real.exp (τ / 4 * ((K + b : ℕ) : ℝ)) := by
    have := Real.add_one_le_exp (τ / 4 * ((K + b : ℕ) : ℝ))
    linarith
  have h2 : ((K + b : ℕ) : ℝ) ≤ 4 / τ * Real.exp (τ / 4 * ((K + b : ℕ) : ℝ)) := by
    calc ((K + b : ℕ) : ℝ) = 4 / τ * (τ / 4 * ((K + b : ℕ) : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ((K + b : ℕ) : ℝ) ^ 2 * Real.exp (-(τ * K))
      ≤ (4 / τ * Real.exp (τ / 4 * ((K + b : ℕ) : ℝ))) ^ 2 * Real.exp (-(τ * K)) := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      push_cast
      ring

/-- Paper: e:line and e:torus-amplification, common form. Exact expectations of the products of
one strict majorant in every residue class give simultaneous subproduct bounds along the orbit of a
continuous parametrization. -/
theorem ampSubproducts_of_expectation (σ : Substitution (Fin d)) (L : ℝ) (hL : 0 < L)
    (μ : Measure X) [IsProbabilityMeasure μ] (φ : X → Fin d → FrequencyCircle)
    (hφ : Continuous φ) (h : ℕ) (hh : 1 ≤ h) (G : (Fin d → FrequencyCircle) → ℝ)
    (hGc : Continuous G) (hG0 : ∀ z, 0 < G z)
    (hG : ∀ z, frobeniusNorm (additiveFourierProduct σ h z) ≤ Real.exp (L * h) * G z)
    (s : ℝ) (hs : 0 < s) (j₀ g : ℕ) (hg : 1 ≤ g)
    (hint : ∀ (r : ℕ) (J : Finset ℕ), (∀ j ∈ J, j₀ ≤ j ∧ j % g = r) →
      ∫ x, ∏ j ∈ J, G ((incidenceTorusAction σ)^[h * j] (φ x)) ∂μ =
        Real.exp (-s * J.card)) :
    ∃ C c a ω : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ a ∧ 0 < ω ∧ a + ω < L ∧
      ∀ K : ℕ, 1 ≤ K → ∃ E : Set X, MeasurableSet E ∧
        μ E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
        ∀ x ∉ E, ∀ i m : ℕ, i + m ≤ K →
          frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] (φ x))) ≤
            C * Real.exp (a * K) * Real.exp (ω * m) := by
  classical
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨D, hD1, hD⟩ := ampUniform_bound σ (h * (j₀ + 3))
  set ρ := min (s / (2 * h)) (L / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  set τ := ρ / (2 * g) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨C', hC', hquad⟩ := ampQuadratic_absorb τ hτ0 (j₀ + 1)
  have hω : 0 < L - ρ := by have := min_le_right (s / (2 * h)) (L / 2); linarith
  have hgτ : g * τ = ρ / 2 := by rw [hτ]; field_simp
  refine ⟨D ^ 3 + g * C', τ / 2, g * τ, L - ρ, by positivity, by positivity, by positivity, hω,
    by rw [hgτ]; linarith, fun K _ => ?_⟩
  have hex := fun j₁ j₂ : ℕ => fun hj : j₀ ≤ j₁ =>
    ampExceptional μ (fun j x => G ((incidenceTorusAction σ)^[h * j] (φ x)))
      (fun j => hGc.comp ((ampContinuous_action σ _).comp hφ)) (fun j x => hG0 _) s hg j₀ hs.le
      hint (τ * K) j₁ j₂ hj
  choose! E hEm hEμ hEb using hex
  set I := (Finset.range (K + (j₀ + 1)) ×ˢ Finset.range (K + (j₀ + 1))).filter
    (fun p => j₀ ≤ p.1) with hI
  refine ⟨⋃ p ∈ I, E p.1 p.2, ?_, ?_, ?_⟩
  · exact Finset.measurableSet_biUnion _ fun p hp => hEm _ _ (Finset.mem_filter.mp hp).2
  · refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun p hp => hEμ _ _ (Finset.mem_filter.mp hp).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (I.card : ℝ) ≤ ((K + (j₀ + 1) : ℕ) : ℝ) ^ 2 := by
      have : I.card ≤ (K + (j₀ + 1)) ^ 2 := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_product, Finset.card_range, sq]
      exact_mod_cast this
    calc (I.card : ℝ) * (g * Real.exp (-(τ * K)))
        ≤ ((K + (j₀ + 1) : ℕ) : ℝ) ^ 2 * (g * Real.exp (-(τ * K))) := by gcongr
      _ = g * (((K + (j₀ + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-(τ * K))) := by ring
      _ ≤ g * (C' * Real.exp (-(τ / 2) * K)) := mul_le_mul_of_nonneg_left (hquad K) hg'.le
      _ ≤ (D ^ 3 + g * C') * Real.exp (-(τ / 2) * K) := by
        have : 0 ≤ D ^ 3 * Real.exp (-(τ / 2) * K) := by positivity
        nlinarith
  · intro x hx i m him
    obtain ⟨j₁, j₂, h1, h2, h3, h4, h5⟩ := ampAligned σ h hh L D hD1 j₀ G hG0 hG hD (φ x) i m
    have hxE : x ∉ E j₁ j₂ := by
      intro hcon
      apply hx
      simp only [Set.mem_iUnion]
      exact ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by simp only; omega), Finset.mem_range.mpr (by simp only; omega)⟩,
          h1⟩, hcon⟩
    have h6 := hEb j₁ j₂ h1 x hxE
    refine h5.trans ?_
    have hn : ((h * (j₂ - j₁) : ℕ) : ℝ) ≤ m := by exact_mod_cast h4
    calc D ^ 3 * (Real.exp (L * (h * (j₂ - j₁) : ℕ)) *
          ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] (φ x)))
        ≤ D ^ 3 * (Real.exp (L * (h * (j₂ - j₁) : ℕ)) *
          Real.exp (-s / 2 * (j₂ - j₁ : ℕ) + g * (τ * K))) := by gcongr
      _ ≤ D ^ 3 * (Real.exp (g * τ * K) * Real.exp ((L - ρ) * m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h7 : ρ * ((h * (j₂ - j₁) : ℕ) : ℝ) ≤ s / 2 * (j₂ - j₁ : ℕ) := by
          have h8 : ρ ≤ s / (2 * h) := min_le_left _ _
          calc ρ * ((h * (j₂ - j₁) : ℕ) : ℝ) ≤ s / (2 * h) * ((h * (j₂ - j₁) : ℕ) : ℝ) := by
                gcongr
            _ = _ := by push_cast; field_simp
        have h9 := mul_le_mul_of_nonneg_left hn hω.le
        linarith
      _ ≤ (D ^ 3 + g * C') * Real.exp (g * τ * K) * Real.exp ((L - ρ) * m) := by
        rw [← mul_assoc]
        gcongr
        have : 0 ≤ g * C' := by positivity
        linarith

end GelfondSarnak.Spectral
