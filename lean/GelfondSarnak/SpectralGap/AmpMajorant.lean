import GelfondSarnak.SpectralGap.AmpSubproducts
import GelfondSarnak.Spectral.PolynomialProductSupport
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The positive trigonometric majorant of one strict moment

Paper: e:majorant. Uniform trigonometric approximation of the continuous Frobenius norm supplies
a strictly positive real trigonometric polynomial with mean strictly below one.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate
open MeasureTheory

variable {d : ℕ}

theorem ampTorusPhase_eq (k : Fin d → ℤ) :
    torusPhase k = UnitAddTorus.mFourier (d := Fin d) k := rfl

theorem ampPhase_neg (k : Fin d → ℤ) (z : Fin d → FrequencyCircle) :
    torusPhase (-k) z = conj (torusPhase k z) := by
  rw [ampTorusPhase_eq, ampTorusPhase_eq]; exact UnitAddTorus.mFourier_neg

theorem ampPhase_add (k l : Fin d → ℤ) (z : Fin d → FrequencyCircle) :
    torusPhase (k + l) z = torusPhase k z * torusPhase l z := by
  simp only [ampTorusPhase_eq]; exact UnitAddTorus.mFourier_add

theorem ampPhase_zero (z : Fin d → FrequencyCircle) :
    torusPhase (0 : Fin d → ℤ) z = 1 := by
  rw [ampTorusPhase_eq, UnitAddTorus.mFourier_zero]; rfl

/-- Uniform approximation of a continuous complex function by finite trigonometric polynomials. -/
theorem ampTrig_approx (f : C((Fin d → FrequencyCircle), ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ∀ z, ‖(∑ k ∈ S, c k * torusPhase k z) - f z‖ < ε := by
  have h1 : f ∈ (Submodule.span ℂ (Set.range
      (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at h1
  obtain ⟨p, hp, hdist⟩ := h1 ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  refine ⟨c.support, c, fun z => ?_⟩
  have h2 : p z = ∑ k ∈ c.support, c k * torusPhase k z := by
    rw [← hc, Finsupp.sum, ContinuousMap.sum_apply]; rfl
  rw [← h2, ← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist z).trans_lt hdist

/-- Paper: e:majorant. A continuous nonnegative real function with mean below one has a strictly
positive real trigonometric majorant with mean in `(0, 1)`; the constant frequency is displayed. -/
theorem ampMajorant (f : (Fin d → FrequencyCircle) → ℝ) (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z)
    (hmean : ∫ z, f z ∂letterTorusHaar d < 1) :
    ∃ (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (a : ℝ),
      Continuous G ∧ (∀ z, 0 < G z) ∧ (∀ z, f z ≤ G z) ∧ 0 ∈ Γ ∧ c 0 = a ∧ 0 < a ∧ a < 1 ∧
        ∀ z, (G z : ℂ) = ∑ k ∈ Γ, c k * torusPhase k z := by
  classical
  set I := ∫ z, f z ∂letterTorusHaar d with hI
  set ε := (1 - I) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨S, c, hS⟩ := ampTrig_approx ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp hf⟩ ε hε0
  set P : (Fin d → FrequencyCircle) → ℂ := fun z => ∑ k ∈ S, c k * torusPhase k z with hP
  have hPc : Continuous P := continuous_finsetSum _ fun k _ =>
    continuous_const.mul (torusPhase k).continuous
  set G : (Fin d → FrequencyCircle) → ℝ := fun z => (P z).re + 2 * ε with hGdef
  have hclose : ∀ z, |(P z).re - f z| < ε := by
    intro z
    have h1 := (Complex.abs_re_le_norm (P z - f z)).trans_lt (hS z)
    simpa using h1
  have hGc : Continuous G := (Complex.continuous_re.comp hPc).add continuous_const
  have hlow : ∀ z, f z + ε ≤ G z := fun z => by
    have := (abs_lt.mp (hclose z)).1
    simp only [hGdef]; linarith
  have hupp : ∀ z, G z ≤ f z + 3 * ε := fun z => by
    have := (abs_lt.mp (hclose z)).2
    simp only [hGdef]; linarith
  -- Fourier expansion of `G`
  let c' : (Fin d → ℤ) → ℂ := fun k =>
    (if k ∈ S then c k else 0) / 2 + (if -k ∈ S then conj (c (-k)) else 0) / 2 +
      if k = 0 then 2 * (ε : ℂ) else 0
  let Γ : Finset (Fin d → ℤ) := insert 0 (S ∪ S.image (fun k => -k))
  have hS1 : S ⊆ Γ := fun k hk => Finset.mem_insert_of_mem (Finset.mem_union_left _ hk)
  have hS2 : S.image (fun k => -k) ⊆ Γ := fun k hk =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ hk)
  have hexp : ∀ z, (G z : ℂ) = ∑ k ∈ Γ, c' k * torusPhase k z := by
    intro z
    have e1 : ∑ k ∈ Γ, (if k ∈ S then c k else 0) * torusPhase k z = P z := by
      rw [← Finset.sum_subset hS1 (fun k _ hk => by rw [ite_eq_right hk, zero_mul])]
      exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]
    have e2 : ∑ k ∈ Γ, (if -k ∈ S then conj (c (-k)) else 0) * torusPhase k z = conj (P z) := by
      rw [← Finset.sum_subset hS2 (fun k _ hk => by
        rw [ite_eq_right _, zero_mul]
        intro h
        exact hk (Finset.mem_image.mpr ⟨-k, h, neg_neg k⟩))]
      rw [Finset.sum_image (fun a _ b _ h => neg_injective h), hP, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [neg_neg, ite_eq_left hk, ampPhase_neg, map_mul]
    have e3 : ∑ k ∈ Γ, (if k = 0 then 2 * (ε : ℂ) else 0) * torusPhase k z = 2 * ε := by
      rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [ite_eq_right hk, zero_mul])
        (fun h => absurd (Finset.mem_insert_self _ _) h)]
      simp [ampPhase_zero]
    have e4 : ∑ k ∈ Γ, c' k * torusPhase k z =
        (∑ k ∈ Γ, (if k ∈ S then c k else 0) * torusPhase k z) / 2 +
        (∑ k ∈ Γ, (if -k ∈ S then conj (c (-k)) else 0) * torusPhase k z) / 2 +
        ∑ k ∈ Γ, (if k = 0 then 2 * (ε : ℂ) else 0) * torusPhase k z := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c']
      ring
    rw [e4, e1, e2, e3]
    simp only [hGdef]
    rw [Complex.ofReal_add, Complex.re_eq_add_conj]
    push_cast
    ring
  have hint : ∫ z, (G z : ℂ) ∂letterTorusHaar d = c' 0 := by
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun k _ =>
      (ampIntegrable_of_continuous _ (torusPhase k).continuous).const_mul _)]
    simp_rw [integral_const_mul, integral_torusPhase]
    rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [ite_eq_right hk, mul_zero])
        (fun h => absurd (Finset.mem_insert_self _ _) h)]
    simp
  rw [integral_complex_ofReal] at hint
  have hfi := ampIntegrable_of_continuous (letterTorusHaar d) hf
  have hGi := ampIntegrable_of_continuous (letterTorusHaar d) hGc
  refine ⟨G, Γ, c', ∫ z, G z ∂letterTorusHaar d, hGc, fun z => by linarith [hf0 z, hlow z],
    fun z => by linarith [hlow z], Finset.mem_insert_self _ _, hint.symm, ?_, ?_, hexp⟩
  · have h1 : ∫ z, (f z + ε) ∂letterTorusHaar d ≤ ∫ z, G z ∂letterTorusHaar d :=
      integral_mono (hfi.add (integrable_const _)) hGi hlow
    rw [integral_add hfi (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h2 : 0 ≤ I := integral_nonneg hf0
    linarith
  · have h1 : ∫ z, G z ∂letterTorusHaar d ≤ ∫ z, (f z + 3 * ε) ∂letterTorusHaar d :=
      integral_mono hGi (hfi.add (integrable_const _)) hupp
    rw [integral_add hfi (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith

end GelfondSarnak.Spectral
