import GelfondSarnak.SpectralGap.Interface
import GelfondSarnak.Spectral.FrobeniusNormBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Lacunary products of a trigonometric majorant and exceptional sets

Paper: e:torus-amplification and e:line. In one residue class of levels the last nonzero
frequency dominates all earlier ones, so products of the majorant have exact expectation. Markov's
inequality on each residue class gives one exceptional set for all level intervals. This replaces
the Hölder and interpolation steps of the paper.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators
open MeasureTheory

/-! ### Lacunary separation -/

/-- Geometric domination of a set of levels in one residue class. -/
theorem ampGeometric_sum_le {Θ : ℝ} (hΘ : 1 < Θ) {g : ℕ} (hg : 1 ≤ g) (r : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j % g = r) :
    ∀ m : ℕ, m % g = r → (∀ j ∈ J, j < m) → ∑ j ∈ J, Θ ^ j ≤ Θ ^ m / (Θ ^ g - 1) := by
  have hg1 : 0 < Θ ^ g - 1 := by
    have := one_lt_pow₀ hΘ (by omega : g ≠ 0)
    linarith
  induction J using Finset.induction_on_max with
  | empty => intro m _ _; simp; positivity
  | insert a s ha ih =>
    intro m hm hlt
    have hnot : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have har : a % g = r := hJ a (Finset.mem_insert_self _ _)
    have ham : a < m := hlt a (Finset.mem_insert_self _ _)
    have hag : a + g ≤ m := by
      have h1 := Nat.div_add_mod a g
      have h2 := Nat.div_add_mod m g
      have h3 : a / g < m / g := by
        by_contra hcon
        push Not at hcon
        have := Nat.mul_le_mul_left g hcon
        omega
      have h4 := Nat.mul_le_mul_left g (Nat.succ_le_of_lt h3)
      rw [Nat.succ_eq_add_one, mul_add] at h4
      omega
    rw [Finset.sum_insert hnot]
    have h1 := ih (fun j hj => hJ j (Finset.mem_insert_of_mem hj)) a har ha
    have h2 : Θ ^ (a + g) ≤ Θ ^ m := pow_le_pow_right₀ hΘ.le hag
    calc Θ ^ a + ∑ j ∈ s, Θ ^ j ≤ Θ ^ a + Θ ^ a / (Θ ^ g - 1) := by linarith
      _ = Θ ^ (a + g) / (Θ ^ g - 1) := by rw [pow_add]; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 hg1.le

/-- Paper: e:torus-amplification. In one residue class the last nonzero term dominates. -/
theorem ampLacunary_zero {Θ cm cp : ℝ} (hΘ : 1 < Θ) (hcm : 0 < cm) (hcp : 0 ≤ cp) {g : ℕ}
    (hg : 1 ≤ g) (hsep : 1 + cp / cm < Θ ^ g) (r : ℕ) (J : Finset ℕ) (hJ : ∀ j ∈ J, j % g = r)
    (x : ℕ → ℝ) (hx : ∀ j ∈ J, x j ≠ 0 → cm * Θ ^ j ≤ |x j| ∧ |x j| ≤ cp * Θ ^ j)
    (hsum : ∑ j ∈ J, x j = 0) : ∀ j ∈ J, x j = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁, hne₁⟩ := hcon
  set J' := J.filter (fun j => x j ≠ 0) with hJ'
  have hJ'ne : J'.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hne₁⟩⟩
  set m := J'.max' hJ'ne with hm
  have hmJ' : m ∈ J' := J'.max'_mem hJ'ne
  have hmJ := Finset.mem_filter.mp hmJ'
  have hsum' : ∑ j ∈ J', x j = 0 := by rw [hJ', Finset.sum_filter_ne_zero]; exact hsum
  rw [← Finset.add_sum_erase _ _ hmJ'] at hsum'
  have hg1 : 0 < Θ ^ g - 1 := by
    have : 0 ≤ cp / cm := by positivity
    linarith
  have hgeom := ampGeometric_sum_le hΘ hg r (J'.erase m)
    (fun j hj => hJ j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1) m (hJ m hmJ.1)
    (fun j hj => lt_of_le_of_ne (J'.le_max' j (Finset.mem_of_mem_erase hj))
      (Finset.ne_of_mem_erase hj))
  have hbound : |∑ j ∈ J'.erase m, x j| ≤ cp * (Θ ^ m / (Θ ^ g - 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hgeom hcp))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)
    exact (hx j this.1 this.2).2
  have h1 : |x m| = |∑ j ∈ J'.erase m, x j| := by
    rw [show x m = -∑ j ∈ J'.erase m, x j by linarith, abs_neg]
  have h2 := (hx m hmJ.1 hmJ.2).1
  have hp : 0 < Θ ^ m := by positivity
  have h3 : cm * Θ ^ m ≤ cp * (Θ ^ m / (Θ ^ g - 1)) := by linarith
  have h4 : cp / cm < Θ ^ g - 1 := by linarith
  rw [div_lt_iff₀ hcm] at h4
  have h5 : cp * (Θ ^ m / (Θ ^ g - 1)) < cm * Θ ^ m := by
    rw [mul_div_assoc', div_lt_iff₀ hg1]
    nlinarith
  linarith

/-! ### Exact expectation of products -/

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem ampIntegrable_of_continuous (μ : Measure X) [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] {f : X → E} (hf : Continuous f) : Integrable f μ := by
  apply hf.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_compactSpace f

/-- Paper: e:line-product. The expectation of a product of trigonometric majorants over a set
of levels on which the frequencies are independent. -/
theorem ampIntegral_prod {ι : Type*} [Zero ι] [DecidableEq ι] (μ : Measure X)
    [IsProbabilityMeasure μ] (Γ : Finset ι) (h0 : (0 : ι) ∈ Γ) (c : ι → ℂ)
    (χ : ι → ℕ → X → ℂ) (hχ : ∀ k j, Continuous (χ k j)) (J : Finset ℕ)
    (hint : ∀ f : (j : ℕ) → j ∈ J → ι, (∀ j hj, f j hj ∈ Γ) →
      ∫ x, ∏ j ∈ J.attach, χ (f j.1 j.2) j.1 x ∂μ = if ∀ j hj, f j hj = 0 then 1 else 0) :
    ∫ x, ∏ j ∈ J, ∑ k ∈ Γ, c k * χ k j x ∂μ = c 0 ^ J.card := by
  classical
  simp_rw [Finset.prod_sum, Finset.prod_mul_distrib]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single (fun _ _ => (0 : ι))]
    · rw [hint _ (fun _ _ => h0)]
      simp
    · intro f hf hne
      rw [hint f (fun j hj => (Finset.mem_pi.mp hf) j hj), ite_eq_right, mul_zero]
      intro hall
      exact hne (funext fun j => funext fun hj => hall j hj)
    · intro hcon
      exact absurd (Finset.mem_pi.mpr fun _ _ => h0) hcon
  · intro f _
    refine (ampIntegrable_of_continuous μ ?_).const_mul _
    exact continuous_finsetProd _ fun j _ => hχ _ _

/-! ### Exceptional sets -/

/-- Paper: e:line. Markov's inequality in each residue class of levels. -/
theorem ampExceptional (μ : Measure X) [IsProbabilityMeasure μ] (F : ℕ → X → ℝ)
    (hF : ∀ j, Continuous (F j)) (hF0 : ∀ j x, 0 < F j x) (s : ℝ)
    {g : ℕ} (hg : 1 ≤ g) (j₀ : ℕ) (hs : 0 ≤ s)
    (hint : ∀ (r : ℕ) (J : Finset ℕ), (∀ j ∈ J, j₀ ≤ j ∧ j % g = r) →
      ∫ x, ∏ j ∈ J, F j x ∂μ = Real.exp (-s * J.card))
    (T : ℝ) (j₁ j₂ : ℕ) (hj₁ : j₀ ≤ j₁) :
    ∃ E : Set X, MeasurableSet E ∧ μ E ≤ ENNReal.ofReal (g * Real.exp (-T)) ∧
      ∀ x ∉ E, ∏ j ∈ Finset.Ico j₁ j₂, F j x ≤
        Real.exp (-s / 2 * (j₂ - j₁ : ℕ) + g * T) := by
  classical
  set S := Finset.Ico j₁ j₂ with hS
  set Sr : ℕ → Finset ℕ := fun r => S.filter (fun j => j % g = r) with hSr
  set lam : ℕ → ℝ := fun r => Real.exp (-s / 2 * (Sr r).card + T) with hlam
  have hcont : ∀ r, Continuous fun x => ∏ j ∈ Sr r, F j x := fun r =>
    continuous_finsetProd _ fun j _ => hF j
  refine ⟨⋃ r ∈ Finset.range g, {x | lam r ≤ ∏ j ∈ Sr r, F j x}, ?_, ?_, ?_⟩
  · exact Finset.measurableSet_biUnion _ fun r _ =>
      measurableSet_le measurable_const (hcont r).measurable
  · refine (measure_biUnion_finset_le _ _).trans ?_
    have hr : ∀ r ∈ Finset.range g, μ {x | lam r ≤ ∏ j ∈ Sr r, F j x} ≤
        ENNReal.ofReal (Real.exp (-T)) := by
      intro r _
      have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (f := fun x => ∏ j ∈ Sr r, F j x)
        (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun j _ => (hF0 j x).le)
        (ampIntegrable_of_continuous μ (hcont r)) (lam r)
      rw [hint r (Sr r) (fun j hj => by
        have := Finset.mem_filter.mp hj
        exact ⟨hj₁.trans (Finset.mem_Ico.mp this.1).1, this.2⟩)] at h1
      have h2 : 0 < lam r := Real.exp_pos _
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]
      have h3 : μ.real {x | lam r ≤ ∏ j ∈ Sr r, F j x} ≤ Real.exp (-s * (Sr r).card) / lam r := by
        rw [le_div_iff₀ h2, mul_comm]; exact h1
      refine h3.trans ?_
      rw [hlam, ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ s * (Sr r).card := by positivity
      linarith
    refine (Finset.sum_le_sum hr).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hx
    have hmaps : ∀ j ∈ S, j % g ∈ Finset.range g := fun j _ =>
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine (Finset.prod_le_prod₀ (fun r _ => Finset.prod_nonneg fun j _ => (hF0 j x).le)
      (fun r hr => (hx r hr).le)).trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hmaps, hS,
      Nat.card_Ico]

end GelfondSarnak.Spectral
