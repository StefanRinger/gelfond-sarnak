import GelfondSarnak.PisotNumeration.CLocStatement
import GelfondSarnak.PisotNumeration.CTorFourier

/-!
# Empirical laws of finitely many weighted points on the torus

Paper, c:pisot-local (proof): "Its nonzero-copy marginals supply test 4 for those copies".
A finite weighted family of torus points whose weighted character sums are small is
dominated (by its total mass) by a Fourier-good probability, namely its normalized empirical
law (`cloc_emp_domination`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The empirical measure `∑_ω mass(ω) δ_{pt(ω)}`. -/
def clocEmp {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] (mass : Ω → ℝ)
    (pt : Ω → UnitAddTorus ι) : Measure (UnitAddTorus ι) :=
  ∑ ω, ENNReal.ofReal (mass ω) • Measure.dirac (pt ω)

theorem clocEmp_apply {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] {mass : Ω → ℝ}
    (hm : ∀ ω, 0 ≤ mass ω) (pt : Ω → UnitAddTorus ι) {S : Set (UnitAddTorus ι)}
    (hS : MeasurableSet S) :
    (clocEmp mass pt S).toReal = ∑ ω, mass ω * S.indicator 1 (pt ω) := by
  unfold clocEmp
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hm ω)]
    congr 1
    by_cases h : pt ω ∈ S <;> simp [h]
  · intro ω _
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases h : pt ω ∈ S <;> simp [h]

theorem clocEmp_univ {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] {mass : Ω → ℝ}
    (hm : ∀ ω, 0 ≤ mass ω) (pt : Ω → UnitAddTorus ι) :
    clocEmp mass pt Set.univ = ENNReal.ofReal (∑ ω, mass ω) := by
  unfold clocEmp
  rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg (fun ω _ => hm ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp

theorem clocEmp_integral {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] {mass : Ω → ℝ}
    (hm : ∀ ω, 0 ≤ mass ω) (pt : Ω → UnitAddTorus ι) (f : C(UnitAddTorus ι, ℂ)) :
    ∫ x, f x ∂(clocEmp mass pt) = ∑ ω, (mass ω : ℂ) * f (pt ω) := by
  unfold clocEmp
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm ω)]
    simp [Complex.real_smul]
  · intro ω _
    exact (ctorTor_integrable _ f).smul_measure ENNReal.ofReal_ne_top

/-- A finite weighted family of torus points with small weighted character sums through
`Q^{η_*}` (relative to its total mass) is dominated by `C_dom` times a Fourier-good
probability, if `C_dom` is at least the total mass. -/
theorem cloc_emp_domination {Ω : Type} [Fintype Ω] {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω)
    (pt : Ω → UnitAddTorus (Fin (dimP β))) {Cdom CF ε N : ℝ} (hCF : 0 ≤ CF)
    (hQ : 0 ≤ csampQ β ε N)
    (hCdom : ∑ ω, mass ω ≤ Cdom)
    (hchar : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
      ‖∑ ω, (mass ω : ℂ) * mFourier k (pt ω)‖ ≤
        CF * csampQ β ε N ^ (-5 : ℝ) * ∑ ω, mass ω) :
    ∃ ν : Measure (UnitAddTorus (Fin (dimP β))), CLocFourierGood CF ε N ν ∧
      ∀ S : Set (UnitAddTorus (Fin (dimP β))), MeasurableSet S →
        ∑ ω, mass ω * S.indicator 1 (pt ω) ≤ Cdom * (ν S).toReal := by
  set M := ∑ ω, mass ω with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun ω _ => hm ω
  rcases hM0.lt_or_eq with hMpos | hMz
  · have hm' : ∀ ω, 0 ≤ mass ω / M := fun ω => div_nonneg (hm ω) hMpos.le
    refine ⟨clocEmp (fun ω => mass ω / M) pt, ⟨⟨?_⟩, fun k hk hkQ => ?_⟩, fun S hS => ?_⟩
    · rw [clocEmp_univ hm', ← Finset.sum_div, ← hM, div_self hMpos.ne', ENNReal.ofReal_one]
    · rw [clocEmp_integral hm']
      have e : ∑ ω, ((mass ω / M : ℝ) : ℂ) * mFourier k (pt ω) =
          (M : ℂ)⁻¹ * ∑ ω, (mass ω : ℂ) * mFourier k (pt ω) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        push_cast; ring
      rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMpos.le,
        inv_mul_le_iff₀ hMpos]
      calc _ ≤ CF * csampQ β ε N ^ (-5 : ℝ) * M := hchar k hk hkQ
        _ = M * (CF * csampQ β ε N ^ (-5 : ℝ)) := by ring
    · rw [clocEmp_apply hm' pt hS]
      have e : ∑ ω, mass ω / M * S.indicator 1 (pt ω) =
          M⁻¹ * ∑ ω, mass ω * S.indicator 1 (pt ω) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_; field_simp
      rw [e]
      have hI : 0 ≤ ∑ ω, mass ω * S.indicator 1 (pt ω) :=
        Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (by
          by_cases h : pt ω ∈ S <;> simp [h])
      have hI' : ∑ ω, mass ω * S.indicator 1 (pt ω) ≤ M := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have : S.indicator (1 : UnitAddTorus (Fin (dimP β)) → ℝ) (pt ω) ≤ 1 := by
          by_cases h : pt ω ∈ S <;> simp [h]
        nlinarith [hm ω]
      calc ∑ ω, mass ω * S.indicator 1 (pt ω)
          = M * (M⁻¹ * ∑ ω, mass ω * S.indicator 1 (pt ω)) := by field_simp
        _ ≤ Cdom * (M⁻¹ * ∑ ω, mass ω * S.indicator 1 (pt ω)) :=
            mul_le_mul_of_nonneg_right hCdom (by positivity)
  · refine ⟨volume, ⟨inferInstance, fun k hk _ => ?_⟩, fun S _ => ?_⟩
    · rw [ctorTor_integral_mFourier, if_neg hk, norm_zero]
      have : 0 ≤ csampQ β ε N ^ (-5 : ℝ) := by
        exact Real.rpow_nonneg hQ _
      exact mul_nonneg hCF this
    · have hz : ∀ ω, mass ω = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hm ω)).1 hMz.symm
        exact fun ω => this ω (Finset.mem_univ _)
      simp only [hz, zero_mul, Finset.sum_const_zero]
      have h0 : 0 ≤ Cdom := hCdom.trans' (by rw [← hMz])
      exact mul_nonneg h0 ENNReal.toReal_nonneg

end GelfondSarnak.PisotNumeration
