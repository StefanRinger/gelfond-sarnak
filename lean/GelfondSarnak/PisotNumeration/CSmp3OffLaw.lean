import GelfondSarnak.PisotNumeration.CSampLocalHyp
import GelfondSarnak.PisotNumeration.CTorFourier
import GelfondSarnak.PisotNumeration.CTorEndo
import GelfondSarnak.Differencing.Interval

/-!
# The uniform law of finitely many torus points

Paper, proof of Proposition `c:arithmetic-sampling`, the original offsets: the dominating
probability is the law of the offset under the uniform measure on the full `y` interval.

`csmp3Unif L pt = L^{−1} ∑_{n < L} δ_{pt(n)}`: a probability for `L ≥ 1`
(`csmp3Unif_prob`), `ν(S) = L^{−1} ∑_{n<L} 1_S(pt n)` (`csmp3Unif_apply`), and for points
`pt n = ctorProj(F(A₀ + n))` its character means are interval means of `e(k·F)`
(`csmp3Unif_fourier`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus

/-- The uniform law of `pt 0, …, pt (L−1)`. -/
def csmp3Unif {ι : Type} [Fintype ι] (L : ℕ) (pt : ℕ → UnitAddTorus ι) :
    Measure (UnitAddTorus ι) :=
  ∑ n ∈ Finset.range L, ENNReal.ofReal (1 / L) • Measure.dirac (pt n)

theorem csmp3_indicator_le {ι : Type} (S : Set (UnitAddTorus ι)) (x : UnitAddTorus ι) :
    0 ≤ S.indicator (1 : UnitAddTorus ι → ℝ) x ∧ S.indicator (1 : UnitAddTorus ι → ℝ) x ≤ 1 := by
  by_cases h : x ∈ S <;> simp [h]

theorem csmp3Unif_apply {ι : Type} [Fintype ι] (L : ℕ) (pt : ℕ → UnitAddTorus ι)
    {S : Set (UnitAddTorus ι)} (hS : MeasurableSet S) :
    (csmp3Unif L pt S).toReal = (1 / L : ℝ) * ∑ n ∈ Finset.range L, S.indicator 1 (pt n) := by
  unfold csmp3Unif
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    by_cases h : pt n ∈ S <;> simp [h]
  · intro n _
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases h : pt n ∈ S <;> simp [h]

theorem csmp3Unif_prob {ι : Type} [Fintype ι] {L : ℕ} (hL : 1 ≤ L) (pt : ℕ → UnitAddTorus ι) :
    IsProbabilityMeasure (csmp3Unif L pt) := by
  constructor
  unfold csmp3Unif
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel hL0.ne',
    ENNReal.ofReal_one]

theorem csmp3Unif_integral {ι : Type} [Fintype ι] (L : ℕ) (pt : ℕ → UnitAddTorus ι)
    (f : C(UnitAddTorus ι, ℂ)) :
    ∫ x, f x ∂(csmp3Unif L pt) = (L : ℂ)⁻¹ * ∑ n ∈ Finset.range L, f (pt n) := by
  unfold csmp3Unif
  rw [integral_finsetSum_measure, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity)]
    simp [Complex.real_smul]
  · intro n _
    exact (ctorTor_integrable _ f).smul_measure ENNReal.ofReal_ne_top

/-- Character means of the uniform law of lifted points are interval means. -/
theorem csmp3Unif_fourier {n : ℕ} (L : ℕ) (A₀ : ℤ) (F : ℤ → Fin n → ℝ) (k : Fin n → ℤ) :
    ∫ x, mFourier k x ∂(csmp3Unif L (fun m => ctorProj (F (A₀ + m)))) =
      intervalMean A₀ L (fun z => e (cupRow k (F z))) := by
  rw [csmp3Unif_integral]
  unfold intervalMean intervalSum
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  show _ = e (cupRow k (F (A₀ + m)))
  rw [ctorTor_mFourier_proj, e_eq_exp, cupRow]
  congr 1
  push_cast
  ring

end GelfondSarnak.PisotNumeration
