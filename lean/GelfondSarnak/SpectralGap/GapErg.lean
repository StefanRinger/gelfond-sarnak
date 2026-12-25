import GelfondSarnak.SpectralGap.GapFibre
import GelfondSarnak.Spectral.MatrixFourierTransfer
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Ergodicity of nonsingular integral torus endomorphisms

Paper: e:invariant (ergodicity step). If no nonzero integral frequency row is periodic under the
transpose of a nonsingular integral matrix `A`, then every bounded measurable function on the letter
torus which is almost everywhere invariant under `z ↦ A z` is almost everywhere constant.

The proof is Fourier-analytic: invariance and measure preservation give
`F̂(Aᵀ k) = F̂(k)`; for `k ≠ 0` the orbit of `k` is injective, so Parseval forces
`F̂(k) = 0`,
and the `L²` Fourier expansion shows that `F` agrees with its mean almost everywhere.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter
open scoped ComplexConjugate Matrix ENNReal

/-- The normalized measure on the unit circle, as in `Mathlib.Analysis.Fourier.AddCircleMulti`. -/
local instance gapErgMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem gapErg_volume_eq (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))) = letterTorusHaar d := rfl

/-- Iterates of the frequency pullback are the transpose powers. -/
theorem gapErg_iterate_pullback {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (k : Fin d → ℤ)
    (p : ℕ) : (integerFrequencyPullback A)^[p] k = (A.transpose ^ p) *ᵥ k := by
  induction p generalizing k with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, ← Matrix.mulVec_mulVec]
    congr 1
    simp [integerFrequencyPullback, Matrix.mulVec_transpose]

theorem gapErg_mFourier_eq_torusPhase {d : ℕ} (k : Fin d → ℤ) (z : GapT d) :
    UnitAddTorus.mFourier k z = torusPhase k z := rfl

theorem gapErg_pullback_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (k : Fin d → ℤ) :
    integerFrequencyPullback A (-k) = -integerFrequencyPullback A k := by
  simp [integerFrequencyPullback, Matrix.neg_vecMul]

/-- Invariant functions have pullback-invariant Fourier coefficients. -/
theorem gapErg_coeff_invariant {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0)
    (f : GapT d → ℂ) (hf : AEStronglyMeasurable f (letterTorusHaar d))
    (hinv : ∀ᵐ z ∂letterTorusHaar d, f (integerTorusHom A z) = f z) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f (integerFrequencyPullback A k) =
      UnitAddTorus.mFourierCoeff f k := by
  have hmp := measurePreserving_integerTorusHom A hdet
  unfold UnitAddTorus.mFourierCoeff
  rw [gapErg_volume_eq]
  have h1 : ∀ z : GapT d, UnitAddTorus.mFourier (-integerFrequencyPullback A k) z =
      UnitAddTorus.mFourier (-k) (integerTorusHom A z) := by
    intro z
    rw [gapErg_mFourier_eq_torusPhase, gapErg_mFourier_eq_torusPhase, ← gapErg_pullback_neg,
      torusPhase_integerTorusHom]
  simp_rw [h1]
  have h2 : (fun z : GapT d => UnitAddTorus.mFourier (-k) (integerTorusHom A z) • f z)
      =ᵐ[letterTorusHaar d]
      fun z => UnitAddTorus.mFourier (-k) (integerTorusHom A z) • f (integerTorusHom A z) := by
    filter_upwards [hinv] with z hz
    rw [hz]
  rw [integral_congr_ae h2]
  have hg : AEStronglyMeasurable (fun y : GapT d => UnitAddTorus.mFourier (-k) y • f y)
      (Measure.map (integerTorusHom A) (letterTorusHaar d)) := by
    rw [hmp.map_eq]
    exact ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable).smul hf
  have := integral_map hmp.measurable.aemeasurable hg
  rw [hmp.map_eq] at this
  exact this.symm

/-- Paper: e:invariant (ergodicity step). Ergodicity of a nonsingular integral torus endomorphism
without periodic nonzero frequency rows, in the form of a.e. constancy of bounded invariant
functions. -/
theorem gap_ergodic {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0)
    (hrow : ∀ k : Fin d → ℤ, k ≠ 0 → ∀ p : ℕ, 0 < p → (A.transpose ^ p) *ᵥ k ≠ k)
    (F : GapT d → ℝ) (hF : MeasureTheory.AEStronglyMeasurable F (letterTorusHaar d))
    (hb : ∀ z, |F z| ≤ 1)
    (hinv : ∀ᵐ z ∂letterTorusHaar d, F (integerTorusHom A z) = F z) :
    ∃ c : ℝ, ∀ᵐ z ∂letterTorusHaar d, F z = c := by
  set f : GapT d → ℂ := fun z => (F z : ℂ) with hfdef
  have hfm : AEStronglyMeasurable f (letterTorusHaar d) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hF
  have hfinv : ∀ᵐ z ∂letterTorusHaar d, f (integerTorusHom A z) = f z := by
    filter_upwards [hinv] with z hz
    simp only [hfdef, hz]
  have hmem : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [gapErg_volume_eq]
    refine MemLp.of_bound hfm 1 (Eventually.of_forall fun z => ?_)
    simpa [hfdef, Complex.norm_real] using hb z
  set fL := hmem.toLp f with hfL
  have hcoe : ∀ k, UnitAddTorus.mFourierCoeff (fL : UnitAddTorus (Fin d) → ℂ) k =
      UnitAddTorus.mFourierCoeff f k := by
    intro k
    unfold UnitAddTorus.mFourierCoeff
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with z hz
    rw [hz]
  have hsum : Summable fun k => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
    have := (UnitAddTorus.hasSum_sq_mFourierCoeff fL).summable
    simpa only [hcoe] using this
  set g := integerFrequencyPullback A with hg
  have hginj : Function.Injective g := integerFrequencyPullback_injective A hdet
  have hzero : ∀ k, k ≠ 0 → UnitAddTorus.mFourierCoeff f k = 0 := by
    intro k hk
    have horb : Function.Injective fun n : ℕ => g^[n] k := by
      refine Function.Injective.of_lt_imp_ne fun m n hmn heq => ?_
      have h' : g^[n] k = g^[m] (g^[n - m] k) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn.le]
      rw [h'] at heq
      have := (hginj.iterate m) heq
      exact hrow k hk (n - m) (Nat.sub_pos_of_lt hmn) (by
        rw [← gapErg_iterate_pullback]; exact this.symm)
    have hconst : ∀ n : ℕ, UnitAddTorus.mFourierCoeff f (g^[n] k) =
        UnitAddTorus.mFourierCoeff f k := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', gapErg_coeff_invariant A hdet f hfm hfinv, ih]
    have hs := (hsum.comp_injective horb).tendsto_atTop_zero
    simp only [Function.comp_def, hconst] at hs
    have := tendsto_nhds_unique tendsto_const_nhds hs
    simpa using this
  -- The Fourier expansion collapses to the constant term.
  have hser := UnitAddTorus.hasSum_mFourier_series_L2 fL
  have hsingle : HasSum
      (fun i => UnitAddTorus.mFourierCoeff (fL : UnitAddTorus (Fin d) → ℂ) i •
      UnitAddTorus.mFourierLp 2 i)
      (UnitAddTorus.mFourierCoeff (fL : UnitAddTorus (Fin d) → ℂ) 0 •
        UnitAddTorus.mFourierLp 2 0) := by
    apply hasSum_single
    intro i hi
    rw [hcoe, hzero i hi, zero_smul]
  have heqL := hser.unique hsingle
  set c0 := UnitAddTorus.mFourierCoeff (fL : UnitAddTorus (Fin d) → ℂ) 0
  refine ⟨c0.re, ?_⟩
  have hae : (fL : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      ((c0 • UnitAddTorus.mFourierLp 2 (0 : Fin d → ℤ) : Lp ℂ 2 volume) :
        UnitAddTorus (Fin d) → ℂ) := by
    rw [heqL]
  rw [← gapErg_volume_eq]
  filter_upwards [hae, hmem.coeFn_toLp,
    Lp.coeFn_smul c0 (UnitAddTorus.mFourierLp 2 (0 : Fin d → ℤ)),
    UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 0] with z h1 h2 h3 h4
  rw [← hfL] at h2
  rw [h2, h3, Pi.smul_apply, h4, UnitAddTorus.mFourier_zero] at h1
  simp only [hfdef, ContinuousMap.one_apply, smul_eq_mul, mul_one] at h1
  have := congrArg Complex.re h1
  simpa using this

end GelfondSarnak.Spectral
