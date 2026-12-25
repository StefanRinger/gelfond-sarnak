import GelfondSarnak.Automata.FunctionCubes
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fourier coefficients from the actual two-point Haar correlation

The one-direction norm-averaged cube bounds the square of every Fourier
coefficient. The argument applies to the original bounded function; it
requires neither a phase representation nor nonvanishing values.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

/-- Paper: b:aut-progressions. The zero-dimensional actual
function cube is exactly the original function value. -/
theorem functionCube_zero {G : Type*} [AddCommGroup G]
    (f : G → ℂ) (z : Fin 0 → G) (x : G) : functionCube f z x = f x := by
  unfold functionCube
  rw [Fintype.prod_subsingleton _ (∅ : CubeVertex 0)]
  simp [conjugatePow]

/-- Paper: b:aut-progressions. The one-direction actual cube
is the original two-point correlation, including its complex conjugation. -/
theorem functionCube_one {G : Type*} [AddCommGroup G]
    (f : G → ℂ) (z : Fin 1 → G) (x : G) :
    functionCube f z x = f x * conj (f (x + z 0)) := by
  rw [← Fin.cons_self_tail z, functionCube_cons]
  simp only [functionCube_zero, Fin.cons_zero]

/-- Paper: b:aut-progressions. The original one-direction
norm-averaged cube uses precisely the Haar mean of absolute correlations. -/
theorem functionWindowCorrelation_one {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (f : G → ℂ) :
    functionWindowCorrelation μ f 1 =
      ∫ t, ‖∫ x, f x * conj (f (x + t)) ∂μ‖ ∂μ := by
  unfold functionWindowCorrelation
  simp_rw [functionCube_one]
  exact (measurePreserving_piUnique (fun _ : Fin 1 => μ)).integral_comp'
    (fun t => ‖∫ x, f x * conj (f (x + t)) ∂μ‖)

/-- Paper: b:aut-progressions. Every unitary character twist
has squared Haar Fourier coefficient bounded by the actual averaged
absolute two-point correlation of the original bounded function. -/
theorem haar_fourier_norm_sq_le_correlation {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] [MeasurableAdd₂ G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (f : G → ℂ) (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1)
    (character : AddChar G ℂ) (hcharacter : Measurable character)
    (hunit : ∀ x, ‖character x‖ = 1) :
    ‖∫ x, f x * character x ∂μ‖ ^ 2 ≤ functionWindowCorrelation μ f 1 := by
  let g : G → ℂ := fun x => f x * character x
  have hgmeas : Measurable g := hf.mul hcharacter
  have hgnorm (x : G) : ‖g x‖ ≤ 1 := by
    simpa only [g, norm_mul, hunit, mul_one] using hbound x
  have hcorrMeas : Measurable (fun p : G × G => g p.1 * conj (g (p.1 + p.2))) :=
    (hgmeas.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp
        (hgmeas.comp (measurable_fst.add measurable_snd)))
  have hcorrIntegrable : Integrable
      (fun p : G × G => g p.1 * conj (g (p.1 + p.2))) (μ.prod μ) := by
    apply Integrable.of_bound hcorrMeas.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro p
    rw [norm_mul, Complex.norm_conj]
    simpa only [one_mul] using
      mul_le_mul (hgnorm p.1) (hgnorm (p.1 + p.2)) (norm_nonneg _) zero_le_one
  have hcharacterPair (x t : G) :
      character x * conj (character (x + t)) = conj (character t) := by
    rw [AddChar.map_add_eq_mul, map_mul, ← mul_assoc, Complex.mul_conj', hunit]
    norm_num
  have hpoint (x t : G) :
      g x * conj (g (x + t)) = conj (character t) * (f x * conj (f (x + t))) := by
    dsimp only [g]
    rw [map_mul]
    calc
      _ = (character x * conj (character (x + t))) *
          (f x * conj (f (x + t))) := by ring
      _ = _ := by rw [hcharacterPair]
  have hinner (t : G) :
      ‖∫ x, g x * conj (g (x + t)) ∂μ‖ =
        ‖∫ x, f x * conj (f (x + t)) ∂μ‖ := by
    simp_rw [hpoint]
    rw [integral_const_mul, norm_mul, Complex.norm_conj, hunit, one_mul]
  rw [functionWindowCorrelation_one]
  calc
    _ = ‖∫ x, ∫ t, g x * conj (g (x + t)) ∂μ ∂μ‖ := by
      rw [haar_double_correlation_eq_norm_sq, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ = ‖∫ t, ∫ x, g x * conj (g (x + t)) ∂μ ∂μ‖ := by
      rw [integral_integral_swap hcorrIntegrable]
    _ ≤ ∫ t, ‖∫ x, g x * conj (g (x + t)) ∂μ‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = _ := by simp_rw [hinner]

end
end GelfondSarnak.Automata
