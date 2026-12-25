import GelfondSarnak.Spectral.KernelJensen

/-!
# Original orbit products and the continuous kernel transfer

The actual continuous transfer iterates are identified with inverse-fibre
averages of the original weighted orbit products. Their Haar masses
therefore inherit the proved Jensen lower bound. No inverse-branch data
or assumed transfer-iterate identity is used.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Topology

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]

/-- Paper: e:scalar. The original weighted orbit product as a
continuous function, with its continuity proved from the original factors. -/
def continuousScalarOrbitWeight (A : G →+ G) (hA : Continuous A)
    (D : C(G, ℂ)) (h₀ : C(G, ℝ)) (n : ℕ) : C(G, ℝ) :=
  ⟨scalarOrbitWeight A D h₀ n,
    continuous_scalarOrbitWeight A D h₀ hA D.continuous h₀.continuous n⟩

/-- Paper: e:scalar. The original continuous real kernel transfer
satisfies the pullback rule on the same continuous-function space. -/
theorem kernelTransfer_pullback (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) (g h : C(G, ℝ)) :
    kernelTransfer A hA hsurj (g.comp ⟨A, hA⟩ * h) =
      g * kernelTransfer A hA hsurj h := by
  ext x
  exact congrFun (kernelTransferFunction_pullback A hsurj g h) x

/-- Paper: e:scalar. Pullback by the original `n`th iterate passes
through exactly `n` continuous kernel transfers. -/
theorem kernelTransfer_pow_pullback (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (n : ℕ) (g h : C(G, ℝ)) :
    (kernelTransfer A hA hsurj ^ n) (g.comp ⟨A^[n], hA.iterate n⟩ * h) =
      g * (kernelTransfer A hA hsurj ^ n) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      have hp : g.comp ⟨A^[n + 1], hA.iterate (n + 1)⟩ =
          (g.comp ⟨A^[n], hA.iterate n⟩).comp ⟨A, hA⟩ := by
        ext x
        exact congrArg g (Function.iterate_succ_apply A n x)
      rw [hp, kernelTransfer_pullback, ih]

/-- Paper: e:scalar. The actual continuous scalar-transfer iterate
equals the normalized iterated kernel average of the original orbit
product. This is derived from the proved pullback rule. -/
theorem scalarKernelTransfer_pow_orbit (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (growth : ℝ) (D : C(G, ℂ)) (h₀ : C(G, ℝ)) (n : ℕ) :
    (scalarKernelTransfer A hA hsurj growth D ^ n) h₀ =
      (growth ^ n)⁻¹ • (kernelTransfer A hA hsurj ^ n)
        (continuousScalarOrbitWeight A hA D h₀ n) := by
  let q : C(G, ℝ) := ⟨fun x => ‖D x‖ ^ 2, D.continuous.norm.pow 2⟩
  induction n with
  | zero =>
      ext x
      simp [continuousScalarOrbitWeight, scalarOrbitWeight]
  | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih]
      change growth⁻¹ • kernelTransfer A hA hsurj
        (q * ((growth ^ n)⁻¹ • (kernelTransfer A hA hsurj ^ n)
          (continuousScalarOrbitWeight A hA D h₀ n))) = _
      rw [mul_smul_comm, map_smul, smul_smul,
        ← kernelTransfer_pow_pullback A hA hsurj n q
          (continuousScalarOrbitWeight A hA D h₀ n)]
      have hw : q.comp ⟨A^[n], hA.iterate n⟩ *
          continuousScalarOrbitWeight A hA D h₀ n =
            continuousScalarOrbitWeight A hA D h₀ (n + 1) := by
        ext x
        change ‖D (A^[n] x)‖ ^ 2 * scalarOrbitWeight A D h₀ n x =
          scalarOrbitWeight A D h₀ (n + 1) x
        simp only [scalarOrbitWeight, Finset.prod_range_succ]
        ring
      rw [hw, ← ContinuousLinearMap.mul_apply, ← pow_succ', pow_succ growth, mul_inv_rev]

/-- Paper: e:scalar. Every iterate of the actual continuous
normalized squared-modulus transfer preserves nonnegativity. -/
theorem scalarKernelTransfer_pow_nonneg (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (growth : ℝ) (hgrowth : 0 < growth) (D : C(G, ℂ))
    (h₀ : C(G, ℝ)) (hh₀ : ∀ x, 0 ≤ h₀ x) (n : ℕ) :
    ∀ x, 0 ≤ (scalarKernelTransfer A hA hsurj growth D ^ n) h₀ x := by
  induction n with
  | zero => exact hh₀
  | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      intro x
      change 0 ≤ growth⁻¹ * kernelTransfer A hA hsurj
        (⟨fun y => ‖D y‖ ^ 2, D.continuous.norm.pow 2⟩ *
          (scalarKernelTransfer A hA hsurj growth D ^ n) h₀) x
      apply mul_nonneg (inv_nonneg.mpr hgrowth.le)
      apply kernelTransfer_nonneg
      intro y
      exact mul_nonneg (sq_nonneg _) (ih y)

variable [MeasurableSpace G] [BorelSpace G]

/-- Paper: e:scalar. Every power of the actual continuous kernel
transfer preserves the original Haar integral. -/
theorem integral_kernelTransfer_pow (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] (h : C(G, ℝ)) (n : ℕ) :
    (∫ x, (kernelTransfer A hA hsurj ^ n) h x ∂μ) = ∫ x, h x ∂μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, integral_kernelTransfer, ih]

/-- Paper: e:scalar. The mass of the actual continuous transfer
iterate equals the normalized mass of the original weighted orbit product. -/
theorem integral_scalarKernelTransfer_pow (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    (growth : ℝ) (D : C(G, ℂ)) (h₀ : C(G, ℝ)) (n : ℕ) :
    (∫ x, (scalarKernelTransfer A hA hsurj growth D ^ n) h₀ x ∂μ) =
      (growth ^ n)⁻¹ * ∫ x, scalarOrbitWeight A D h₀ n x ∂μ := by
  rw [scalarKernelTransfer_pow_orbit]
  simp only [ContinuousMap.smul_apply]
  rw [integral_smul, integral_kernelTransfer_pow, smul_eq_mul]
  rfl

/-- Paper: e:scalar. Failure of the strict logarithmic gap gives
the original positive Jensen mass bound for every actual continuous
transfer iterate. -/
theorem scalarKernelTransfer_mass_lower_bound (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] [IsProbabilityMeasure μ]
    (D : C(G, ℂ)) (h₀ : C(G, ℝ))
    (hD : ∀ᵐ x ∂μ, D x ≠ 0) (hh₀ : ∀ᵐ x ∂μ, 0 < h₀ x)
    (hlogD : Integrable (fun x => Real.log ‖D x‖) μ)
    (hlog₀ : Integrable (fun x => Real.log (h₀ x)) μ)
    (growth : ℝ) (hgrowth : 0 < growth)
    (hnogap : Real.log growth ≤ 2 * ∫ x, Real.log ‖D x‖ ∂μ) :
    0 < Real.exp (∫ x, Real.log (h₀ x) ∂μ) ∧
      ∀ n : ℕ, Real.exp (∫ x, Real.log (h₀ x) ∂μ) ≤
        ∫ x, (scalarKernelTransfer A hA hsurj growth D ^ n) h₀ x ∂μ := by
  have hp : MeasurePreserving A μ μ := AddMonoidHom.measurePreserving hA hsurj rfl
  obtain ⟨hpos, hmass⟩ := normalizedScalarMass_lower_bound μ A D h₀ hp hA
    D.continuous h₀.continuous hD hh₀ hlogD hlog₀ growth hgrowth hnogap
  refine ⟨hpos, fun n => ?_⟩
  rw [integral_scalarKernelTransfer_pow]
  exact hmass n

end GelfondSarnak.Spectral
