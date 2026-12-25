import GelfondSarnak.Morphic.RationalFreq

/-!
# Frequency zero of Lemma d:short-projected: from functions of height to `A°`

Paper, Lemma d:short-projected, second assertion: "Moreover the distance of `L_{H,0}(bA)` from
the space of functions of height alone is `O((log H)^{−1/2})` in `L²`." And in its proof: "The
limiting distance to functions of height is therefore `O((log H)^{−1/2})`. Rational projection
fixes those functions and commutes with `b, S`, giving the same bound for `L_{H,0}(bA°)`."

* `height_fixed`: functions of height are fixed by the rational projection (the shift does not
  move the height).

The second assertion itself is `ZeroFreqHeightSqrt` in `ZeroFreqSqrt.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

/-- `L_{H,α}V` represents `L_{H,α}F` when `V` represents `F`. -/
theorem shortSum_ae {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ)
    {F : ModelPt → ℂ} {V : Lp ℂ 2 ξ} (hV : (V : ModelPt → ℂ) =ᵐ[ξ] F) (H : ℕ) (α : ℝ) :
    ((shortLin (koopman hS) H α V : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ] shortAvg H α F := by
  rw [shortLin_apply]
  have hsum := Lp.coeFn_fun_finsetSum (Finset.range H)
    (fun j => shortCoeff H α j • (⇑(koopman hS))^[j + 1] V)
  have hk : ∀ k : ℕ, (((⇑(koopman hS))^[k] V : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ]
      fun ω => F (modelShift^[k] ω) := fun k =>
    (koopman_iterate_ae_Lp hS V k).trans (hV.comp_tendsto
      (hS.iterate k).quasiMeasurePreserving.tendsto_ae)
  have hall : ∀ᵐ ω ∂ξ, ∀ k : ℕ,
      (((⇑(koopman hS))^[k] V : Lp ℂ 2 ξ) : ModelPt → ℂ) ω = F (modelShift^[k] ω) :=
    ae_all_iff.mpr hk
  have hsm : ∀ j : ℕ, ∀ᵐ ω ∂ξ, ((shortCoeff H α j • (⇑(koopman hS))^[j + 1] V : Lp ℂ 2 ξ) :
      ModelPt → ℂ) ω =
        shortCoeff H α j * (((⇑(koopman hS))^[j + 1] V : Lp ℂ 2 ξ) : ModelPt → ℂ) ω :=
    fun j => (Lp.coeFn_smul _ _).mono fun ω h => by rw [h]; rfl
  have hsm' := ae_all_iff.mpr hsm
  filter_upwards [hsum, hall, hsm'] with ω e1 e2 e3
  rw [e1]
  simp_rw [e3, e2]
  simp only [shortAvg, shortCoeff]

theorem iterate_mul_invariant {f : ModelPt → ℂ} {m : ℕ} (h : ∀ ω, f (modelShift^[m] ω) = f ω)
    (k : ℕ) (ω : ModelPt) : f (modelShift^[m * k] ω) = f ω := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, ih, h]

/-- Functions of height are fixed by the rational projection: the shift does not move the
height coordinate, so they are eigenvectors with eigenvalue one. -/
theorem height_fixed {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ) {φ : ℝ → ℂ}
    (hφ : MemLp (fun ω : ModelPt => φ ω.1) 2 ξ) :
    rationalProjection (koopman hS) (hφ.toLp _) = hφ.toLp _ := by
  rw [rationalProjection, Submodule.starProjection_eq_self_iff]
  refine Submodule.le_topologicalClosure _
    (mem_span_rationalEigenvectors_of_iterate (koopman hS) le_rfl ?_)
  rw [Function.iterate_one]
  refine Lp.ext ?_
  have h1 := koopman_iterate_ae_Lp hS (hφ.toLp _) 1
  rw [Function.iterate_one] at h1
  have h2 := hφ.coeFn_toLp.comp_tendsto hS.quasiMeasurePreserving.tendsto_ae
  filter_upwards [h1, h2, hφ.coeFn_toLp] with ω e1 e2 e3
  rw [e1, Function.comp_apply, Function.iterate_one]
  have e2' : ((hφ.toLp _ : Lp ℂ 2 ξ) : ModelPt → ℂ) (modelShift ω) = φ (modelShift ω).1 := e2
  rw [e2', e3]
  rfl

end

end GelfondSarnak.Morphic
