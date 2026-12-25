import GelfondSarnak.Spectral.ScalarMass
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuous transfer through a finite kernel

A surjective continuous endomorphism of a compact abelian group is a
quotient map. Averaging over its finite kernel therefore defines a
continuous transfer operator, without any choice of measurable inverse
branches. The choice used to define its values disappears in the fibre
formula, and continuity follows from the quotient property.

The operator is positive, has norm at most one, satisfies the pullback
identity, and preserves the original Haar integral. These facts are
proved for the actual finite-kernel average.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Topology

variable {G : Type*} [AddCommGroup G]

/-- Paper: e:scalar. The normalized average over the translate of
the actual finite kernel, before descent through the endomorphism. -/
def kernelFibreAverage (A : G →+ G) [Fintype A.ker] (f : G → ℝ) (x : G) : ℝ :=
  (Fintype.card A.ker : ℝ)⁻¹ * ∑ k : A.ker, f (x + (k : G))

private theorem kernelFibreAverage_add_ker (A : G →+ G) [Fintype A.ker]
    (f : G → ℝ) (x : G) (u : A.ker) :
    kernelFibreAverage A f (x + (u : G)) = kernelFibreAverage A f x := by
  unfold kernelFibreAverage
  congr 1
  have he := Equiv.sum_comp (Equiv.addLeft u) (fun k : A.ker => f (x + (k : G)))
  change (∑ k : A.ker, f (x + ((u + k : A.ker) : G))) = _ at he
  simpa only [AddSubgroup.coe_add, add_assoc] using he

private theorem kernelFibreAverage_eq_of_map_eq (A : G →+ G) [Fintype A.ker]
    (f : G → ℝ) {x y : G} (h : A x = A y) :
    kernelFibreAverage A f x = kernelFibreAverage A f y := by
  let u : A.ker := ⟨y - x, by simp only [AddMonoidHom.mem_ker, map_sub, h, sub_self]⟩
  have hu : x + (u : G) = y := by dsimp [u]; abel
  rw [← hu]
  exact (kernelFibreAverage_add_ker A f x u).symm

/-- Paper: e:scalar. The actual inverse-fibre average as a linear
operator on functions. The value is independent of the chosen inverse
image whenever the endomorphism is surjective. -/
def kernelTransferFunction (A : G →+ G) [Fintype A.ker] :
    Module.End ℝ (G → ℝ) where
  toFun f y := kernelFibreAverage A f (Function.invFun A y)
  map_add' f g := by
    ext y
    simp [kernelFibreAverage, Finset.sum_add_distrib, mul_add]
  map_smul' a f := by
    ext y
    simp only [kernelFibreAverage, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Paper: e:scalar. The descended transfer at an image point is
exactly the normalized average over the translate of the finite kernel. -/
theorem kernelTransferFunction_apply_image (A : G →+ G) [Fintype A.ker]
    (hsurj : Function.Surjective A) (f : G → ℝ) (x : G) :
    kernelTransferFunction A f (A x) = kernelFibreAverage A f x := by
  exact kernelFibreAverage_eq_of_map_eq A f (Function.rightInverse_invFun hsurj (A x))

/-- Paper: e:scalar. Pullback factors pass through the actual
finite-kernel transfer, with no inverse-branch hypotheses. -/
theorem kernelTransferFunction_pullback (A : G →+ G) [Fintype A.ker]
    (hsurj : Function.Surjective A) (g h : G → ℝ) :
    kernelTransferFunction A ((fun x => g (A x)) * h) =
      g * kernelTransferFunction A h := by
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  simp only [Pi.mul_apply, kernelTransferFunction_apply_image A hsurj,
    kernelFibreAverage]
  have hk (k : A.ker) : A (x + (k : G)) = A x := by
    rw [map_add, k.property, add_zero]
  simp_rw [hk, ← Finset.mul_sum]
  ring

private theorem kernelTransferFunction_nonneg (A : G →+ G) [Fintype A.ker]
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (y : G) :
    0 ≤ kernelTransferFunction A f y := by
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg (fun k _ => hf _)

section Topology

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]

/-- Paper: e:scalar. Finite-kernel averaging descends to a
continuous function because the original surjective continuous
endomorphism is a quotient map. No inverse branch is assumed measurable. -/
theorem continuous_kernelTransferFunction (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (f : G → ℝ) (hf : Continuous f) : Continuous (kernelTransferFunction A f) := by
  apply (Topology.IsQuotientMap.of_surjective_continuous hsurj hA).continuous_iff.mpr
  have heq : kernelTransferFunction A f ∘ A = kernelFibreAverage A f := by
    funext x
    exact kernelTransferFunction_apply_image A hsurj f x
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum Finset.univ
    (fun k _ => hf.comp (continuous_id.add continuous_const)))

private def kernelTransferLinear (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) :
    C(G, ℝ) →ₗ[ℝ] C(G, ℝ) where
  toFun f := ⟨kernelTransferFunction A f,
    continuous_kernelTransferFunction A hA hsurj f f.continuous⟩
  map_add' f g := by
    ext x
    exact congrFun ((kernelTransferFunction A).map_add (f : G → ℝ) (g : G → ℝ)) x
  map_smul' a f := by
    ext x
    exact congrFun ((kernelTransferFunction A).map_smul a (f : G → ℝ)) x

private theorem kernelTransferLinear_norm_le (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) (f : C(G, ℝ)) :
    ‖kernelTransferLinear A hA hsurj f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  change ‖kernelTransferFunction A f (A x)‖ ≤ ‖f‖
  rw [kernelTransferFunction_apply_image A hsurj, kernelFibreAverage, norm_mul,
    norm_inv, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hcard : (0 : ℝ) < Fintype.card A.ker := by
    exact_mod_cast Fintype.card_pos
  calc
    (Fintype.card A.ker : ℝ)⁻¹ * ‖∑ k : A.ker, f (x + (k : G))‖ ≤
        (Fintype.card A.ker : ℝ)⁻¹ * ∑ k : A.ker, ‖f (x + (k : G))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (Fintype.card A.ker : ℝ)⁻¹ * ∑ _k : A.ker, ‖f‖ :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun k _ => f.norm_coe_le_norm _)) (inv_nonneg.mpr hcard.le)
    _ = ‖f‖ := by simp [mul_assoc, hcard.ne']

/-- Paper: e:scalar. The actual finite-kernel transfer as a
continuous linear operator on continuous real functions. -/
def kernelTransfer (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) :
    C(G, ℝ) →L[ℝ] C(G, ℝ) :=
  (kernelTransferLinear A hA hsurj).mkContinuous 1
    (fun f => by simpa using kernelTransferLinear_norm_le A hA hsurj f)

/-- Paper: e:scalar. The continuous transfer retains the original
finite-kernel formula, pointwise at every image point. -/
theorem kernelTransfer_apply_image (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) (f : C(G, ℝ)) (x : G) :
    kernelTransfer A hA hsurj f (A x) =
      (Fintype.card A.ker : ℝ)⁻¹ * ∑ k : A.ker, f (x + (k : G)) :=
  kernelTransferFunction_apply_image A hsurj f x

/-- Paper: e:scalar. The original finite-kernel transfer is a
contraction for the uniform norm. -/
theorem kernelTransfer_norm_le (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) (f : C(G, ℝ)) :
    ‖kernelTransfer A hA hsurj f‖ ≤ ‖f‖ :=
  kernelTransferLinear_norm_le A hA hsurj f

/-- Paper: e:scalar. The continuous finite-kernel transfer is
positive on the original cone of nonnegative functions. -/
theorem kernelTransfer_nonneg (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A) (f : C(G, ℝ))
    (hf : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ kernelTransfer A hA hsurj f x :=
  kernelTransferFunction_nonneg A f hf

section Measure

variable [MeasurableSpace G] [BorelSpace G]

/-- Paper: e:scalar. The original Haar integral is preserved by
finite-kernel transfer. This follows from Haar preservation of the
surjective endomorphism and translations, without inverse branches. -/
theorem integral_kernelTransfer (A : G →+ G) [Fintype A.ker]
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] (f : C(G, ℝ)) :
    (∫ x, kernelTransfer A hA hsurj f x ∂μ) = ∫ x, f x ∂μ := by
  have hpres : MeasurePreserving A μ μ := AddMonoidHom.measurePreserving hA hsurj rfl
  have hm : AEStronglyMeasurable (kernelTransfer A hA hsurj f) (Measure.map A μ) := by
    simpa only [hpres.map_eq] using (kernelTransfer A hA hsurj f).continuous.aestronglyMeasurable
  have hi (k : A.ker) : Integrable (fun x => f (x + (k : G))) μ :=
    (f.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcard : (Fintype.card A.ker : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A.ker).ne'
  calc
    (∫ x, kernelTransfer A hA hsurj f x ∂μ) =
        ∫ x, kernelTransfer A hA hsurj f (A x) ∂μ := by
      simpa only [hpres.map_eq] using integral_map hpres.measurable.aemeasurable hm
    _ = ∫ x, (Fintype.card A.ker : ℝ)⁻¹ * ∑ k : A.ker, f (x + (k : G)) ∂μ := by
      simp_rw [kernelTransfer_apply_image]
    _ = (Fintype.card A.ker : ℝ)⁻¹ * ∑ k : A.ker, ∫ x, f (x + (k : G)) ∂μ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun k _ => hi k)]
    _ = ∫ x, f x ∂μ := by
      simp_rw [integral_add_right_eq_self]
      simp [mul_assoc, hcard]

end Measure
end Topology
end GelfondSarnak.Spectral
