import GelfondSarnak.Automata.PermutationL2
import GelfondSarnak.Automata.GroupAverage
import GelfondSarnak.Automata.UnitaryGap
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Convex
import GelfondSarnak.Automata.BlockContraction
import GelfondSarnak.Automata.ActualBlockChoices

/-!
# Centered blocks in an arbitrary finite unitary representation

The centered space is the kernel of the explicit average over a normal
subgroup. This formulation applies directly to heterogeneous product
state sets, without identifying the different machines' state types.
The group, representation, original numerical choices and outgoing data
remain explicit throughout the strict block-gap theorem.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {G E : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U : G →* E ≃ₗᵢ[ℂ] E) (K : Subgroup G) [K.Normal]

/-- Paper: b:aut-centred-entry. The explicit normal-subgroup
average commutes with every represented transition. -/
theorem groupAverage_normal_commute (g : G) (x : E) :
    groupAverage (U.comp K.subtype) (U g x) =
      U g (groupAverage (U.comp K.subtype) x) := by
  simp only [groupAverage_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, map_smul, map_sum]
  congr 1
  have hpoint (k : K) : U (normalConjugation K g k) (U g x) = U g (U k x) := by
    have heq : (g * (k : G) * g⁻¹) * g = g * k := by simp [mul_assoc]
    simpa only [normalConjugation_coe, map_mul, LinearIsometryEquiv.coe_mul,
      Function.comp_apply] using congrArg (fun h : G => U h x) heq
  have h := Equiv.sum_comp (normalConjugation K g) (fun k : K => U k (U g x))
  simpa only [hpoint] using h.symm

/-- The actual orthogonal complement of the normal subgroup's fixed space. -/
def normalCenteredSpace : Submodule ℂ E :=
  LinearMap.ker (groupAverage (U.comp K.subtype)).toLinearMap

/-- Paper: b:aut-centred-entry. The explicit centered projection
lands in the invariant centered space. -/
theorem normal_centered_vector_mem (x : E) :
    x - groupAverage (U.comp K.subtype) x ∈ normalCenteredSpace U K := by
  change groupAverage (U.comp K.subtype) (x - groupAverage (U.comp K.subtype) x) = 0
  rw [map_sub, groupAverage_idempotent, sub_self]

/-- Paper: b:finite-window. Every transition preserves the actual
centered space for a normal subgroup. -/
theorem normalCenteredSpace_invariant (g : G) (x : E)
    (hx : x ∈ normalCenteredSpace U K) : U g x ∈ normalCenteredSpace U K := by
  change groupAverage (U.comp K.subtype) x = 0 at hx
  change groupAverage (U.comp K.subtype) (U g x) = 0
  rw [groupAverage_normal_commute, hx, map_zero]

/-- Paper: b:finite-window. The invariant centered subspace is
mapped onto itself by every actual unitary transition. -/
theorem normalCenteredSpace_map (g : G) :
    (normalCenteredSpace U K).map (U g).toLinearIsometry.toLinearMap = normalCenteredSpace U K := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact normalCenteredSpace_invariant U K g y hy
  · intro x hx
    apply Submodule.mem_map.mpr
    refine ⟨U g⁻¹ x, normalCenteredSpace_invariant U K g⁻¹ x hx, ?_⟩
    rw [map_inv]
    exact (U g).apply_symm_apply x

/-- The actual unitary action restricted to the centered space. -/
def normalCenteredUnitary (g : G) : normalCenteredSpace U K ≃ₗᵢ[ℂ] normalCenteredSpace U K :=
  (LinearIsometryEquiv.submoduleMap (normalCenteredSpace U K) (U g)).trans
    (LinearIsometryEquiv.ofEq _ _ (normalCenteredSpace_map U K g))

/-- The same restricted unitary, viewed over the real scalars. -/
def normalCenteredReal (g : G) : normalCenteredSpace U K ≃ₗᵢ[ℝ] normalCenteredSpace U K where
  toLinearEquiv := (normalCenteredUnitary U K g).toLinearEquiv.restrictScalars ℝ
  norm_map' x := (normalCenteredUnitary U K g).norm_map x

@[simp] theorem normalCenteredReal_apply_coe (g : G) (x : normalCenteredSpace U K) :
    (normalCenteredReal U K g x : E) = U g x := rfl

@[simp] theorem normalCenteredReal_symm_apply_coe (g : G) (x : normalCenteredSpace U K) :
    ((normalCenteredReal U K g).symm x : E) = (U g).symm x := by
  apply (U g).injective
  rw [(U g).apply_symm_apply]
  exact congrArg Subtype.val ((normalCenteredReal U K g).apply_symm_apply x)

/-- The actual stabilizer of a vector in the represented finite group. -/
def unitaryVectorStabilizer (x : E) : Subgroup G where
  carrier := {g | U g x = x}
  one_mem' := by change U 1 x = x; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh
    change U (g * h) x = x
    rw [map_mul]
    change U g (U h x) = x
    rw [hh, hg]
  inv_mem' := by
    intro g hg
    change U g⁻¹ x = x
    rw [map_inv]
    change (U g).symm x = x
    calc
      _ = (U g).symm (U g x) := congrArg (U g).symm hg.symm
      _ = x := (U g).symm_apply_apply x

/-- Paper: b:finite-window. Isolating the averaging subgroup in
the actual left-quotient closure excludes all common nonzero fixed
vectors on the centered space, in any actual unitary representation. -/
theorem normalCentered_eq_zero_of_leftQuotients {J : Type*} (action : J → G)
    (hisolated : K ≤ choiceComparisonGroup action) (x : normalCenteredSpace U K)
    (hfixed : ∀ r s : J, U (action r) ((U (action s)).symm (x : E)) = (x : E)) : x = 0 := by
  have hclosure : choiceComparisonGroup action ≤ unitaryVectorStabilizer U (x : E) := by
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨⟨r, s⟩, rfl⟩
    change U (action r * (action s)⁻¹) (x : E) = (x : E)
    simpa only [map_mul, map_inv, LinearIsometryEquiv.coe_mul,
      LinearIsometryEquiv.coe_inv, Function.comp_apply] using hfixed r s
  have hK (k : K) : U (k : G) (x : E) = (x : E) := hclosure (hisolated k.property)
  have haverage : groupAverage (U.comp K.subtype) (x : E) = (x : E) := by
    have hc : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [groupAverage_apply]
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, hK, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hzero : groupAverage (U.comp K.subtype) (x : E) = 0 := x.property
  exact Subtype.ext (haverage.symm.trans hzero)

/-- Paper: b:finite-window. The full backward block contracts on
the actual normal-centered space when its distinct comparison choices
have common outgoing data and isolate the normal averaging subgroup. -/
theorem normal_centered_block_strict_gap [FiniteDimensional ℂ E]
    {J T : Type*} [Fintype J] (action : J → G) (outgoing : J → T)
    (P : Finset J) (hP : P.Nonempty) (target : T) (hout : ∀ j ∈ P, outgoing j = target)
    (hisolated : K ≤ choiceComparisonGroup (fun j : P => action j.val)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ (row : T → normalCenteredSpace U K) (B : ℝ), 0 ≤ B →
        (∀ t, ‖row t‖ ≤ B) →
          ‖blockRowAverage (fun j => normalCenteredReal U K (action j)) outgoing row‖ ≤ c * B := by
  letI : FiniteDimensional ℝ (normalCenteredSpace U K) := FiniteDimensional.trans ℝ ℂ _
  letI : UniformConvexSpace (normalCenteredSpace U K) := by
    letI : InnerProductSpace ℝ (normalCenteredSpace U K) := InnerProductSpace.rclikeToReal ℂ _
    infer_instance
  apply blockRowAverage_strict_gap (fun j => normalCenteredReal U K (action j))
    outgoing P hP target hout
  intro x hfixed
  apply normalCentered_eq_zero_of_leftQuotients U K (fun j : P => action j.val) hisolated x
  intro r s
  have h := congrArg (fun y : normalCenteredSpace U K => (y : E)) (hfixed r s)
  simpa only [normalCenteredReal_apply_coe, normalCenteredReal_symm_apply_coe] using h

end
end GelfondSarnak.Automata
