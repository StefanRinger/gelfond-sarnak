import GelfondSarnak.Automata.OrbitAverage
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Pi

/-!
# Actual permutation representations on finite Hilbert spaces

The representation is the coordinate permutation on `EuclideanSpace`,
so its norm is the Hilbert norm required by the window argument. A
separate fibre-centering calculation proves that a single isolated
coordinate action already eliminates every common fixed vector.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {X G : Type*} [Fintype X]

/-- The actual coordinate permutation on a finite complex Hilbert space. -/
def permutationL2 (e : Equiv.Perm X) : EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

@[simp] theorem permutationL2_apply (e : Equiv.Perm X) (f : EuclideanSpace ℂ X) (x : X) :
    permutationL2 e f x = f (e.symm x) := rfl

/-- Paper: b:finite-window. Coordinate permutations give an actual
unitary representation, with the multiplication order of left quotients. -/
def permutationL2Hom : Equiv.Perm X →*
    (EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ X) where
  toFun := permutationL2
  map_one' := by ext f x; rfl
  map_mul' e d := by ext f x; rfl

variable [Group G] [MulAction G X]

/-- The Hilbert-space representation induced by an actual finite-set action. -/
def actionL2Hom : G →* (EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ X) :=
  permutationL2Hom.comp (MulAction.toPermHom G X)

@[simp] theorem actionL2Hom_apply (g : G) (f : EuclideanSpace ℂ X) (x : X) :
    actionL2Hom g f x = f (g⁻¹ • x) := rfl

/-- Paper: b:finite-window. The actual state action preserves the
Euclidean norm exactly, including for noncommuting transition groups. -/
theorem actionL2Hom_norm (g : G) (f : EuclideanSpace ℂ X) :
    ‖actionL2Hom g f‖ = ‖f‖ := (actionL2Hom g).norm_map f

section Coordinates

variable {ι V : Type*} [Fintype ι] [Fintype V] [MulAction G V]

/-- Simultaneous actual state actions at the vertices of a finite array. -/
def vertexActionHom : (ι → G) →* Equiv.Perm (ι → V) where
  toFun g := Equiv.piCongrRight fun i => MulAction.toPerm (g i)
  map_one' := by ext x i; exact one_smul G (x i)
  map_mul' g h := by ext x i; exact mul_smul (g i) (h i) (x i)

@[simp] theorem vertexActionHom_apply (g : ι → G) (x : ι → V) (i : ι) :
    vertexActionHom g x i = g i • x i := rfl

/-- The actual unitary representation on the complete product state set. -/
def vertexL2Hom : (ι → G) →*
    (EuclideanSpace ℂ (ι → V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → V)) :=
  permutationL2Hom.comp vertexActionHom

@[simp] theorem vertexL2Hom_apply (g : ι → G) (f : EuclideanSpace ℂ (ι → V))
    (x : ι → V) : vertexL2Hom g f x = f (fun i => (g i)⁻¹ • x i) := rfl

/-- Paper: b:aut-vertex-tuples. A single supported group element
acts on precisely one coordinate of the product state set. -/
theorem vertexL2Hom_single_apply (i : ι) (g : G) (f : EuclideanSpace ℂ (ι → V))
    (x : ι → V) :
    vertexL2Hom (Pi.mulSingle i g) f x = f (Function.update x i (g⁻¹ • x i)) := by
  rw [vertexL2Hom_apply]
  apply congrArg (fun y : ι → V => f y)
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Pi.mulSingle_eq_of_ne hji, Function.update_of_ne hji]

variable [Fintype G]

/-- Average only along the carry-kernel orbit in one specified fibre. -/
def fibreAverage (K : Subgroup G) (i : ι) (f : EuclideanSpace ℂ (ι → V))
    (x : ι → V) : ℂ :=
  orbitAverage K (fun v => f (Function.update x i v)) (x i)

/-- The explicit single-coordinate centering condition. -/
def FibreCentered (K : Subgroup G) (i : ι) (f : EuclideanSpace ℂ (ι → V)) : Prop :=
  ∀ x : ι → V, fibreAverage K i f x = 0

/-- Paper: b:finite-window. A fibre-centered vector fixed by every
isolated carry-kernel action at that fibre is zero. This uses the actual
product-state action, not an assumed tensor-product fixed-vector claim. -/
theorem fibreCentered_eq_zero_of_single_fixed (K : Subgroup G) (i : ι)
    (f : EuclideanSpace ℂ (ι → V)) (hcenter : FibreCentered K i f)
    (hfix : ∀ k : K, vertexL2Hom (Pi.mulSingle i (k : G)) f = f) : f = 0 := by
  ext x
  have hpoint : ∀ k : K, f (Function.update x i ((k : G) • x i)) = f x := by
    intro k
    have h := congrArg (fun v : EuclideanSpace ℂ (ι → V) => v x) (hfix k⁻¹)
    simpa only [vertexL2Hom_single_apply, Subgroup.coe_inv, inv_inv] using h
  have hmean : fibreAverage K i f x = f x := by
    unfold fibreAverage orbitAverage
    simp only [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ (f x) (subgroup_card_ne_zero K)
  exact hmean.symm.trans (hcenter x)

end Coordinates
end
end GelfondSarnak.Automata
