import GelfondSarnak.Spectral.OrderedLists
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Uniform laws of orbits and the abstract degree obstruction

Paper: e:degree. A uniformly chosen element of a finite group moves a point uniformly over its
orbit. The ordered-list lemma then bounds an orbit from below.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {G Y : Type*} [Group G] [Fintype G] [MulAction G Y]

/-- The orbit of a point, as a finite set. -/
def witOrbit [DecidableEq Y] (x : Y) : Finset Y := Finset.univ.image fun g : G => g • x

theorem witFiber_card [DecidableEq Y] (x y : Y) (hy : y ∈ witOrbit (G := G) x) :
    (Finset.univ.filter fun g : G => g • x = y).card =
      (Finset.univ.filter fun g : G => g • x = x).card := by
  obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.card_nbij' (fun g => g₀⁻¹ * g) (fun g => g₀ * g) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg, inv_smul_smul]
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg]
  · intro g _; simp
  · intro g _; simp

/-- Paper: e:degree. Sums over the group are sums over the orbit. -/
theorem witOrbit_sum [DecidableEq Y] (x : Y) (f : Y → ℝ) :
    (∑ g : G, f (g • x)) * (witOrbit (G := G) x).card =
      (Fintype.card G) * ∑ y ∈ witOrbit (G := G) x, f y := by
  classical
  set O := witOrbit (G := G) x
  set s := (Finset.univ.filter fun g : G => g • x = x).card
  have hmaps : ∀ g ∈ (Finset.univ : Finset G), g • x ∈ O := fun g _ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ g)
  have h1 : ∑ g : G, f (g • x) = ∑ y ∈ O, s * f y := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
      Finset.sum_const, nsmul_eq_mul, witFiber_card x y hy]
  have h2 : (Fintype.card G : ℝ) = O.card * s := by
    have := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ] at this
    rw [this, Nat.cast_sum, Finset.sum_congr rfl (fun y hy => by rw [witFiber_card x y hy]),
      Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, ← Finset.mul_sum]
  ring

/-- Paper: e:degree. The value at a uniformly moved point has the uniform law of the values
on the orbit. -/
theorem witOrbit_listLaw [DecidableEq Y] (x : Y) (φ : Y → ℝ) :
    HasUniformListLaw (FiniteLaw.uniform G) (fun g => φ (g • x))
      (fun i => φ ((witOrbit (G := G) x).equivFin.symm i)) := by
  intro f
  rw [FiniteLaw.uniform_real]
  have h := witOrbit_sum (G := G) x (fun y => f (φ y))
  have hO : 0 < (witOrbit (G := G) x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩⟩
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ i, f (φ ((witOrbit (G := G) x).equivFin.symm i)) =
      ∑ y ∈ witOrbit (G := G) x, f (φ y) := by
    rw [← Finset.sum_coe_sort (witOrbit (G := G) x)]
    exact Equiv.sum_comp (witOrbit (G := G) x).equivFin.symm (fun y => f (φ y))
  simp only
  have hO' : (0 : ℝ) < (witOrbit (G := G) x).card := by exact_mod_cast hO
  rw [eq_inv_mul_iff_mul_eq₀ hO'.ne', hsum]
  calc _ = (Fintype.card G : ℝ)⁻¹ * ((∑ g, f (φ (g • x))) * (witOrbit (G := G) x).card) := by
        ring
    _ = _ := by rw [h, ← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul]

/-- Paper: e:degree, abstract form. If `U + V` is the logarithm at a point whose orbit has total
logarithm zero and exactly one nonnegative value, while `U` and `V` are moved by group elements
related through a bijection of the group, then the orbit of `y` is not larger than that of `x`. -/
theorem witDegree_abstract [DecidableEq Y] (x x' y : Y) (L : Y → ℝ) (q : ℝ) (hq : 0 < q)
    (π : G ≃ G) (hπ : ∀ g : G, L (g • x') = L (π g • x))
    (hsum : ∀ g : G, L (g • x) + L (g • x') = q * L (g • y))
    (hzero : ∑ z ∈ witOrbit (G := G) y, L z = 0)
    (hone : ((witOrbit (G := G) y).filter fun z => 0 ≤ L z).card = 1) :
    (witOrbit (G := G) y).card ≤ (witOrbit (G := G) x).card := by
  classical
  set m := (witOrbit (G := G) x).card
  have hm : 0 < m :=
    Finset.card_pos.mpr ⟨x, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩⟩
  have hn : 0 < (witOrbit (G := G) y).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩⟩
  set p := FiniteLaw.uniform G
  set u : Fin m → ℝ := fun i => L ((witOrbit (G := G) x).equivFin.symm i) / q
  have hU : HasUniformListLaw p (fun g => L (g • x) / q) u :=
    witOrbit_listLaw x (fun z => L z / q)
  have hV : HasUniformListLaw p (fun g => L (g • x') / q) u := by
    intro f
    rw [← hU f, FiniteLaw.uniform_real, FiniteLaw.uniform_real]
    congr 1
    simp_rw [hπ]
    exact Equiv.sum_comp π (fun g => f (L (g • x) / q))
  have hUV : ∀ g, L (g • x) / q + L (g • x') / q = L (g • y) := fun g => by
    rw [← add_div, hsum g]; field_simp
  have hW := witOrbit_listLaw (G := G) y L
  have hmean : p.real (fun g => L (g • x) / q + L (g • x') / q) = 0 := by
    simp_rw [hUV]
    rw [show (fun g => L (g • y)) = fun g => id (L (g • y)) from rfl, hW id]
    simp only [id]
    rw [← Finset.sum_coe_sort (witOrbit (G := G) y) L] at hzero
    rw [Equiv.sum_comp (witOrbit (G := G) y).equivFin.symm (fun z => L z), hzero, mul_zero]
  have hprob := orderedLists_nonneg_probability hm p _ _ u u hU hV hmean.ge
  simp_rw [hUV] at hprob
  rw [hW (fun t => if 0 ≤ t then 1 else 0)] at hprob
  have hcount : ∑ i, (if 0 ≤ L ((witOrbit (G := G) y).equivFin.symm i) then (1 : ℝ) else 0) =
      1 := by
    rw [Equiv.sum_comp (witOrbit (G := G) y).equivFin.symm
      (fun z => if 0 ≤ L z then (1 : ℝ) else 0)]
    rw [Finset.sum_coe_sort (witOrbit (G := G) y) (fun z => if 0 ≤ L z then (1 : ℝ) else 0),
      ← Finset.sum_filter, Finset.sum_const, hone]
    simp
  rw [hcount, mul_one] at hprob
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < (witOrbit (G := G) y).card := by exact_mod_cast hn
  rw [inv_le_inv₀ h1 h2] at hprob
  exact_mod_cast hprob

end GelfondSarnak.Spectral
