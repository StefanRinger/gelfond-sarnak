import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Uniform orbit laws of normal subgroups

These are exact finite sums. In particular, transporting an orbit average
uses normality of the subgroup and a genuine reindexing permutation.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- Conjugation restricts to a permutation of a normal subgroup. -/
def normalConjugation (K : Subgroup G) [K.Normal] (g : G) : K ≃ K where
  toFun k := ⟨g * k * g⁻¹, (inferInstance : K.Normal).conj_mem k k.property g⟩
  invFun k := ⟨g⁻¹ * k * g, (inferInstance : K.Normal).conj_mem' k k.property g⟩
  left_inv k := Subtype.ext (by simp [mul_assoc])
  right_inv k := Subtype.ext (by simp [mul_assoc])

@[simp] theorem normalConjugation_coe (K : Subgroup G) [K.Normal] (g : G) (k : K) :
    (normalConjugation K g k : G) = g * k * g⁻¹ := rfl

/-- Paper: b:aut-law. The scalar mean of the uniform subgroup orbit. -/
def orbitAverage (K : Subgroup G) (f : X → ℂ) (x : X) : ℂ :=
  (∑ k : K, f ((k : G) • x)) / (Fintype.card K : ℂ)

theorem subgroup_card_ne_zero (K : Subgroup G) : (Fintype.card K : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

@[simp] theorem orbitAverage_const (K : Subgroup G) (c : ℂ) (x : X) :
    orbitAverage K (fun _ => c) x = c := by
  simp [orbitAverage, nsmul_eq_mul, subgroup_card_ne_zero, mul_div_cancel_left₀]

theorem orbitAverage_add (K : Subgroup G) (f g : X → ℂ) (x : X) :
    orbitAverage K (f + g) x = orbitAverage K f x + orbitAverage K g x := by
  simp only [orbitAverage, Pi.add_apply, Finset.sum_add_distrib, add_div]

theorem orbitAverage_sub (K : Subgroup G) (f g : X → ℂ) (x : X) :
    orbitAverage K (f - g) x = orbitAverage K f x - orbitAverage K g x := by
  simp only [orbitAverage, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]

/-- Paper: b:aut-law. Uniform orbit laws are invariant under their
own subgroup action. -/
theorem orbitAverage_invariant (K : Subgroup G) (f : X → ℂ) (k : K) (x : X) :
    orbitAverage K f ((k : G) • x) = orbitAverage K f x := by
  unfold orbitAverage
  congr 1
  have h := Equiv.sum_comp (Equiv.mulRight k) (fun j : K => f ((j : G) • x))
  simpa only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_smul] using h

/-- Paper: b:aut-law. Normality transports the uniform law exactly,
with no independence assumption on the initial point. -/
theorem orbitAverage_transport (K : Subgroup G) [K.Normal]
    (f : X → ℂ) (g : G) (x : X) :
    orbitAverage K f (g • x) = orbitAverage K (fun y => f (g • y)) x := by
  unfold orbitAverage
  congr 1
  have h := Equiv.sum_comp (normalConjugation K g) (fun k : K => f ((k : G) • (g • x)))
  simpa only [normalConjugation_coe, mul_smul, inv_smul_smul] using h.symm

/-- Paper: b:aut-decomposition. Averaging is a projection. -/
theorem orbitAverage_idempotent (K : Subgroup G) (f : X → ℂ) (x : X) :
    orbitAverage K (orbitAverage K f) x = orbitAverage K f x := by
  change (∑ k : K, orbitAverage K f ((k : G) • x)) / (Fintype.card K : ℂ) =
    orbitAverage K f x
  simp only [orbitAverage_invariant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (subgroup_card_ne_zero K)

/-- Paper: b:aut-decomposition. The balanced part has exactly zero
uniform subgroup average. -/
theorem orbitAverage_centered (K : Subgroup G) (f : X → ℂ) (x : X) :
    orbitAverage K (f - orbitAverage K f) x = 0 := by
  rw [orbitAverage_sub, orbitAverage_idempotent, sub_self]

/-- Paper: b:aut-law. Taking an orbit average preserves any uniform
bound on the modulus of the output. -/
theorem norm_orbitAverage_le (K : Subgroup G) (f : X → ℂ) (B : ℝ)
    (hf : ∀ x : X, ‖f x‖ ≤ B) (x : X) : ‖orbitAverage K f x‖ ≤ B := by
  have hcard : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [orbitAverage, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hcard).mpr
  calc
    ‖∑ k : K, f ((k : G) • x)‖ ≤ ∑ k : K, ‖f ((k : G) • x)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : K, B := Finset.sum_le_sum fun k _ => hf _
    _ = B * Fintype.card K := by simp [mul_comm]

end
end GelfondSarnak.Automata
