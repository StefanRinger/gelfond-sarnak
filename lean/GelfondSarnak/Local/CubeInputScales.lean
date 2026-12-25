module

public import GelfondSarnak.Local.CubeInputShifts

@[expose] public section

/-! # The prescribed upper drawing lengths fit every actual leaf cube -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter

/-- The literal `B_e = Q^(2 F_e)` at a created leaf coordinate. Internal values are unused. -/
def originalNodeDrawLength {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (i : Fin (parameterTree fixed).created.length) : ℕ :=
  localRadix fixed (localEpsilon fixed) N ^
    (2 * leafDifferenceExponent shape.degree (leafCount fixed)
      (i.val - (parameterTree fixed).processed.length))

/-- Paper: b:sp-iteration, b:sp-lowform. Every fixed finite direction budget fits the actual
prescribed drawing and leaf lengths, and the original `Q^6 B_e ≤ Y_e` stability margin holds
simultaneously. -/
theorem eventually_actual_leaf_cube_budget {shape : LocalShape} (fixed : LocalFixed shape)
    (A : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ i : Fin (parameterTree fixed).created.length,
      (parameterTree fixed).processed.length < i.val + 1 →
      ∀ a : ℕ, a ≤ A →
        (a + 1) * originalNodeDrawLength fixed N i ≤ originalNodeInputLength fixed N i ∧
        localRadix fixed (localEpsilon fixed) N ^ 6 * originalNodeDrawLength fixed N i ≤
          originalNodeInputLength fixed N i := by
  have hlarge := eventually_constant_le_rpow
    (power := localEpsilon fixed / 2)
    (div_pos (localEpsilon_pos fixed) (by norm_num)) ((A + 1 : ℕ) : ℝ)
  filter_upwards [hlarge, eventual_local_radix_bounds fixed] with N hlargeN hradix
  have hQlower : N ^ (localEpsilon fixed / 2) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) :=
    (hradix.2 fixed.reference.2.1).1.trans (by exact_mod_cast localBaseRadix_le_selected fixed _ _ fixed.reference.2.1)
  have hAQ : A + 1 ≤ localRadix fixed (localEpsilon fixed) N := by
    exact_mod_cast hlargeN.trans hQlower
  have hQ : 1 ≤ localRadix fixed (localEpsilon fixed) N := by omega
  intro i hi a ha
  have hlen := congrArg List.length (parameterTree_queue_partition fixed)
  simp only [List.length_append, List.length_map] at hlen
  have he : i.val - (parameterTree fixed).processed.length < leafCount fixed := by
    unfold leafCount
    have := i.isLt
    omega
  have hF := leafDifferenceExponent_pos shape.degree_pos (leafCount fixed)
    (i.val - (parameterTree fixed).processed.length)
  have hE := leafExponent_eq_ten_difference shape.degree (leafCount fixed) he
  have hexp : 2 * leafDifferenceExponent shape.degree (leafCount fixed)
      (i.val - (parameterTree fixed).processed.length) + 1 ≤
      leafExponent shape.degree (leafCount fixed) (i.val - (parameterTree fixed).processed.length) := by
    rw [hE]
    omega
  have hexp6 : 6 + 2 * leafDifferenceExponent shape.degree (leafCount fixed)
      (i.val - (parameterTree fixed).processed.length) ≤
      leafExponent shape.degree (leafCount fixed) (i.val - (parameterTree fixed).processed.length) := by
    rw [hE]
    omega
  simp only [originalNodeInputLength, if_neg (by omega : ¬ i.val + 1 ≤ (parameterTree fixed).processed.length),
    originalNodeDrawLength, actualUpperLeafLength]
  constructor
  · calc
      _ ≤ localRadix fixed (localEpsilon fixed) N *
          localRadix fixed (localEpsilon fixed) N ^
            (2 * leafDifferenceExponent shape.degree (leafCount fixed) (i.val - (parameterTree fixed).processed.length)) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [pow_succ]; ac_rfl
      _ ≤ _ := pow_le_pow_right₀ hQ hexp
  · rw [← pow_add]
    exact pow_le_pow_right₀ hQ hexp6

/-- Paper: b:sp-lowform. Every cube assembled from the actual upper lengths and a fixed direction
cap automatically meets the original enlarged-input bounds. -/
theorem eventually_actual_leafCubeShift_admissible {shape : LocalShape} (fixed : LocalFixed shape)
    (A : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (directions : Fin (parameterTree fixed).created.length → ℕ),
      (∀ i, directions i ≤ A) →
      ∀ (masks : (i : Fin (parameterTree fixed).created.length) → Finset (Fin (directions i)))
        (draws : (i : Fin (parameterTree fixed).created.length) →
          Fin (directions i) → Fin (originalNodeDrawLength fixed N i) × Fin (originalNodeDrawLength fixed N i)),
        AdmissibleLeafShift fixed N
          (leafCubeShift fixed directions (originalNodeDrawLength fixed N) masks draws) := by
  filter_upwards [eventually_actual_leaf_cube_budget fixed A] with N hbudget
  intro directions hdir masks draws
  apply leafCubeShift_admissible
  intro i hi
  exact (Nat.mul_le_mul_right _ (Nat.le_succ (directions i))).trans
    (hbudget i hi (directions i) (hdir i)).1

end GelfondSarnak.Local
