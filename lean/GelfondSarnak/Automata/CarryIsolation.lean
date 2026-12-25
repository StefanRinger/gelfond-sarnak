import GelfondSarnak.Automata.CarryQuotient

/-!
# Carry comparisons generate the canonical carry relations

This file proves the finite group calculation after the carry-pair
construction in `b:finite-window`. The comparisons are the actual two-digit
ones, including the first carry at the endpoint `q`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

variable {q : ℕ} {G H : Type*} [Group G] [Group H]

/-- The two-digit group value on the interval from zero to the first carry.
Only indices at most `q` enter the carry comparison argument. -/
def twoDigitControl (hq : 2 ≤ q) (a : Fin q → G) (d : ℕ) : G :=
  if hd : d < q then a ⟨0, by omega⟩ * a ⟨d, hd⟩
  else a ⟨1, by omega⟩ * a ⟨0, by omega⟩

def controlIncrement (hq : 2 ≤ q) (a : Fin q → G) : G :=
  (a ⟨0, by omega⟩)⁻¹ * a ⟨1, by omega⟩

@[simp] theorem twoDigitControl_zero (hq : 2 ≤ q) (a : Fin q → G) :
    twoDigitControl hq a 0 = a ⟨0, by omega⟩ * a ⟨0, by omega⟩ := by
  simp [twoDigitControl, show 0 < q by omega]

@[simp] theorem twoDigitControl_one (hq : 2 ≤ q) (a : Fin q → G) :
    twoDigitControl hq a 1 = a ⟨0, by omega⟩ * a ⟨1, by omega⟩ := by
  simp [twoDigitControl, show 1 < q by omega]

@[simp] theorem twoDigitControl_base (hq : 2 ≤ q) (a : Fin q → G) :
    twoDigitControl hq a q = a ⟨1, by omega⟩ * a ⟨0, by omega⟩ := by
  simp [twoDigitControl]

theorem twoDigitControl_of_lt (hq : 2 ≤ q) (a : Fin q → G) (d : ℕ) (hd : d < q) :
    twoDigitControl hq a d = a ⟨0, by omega⟩ * a ⟨d, hd⟩ := by
  simp only [twoDigitControl, dif_pos hd]

theorem twoDigitControl_increment (hq : 2 ≤ q) (a : Fin q → G) :
    (twoDigitControl hq a 0)⁻¹ * twoDigitControl hq a 1 = controlIncrement hq a := by
  simp [controlIncrement, mul_assoc]

/-- The exact quotient of a carry comparison by its flat counterpart. -/
def carryComparisonRelation (hq : 2 ≤ q) (a : Fin q → G) (d : ℕ) : G :=
  twoDigitControl hq a (d + 1) * (twoDigitControl hq a 1)⁻¹ *
    (twoDigitControl hq a d * (twoDigitControl hq a 0)⁻¹)⁻¹

@[simp] theorem carryComparisonRelation_zero (hq : 2 ≤ q) (a : Fin q → G) :
    carryComparisonRelation hq a 0 = 1 := by
  simp only [carryComparisonRelation, Nat.zero_add, mul_inv_cancel, inv_one, mul_one]

theorem step_of_carryComparison_eq_one (hq : 2 ≤ q) (a : Fin q → G) (d : ℕ)
    (h : carryComparisonRelation hq a d = 1) :
    twoDigitControl hq a (d + 1) = twoDigitControl hq a d * controlIncrement hq a := by
  have heq : twoDigitControl hq a (d + 1) * (twoDigitControl hq a 1)⁻¹ =
      twoDigitControl hq a d * (twoDigitControl hq a 0)⁻¹ := mul_inv_eq_one.mp h
  calc
    _ = (twoDigitControl hq a (d + 1) * (twoDigitControl hq a 1)⁻¹) *
        twoDigitControl hq a 1 := by simp [mul_assoc]
    _ = (twoDigitControl hq a d * (twoDigitControl hq a 0)⁻¹) *
        twoDigitControl hq a 1 := congrArg (fun x => x * twoDigitControl hq a 1) heq
    _ = _ := by rw [mul_assoc, twoDigitControl_increment]

/-- Paper: b:finite-window. The actual carry comparisons force all
affine digit relations and the single conjugacy relation defining K.
This is a noncommutative group calculation, not a scalar approximation. -/
theorem carry_comparisons_force_affine (hq : 2 ≤ q) (a : Fin q → G)
    (hcomp : ∀ d : ℕ, 1 ≤ d → d < q → carryComparisonRelation hq a d = 1) :
    (∀ d : Fin q, a d = a ⟨0, by omega⟩ * controlIncrement hq a ^ d.val) ∧
      (a ⟨0, by omega⟩)⁻¹ * controlIncrement hq a * a ⟨0, by omega⟩ =
        controlIncrement hq a ^ q := by
  have hJ : ∀ d : ℕ, d ≤ q → twoDigitControl hq a d =
      twoDigitControl hq a 0 * controlIncrement hq a ^ d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hdq : d < q := by omega
      have hc : carryComparisonRelation hq a d = 1 := by
        by_cases hd0 : d = 0
        · subst d
          exact carryComparisonRelation_zero hq a
        · exact hcomp d (by omega) hdq
      rw [step_of_carryComparison_eq_one hq a d hc, ih hdq.le, pow_succ, mul_assoc]
  have hdigit : ∀ d : Fin q, a d = a ⟨0, by omega⟩ * controlIncrement hq a ^ d.val := by
    intro d
    have h := hJ d.val d.isLt.le
    rw [twoDigitControl_of_lt hq a d.val d.isLt, twoDigitControl_zero] at h
    apply mul_left_cancel (a := a ⟨0, by omega⟩)
    simpa only [mul_assoc] using h
  refine ⟨hdigit, ?_⟩
  have h := hJ q le_rfl
  rw [twoDigitControl_base, twoDigitControl_zero] at h
  have hone : a ⟨1, by omega⟩ = a ⟨0, by omega⟩ * controlIncrement hq a := by
    simpa only [pow_one] using hdigit ⟨1, by omega⟩
  rw [hone] at h
  simp only [mul_assoc] at h
  have hmove : controlIncrement hq a * a ⟨0, by omega⟩ =
      a ⟨0, by omega⟩ * controlIncrement hq a ^ q := mul_left_cancel h
  calc
    _ = (a ⟨0, by omega⟩)⁻¹ * (controlIncrement hq a * a ⟨0, by omega⟩) := mul_assoc _ _ _
    _ = (a ⟨0, by omega⟩)⁻¹ * (a ⟨0, by omega⟩ * controlIncrement hq a ^ q) :=
      congrArg (fun x => (a ⟨0, by omega⟩)⁻¹ * x) hmove
    _ = _ := by simp [mul_assoc]

theorem map_twoDigitControl (φ : G →* H) (hq : 2 ≤ q) (a : Fin q → G) (d : ℕ) :
    φ (twoDigitControl hq a d) = twoDigitControl hq (fun j => φ (a j)) d := by
  by_cases hd : d < q
  · simp only [twoDigitControl, dif_pos hd, map_mul]
  · simp only [twoDigitControl, dif_neg hd, map_mul]

theorem map_carryComparisonRelation (φ : G →* H) (hq : 2 ≤ q) (a : Fin q → G) (d : ℕ) :
    φ (carryComparisonRelation hq a d) =
      carryComparisonRelation hq (fun j => φ (a j)) d := by
  simp only [carryComparisonRelation, map_mul, map_inv, map_twoDigitControl]

/-- Paper: b:finite-window. Once every conjugate of the displayed
generators can be isolated, the whole normal closure can be isolated at
the same vertex. The ambient tuple subgroup need not itself be normal. -/
theorem normalClosure_single_mem {ι : Type*} (D : Subgroup (ι → G)) (i : ι) (T : Set G)
    (hT : ∀ g ∈ T, ∀ σ : G, Pi.mulSingle i (σ * g * σ⁻¹) ∈ D)
    {k : G} (hk : k ∈ Subgroup.normalClosure T) : Pi.mulSingle i k ∈ D := by
  let e : G →* (ι → G) := MonoidHom.mulSingle (fun _ : ι => G) i
  have hle : Subgroup.normalClosure T ≤ D.comap e := by
    change Subgroup.closure (Group.conjugatesOfSet T) ≤ D.comap e
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨g, hg, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨σ, rfl⟩ := isConj_iff.mp hc
    exact hT g hg σ
  exact hle hk

namespace ResetFrame

variable {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S}
  (F : ResetFrame M)

/-- Paper: b:finite-window. A normal subgroup containing K₁ and the
actual carry comparisons already contains the canonical carry kernel K.
Thus the geometric construction need only supply its displayed finite
comparison families; the remaining relations are proved here. -/
theorem carryKernel_le_of_comparison_relations (hq : 2 ≤ q)
    (N : Subgroup F.transitionGroup) [N.Normal]
    (hK₁ : F.imageKernel ≤ N)
    (hcomp : ∀ d : ℕ, 1 ≤ d → d < q → carryComparisonRelation hq F.baseDigit d ∈ N) :
    F.carryKernel hq ≤ N := by
  let π := QuotientGroup.mk' N
  let a : Fin q → F.transitionGroup ⧸ N := fun d => π (F.baseDigit d)
  have hcomp' : ∀ d : ℕ, 1 ≤ d → d < q → carryComparisonRelation hq a d = 1 := by
    intro d hd hdq
    have h : π (carryComparisonRelation hq F.baseDigit d) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hcomp d hd hdq)
    simpa only [map_carryComparisonRelation, a] using h
  obtain ⟨ha, hc⟩ := carry_comparisons_force_affine hq a hcomp'
  have ha' (d : Fin q) : π (F.baseDigit d) =
      π (F.zeroElement hq) * π (F.increment hq) ^ d.val := by
    simpa only [a, controlIncrement, zeroElement, increment, map_mul, map_inv] using ha d
  have hc' : (π (F.zeroElement hq))⁻¹ * π (F.increment hq) * π (F.zeroElement hq) =
      π (F.increment hq) ^ q := by
    simpa only [a, controlIncrement, zeroElement, increment, map_mul, map_inv] using hc
  apply Subgroup.normalClosure_le_normal
  intro g hg
  rcases hg with h | h
  · exact hK₁ h
  · rcases h with ⟨d, rfl⟩ | rfl
    · apply (QuotientGroup.eq_one_iff (F.digitRelation hq d)).mp
      change π (F.digitRelation hq d) = 1
      simp only [digitRelation, map_mul, map_inv, map_pow]
      rw [ha', mul_inv_cancel]
    · apply (QuotientGroup.eq_one_iff (F.carryRelation hq)).mp
      change π (F.carryRelation hq) = 1
      simp only [carryRelation, map_mul, map_inv, map_pow]
      rw [hc', mul_inv_cancel]

end ResetFrame
end
end GelfondSarnak.Automata
