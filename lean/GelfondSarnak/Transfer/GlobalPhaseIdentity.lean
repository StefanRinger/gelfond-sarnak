module

public import GelfondSarnak.Transfer.GlobalShape
public import GelfondSarnak.Transfer.PolynomialOriginalWindows
public import GelfondSarnak.Transfer.InactiveChannels
public import GelfondSarnak.Targets.Global

@[expose] public section

/-! # The original polynomial model is exactly the global phase -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Targets Local

/-- Paper: b:digital-estimate, b:sp-pol. The original global scalar frequencies are exactly the
strongly additive scalar digit characters, with the identical common zero extension. -/
theorem globalPhase_eq_digitProduct (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (n : ℕ) :
    globalPhase data input positions frequency twist n =
      if ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
        nonnegativeArgument input (n + positions a j) then
        e (twist.eval (n : ℝ)) *
          ∏ label : (Σ a : Fin data.bases.count, Fin (data.positionCount a)),
            digitCharacter (data.bases.base label.1)
              (fun d => frequency label.1 label.2 * (d : ℝ))
              (Int.floor (input ((n + positions label.1 label.2 : ℕ) : ℝ))).toNat
      else 0 := by
  unfold globalPhase
  split_ifs
  · rw [e_add, e_sum, Fintype.prod_sigma]
    congr 1
    apply Finset.prod_congr rfl
    intro a _
    rw [e_sum]
    apply Finset.prod_congr rfl
    intro j _
    simp only [digitCharacter, weightedDigitSum_scalar, floorDigitSum]
  · rfl

/-- Conjugation keeps the common zero extension exactly equal to zero. -/
theorem conjugatePow_zero (n : ℕ) : conjugatePow n 0 = 0 := by
  apply norm_eq_zero.mp
  rw [norm_conjugatePow]
  simp

/-- Paper: b:sp-pol, b:sp-I, b:sp-II. For either one or two groups, the exact original signed
polynomial phase is the product of the actual global phases at the original multiplicative
arguments. Both sides vanish at precisely the same negative-floor arguments. -/
theorem originalPolynomialPhase_eq_globalPhase_product (data : GlobalData)
    (degree groups : ℕ) (hdegree : 1 ≤ degree) (hgroups : groups = 1 ∨ groups = 2)
    (P : Polynomial ℝ) (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (multiplier : Fin groups → ℕ) (n : ℕ) :
    originalPolynomialPhase (globalLocalShape data degree groups hdegree hgroups) P
      (fun a j d => frequency a j * (d : ℝ))
      (fun group => (multiplier group : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      ∏ group : Fin groups,
        conjugatePow group.val (globalPhase data P.eval positions frequency twist (multiplier group * n)) := by
  let good (group : Fin groups) : Prop := ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
    nonnegativeArgument P.eval (multiplier group * n + positions a j)
  have hguard : (∀ label : LocalLabel (globalLocalShape data degree groups hdegree hgroups),
      0 ≤ Int.floor (P.eval ((multiplier label.1 : ℝ) * (n : ℝ) + (positions label.2.1 label.2.2 : ℝ)))) ↔
      ∀ group, good group := by
    constructor
    · intro h group a j
      simpa only [nonnegativeArgument, Nat.cast_add, Nat.cast_mul] using h (group, ⟨a,j⟩)
    · intro h label
      simpa only [nonnegativeArgument, Nat.cast_add, Nat.cast_mul] using h label.1 label.2.1 label.2.2
  by_cases hall : ∀ group, good group
  · rw [originalPolynomialPhase, if_pos (hguard.mpr hall), e_sum, Fintype.prod_prod_type]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro group _
    rw [globalPhase_eq_digitProduct, if_pos (hall group), conjugatePow_mul, conjugatePow_prod, conjugatePow_e]
    simp only [globalLocalShape, Nat.cast_mul, Nat.cast_add]
    rfl
  · rw [originalPolynomialPhase, if_neg (fun h => hall (hguard.mp h))]
    obtain ⟨group, hgroup⟩ := not_forall.mp hall
    symm
    apply Finset.prod_eq_zero_iff.mpr
    refine ⟨group, Finset.mem_univ _, ?_⟩
    rw [globalPhase_eq_digitProduct, if_neg hgroup, conjugatePow_zero]

/-- Paper: b:sp-I. The one-group original model is the literal global phase on the original Type-I
multiplicative input. -/
theorem originalPolynomialPhase_eq_globalPhase_typeI (data : GlobalData)
    (degree : ℕ) (hdegree : 1 ≤ degree) (P : Polynomial ℝ)
    (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (multiplier n : ℕ) :
    originalPolynomialPhase (globalLocalShape data degree 1 hdegree (Or.inl rfl)) P
      (fun a j d => frequency a j * (d : ℝ)) (fun _ => (multiplier : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      globalPhase data P.eval positions frequency twist (multiplier * n) := by
  simpa only [Fin.prod_univ_one, Fin.val_zero, conjugatePow] using
    originalPolynomialPhase_eq_globalPhase_product data degree 1 hdegree (Or.inl rfl)
      P positions frequency twist (fun _ => multiplier) n

/-- Paper: b:sp-II. The two-group original model is exactly f(m₁n) times the conjugate of f(m₂n),
including the common zero extension. -/
theorem originalPolynomialPhase_eq_globalPhase_typeII (data : GlobalData)
    (degree : ℕ) (hdegree : 1 ≤ degree) (P : Polynomial ℝ)
    (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (multiplier : Fin 2 → ℕ) (n : ℕ) :
    originalPolynomialPhase (globalLocalShape data degree 2 hdegree (Or.inr rfl)) P
      (fun a j d => frequency a j * (d : ℝ)) (fun group => (multiplier group : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ) =
      globalPhase data P.eval positions frequency twist (multiplier 0 * n) *
        conj (globalPhase data P.eval positions frequency twist (multiplier 1 * n)) := by
  simpa only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, conjugatePow] using
    originalPolynomialPhase_eq_globalPhase_product data degree 2 hdegree (Or.inr rfl)
      P positions frequency twist multiplier n

end GelfondSarnak.Transfer
