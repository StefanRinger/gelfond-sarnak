import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Unit residue classes as averages of Dirichlet twists

Character orthogonality has coefficient mass one. The argument works
for all characters of a modulus, including imprimitive characters.
No analytic estimate is used here.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. The exact character expansion of a unit
residue indicator, with the normalization by Euler's totient. -/
theorem unit_residue_indicator_eq {modulus : ℕ} [NeZero modulus]
    (residue : ZMod modulus) (hresidue : IsUnit residue) (n : ZMod modulus) :
    (if n = residue then (1 : ℂ) else 0) =
      (modulus.totient : ℂ)⁻¹ *
        ∑ character : DirichletCharacter ℂ modulus, character residue⁻¹ * character n := by
  have htotient : (modulus.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne modulus))).ne'
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hresidue]
  by_cases hn : n = residue
  · subst n
    simp [htotient]
  · simp [hn, Ne.symm hn]

/-- Paper: a:grh-progression. Any finite sum in a unit residue class is
the exact average of its Dirichlet-character twists. -/
theorem unit_progression_sum_eq_characters (indices : Finset ℕ)
    (coefficients : ℕ → ℂ) {modulus : ℕ} [NeZero modulus]
    (residue : ZMod modulus) (hresidue : IsUnit residue) :
    (∑ n ∈ indices.filter (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n) =
      (modulus.totient : ℂ)⁻¹ *
        ∑ character : DirichletCharacter ℂ modulus, character residue⁻¹ *
          ∑ n ∈ indices, coefficients n * character (n : ZMod modulus) := by
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  calc
    (if (n : ZMod modulus) = residue then coefficients n else 0) =
        coefficients n * (if (n : ZMod modulus) = residue then (1 : ℂ) else 0) := by
      split_ifs <;> simp
    _ = coefficients n * ((modulus.totient : ℂ)⁻¹ *
        ∑ character : DirichletCharacter ℂ modulus,
          character residue⁻¹ * character (n : ZMod modulus)) := by
      rw [unit_residue_indicator_eq residue hresidue]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro character _
      ring

/-- Paper: a:grh-progression. Character averaging has coefficient
mass at most one for every residue, with no modulus loss. -/
theorem character_average_norm_le {modulus : ℕ} [NeZero modulus]
    (residue : ZMod modulus) (values : DirichletCharacter ℂ modulus → ℂ)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (estimate : ∀ character : DirichletCharacter ℂ modulus, ‖values character‖ ≤ bound) :
    ‖(modulus.totient : ℂ)⁻¹ *
      ∑ character : DirichletCharacter ℂ modulus, character residue⁻¹ * values character‖ ≤
        bound := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : Fintype.card (DirichletCharacter ℂ modulus) = modulus.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ modulus
  calc
    _ ≤ (modulus.totient : ℝ)⁻¹ *
        ∑ character : DirichletCharacter ℂ modulus,
          ‖character residue⁻¹ * values character‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (modulus.totient : ℝ)⁻¹ * ∑ _character : DirichletCharacter ℂ modulus, bound := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro character _
      rw [norm_mul]
      exact (mul_le_mul (character.norm_le_one _) (estimate character)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul bound)
    _ = bound := by
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      have htotient : (modulus.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne modulus))).ne'
      field_simp

/-- Paper: a:grh-progression. A uniform character-twist bound passes
to every unit residue class with the same bound and no modulus factor. -/
theorem unit_progression_sum_le (indices : Finset ℕ) (coefficients : ℕ → ℂ)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) (hresidue : IsUnit residue)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (estimate : ∀ character : DirichletCharacter ℂ modulus,
      ‖∑ n ∈ indices, coefficients n * character (n : ZMod modulus)‖ ≤ bound) :
    ‖∑ n ∈ indices.filter (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n‖ ≤
      bound := by
  rw [unit_progression_sum_eq_characters indices coefficients residue hresidue]
  exact character_average_norm_le residue _ hbound estimate

/-- Paper: a:grh-progression. A principal-character main term becomes
exactly the expected main term divided by Euler's totient. -/
theorem unit_progression_centered_eq_characters (indices : Finset ℕ)
    (coefficients : ℕ → ℂ) {modulus : ℕ} [NeZero modulus]
    (residue : ZMod modulus) (hresidue : IsUnit residue) (mainTerm : ℂ) :
    (∑ n ∈ indices.filter (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n) -
      mainTerm / (modulus.totient : ℂ) =
        (modulus.totient : ℂ)⁻¹ * ∑ character : DirichletCharacter ℂ modulus,
          character residue⁻¹ * ((∑ n ∈ indices, coefficients n * character (n : ZMod modulus)) -
            (if character = 1 then mainTerm else 0)) := by
  have hprincipal : (1 : DirichletCharacter ℂ modulus) residue⁻¹ = 1 := by
    rcases hresidue with ⟨unit, rfl⟩
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe unit⁻¹
  have hmain : (∑ character : DirichletCharacter ℂ modulus,
      character residue⁻¹ * (if character = 1 then mainTerm else 0)) = mainTerm := by
    simp [mul_ite, hprincipal]
  rw [unit_progression_sum_eq_characters indices coefficients residue hresidue]
  simp only [mul_sub, Finset.sum_sub_distrib, hmain]
  rw [div_eq_mul_inv]
  ring

/-- Paper: a:grh-progression. Centered character estimates pass to
unit progressions with no loss, including the Mangoldt main term. -/
theorem unit_progression_centered_le (indices : Finset ℕ) (coefficients : ℕ → ℂ)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) (hresidue : IsUnit residue)
    (mainTerm : ℂ) {bound : ℝ} (hbound : 0 ≤ bound)
    (estimate : ∀ character : DirichletCharacter ℂ modulus,
      ‖(∑ n ∈ indices, coefficients n * character (n : ZMod modulus)) -
        (if character = 1 then mainTerm else 0)‖ ≤ bound) :
    ‖(∑ n ∈ indices.filter (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n) -
      mainTerm / (modulus.totient : ℂ)‖ ≤ bound := by
  rw [unit_progression_centered_eq_characters indices coefficients residue hresidue mainTerm]
  exact character_average_norm_le residue _ hbound estimate

end

end GelfondSarnak.GRH
