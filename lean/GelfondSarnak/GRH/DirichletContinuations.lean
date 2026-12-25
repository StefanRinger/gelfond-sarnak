import GelfondSarnak.GRH.RegularizedL
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The actual Mobius and Mangoldt continuations

The principal pole is removed before taking an inverse or a logarithmic
derivative. In particular, the value at `s = 1` is the analytic value,
not the totalized value of a meromorphic expression.
-/

set_option autoImplicit false

open Complex
open scoped Classical LSeries.notation ArithmeticFunction.Moebius

namespace GelfondSarnak.GRH

noncomputable section

/-- The entire numerator `(s - 1)^e L(s, chi)`, including the principal
removable value at one. -/
def entireL {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) (s : ℂ) : ℂ :=
  if character = 1 then DirichletCharacter.LFunctionTrivChar₁ modulus s
  else character.LFunction s

/-- Paper: a:grh-progression. The pole-removed numerator is entire for
every character, including principal and imprimitive characters. -/
theorem differentiable_entireL {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) : Differentiable ℂ (entireL character) := by
  by_cases hcharacter : character = 1
  · have heq : entireL character = DirichletCharacter.LFunctionTrivChar₁ modulus := by
      funext s
      simp [entireL, hcharacter]
    rw [heq]
    exact DirichletCharacter.differentiable_LFunctionTrivChar₁ modulus
  · have heq : entireL character = character.LFunction := by
      funext s
      simp [entireL, hcharacter]
    rw [heq]
    exact DirichletCharacter.differentiable_LFunction hcharacter

/-- Paper: a:grh-progression. The entire numerator has no zeros on
the GRH half-plane, including at the former principal pole. -/
theorem entireL_ne_zero
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hs : 1 / 2 < s.re) : entireL character s ≠ 0 := by
  by_cases hcharacter : character = 1
  · intro hzero
    have hnonzero := regularizedL_ne_zero hGRH character hs
    apply hnonzero
    simp only [entireL, if_pos hcharacter] at hzero
    simp [regularizedL, hcharacter, hzero]
  · simpa only [entireL, if_neg hcharacter] using
      hGRH modulus character s hs (Or.inl hcharacter)

/-- Paper: a:grh-progression. Away from the former pole, the entire
numerator has the exact displayed factor. -/
theorem entireL_eq_formula {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : s ≠ 1) :
    entireL character s =
      (if character = 1 then s - 1 else 1) * character.LFunction s := by
  by_cases hcharacter : character = 1
  · subst character
    simp only [entireL, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hs, ↓reduceIte]
  · simp [entireL, hcharacter]

/-- The analytic continuation of the Mobius-twisted Dirichlet series. -/
def moebiusContinuation {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) (s : ℂ) : ℂ :=
  (if character = 1 then s - 1 else 1) / entireL character s

/-- The analytic remainder after removing the principal Mangoldt pole. -/
def mangoldtRemainder {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) (s : ℂ) : ℂ :=
  -deriv (entireL character) s / entireL character s

/-- Paper: a:grh-progression. The actual Mobius continuation is
holomorphic everywhere in the GRH half-plane. -/
theorem differentiableAt_moebiusContinuation
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (moebiusContinuation character) s := by
  change DifferentiableAt ℂ
    (fun z => (if character = 1 then z - 1 else 1) / entireL character z) s
  by_cases hcharacter : character = 1
  · simp only [if_pos hcharacter]
    exact (differentiableAt_id.sub_const (1 : ℂ)).div
      (differentiable_entireL character s) (entireL_ne_zero hGRH character hs)
  · simp only [if_neg hcharacter]
    exact (differentiableAt_const (1 : ℂ)).div (differentiable_entireL character s)
      (entireL_ne_zero hGRH character hs)

/-- The actual Liouville continuation, using the pole-free Mobius inverse. -/
def liouvilleContinuation {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) (s : ℂ) : ℂ :=
  (character ^ 2).LFunction (2 * s) * moebiusContinuation character s

/-- Paper: a:grh-progression. The Liouville numerator has its possible
pole only at the boundary point `1/2`, so its continuation is holomorphic
on the whole open GRH half-plane. -/
theorem differentiableAt_liouvilleContinuation
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (liouvilleContinuation character) s := by
  have hdouble : 2 * s ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    norm_num [Complex.mul_re] at hre
    linarith
  have hnumerator : DifferentiableAt ℂ
      (fun z => (character ^ 2).LFunction (2 * z)) s :=
    ((character ^ 2).differentiableAt_LFunction (2 * s) (Or.inl hdouble)).comp s
      ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)
  exact hnumerator.mul (differentiableAt_moebiusContinuation hGRH character hs)

/-- Paper: a:grh-progression. The actual pole-free Mangoldt remainder
is holomorphic throughout the GRH half-plane. -/
theorem differentiableAt_mangoldtRemainder
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (mangoldtRemainder character) s := by
  change DifferentiableAt ℂ
    (fun z => -deriv (entireL character) z / entireL character z) s
  exact ((differentiable_entireL character).deriv s).neg.div
    (differentiable_entireL character s) (entireL_ne_zero hGRH character hs)

/-- Paper: a:grh-progression. On absolute convergence, the Mobius
continuation is the reciprocal of the actual L-function. -/
theorem moebiusContinuation_eq_inv_LFunction {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 1 < s.re) :
    moebiusContinuation character s = (character.LFunction s)⁻¹ := by
  have hsne : s ≠ 1 := by intro h; norm_num [h] at hs
  rw [moebiusContinuation, entireL_eq_formula character hsne]
  have hfactor : (if character = 1 then s - 1 else (1 : ℂ)) ≠ 0 := by
    split_ifs
    · exact sub_ne_zero.mpr hsne
    · exact one_ne_zero
  rw [← div_div, div_self hfactor, one_div]

/-- Paper: a:grh-progression. The continuation agrees with the actual
Mobius-twisted series, with no GRH used in this initial identification. -/
theorem moebiusContinuation_eq_LSeries {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 1 < s.re) :
    moebiusContinuation character s =
      LSeries (fun n : ℕ => character (n : ZMod modulus) * (ArithmeticFunction.moebius n : ℂ)) s := by
  rw [moebiusContinuation_eq_inv_LFunction character hs,
    DirichletCharacter.LFunction_eq_LSeries character hs]
  exact inv_eq_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one character hs)

/-- Paper: a:grh-progression. On absolute convergence, the Liouville
continuation has the exact Dirichlet quotient used in the paper. -/
theorem liouvilleContinuation_eq_ratio {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 1 < s.re) :
    liouvilleContinuation character s = (character ^ 2).LFunction (2 * s) /
      character.LFunction s := by
  rw [liouvilleContinuation, moebiusContinuation_eq_inv_LFunction character hs,
    div_eq_mul_inv]

/-- Paper: a:grh-progression. The exact derivative of the entire
numerator away from the principal point. -/
theorem deriv_entireL_eq {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : s ≠ 1) :
    deriv (entireL character) s = if character = 1 then
      (s - 1) * deriv character.LFunction s + character.LFunction s
    else deriv character.LFunction s := by
  by_cases hcharacter : character = 1
  · subst character
    have heq : entireL (1 : DirichletCharacter ℂ modulus) =
        DirichletCharacter.LFunctionTrivChar₁ modulus := by
      funext z
      simp [entireL]
    rw [heq]
    simp only [↓reduceIte]
    exact DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one modulus hs
  · have heq : entireL character = character.LFunction := by
      funext z
      simp [entireL, hcharacter]
    rw [heq, if_neg hcharacter]

/-- Paper: a:grh-progression. The continued Mangoldt expression has
exactly the principal pole `1/(s-1)` and its coefficient is one. -/
theorem LSeries_twist_mangoldt_eq_remainder {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => character (n : ZMod modulus) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        mangoldtRemainder character s + (if character = 1 then 1 / (s - 1) else 0) := by
  have hsne : s ≠ 1 := by intro h; norm_num [h] at hs
  have hLnonzero : character.LFunction s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries character hs]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re character hs
  change LSeries (((character ·) : ℕ → ℂ) *
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s =
      mangoldtRemainder character s + (if character = 1 then 1 / (s - 1) else 0)
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq character hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries character hs,
    ← DirichletCharacter.LFunction_eq_LSeries character hs,
    mangoldtRemainder, deriv_entireL_eq character hsne, entireL_eq_formula character hsne]
  split_ifs
  · field_simp [sub_ne_zero.mpr hsne, hLnonzero]
    ring
  · simp

end

end GelfondSarnak.GRH
