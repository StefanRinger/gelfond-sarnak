import GelfondSarnak.GRH.Logarithm
import GelfondSarnak.PrimeInputs.GRHStatement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Convex

/-!
# The actual pole-removed Dirichlet L-function

The principal-character value at one is Mathlib's removable extension,
not the totalized value of the meromorphic formula. GRH is used only as
the explicit nonvanishing premise. The whole right half-plane has one
normalized holomorphic logarithm.
-/

set_option autoImplicit false

open Set Metric Complex
open scoped Topology Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- The half-plane used in the Dirichlet-GRH argument. -/
def grhHalfPlane : Set ℂ := {s | 1 / 2 < s.re}

/-- Paper: a:grh-progression. The function `L(s, chi) ((s-1)/s)^e_chi`,
with the principal pole filled by its proved removable extension. -/
def regularizedL {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) (s : ℂ) : ℂ :=
  if character = 1 then DirichletCharacter.LFunctionTrivChar₁ modulus s / s
  else character.LFunction s

/-- Paper: a:grh-progression. The regularized function agrees with the
displayed meromorphic formula at every point away from the pole. -/
theorem regularizedL_eq_formula {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : s ≠ 1) :
    regularizedL character s = character.LFunction s *
      (if character = 1 then (s - 1) / s else 1) := by
  classical
  by_cases hcharacter : character = 1
  · subst character
    simp only [regularizedL, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hs, ↓reduceIte]
    ring
  · simp [regularizedL, hcharacter]

/-- Paper: a:grh-progression. The actual pole-removed function is
holomorphic throughout the positive half-plane. -/
theorem differentiableAt_regularizedL {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularizedL character) s := by
  classical
  by_cases hcharacter : character = 1
  · have hsne : s ≠ 0 := by intro h; simp [h] at hs
    have hreg : regularizedL character =
        fun z => DirichletCharacter.LFunctionTrivChar₁ modulus z / z := by
      funext z
      simp [regularizedL, hcharacter]
    rw [hreg]
    exact ((DirichletCharacter.differentiable_LFunctionTrivChar₁ modulus) s).div
      differentiableAt_id hsne
  · have hreg : regularizedL character = character.LFunction := by
      funext z
      simp [regularizedL, hcharacter]
    rw [hreg]
    exact DirichletCharacter.differentiableAt_LFunction character s (Or.inr hcharacter)

/-- Paper: a:grh-progression. GRH supplies nonvanishing of the
regularized function, including the principal-character value at one. -/
theorem regularizedL_ne_zero
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hs : 1 / 2 < s.re) : regularizedL character s ≠ 0 := by
  classical
  by_cases hcharacter : character = 1
  · have hsne : s ≠ 0 := by intro h; norm_num [h] at hs
    rw [regularizedL, if_pos hcharacter]
    apply div_ne_zero _ hsne
    by_cases hsone : s = 1
    · subst s
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero modulus
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hsone]
      exact mul_ne_zero (sub_ne_zero.mpr hsone)
        (hGRH modulus 1 s hs (Or.inr hsone))
  · rw [regularizedL, if_neg hcharacter]
    exact hGRH modulus character s hs (Or.inl hcharacter)

/-- Paper: a:grh-progression. The regularized L-function is holomorphic
on the full GRH half-plane. This statement does not itself need GRH. -/
theorem differentiableOn_regularizedL {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) :
    DifferentiableOn ℂ (regularizedL character) grhHalfPlane := by
  intro s hs
  exact (differentiableAt_regularizedL character (by
    change 1 / 2 < s.re at hs
    linarith)).differentiableWithinAt

/-- Paper: a:grh-progression. A single holomorphic logarithm exists on
the whole half-plane, with its value fixed at `2`. GRH remains an
explicit theorem parameter and no new analytic input is assumed. -/
theorem exists_regularizedL_log
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus) :
    ∃ logarithm : ℂ → ℂ,
      DifferentiableOn ℂ logarithm grhHalfPlane ∧
      EqOn (Complex.exp ∘ logarithm) (regularizedL character) grhHalfPlane ∧
      logarithm 2 = Complex.log (regularizedL character 2) := by
  have hopen : IsOpen grhHalfPlane :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconvex : Convex ℝ grhHalfPlane := convex_halfSpace_re_gt _
  have htwo : (2 : ℂ) ∈ grhHalfPlane := by norm_num [grhHalfPlane]
  letI : ContractibleSpace grhHalfPlane := hconvex.contractibleSpace ⟨2, htwo⟩
  have hsimply : IsSimplyConnected grhHalfPlane := by
    change SimplyConnectedSpace grhHalfPlane
    infer_instance
  exact exists_holomorphicLog_normalized hopen hsimply
    (differentiableOn_regularizedL character)
    (fun s hs => regularizedL_ne_zero hGRH character hs) htwo
    (Complex.exp_log (regularizedL_ne_zero hGRH character htwo))

/-- Paper: a:grh-progression. The outer disk of radius `7/5` used at
each height is contained in the zero-free half-plane. -/
theorem progression_disk_subset_halfPlane (height : ℝ) :
    ball (⟨2, height⟩ : ℂ) (7 / 5 : ℝ) ⊆ grhHalfPlane := by
  intro s hs
  have hnorm : ‖s - (⟨2, height⟩ : ℂ)‖ < (7 / 5 : ℝ) := by
    simpa only [mem_ball, dist_eq_norm] using hs
  have hre := (Complex.abs_re_le_norm (s - (⟨2, height⟩ : ℂ))).trans_lt hnorm
  change |s.re - 2| < (7 / 5 : ℝ) at hre
  change 1 / 2 < s.re
  have h := (abs_lt.mp hre).1
  linarith

/-- Paper: a:grh-progression. Each paper disk has a holomorphic
logarithm with the prescribed principal value at its center. -/
theorem exists_regularizedL_log_disk
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    (height : ℝ) :
    ∃ logarithm : ℂ → ℂ,
      DifferentiableOn ℂ logarithm (ball (⟨2, height⟩ : ℂ) (7 / 5 : ℝ)) ∧
      EqOn (Complex.exp ∘ logarithm) (regularizedL character)
        (ball (⟨2, height⟩ : ℂ) (7 / 5 : ℝ)) ∧
      logarithm (⟨2, height⟩ : ℂ) =
        Complex.log (regularizedL character (⟨2, height⟩ : ℂ)) := by
  have hsubset := progression_disk_subset_halfPlane height
  exact exists_holomorphicLog_ball (by norm_num)
    ((differentiableOn_regularizedL character).mono hsubset)
    (fun s hs => regularizedL_ne_zero hGRH character (hsubset hs))
    (Complex.exp_log (regularizedL_ne_zero hGRH character (by norm_num)))

end

end GelfondSarnak.GRH
