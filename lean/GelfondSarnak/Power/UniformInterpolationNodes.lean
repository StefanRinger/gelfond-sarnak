import GelfondSarnak.Power.InterpolationCoefficientBounds
import Lean.Elab.Tactic.Omega

/-! # Actual equally spaced interpolation nodes on a positive interval

The nodes are exactly `a + i * (b-a)/(s-1)`, for `i : Fin s`. Their full
separation and their true interval membership are proved before applying
the coefficient estimate. No sublevel-length bound is an input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Polynomial Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The exact spacing of the original finite equally spaced node family. -/
def uniformInterpolationSeparation (a b : ℝ) (s : ℕ) : ℝ :=
  (b - a) / ((s - 1 : ℕ) : ℝ)

/-- The actual interpolation node with its original finite index. -/
def uniformInterpolationNode (a b : ℝ) (s : ℕ) (i : Fin s) : ℝ :=
  a + (i.val : ℝ) * uniformInterpolationSeparation a b s

/-- Paper: b:sp-analytic. A positive original interval and at
least two nodes give exactly the positive prescribed spacing. -/
theorem uniformInterpolationSeparation_pos {a b : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (hab : a < b) : 0 < uniformInterpolationSeparation a b s := by
  exact div_pos (sub_pos.mpr hab) (by exact_mod_cast (show 0 < s - 1 by omega))

/-- Paper: b:sp-analytic. Every actual equally spaced node is
in the original closed interval, including both endpoints. -/
theorem uniformInterpolationNode_mem {a b : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (hab : a < b) (i : Fin s) :
    uniformInterpolationNode a b s i ∈ Icc a b := by
  have hspacing := uniformInterpolationSeparation_pos hs hab
  have hlast : (i.val : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show i.val ≤ s - 1 by omega)
  have hdenominator : (((s - 1 : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (show s - 1 ≠ 0 by omega)
  have hspan : ((s - 1 : ℕ) : ℝ) * uniformInterpolationSeparation a b s = b - a := by
    unfold uniformInterpolationSeparation
    field_simp [hdenominator]
    <;> ring
  have hlower := mul_nonneg (Nat.cast_nonneg i.val) hspacing.le
  have hupper := mul_le_mul_of_nonneg_right hlast hspacing.le
  rw [hspan] at hupper
  constructor <;> dsimp only [uniformInterpolationNode] <;> linarith

/-- Paper: b:sp-analytic. Every pair of distinct actual nodes
has distance at least the prescribed original spacing. -/
theorem uniformInterpolationNode_separated {a b : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (hab : a < b) (i j : Fin s) (hne : i ≠ j) :
    uniformInterpolationSeparation a b s ≤
      |uniformInterpolationNode a b s i - uniformInterpolationNode a b s j| := by
  have hspacing := uniformInterpolationSeparation_pos hs hab
  have hvalues : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hindex : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases le_total i.val j.val with hij | hji
    · have hgap : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ j.val by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hgap : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
        exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hdifference : uniformInterpolationNode a b s i - uniformInterpolationNode a b s j =
      ((i.val : ℝ) - (j.val : ℝ)) * uniformInterpolationSeparation a b s := by
    unfold uniformInterpolationNode
    ring
  rw [hdifference, abs_mul, abs_of_pos hspacing]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hindex hspacing.le

/-- Paper: b:sp-analytic. The actual equally spaced node map
is injective, with no repeated endpoint or artificially added node. -/
theorem uniformInterpolationNode_injective {a b : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (hab : a < b) : Function.Injective (uniformInterpolationNode a b s) := by
  intro i j heq
  by_contra hne
  have h := uniformInterpolationNode_separated hs hab i j hne
  rw [heq, sub_self, abs_zero] at h
  exact (not_le_of_gt (uniformInterpolationSeparation_pos hs hab)) h

/-- Paper: b:sp-analytic. Original nodes in a subinterval of
`[1,3]` have the actual absolute bound three used by interpolation. -/
theorem uniformInterpolationNode_abs_le_three {a b : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (ha : 1 ≤ a) (hb : b ≤ 3) (hab : a < b) (i : Fin s) :
    |uniformInterpolationNode a b s i| ≤ 3 := by
  have hnode := uniformInterpolationNode_mem hs hab i
  rw [abs_of_nonneg (zero_le_one.trans (ha.trans hnode.1))]
  exact hnode.2.trans hb

/-- Paper: b:sp-analytic. Small values at the actual `s` equally
spaced nodes in `[a,b] ⊆ [1,3]` give the explicit coefficient bound
`s * E * (4*(s-1)/(b-a))^(s-1)` for every coefficient. -/
theorem coefficient_abs_bound_on_uniform_nodes {a b : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (ha : 1 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (P : ℝ[X]) (hdegree : P.degree < s) (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalues : ∀ i : Fin s,
      |P.eval (uniformInterpolationNode a b s i)| ≤ valueBound) (k : ℕ) :
    |P.coeff k| ≤ (s : ℝ) * valueBound *
      (4 * ((s - 1 : ℕ) : ℝ) / (b - a)) ^ (s - 1) := by
  have h := lagrange_coefficient_abs_bound (Finset.univ : Finset (Fin s))
    (uniformInterpolationNode a b s) P (uniformInterpolationNode_injective hs hab).injOn
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hdegree)
    3 valueBound (uniformInterpolationSeparation a b s) (by norm_num) hvalueBound
    (uniformInterpolationSeparation_pos hs hab)
    (fun i _ => uniformInterpolationNode_abs_le_three hs ha hb hab i)
    (fun i _ => hvalues i)
    (fun i _ j _ hji => uniformInterpolationNode_separated hs hab i j (Ne.symm hji)) k
  have hratio : (1 + (3 : ℝ)) / uniformInterpolationSeparation a b s =
      4 * ((s - 1 : ℕ) : ℝ) / (b - a) := by
    have hdenominator : (((s - 1 : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (show s - 1 ≠ 0 by omega)
    unfold uniformInterpolationSeparation
    field_simp [hdenominator, sub_ne_zero.mpr (Ne.symm hab.ne)]
    <;> ring
  simpa only [Finset.card_univ, Fintype.card_fin, hratio] using h

/-- Paper: b:sp-analytic. A small polynomial on the actual
closed interval supplies its true interpolation values and hence the
same explicit coefficient bound. -/
theorem coefficient_abs_bound_on_interval {a b : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (ha : 1 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (P : ℝ[X]) (hdegree : P.degree < s) (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalues : ∀ x ∈ Icc a b, |P.eval x| ≤ valueBound) (k : ℕ) :
    |P.coeff k| ≤ (s : ℝ) * valueBound *
      (4 * ((s - 1 : ℕ) : ℝ) / (b - a)) ^ (s - 1) :=
  coefficient_abs_bound_on_uniform_nodes hs ha hb hab P hdegree valueBound hvalueBound
    (fun i => hvalues _ (uniformInterpolationNode_mem hs hab i)) k

/-- Paper: b:sp-analytic. A genuinely non-small coefficient
bounds the original interval length to the full interpolation power.
This is a consequence of actual small values on that interval, not an
assumed sublevel estimate. -/
theorem interval_length_power_bound_of_coefficient {a b : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (ha : 1 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (P : ℝ[X]) (hdegree : P.degree < s) (valueBound coefficientLower : ℝ)
    (hvalueBound : 0 ≤ valueBound)
    (hvalues : ∀ x ∈ Icc a b, |P.eval x| ≤ valueBound)
    (k : ℕ) (hcoefficient : coefficientLower ≤ |P.coeff k|) :
    coefficientLower * (b - a) ^ (s - 1) ≤
      (s : ℝ) * valueBound * (4 * ((s - 1 : ℕ) : ℝ)) ^ (s - 1) := by
  have h := mul_le_mul_of_nonneg_right
    (hcoefficient.trans (coefficient_abs_bound_on_interval hs ha hb hab P hdegree
      valueBound hvalueBound hvalues k))
    (pow_nonneg (sub_pos.mpr hab).le (s - 1))
  apply h.trans_eq
  rw [div_pow]
  field_simp [sub_ne_zero.mpr (Ne.symm hab.ne)]
  <;> ring

end GelfondSarnak.PowerTransfer
