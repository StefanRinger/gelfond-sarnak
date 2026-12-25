import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Actual rounded lower inputs in a difference cube

The floor error is proved for the integers used in the block construction.
A finite family of open witnessing intervals is then preserved by one
common sufficiently large integer scale, uniformly in the incoming carry.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- The actual integer lower input with its incoming carry. -/
def roundedCubeInput (Z : ℕ) (x t : ℝ) (k carry : ℕ) : ℤ :=
  ⌊(Z : ℝ) * x⌋ + (k : ℤ) * ⌊(Z : ℝ) * t⌋ + (carry : ℤ)

/-- Paper: b:finite-window. The rounded inputs remain within the
paper's explicit error of the chosen real progression, including carry. -/
theorem roundedCubeInput_error (Z a k carry : ℕ) (x t : ℝ)
    (hZ : 0 < Z) (hk : k ≤ a) (hc : carry ≤ a + 1) :
    |(roundedCubeInput Z x t k carry : ℝ) / Z - (x + (k : ℝ) * t)| ≤
      (2 * (a : ℝ) + 2) / Z := by
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkR : (k : ℝ) ≤ a := by exact_mod_cast hk
  have hc0 : (0 : ℝ) ≤ carry := Nat.cast_nonneg carry
  have hcR : (carry : ℝ) ≤ a + 1 := by exact_mod_cast hc
  have hxlo := Int.floor_le ((Z : ℝ) * x)
  have hxhi := Int.lt_floor_add_one ((Z : ℝ) * x)
  have htlo := mul_le_mul_of_nonneg_left (Int.floor_le ((Z : ℝ) * t)) hk0
  have hthi := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one ((Z : ℝ) * t)).le hk0
  have hnum :
      |(roundedCubeInput Z x t k carry : ℝ) - (Z : ℝ) * (x + (k : ℝ) * t)| ≤
        2 * (a : ℝ) + 2 := by
    rw [abs_le]
    simp only [roundedCubeInput, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    constructor <;> nlinarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg a]
  have heq : (roundedCubeInput Z x t k carry : ℝ) / Z - (x + (k : ℝ) * t) =
      ((roundedCubeInput Z x t k carry : ℝ) - (Z : ℝ) * (x + (k : ℝ) * t)) / Z := by
    field_simp
  rw [heq, abs_div, abs_of_pos hZR]
  exact div_le_div_of_nonneg_right hnum hZR.le

/-- Paper: b:finite-window. A witnessing open interval is stable at
every sufficiently large integer scale, uniformly in all allowed carries. -/
theorem roundedCubeInput_eventually_mem (a k : ℕ) (x t lower upper : ℝ)
    (hk : k ≤ a) (hpoint : x + (k : ℝ) * t ∈ Set.Ioo lower upper) :
    ∃ Z₀ : ℕ, 0 < Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z → ∀ carry : ℕ, carry ≤ a + 1 →
      (roundedCubeInput Z x t k carry : ℝ) / Z ∈ Set.Ioo lower upper := by
  let y := x + (k : ℝ) * t
  let δ := min (y - lower) (upper - y)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hpoint.1) (sub_pos.mpr hpoint.2)
  obtain ⟨Z₀, hZ₀⟩ := exists_nat_gt (max (1 : ℝ) ((2 * (a : ℝ) + 2) / δ))
  have hZ₀pos : 0 < Z₀ := by
    have h := (le_max_left (1 : ℝ) ((2 * (a : ℝ) + 2) / δ)).trans_lt hZ₀
    exact_mod_cast (lt_trans zero_lt_one h)
  refine ⟨Z₀, hZ₀pos, ?_⟩
  intro Z hZ carry hc
  have hZpos : 0 < Z := lt_of_lt_of_le hZ₀pos hZ
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZpos
  have hZZ : (Z₀ : ℝ) ≤ Z := by exact_mod_cast hZ
  have hbudget : 2 * (a : ℝ) + 2 < (Z₀ : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hZ₀)
  have hsmall : (2 * (a : ℝ) + 2) / Z < δ := by
    apply (div_lt_iff₀ hZR).mpr
    nlinarith
  have hnear := lt_of_le_of_lt (roundedCubeInput_error Z a k carry x t hZpos hk hc) hsmall
  have hnear' := abs_lt.mp hnear
  have hleft : δ ≤ y - lower := min_le_left _ _
  have hright : δ ≤ upper - y := min_le_right _ _
  constructor <;> dsimp only [y] at * <;> linarith

/-- Paper: b:finite-window. All finitely many witnessing cylinders
can be preserved with one scale, including every incoming carry. -/
theorem roundedCubeInput_common_scale {I : Type*} [Fintype I]
    (a : ℕ) (k : I → ℕ) (x t lower upper : I → ℝ)
    (hk : ∀ i, k i ≤ a)
    (hpoint : ∀ i, x i + (k i : ℝ) * t i ∈ Set.Ioo (lower i) (upper i)) :
    ∃ Z₀ : ℕ, 0 < Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z → ∀ i : I,
      ∀ carry : ℕ, carry ≤ a + 1 →
        (roundedCubeInput Z (x i) (t i) (k i) carry : ℝ) / Z ∈
          Set.Ioo (lower i) (upper i) := by
  choose threshold hpositive hbound using
    (fun i => roundedCubeInput_eventually_mem a (k i) (x i) (t i)
      (lower i) (upper i) (hk i) (hpoint i))
  refine ⟨Finset.univ.sup threshold + 1, by omega, ?_⟩
  intro Z hZ i carry hc
  apply hbound i Z _ carry hc
  have hi : threshold i ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ i)
  omega

end
end GelfondSarnak.Automata
