import GelfondSarnak.PisotNumeration.CUpStatement
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# The unit-modulus decomposition of the upper factors

Paper: c:upper-tree, first step of the proof. For an upper grid value `0 < |z| ≤ 1` put
`u_±(z) = (z/|z|)(|z| ± i √(1 - |z|²))`, `u_+(0) = 1`, `u_-(0) = -1`. Then `|u_±(z)| = 1` and
`z = (u_+(z) + u_-(z))/2`; composing with a grid function of denominator `R` gives grid
functions of the same denominator. Cellwise, a product of `L` upper factors is the average of
`2^L` unit-modulus products, and Jensen gives
`|2^{-L} ∑_ε M_ε|^{2^A} ≤ 2^{-L} ∑_ε |M_ε|^{2^A}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate

/-- The unit-modulus branches `u_+` (`sgn = true`) and `u_-` (`sgn = false`). -/
def cupUnitBranch (sgn : Bool) (z : ℂ) : ℂ :=
  if z = 0 then (if sgn then 1 else -1) else
    (z / (‖z‖ : ℂ)) * ((‖z‖ : ℂ) + (if sgn then 1 else -1) * Complex.I *
      (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ))

theorem norm_cupUnitBranch (sgn : Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖cupUnitBranch sgn z‖ = 1 := by
  unfold cupUnitBranch
  split_ifs with h0 hs hs
  · simp
  · simp
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have h1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos, div_self hzpos.ne']
    rw [norm_mul, h1, one_mul, one_mul]
    have hsq : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [show (‖z‖ : ℂ) + Complex.I * (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) =
      ⟨‖z‖, Real.sqrt (1 - ‖z‖ ^ 2)⟩ by apply Complex.ext <;> simp]
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt hsq]
    simp
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have h1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos, div_self hzpos.ne']
    rw [norm_mul, h1, one_mul]
    have hsq : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [show (‖z‖ : ℂ) + -1 * Complex.I * (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) =
      ⟨‖z‖, -Real.sqrt (1 - ‖z‖ ^ 2)⟩ by apply Complex.ext <;> simp]
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, neg_mul_neg, ← sq, Real.sq_sqrt hsq]
    simp

theorem cupUnitBranch_average (z : ℂ) :
    z = (cupUnitBranch true z + cupUnitBranch false z) / 2 := by
  by_cases h0 : z = 0
  · subst h0; simp [cupUnitBranch]
  · have hzpos : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h0).ne'
    simp only [cupUnitBranch, if_neg h0, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring

/-- Composing a grid function with a branch keeps the grid denominator. -/
theorem CUpGridFunction.unitBranch {d R : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : CUpGridFunction d R f)
    (sgn : Bool) : CUpGridFunction d R (fun y => cupUnitBranch sgn (f y)) := by
  intro y y' h
  simp only [hf y y' h]

/-- Cellwise expansion: a product of `L` bounded values is the average of the `2^L`
unit-modulus branch products. -/
theorem cup_prod_eq_branch_average {L : ℕ} (z : Fin L → ℂ) :
    ∏ l, z l = (2 : ℂ)⁻¹ ^ L * ∑ ε : Fin L → Bool, ∏ l, cupUnitBranch (ε l) (z l) := by
  have h : ∀ l, z l = (2 : ℂ)⁻¹ * ∑ b : Bool, cupUnitBranch b (z l) := by
    intro l
    rw [Fintype.sum_bool]
    conv_lhs => rw [cupUnitBranch_average (z l)]
    ring
  calc ∏ l, z l = ∏ l, ((2 : ℂ)⁻¹ * ∑ b : Bool, cupUnitBranch b (z l)) :=
        Finset.prod_congr rfl (fun l _ => h l)
    _ = (2 : ℂ)⁻¹ ^ L * ∏ l, ∑ b : Bool, cupUnitBranch b (z l) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [Finset.prod_univ_sum]; rfl

/-- Paper: c:upper-tree, the final Jensen step over the `2^L` branches. -/
theorem cup_branch_jensen {L : ℕ} (M : (Fin L → Bool) → ℂ) (n : ℕ) :
    ‖(2 : ℂ)⁻¹ ^ L * ∑ ε, M ε‖ ^ n ≤ ((2 : ℝ)⁻¹ ^ L) * ∑ ε, ‖M ε‖ ^ n := by
  have hw : ∀ ε ∈ (Finset.univ : Finset (Fin L → Bool)), (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ L :=
    fun _ _ => by positivity
  have hw1 : ∑ _ε : Fin L → Bool, (2 : ℝ)⁻¹ ^ L = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => (2 : ℝ)⁻¹ ^ L)
    (fun ε => ‖M ε‖) hw hw1 (fun _ _ => norm_nonneg _) n
  have htri : ‖(2 : ℂ)⁻¹ ^ L * ∑ ε, M ε‖ ≤ ∑ ε, (2 : ℝ)⁻¹ ^ L * ‖M ε‖ := by
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  calc ‖(2 : ℂ)⁻¹ ^ L * ∑ ε, M ε‖ ^ n ≤ (∑ ε, (2 : ℝ)⁻¹ ^ L * ‖M ε‖) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) htri n
    _ ≤ ∑ ε, (2 : ℝ)⁻¹ ^ L * ‖M ε‖ ^ n := hj
    _ = ((2 : ℝ)⁻¹ ^ L) * ∑ ε, ‖M ε‖ ^ n := by rw [Finset.mul_sum]

end GelfondSarnak.PisotNumeration
