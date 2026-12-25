module

public import GelfondSarnak.Local.UpperStageProof
public import GelfondSarnak.Local.UpperFiniteIteration

@[expose] public section

/-! # Frequency-independent total error under the original upper sampling law -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local
open Probability
namespace UpperIterationModel
universe v
variable {κ : Type v} (model : UpperIterationModel κ)

/-- A fixed upper bound for all actual future-slope monomial counts. -/
def monomialCap : ℕ := (model.vars + model.degree) ^ model.degree

/-- The comparison-base cap over precisely the original window population. -/
def comparisonCap : ℕ := model.windows.sup model.comparisonBase

/-- The fixed coefficient allowed for one original upper stage. -/
def errorConstant (n : ℕ) : ℝ :=
  ((Fintype.card (UpperCopyIndex model.directions n) * model.windows.card : ℕ) : ℝ) *
    (2 : ℝ) ^ (model.directions n - 1) * 160 * ((model.degree : ℝ) + 1) *
      (2 * model.monomialCap + model.comparisonCap) +
    6 * ((2 : ℝ) ^ model.directions n - 1)

/-- Paper: b:sp-iteration. The upper error coefficient depends only on finite counts and original
base constants. -/
theorem errorConstant_nonneg (n : ℕ) : 0 ≤ model.errorConstant n := by
  have hh : (1 : ℝ) ≤ 2 ^ model.directions n := one_le_pow₀ (by norm_num)
  unfold errorConstant
  positivity

/-- Paper: b:sp-iteration. The actual assigned population fits the fixed copy/window count,
including empty stage assignments. -/
theorem assigned_card_le (n : ℕ) : (model.assigned n).card ≤
    Fintype.card (UpperCopyIndex model.directions n) * model.windows.card := by
  simp only [assigned, Finset.product_eq_sprod, Finset.card_product, Finset.card_univ]
  exact Nat.mul_le_mul_left _ (Finset.card_filter_le model.windows (fun j => model.owner j = n))

/-- Paper: b:sp-iteration. Every actual prefix error is bounded by the same frequency-independent
coefficient divided by the common radix. -/
theorem stageError_le (n : ℕ) (d : History model.DrawPool n) (u : History model.UniformPool n)
    (hinterval : model.radix ^ 6 * model.drawLength n ≤ model.length (model.current n)) :
    model.stageError n d u ≤ model.errorConstant n / model.radix := by
  have hQ : 0 < model.radix := by have := model.radix_ge; omega
  have hQr : (0 : ℝ) < model.radix := by exact_mod_cast hQ
  have hpow : model.radix ≤ model.radix ^ 6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hQ (by omega : 1 ≤ 6)
  have hratio : model.drawLength n * model.radix ≤ model.length (model.current n) := by
    calc
      _ = model.radix * model.drawLength n := Nat.mul_comm _ _
      _ ≤ model.radix ^ 6 * model.drawLength n := Nat.mul_le_mul_right _ hpow
      _ ≤ _ := hinterval
  have hvd := vdError_le_inverse_radix hQ (model.length_pos (model.current n)) hratio (a := model.directions n)
  let C : ℝ := (2 : ℝ) ^ (model.directions n - 1) *
    (160 * ((model.degree : ℝ) + 1) * (2 * model.monomialCap + model.comparisonCap) / model.radix)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (pair : UpperCopyIndex model.directions n × κ) (hp : pair ∈ model.assigned n) :
      (2 : ℝ) ^ (model.directions n - 1) *
        (160 * ((model.degree : ℝ) + 1) *
          (2 * (upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1)
            (model.polynomial pair.2) (model.modulus pair.2)).support.card + model.comparisonBase pair.2) / model.radix) ≤ C := by
    have hmono := support_card_le_degree_power model.degree_pos
      (upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1) (model.polynomial pair.2) (model.modulus pair.2))
      (upperPrefixSlope_degree (model.state n u) (model.current n) (model.copies n d pair.1)
        (model.polynomial pair.2) (model.polynomial_degree pair.2) (model.modulus pair.2))
    have hpw : pair.2 ∈ model.windows := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).1
    have hb : model.comparisonBase pair.2 ≤ model.comparisonCap := Finset.le_sup hpw
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hQr.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show 2 * (upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1)
      (model.polynomial pair.2) (model.modulus pair.2)).support.card + model.comparisonBase pair.2 ≤
        2 * model.monomialCap + model.comparisonCap from
      Nat.add_le_add (Nat.mul_le_mul_left 2 hmono) hb)
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcount : ((model.assigned n).card : ℝ) * C ≤
      ((Fintype.card (UpperCopyIndex model.directions n) * model.windows.card : ℕ) : ℝ) * C :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast model.assigned_card_le n) hC
  calc
    model.stageError n d u ≤
        ((Fintype.card (UpperCopyIndex model.directions n) * model.windows.card : ℕ) : ℝ) * C +
          6 * ((2 : ℝ) ^ model.directions n - 1) / model.radix :=
      add_le_add (hsum.trans hcount) hvd
    _ = _ := by unfold errorConstant; dsimp only [C]; ring

/-- Paper: b:sp-iteration.
The complete actual original causal process eliminates all upper populations by finite Jensen
iteration. The hypothesis lists only genuine affine input geometry at each prefix; the entire norm
contraction, original law composition, twist removal and fixed total error are proved. -/
theorem original_causal_upper_iteration
    (hregular : ∀ n, n < model.stages → ∀ (d : History.{0,0} model.DrawPool n)
      (u : History.{0,0} model.UniformPool n), model.StageRegular n d u) :
    model.value.{v,0,0} 0 (PUnit.unit, PUnit.unit) ^ (2 ^ upperDirectionTotal model.directions model.stages) ≤
      (causalJointLaw.{0,0,0,0} model.uniforms model.kernel model.stages).real (model.value model.stages) +
        upperIterationError model.directions model.errorConstant model.stages / model.radix := by
  apply causal_elimination_inverse_radix model.uniforms model.kernel model.directions model.errorConstant
    model.errorConstant_nonneg (show (0 : ℝ) ≤ (model.radix : ℝ) from Nat.cast_nonneg _) model.value model.value_bounds model.stages
  intro n hn h
  have reg := hregular n hn h.1 h.2
  exact (model.stage_elimination n hn h.1 h.2 reg).trans
    (add_le_add (le_refl _) (model.stageError_le n h.1 h.2 reg.interval))

end UpperIterationModel
end GelfondSarnak.Local
