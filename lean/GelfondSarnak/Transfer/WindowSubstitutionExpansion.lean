import GelfondSarnak.Targets.WindowTransfer
import GelfondSarnak.Transfer.OuterPowerSaving

/-! # Literal finite expansion of the original substituted cell means

Coefficients remain functions of the original data only. Every retained
test is the test of the already-combined actual cell table. The finite
translation error is added only after averaging the complete expansion.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Parameters

/-- Paper: window:substitution, b:thm-window-transfer. A finite
cell expansion commutes with the original weighted double mean; no inner
variable is moved into a coefficient. -/
theorem finite_weighted_double_mean_expansion
    {I T A B : Type*} [Fintype I] [Fintype T] [Fintype A] [Fintype B]
    (mass : I → ℂ) (coefficient : T → I → ℂ) (value : T → I → A → B → ℂ)
    (denominator : ℂ) :
    (∑ i, mass i * ((∑ x, ∑ y, ∑ term, coefficient term i * value term i x y) /
      denominator)) =
      ∑ term, ∑ i, mass i * coefficient term i *
        ((∑ x, ∑ y, value term i x y) / denominator) := by
  have hinner (i : I) :
      (∑ x, ∑ y, ∑ term, coefficient term i * value term i x y) =
        ∑ term, coefficient term i * ∑ x, ∑ y, value term i x y := by
    calc
      _ = ∑ x, ∑ term, ∑ y, coefficient term i * value term i x y := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
      _ = ∑ term, ∑ x, ∑ y, coefficient term i * value term i x y :=
        Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  have hinnerMean (i : I) :
      (∑ x, ∑ y, ∑ term, coefficient term i * value term i x y) / denominator =
        ∑ term, coefficient term i * ((∑ x, ∑ y, value term i x y) / denominator) := by
    rw [hinner i, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro term _
    ring
  calc
    _ = ∑ i, ∑ term, mass i *
        (coefficient term i * ((∑ x, ∑ y, value term i x y) / denominator)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hinnerMean i, Finset.mul_sum]
    _ = ∑ term, ∑ i, mass i *
        (coefficient term i * ((∑ x, ∑ y, value term i x y) / denominator)) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro term _
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Paper: window:substitution, b:thm-window-transfer. The
displayed exact expansion gives the sum of the actual substituted local
means, with precisely the original data masses and coefficients. -/
theorem windowSubstitutionMean_eq_localMeans
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ}
    {twistDegree familyCount : ℕ} {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    {configuration : WindowConfiguration template X scalePower groups first second twist}
    {family : WindowCellFamily familyCount} {termCap : ℕ}
    {coefficientBound zeta retainedConstant : ℝ}
    (substitution : WindowSubstitution configuration family termCap
      coefficientBound zeta retainedConstant) :
    windowSubstitutionMean substitution =
      ∑ term, ∑ index, (configuration.data.mass index : ℂ) *
        substitution.coefficient term index *
        windowSubstitutedInnerMean template.fixed (localEpsilon template.fixed)
          configuration.scale (fun label height => family
            (localBaseRadix template.fixed (localEpsilon template.fixed)
              configuration.scale label.2.1) (substitution.assignment term label height))
          (configuration.data.datum index) := by
  unfold windowSubstitutionMean windowSubstitutedInnerMean
  have hexp (index) (x : Fin (localOuterLength configuration.scale))
      (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale)) :
      substitution.translated index x t =
        ∑ term, substitution.coefficient term index *
          (e ((configuration.data.datum index).twist.eval
            ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) *
          windowSubstitutedProduct template.fixed (localEpsilon template.fixed)
            configuration.scale (fun label height => family
              (localBaseRadix template.fixed (localEpsilon template.fixed)
                configuration.scale label.2.1) (substitution.assignment term label height))
            (configuration.data.datum index) x.val t.val) := by
    rw [substitution.exact_expansion]
    exact Finset.sum_congr rfl (fun term _ => mul_assoc _ _ _)
  simp_rw [hexp]
  exact finite_weighted_double_mean_expansion
    (fun index => (configuration.data.mass index : ℂ)) substitution.coefficient _ _

/-- Paper: window:substitution, b:thm-window-transfer. A coefficient
at one original datum is bounded by the stated total absolute coefficient
mass. No frequency or inner-variable count is introduced. -/
theorem windowSubstitution_coefficient_norm_le
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ}
    {twistDegree familyCount : ℕ} {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    {configuration : WindowConfiguration template X scalePower groups first second twist}
    {family : WindowCellFamily familyCount} {termCap : ℕ}
    {coefficientBound zeta retainedConstant : ℝ}
    (substitution : WindowSubstitution configuration family termCap
      coefficientBound zeta retainedConstant)
    (term : Fin substitution.termCount) (index : Fin configuration.count) :
    ‖substitution.coefficient term index‖ ≤ coefficientBound :=
  (Finset.single_le_sum (fun other _ => norm_nonneg (substitution.coefficient other index))
    (Finset.mem_univ term)).trans (substitution.coefficient_mass index)

/-- Paper: window:substitution, b:thm-window-transfer. Uniform
bounds for the actual coefficient-weighted local means sum with only the
fixed term cap, before any translation error is added. -/
theorem windowSubstitutionMean_norm_le
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ}
    {twistDegree familyCount : ℕ} {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    {configuration : WindowConfiguration template X scalePower groups first second twist}
    {family : WindowCellFamily familyCount} {termCap : ℕ}
    {coefficientBound zeta retainedConstant bound : ℝ}
    (substitution : WindowSubstitution configuration family termCap
      coefficientBound zeta retainedConstant) (hbound : 0 ≤ bound)
    (hterm : ∀ term,
      ‖∑ index, (configuration.data.mass index : ℂ) *
        substitution.coefficient term index *
        windowSubstitutedInnerMean template.fixed (localEpsilon template.fixed)
          configuration.scale (fun label height => family
            (localBaseRadix template.fixed (localEpsilon template.fixed)
              configuration.scale label.2.1) (substitution.assignment term label height))
          (configuration.data.datum index)‖ ≤ bound) :
    ‖windowSubstitutionMean substitution‖ ≤ (termCap : ℝ) * bound := by
  rw [windowSubstitutionMean_eq_localMeans]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _term : Fin substitution.termCount, bound :=
      Finset.sum_le_sum (fun term _ => hterm term)
    _ = (substitution.termCount : ℝ) * bound := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast substitution.termCount_le) hbound

/-- Paper: window:substitution, b:thm-window-transfer. The literal
translation error and actual configuration means give one source bound,
with the original fixed configuration cap and minimum error exponent. -/
theorem windowTranslation_norm_le
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ}
    {twistDegree familyCount templateCount : ℕ}
    {templates : Fin templateCount → WindowTemplate q input positions twistDegree}
    {family : WindowCellFamily familyCount} {parameters : WindowTransferParameters}
    {X : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ} {source : ℂ}
    (translation : WindowTranslation templates family parameters X groups first second twist source)
    {gain C : ℝ} (hX : 1 ≤ X) (hC : 0 ≤ C)
    (hpieces : ∀ piece, ‖windowSubstitutionMean (translation.substitution piece)‖ ≤
      C * X ^ (-gain)) :
    ‖source‖ ≤ ((parameters.configurationCap : ℝ) * C + parameters.constant) *
      X ^ (-min gain parameters.errorPower) := by
  have hsum : ‖∑ piece, windowSubstitutionMean (translation.substitution piece)‖ ≤
      (parameters.configurationCap : ℝ) * C * X ^ (-gain) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _piece : Fin translation.pieceCount, C * X ^ (-gain) :=
        Finset.sum_le_sum (fun piece _ => hpieces piece)
      _ = (translation.pieceCount : ℝ) * (C * X ^ (-gain)) := by simp
      _ ≤ (parameters.configurationCap : ℝ) * (C * X ^ (-gain)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast translation.pieceCount_le) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hnorm := (norm_le_insert' source
    (∑ piece, windowSubstitutionMean (translation.substitution piece))).trans
      (add_le_add hsum translation.translation_error)
  apply hnorm.trans
  have hmain := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (min_le_left gain parameters.errorPower)))
    (mul_nonneg (Nat.cast_nonneg parameters.configurationCap) hC)
  have herror := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (min_le_right gain parameters.errorPower)))
    (zero_le_one.trans parameters.constant_ge_one)
  exact (add_le_add hmain herror).trans_eq (by ring)

end GelfondSarnak.Transfer
