import GelfondSarnak.GRH.PolynomialHigherMinorArcs
import GelfondSarnak.GRH.LinearMinorArcs
import GelfondSarnak.Arithmetic.WeightTransfer
import GelfondSarnak.Arithmetic.FirstTerms

/-!
# Leading-coefficient minor arcs for the five weights

Paper, Lemmas `a:classical-prime-minor-leading` and `a:linear-minor`, in the form used by
`c:marker-failure` and `c:table-modes`: if the leading coefficient of a real polynomial `Q` of
degree `≤ D` has no rational approximation `a/q` with `q ≤ R` and `|α − a/q| ≤ RX^{−D}`, then
for each of the five standard weights and every interval `I ⊆ [X, 2X)`

  `|∑_{n∈I} h(n) e(Q(n))| ≤ K X log(2X)^A (R^{−c} + X^{−1/4})`.

The Type-I/Type-II inputs are the existing ones (degree `≥ 2`: `GRH.higher_minor_typeI_common`,
`GRH.higher_minor_typeII_common`; degree one: `GRH.linear_minor_typeI_common`,
`GRH.linear_minor_typeII`), transferred to all five weights by `Arithmetic.common_weight_transfer`.
In particular this gives the `Λ`-weighted degree-one version (no GRH is used).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Arithmetic Polynomial

theorem cterm_weight_norm_le {X : ℝ} (hX : 1 ≤ X) (weight : Targets.ArithmeticWeight)
    (n : ℕ) (hn : (n : ℝ) ≤ 2 * X) : ‖(weight.value n : ℂ)‖ ≤ 1 + Real.log (2 * X) := by
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  cases weight with
  | unit =>
    simp only [Targets.ArithmeticWeight.value]
    split_ifs <;> simp <;> linarith
  | prime =>
    simp only [Targets.ArithmeticWeight.value]
    split_ifs <;> simp <;> linarith
  | vonMangoldt =>
    have := coreWeight_norm_le hX .vonMangoldt (Or.inr (Or.inr rfl)) n hn
    rwa [complexWeightFunction_apply] at this
  | moebius =>
    have := coreWeight_norm_le hX .moebius (Or.inl rfl) n hn
    rwa [complexWeightFunction_apply] at this
  | liouville =>
    have := coreWeight_norm_le hX .liouville (Or.inr (Or.inl rfl)) n hn
    rwa [complexWeightFunction_apply] at this

theorem cterm_interval_card_le {X : ℝ} (hX : 1 ≤ X) (interval : SummationInterval X) :
    (interval.indices.card : ℝ) ≤ 2 * X := by
  have hsub : interval.indices ⊆ Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊ := by
    intro n hn
    rw [Finset.mem_Ico]
    exact ⟨Nat.ceil_le.2 (interval.lower n hn), Nat.lt_ceil.2 (interval.upper n hn)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ico] at h1
  have h2 : ((⌈2 * X⌉₊ - ⌈X⌉₊ : ℕ) : ℝ) ≤ 2 * X := by
    have hc1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * X by linarith)
    have hc2 := Nat.le_ceil X
    rcases le_total ⌈2 * X⌉₊ ⌈X⌉₊ with h | h
    · rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith
    · rw [Nat.cast_sub h]; linarith
  exact (by exact_mod_cast h1 : (interval.indices.card : ℝ) ≤ _).trans h2

/-- The trivial bound for weighted sums of unimodular functions. -/
theorem cterm_trivial_sum {X : ℝ} (hX : 1 ≤ X) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (interval : SummationInterval X) (weight : Targets.ArithmeticWeight) :
    ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * f n‖ ≤ 2 * X * (1 + Real.log (2 * X)) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _n ∈ interval.indices, (1 + Real.log (2 * X)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul]
        have hw := cterm_weight_norm_le hX weight n (interval.upper n hn).le
        have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
        nlinarith [hf n, norm_nonneg (weight.value n : ℂ), norm_nonneg (f n)]
    _ = interval.indices.card * (1 + Real.log (2 * X)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * X * (1 + Real.log (2 * X)) := by
        have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
        exact mul_le_mul_of_nonneg_right (cterm_interval_card_le hX interval) (by linarith)

theorem cterm_typeI_mono {X U E E' C : ℝ} {f : ℕ → ℂ} (hX : 0 ≤ X) (hC : 0 ≤ C) (hEE : E ≤ E')
    (h : TypeIEstimate X U E C f) : TypeIEstimate X U E' C f := by
  intro interval m hm hmU
  refine (h interval m hm hmU).trans ?_
  have : 0 ≤ C * (X / (m : ℝ)) := by positivity
  exact mul_le_mul_of_nonneg_left hEE this

theorem cterm_typeII_mono {X U E E' C : ℝ} {f : ℕ → ℂ} (hEE : E ≤ E')
    (h : TypeIIEstimate X U E C f) : TypeIIEstimate X U E' C f := by
  intro interval M Y hM hY hMU hYU hp1 hp2 a b ha
  refine (h interval M Y hM hY hMU hYU hp1 hp2 a b ha).trans ?_
  have h1 : 0 ≤ Real.sqrt C * (M : ℝ) * Real.sqrt (Y : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEE h1) (Real.sqrt_nonneg _)

/-- The common transfer with an arbitrary error level. -/
theorem cterm_transfer_bound {X U E C : ℝ} {f : ℕ → ℂ} (hX : 3 ≤ X) (hU : 1 ≤ U)
    (hUX : U ≤ X ^ (1 / 4 : ℝ)) (hE : 0 ≤ E) (hC : 1 ≤ C) (bounded : ∀ n, ‖f n‖ ≤ 1)
    (typeI : TypeIEstimate X U E C f) (typeII : TypeIIEstimate X U E C f)
    (interval : SummationInterval X) (weight : Targets.ArithmeticWeight) :
    ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * f n‖ ≤
      409600 * C * X * (E + X ^ (-1 / 4 : ℝ)) * (1 + Real.log (2 * X)) ^ 6 := by
  have hX1 : 1 ≤ X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
  have hL6 : 1 ≤ (1 + Real.log (2 * X)) ^ 6 := one_le_pow₀ hL1
  have hXq : 0 ≤ X ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  set E' := max E (X ^ (-1 / 4 : ℝ)) with hE'
  have hE'le : E' ≤ E + X ^ (-1 / 4 : ℝ) := max_le (by linarith) (by linarith)
  have hE'0 : 0 ≤ E' := le_max_of_le_left hE
  by_cases h1 : E' ≤ 1
  · have hc := common_weight_transfer hX hU hUX (le_max_right _ _) h1 hC bounded
      (cterm_typeI_mono (by linarith) (by linarith) (le_max_left _ _) typeI)
      (cterm_typeII_mono (le_max_left _ _) typeII)
    have hbase : 0 ≤ C * X * E' := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hE'0
    by_cases hw : weight = .unit
    · subst hw
      have := hc.1 interval
      unfold weightedIntervalSum at this
      refine this.trans ?_
      calc C * X * E' ≤ C * X * E' * (1 + Real.log (2 * X)) ^ 6 := le_mul_of_one_le_right hbase hL6
        _ ≤ 409600 * C * X * (E + X ^ (-1 / 4 : ℝ)) * (1 + Real.log (2 * X)) ^ 6 := by
            have : 0 ≤ C * X := mul_nonneg (by linarith) (by linarith)
            have h6 : 0 ≤ (1 + Real.log (2 * X)) ^ 6 := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hE'le this]
    · have := hc.2 weight hw interval
      unfold weightedIntervalSum at this
      refine this.trans ?_
      have hl6 : Real.log (2 * X) ^ 6 ≤ (1 + Real.log (2 * X)) ^ 6 :=
        pow_le_pow_left₀ hlog (by linarith) 6
      have : 0 ≤ C * X := mul_nonneg (by linarith) (by linarith)
      calc 204800 * C * X * E' * Real.log (2 * X) ^ 6
          ≤ 204800 * C * X * (E + X ^ (-1 / 4 : ℝ)) * (1 + Real.log (2 * X)) ^ 6 := by
            have h6 : 0 ≤ Real.log (2 * X) ^ 6 := by positivity
            have hA : 0 ≤ 204800 * C * X := by positivity
            calc _ ≤ 204800 * C * X * (E + X ^ (-1 / 4 : ℝ)) * Real.log (2 * X) ^ 6 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE'le hA) h6
              _ ≤ _ := mul_le_mul_of_nonneg_left hl6 (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C * X * (E + X ^ (-1 / 4 : ℝ)) * (1 + Real.log (2 * X)) ^ 6 := by
              positivity
            nlinarith
  · push Not at h1
    refine (cterm_trivial_sum hX1 f bounded interval weight).trans ?_
    have hEE : 1 ≤ E + X ^ (-1 / 4 : ℝ) := by linarith
    have hX0 : 0 ≤ X := by linarith
    calc 2 * X * (1 + Real.log (2 * X)) ≤ 2 * X * (1 + Real.log (2 * X)) ^ 6 := by
          have := pow_le_pow_right₀ hL1 (show 1 ≤ 6 by norm_num)
          rw [pow_one] at this
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 409600 * C * X * (E + X ^ (-1 / 4 : ℝ)) * (1 + Real.log (2 * X)) ^ 6 := by
          have h6 : 0 ≤ (1 + Real.log (2 * X)) ^ 6 := by positivity
          have hCX : X ≤ C * X := le_mul_of_one_le_left hX0 hC
          have hCX0 : 0 ≤ C * X := by linarith
          have : C * X ≤ C * X * (E + X ^ (-1 / 4 : ℝ)) := le_mul_of_one_le_right hCX0 hEE
          have : 2 * X ≤ 409600 * C * X * (E + X ^ (-1 / 4 : ℝ)) := by nlinarith
          exact mul_le_mul_of_nonneg_right this h6

/-- Paper: a:classical-prime-minor-leading and a:linear-minor (all five weights). -/
theorem cterm_minor_five (D : ℕ) (hD : 1 ≤ D) :
    ∃ (K c : ℝ) (A : ℕ), 0 < K ∧ 0 < c ∧ ∀ {X R : ℝ}, 3 ≤ X → 2 ≤ R → R ≤ X →
      ∀ Q : ℝ[X], Q.natDegree ≤ D →
      (∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R → R < |Q.coeff D - (num : ℝ) / (q : ℝ)| * X ^ D) →
      ∀ (interval : SummationInterval X) (weight : Targets.ArithmeticWeight),
        ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * e (Q.eval (n : ℝ))‖ ≤
          K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + X ^ (-1 / 4 : ℝ)) := by
  rcases Nat.lt_or_ge D 2 with hD1 | hD2
  · -- degree one
    have hD1' : D = 1 := by omega
    subst hD1'
    refine ⟨409600 * 2048, 1 / 32, 8, by norm_num, by norm_num, ?_⟩
    intro X R hX hR hRX Q hQ minor interval weight
    have hX1 : 1 ≤ X := by linarith
    have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have hQe : ∀ x : ℝ, Q.eval x = Q.coeff 1 * x + Q.coeff 0 := by
      intro x
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hQ]
      simp only [eval_add, eval_mul, eval_C, eval_X]
    simp_rw [hQe]
    have minor' : ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        R < |Q.coeff 1 - (num : ℝ) / (q : ℝ)| * X := fun num q h1 h2 => by
      simpa using minor num q h1 h2
    have hT1 := GRH.linear_minor_typeI_common (beta := Q.coeff 0) hX (by linarith)
      (by norm_num : (1 : ℝ) ≤ 2048) minor'
    have hT2 := GRH.linear_minor_typeII (beta := Q.coeff 0) hX hR minor'
    have hU : 1 ≤ R ^ (1 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hUX : R ^ (1 / 16 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
      (Real.rpow_le_rpow (by linarith) hRX (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hE0 : 0 ≤ GRH.linearMinorError X R := by
      unfold GRH.linearMinorError; positivity
    have h := cterm_transfer_bound hX hU hUX hE0 (by norm_num) (fun n => (norm_e _).le)
      hT1 hT2 interval weight
    refine h.trans ?_
    unfold GRH.linearMinorError
    have hL1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
    have hl2 : Real.log (2 * X) ^ 2 ≤ (1 + Real.log (2 * X)) ^ 2 :=
      pow_le_pow_left₀ hlog (by linarith) 2
    have hR0 : 0 ≤ R ^ (-1 / 32 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hXq : 0 ≤ X ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hl2' : 1 ≤ (1 + Real.log (2 * X)) ^ 2 := one_le_pow₀ hL1
    have key : Real.log (2 * X) ^ 2 * R ^ (-1 / 32 : ℝ) + X ^ (-1 / 4 : ℝ) ≤
        (1 + Real.log (2 * X)) ^ 2 * (R ^ (-(1 / 32 : ℝ)) + X ^ (-1 / 4 : ℝ)) := by
      rw [show (-(1 / 32 : ℝ)) = -1 / 32 by ring]
      nlinarith
    have h6 : 0 ≤ (1 + Real.log (2 * X)) ^ 6 := by positivity
    calc 409600 * 2048 * X * (Real.log (2 * X) ^ 2 * R ^ (-1 / 32 : ℝ) + X ^ (-1 / 4 : ℝ)) *
          (1 + Real.log (2 * X)) ^ 6
        ≤ 409600 * 2048 * X * ((1 + Real.log (2 * X)) ^ 2 *
            (R ^ (-(1 / 32 : ℝ)) + X ^ (-1 / 4 : ℝ))) * (1 + Real.log (2 * X)) ^ 6 := by
          gcongr
      _ = _ := by ring
  · -- degree at least two
    set Cst := GRH.higherMinorTransferConstant D
    have hCst := GRH.higherMinorTransferConstant_ge_one D
    refine ⟨409600 * Cst, 2 * GRH.polynomialMinorExponent D, 4 * D ^ 2 + 6, by positivity,
      by have := GRH.polynomialMinorExponent_pos D (by omega); positivity, ?_⟩
    intro X R hX hR hRX Q hQ minor interval weight
    have hX1 : 1 ≤ X := by linarith
    have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have minor' : ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        R < |Q.coeff D - (num : ℝ) / (q : ℝ)| * X ^ D := minor
    have hT1 := GRH.higher_minor_typeI_common D hD2 hX hR
      (le_max_left (GRH.higherTypeIConstant D) (GRH.higherTypeIINormConstant D ^ 2)) Q hQ minor'
    have hT2 := GRH.higher_minor_typeII_common D hD2 hX hR
      (le_max_right (GRH.higherTypeIConstant D) (GRH.higherTypeIINormConstant D ^ 2)) Q hQ minor'
    have hβpos : 0 < GRH.higherTypeIBeta D := by unfold GRH.higherTypeIBeta; positivity
    have hβle : GRH.higherTypeIBeta D ≤ 1 / 4 := by
      unfold GRH.higherTypeIBeta
      have : (4 : ℝ) ≤ (D : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hU : 1 ≤ R ^ GRH.higherTypeIBeta D := Real.one_le_rpow (by linarith) hβpos.le
    have hUX : R ^ GRH.higherTypeIBeta D ≤ X ^ (1 / 4 : ℝ) :=
      (Real.rpow_le_rpow (by linarith) hRX hβpos.le).trans
        (Real.rpow_le_rpow_of_exponent_le hX1 hβle)
    have hE0 : 0 ≤ GRH.higherMinorError D X R := by
      unfold GRH.higherMinorError; positivity
    have h := cterm_transfer_bound hX hU hUX hE0 hCst (fun n => (norm_e _).le) hT1 hT2
      interval weight
    refine h.trans ?_
    unfold GRH.higherMinorError
    have hL1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
    have hl2 : Real.log (2 * X) ^ (4 * D ^ 2) ≤ (1 + Real.log (2 * X)) ^ (4 * D ^ 2) :=
      pow_le_pow_left₀ hlog (by linarith) _
    have hl2' : 1 ≤ (1 + Real.log (2 * X)) ^ (4 * D ^ 2) := one_le_pow₀ hL1
    have hR0 : 0 ≤ R ^ (-2 * GRH.polynomialMinorExponent D) := Real.rpow_nonneg (by linarith) _
    have hXq : 0 ≤ X ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have key : Real.log (2 * X) ^ (4 * D ^ 2) * R ^ (-2 * GRH.polynomialMinorExponent D) +
        X ^ (-1 / 4 : ℝ) ≤ (1 + Real.log (2 * X)) ^ (4 * D ^ 2) *
          (R ^ (-(2 * GRH.polynomialMinorExponent D)) + X ^ (-1 / 4 : ℝ)) := by
      rw [show -(2 * GRH.polynomialMinorExponent D) = -2 * GRH.polynomialMinorExponent D by ring]
      nlinarith
    have h6 : 0 ≤ (1 + Real.log (2 * X)) ^ 6 := by positivity
    calc 409600 * Cst * X * (Real.log (2 * X) ^ (4 * D ^ 2) *
          R ^ (-2 * GRH.polynomialMinorExponent D) + X ^ (-1 / 4 : ℝ)) *
          (1 + Real.log (2 * X)) ^ 6
        ≤ 409600 * Cst * X * ((1 + Real.log (2 * X)) ^ (4 * D ^ 2) *
          (R ^ (-(2 * GRH.polynomialMinorExponent D)) + X ^ (-1 / 4 : ℝ))) *
            (1 + Real.log (2 * X)) ^ 6 := by gcongr
      _ = _ := by ring

end GelfondSarnak.PisotNumeration
