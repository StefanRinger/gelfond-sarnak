module

public import GelfondSarnak.Recurrence.ShortRelation
public import GelfondSarnak.Recurrence.ParameterChoices
public import GelfondSarnak.Recurrence.ConstructReturn

@[expose] public section

/-! # Simultaneous monomial returns at natural scales

The induction proves one spare power in the length bound. This permits
passing to arbitrary real scales without changing the paper's exponent.
-/

set_option autoImplicit false

noncomputable section

open Filter Finset
open scoped BigOperators

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. For all sufficiently large natural scales,
uniformly over every coefficient tuple, a simultaneous return occurs before
`U^(R-1)`, with the exact recursively prescribed exponent `R`. -/
theorem simultaneous_return_nat (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ α : Fin m → ℝ,
      ∃ z : ℕ, 1 ≤ z ∧ z ≤ U ^ (returnExponent m k - 1) ∧
        ∀ i, circleNorm (α i * (z : ℝ) ^ k) ≤ 1 / (2 * U) := by
  induction m with
  | zero =>
    exact Filter.Eventually.of_forall (fun U α =>
      ⟨1, by decide, by simp [returnExponent], fun i => Fin.elim0 i⟩)
  | succ m ih =>
    let h := returnWeylExponent (m + 1) k
    let D := returnRelationExponent (m + 1) k
    let r := returnExponent m k
    let S := returnExponent (m + 1) k - 1
    let T := (D + 3) * r
    have margins := returnExponent_margins m k hk
    have hS : 2 * h ≤ S := by dsimp [h, S]; omega
    have hsize : D + T ≤ S := by dsimp [D, T, r, S]; omega
    have hmargin : D * (k - 1) + T * k + h + 3 ≤ S := by
      have hm : D * (k - 1) + T * k + h + 4 ≤ returnExponent (m + 1) k := by
        convert margins.2.2 using 1 <;> dsimp [D, T, h, r] <;> ring
      dsimp [S]
      omega
    obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp ih
    filter_upwards [eventually_ge_atTop (max U₀ 2), eventual_return_cutoff (m + 1),
      eventual_return_weyl_error (m + 1) k S hk hS,
      eventual_return_relation_size (m + 1) k (by omega),
      eventually_nat_mul_pow_lt (2 * ((m : ℝ) + 1)) (show (0 : ℕ) < 2 by decide)]
      with U hU hcutoff hweyl hrelSize hsmall
    intro α
    have hUtwo : 2 ≤ U := (le_max_right U₀ 2).trans hU
    have hUnat : 0 < U := by omega
    have hUr : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
    have hUpos : (0 : ℝ) < U := by exact_mod_cast hUnat
    have hsmall' : 2 * ((m : ℝ) + 1) < (U : ℝ) ^ 2 := by
      simpa only [pow_zero, mul_one] using hsmall
    by_contra hnone
    push_neg at hnone
    have hfar : ∀ z : ℕ, 1 ≤ z → z ≤ U ^ S →
        ∃ i, 2 * (1 / (4 * (U : ℝ))) < circleNorm (α i * (z : ℝ) ^ k) := by
      intro z hz hbound
      obtain ⟨i, hi⟩ := hnone z hz hbound
      refine ⟨i, ?_⟩
      convert hi using 1 <;> ring
    obtain ⟨a, hnonzero, ha, hrelation⟩ := short_relation_of_no_return hk
      (pow_pos hUnat h) (pow_pos hUnat S) (pow_pos hUnat (3 * (m + 1) + 3))
      (1 / (4 * (U : ℝ))) ((U : ℝ) ^ h / (U : ℝ) ^ S)
      (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      α hfar hcutoff.2 hweyl
    have habound (i : Fin (m + 1)) : ((a i).natAbs : ℝ) ≤ (U : ℝ) ^ D := by
      have hc : (a i).natAbs ≤ U ^ D := (ha i).trans hrelSize
      exact_mod_cast hc
    have hreturn : ∀ β : Fin m → ℝ, ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ (U : ℝ) ^ T ∧
        ∀ i, circleNorm (β i * (t : ℝ) ^ k) ≤ 1 / (U : ℝ) ^ (D + 3) := by
      intro β
      have hUpow : U ≤ U ^ (D + 3) := Nat.le_pow (a := U) (by omega)
      have hU₀' : U₀ ≤ U ^ (D + 3) := ((le_max_left U₀ 2).trans hU).trans hUpow
      obtain ⟨t, htpos, htbound, hterror⟩ := hU₀ (U ^ (D + 3)) hU₀' β
      refine ⟨t, htpos, ?_, ?_⟩
      · have htbound' : t ≤ (U ^ (D + 3)) ^ r := htbound.trans
          (pow_le_pow_right₀ (by omega : 1 ≤ U ^ (D + 3)) (Nat.sub_le r 1))
        rw [← pow_mul] at htbound'
        exact_mod_cast htbound'
      · intro i
        apply (hterror i).trans
        rw [Nat.cast_pow]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [pow_pos hUpos (D + 3)]
    obtain ⟨z, hzpos, hzbound, hzerror⟩ := construct_return_on_power_scales
      (m := m) (k := k) (D := D) (T := T) (h := h) (S := S)
      (by omega) (U : ℝ) hUr hsize hmargin α a hnonzero habound hrelation.le hreturn
    have hzbound' : z ≤ U ^ S := by exact_mod_cast hzbound
    obtain ⟨i, hi⟩ := hnone z hzpos hzbound'
    have hfinal : ((m : ℝ) + 1) / (U : ℝ) ^ 3 < 1 / (2 * U) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      have hmul := mul_lt_mul_of_pos_right hsmall' hUpos
      nlinarith [hmul]
    exact (not_lt_of_ge ((hzerror i).trans hfinal.le)) hi

end GelfondSarnak.Recurrence
