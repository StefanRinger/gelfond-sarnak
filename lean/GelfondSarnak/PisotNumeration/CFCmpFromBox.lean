import GelfondSarnak.PisotNumeration.CFCmpTransfer
import GelfondSarnak.PisotNumeration.CFCmpStatement

/-!
# From the box bounds of the comparison summand to `c:finite-state-comparison`

Paper, proof of Proposition `c:finite-state-comparison`, last part: "Apply the transfer in the
proof of Theorem `c:pisot-character` … This proves the power estimate."

* `CFCmpBoxBounds`: Type I and averaged Type II box bounds (saving `Z^{-κ}`) for the halved
  comparison summand `½ e(Q₀(n)) (F_L − F̄_L^{orb})(P(n) + b)` at every scale `Z ≥ Z₀`, uniformly
  for `L ≤ ζ_b log_β Z`, `b ≥ 0`, bounded lower rules and twists of degree `≤ k'`;
* `cfcmp_norm_diff_le`: `|F_L − F̄_L^{orb}| ≤ 2`;
* `cfcmp_power_of_box`: box bounds with twist degree `max k 1` give the power estimate of
  `CFCmpStatement` for the data, with `ζ = ζ_b/2` and `η = κ/8`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Arithmetic GelfondSarnak.Targets
  Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- Box bounds for the halved comparison summand at all scales `Z ≥ Z₀`, uniformly in
`L ≤ ζ_b log_β Z`, the shift, the bounded lower rule and the twist of degree `≤ k`. -/
def CFCmpBoxBounds (c : Fld β) (Fr : PisotFrame Nm β) (P : Polynomial ℚ) (k : ℕ) {nτ : ℕ}
    (τ : Fin nτ → ℕ) (D₁ : ℕ) (bexp κ Cb Z₀ ζb : ℝ) : Prop :=
  ∀ Z : ℝ, Z₀ ≤ Z → ∀ L : ℕ, (L : ℝ) ≤ ζb * Real.logb β Z →
  ∀ (b : ℕ) (R : CFCmpRule nτ Q), R.Bounded → ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
    CFCmpBoxAt (fun n => (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n) Z bexp κ Cb

/-- `|F_L − F̄_L^{orb}| ≤ 2` for a bounded lower rule. -/
theorem cfcmp_norm_diff_le (c : Fld β) (Fr : PisotFrame Nm β) {nτ : ℕ} (R : CFCmpRule nτ Q)
    (hR : R.Bounded) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ) :
    ‖cfcmpDiff c Fr R τ D₁ L v‖ ≤ 2 := by
  unfold cfcmpDiff cfcmpF cfcmpOrb
  refine (norm_sub_le _ _).trans ?_
  have h1 := hR (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)
    (Nm.run (cfcmpWord β Q (v / (c : ℝ)) L)
      (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)))
  have h2 := Fr.norm_orbitAvg_le (Nm.image Finset.univ (cfcmpWord β Q (v / (c : ℝ)) L))
    (R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v))
    (fun x => hR _ _ x)
    (Nm.run (cfcmpWord β Q (v / (c : ℝ)) L)
      (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)))
  linarith

/-- The halved summand is bounded by one. -/
theorem cfcmp_half_summand_norm (c : Fld β) (Fr : PisotFrame Nm β) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (hR : R.Bounded) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (P : Polynomial ℚ)
    (b : ℕ) (Q₀ : Polynomial ℝ) (n : ℕ) :
    ‖(1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n‖ ≤ 1 := by
  unfold cfcmpSummand
  rw [norm_mul, norm_mul, cchar_norm_eR, one_mul]
  have := cfcmp_norm_diff_le c Fr R hR τ D₁ L (((intEval P n + b : ℤ) : ℝ))
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h2]; linarith

/-- A linear phase is absorbed into the twist of the summand. -/
theorem cfcmp_summand_linear (c : Fld β) (Fr : PisotFrame Nm β) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (P : Polynomial ℚ) (b : ℕ)
    (Q₀ : Polynomial ℝ) (θ' : ℝ) :
    (fun n : ℕ => (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n * e (θ' * (n : ℝ))) =
      fun n => (1 / 2 : ℂ) *
        cfcmpSummand c Fr R τ D₁ L P b (Q₀ + Polynomial.C θ' * Polynomial.X) n := by
  funext n
  unfold cfcmpSummand
  rw [cchar_eR_eq_e, cchar_eR_eq_e]
  have : e ((Q₀ + Polynomial.C θ' * Polynomial.X).eval (n : ℝ)) =
      e (Q₀.eval (n : ℝ)) * e (θ' * (n : ℝ)) := by
    rw [← e_add]; congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [this]; ring

set_option maxHeartbeats 400000 in
/-- Paper: c:finite-state-comparison (the transfer step): box bounds for the halved summand
with twist degree `max k 1` give the power estimate with `ζ = ζ_b/2`, `η = κ/8`. -/
theorem cfcmp_power_of_box (hβ : 1 < β) (c : Fld β) (Fr : PisotFrame Nm β) (P : Polynomial ℚ)
    (k : ℕ) {nτ : ℕ} (τ : Fin nτ → ℕ) (D₁ : ℕ) {bexp κ Cb Z₀ ζb : ℝ} (hb0 : 0 < bexp)
    (hb1 : bexp ≤ 1 / 4) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hζb : 0 < ζb)
    (hbb : CFCmpBoxBounds c Fr P (max k 1) τ D₁ bexp κ Cb Z₀ ζb) :
    ∃ ζ η C : ℝ, 0 < ζ ∧ 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
        ∀ L : ℕ, (L : ℝ) ≤ ζ * Real.logb β X → ∀ (b : ℕ) (R : CFCmpRule nτ Q), R.Bounded →
        ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
          ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n‖ ≤
            C * X ^ (1 - η) := by
  obtain ⟨C₀, hC₀, hdy⟩ := cfcmp_dyadic_bound (Cb := Cb) (Z₀ := Z₀) hb0 hb1 hκ0 hκ1
  refine ⟨ζb / 2, κ / 8, 4 * C₀ * (48 / κ) ^ 6, by positivity, by positivity, ?_⟩
  intro X hX w cut hl hu L hL b R hR Q₀ hQ₀
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.logb β X := Real.logb_nonneg hβ hX1
  set g : ℕ → ℂ := fun n => (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n with hg
  have hgb : ∀ n, ‖g n‖ ≤ 1 := fun n => cfcmp_half_summand_norm c Fr R hR τ D₁ L P b Q₀ n
  have hbox : ∀ Z : ℝ, Z₀ ≤ Z → X ^ (1 / 2 : ℝ) ≤ Z → Z ≤ X →
      ∀ θ' : ℝ, CFCmpBoxAt (fun n => g n * e (θ' * (n : ℝ))) Z bexp κ Cb := by
    intro Z hZ₀ hXZ _ θ'
    have hXZ0 : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have hlogZ : (1 / 2) * Real.logb β X ≤ Real.logb β Z := by
      have h1 : Real.logb β (X ^ (1 / 2 : ℝ)) ≤ Real.logb β Z :=
        Real.logb_le_logb_of_le hβ hXZ0 hXZ
      rwa [Real.logb_rpow_eq_mul_logb_of_pos hX0] at h1
    have hLZ : (L : ℝ) ≤ ζb * Real.logb β Z := by
      calc (L : ℝ) ≤ ζb / 2 * Real.logb β X := hL
        _ = ζb * ((1 / 2) * Real.logb β X) := by ring
        _ ≤ ζb * Real.logb β Z := mul_le_mul_of_nonneg_left hlogZ hζb.le
    have heq : (fun n : ℕ => g n * e (θ' * (n : ℝ))) = fun n => (1 / 2 : ℂ) *
        cfcmpSummand c Fr R τ D₁ L P b (Q₀ + Polynomial.C θ' * Polynomial.X) n :=
      cfcmp_summand_linear c Fr R τ D₁ L P b Q₀ θ'
    rw [heq]
    exact hbb Z hZ₀ L hLZ b R hR _ (cchar_natDegree_linear Q₀ θ' hQ₀)
  have hmain := hdy X hX g hgb hbox w cut hl hu
  have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n =
      2 * ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * g n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hg]; ring
  rw [hsum, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hlog := cfcmp_log_pow_le hκ0 hX1
  have h2X : (2 * X) ^ (κ / 8) ≤ 2 * X ^ (κ / 8) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    have : (2 : ℝ) ^ (κ / 8) ≤ 2 := by
      calc (2 : ℝ) ^ (κ / 8) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hX0.le _)
  have hXa : X * X ^ (κ / 8) * X ^ (-(κ / 4)) = X ^ (1 - κ / 8) := by
    rw [← Real.rpow_one_add' hX0.le (by positivity), ← Real.rpow_add hX0]
    · congr 1; ring
  have hc6 : 0 ≤ (48 / κ) ^ 6 := by positivity
  have hXc : 0 ≤ X ^ (-(κ / 4)) := Real.rpow_nonneg hX0.le _
  calc 2 * ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * g n‖
      ≤ 2 * (C₀ * X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ ≤ 2 * (C₀ * X * ((48 / κ) ^ 6 * (2 * X ^ (κ / 8))) * X ^ (-(κ / 4))) := by
        gcongr
        exact hlog.trans (mul_le_mul_of_nonneg_left h2X hc6)
    _ = 4 * C₀ * (48 / κ) ^ 6 * (X * X ^ (κ / 8) * X ^ (-(κ / 4))) := by ring
    _ = 4 * C₀ * (48 / κ) ^ 6 * X ^ (1 - κ / 8) := by rw [hXa]

end GelfondSarnak.PisotNumeration
