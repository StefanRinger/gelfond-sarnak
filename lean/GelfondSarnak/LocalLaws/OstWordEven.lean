import GelfondSarnak.LocalLaws.OstWordLog
import Mathlib.Data.Nat.Choose.Central

/-!
# Even moments of the word law (Theorem `cllt:o-llt`, proof)

Paper, Appendix `pisot-laws.tex`, proof of Theorem `cllt:o-llt`: "Lemma `cllt:o-mgf` at
`t = ±√(r/L)` gives `E(z(U) − M_L)^{2r} ≤ (CL)^r r!` for `r ≤ cL`."

* `ost_even_key`: `E exp(u(z − M_L)) ≤ exp(K L u²)` for real `|u| < τ/2`;
* `ostWordEvenMoment_holds : OstWordEvenMomentStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- `V_L ≤ C L` for all `L`. -/
theorem ost_var_le_lin (hb : Bounded a A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ostWordVar a L ≤ C * L := by
  obtain ⟨C, hC⟩ := ost_increments hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  refine ⟨C, hC0, fun L => ?_⟩
  induction L with
  | zero => rw [ostWordVar_zero]; simp
  | succ L ih =>
    have := (abs_le.mp (hC L).2).2
    push_cast; linarith

theorem ostWordMgf_real (a : ℕ → ℕ) (L : ℕ) (u : ℝ) :
    ostWordMgf a L (u : ℂ) =
      (((∑ v ∈ range (q a L), Real.exp (u * (z a v : ℝ))) / q a L : ℝ) : ℂ) := by
  unfold ostWordMgf
  push_cast
  rfl

/-- The real exponential moment: `E exp(u(z − M_L)) ≤ exp((C_V/2 + 1/τ²) L u²)`. -/
theorem ost_even_key (hb : Bounded a A) {L : ℕ} {u : ℝ} (hu : |u| < ostTau A / 2) {CV : ℝ}
    (hCV : ostWordVar a L ≤ CV * L) :
    (∑ v ∈ range (q a L), Real.exp (u * ((z a v : ℝ) - ostWordMean a L))) / q a L ≤
      Real.exp ((CV / 2 + 1 / ostTau A ^ 2) * L * u ^ 2) := by
  set τ := ostTau A with hτdef
  have hτ : 0 < τ := ostTau_pos hb
  have hq := cost_q_pos_real hb L
  set t : ℂ := (u : ℂ) with htdef
  have htn : ‖t‖ = |u| := by rw [htdef, Complex.norm_real, Real.norm_eq_abs]
  have htt : ‖t‖ < τ / 2 := by rw [htn]; exact hu
  have hK : ∀ s ∈ Metric.ball (0 : ℂ) τ, ‖ostF a L s‖ ≤ L / 4 := fun s hs =>
    ostF_norm_le hb (ost_mem_ball_le hs) L
  have htay := ost_cauchy_taylor hτ (ostF_differentiableOn hb L) hK htt
  obtain ⟨hM, hV⟩ := ostF_derivs hb (a := a) L
  rw [ostF_zero hb, hM, hV, zero_add] at htay
  have hexp := ostF_exp hb (t := t) (by linarith) L
  rw [htdef, ostWordMgf_real] at hexp
  -- the real mgf
  set R : ℝ := (∑ v ∈ range (q a L), Real.exp (u * (z a v : ℝ))) / q a L with hR
  have hRe : R = Real.exp (ostF a L t).re := by
    have := congrArg norm hexp
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    exact this.symm
  have hLHS : (∑ v ∈ range (q a L), Real.exp (u * ((z a v : ℝ) - ostWordMean a L))) / q a L =
      Real.exp (-(u * ostWordMean a L)) * R := by
    rw [hR, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hLHS, hRe, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- `Re F(u) − uM ≤ |F(u) − Mu| ≤ V u²/2 + C L |u|³`
  have h1 : -(u * ostWordMean a L) + (ostF a L t).re = (ostF a L t - (ostWordMean a L : ℂ) * t).re := by
    rw [Complex.sub_re, htdef, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [h1]
  refine (Complex.re_le_norm _).trans ?_
  have h2 : ‖ostF a L t - (ostWordMean a L : ℂ) * t‖ ≤
      ‖ostF a L t - ((ostWordMean a L : ℂ) * t + (ostWordVar a L : ℂ) * t ^ 2 / 2)‖ +
        ‖(ostWordVar a L : ℂ) * t ^ 2 / 2‖ := by
    have := norm_add_le (ostF a L t - ((ostWordMean a L : ℂ) * t + (ostWordVar a L : ℂ) * t ^ 2 / 2))
      ((ostWordVar a L : ℂ) * t ^ 2 / 2)
    rw [show ostF a L t - ((ostWordMean a L : ℂ) * t + (ostWordVar a L : ℂ) * t ^ 2 / 2) +
      (ostWordVar a L : ℂ) * t ^ 2 / 2 = ostF a L t - (ostWordMean a L : ℂ) * t by ring] at this
    exact this
  have hV0 := ostWordVar_nonneg a L
  have h3 : ‖(ostWordVar a L : ℂ) * t ^ 2 / 2‖ = ostWordVar a L * u ^ 2 / 2 := by
    rw [norm_div, norm_mul, norm_pow, htn, Complex.norm_real, Real.norm_of_nonneg hV0,
      sq_abs]; norm_num
  rw [htn] at htay
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have h4 : 8 * ((L : ℝ) / 4) / τ ^ 3 * |u| ^ 3 ≤ 1 / τ ^ 2 * L * u ^ 2 := by
    have e : |u| ^ 3 = |u| * u ^ 2 := by rw [pow_succ, sq_abs, mul_comm]
    rw [e]
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have : 8 * ((L : ℝ) / 4) / τ ^ 3 * (|u| * u ^ 2) = 2 * |u| / τ * (1 / τ ^ 2 * L * u ^ 2) := by
      field_simp; ring
    rw [this]
    have h5 : 2 * |u| / τ ≤ 1 := by rw [div_le_one hτ]; linarith
    have h6 : 0 ≤ 1 / τ ^ 2 * L * u ^ 2 := by positivity
    nlinarith
  have h5 : ostWordVar a L * u ^ 2 / 2 ≤ CV / 2 * L * u ^ 2 := by
    have := mul_le_mul_of_nonneg_right hCV (sq_nonneg u)
    linarith
  rw [h3] at h2
  linarith

/-- `x^{2r} ≤ (2r)! u^{−2r} (e^{ux} + e^{−ux})` for `u > 0`. -/
theorem ost_pow_le_exp {u : ℝ} (hu : 0 < u) (x : ℝ) (r : ℕ) :
    x ^ (2 * r) ≤ (2 * r).factorial / u ^ (2 * r) * (Real.exp (u * x) + Real.exp (-(u * x))) := by
  have h := Real.pow_div_factorial_le_exp (x := |u * x|) (abs_nonneg (u * x)) (2 * r)
  have hf : (0 : ℝ) < (2 * r).factorial := by exact_mod_cast Nat.factorial_pos _
  have habs : |u * x| ^ (2 * r) = u ^ (2 * r) * x ^ (2 * r) := by
    rw [pow_mul, sq_abs, ← pow_mul, mul_pow]
  have hexp : Real.exp |u * x| ≤ Real.exp (u * x) + Real.exp (-(u * x)) := by
    rcases abs_cases (u * x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
      linarith [Real.exp_pos (u * x), Real.exp_pos (-(u * x))]
  rw [habs, div_le_iff₀ hf] at h
  have hu2 : 0 < u ^ (2 * r) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hu2]
  nlinarith

/-- `(2r)! ≤ 4^r r! r^r`. -/
theorem ost_two_mul_factorial_le (r : ℕ) :
    ((2 * r).factorial : ℝ) ≤ 4 ^ r * r.factorial * (r : ℝ) ^ r := by
  have h1 : (2 * r).factorial = Nat.centralBinom r * r.factorial * r.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.choose_mul_factorial_mul_factorial
      (show r ≤ 2 * r by omega), show 2 * r - r = r by omega]
  have h2 := Nat.centralBinom_le_four_pow r
  have h3 := Nat.factorial_le_pow r
  have h4 : (2 * r).factorial ≤ 4 ^ r * r.factorial * r ^ r := by
    rw [h1]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) h3
  exact_mod_cast h4

/-- Paper: `cllt:o-llt`, proof: `E(z(U) − M_L)^{2r} ≤ 4 (CL)^r r!` for `1 ≤ r ≤ cL`. -/
theorem ostWordEvenMoment_holds : OstWordEvenMomentStatement := by
  intro a A hb
  obtain ⟨CV, hCV0, hCV⟩ := ost_var_le_lin hb
  set τ := ostTau A with hτdef
  have hτ : 0 < τ := ostTau_pos hb
  set K : ℝ := CV / 2 + 1 / τ ^ 2 with hK
  refine ⟨τ ^ 2 / 8, 4 * Real.exp K, by positivity, fun L hL r hr hrL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hq := cost_q_pos_real hb L
  set u : ℝ := Real.sqrt (r / L) with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu2 : u ^ 2 = r / L := Real.sq_sqrt (by positivity)
  have hut : |u| < τ / 2 := by
    rw [abs_of_pos hu0]
    have : u ^ 2 < (τ / 2) ^ 2 := by
      rw [hu2, div_lt_iff₀ hL0]
      have : (r : ℝ) ≤ τ ^ 2 / 8 * L := hrL
      nlinarith
    nlinarith
  have hut' : |-u| < τ / 2 := by rwa [abs_neg]
  have k1 := ost_even_key hb hut (hCV L)
  have k2 := ost_even_key hb hut' (hCV L)
  rw [neg_sq] at k2
  have hKr : K * L * u ^ 2 = K * r := by rw [hu2]; field_simp
  rw [hKr] at k1 k2
  -- pointwise bound
  have hpt : ∀ v ∈ range (q a L), ((z a v : ℝ) - ostWordMean a L) ^ (2 * r) ≤
      (2 * r).factorial / u ^ (2 * r) *
        (Real.exp (u * ((z a v : ℝ) - ostWordMean a L)) +
          Real.exp (-u * ((z a v : ℝ) - ostWordMean a L))) := by
    intro v _
    have := ost_pow_le_exp hu0 ((z a v : ℝ) - ostWordMean a L) r
    rwa [neg_mul]
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hmain : (∑ v ∈ range (q a L), ((z a v : ℝ) - ostWordMean a L) ^ (2 * r)) / q a L ≤
      (2 * r).factorial / u ^ (2 * r) * (2 * Real.exp (K * r)) := by
    rw [div_le_iff₀ hq]
    refine hsum.trans ?_
    have hk1 := (div_le_iff₀ hq).mp k1
    have hk2 := (div_le_iff₀ hq).mp k2
    have hpos : 0 ≤ ((2 * r).factorial : ℝ) / u ^ (2 * r) := by positivity
    nlinarith
  refine hmain.trans ?_
  -- arithmetic
  have hupow : u ^ (2 * r) = ((r : ℝ) / L) ^ r := by rw [pow_mul, hu2]
  rw [hupow]
  have hfac := ost_two_mul_factorial_le r
  have hexpr : Real.exp (K * r) = Real.exp K ^ r := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [hexpr]
  have hrL0 : (0 : ℝ) < ((r : ℝ) / L) ^ r := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hrL0]
  have hE : 0 < Real.exp K ^ r := by positivity
  have key : 4 * (4 * Real.exp K * L) ^ r * r.factorial * ((r : ℝ) / L) ^ r =
      4 * (4 ^ r * r.factorial * (r : ℝ) ^ r) * Real.exp K ^ r := by
    rw [div_pow, mul_pow, mul_pow]; field_simp
  rw [key]
  nlinarith

end GelfondSarnak.LocalLaws
