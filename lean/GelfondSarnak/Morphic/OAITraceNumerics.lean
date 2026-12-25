import GelfondSarnak.Morphic.OAIPeriodAvg
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerics of OAI Section 17

The parameters of Section 17: `m = ⌊B⌋` (so `ℓ = 2m`), `ρ = B^{−1−c_*/2}`, the reach
`L = ⌊2h e^{C₀B}⌋ ≥ h d` for all `d ∈ D`, and the block length `D₀`, a power of two with
`3e⁴B⁸(L + 1) < D₀ ≤ 2 ⌈3e⁴B⁸⌉ (L + 1)` (the preprint takes any `D₀ ≥ B^{10} H` coprime to `Q_B`;
a power of two is coprime to `Q_B` since all primes of `S` are odd).

The Mertens bound `∑_{p∈S} 1/p ≤ β(B) = 4 (log B / log 2 + 1)` controls `e^{θ v_Z} ≤ e^{β}` and
`E W² ≤ e^{c_W β}`, `c_W = (1 + A)² + 2`; the three error terms of (17.5) are then at most
`1/(3B²)` each for large `B` (`numerics_exc`, `numerics_yc`, `numerics_bd`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter GelfondSarnak.MorphicInputs
open scoped BigOperators

/-- `β(B) = 4 (log B / log 2 + 1)`, the Mertens bound for `∑_{p∈S} 1/p`. -/
def mertensBound (B : ℝ) : ℝ := 4 * (Real.log B / Real.log 2 + 1)

/-- `c_W = (1 + A)² + 2`. -/
def oaiCW : ℝ := (1 + oaiA) ^ 2 + 2

/-- The reach `L = ⌊2h e^{C₀B}⌋`. -/
def oaiReach (h : ℕ) (C₀ B : ℝ) : ℕ := ⌊2 * h * Real.exp (C₀ * B)⌋₊

/-- `N₁ = ⌈3e⁴B⁸⌉ (L + 1)`. -/
def oaiN1 (h : ℕ) (C₀ B : ℝ) : ℕ := ⌈3 * Real.exp 4 * B ^ 8⌉₊ * (oaiReach h C₀ B + 1)

/-- The block length `D₀ = 2^{⌊log₂ N₁⌋ + 1}`. -/
def oaiD0 (h : ℕ) (C₀ B : ℝ) : ℕ := 2 ^ (Nat.log 2 (oaiN1 h C₀ B) + 1)

theorem oaiCW_nonneg : 0 ≤ oaiCW := by unfold oaiCW; positivity

theorem oaiCstar_pos : 0 < oaiCstar := by unfold oaiCstar oaiEps; norm_num

theorem oaiCstar_lt : oaiCstar < 1 := by unfold oaiCstar oaiEps; norm_num

theorem reach_ge {h : ℕ} {τ C₀ H B : ℝ} (hτ : τ < 2) {D : Finset ℕ}
    (hD : IsAdmissibleFamily B τ C₀ H D) (d : ℕ) (hd : d ∈ D) : h * d ≤ oaiReach h C₀ B := by
  obtain ⟨hH1, hHB, hdD⟩ := hD
  obtain ⟨-, -, -, -, hdτ, -⟩ := hdD d hd
  unfold oaiReach
  apply Nat.le_floor
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hd2 : (d : ℝ) ≤ 2 * Real.exp (C₀ * B) := by nlinarith
  push_cast
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  nlinarith

theorem oaiN1_pos (h : ℕ) (C₀ B : ℝ) (hB : 1 ≤ B) : 0 < oaiN1 h C₀ B := by
  unfold oaiN1
  refine Nat.mul_pos (Nat.ceil_pos.2 (by positivity)) (Nat.succ_pos _)

theorem oaiD0_pos (h : ℕ) (C₀ B : ℝ) : 0 < oaiD0 h C₀ B := by unfold oaiD0; positivity

theorem oaiN1_lt_D0 (h : ℕ) (C₀ B : ℝ) : oaiN1 h C₀ B < oaiD0 h C₀ B :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem oaiD0_le (h : ℕ) (C₀ B : ℝ) (hB : 1 ≤ B) : oaiD0 h C₀ B ≤ 2 * oaiN1 h C₀ B := by
  unfold oaiD0
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (oaiN1_pos h C₀ B hB).ne')

/-- `D₀ > 3e⁴B⁸ L`. -/
theorem oaiD0_ge (h : ℕ) (C₀ B : ℝ) :
    3 * Real.exp 4 * B ^ 8 * oaiReach h C₀ B ≤ oaiD0 h C₀ B := by
  have h1 : (oaiN1 h C₀ B : ℝ) ≤ oaiD0 h C₀ B := by exact_mod_cast (oaiN1_lt_D0 h C₀ B).le
  refine le_trans ?_ h1
  unfold oaiN1
  push_cast
  have hc := Nat.le_ceil (3 * Real.exp 4 * B ^ 8)
  have hL : (0 : ℝ) ≤ oaiReach h C₀ B := Nat.cast_nonneg _
  have h8 : 0 ≤ 3 * Real.exp 4 * B ^ 8 := by positivity
  nlinarith

/-- `D₀ ≤ 24 h e⁴ B⁸ e^{C₀B}`. -/
theorem oaiD0_le_real (h : ℕ) (hh : 1 ≤ h) (C₀ B : ℝ) (hC₀ : 0 ≤ C₀) (hB : 1 ≤ B) :
    (oaiD0 h C₀ B : ℝ) ≤ 24 * h * Real.exp 4 * B ^ 8 * Real.exp (C₀ * B) := by
  have h1 : (oaiD0 h C₀ B : ℝ) ≤ 2 * oaiN1 h C₀ B := by exact_mod_cast oaiD0_le h C₀ B hB
  refine h1.trans ?_
  unfold oaiN1 oaiReach
  push_cast
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * Real.exp 4 * B ^ 8 by positivity)
  have hf := Nat.floor_le (show (0 : ℝ) ≤ 2 * h * Real.exp (C₀ * B) by positivity)
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hB8 : 1 ≤ B ^ 8 := one_le_pow₀ hB
  have heB : 1 ≤ Real.exp (C₀ * B) := Real.one_le_exp (by positivity)
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hx : 3 * Real.exp 4 * B ^ 8 + 1 ≤ 4 * Real.exp 4 * B ^ 8 := by nlinarith
  have hy : 2 * h * Real.exp (C₀ * B) + 1 ≤ 3 * h * Real.exp (C₀ * B) := by nlinarith
  have hc0 : (0 : ℝ) ≤ ⌈3 * Real.exp 4 * B ^ 8⌉₊ := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ ⌊2 * h * Real.exp (C₀ * B)⌋₊ := Nat.cast_nonneg _
  calc 2 * ((⌈3 * Real.exp 4 * B ^ 8⌉₊ : ℝ) * ((⌊2 * h * Real.exp (C₀ * B)⌋₊ : ℝ) + 1))
      ≤ 2 * ((4 * Real.exp 4 * B ^ 8) * (3 * h * Real.exp (C₀ * B))) := by
        gcongr
        · linarith
        · linarith
    _ = 24 * h * Real.exp 4 * B ^ 8 * Real.exp (C₀ * B) := by ring

theorem bandSet_odd {B : ℝ} (hB : 1 ≤ B) {p : ℕ} (hp : p ∈ bandSet B) : p ≠ 2 := by
  obtain ⟨-, hlog, -⟩ := bandSet_props hB hp
  have h1 : 1 ≤ B ^ (1 - oaiEps) := Real.one_le_rpow hB (by unfold oaiEps; norm_num)
  intro h2
  rw [h2] at hlog
  have : Real.log ((2 : ℕ) : ℝ) < 1 := by
    have := Real.log_two_lt_d9; push_cast; linarith
  linarith

theorem oaiD0_coprime (h : ℕ) (C₀ : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    Nat.Coprime (oaiD0 h C₀ B) (oaiQ B) := by
  unfold oaiD0
  refine Nat.Coprime.pow_left _ ?_
  unfold oaiQ
  refine Nat.coprime_prod_right_iff.2 fun p hp => ?_
  exact (Nat.coprime_primes Nat.prime_two (bandSet_prime hp)).2 (bandSet_odd hB hp).symm

/-- `∑_{p∈S} 1/p ≤ β(B)`. -/
theorem bandMass_le {B : ℝ} (hB : 1 ≤ B) : bandMass B ≤ mertensBound B := by
  unfold bandMass mertensBound
  have h1 : 1 ≤ B ^ (1 - oaiEps) := Real.one_le_rpow hB (by unfold oaiEps; norm_num)
  exact sum_inv_le_of_log_le hB _ fun p hp =>
    ⟨(bandSet_props hB hp).1, by linarith [(bandSet_props hB hp).2.1], (bandSet_props hB hp).2.2⟩

theorem centerMass_le_bandMass (B : ℝ) : centerMass B ≤ bandMass B := by
  unfold centerMass bandMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (centerBand_sub B) fun p _ _ => by positivity

theorem centerMass_nonneg (B : ℝ) : 0 ≤ centerMass B :=
  Finset.sum_nonneg fun p _ => by positivity

/-- `e^{θ v_Z} ≤ e^{β}`. -/
theorem E0_le {B : ℝ} (hB : 1 ≤ B) :
    Real.exp (oaiTheta * centerMass B) ≤ Real.exp (mertensBound B) := by
  refine Real.exp_le_exp.2 ?_
  have h1 := centerMass_le_bandMass B
  have h2 := bandMass_le hB
  have h3 := centerMass_nonneg B
  unfold oaiTheta
  linarith

/-- `√(E W²) ≤ e^{c_W β/2}`. -/
theorem sqrt_EW2_le {B : ℝ} (hB : 1 ≤ B) :
    Real.sqrt (resAvg B fun n => oaiW B n ^ 2) ≤ Real.exp (oaiCW * mertensBound B / 2) := by
  rw [Real.exp_half]
  refine Real.sqrt_le_sqrt ((resAvg_oaiW_sq_le B).trans (Real.exp_le_exp.2 ?_))
  exact mul_le_mul_of_nonneg_left (bandMass_le hB) oaiCW_nonneg

/-- `√(P(Y^c)) ≤ P₀^{−1/4} = e^{−B^{1−ε}/4}`. -/
theorem sqrt_yc_le (B : ℝ) {Y : Set ℤ}
    (hYc : resAvg B (Yᶜ.indicator fun _ => (1 : ℝ)) ≤ oaiP0 B ^ (-(1 / 2 : ℝ))) :
    Real.sqrt (resAvg B fun n => ycInd Y n) ≤ Real.exp (-(B ^ (1 - oaiEps)) / 4) := by
  have e : oaiP0 B ^ (-(1 / 2 : ℝ)) = Real.exp (-(B ^ (1 - oaiEps)) / 4 * 2) := by
    unfold oaiP0; rw [← Real.exp_mul]; ring_nf
  rw [show -(B ^ (1 - oaiEps)) / 4 = -(B ^ (1 - oaiEps)) / 4 * 2 / 2 by ring, Real.exp_half]
  refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (hYc.trans e.le))
  rfl

/-- `β(B) ≤ 6 log B + 4`. -/
theorem mertensBound_le {B : ℝ} (hB : 1 ≤ B) : mertensBound B ≤ 6 * Real.log B + 4 := by
  unfold mertensBound
  have hl := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  have hB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have : Real.log B / Real.log 2 ≤ 3 / 2 * Real.log B := by
    rw [div_le_iff₀ hl0]; nlinarith
  linarith

/-- The Markov ratio: from `ρ^{2m} · (#exc/Q) ≤ D₀ Λ` and `Λ ≤ B^{−(1+c_*)ℓ}` with `ℓ = 2m`,
`#exc/Q ≤ D₀ B^{−c_* m}`. -/
theorem exc_ratio_le {B : ℝ} (hB : 1 ≤ B) (m D₀ : ℕ) {avg Λ : ℝ}
    (hM : ((B ^ (-1 - oaiCstar / 2)) ^ 2) ^ m * avg ≤ D₀ * Λ)
    (hΛ : Λ ≤ B ^ (-(1 + oaiCstar) * ((2 * m : ℕ) : ℝ))) :
    avg ≤ D₀ * Real.exp (-(oaiCstar * m * Real.log B)) := by
  have hB0 : 0 < B := by linarith
  have hρ : ((B ^ (-1 - oaiCstar / 2)) ^ 2) ^ m =
      Real.exp (((2 * m : ℕ) : ℝ) * (Real.log B * (-1 - oaiCstar / 2))) := by
    rw [Real.rpow_def_of_pos hB0, ← pow_mul, ← Real.exp_nat_mul]
  rw [Real.rpow_def_of_pos hB0] at hΛ
  rw [hρ] at hM
  set y := ((2 * m : ℕ) : ℝ) * (Real.log B * (-1 - oaiCstar / 2))
  have hD : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
  have h1 : Real.exp y * avg ≤ D₀ * Real.exp (Real.log B * (-(1 + oaiCstar) * ((2 * m : ℕ) : ℝ))) :=
    hM.trans (mul_le_mul_of_nonneg_left hΛ hD)
  have h2 : avg = Real.exp (-y) * (Real.exp y * avg) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h2]
  calc Real.exp (-y) * (Real.exp y * avg)
      ≤ Real.exp (-y) * (D₀ * Real.exp (Real.log B * (-(1 + oaiCstar) * ((2 * m : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = D₀ * Real.exp (Real.log B * (-(1 + oaiCstar) * ((2 * m : ℕ) : ℝ)) + -y) := by
        rw [Real.exp_add]; ring
    _ = D₀ * Real.exp (-(oaiCstar * m * Real.log B)) := by
        congr 2; simp only [y]; push_cast; ring

theorem exp_tiny {B : ℝ} (hB : 0 < B) :
    Real.exp (-Real.log 3 - 2 * Real.log B) = 1 / (3 * B ^ 2) := by
  rw [show -Real.log 3 - 2 * Real.log B = -(Real.log (3 * B ^ 2)) by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem exp_mertens_le {B : ℝ} (hB : 1 ≤ B) :
    Real.exp (mertensBound B) ≤ Real.exp 4 * B ^ 6 := by
  have hB0 : 0 < B := by linarith
  calc Real.exp (mertensBound B) ≤ Real.exp (6 * Real.log B + 4) :=
        Real.exp_le_exp.2 (mertensBound_le hB)
    _ = Real.exp 4 * B ^ 6 := by
        rw [Real.exp_add, mul_comm, show 6 * Real.log B = Real.log (B ^ 6) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]

/-- The boundary term: `e^{β} L ≤ D₀/(3B²)`. -/
theorem numerics_bd (h : ℕ) (C₀ : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    Real.exp (mertensBound B) * oaiReach h C₀ B ≤ 1 / (3 * B ^ 2) * oaiD0 h C₀ B := by
  have hB0 : 0 < B := by linarith
  have hL : (0 : ℝ) ≤ oaiReach h C₀ B := Nat.cast_nonneg _
  have h1 := oaiD0_ge h C₀ B
  have h2 := exp_mertens_le hB
  calc Real.exp (mertensBound B) * oaiReach h C₀ B ≤ Real.exp 4 * B ^ 6 * oaiReach h C₀ B :=
        mul_le_mul_of_nonneg_right h2 hL
    _ = 1 / (3 * B ^ 2) * (3 * Real.exp 4 * B ^ 8 * oaiReach h C₀ B) := by
        field_simp
    _ ≤ 1 / (3 * B ^ 2) * oaiD0 h C₀ B :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `1/B² ≤ ρ = B^{−1−c_*/2}`. -/
theorem inv_sq_le_rho {B : ℝ} (hB : 1 ≤ B) : 1 / B ^ 2 ≤ B ^ (-1 - oaiCstar / 2) := by
  have hB0 : 0 < B := by linarith
  have h1 : B ^ (-2 : ℝ) ≤ B ^ (-1 - oaiCstar / 2) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith [oaiCstar_lt])
  have h2 : B ^ (-2 : ℝ) = 1 / B ^ 2 := by
    rw [Real.rpow_neg hB0.le, one_div]; norm_cast
  linarith

/-- The exceptional-block term: for large `B`,
`e^{β} e^{c_W β/2} √(D₀ B^{−c_* ⌊B⌋}) ≤ 1/(3B²)`. -/
theorem numerics_exc (h : ℕ) (hh : 1 ≤ h) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ B : ℝ in atTop, Real.exp (mertensBound B) * Real.exp (oaiCW * mertensBound B / 2) *
      Real.sqrt (oaiD0 h C₀ B * Real.exp (-(oaiCstar * ⌊B⌋₊ * Real.log B))) ≤
        1 / (3 * B ^ 2) := by
  set a : ℝ := 3 * oaiCW + 12
  set b : ℝ := 4 + 2 * oaiCW + (Real.log (24 * h) + 4) / 2 + Real.log 3
  set K : ℝ := 4 * (a + b + C₀ / 2) / oaiCstar
  have hcW := oaiCW_nonneg
  have hc := oaiCstar_pos
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hb : 0 ≤ b := by
    have : 0 ≤ Real.log (24 * h) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    simp only [b]; positivity
  have ha : 0 ≤ a := by simp only [a]; positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop K] with B hB2 hlogB
  have hB : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hl0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlB : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hB0]
  have hm : B - 1 ≤ (⌊B⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one B]
  set Φ := Real.log (24 * h) + 4 + 8 * Real.log B + C₀ * B - oaiCstar * (B - 1) * Real.log B
  have hD0 : (oaiD0 h C₀ B : ℝ) * Real.exp (-(oaiCstar * ⌊B⌋₊ * Real.log B)) ≤ Real.exp Φ := by
    have e1 : (24 * h * Real.exp 4 * B ^ 8 * Real.exp (C₀ * B)) *
        Real.exp (-(oaiCstar * (B - 1) * Real.log B)) = Real.exp Φ := by
      simp only [Φ]
      rw [show Real.log (24 * h) + 4 + 8 * Real.log B + C₀ * B -
          oaiCstar * (B - 1) * Real.log B = Real.log (24 * h) + 4 + Real.log (B ^ 8) + C₀ * B +
          -(oaiCstar * (B - 1) * Real.log B) by rw [Real.log_pow]; push_cast; ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
        Real.exp_log (by positivity)]
    rw [← e1]
    refine mul_le_mul (oaiD0_le_real h hh C₀ B hC₀ hB) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (by positivity)
    have : oaiCstar * (B - 1) * Real.log B ≤ oaiCstar * ⌊B⌋₊ * Real.log B := by
      have := mul_le_mul_of_nonneg_left hm hc.le
      exact mul_le_mul_of_nonneg_right this hl0
    linarith
  have hsq : Real.sqrt ((oaiD0 h C₀ B : ℝ) * Real.exp (-(oaiCstar * ⌊B⌋₊ * Real.log B))) ≤
      Real.exp (Φ / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt hD0
  have hβ := mertensBound_le hB
  have hexp : mertensBound B + oaiCW * mertensBound B / 2 + Φ / 2 ≤
      -Real.log 3 - 2 * Real.log B := by
    have hK : K * B ≤ Real.log B * B := mul_le_mul_of_nonneg_right hlogB (by linarith)
    have hKe : oaiCstar / 4 * (K * B) = (a + b + C₀ / 2) * B := by
      simp only [K]; field_simp
    have hBB : B / 2 * Real.log B ≤ (B - 1) * Real.log B :=
      mul_le_mul_of_nonneg_right (by linarith) hl0
    have h1 : oaiCstar / 4 * (B * Real.log B) ≤ oaiCstar / 2 * ((B - 1) * Real.log B) := by
      nlinarith
    have h2 : (a + b + C₀ / 2) * B ≤ oaiCstar / 4 * (B * Real.log B) := by
      rw [← hKe]; nlinarith
    have h3 : a * Real.log B + b + C₀ / 2 * B ≤ (a + b + C₀ / 2) * B := by
      nlinarith
    have h4 : (1 + oaiCW / 2) * mertensBound B ≤ (1 + oaiCW / 2) * (6 * Real.log B + 4) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    simp only [Φ, a, b] at *
    nlinarith
  calc Real.exp (mertensBound B) * Real.exp (oaiCW * mertensBound B / 2) *
        Real.sqrt (oaiD0 h C₀ B * Real.exp (-(oaiCstar * ⌊B⌋₊ * Real.log B)))
      ≤ Real.exp (mertensBound B) * Real.exp (oaiCW * mertensBound B / 2) * Real.exp (Φ / 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Real.exp (mertensBound B + oaiCW * mertensBound B / 2 + Φ / 2) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-Real.log 3 - 2 * Real.log B) := Real.exp_le_exp.2 hexp
    _ = 1 / (3 * B ^ 2) := exp_tiny hB0

/-- The `Y^c` term: for large `B`, `2 e^{β} e^{c_W β/2} e^{−B^{1−ε}/4} ≤ 1/(3B²)`. -/
theorem numerics_yc : ∀ᶠ B : ℝ in atTop,
    Real.exp (mertensBound B) * Real.exp (oaiCW * mertensBound B / 2) * 2 *
      Real.exp (-(B ^ (1 - oaiEps)) / 4) ≤ 1 / (3 * B ^ 2) := by
  set r : ℝ := (1 - oaiEps) / 2
  have hr : 0 < r := by simp only [r]; unfold oaiEps; norm_num
  set a : ℝ := 3 * oaiCW + 8
  set b : ℝ := 4 + 2 * oaiCW + Real.log 2 + Real.log 3
  have hcW := oaiCW_nonneg
  have ha : 0 ≤ a := by simp only [a]; positivity
  have hb : 0 ≤ b := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    simp only [b]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hr).eventually_ge_atTop (4 * (a / r + b) + 1)] with B hB hu
  have hB0 : 0 < B := by linarith
  have hl0 : 0 ≤ Real.log B := Real.log_nonneg hB
  set u := B ^ r
  have hu2 : B ^ (1 - oaiEps) = u * u := by
    simp only [u]; rw [← Real.rpow_add hB0]; congr 1; simp only [r]; ring
  have hlog : Real.log B ≤ u / r := Real.log_le_rpow_div hB0.le hr
  have hβ := mertensBound_le hB
  have hexp : mertensBound B + oaiCW * mertensBound B / 2 + Real.log 2 -
      B ^ (1 - oaiEps) / 4 ≤ -Real.log 3 - 2 * Real.log B := by
    rw [hu2]
    have h4 : (1 + oaiCW / 2) * mertensBound B ≤ (1 + oaiCW / 2) * (6 * Real.log B + 4) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    have h5 : a * Real.log B ≤ a * (u / r) := mul_le_mul_of_nonneg_left hlog ha
    have hu0 : 0 ≤ a / r + b := by positivity
    have h6 : 4 * (a / r + b) * u ≤ u * u := by nlinarith
    have h7 : a * (u / r) = a / r * u := by ring
    simp only [a, b] at *
    nlinarith
  set X := B ^ (1 - oaiEps) with hX
  calc Real.exp (mertensBound B) * Real.exp (oaiCW * mertensBound B / 2) * 2 *
        Real.exp (-X / 4)
      = Real.exp (mertensBound B + oaiCW * mertensBound B / 2 + Real.log 2 - X / 4) := by
        rw [show mertensBound B + oaiCW * mertensBound B / 2 + Real.log 2 - X / 4 =
          mertensBound B + oaiCW * mertensBound B / 2 + Real.log 2 + -X / 4 by ring,
          Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (-Real.log 3 - 2 * Real.log B) := Real.exp_le_exp.2 hexp
    _ = 1 / (3 * B ^ 2) := exp_tiny hB0

/-- The bracket of (17.5) is at most `2 L₀ ρ` once the three error terms are at most `1/(3B²)`
each ("all three are `≤ L₀ B^{−2}` for large `B`"). -/
theorem bracket_le {B : ℝ} (hB : 1 ≤ B) (m : ℕ) {E₀ s2 xexc xyc L₀ Lr D0r : ℝ}
    (hE₀ : 0 ≤ E₀) (hE : E₀ ≤ Real.exp (mertensBound B))
    (hs0 : 0 ≤ s2) (hs : s2 ≤ Real.exp (oaiCW * mertensBound B / 2))
    (hx : xexc ≤ D0r * Real.exp (-(oaiCstar * m * Real.log B)))
    (hy : Real.sqrt xyc ≤ Real.exp (-(B ^ (1 - oaiEps)) / 4))
    (hL₀ : 1 ≤ L₀) (hD0 : 0 < D0r) (hLr : 0 ≤ Lr)
    (N1 : Real.exp (mertensBound B) * Real.exp (oaiCW * mertensBound B / 2) *
      Real.sqrt (D0r * Real.exp (-(oaiCstar * m * Real.log B))) ≤ 1 / (3 * B ^ 2))
    (N2 : Real.exp (mertensBound B) * Real.exp (oaiCW * mertensBound B / 2) * 2 *
      Real.exp (-(B ^ (1 - oaiEps)) / 4) ≤ 1 / (3 * B ^ 2))
    (N3 : Real.exp (mertensBound B) * Lr ≤ 1 / (3 * B ^ 2) * D0r) :
    B ^ (-1 - oaiCstar / 2) * L₀ +
        E₀ * (s2 * Real.sqrt xexc + 2 * (s2 * Real.sqrt xyc) + Lr / D0r * L₀) ≤
      2 * L₀ * B ^ (-1 - oaiCstar / 2) := by
  set eβ := Real.exp (mertensBound B)
  set ec := Real.exp (oaiCW * mertensBound B / 2)
  set t := 1 / (3 * B ^ 2)
  set ρ := B ^ (-1 - oaiCstar / 2)
  have heβ : 0 ≤ eβ := (Real.exp_pos _).le
  have hec : 0 ≤ ec := (Real.exp_pos _).le
  have ht : 0 ≤ t := by positivity
  have hρt : 3 * t ≤ ρ := by
    have := inv_sq_le_rho hB
    have e : 3 * t = 1 / B ^ 2 := by simp only [t]; field_simp
    rw [e]; exact this
  have T1 : E₀ * (s2 * Real.sqrt xexc) ≤ t := by
    refine le_trans ?_ N1
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul hE hs hs0 heβ) (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _)
      (mul_nonneg heβ hec)
  have T2 : E₀ * (2 * (s2 * Real.sqrt xyc)) ≤ t := by
    refine le_trans ?_ N2
    have h1 : E₀ * s2 ≤ eβ * ec := mul_le_mul hE hs hs0 heβ
    calc E₀ * (2 * (s2 * Real.sqrt xyc)) = (E₀ * s2) * 2 * Real.sqrt xyc := by ring
      _ ≤ (eβ * ec) * 2 * Real.exp (-(B ^ (1 - oaiEps)) / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num)) hy (Real.sqrt_nonneg _)
            (by positivity)
  have T3 : E₀ * (Lr / D0r * L₀) ≤ t * L₀ := by
    have h1 : eβ * Lr / D0r ≤ t := by rw [div_le_iff₀ hD0]; exact N3
    calc E₀ * (Lr / D0r * L₀) ≤ eβ * (Lr / D0r * L₀) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = eβ * Lr / D0r * L₀ := by ring
      _ ≤ t * L₀ := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hsum : E₀ * (s2 * Real.sqrt xexc + 2 * (s2 * Real.sqrt xyc) + Lr / D0r * L₀) ≤
      3 * t * L₀ := by
    rw [mul_add, mul_add]
    nlinarith
  nlinarith

end

end GelfondSarnak.Morphic
