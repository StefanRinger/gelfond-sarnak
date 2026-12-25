import GelfondSarnak.PisotNumeration.CXFnwSepOpp
import GelfondSarnak.PisotNumeration.CNegURootII

/-!
# The negative target of the root test

Paper, proof of Lemma `c:negative-window`, first paragraph and "Arithmetic root and slope
tests": the root test with the physical target lift `α_* = β^{-R_{*,-}} ω` at the negative
target level `R_{*,-}` (of depth `j_* = |K_-| − ⌊W/2⌋`, `cxfnwStar`).

* `cxfnb_scale`: `log N/(10ν) ≤ j_* log β ≤ log N (1/(5ν) + ε)`.
* `cxfnb_target_lower` (from `c:negative-frequency`, i.e. `CNegativeFrequency` at `β`, with
  `δ_f = ν log β/100`): there is `υ₀ > 0` with
  `N^{-.22} ≤ |∑_{σ ≠ 1} ξ(ℓ)^σ β_σ^{j_*}|` for `0 < |ℓ| ≤ N^{υ₀}`. This is the paper's
  "decrease the arithmetic `υ` until `υ < η_f/(100ν log β)`".
* `cxfnb_target_upper`: `|∑_{σ ≠ 1} ξ(ℓ)^σ β_σ^{j_*}| ≤ N^{-.18}` for `|ℓ| ≤ N^{1/100}`.
* `cxfnb_cupRow_negPt`: at integer arguments the physical lift is the stable one up to an
  integral lattice vector: `ℓ · (λ p_{-j}(1)) = λ (φ_j(ℓ) − n)` with `n ∈ ℤ`.
* `cxfnb_circle_ge`: multiplying a near-integer relation by the denominator `B_p` of the
  leading coefficient removes the integral part ("multiply … before replacing a negative-height
  lift by its stable representative; the added coefficient is integral").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `|K_-| log β ≤ log N/(5ν) + log Q` (`W ≥ 1`, `N ≥ 1`). -/
theorem cxfnb_K_upper (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε N : ℝ}
    (hW1 : 1 ≤ csampW β ε N) (hN1 : 1 ≤ N) :
    (cxfnwK β ε N : ℝ) * Real.log β ≤
      Real.log N / (5 * csampNu β) + Real.log (csampQ β ε N) := by
  have hβ1 := hP.2.1
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  set W := csampW β ε N with hWdef
  set Q := csampQ β ε N with hQdef
  have hQW : Real.log Q = W * Real.log β := by rw [hQdef, csampQ, Real.log_pow]
  have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hlQ : 0 < Real.log Q := by rw [hQW]; positivity
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogbQ : Real.logb Q N = Real.log N / Real.log Q := rfl
  have hx0 : 0 ≤ Real.logb Q N / (5 * csampNu β) := by rw [hlogbQ]; positivity
  have hmc : (cxfnwM β ε N : ℝ) < Real.logb Q N / (5 * csampNu β) + 1 :=
    Nat.ceil_lt_add_one hx0
  have hK : (cxfnwK β ε N : ℝ) = W * cxfnwM β ε N := by unfold cxfnwK; push_cast; ring
  rw [hK]
  have h1 : (W : ℝ) * Real.log β * (Real.logb Q N / (5 * csampNu β)) =
      Real.log N / (5 * csampNu β) := by
    rw [hlogbQ, ← hQW]; field_simp
  have h2 := mul_le_mul_of_nonneg_left hmc.le (by positivity : (0 : ℝ) ≤ W * Real.log β)
  rw [hQW]
  nlinarith

/-- The scale facts at the negative target depth `j_*`. -/
theorem cxfnb_scale (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (T : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → T ≤ Real.log N ∧ 1 ≤ N ∧ 1 ≤ csampW β ε N ∧
      Real.log N / (10 * csampNu β) ≤ (cxfnwStar β ε N : ℝ) * Real.log β ∧
      (cxfnwStar β ε N : ℝ) * Real.log β ≤ Real.log N * (1 / (5 * csampNu β) + ε) ∧
      Real.log N * (1 / (5 * csampNu β) - ε / 2) ≤ (cxfnwStar β ε N : ℝ) * Real.log β := by
  obtain ⟨N₀, h⟩ := cxfnw_scale hP hd hε (max T 0)
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hlb : 0 < Real.log β := Real.log_pos hP.2.1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨hT, hW1, hlQ, hQ1, -, -, hSl⟩ := h N (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hKu := cxfnb_K_upper hP hd hW1 hN1
  have hSK : (cxfnwStar β ε N : ℝ) ≤ cxfnwK β ε N := by
    unfold cxfnwStar; exact_mod_cast Nat.sub_le _ _
  have hSK' := mul_le_mul_of_nonneg_right hSK hlb.le
  have e5 : Real.log N / (5 * csampNu β) = Real.log N * (1 / (5 * csampNu β)) := by ring
  have hlow : Real.log N * (1 / (5 * csampNu β) - ε / 2) ≤ (cxfnwStar β ε N : ℝ) * Real.log β := by
    have : Real.log N * (ε / 2) ≥ Real.log (csampQ β ε N) / 2 := by nlinarith
    nlinarith
  refine ⟨le_trans (le_max_left _ _) hT, hN1, hW1, ?_, ?_, hlow⟩
  · have h10 : 1 / (10 * csampNu β) ≤ 1 / (5 * csampNu β) - ε / 2 := by
      have e : 1 / (5 * csampNu β) - 1 / (10 * csampNu β) = 1 / (10 * csampNu β) := by
        field_simp; ring
      have h1 : 1 / 10 ≤ 1 / (10 * csampNu β) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have := mul_le_mul_of_nonneg_left h10 hlN
    rw [div_eq_mul_one_div]
    linarith
  · nlinarith

/-- `ρ^j = exp(−ν log β · j)`. -/
theorem cxfnb_rho_pow_exp (hP : IsPisot β) (hd : 2 ≤ dimP β) (j : ℕ) :
    csampRho β ^ j = Real.exp (-(csampNu β * Real.log β * j)) := by
  have hβ : 0 < β := by linarith [hP.2.1]
  rw [csep_rho_pow hP hd, Real.rpow_def_of_pos hβ]
  ring_nf

variable (β) in
/-- The negative frequency hypothesis `c:negative-frequency` at `β`. -/
def CXFnbFreq : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
    ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Real.exp (η * j) →
      csampRho β ^ j * Real.exp (-(δ * j)) ≤ ‖cnegFreq β k j‖

/-- Paper: c:negative-window, first paragraph: the lower bound of the negative target term
from `c:negative-frequency`. There is `υ₀ > 0` (depending on `β` only) such that for
`0 < ε ≤ 1/100` and large `N`, `N^{-.22} ≤ |φ_{j_*}(ℓ)|` for `0 < |ℓ| ≤ N^{υ₀}`. -/
theorem cxfnb_target_lower (hP : IsPisot β) (hd : 2 ≤ dimP β) (hF : CXFnbFreq β) :
    ∃ υ₀ : ℝ, 0 < υ₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ N ^ υ₀ →
        N ^ (-(22 / 100 : ℝ)) ≤ |(cnegFreq β ℓ (cxfnwStar β ε N)).re| := by
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hlb : 0 < Real.log β := Real.log_pos hP.2.1
  set ν := csampNu β with hνdef
  obtain ⟨η, hη, j₀, hfreq⟩ := hF (ν * Real.log β / 100) (by positivity)
  refine ⟨η / (10 * ν * Real.log β), by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨N₀, h⟩ := cxfnb_scale hP hd hε hε1 (10 * ν * Real.log β * j₀)
  refine ⟨N₀, fun N hN ℓ hℓ hℓN => ?_⟩
  obtain ⟨hT, hN1, -, hSlo, hSup, -⟩ := h N hN
  set j := cxfnwStar β ε N with hj
  have hN0 : 0 < N := by linarith
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hjr : Real.log N / (10 * ν * Real.log β) ≤ (j : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have e : Real.log N / (10 * ν) = Real.log N / (10 * ν * Real.log β) * Real.log β := by
      field_simp
    have := hSlo
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hjj : j₀ ≤ j := by
    have h1 : (j₀ : ℝ) ≤ Real.log N / (10 * ν * Real.log β) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast h1.trans hjr
  have hℓe : (‖ℓ‖ : ℝ) ≤ Real.exp (η * j) := by
    refine hℓN.trans ?_
    rw [Real.rpow_def_of_pos hN0]
    refine Real.exp_le_exp.2 ?_
    have : Real.log N * (η / (10 * ν * Real.log β)) =
        η * (Real.log N / (10 * ν * Real.log β)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hjr hη.le
  have h1 := hfreq j hjj ℓ hℓ hℓe
  rw [cnegS_freq_eq_re, Complex.norm_real, Real.norm_eq_abs] at h1
  refine le_trans ?_ h1
  rw [cxfnb_rho_pow_exp hP hd, ← Real.exp_add, Real.rpow_def_of_pos hN0]
  refine Real.exp_le_exp.2 ?_
  have hS : (j : ℝ) * Real.log β ≤ Real.log N * (1 / 5 + 1 / 100) / ν := by
    rw [← hνdef] at hSup
    refine hSup.trans ?_
    rw [le_div_iff₀ hν]
    have e : Real.log N * (1 / (5 * ν) + ε) * ν = Real.log N * (1 / 5 + ε * ν) := by
      field_simp
    rw [e]
    have : ε * ν ≤ 1 / 100 := by nlinarith
    nlinarith
  have e : -(ν * Real.log β * j) + -(ν * Real.log β / 100 * j) =
      -(101 / 100) * ν * ((j : ℝ) * Real.log β) := by ring
  rw [e]
  have h2 : ν * ((j : ℝ) * Real.log β) ≤ Real.log N * (1 / 5 + 1 / 100) := by
    have := mul_le_mul_of_nonneg_left hS hν.le
    rwa [mul_div_cancel₀ _ hν.ne'] at this
  nlinarith

/-- Paper: c:negative-window: the upper bound `|φ_{j_*}(ℓ)| ≤ N^{-.18}` for
`|ℓ| ≤ N^{1/100}`. -/
theorem cxfnb_target_upper (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ ℓ : Fin (dimP β) → ℤ, (‖ℓ‖ : ℝ) ≤ N ^ (1 / 100 : ℝ) →
      |(cnegFreq β ℓ (cxfnwStar β ε N)).re| ≤ N ^ (-(18 / 100 : ℝ)) := by
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hlb : 0 < Real.log β := Real.log_pos hP.2.1
  have hM := cnegS_dualM_nonneg (β := β)
  obtain ⟨N₁, h⟩ := cxfnb_scale hP hd hε hε1 0
  have ev := (eventually_ge_atTop N₁).and
    (csamp_ev_mul_le (cnegSDualM β) (p := 1 / 100 + -(1 / 5 - 1 / 200 : ℝ))
      (q := -(18 / 100)) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN ℓ hℓ => ?_⟩
  obtain ⟨hNN, e1⟩ := hN₀ N hN
  obtain ⟨-, hN1, -, -, -, hSlo⟩ := h N hNN
  have hN0 : 0 < N := by linarith
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h1 : |(cnegFreq β ℓ (cxfnwStar β ε N)).re| ≤ ‖cnegFreq β ℓ (cxfnwStar β ε N)‖ :=
    Complex.abs_re_le_norm _
  have h2 := cnegS_freq_upper hP hd ℓ (cxfnwStar β ε N)
  have hρ : csampRho β ^ cxfnwStar β ε N ≤ N ^ (-(1 / 5 - 1 / 200 : ℝ)) := by
    rw [cxfnb_rho_pow_exp hP hd, Real.rpow_def_of_pos hN0]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_left hSlo hν.le
    have e : csampNu β * (Real.log N * (1 / (5 * csampNu β) - ε / 2)) =
        Real.log N * (1 / 5) - csampNu β * ε * Real.log N / 2 := by field_simp
    rw [e] at h3
    have h4 : csampNu β * ε * Real.log N / 2 ≤ Real.log N / 200 := by
      have : csampNu β * ε ≤ 1 / 100 := by nlinarith
      nlinarith
    nlinarith
  calc |(cnegFreq β ℓ (cxfnwStar β ε N)).re|
      ≤ ‖ℓ‖ * cnegSDualM β * csampRho β ^ cxfnwStar β ε N := h1.trans h2
    _ ≤ N ^ (1 / 100 : ℝ) * cnegSDualM β * N ^ (-(1 / 5 - 1 / 200 : ℝ)) := by
        have : 0 ≤ csampRho β ^ cxfnwStar β ε N :=
          pow_nonneg (csep_rho_pos hP hd).le _
        gcongr
    _ = cnegSDualM β * N ^ (1 / 100 + -(1 / 5 - 1 / 200 : ℝ)) := by
        rw [Real.rpow_add hN0]; ring
    _ ≤ N ^ (-(18 / 100 : ℝ)) := e1

/-- At an integer argument the physical lift `λ p_{-j}(1)` of the negative target is the stable
one up to an integral vector: `ℓ · (λ p_{-j}(1)) = λ (φ_j(ℓ) − (ℓ A^j)_0)`. -/
theorem cxfnb_cupRow_negPt (lam : ℝ) (j : ℕ) (ℓ : Fin (dimP β) → ℤ) :
    cupRow ℓ (fun m => lam * cnegPt β j 1 m) =
      lam * ((cnegFreq β ℓ j).re - ((ℓ ᵥ* (calgA β ^ j)) (calgIdx0 β) : ℝ)) := by
  have h := cnegS_dot_negPt ℓ j (1 : ℝ)
  simp only [one_mul] at h
  have hc : cupRow ℓ (fun m => lam * cnegPt β j 1 m) = lam * dotR ℓ (cnegPt β j 1) := by
    unfold cupRow dotR; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_; ring
  rw [hc, h]

/-- The upper term at a positive label. -/
theorem cxfnb_cupRow_pos (lam : ℝ) (b : ℕ) (k : Fin (dimP β) → ℤ) :
    cupRow k (fun m => lam * csampPt β ((1 : Fld β) : ℝ) b 1 m) =
      lam * (-(1 / β ^ b) * xiF β k) := by
  rw [csmp3_cupRow_pt]; simp only [Subalgebra.coe_one, div_one]; ring

/-- The upper term at a negative label. -/
theorem cxfnb_cupRow_neg (lam : ℝ) (j : ℕ) (k : Fin (dimP β) → ℤ) :
    cupRow k (fun m => lam * cnegUpV β j m) = lam * (cnegFreq β k j).re := by
  rw [← cnegS_cupRow_upV]
  unfold cupRow; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_; ring

/-- Clearing the denominator `B_p`: for integers `a₁, a₂, n`,
`‖a₂ φ + a₁ U‖ / B_p ≤ ‖(a₁/B_p) U + (a₂/B_p)(φ − n)‖`. -/
theorem cxfnb_circle_ge {Bp : ℕ} (hBp : 0 < Bp) (a₁ a₂ n : ℤ) (U φ : ℝ) :
    circleNorm ((a₂ : ℝ) * φ + (a₁ : ℝ) * U) / Bp ≤
      circleNorm ((a₁ : ℝ) / Bp * U + (a₂ : ℝ) / Bp * (φ - n)) := by
  have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  set E := (a₁ : ℝ) / Bp * U + (a₂ : ℝ) / Bp * (φ - n) with hE
  have h1 := circleNorm_nat_mul_le Bp E
  have h2 : (Bp : ℝ) * E = ((a₂ : ℝ) * φ + (a₁ : ℝ) * U) - ((a₂ * n : ℤ) : ℝ) := by
    rw [hE]; push_cast; field_simp; ring
  rw [h2, circleNorm_sub_int] at h1
  rw [div_le_iff₀ hB0]; linarith

end GelfondSarnak.PisotNumeration
