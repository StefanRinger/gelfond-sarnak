import GelfondSarnak.Baker.AnalyticBudget
import LambertDigits.Transcendence.LinearForms.Hermite

/-!
# The analytic half-lattice step for three logarithms

Paper: `cllt:sparse` (Baker core). Proof of the statement
`tripleAnalyticHalfLatticeStep` of `GelfondSarnak/Baker/Plan.lean`: CW 1977, §4, Lemma 9 and
Step 2 (pp. 187–190), extrapolation with CW Lemma 2 (`hermite_odd_grid_bound` of `LambertDigits`).

Structure as in `AnalyticHalfLatticeStep.lean` of `LambertDigits`:

1. comparison of the true and the approximating jets on `|z| ≤ 6·2^J S`:
   `≤ exp(C₀X)·12ν⁸ℓW·exp(−Y) ≤ exp(−Y/2)` (`Y = ν¹¹HℓW`);
2. outer growth `≤ exp(C₀X)` (`X = ν⁹HℓW`);
3. normalized derivatives at the odd integers: the true jets vanish there, so the approximating
   ones are `≤ exp(−Y/2)`; with the weight `(1 + log u + log v)^m ≤ exp((log u + log v) X)` the
   Taylor coefficients are `≤ exp(−Y/3)`;
4. Hermite on the odd grid with `n = (ρ/2)⌊T/2^{J+1}⌋`, `Z/12 ≤ n ≤ Z/2`, `Z = ν¹⁰HℓW`;
5. `cw_interpolation_numeric` of `LambertDigits`.

The threshold `N₀` depends only on `a_c`, the degree `d` and `log u`, `log v`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms
open Height

/-- Threshold for `ν`. -/
def tripleAnalyticThreshold (C lu lv : ℝ) : ℕ :=
  100 + ⌈144 * max C 0 + 2 * max (C + 4) 0 + 6 * (|lu| + |lv|)⌉₊

/-- Margins of the analytic step. -/
structure TripleAnalyticMargins (C lu lv : ℝ) (ν : ℕ) : Prop where
  nu_hundred : (100 : ℝ) ≤ ν
  outer_vs_Z : 144 * C ≤ ν
  comparison : 2 * (C + 4) ≤ (ν : ℝ) ^ 2
  taylor : 6 * (|lu| + |lv|) ≤ (ν : ℝ) ^ 2

theorem triple_analytic_threshold_margins (C lu lv : ℝ) (ν : ℕ)
    (hν : tripleAnalyticThreshold C lu lv ≤ ν) : TripleAnalyticMargins C lu lv ν := by
  have hν100 : 100 ≤ ν := by unfold tripleAnalyticThreshold at hν; omega
  have hνr : (100 : ℝ) ≤ ν := by exact_mod_cast hν100
  have hceil := Nat.le_ceil (144 * max C 0 + 2 * max (C + 4) 0 + 6 * (|lu| + |lv|))
  have hceilν : ⌈144 * max C 0 + 2 * max (C + 4) 0 + 6 * (|lu| + |lv|)⌉₊ ≤ ν := by
    unfold tripleAnalyticThreshold at hν; omega
  have hsum : 144 * max C 0 + 2 * max (C + 4) 0 + 6 * (|lu| + |lv|) ≤ (ν : ℝ) :=
    hceil.trans (by exact_mod_cast hceilν)
  have h1 := le_max_left C 0
  have h2 := le_max_right C 0
  have h3 := le_max_left (C + 4) 0
  have h4 := le_max_right (C + 4) 0
  have h5 := abs_nonneg lu
  have h6 := abs_nonneg lv
  have hsq : (ν : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
  refine ⟨hνr, by linarith, by nlinarith, by nlinarith⟩

/-- All hypotheses of the analytic step at one stage `J`, for `P = tripleParameters d ν H ℓ W`. -/
structure TripleAnalyticSetting (b : BakerPair) (a_c : ℝ) (ν : ℕ) (w : b.K) (B H ℓ W : ℕ)
    (b₁ b₂ : ℤ) (N J : ℕ) (c : TripleCoefficients (tripleParameters b.degree ν H ℓ W)) :
    Prop where
  margin : TripleAnalyticMargins (tripleOuterConstant b a_c) (Real.log (b.u : ℝ))
    (Real.log (b.v : ℝ)) ν
  range : TripleRange b ν w B H ℓ W
  coef : TripleCoeffRange B b₁ b₂ N
  stage : J < (tripleParameters b.degree ν H ℓ W).last
  support : tripleSupport (tripleParameters b.degree ν H ℓ W) J c
  bound : tripleCoefficientBound (tripleParameters b.degree ν H ℓ W) c
    (Real.exp (a_c * tripleScale ν 9 H ℓ W))
  small : |tripleLinearForm b w b₁ b₂ N| ≤ Real.exp (-tripleScale ν 11 H ℓ W)

theorem tripleScale_ten_eq (ν H ℓ W : ℕ) :
    tripleScale ν 10 H ℓ W = (ν : ℝ) * tripleScale ν 9 H ℓ W := by
  unfold tripleScale; ring

theorem tripleScale_eleven_eq (ν H ℓ W : ℕ) :
    tripleScale ν 11 H ℓ W = (ν : ℝ) ^ 2 * tripleScale ν 9 H ℓ W := by
  unfold tripleScale; ring

namespace TripleAnalyticSetting

variable {b : BakerPair} {a_c : ℝ} {ν : ℕ} {w : b.K} {B H ℓ W : ℕ} {b₁ b₂ : ℤ} {N J : ℕ}
  {c : TripleCoefficients (tripleParameters b.degree ν H ℓ W)}
  (hS : TripleAnalyticSetting b a_c ν w B H ℓ W b₁ b₂ N J c)
include hS

theorem nu_hundred : 100 ≤ ν := by exact_mod_cast hS.margin.nu_hundred

theorem scaleHyp : TripleScaleHyp ν H ℓ W (B : ℝ) :=
  TripleScaleHyp.of_range b ν w B H ℓ W (by have := hS.nu_hundred; omega) hS.range

theorem logw_le : |Real.log (w : ℝ)| ≤ (H : ℝ) :=
  (abs_log_le_logHeight₁ b.K w hS.range.w_pos).trans hS.range.height_le

theorem small_one : |tripleLinearForm b w b₁ b₂ N| ≤ 1 := hS.small.trans (by
  rw [Real.exp_le_one_iff]; linarith [hS.scaleHyp.one_le_scale, tripleScale_eleven_eq ν H ℓ W,
    show (0 : ℝ) ≤ (ν : ℝ) ^ 2 * tripleScale ν 9 H ℓ W by
      have := hS.scaleHyp.one_le_scale; positivity])

theorem b₁_le : |(b₁ : ℝ)| ≤ B := by
  have := hS.coef.b₁_le; rw [← Int.cast_abs]; exact_mod_cast this

theorem b₂_le : |(b₂ : ℝ)| ≤ B := by
  have := hS.coef.b₂_le; rw [← Int.cast_abs]; exact_mod_cast this

theorem L₁_pos : 1 ≤ (tripleParameters b.degree ν H ℓ W).L₁ := by
  simp only [tripleParameters]
  have := hS.range.ell_one
  have := hS.range.H_two
  have := hS.nu_hundred
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- Comparison of the true and the approximating jets on the outer disk. -/
theorem compare (R K₁ K₂ : ℕ) (hR : R ≤ (tripleParameters b.degree ν H ℓ W).T)
    (hK : K₁ + K₂ ≤ (tripleParameters b.degree ν H ℓ W).T) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * ((tripleParameters b.degree ν H ℓ W).S : ℝ)) :
    ‖tripleComplexJet b w (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J R K₁ K₂ c z -
      tripleAnalyticJet b (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J R K₁ K₂ c z‖ ≤
      Real.exp (-tripleScale ν 11 H ℓ W / 2) := by
  have hh := hS.scaleHyp
  set X := tripleScale ν 9 H ℓ W with hXdef
  set Y := tripleScale ν 11 H ℓ W with hYdef
  have hX1 : 1 ≤ X := hh.one_le_scale
  have hYX : Y = (ν : ℝ) ^ 2 * X := tripleScale_eleven_eq ν H ℓ W
  have hνr : (100 : ℝ) ≤ ν := hS.margin.nu_hundred
  have hYge : 2 * X ≤ Y := by
    rw [hYX]
    have h2 : (2 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have hL3S : 6 * ((tripleParameters b.degree ν H ℓ W).L₃ : ℝ) *
      ((tripleParameters b.degree ν H ℓ W).S : ℝ) ≤ 2 * X := by
    simpa only [tripleParameters] using hh.L3S_le
  have hsmall : 6 * ((tripleParameters b.degree ν H ℓ W).L₃ : ℝ) *
      ((tripleParameters b.degree ν H ℓ W).S : ℝ) * Real.exp (-Y) ≤ 1 := by
    calc
      _ ≤ 2 * X * Real.exp (-Y) := mul_le_mul_of_nonneg_right hL3S (Real.exp_pos _).le
      _ ≤ Real.exp (2 * X) * Real.exp (-Y) := by
        gcongr; linarith [Real.add_one_le_exp (2 * X)]
      _ = Real.exp (2 * X - Y) := by rw [← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hraw := tripleComplexJet_sub_analytic_norm_le_raw b w _ b₁ b₂ N J R K₁ K₂ c B (H : ℝ)
    (Real.exp (a_c * X)) (Real.exp (-Y)) hS.coef.N_pos hh.B_one hS.b₁_le hS.b₂_le hS.L₁_pos hR hK
    (Real.exp_pos _).le (Real.exp_pos _).le hS.bound hS.support hS.logw_le hS.small_one hS.small
    hsmall z hz
  have houter := triple_outer_raw_le_exp b ν H ℓ W B a_c hh
  apply hraw.trans
  set C₀ := tripleOuterConstant b a_c
  calc
    _ ≤ Real.exp (C₀ * X) * (2 * (2 * X * Real.exp (-Y))) := by
      apply mul_le_mul houter _ (by positivity) (Real.exp_pos _).le
      gcongr
    _ = 4 * X * (Real.exp (C₀ * X) * Real.exp (-Y)) := by ring
    _ ≤ Real.exp (4 * X) * (Real.exp (C₀ * X) * Real.exp (-Y)) := by
      gcongr; linarith [Real.add_one_le_exp (4 * X)]
    _ = Real.exp ((C₀ + 4) * X - Y) := by
      rw [← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg]; congr 1; ring
    _ ≤ Real.exp (-Y / 2) := by
      apply Real.exp_le_exp.mpr
      have hc := hS.margin.comparison
      rw [hYX]
      nlinarith

/-- Outer growth of the approximating jet. -/
theorem outer (r k₁ k₂ : ℕ) (hr : r ≤ (tripleParameters b.degree ν H ℓ W).T)
    (hk : k₁ + k₂ ≤ (tripleParameters b.degree ν H ℓ W).T) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * ((tripleParameters b.degree ν H ℓ W).S : ℝ)) :
    ‖tripleAnalyticJet b (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J r k₁ k₂ c z‖ ≤
      Real.exp (tripleOuterConstant b a_c * tripleScale ν 9 H ℓ W) :=
  (tripleAnalyticJet_norm_le_raw b w _ b₁ b₂ N J r k₁ k₂ c B (H : ℝ)
    (Real.exp (a_c * tripleScale ν 9 H ℓ W)) hS.coef.N_pos hS.scaleHyp.B_one hS.b₁_le hS.b₂_le
    hS.L₁_pos hr hk (Real.exp_pos _).le hS.bound hS.support hS.logw_le hS.small_one z hz).trans
    (triple_outer_raw_le_exp b ν H ℓ W B a_c hS.scaleHyp)

/-- Normalized Taylor coefficients at the odd integers of stage `J`. -/
theorem taylor (hzero : tripleIntegerJets b w (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J c)
    (r k₁ k₂ m t : ℕ) (hrk : (r + k₁ + k₂) * 2 ^ (J + 1) < (tripleParameters b.degree ν H ℓ W).T)
    (hm : m < (tripleParameters b.degree ν H ℓ W).T / 2 ^ (J + 1))
    (ht : t < 2 ^ J * (tripleParameters b.degree ν H ℓ W).S) (htodd : Odd t) :
    ‖(m.factorial : ℂ)⁻¹ *
      iteratedDeriv m (tripleAnalyticJet b (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J r k₁ k₂ c)
        (t : ℂ)‖ ≤ Real.exp (-tripleScale ν 11 H ℓ W / 3) := by
  have hh := hS.scaleHyp
  set X := tripleScale ν 9 H ℓ W with hXdef
  set Y := tripleScale ν 11 H ℓ W with hYdef
  set lu := Real.log (b.u : ℝ)
  set lv := Real.log (b.v : ℝ)
  have hX1 : 1 ≤ X := hh.one_le_scale
  have hYX : Y = (ν : ℝ) ^ 2 * X := tripleScale_eleven_eq ν H ℓ W
  have htnorm : ‖(t : ℂ)‖ ≤ 6 * (2 : ℝ) ^ J * ((tripleParameters b.degree ν H ℓ W).S : ℝ) := by
    rw [Complex.norm_natCast]
    have htR : (t : ℝ) < (2 : ℝ) ^ J * ((tripleParameters b.degree ν H ℓ W).S : ℝ) := by
      exact_mod_cast ht
    have : (0 : ℝ) ≤ (2 : ℝ) ^ J * ((tripleParameters b.degree ν H ℓ W).S : ℝ) := by positivity
    linarith
  have hsmall : ∀ a e₁ e₂ : ℕ, a + e₁ + e₂ = m →
      ‖tripleAnalyticJet b (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J (r + a) (k₁ + e₁)
        (k₂ + e₂) c (t : ℂ)‖ ≤ Real.exp (-Y / 2) := by
    intro a e₁ e₂ hae
    have hord := triple_interpolation_jet_order hrk hm hae
    have hzero' := hzero (r + a) (k₁ + e₁) (k₂ + e₂) t hord ht htodd
    have hcz : tripleComplexJet b w (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J (r + a)
        (k₁ + e₁) (k₂ + e₂) c (t : ℂ) = 0 := by
      have h1 := tripleComplexJet_ofReal b w (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J
        (r + a) (k₁ + e₁) (k₂ + e₂) c (t : ℝ)
      rw [Complex.ofReal_natCast, hzero', Complex.ofReal_zero] at h1
      exact h1
    have hsum' : (r + a) + ((k₁ + e₁) + (k₂ + e₂)) ≤
        ((r + a) + (k₁ + e₁) + (k₂ + e₂)) * 2 ^ J := by
      rw [← add_assoc]; exact Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
    have hc := hS.compare (r + a) (k₁ + e₁) (k₂ + e₂) (by omega) (by omega) (t : ℂ) htnorm
    rwa [hcz, zero_sub, norm_neg] at hc
  have hd := tripleAnalyticJet_iteratedDeriv_norm_le b _ b₁ b₂ N J r k₁ k₂ m c (t : ℂ)
    (Real.exp (-Y / 2)) hsmall
  have hfact : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hmX : (m : ℝ) ≤ X := by
    have hmT : m ≤ (tripleParameters b.degree ν H ℓ W).T :=
      (Nat.le_of_lt hm).trans (Nat.div_le_self _ _)
    have hmTr : (m : ℝ) ≤ ((tripleParameters b.degree ν H ℓ W).T : ℝ) := by exact_mod_cast hmT
    have hTX : ((tripleParameters b.degree ν H ℓ W).T : ℝ) ≤ X := by
      have := hh.T_le_scale
      simpa only [tripleParameters, Nat.cast_mul, Nat.cast_pow] using this
    linarith
  have hlog0 : 0 ≤ |lu| + |lv| := by positivity
  have hweight : (1 + |lu| + |lv|) ^ m ≤ Real.exp ((|lu| + |lv|) * X) := by
    calc
      (1 + |lu| + |lv|) ^ m ≤ Real.exp (|lu| + |lv|) ^ m := by
        gcongr; linarith [Real.add_one_le_exp (|lu| + |lv|)]
      _ = Real.exp ((m : ℝ) * (|lu| + |lv|)) := (Real.exp_nat_mul _ m).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ 1 * ((1 + |lu| + |lv|) ^ m * Real.exp (-Y / 2)) :=
      mul_le_mul (inv_le_one_of_one_le₀ hfact) hd (norm_nonneg _) (by norm_num)
    _ ≤ Real.exp ((|lu| + |lv|) * X) * Real.exp (-Y / 2) := by
      rw [one_mul]; exact mul_le_mul_of_nonneg_right hweight (Real.exp_pos _).le
    _ = Real.exp ((|lu| + |lv|) * X - Y / 2) := by
      rw [← Real.exp_add, neg_div, ← sub_eq_add_neg]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have htay := hS.margin.taylor
      rw [hYX]
      nlinarith

end TripleAnalyticSetting

/-- Node count of the Hermite step: `Z/12 ≤ n ≤ Z/2` and admissibility. -/
theorem triple_interpolation_nodes (d ν H ℓ W J : ℕ) (hν : 2 ≤ ν) (hH : 1 ≤ H) (hℓ : 1 ≤ ℓ)
    (hW : 1 ≤ W) (hJ : J < (tripleParameters d ν H ℓ W).last) :
    2 ≤ 2 ^ J * (tripleParameters d ν H ℓ W).S ∧
      tripleScale ν 10 H ℓ W / 12 ≤
        (((2 ^ J * (tripleParameters d ν H ℓ W).S / 2) *
          ((tripleParameters d ν H ℓ W).T / 2 ^ (J + 1)) : ℕ) : ℝ) ∧
      (((2 ^ J * (tripleParameters d ν H ℓ W).S / 2) *
          ((tripleParameters d ν H ℓ W).T / 2 ^ (J + 1)) : ℕ) : ℝ) ≤
        tripleScale ν 10 H ℓ W / 2 := by
  let P := tripleParameters d ν H ℓ W
  have hTge : 2 ≤ P.T := by
    change 2 ≤ ν ^ 8 * H * ℓ
    have h1 : 2 ≤ ν ^ 8 := hν.trans (Nat.le_self_pow (by norm_num) ν)
    have h2 : 1 ≤ H * ℓ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ≤ ν ^ 8 * 1 := by omega
      _ ≤ ν ^ 8 * (H * ℓ) := Nat.mul_le_mul_left _ h2
      _ = ν ^ 8 * H * ℓ := by ring
  have hlast : 2 ^ P.last < P.T := by
    have hpow := Nat.pow_log_le_self 2 (show P.T - 1 ≠ 0 by omega)
    change 2 ^ Nat.log 2 (P.T - 1) < P.T
    omega
  have hJ' : J < P.last := hJ
  have hJ1 : 2 ^ (J + 1) < P.T :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hJ')).trans_lt hlast
  have hS : 2 ≤ P.S := by
    change 2 ≤ ν ^ 2 * W
    have : 4 ≤ ν ^ 2 := by nlinarith
    nlinarith
  have he : 1 ≤ (2 : ℕ) ^ J := Nat.one_le_two_pow
  have hρ : 2 ≤ 2 ^ J * P.S := hS.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hp : 2 ^ (J + 1) = 2 * 2 ^ J := by rw [pow_succ]; ring
  have hT' : 2 * 2 ^ J ≤ P.T := by rw [← hp]; omega
  obtain ⟨hnl, hnu⟩ := cw_odd_node_count_bounds P.S P.T (2 ^ J) hS he hT'
  rw [← hp] at hnl hnu
  have hST : ((P.S * P.T : ℕ) : ℝ) = tripleScale ν 10 H ℓ W := by
    simp only [P, tripleParameters, tripleScale]; push_cast; ring
  have hZ0 : 0 ≤ tripleScale ν 10 H ℓ W := by unfold tripleScale; positivity
  refine ⟨hρ, ?_, ?_⟩
  · have h := (show ((P.S * P.T : ℕ) : ℝ) ≤
      ((12 * ((2 ^ J * P.S / 2) * (P.T / 2 ^ (J + 1))) : ℕ) : ℝ) by exact_mod_cast hnl)
    rw [hST] at h; push_cast at h ⊢; linarith
  · have h := (show ((4 * ((2 ^ J * P.S / 2) * (P.T / 2 ^ (J + 1))) : ℕ) : ℝ) ≤
      ((P.S * P.T : ℕ) : ℝ) by exact_mod_cast hnu)
    rw [hST] at h; push_cast at h ⊢; linarith

/-- **Proof of `tripleAnalyticHalfLatticeStep`** (Paper: `cllt:sparse`, Baker core; CW 1977,
§4, Lemma 9 and Step 2), without any additional hypothesis. The bound `|log w| ≤ H` uses
`norm_embedding_le_mulHeight₁` -/
theorem tripleAnalyticHalfLatticeStep_holds : tripleAnalyticHalfLatticeStep := by
  intro b a_c _ha
  refine ⟨tripleAnalyticThreshold (tripleOuterConstant b a_c) (Real.log (b.u : ℝ))
    (Real.log (b.v : ℝ)), by unfold tripleAnalyticThreshold; omega, ?_⟩
  intro ν hν w B H ℓ W hrange b₁ b₂ N hcoef
  dsimp only
  intro J hJ c hsupport hcoeff hzero hΛ r k₁ k₂ s hrk hs _hodd
  have hS : TripleAnalyticSetting b a_c ν w B H ℓ W b₁ b₂ N J c :=
    ⟨triple_analytic_threshold_margins _ _ _ ν hν, hrange, hcoef, hJ, hsupport, hcoeff, hΛ⟩
  have hh := hS.scaleHyp
  have hν100 := hS.nu_hundred
  have hνr : (100 : ℝ) ≤ ν := hS.margin.nu_hundred
  have hX1 := hh.one_le_scale
  have hZX := tripleScale_ten_eq ν H ℓ W
  have hYX := tripleScale_eleven_eq ν H ℓ W
  have hsum : r + k₁ + k₂ ≤ (r + k₁ + k₂) * 2 ^ (J + 1) :=
    Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
  have hr : r ≤ (tripleParameters b.degree ν H ℓ W).T := by omega
  have hk : k₁ + k₂ ≤ (tripleParameters b.degree ν H ℓ W).T := by omega
  have hH1 : 1 ≤ H := by have := hrange.H_two; omega
  have hW1 : 1 ≤ W := by exact_mod_cast hh.W_one
  obtain ⟨hρ, hnlo, hnup⟩ := triple_interpolation_nodes b.degree ν H ℓ W J (by omega) hH1
    hrange.ell_one hW1 hJ
  let ρ : ℕ := 2 ^ J * (tripleParameters b.degree ν H ℓ W).S
  have hradius : 6 * (ρ : ℝ) = 6 * (2 : ℝ) ^ J * ((tripleParameters b.degree ν H ℓ W).S : ℝ) := by
    simp only [ρ]; push_cast; ring
  have houter : ∀ z : ℂ, ‖z‖ ≤ 6 * (ρ : ℝ) →
      ‖tripleAnalyticJet b (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J r k₁ k₂ c z‖ ≤
        Real.exp (tripleOuterConstant b a_c * tripleScale ν 9 H ℓ W) := by
    intro z hz
    rw [hradius] at hz
    exact hS.outer r k₁ k₂ hr hk z hz
  have hjet : ∀ i : Fin (ρ / 2), ∀ m < (tripleParameters b.degree ν H ℓ W).T / 2 ^ (J + 1),
      ‖(m.factorial : ℂ)⁻¹ *
        iteratedDeriv m (tripleAnalyticJet b (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J r k₁ k₂ c)
          (hermiteOddNodes ρ i)‖ ≤ Real.exp (-tripleScale ν 11 H ℓ W / 3) := by
    intro i m hm
    have ht : 2 * (i : ℕ) + 1 < ρ := by have hi := i.isLt; omega
    exact hS.taylor hzero r k₁ k₂ m (2 * (i : ℕ) + 1) hrk hm ht ⟨(i : ℕ), rfl⟩
  let z : ℂ := ((s : ℝ) / 2 : ℝ)
  have hznorm : ‖z‖ = (s : ℝ) / 2 := by
    change ‖(((s : ℝ) / 2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsρ : (s : ℝ) ≤ 2 * (ρ : ℝ) := by
    have heq : 2 ^ (J + 1) * (tripleParameters b.degree ν H ℓ W).S = 2 * ρ := by
      simp only [ρ]; rw [pow_succ]; ring
    have hh' : s < 2 * ρ := by rw [← heq]; exact hs
    exact_mod_cast hh'.le
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hz : ‖z‖ ≤ 2 * (ρ : ℝ) := by rw [hznorm]; linarith
  have hzouter : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * ((tripleParameters b.degree ν H ℓ W).S : ℝ) := by
    rw [← hradius]; linarith
  have hhermite := hermite_odd_grid_bound ρ _ hρ
    (tripleAnalyticJet_differentiable b _ b₁ b₂ N J r k₁ k₂ c)
    (Real.exp_nonneg _) (Real.exp_nonneg _) houter hjet hz
  have herror := hS.compare r k₁ k₂ hr hk z hzouter
  set X := tripleScale ν 9 H ℓ W
  set Z := tripleScale ν 10 H ℓ W
  set Y := tripleScale ν 11 H ℓ W
  have hA : tripleOuterConstant b a_c * X ≤ Z / 144 := by
    rw [hZX]
    have := hS.margin.outer_vs_Z
    nlinarith
  have hYZ : 90 * Z ≤ Y := by
    rw [hZX, hYX]
    have : (90 : ℝ) * ν ≤ (ν : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hZbig : 1000 ≤ Z := by
    rw [hZX]
    have hνX : (ν : ℝ) ≤ X := by
      have := hh.monomial_le 1 (by norm_num) 1 1 1 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
      simpa using this
    nlinarith
  have hnum := cw_interpolation_numeric hA hYZ hZbig hnlo hnup
    (Real.exp (-Y / 2)) (Real.exp_le_exp.mpr (by linarith : -Y / 2 ≤ -Y / 3))
  have hreal : ‖tripleComplexJet b w (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J r k₁ k₂ c z‖ =
      |tripleJet b w (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2)| := by
    change ‖tripleComplexJet b w _ b₁ b₂ N J r k₁ k₂ c (((s : ℝ) / 2 : ℝ) : ℂ)‖ = _
    rw [tripleComplexJet_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hfinal : |tripleJet b w (tripleParameters b.degree ν H ℓ W) b₁ b₂ N J r k₁ k₂ c
      ((s : ℝ) / 2)| ≤ Real.exp (-Z / 1000) := by
    rw [← hreal]
    calc
      _ = ‖tripleAnalyticJet b _ b₁ b₂ N J r k₁ k₂ c z +
          (tripleComplexJet b w _ b₁ b₂ N J r k₁ k₂ c z -
            tripleAnalyticJet b _ b₁ b₂ N J r k₁ k₂ c z)‖ := by congr 1; ring
      _ ≤ ‖tripleAnalyticJet b _ b₁ b₂ N J r k₁ k₂ c z‖ +
          ‖tripleComplexJet b w _ b₁ b₂ N J r k₁ k₂ c z -
            tripleAnalyticJet b _ b₁ b₂ N J r k₁ k₂ c z‖ := norm_add_le _ _
      _ ≤ _ := (add_le_add hhermite herror).trans hnum
  simpa only [neg_div] using hfinal

end GelfondSarnak.Baker
