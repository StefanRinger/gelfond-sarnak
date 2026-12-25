import GelfondSarnak.LocalLaws.BlockCentralD
import GelfondSarnak.LocalLaws.ToolsCentralLarge
import GelfondSarnak.PisotNumeration.CAperPhase

set_option autoImplicit false

/-!
# Paper, Lemma `cllt:blockcentral`: assembly

`blockCentral_holds : BlockCentralStatement`. The steps of the paper's proof:
* replacing the score by `Z + μt` costs `O(|θ|w)` (`bc_mean_replace`, `bc_bad_small`,
  `bc_top_bound`);
* the moments of `Z` and of the circle model `Z_t^*` agree up to `(C_F L)^j exp(-c(log L)^3)`
  (`bcB_moment_compare` with `blockSelected_holds`);
* Lemma `a:central-comparison` (`centralComparisonConsequence_holds`) with
  `(X, Y, χ, a) = (Z, Z_t^*, 1, 1)`, `Δ_0 = 0` and `M = 6`, the model moment (cllt:blockmom)
  through `bc_circle_real` and `blockMoments_holds`;
* (cllt:blockcf) through `bc_circle_cf` and `blockMoments_holds`, and the replacement of `t` by
  `L` in the mean and variance terms (`bc_gauss_close`).

The proof of the main theorem is long; it runs with `maxHeartbeats 1000000`.
-/

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration Filter
open scoped goldenRatio
open Classical

/-! ### Small numerical facts -/

lemma bc_eR_add (a b : ℝ) : eR (a + b) = eR a * eR b := by
  unfold eR; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma bc_Zd_abs {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (p t : ℕ) (δ : ℕ → ℕ)
    (hδ : ∀ i, δ i ≤ 1) : |bcZd m F μ p t δ| ≤ t * bcHb F μ := by
  unfold bcZd
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range t, |(F (fun s : Fin m => δ (p + k + s)) : ℝ) - μ|
      ≤ ∑ _k ∈ range t, bcHb F μ := sum_le_sum fun k _ => by
        have := bcHb_ge F μ (fun s => (⟨δ (p + k + s), by have := hδ (p + k + s); omega⟩ : Fin 2))
        exact this
    _ = t * bcHb F μ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The Gaussian of (cllt:blockcf) against the target Gaussian. -/
lemma bc_gauss_close {v t L θ C lam : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (n : ℕ) (E₁ E₂ E₃ : ℂ) (h1 : ‖E₁‖ ≤ C * |θ|)
    (h2 : ‖E₂‖ ≤ C * t * |θ| ^ 3) (h2' : ‖E₂‖ ≤ 1) (h3 : ‖E₃‖ ≤ C * |θ| * lam ^ n) :
    ‖(1 + E₁) * Complex.exp (((-(2 * Real.pi ^ 2 * v * t * θ ^ 2) : ℝ) : ℂ) + E₂) + E₃ -
        (Real.exp (-(2 * Real.pi ^ 2 * v * L * θ ^ 2)) : ℂ)‖ ≤
      3 * C * |θ| + 2 * (C * t * |θ| ^ 3) + 2 * Real.pi ^ 2 * v * |t - L| * θ ^ 2 + C * |θ| := by
  set a : ℝ := 2 * Real.pi ^ 2 * v * t * θ ^ 2 with ha
  set b : ℝ := 2 * Real.pi ^ 2 * v * L * θ ^ 2 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hC : 0 ≤ C * |θ| := le_trans (norm_nonneg _) h1
  have hexp1 : ‖Complex.exp (((-a : ℝ) : ℂ) + E₂)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have : (((-a : ℝ) : ℂ) + E₂).re ≤ 1 := by
      simp only [Complex.add_re, Complex.ofReal_re]
      have := Complex.re_le_norm E₂
      linarith
    calc Real.exp ((((-a : ℝ) : ℂ) + E₂).re) ≤ Real.exp 1 := Real.exp_le_exp.2 this
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hexp2 : ‖Complex.exp (((-a : ℝ) : ℂ) + E₂) - Complex.exp ((-a : ℝ) : ℂ)‖ ≤ 2 * ‖E₂‖ := by
    rw [Complex.exp_add, ← mul_sub_one, norm_mul, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have e1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 := MarkovGraph.norm_exp_sub_one_le' h2'
    calc Real.exp (-a) * ‖Complex.exp E₂ - 1‖ ≤ 1 * (2 * ‖E₂‖) :=
          mul_le_mul e1 e2 (norm_nonneg _) zero_le_one
      _ = 2 * ‖E₂‖ := one_mul _
  have hexp3 : |Real.exp (-a) - Real.exp (-b)| ≤ 2 * Real.pi ^ 2 * v * |t - L| * θ ^ 2 := by
    refine (mixed_exp_sub_exp_le ha0 hb0).trans (le_of_eq ?_)
    rw [ha, hb, show 2 * Real.pi ^ 2 * v * t * θ ^ 2 - 2 * Real.pi ^ 2 * v * L * θ ^ 2 =
      (2 * Real.pi ^ 2 * v * θ ^ 2) * (t - L) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2 * v * θ ^ 2)]
    ring
  have hE3 : ‖E₃‖ ≤ C * |θ| := h3.trans (mul_le_of_le_one_right hC (pow_le_one₀ hlam0 hlam1))
  have e : (1 + E₁) * Complex.exp (((-a : ℝ) : ℂ) + E₂) + E₃ - (Real.exp (-b) : ℂ) =
      E₁ * Complex.exp (((-a : ℝ) : ℂ) + E₂) +
        (Complex.exp (((-a : ℝ) : ℂ) + E₂) - Complex.exp ((-a : ℝ) : ℂ)) +
        ((Real.exp (-a) - Real.exp (-b) : ℝ) : ℂ) + E₃ := by
    push_cast; ring
  rw [show (-(2 * Real.pi ^ 2 * v * t * θ ^ 2) : ℝ) = -a from rfl,
    show (-(2 * Real.pi ^ 2 * v * L * θ ^ 2) : ℝ) = -b from rfl, e]
  refine norm_add₄_le.trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hx : ‖E₁‖ * ‖Complex.exp (((-a : ℝ) : ℂ) + E₂)‖ ≤ C * |θ| * 3 :=
    mul_le_mul h1 hexp1 (norm_nonneg _) hC
  nlinarith

/-! ### Eventual conditions on `L` -/

lemma bc_L_conditions (L₀ c θ₀ C₁ A₀ K₅ : ℝ) (hθ₀ : 0 < θ₀) (hC₁ : 1 ≤ C₁) :
    ∀ᶠ L : ℝ in atTop, L₀ ≤ L ∧ c ≤ L ∧ 2 * (blockW L : ℝ) + 1 ≤ L ∧ 2 ≤ blockW L ∧
      A₀ * Real.sqrt (Real.log L / L) ≤ min θ₀ 1 ∧ 1 ≤ centralOrder C₁ L ∧
      (2 * centralOrder C₁ L : ℝ) ≤ Real.log L ^ 2 ∧ 1 ≤ Real.log L ∧
      K₅ * (Real.log L * Real.sqrt (Real.log L / L)) ≤ 1 := by
  have hlog := Real.tendsto_log_atTop
  have h5 := (Real.isLittleO_pow_log_id_atTop (n := 5)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have hdiv : Tendsto (fun L => A₀ * Real.sqrt (Real.log L / L)) atTop (nhds 0) := by
    have h1 : Tendsto (fun L => Real.log L / L) atTop (nhds 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using this
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    simpa using h2.const_mul A₀
  have hmin : (0 : ℝ) < min θ₀ 1 := lt_min hθ₀ one_pos
  have h3 : Tendsto (fun L => K₅ * (Real.log L * Real.sqrt (Real.log L / L))) atTop (nhds 0) := by
    have h1 : Tendsto (fun L => Real.log L ^ 3 / L) atTop (nhds 0) := by
      have := (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
      simpa using this
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    have h2' := h2.const_mul K₅
    rw [mul_zero] at h2'
    refine h2'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL
    simp only [Function.comp]
    congr 1
    rw [show Real.log L ^ 3 / L = Real.log L ^ 2 * (Real.log L / L) by ring, Real.sqrt_mul
      (by positivity), Real.sqrt_sq hl0]
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop c, eventually_ge_atTop 6, h5,
    hdiv.eventually (eventually_le_nhds hmin), hlog.eventually (eventually_ge_atTop (2 * C₁ + 2)),
    h3.eventually (eventually_le_nhds one_pos)]
    with L hL0 hLc hL6 hL5 hLθ hLℓ hLK
  have hℓ1 : 1 ≤ Real.log L := by linarith
  have hℓ0 : 0 < Real.log L := by linarith
  have hw1 : (blockW L : ℝ) ≤ Real.log L ^ 5 + 1 := by
    unfold blockW; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hl5 : Real.log L ^ 5 ≤ 1 / 4 * L := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), id,
      abs_of_nonneg (by linarith)] at hL5
    exact hL5
  refine ⟨hL0, hLc, by linarith, ?_, hLθ, ?_, ?_, hℓ1, hLK⟩
  · unfold blockW
    have : (1 : ℝ) < Real.log L ^ 5 := by
      have : (2 : ℝ) ^ 5 ≤ Real.log L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      linarith
    exact Nat.lt_ceil.2 (by exact_mod_cast this)
  · unfold centralOrder
    exact Nat.one_le_ceil_iff.2 (by positivity)
  · unfold centralOrder
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ C₁ * Real.log L by positivity)
    have h2 : (2 * C₁ + 2) * Real.log L ≤ Real.log L ^ 2 := by rw [sq]; nlinarith
    nlinarith

/-- All sample inputs satisfy `P(n) < F_T`, `T = ⌈L⌉ + ⌈log_φ (C_P + 1)⌉ + 3`. -/
lemma bc_top_bound {P : Polynomial ℚ} {CP : ℝ} (hCP : 0 ≤ CP)
    (hCPb : ∀ n : ℕ, 1 ≤ n → |(intEval P n : ℝ)| ≤ CP * (n : ℝ) ^ P.natDegree) {X : ℝ}
    (hX0 : 0 < X) (ps : Bool) :
    ∀ n ∈ blockSample ps X, intEval P n <
      Nat.fib (⌈plawL φ P.natDegree X⌉₊ + (⌈Real.logb φ (CP + 1)⌉₊ + 3)) := by
  set L := plawL φ P.natDegree X with hL
  set T := ⌈L⌉₊ + (⌈Real.logb φ (CP + 1)⌉₊ + 3) with hT
  have hT2 : 2 ≤ T := by omega
  intro n hn
  have hnI : n ∈ Icc 1 ⌊X⌋₊ := by
    unfold blockSample at hn
    split_ifs at hn
    · exact (mem_filter.1 hn).1
    · exact hn
  obtain ⟨hn1, hnX⟩ := mem_Icc.1 hnI
  have hnX' : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hnX) (Nat.floor_le hX0.le)
  have h1 := hCPb n hn1
  have h2 : CP * (n : ℝ) ^ P.natDegree ≤ CP * X ^ P.natDegree :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnX' _) hCP
  have h3 : X ^ P.natDegree = φ ^ L := (blk_phi_L hX0).symm
  have hlb : 0 ≤ Real.logb φ (CP + 1) :=
    Real.logb_nonneg Real.one_lt_goldenRatio (by linarith)
  have h4 : φ ^ (L + Real.logb φ (CP + 1)) = φ ^ L * (CP + 1) := by
    rw [Real.rpow_add Real.goldenRatio_pos, Real.rpow_logb Real.goldenRatio_pos
      Real.one_lt_goldenRatio.ne' (by linarith)]
  have h5 : φ ^ (L + Real.logb φ (CP + 1)) ≤ φ ^ (T - 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le
    rw [Nat.cast_sub hT2, hT]; push_cast
    linarith [Nat.le_ceil (Real.logb φ (CP + 1)), Nat.le_ceil L]
  have h6 := blk_fib_ge (T - 2)
  rw [show T - 2 + 2 = T by omega] at h6
  have hφL : 0 < φ ^ L := Real.rpow_pos_of_pos Real.goldenRatio_pos _
  have h7 : φ ^ L * (CP + 1) = CP * φ ^ L + φ ^ L := by ring
  have : (intEval P n : ℝ) < Nat.fib T := by
    have := (le_abs_self _).trans h1
    rw [h3] at h2
    linarith
  exact_mod_cast this

/-! ### The lemma -/

set_option maxHeartbeats 1000000 in
/-- Paper: Lemma `cllt:blockcentral`. -/
theorem blockCentral_holds : BlockCentralStatement := by
  intro D A₀ hA₀
  obtain ⟨m, hm, F, P, hP, hdeg, hlead⟩ := D
  simp only [BlockData.L, BlockData.mu, BlockData.var, BlockData.score]
  set s := P.natDegree with hsdef
  have hs : 1 ≤ s := hdeg
  set μ := blockMu m F with hμ
  set v := blockVar m F with hv
  have hv0 : 0 ≤ v := blockVar_nonneg F
  obtain ⟨G, hG, ⟨Ch, hCh1, hmom⟩, θ₀, lam, Ccf, hθ₀, hlam0, hlam1, hcf⟩ :=
    blockMoments_holds m hm F
  obtain ⟨csel, hcsel, Csel, Xsel, hsel⟩ := blockSelected_holds m hm P hP hdeg hlead
  obtain ⟨X₂, hX₂⟩ := bc_bad_small hP hdeg hlead m
  obtain ⟨CP, hCP, hCPb⟩ := bc_poly_upper hP
  set c₀ : ℕ := ⌈Real.logb φ (CP + 1)⌉₊ + 3 with hc₀
  set Hb := bcHb F μ with hHb
  have hHb1 : 1 ≤ Hb := bcHb_one F μ
  set C' : ℝ := (2 : ℝ) ^ m * Hb * max Csel 1 + Ch with hC'
  have hC'pos : 0 < C' := by positivity
  obtain ⟨C₁₀, hC₁₀⟩ :=
    centralComparisonConsequence_holds A₀ 6 C' csel hA₀ (by norm_num) hC'pos hcsel
  set C₁ := max C₁₀ 1 with hC₁
  obtain ⟨A, L₀, hcc⟩ := hC₁₀ C₁ (le_max_left _ _)
  obtain ⟨X₃, hX₃⟩ := eventually_atTop.1 ((bc_L_tendsto hs).eventually
    (bc_L_conditions L₀ ((c₀ : ℝ) + 2) θ₀ C₁ A₀ (|Ccf| * A₀ ^ 3) hθ₀ (le_max_right _ _)))
  set H₀ := bcHb F 0 with hH₀
  have hH₀1 : 1 ≤ H₀ := bcHb_one F 0
  set Ctot : ℝ := 2 * Real.pi * H₀ * ((c₀ : ℝ) + 7) + |A| + 2 * Real.pi * |μ| * 2 +
    (3 * |Ccf| + 2 * |Ccf| * A₀ ^ 2 + 2 * Real.pi ^ 2 * v * 2 + |Ccf|) with hCtot
  refine ⟨Ctot, max (max Xsel X₂) (max X₃ 2), fun ps X hX θ hθ => ?_⟩
  have hXsel : Xsel ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXX₃ : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  obtain ⟨hL0, hLc, hLw, hw2, hθsmall, hr1, hr2, hℓ1, hLK⟩ := hX₃ X hXX₃
  set L := plawL φ s X with hL
  set w := blockW L with hw
  have hX0 : 0 < X := by linarith
  have hLpos : 0 < L := by
    rw [hL]; unfold plawL
    exact mul_pos (by exact_mod_cast hs) (Real.logb_pos Real.one_lt_goldenRatio (by linarith))
  -- the window range `J = [w, ⌊L - w⌋]`
  set iₑ := ⌊L - w⌋₊ with hiₑ
  have hie1 : (iₑ : ℝ) ≤ L - w := Nat.floor_le (by linarith only [hLw])
  have hie2 : L - w - 1 < iₑ := by
    have := Nat.lt_floor_add_one (L - w); linarith only [this]
  have hwie : w ≤ iₑ := Nat.le_floor (by linarith only [hLw])
  set t := iₑ + 1 - w with ht
  have htR : (t : ℝ) = iₑ + 1 - w := by rw [ht, Nat.cast_sub (by omega)]; push_cast; ring
  have ht1 : 1 ≤ t := by omega
  have hw2R : (2 : ℝ) ≤ w := by exact_mod_cast hw2
  have htL : (t : ℝ) ≤ L := by rw [htR]; linarith only [hie1, hw2R]
  have htL2 : |(t : ℝ) - L| ≤ 2 * w := by
    rw [abs_le]; constructor <;> (rw [htR]; linarith only [hie1, hie2, hw2R])
  obtain ⟨q, hq⟩ : ∃ q, w = q + 2 := ⟨w - 2, by omega⟩
  -- the top `T`
  set T := ⌈L⌉₊ + c₀ with hT
  have hT2 : 2 ≤ T := by omega
  have hceil := Nat.ceil_lt_add_one hLpos.le
  have hceil2 := Nat.le_ceil L
  have htT : t ≤ T := by
    have : (t : ℝ) ≤ T := by rw [hT]; push_cast; linarith only [htL, hceil2]
    exact_mod_cast this
  have hTt : (T : ℝ) - t ≤ 2 * w + c₀ + 2 := by
    rw [hT, htR]; push_cast; linarith only [hceil, hie2]
  have hTt2 : (T : ℝ) + t ≤ 3 * L := by
    rw [hT, htR]; push_cast; linarith only [hceil, hie1, hLc, hw2R]
  have hup : ∀ n ∈ blockSample ps X, intEval P n < Nat.fib T :=
    bc_top_bound hCP hCPb hX0 ps
  -- Step 1: the score against `Z + μt`
  have hstep1 := bc_mean_replace F μ P ps X θ w t T hw2 hT2 htT hup
  have hbad := hX₂ X hXX₂ ps (w + t + m - 2) (by
    have : w + t + m - 2 ≤ iₑ + m := by omega
    have h' : ((w + t + m - 2 : ℕ) : ℝ) ≤ iₑ + m := by exact_mod_cast this
    linarith only [h', hie1])
  set mass := (((blockSample ps X).filter (fun n => intEval P n < Nat.fib (w + t + m - 2))).card /
    ((blockSample ps X).card : ℝ)) with hmass
  have hmass0 : 0 ≤ mass := by positivity
  have hmass3 : ((T : ℝ) + t) * mass ≤ 3 := by
    calc ((T : ℝ) + t) * mass ≤ 3 * L * mass := mul_le_mul_of_nonneg_right hTt2 hmass0
      _ = 3 * (L * mass) := by ring
      _ ≤ 3 * 1 := by linarith only [hbad]
      _ = 3 := by ring
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hstep1' : ‖blockMean ps X (fun n => eR (θ * (blockScore m F (intEval P n) : ℝ))) -
      blockMean ps X (fun n => eR (θ *
        (bcZd m F μ w t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t)))‖ ≤
      2 * Real.pi * H₀ * ((c₀ : ℝ) + 7) * |θ| * w := by
    refine hstep1.trans ?_
    have hθ0 := abs_nonneg θ
    have hpi := Real.pi_pos
    have hc0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    have hk1 : ((c₀ : ℝ) + 5) * 1 ≤ ((c₀ : ℝ) + 5) * w := mul_le_mul_of_nonneg_left hw1 (by linarith only [hc0])
    have hk : ((T : ℝ) - t) + ((T : ℝ) + t) * mass ≤ ((c₀ : ℝ) + 7) * w := by
      linarith only [hk1, hTt, hmass3]
    calc 2 * Real.pi * |θ| * H₀ * (((T : ℝ) - t) + ((T : ℝ) + t) * mass)
        ≤ 2 * Real.pi * |θ| * H₀ * (((c₀ : ℝ) + 7) * w) := by gcongr
      _ = _ := by ring
  -- Step 2: the factor `e(θμt)`
  set Zc : ℕ → ℝ := fun n => bcZd m F μ w t (fun i => blockInputDigit P (fun _ _ => 0) n i)
    with hZc
  have hstep2 : blockMean ps X (fun n => eR (θ * (Zc n + μ * t))) =
      eR (θ * μ * t) * blockMean ps X (fun n => eR (θ * Zc n)) := by
    have e : ∀ n, eR (θ * (Zc n + μ * t)) = eR (θ * μ * t) * eR (θ * Zc n) := fun n => by
      rw [← bc_eR_add]; congr 1; ring
    simp only [e]
    unfold blockMean
    rw [← mul_sum]; ring
  -- the sample and the model as probability spaces
  set S := blockSample ps X with hS
  have hcard : (Real.log 2 / 6) * X / Real.log X ≤ (S.card : ℝ) := by
    rw [hS, bcB_card_eq]; exact PisotResidues.rc_baseline_lower ps hX2
  have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le (by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have := Real.log_pos (show (1 : ℝ) < X by linarith only [hX2])
    positivity) hcard
  set Psm : Measure ℕ := ostPtMeasure S (fun _ => ((S.card : ℝ))⁻¹) id with hPsm
  have hwt : ∀ n ∈ S, (0 : ℝ) ≤ ((S.card : ℝ))⁻¹ := fun _ _ => inv_nonneg.2 hSpos.le
  have hPprob : IsProbabilityMeasure Psm := ⟨by
    rw [hPsm, ost_pt_univ S hwt id, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hSpos.ne',
      ENNReal.ofReal_one]⟩
  have hPintR : ∀ f : ℕ → ℝ, ∫ n, f n ∂Psm = ((S.card : ℝ))⁻¹ * ∑ n ∈ S, f n := by
    intro f; rw [hPsm, ost_integral_pt S hwt id f, mul_sum]; rfl
  have hPintC : ∀ f : ℕ → ℂ, ∫ n, f n ∂Psm = blockMean ps X f := by
    intro f
    rw [hPsm, ost_integral_pt S hwt id f]
    unfold blockMean
    rw [← hS, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Complex.real_smul]; push_cast; rfl
  set Q : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1) with hQ
  have hQprob : IsProbabilityMeasure Q := ⟨by
    rw [hQ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp⟩
  set Y : ℝ → ℝ := bcY m F μ w t with hY
  set r := centralOrder C₁ L with hr
  -- the moment comparison through `cllt:blockselected`
  have hmomcmp : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * r →
      |∫ n, Zc n ^ j ∂Psm - ∫ x, Y x ^ j ∂Q| ≤ centralRegimeOne C' csel L j := by
    intro j hj1 hj2
    have hjL : (j : ℝ) ≤ Real.log L ^ 2 :=
      le_trans (by exact_mod_cast hj2) hr2
    rw [hPintR]
    have hcmp := bcB_moment_compare F μ P ps X w t j
      (ε := Csel * Real.exp (-(csel * Real.log L ^ 3))) (fun κ U => by
        have := hsel ps X hXsel j hj1 hjL (fun i => w + κ i) (fun i => by
          refine ⟨Nat.le_add_right _ _, ?_⟩
          have hk : w + (κ i : ℕ) ≤ iₑ := by have := (κ i).2; omega
          have hk' : ((w + (κ i : ℕ) : ℕ) : ℝ) ≤ iₑ := by exact_mod_cast hk
          linarith only [hk', hie1]) (fun i s => U i s) (fun _ _ => 0)
        exact this)
    refine hcmp.trans ?_
    unfold centralRegimeOne
    have hE : 0 < Real.exp (-(csel * Real.log L ^ 3)) := Real.exp_pos _
    have hM1 : 1 ≤ max Csel 1 := le_max_right _ _
    have hMj : max Csel 1 ≤ max Csel 1 ^ j := le_self_pow₀ hM1 (by omega)
    have hb1 : 0 ≤ (t : ℝ) * 2 ^ m * Hb := by positivity
    have hb2 : (t : ℝ) * 2 ^ m * Hb * max Csel 1 ≤ C' * L := by
      have : (t : ℝ) * 2 ^ m * Hb * max Csel 1 ≤ L * 2 ^ m * Hb * max Csel 1 := by
        have : 0 ≤ (2 : ℝ) ^ m * Hb * max Csel 1 := by positivity
        nlinarith only [htL, this]
      have hCh0 : 0 ≤ Ch * L := by positivity
      rw [hC']; nlinarith only [this, hCh0]
    rw [show -csel * Real.log L ^ 3 = -(csel * Real.log L ^ 3) by ring]
    calc ((t : ℝ) * 2 ^ m * Hb) ^ j * (Csel * Real.exp (-(csel * Real.log L ^ 3)))
        ≤ ((t : ℝ) * 2 ^ m * Hb) ^ j * (max Csel 1 ^ j * Real.exp (-(csel * Real.log L ^ 3))) := by
          gcongr
          exact (le_max_left _ _).trans hMj
      _ = ((t : ℝ) * 2 ^ m * Hb * max Csel 1) ^ j * Real.exp (-(csel * Real.log L ^ 3)) := by
          rw [mul_pow]; ring
      _ ≤ (C' * L) ^ j * Real.exp (-(csel * Real.log L ^ 3)) := by
          gcongr
  have hErr : CentralMomentErrors Psm Q Zc Y (fun _ => (1 : ℂ)) 1 r
      (centralRegimeOne C' csel L) := by
    refine ⟨fun j hj1 hj2 => ?_, ?_⟩
    · have e1 : ∫ n, (1 : ℂ) * ((Zc n ^ j : ℝ) : ℂ) ∂Psm = ((∫ n, Zc n ^ j ∂Psm : ℝ) : ℂ) := by
        simp only [one_mul]; rw [integral_complex_ofReal]
      rw [e1, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hmomcmp j hj1 hj2.le
    · exact hmomcmp (2 * r) (by omega) le_rfl
  -- the model moments (cllt:blockmom)
  have hYm : ∫ x, |Y x| ^ (2 * r) ∂Q ≤ 4 * (C' * L) ^ r * (r.factorial : ℝ) := by
    have h := bc_circle_real hm hG F μ q t (fun y => |y| ^ (2 * r))
    rw [← hq] at h
    show ∫ x in Set.Ico (0 : ℝ) 1, |bcY m F μ w t x| ^ (2 * r) ≤ _
    rw [h]
    refine (hmom (bcNu m q) (bcNu_nonneg m q) (bcNu_sum m q) t r ht1 hr1).trans ?_
    have hCt : Ch * t ≤ C' * L := by
      have h1 : Ch * t ≤ Ch * L := mul_le_mul_of_nonneg_left htL (by linarith only [hCh1])
      have h2 : 0 ≤ (2 : ℝ) ^ m * Hb * max Csel 1 * L := by positivity
      rw [hC']; linarith only [h1, h2]
    have h0 : 0 ≤ Ch * t := by positivity
    gcongr
  -- integrability
  have hZint : Integrable (fun n => Zc n ^ (2 * r)) Psm := by
    rw [hPsm]; unfold ostPtMeasure
    exact (integrable_finsetSum_measure).2 fun n _ =>
      (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hYint : Integrable (fun x => Y x ^ (2 * r)) Q := by
    refine Integrable.of_bound (((bcY_measurable F μ w t).pow_const _).aestronglyMeasurable)
      (((t : ℝ) * Hb) ^ (2 * r)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (bc_Zd_abs F μ w t _ fun i => fibCircDigit_le_one i x) _
  -- Lemma `a:central-comparison`
  have hres := hcc L hL0 ℕ ℝ Psm Q Zc Y (fun _ => (1 : ℂ)) 1
    (measurable_of_countable _).aemeasurable (bcY_measurable F μ w t).aemeasurable
    aestronglyMeasurable_const (fun _ => by simp) (by simp) hZint hYint hYm (Or.inl hErr) θ hθ
  simp only [one_mul, integral_const, probReal_univ, one_smul, sub_self, norm_zero,
    zero_add, ← eR_eq_e] at hres
  rw [hPintC] at hres
  have hcirc := bc_circle_cf hm hG F μ q t (fun y => eR (θ * y))
  rw [← hq] at hcirc
  have hQe : ∫ x, eR (θ * Y x) ∂Q =
      G.pathExpectC (bcNu m q) t (fun w => eR (θ * markovCentredSum (blockReward F G) μ w)) :=
    hcirc
  rw [hQe] at hres
  -- (cllt:blockcf)
  have hθ1 : |θ| ≤ 1 := hθ.trans (hθsmall.trans (min_le_right _ _))
  have hθθ₀ : |θ| ≤ θ₀ := hθ.trans (hθsmall.trans (min_le_left _ _))
  obtain ⟨E₁, E₂, E₃, hE₁, hE₂, hE₃, hcfeq⟩ :=
    hcf (bcNu m q) (bcNu_nonneg m q) (bcNu_sum m q) t ht1 θ hθθ₀
  have hlogL0 : 0 ≤ Real.log L / L := div_nonneg (by linarith only [hℓ1]) hLpos.le
  have hθsq : θ ^ 2 ≤ A₀ ^ 2 * (Real.log L / L) := by
    calc θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
      _ ≤ (A₀ * Real.sqrt (Real.log L / L)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hθ 2
      _ = A₀ ^ 2 * (Real.log L / L) := by rw [mul_pow, Real.sq_sqrt hlogL0]
  have ht3 : (t : ℝ) * |θ| ^ 3 ≤ A₀ ^ 2 * Real.log L * |θ| := by
    have h1 : (t : ℝ) * θ ^ 2 ≤ L * θ ^ 2 := mul_le_mul_of_nonneg_right htL (sq_nonneg _)
    have h2 : L * θ ^ 2 ≤ A₀ ^ 2 * Real.log L := by
      have := mul_le_mul_of_nonneg_left hθsq hLpos.le
      rwa [show L * (A₀ ^ 2 * (Real.log L / L)) = A₀ ^ 2 * Real.log L by
        field_simp] at this
    have e : (t : ℝ) * |θ| ^ 3 = ((t : ℝ) * θ ^ 2) * |θ| := by
      rw [pow_succ, sq_abs]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (abs_nonneg _)
  have hCt3 : Ccf * t * |θ| ^ 3 ≤ |Ccf| * (A₀ ^ 2 * Real.log L * |θ|) := by
    have h0 : 0 ≤ (t : ℝ) * |θ| ^ 3 := by positivity
    calc Ccf * t * |θ| ^ 3 = Ccf * ((t : ℝ) * |θ| ^ 3) := by ring
      _ ≤ |Ccf| * ((t : ℝ) * |θ| ^ 3) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |Ccf| * (A₀ ^ 2 * Real.log L * |θ|) := mul_le_mul_of_nonneg_left ht3 (abs_nonneg _)
  have hE₂' : ‖E₂‖ ≤ 1 := by
    refine hE₂.trans (hCt3.trans ?_)
    have h1 : |Ccf| * (A₀ ^ 2 * Real.log L * |θ|) ≤
        |Ccf| * (A₀ ^ 2 * Real.log L * (A₀ * Real.sqrt (Real.log L / L))) := by
      have : 0 ≤ |Ccf| * (A₀ ^ 2 * Real.log L) := by
        have := abs_nonneg Ccf; have : 0 ≤ Real.log L := by linarith only [hℓ1]
        positivity
      nlinarith only [this, hθ]
    refine h1.trans (le_of_eq_of_le ?_ hLK)
    ring
  have hgauss := bc_gauss_close hv0 (Nat.cast_nonneg t) hLpos.le hlam0 hlam1.le t
    E₁ E₂ E₃ hE₁ hE₂ hE₂' hE₃
  rw [← hcfeq] at hgauss
  -- assembly
  set es := blockMean ps X (fun n => eR (θ * (blockScore m F (intEval P n) : ℝ))) with hes
  set M₀ := blockMean ps X (fun n => eR (θ * Zc n)) with hM₀
  set Φ₀ := G.pathExpectC (bcNu m q) t
    (fun w => eR (θ * markovCentredSum (blockReward F G) μ w)) with hΦ₀
  set Gc : ℂ := ((Real.exp (-(2 * Real.pi ^ 2 * v * L * θ ^ 2)) : ℝ) : ℂ) with hGc
  have hGc1 : ‖Gc‖ ≤ 1 := by
    rw [hGc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.2
    have : 0 ≤ 2 * Real.pi ^ 2 * v * L * θ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hv0) hLpos.le) (sq_nonneg θ)
    linarith only [this]
  have hsplit : es - eR (θ * μ * L) * Gc = (es - eR (θ * μ * t) * M₀) +
      eR (θ * μ * t) * (M₀ - Φ₀) + eR (θ * μ * t) * (Φ₀ - Gc) +
      (eR (θ * μ * t) - eR (θ * μ * L)) * Gc := by ring
  rw [hsplit]
  refine norm_add₄_le.trans ?_
  rw [norm_mul, norm_mul, norm_mul, bc_eR_norm, one_mul, one_mul]
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hw0 : (0 : ℝ) ≤ w := by linarith only [hw1]
  have hℓw : Real.log L ≤ w := by
    have h5 : Real.log L ≤ Real.log L ^ 5 := le_self_pow₀ hℓ1 (by norm_num)
    exact h5.trans (Nat.le_ceil _)
  have h1 : ‖es - eR (θ * μ * t) * M₀‖ ≤ 2 * Real.pi * H₀ * ((c₀ : ℝ) + 7) * |θ| * w := by
    rw [hM₀, ← hstep2]; exact hstep1'
  have h2 : ‖M₀ - Φ₀‖ ≤ |A| * |θ| * w := by
    refine hres.trans ?_
    have hL6 : L ^ (-(6 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hLc]) (by norm_num)
    have hL60 : 0 ≤ L ^ (-(6 : ℝ)) := Real.rpow_nonneg hLpos.le _
    have : A * |θ| * L ^ (-(6 : ℝ)) ≤ |A| * |θ| * 1 := by
      have := le_abs_self A
      have h' : A * |θ| ≤ |A| * |θ| := mul_le_mul_of_nonneg_right this hθ0
      calc A * |θ| * L ^ (-(6 : ℝ)) ≤ |A| * |θ| * L ^ (-(6 : ℝ)) :=
            mul_le_mul_of_nonneg_right h' hL60
        _ ≤ |A| * |θ| * 1 := mul_le_mul_of_nonneg_left hL6 (mul_nonneg (abs_nonneg A) hθ0)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left hw1 (mul_nonneg (abs_nonneg A) hθ0)
  have h3 : ‖Φ₀ - Gc‖ ≤ (3 * |Ccf| + 2 * |Ccf| * A₀ ^ 2 + 2 * Real.pi ^ 2 * v * 2 + |Ccf|) *
      |θ| * w := by
    refine hgauss.trans ?_
    have hc1 : Ccf * |θ| ≤ |Ccf| * |θ| * w := by
      have := mul_le_mul_of_nonneg_right (le_abs_self Ccf) hθ0
      have h' : |Ccf| * |θ| * 1 ≤ |Ccf| * |θ| * w :=
        mul_le_mul_of_nonneg_left hw1 (mul_nonneg (abs_nonneg Ccf) hθ0)
      linarith only [this, h']
    have hc2 : Ccf * t * |θ| ^ 3 ≤ |Ccf| * A₀ ^ 2 * |θ| * w := by
      refine hCt3.trans ?_
      have : 0 ≤ |Ccf| * A₀ ^ 2 * |θ| := by positivity
      nlinarith only [this, hℓw]
    have hc3 : 2 * Real.pi ^ 2 * v * |(t : ℝ) - L| * θ ^ 2 ≤ 2 * Real.pi ^ 2 * v * 2 * |θ| * w := by
      have hθ2 : θ ^ 2 ≤ |θ| := by
        rw [← sq_abs]; nlinarith only [hθ1, hθ0]
      have hpv : 0 ≤ 2 * Real.pi ^ 2 * v := mul_nonneg (by positivity) hv0
      have : |(t : ℝ) - L| * θ ^ 2 ≤ 2 * w * |θ| :=
        mul_le_mul htL2 hθ2 (sq_nonneg _) (by linarith only [hw0])
      calc 2 * Real.pi ^ 2 * v * |(t : ℝ) - L| * θ ^ 2
          = 2 * Real.pi ^ 2 * v * (|(t : ℝ) - L| * θ ^ 2) := by ring
        _ ≤ 2 * Real.pi ^ 2 * v * (2 * w * |θ|) := mul_le_mul_of_nonneg_left this hpv
        _ = 2 * Real.pi ^ 2 * v * 2 * |θ| * w := by ring
    linarith only [hc1, hc2, hc3]
  have h4 : ‖eR (θ * μ * t) - eR (θ * μ * L)‖ * ‖Gc‖ ≤ 2 * Real.pi * |μ| * 2 * |θ| * w := by
    have he := bc_eR_sub (θ * μ * t) (θ * μ * L)
    have e : |θ * μ * t - θ * μ * L| = |θ| * |μ| * |(t : ℝ) - L| := by
      rw [show θ * μ * t - θ * μ * L = θ * μ * (t - L) by ring, abs_mul, abs_mul]
    rw [e] at he
    have hpi : 0 ≤ 2 * Real.pi * (|θ| * |μ|) := by positivity
    calc ‖eR (θ * μ * t) - eR (θ * μ * L)‖ * ‖Gc‖ ≤ ‖eR (θ * μ * t) - eR (θ * μ * L)‖ * 1 :=
          mul_le_mul_of_nonneg_left hGc1 (norm_nonneg _)
      _ ≤ 2 * Real.pi * (|θ| * |μ| * |(t : ℝ) - L|) := by rw [mul_one]; exact he
      _ = 2 * Real.pi * (|θ| * |μ|) * |(t : ℝ) - L| := by ring
      _ ≤ 2 * Real.pi * (|θ| * |μ|) * (2 * w) := mul_le_mul_of_nonneg_left htL2 hpi
      _ = 2 * Real.pi * |μ| * 2 * |θ| * w := by ring
  calc ‖es - eR (θ * μ * t) * M₀‖ + ‖M₀ - Φ₀‖ + ‖Φ₀ - Gc‖ +
        ‖eR (θ * μ * t) - eR (θ * μ * L)‖ * ‖Gc‖
      ≤ 2 * Real.pi * H₀ * ((c₀ : ℝ) + 7) * |θ| * w + |A| * |θ| * w +
        (3 * |Ccf| + 2 * |Ccf| * A₀ ^ 2 + 2 * Real.pi ^ 2 * v * 2 + |Ccf|) * |θ| * w +
        2 * Real.pi * |μ| * 2 * |θ| * w := by linarith only [h1, h2, h3, h4]
    _ = Ctot * |θ| * w := by rw [hCtot]; ring

end GelfondSarnak.LocalLaws
