import GelfondSarnak.LocalLaws.BergmanFinalCF
import GelfondSarnak.Arithmetic.PrimeBounds

/-!
# Completion of `cllt:bg`, the second display

Paper, `pisot-laws.tex`, proof "Completion of Theorem `cllt:bg`": "By (cllt:bgcf),
`L|θ|³ ≪ |θ| log L` and `|L − 2m| ≪ w`, so
`E_X e(θS_φ(P(n))) = e(θμ_*L) exp(−2π²v_*Lθ²) + O_{A₀}(|θ|w)` for `|θ| ≤ T₀`. After
normalization the large-frequency bound is `O(L⁷ exp(−c'L‖θ‖²))`. Choose `A₀` with
`min(c', 2π²v_*)A₀² > 13`. On `T₀ ≤ |θ| ≤ 1/2` the normalized bound and Gaussian are `O(L^{−5})`.
This gives the small-frequency assertion since `w ≪_ν L^ν` and the optional multiplicative error
can be taken zero."

Lemma `cllt:bgcompare` (`BergmanCompareStatement`) is a hypothesis here.

* `bg_cf_central`: the central characteristic function, error `O_K(|θ|(w + 1))`;
* `bg_sample_lower`: `B_X ≥ (log 2/6) X/log X` (the Chebyshev bound
  `Arithmetic.primeCount_lower` for primes);
* `bg_large_norm`: the normalized large-frequency bound `O(L⁷ exp(−c'L‖θ‖²))`;
* `bg_far_bound`: on `A₀√(log L/L) < |θ| ≤ 1/2` the normalized sum and the Gaussian are
  `O(L^{−5}) = O(|θ|)`;
* `bergmanSmallFreqSharp_of_compare : BergmanCompareStatement → BergmanSmallFreqSharpStatement`.
(The constant `12` replaces the paper's `13`; any constant `≥ 12` suffices for `L^{−5}`.)
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Real MeasureTheory Filter

/-! ## Elementary bounds -/

theorem bg_avg_le {s : Finset ℕ} (hs : 0 < s.card) (f : ℕ → ℂ) {b : ℝ}
    (hf : ∀ n ∈ s, ‖f n‖ ≤ b) : ‖(∑ n ∈ s, f n) / (s.card : ℂ)‖ ≤ b := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hc]
  calc ‖∑ n ∈ s, f n‖ ≤ ∑ n ∈ s, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ s, b := Finset.sum_le_sum hf
    _ = b * s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem bg_exp_neg_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
    have := Real.add_one_le_exp (-(y - x)); linarith
  have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 0 < Real.exp (-x) := Real.exp_pos _
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 h5.le, mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hxy)]

/-- A copy of `ost_distZ_ge` (`LocalLaws/OstSmallArcC.lean`). -/
theorem bg_abs_le_distZ {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| ≤ distZ x := by
  unfold distZ
  rcases eq_or_ne (round x) 0 with h | h
  · rw [h]; simp
  · have h1 : (1 : ℝ) ≤ |((round x : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    have h2 : |((round x : ℤ) : ℝ)| ≤ |x - round x| + |x| := by
      have := abs_sub_abs_le_abs_sub ((round x : ℤ) : ℝ) x
      rw [abs_sub_comm] at this
      linarith [abs_sub_comm x ((round x : ℤ) : ℝ)]
    linarith

theorem bg_log_le_w {L : ℝ} (hL : 1 ≤ L) : Real.log L ≤ (bgW L : ℝ) + 1 := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hw : Real.log L ^ 7 ≤ bgW L := Nat.le_ceil _
  rcases le_or_gt (Real.log L) 1 with h | h
  · have : (0 : ℝ) ≤ bgW L := Nat.cast_nonneg _
    linarith
  · have : Real.log L ≤ Real.log L ^ 7 := le_self_pow₀ h.le (by norm_num)
    linarith

theorem bg_sq_le_of_abs {t K q : ℝ} (hq : 0 ≤ q) (ht : |t| ≤ K * Real.sqrt q) :
    t ^ 2 ≤ K ^ 2 * q := by
  have h0 : 0 ≤ |t| := abs_nonneg t
  calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    _ ≤ (K * Real.sqrt q) ^ 2 := pow_le_pow_left₀ h0 ht 2
    _ = K ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq]

/-! ## The central characteristic function -/

/-- Step 1: replacing the score by `Z + 2μ_*m` costs `2π|θ|(4w + B₀)`. -/
theorem bg_cost_cf {P : Polynomial ℚ} {B₀ W : ℝ} (X : ℝ) (primes : Bool) (t : ℝ) (m : ℕ)
    (hNpos : 0 < (bgSample primes X).card)
    (hclose : ∀ n ∈ bgSample primes X,
      |(bgScore P n : ℝ) - (bgCentralZ P X n + 2 * bgMu * m)| ≤ 4 * W + B₀)
    (hW : 0 ≤ W) (hB₀ : 0 ≤ B₀) :
    ‖bgExpSum P primes X t / ((bgSample primes X).card : ℂ) -
        eR (t * (2 * bgMu * m)) * ((∑ n ∈ bgSample primes X, eR (t * bgCentralZ P X n)) /
          ((bgSample primes X).card : ℂ))‖ ≤ 2 * π * (4 + B₀) * (|t| * (W + 1)) := by
  have e1 : bgExpSum P primes X t / ((bgSample primes X).card : ℂ) -
      eR (t * (2 * bgMu * m)) * ((∑ n ∈ bgSample primes X, eR (t * bgCentralZ P X n)) /
          ((bgSample primes X).card : ℂ)) =
      (∑ n ∈ bgSample primes X, (eR (t * (bgScore P n : ℝ)) -
        eR (t * (bgCentralZ P X n + 2 * bgMu * m)))) / ((bgSample primes X).card : ℂ) := by
    unfold bgExpSum
    rw [mul_div_assoc', Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← bg_eR_add]
    congr 2
    ring
  rw [e1]
  refine bg_avg_le hNpos _ fun n hn => ?_
  refine (bg_norm_eR_sub _ _).trans ?_
  have h := hclose n hn
  rw [← mul_sub, abs_mul]
  have hkey : 4 * W + B₀ ≤ (4 + B₀) * (W + 1) := by nlinarith
  calc 2 * π * (|t| * |(bgScore P n : ℝ) - (bgCentralZ P X n + 2 * bgMu * m)|)
      ≤ 2 * π * (|t| * (4 * W + B₀)) := by gcongr
    _ ≤ 2 * π * (|t| * ((4 + B₀) * (W + 1))) := by gcongr
    _ = 2 * π * (4 + B₀) * (|t| * (W + 1)) := by ring

/-- Step 3: the model characteristic function (cllt:bgcf) against `exp(−4π²v_*mθ²)`. -/
theorem bg_model_gauss {KM ξ K L W t : ℝ} {m : ℕ} {E₁ E₂ E₃ : ℂ} (hKM : 0 ≤ KM) (hξ : 0 < ξ)
    (hξ1 : ξ < 1) (hE₁ : ‖E₁‖ ≤ KM * |t|) (hE₂ : ‖E₂‖ ≤ KM * K ^ 2 * Real.log L * |t|)
    (hE2' : ‖E₂‖ ≤ 1) (hE₃ : ‖E₃‖ ≤ KM * |t| * ξ ^ m)
    (hlogw : Real.log L ≤ W + 1) (hW : 0 ≤ W) :
    ‖(1 + E₁) * Complex.exp (((-(4 * Real.pi ^ 2 * bgVar * m * t ^ 2)) : ℝ) + E₂) + E₃ -
        (Real.exp (-(4 * Real.pi ^ 2 * bgVar * m * t ^ 2)) : ℂ)‖ ≤
      (KM * Real.exp 1 + KM + 2 * KM * K ^ 2) * (|t| * (W + 1)) := by
  have hv := bergmanConstants_holds.2
  set a : ℂ := ((-(4 * π ^ 2 * bgVar * m * t ^ 2) : ℝ) : ℂ) with ha
  have hg : ((Real.exp (-(4 * Real.pi ^ 2 * bgVar * m * t ^ 2)) : ℝ) : ℂ) = Complex.exp a := by
    rw [ha, Complex.ofReal_exp]
  have split : (1 + E₁) * Complex.exp (a + E₂) + E₃ - Complex.exp a =
      E₁ * Complex.exp (a + E₂) + Complex.exp a * (Complex.exp E₂ - 1) + E₃ := by
    rw [Complex.exp_add]; ring
  rw [hg, split]
  have hare : a.re = -(4 * π ^ 2 * bgVar * m * t ^ 2) := by rw [ha, Complex.ofReal_re]
  have hneg : -(4 * π ^ 2 * bgVar * m * t ^ 2) ≤ 0 := by
    have : 0 ≤ 4 * π ^ 2 * bgVar * m * t ^ 2 := by positivity
    linarith
  have hexpa : ‖Complex.exp a‖ ≤ 1 := by
    rw [Complex.norm_exp, hare]; exact Real.exp_le_one_iff.2 hneg
  have hexpa2 : ‖Complex.exp (a + E₂)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Complex.add_re, hare]
    apply Real.exp_le_exp.2
    have := Complex.re_le_norm E₂
    linarith
  have hexp2 : ‖Complex.exp E₂ - 1‖ ≤ 2 * ‖E₂‖ := Complex.norm_exp_sub_one_le hE2'
  have hξm : ξ ^ m ≤ 1 := pow_le_one₀ hξ.le hξ1.le
  have hu : 0 ≤ |t| := abs_nonneg t
  have hE3 : ‖E₃‖ ≤ KM * |t| := by
    calc ‖E₃‖ ≤ KM * |t| * ξ ^ m := hE₃
      _ ≤ KM * |t| * 1 := by gcongr
      _ = KM * |t| := mul_one _
  have hn1 : ‖E₁ * Complex.exp (a + E₂)‖ ≤ KM * |t| * Real.exp 1 := by
    rw [norm_mul]; exact mul_le_mul hE₁ hexpa2 (norm_nonneg _) (by positivity)
  have hn2 : ‖Complex.exp a * (Complex.exp E₂ - 1)‖ ≤ 2 * (KM * K ^ 2 * Real.log L * |t|) := by
    rw [norm_mul]
    calc ‖Complex.exp a‖ * ‖Complex.exp E₂ - 1‖ ≤ 1 * (2 * ‖E₂‖) :=
          mul_le_mul hexpa hexp2 (norm_nonneg _) zero_le_one
      _ ≤ 2 * (KM * K ^ 2 * Real.log L * |t|) := by linarith
  have htri := norm_add₃_le (a := E₁ * Complex.exp (a + E₂))
    (b := Complex.exp a * (Complex.exp E₂ - 1)) (c := E₃)
  have hb1 : KM * |t| * Real.exp 1 ≤ KM * Real.exp 1 * (|t| * (W + 1)) := by
    have : KM * Real.exp 1 * |t| * 1 ≤ KM * Real.exp 1 * |t| * (W + 1) := by
      gcongr; linarith
    linarith
  have hb2 : 2 * (KM * K ^ 2 * Real.log L * |t|) ≤ 2 * KM * K ^ 2 * (|t| * (W + 1)) := by
    have : 2 * KM * K ^ 2 * |t| * Real.log L ≤ 2 * KM * K ^ 2 * |t| * (W + 1) := by gcongr
    linarith
  have hb3 : KM * |t| ≤ KM * (|t| * (W + 1)) := by
    have : KM * |t| * 1 ≤ KM * |t| * (W + 1) := by gcongr; linarith
    linarith
  have hsum : KM * Real.exp 1 * (|t| * (W + 1)) + 2 * KM * K ^ 2 * (|t| * (W + 1)) +
      KM * (|t| * (W + 1)) = (KM * Real.exp 1 + KM + 2 * KM * K ^ 2) * (|t| * (W + 1)) := by
    ring
  linarith

/-- Step 4: the phase `e(2μ_*mθ)` and the Gaussian at `m` against those at `L/2`. -/
theorem bg_phase_gauss {L W t : ℝ} {m : ℕ} (hcount : |L - 2 * m| ≤ 2 * W + 2) (ht1 : |t| ≤ 1)
    (hL : 0 ≤ L) :
    ‖eR (t * (2 * bgMu * m)) * (Real.exp (-(4 * Real.pi ^ 2 * bgVar * m * t ^ 2)) : ℂ) -
        eR (t * bgMu * L) * (Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * t ^ 2)) : ℂ)‖ ≤
      2 * (2 * π * bgMu + 2 * π ^ 2 * bgVar) * (|t| * (W + 1)) := by
  obtain ⟨hμ, hv⟩ := bergmanConstants_holds
  set g₁ : ℝ := Real.exp (-(4 * Real.pi ^ 2 * bgVar * m * t ^ 2)) with hg₁
  set g₂ : ℝ := Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * t ^ 2)) with hg₂
  have split : eR (t * (2 * bgMu * m)) * (g₁ : ℂ) - eR (t * bgMu * L) * (g₂ : ℂ) =
      (eR (t * (2 * bgMu * m)) - eR (t * bgMu * L)) * (g₁ : ℂ) +
        eR (t * bgMu * L) * ((g₁ - g₂ : ℝ) : ℂ) := by push_cast; ring
  rw [split]
  have hg1 : 0 ≤ g₁ := Real.exp_nonneg _
  have hg1' : g₁ ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 4 * π ^ 2 * bgVar * m * t ^ 2 := by positivity
    linarith)
  have h2 : |2 * (m : ℝ) - L| ≤ 2 * W + 2 := by rw [abs_sub_comm]; exact hcount
  have hph : ‖eR (t * (2 * bgMu * m)) - eR (t * bgMu * L)‖ ≤
      2 * π * bgMu * (|t| * (2 * W + 2)) := by
    refine (bg_norm_eR_sub _ _).trans ?_
    have e : t * (2 * bgMu * m) - t * bgMu * L = t * bgMu * (2 * m - L) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos hμ]
    calc 2 * π * (|t| * bgMu * |2 * (m : ℝ) - L|) =
          2 * π * bgMu * (|t| * |2 * (m : ℝ) - L|) := by ring
      _ ≤ 2 * π * bgMu * (|t| * (2 * W + 2)) := by gcongr
  have hga : |g₁ - g₂| ≤ 2 * π ^ 2 * bgVar * (|t| * (2 * W + 2)) := by
    rw [hg₁, hg₂]
    refine (bg_exp_neg_sub (by positivity) (by positivity)).trans ?_
    have e : 4 * π ^ 2 * bgVar * m * t ^ 2 - 2 * π ^ 2 * bgVar * L * t ^ 2 =
        2 * π ^ 2 * bgVar * t ^ 2 * (2 * m - L) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have ht2' : t ^ 2 ≤ |t| := by
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    calc 2 * π ^ 2 * bgVar * t ^ 2 * |2 * (m : ℝ) - L| ≤
        2 * π ^ 2 * bgVar * |t| * (2 * W + 2) := by gcongr
      _ = 2 * π ^ 2 * bgVar * (|t| * (2 * W + 2)) := by ring
  have hn : ‖(eR (t * (2 * bgMu * m)) - eR (t * bgMu * L)) * (g₁ : ℂ) +
        eR (t * bgMu * L) * ((g₁ - g₂ : ℝ) : ℂ)‖ ≤
      ‖eR (t * (2 * bgMu * m)) - eR (t * bgMu * L)‖ * g₁ + |g₁ - g₂| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, bg_eR_norm, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg1]
  have hn2 : ‖eR (t * (2 * bgMu * m)) - eR (t * bgMu * L)‖ * g₁ ≤
      2 * π * bgMu * (|t| * (2 * W + 2)) := by
    calc ‖eR (t * (2 * bgMu * m)) - eR (t * bgMu * L)‖ * g₁ ≤
        2 * π * bgMu * (|t| * (2 * W + 2)) * 1 := by
          have hW2 : 0 ≤ 2 * W + 2 := (abs_nonneg _).trans hcount
          exact mul_le_mul hph hg1' hg1
            (mul_nonneg (mul_nonneg (by positivity) hμ.le) (mul_nonneg (abs_nonneg t) hW2))
      _ = _ := mul_one _
  have hfin : 2 * π * bgMu * (|t| * (2 * W + 2)) + 2 * π ^ 2 * bgVar * (|t| * (2 * W + 2)) =
      2 * (2 * π * bgMu + 2 * π ^ 2 * bgVar) * (|t| * (W + 1)) := by ring
  linarith

/-- Paper, completion of `cllt:bg`:
`E_X e(θS_φ(P(n))) = e(θμ_*L) exp(−2π²v_*Lθ²) + O_K(|θ|(w + 1))` for `|θ| ≤ K√(log L/L)`. -/
theorem bg_cf_central (hC : BergmanCompareStatement) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {K : ℝ} (hK : 0 < K) :
    ∃ A X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ (primes : Bool) (t : ℝ),
      |t| ≤ K * Real.sqrt (Real.log (bgL P X) / bgL P X) →
      ‖bgExpSum P primes X t / (bgSampleSize primes X : ℂ) -
          eR (t * bgMu * bgL P X) *
            (Real.exp (-(2 * Real.pi ^ 2 * bgVar * bgL P X * t ^ 2)) : ℂ)‖ ≤
        A * |t| * ((bgW (bgL P X) : ℝ) + 1) := by
  obtain ⟨A₁, X₁, hX₁2, hcc⟩ := bg_central_apply hC hPint hP1 hlead hK
  obtain ⟨B₀, hB₀, hclose⟩ := bg_score_close hPint
  obtain ⟨CM, ξ, δ, KM, hCM, hξ, hξ1, hδ, hKM, -, hcf⟩ := bgModelMoments_holds
  set μd := min δ 1 with hμd
  have hμd0 : 0 < μd := lt_min hδ one_pos
  have hev : ∀ᶠ L in atTop, 1 ≤ L ∧ 4 * ((bgW L : ℝ) + 1) ≤ L ^ (1 : ℝ) ∧
      K ^ 2 / μd ^ 2 * Real.log L ^ 1 ≤ L ∧ KM ^ 2 * K ^ 6 * Real.log L ^ 3 ≤ L :=
    (eventually_ge_atTop 1).and ((bg_w_le 1 4 one_pos).and
      ((bg_logpow_le 1 _).and (bg_logpow_le 3 _)))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  obtain ⟨X₂, hX₂2, hX₂⟩ := bg_L_large P hP1 L₁
  refine ⟨2 * π * (4 + B₀) + |A₁| + (KM * Real.exp 1 + KM + 2 * KM * K ^ 2) +
      2 * (2 * π * bgMu + 2 * π ^ 2 * bgVar), max X₁ X₂, le_trans hX₁2 (le_max_left _ _),
      fun X hX primes t ht => ?_⟩
  have hX2 : 2 ≤ X := le_trans hX₁2 (le_trans (le_max_left _ _) hX)
  obtain ⟨hL1, hwL, hLδ, hL3⟩ := hL₁ (bgL P X) (hX₂ X (le_trans (le_max_right _ _) hX))
  have hccX := hcc X (le_trans (le_max_left _ _) hX) primes t ht
  have hNpos := bg_sample_pos primes hX2
  have hBC : (bgSampleSize primes X : ℂ) = ((bgSample primes X).card : ℂ) := by
    rw [bgSampleSize, Complex.ofReal_natCast]
  rw [hBC] at hccX ⊢
  have hs1 := bg_cost_cf (P := P) (B₀ := B₀) (W := (bgW (bgL P X) : ℝ)) X primes t
    (bgCentralPairs (bgL P X)).card hNpos (fun n hn => hclose X (by linarith) primes n hn)
    (Nat.cast_nonneg _) hB₀
  rw [Real.rpow_one] at hwL
  rw [pow_one] at hLδ
  generalize hLdef : bgL P X = L at hL1 hwL hLδ hL3 hccX hs1 ht ⊢
  obtain ⟨hm1, hmL⟩ := bg_central_card_bounds hwL
  obtain ⟨hcount, -⟩ := bg_central_count (by linarith : (0 : ℝ) ≤ L)
  generalize hmdef : (bgCentralPairs L).card = m at hm1 hmL hcount hccX hs1
  have hw0 : (0 : ℝ) ≤ bgW L := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogw := bg_log_le_w hL1
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ Real.log L / L := div_nonneg hlog0 hL0.le
  have ht2 : t ^ 2 ≤ K ^ 2 * (Real.log L / L) := bg_sq_le_of_abs hq ht
  have hLt2 : L * t ^ 2 ≤ K ^ 2 * Real.log L := by
    have := mul_le_mul_of_nonneg_left ht2 hL0.le
    rwa [show L * (K ^ 2 * (Real.log L / L)) = K ^ 2 * Real.log L by field_simp] at this
  have htμ : |t| ≤ μd := by
    have h1 : K ^ 2 * Real.log L ≤ μd ^ 2 * L := by
      have := mul_le_mul_of_nonneg_left hLδ (sq_nonneg μd)
      rwa [show μd ^ 2 * (K ^ 2 / μd ^ 2 * Real.log L) = K ^ 2 * Real.log L by
        field_simp] at this
    have h2 : L * t ^ 2 ≤ L * μd ^ 2 := by linarith
    have h3 : t ^ 2 ≤ μd ^ 2 := le_of_mul_le_mul_left h2 hL0
    rw [← sq_abs t] at h3
    exact (pow_le_pow_iff_left₀ (abs_nonneg t) hμd0.le two_ne_zero).1 h3
  have htδ : |t| ≤ δ := htμ.trans (min_le_left _ _)
  have ht1 : |t| ≤ 1 := htμ.trans (min_le_right _ _)
  -- the model error terms
  obtain ⟨E₁, E₂, E₃, hE₁, hE₂, hE₃, hEq⟩ := hcf m t htδ
  have hy : KM * m * |t| ^ 3 ≤ KM * K ^ 2 * Real.log L * |t| := by
    have h1 : (m : ℝ) * t ^ 2 ≤ L * t ^ 2 := mul_le_mul_of_nonneg_right hmL (sq_nonneg t)
    have h2 : (m : ℝ) * |t| ^ 3 ≤ K ^ 2 * Real.log L * |t| := by
      calc (m : ℝ) * |t| ^ 3 = (m * t ^ 2) * |t| := by rw [← sq_abs t]; ring
        _ ≤ (K ^ 2 * Real.log L) * |t| :=
            mul_le_mul_of_nonneg_right (h1.trans hLt2) (abs_nonneg t)
    calc KM * m * |t| ^ 3 = KM * (m * |t| ^ 3) := by ring
      _ ≤ KM * (K ^ 2 * Real.log L * |t|) := mul_le_mul_of_nonneg_left h2 hKM
      _ = KM * K ^ 2 * Real.log L * |t| := by ring
  have hy1 : KM * K ^ 2 * Real.log L * |t| ≤ 1 := by
    have h0 : 0 ≤ KM * K ^ 2 * Real.log L * |t| := by positivity
    have hsq : (KM * K ^ 2 * Real.log L * |t|) ^ 2 ≤ 1 := by
      have e : (KM * K ^ 2 * Real.log L * |t|) ^ 2 =
          KM ^ 2 * K ^ 4 * Real.log L ^ 2 * t ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [e]
      have h1 : KM ^ 2 * K ^ 4 * Real.log L ^ 2 * t ^ 2 ≤
          KM ^ 2 * K ^ 4 * Real.log L ^ 2 * (K ^ 2 * (Real.log L / L)) := by gcongr
      have h2 : KM ^ 2 * K ^ 4 * Real.log L ^ 2 * (K ^ 2 * (Real.log L / L)) =
          KM ^ 2 * K ^ 6 * Real.log L ^ 3 / L := by field_simp
      have h3 : KM ^ 2 * K ^ 6 * Real.log L ^ 3 / L ≤ 1 := (div_le_one hL0).2 hL3
      rw [h2] at h1
      exact h1.trans h3
    exact (pow_le_one_iff_of_nonneg h0 two_ne_zero).1 hsq
  have hE2 : ‖E₂‖ ≤ KM * K ^ 2 * Real.log L * |t| := hE₂.trans hy
  have hs3 := bg_model_gauss hKM hξ hξ1 hE₁ hE2 (hE2.trans hy1) hE₃ hlogw hw0
  rw [← hEq] at hs3
  have hs4 := bg_phase_gauss (W := (bgW L : ℝ)) hcount ht1 hL0.le
  set E := bgModelExpectC m (fun z => eR (t * z)) with hEdef
  set M := (∑ n ∈ bgSample primes X, eR (t * bgCentralZ P X n)) /
    ((bgSample primes X).card : ℂ) with hMdef
  set g₁ : ℂ := (Real.exp (-(4 * Real.pi ^ 2 * bgVar * m * t ^ 2)) : ℂ) with hg₁
  have hs2 : ‖eR (t * (2 * bgMu * m)) * (M - E)‖ ≤ |A₁| * (|t| * (bgW L + 1)) := by
    rw [norm_mul, bg_eR_norm, one_mul]
    have h6 : L ^ (-(6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have h6' : 0 ≤ L ^ (-(6 : ℝ)) := by positivity
    have ht' : |t| ≤ |t| * (bgW L + 1) := le_mul_of_one_le_right (abs_nonneg t) (by linarith)
    calc ‖M - E‖ ≤ A₁ * |t| * L ^ (-(6 : ℝ)) := hccX
      _ ≤ |A₁| * |t| * L ^ (-(6 : ℝ)) := by
          gcongr; exact le_abs_self _
      _ ≤ |A₁| * |t| * 1 := by gcongr
      _ = |A₁| * |t| := mul_one _
      _ ≤ |A₁| * (|t| * (bgW L + 1)) := mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
  have hs3' : ‖eR (t * (2 * bgMu * m)) * (E - g₁)‖ ≤
      (KM * Real.exp 1 + KM + 2 * KM * K ^ 2) * (|t| * (bgW L + 1)) := by
    rw [norm_mul, bg_eR_norm, one_mul]; exact hs3
  have hdec : bgExpSum P primes X t / ((bgSample primes X).card : ℂ) -
      eR (t * bgMu * L) * (Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * t ^ 2)) : ℂ) =
      (bgExpSum P primes X t / ((bgSample primes X).card : ℂ) - eR (t * (2 * bgMu * m)) * M) +
        eR (t * (2 * bgMu * m)) * (M - E) + eR (t * (2 * bgMu * m)) * (E - g₁) +
        (eR (t * (2 * bgMu * m)) * g₁ -
          eR (t * bgMu * L) * (Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * t ^ 2)) : ℂ)) := by
    ring
  rw [hdec]
  refine norm_add₄_le.trans ?_
  have hfin : 2 * π * (4 + B₀) * (|t| * (bgW L + 1)) + |A₁| * (|t| * (bgW L + 1)) +
      (KM * Real.exp 1 + KM + 2 * KM * K ^ 2) * (|t| * (bgW L + 1)) +
      2 * (2 * π * bgMu + 2 * π ^ 2 * bgVar) * (|t| * (bgW L + 1)) =
      (2 * π * (4 + B₀) + |A₁| + (KM * Real.exp 1 + KM + 2 * KM * K ^ 2) +
        2 * (2 * π * bgMu + 2 * π ^ 2 * bgVar)) * |t| * ((bgW L : ℝ) + 1) := by ring
  linarith

/-! ## The normalized large-frequency bound -/

theorem bg_sample_lower (primes : Bool) {X : ℝ} (hX : 3 ≤ X) :
    Real.log 2 / 6 * X / Real.log X ≤ bgSampleSize primes X := by
  set N := ⌊X⌋₊ with hNdef
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hNX' : X < N + 1 := Nat.lt_floor_add_one X
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNhalf : X / 2 ≤ N := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogNX : Real.log N ≤ Real.log X := Real.log_le_log (by linarith) hNX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog23 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
  unfold bgSampleSize bgSample
  split_ifs
  · have hc : ((Finset.Icc 1 N).filter Nat.Prime).card = Targets.primeCount N := by
      rw [Arithmetic.primeCount_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_eq_filter_Icc_one]
    rw [hc]
    refine le_trans ?_ (Arithmetic.primeCount_lower N hN3)
    rw [div_le_div_iff₀ hlogX hlogN]
    have h1 : Real.log 2 / 6 * X * Real.log N ≤ Real.log 2 / 6 * X * Real.log X := by gcongr
    have h2 : Real.log 2 / 6 * X * Real.log X ≤ Real.log 2 / 3 * N * Real.log X := by
      have : Real.log 2 / 6 * X ≤ Real.log 2 / 3 * N := by nlinarith
      exact mul_le_mul_of_nonneg_right this hlogX.le
    linarith
  · rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [div_le_iff₀ hlogX]
    have : Real.log 2 / 6 * X ≤ X / 2 * Real.log X := by nlinarith
    nlinarith

/-- Paper, completion of `cllt:bg`: "After normalization the large-frequency bound is
`O(L⁷ exp(−c'L‖θ‖²))`." -/
theorem bg_large_norm {P : Polynomial ℚ} (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ X : ℝ, 3 ≤ X → ∀ (primes : Bool) (θ : ℝ),
      ‖bgExpSum P primes X θ / (bgSampleSize primes X : ℂ)‖ ≤
        A * bgL P X ^ 7 * Real.exp (-(c * bgL P X * distZ θ ^ 2)) := by
  obtain ⟨c, C, hc, hb⟩ := bergmanLargeFreq_holds P hPint hP1 hlead
  set s : ℝ := (P.natDegree : ℝ) with hs
  have hs1 : (1 : ℝ) ≤ s := by rw [hs]; exact_mod_cast hP1
  set ℓ := Real.log goldenRatio with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos one_lt_goldenRatio
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c * ℓ / s, |C| * (6 / Real.log 2) * 64 * (ℓ / s) ^ 7, by positivity, by positivity,
    fun X hX primes θ => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2X : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
  have hB := bg_sample_lower primes hX
  have hBpos : 0 < bgSampleSize primes X := lt_of_lt_of_le (by positivity) hB
  have hL : bgL P X = s / ℓ * Real.log X := by
    unfold bgL; rw [Real.logb]; ring
  have hE : Real.exp (-(c * ℓ / s * bgL P X * distZ θ ^ 2)) =
      Real.exp (-(c * distZ θ ^ 2 * Real.log X)) := by
    congr 1; rw [hL]; field_simp
  rw [hE, hL, norm_div, Complex.norm_real, Real.norm_of_nonneg hBpos.le, div_le_iff₀ hBpos]
  set Ex := Real.exp (-(c * distZ θ ^ 2 * Real.log X)) with hEx
  have hEx0 : 0 ≤ Ex := Real.exp_nonneg _
  have h2X : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']; linarith
  have hlog2X0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc ‖bgExpSum P primes X θ‖ ≤ C * X * Real.log (2 * X) ^ 6 * Ex := hb X (by linarith) primes θ
    _ ≤ |C| * X * (2 * Real.log X) ^ 6 * Ex := by
        gcongr
        exact le_abs_self C
    _ = |C| * (6 / Real.log 2) * 64 * (ℓ / s) ^ 7 * (s / ℓ * Real.log X) ^ 7 * Ex *
          (Real.log 2 / 6 * X / Real.log X) := by
        field_simp
        ring
    _ ≤ |C| * (6 / Real.log 2) * 64 * (ℓ / s) ^ 7 * (s / ℓ * Real.log X) ^ 7 * Ex *
          bgSampleSize primes X := by gcongr

/-! ## The off-central range -/

/-- On `A₀√(log L/L) < |θ| ≤ 1/2`, with `min(c', 2π²v_*)A₀² ≥ 12`, the normalized sum and the
Gaussian are `O(L^{−5})`, hence `O(|θ|)`. -/
theorem bg_far_bound {c' AL κ A₀ L θ : ℝ} {N : ℂ} (hAL : 0 ≤ AL) (hκc : κ ≤ c')
    (hκv : κ ≤ 2 * π ^ 2 * bgVar) (hκ : 0 < κ) (hA₀1 : 1 ≤ A₀) (hA₀κ : 12 ≤ κ * A₀ ^ 2)
    (hL1 : 1 ≤ L) (hlog1 : 1 ≤ Real.log L) (hθhalf : |θ| ≤ 1 / 2)
    (hsmall : A₀ * Real.sqrt (Real.log L / L) < |θ|)
    (hN : ‖N‖ ≤ AL * L ^ 7 * Real.exp (-(c' * L * distZ θ ^ 2))) :
    ‖N - eR (θ * bgMu * L) * (Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * θ ^ 2)) : ℂ)‖ ≤
      (AL + 1) * |θ| := by
  have hL0 : 0 < L := by linarith
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hd : |θ| ≤ distZ θ := bg_abs_le_distZ hθhalf
  have hq : 0 ≤ Real.log L / L := div_nonneg (by linarith) hL0.le
  have hLθ : A₀ ^ 2 * Real.log L ≤ L * θ ^ 2 := by
    have h1 : (A₀ * Real.sqrt (Real.log L / L)) ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (by positivity) hsmall.le 2
    rw [mul_pow, Real.sq_sqrt hq] at h1
    have := mul_le_mul_of_nonneg_left h1 hL0.le
    rwa [show L * (A₀ ^ 2 * (Real.log L / L)) = A₀ ^ 2 * Real.log L by field_simp] at this
  have h12 : 12 * Real.log L ≤ κ * (L * θ ^ 2) := by
    have : 12 * Real.log L ≤ κ * A₀ ^ 2 * Real.log L :=
      mul_le_mul_of_nonneg_right hA₀κ (by linarith)
    have h2 : κ * (A₀ ^ 2 * Real.log L) ≤ κ * (L * θ ^ 2) :=
      mul_le_mul_of_nonneg_left hLθ hκ.le
    linarith
  have hL12 : Real.exp (-(12 * Real.log L)) = L ^ (-(12 : ℝ)) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  have hexp1 : Real.exp (-(c' * L * distZ θ ^ 2)) ≤ L ^ (-(12 : ℝ)) := by
    rw [← hL12]
    apply Real.exp_le_exp.2
    have hd2 : θ ^ 2 ≤ distZ θ ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ hθ0 hd 2
    have : κ * (L * θ ^ 2) ≤ c' * L * distZ θ ^ 2 := by
      calc κ * (L * θ ^ 2) ≤ c' * (L * θ ^ 2) := by gcongr
        _ ≤ c' * (L * distZ θ ^ 2) := by gcongr; linarith
        _ = c' * L * distZ θ ^ 2 := by ring
    linarith
  have hexp2 : Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * θ ^ 2)) ≤ L ^ (-(12 : ℝ)) := by
    rw [← hL12]
    apply Real.exp_le_exp.2
    have : κ * (L * θ ^ 2) ≤ 2 * Real.pi ^ 2 * bgVar * L * θ ^ 2 := by
      calc κ * (L * θ ^ 2) ≤ 2 * π ^ 2 * bgVar * (L * θ ^ 2) := by gcongr
        _ = 2 * Real.pi ^ 2 * bgVar * L * θ ^ 2 := by ring
    linarith
  have h75 : L ^ (7 : ℕ) * L ^ (-(12 : ℝ)) = L ^ (-(5 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; norm_num
  have h125 : L ^ (-(12 : ℝ)) ≤ L ^ (-(5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h5 : L ^ (-(5 : ℝ)) ≤ |θ| := by
    have h1 : L ^ (-(5 : ℝ)) ≤ L ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : L ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (Real.log L / L) := by
      rw [Real.rpow_neg hL0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
      apply Real.sqrt_le_sqrt
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hlog1 hL0.le
    have h3 : Real.sqrt (Real.log L / L) ≤ A₀ * Real.sqrt (Real.log L / L) := by
      have := Real.sqrt_nonneg (Real.log L / L)
      nlinarith
    linarith
  have hN' : ‖N‖ ≤ AL * L ^ (-(5 : ℝ)) := by
    refine hN.trans ?_
    rw [← h75, mul_assoc]
    gcongr
  have hG : ‖eR (θ * bgMu * L) * (Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * θ ^ 2)) : ℂ)‖ ≤
      L ^ (-(5 : ℝ)) := by
    rw [norm_mul, bg_eR_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hexp2.trans h125
  calc ‖N - eR (θ * bgMu * L) * (Real.exp (-(2 * Real.pi ^ 2 * bgVar * L * θ ^ 2)) : ℂ)‖
      ≤ AL * L ^ (-(5 : ℝ)) + L ^ (-(5 : ℝ)) := (norm_sub_le _ _).trans (add_le_add hN' hG)
    _ = (AL + 1) * L ^ (-(5 : ℝ)) := by ring
    _ ≤ (AL + 1) * |θ| := by gcongr

/-- The choice of `A₀`: `A₀ ≥ 1` and `κA₀² ≥ 12`. -/
theorem bg_A0_choice {κ : ℝ} (hκ : 0 < κ) :
    1 ≤ Real.sqrt (12 / κ) + 1 ∧ 12 ≤ κ * (Real.sqrt (12 / κ) + 1) ^ 2 := by
  have h0 := Real.sqrt_nonneg (12 / κ)
  refine ⟨by linarith, ?_⟩
  have h2 : 12 / κ ≤ (Real.sqrt (12 / κ) + 1) ^ 2 := by
    calc 12 / κ = Real.sqrt (12 / κ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (Real.sqrt (12 / κ) + 1) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  rwa [div_le_iff₀ hκ, mul_comm] at h2

/-! ## The second display -/

/-- Paper: `cllt:bg` (i), second display with zero multiplicative error, from Lemma
`cllt:bgcompare`. -/
theorem bergmanSmallFreqSharp_of_compare (hC : BergmanCompareStatement) :
    BergmanSmallFreqSharpStatement := by
  intro P hPint hP1 hlead η ν hη hην hν
  obtain ⟨c', AL, hc', hAL, hlarge⟩ := bg_large_norm hPint hP1 hlead
  obtain ⟨hμ, hv⟩ := bergmanConstants_holds
  set κ := min c' (2 * π ^ 2 * bgVar) with hκdef
  have hκ : 0 < κ := lt_min hc' (by positivity)
  obtain ⟨hA₀1, hA₀κ⟩ := bg_A0_choice hκ
  set A₀ := Real.sqrt (12 / κ) + 1 with hA₀def
  obtain ⟨A, X₀, hX₀2, hcf⟩ := bg_cf_central hC hPint hP1 hlead (K := A₀) (by positivity)
  have hy : 0 < 1 / 2 - η := by linarith
  have hev : ∀ᶠ L in atTop, 3 ≤ L ∧ 1 ≤ Real.log L ∧ 1 * ((bgW L : ℝ) + 1) ≤ L ^ ν ∧
      L ^ (-(1 / 2 - η)) ∈ Set.Iic (1 / 2 : ℝ) :=
    (eventually_ge_atTop 3).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      ((bg_w_le ν 1 (by linarith)).and
        ((tendsto_rpow_neg_atTop hy).eventually (Iic_mem_nhds (by norm_num)))))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  obtain ⟨X₂, hX₂2, hX₂⟩ := bg_L_large P hP1 L₁
  refine ⟨|A| + AL + 1, max (max X₀ X₂) 3, fun X hX primes θ hθ => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXX₀ : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  obtain ⟨hL3, hlog1, hwν, hhalf⟩ := hL₁ (bgL P X)
    (hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX))
  rw [Set.mem_Iic, show -(1 / 2 - η) = -(1 / 2 : ℝ) + η by ring] at hhalf
  rw [one_mul] at hwν
  have hcfX := hcf X hXX₀ primes θ
  have hlargeX := hlarge X hX3 primes θ
  generalize hLdef : bgL P X = L at hL3 hlog1 hwν hhalf hθ hcfX hlargeX ⊢
  have hL1 : 1 ≤ L := by linarith
  have hLν : 1 ≤ L ^ ν := Real.one_le_rpow hL1 (by linarith)
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  by_cases hsmall : |θ| ≤ A₀ * Real.sqrt (Real.log L / L)
  · refine (hcfX hsmall).trans ?_
    calc A * |θ| * ((bgW L : ℝ) + 1) ≤ |A| * |θ| * L ^ ν := by
          gcongr
          · exact le_abs_self A
      _ ≤ (|A| + AL + 1) * |θ| * L ^ ν := by gcongr; linarith
  · push Not at hsmall
    have h := bg_far_bound hAL (min_le_left _ _) (min_le_right _ _) hκ hA₀1 hA₀κ hL1 hlog1
      (hθ.trans hhalf) hsmall hlargeX
    refine h.trans ?_
    have h1 : (AL + 1) * |θ| ≤ (|A| + AL + 1) * |θ| := by gcongr; linarith [abs_nonneg A]
    have h2 : (|A| + AL + 1) * |θ| * 1 ≤ (|A| + AL + 1) * |θ| * L ^ ν :=
      mul_le_mul_of_nonneg_left hLν (mul_nonneg (by linarith [abs_nonneg A]) hθ0)
    linarith

end GelfondSarnak.LocalLaws
