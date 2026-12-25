import GelfondSarnak.LocalLaws.OstMain
import GelfondSarnak.LocalLaws.OstPhi
import GelfondSarnak.LocalLaws.OstResidue

/-!
# Comparison with Problem 5, part A (tools)

Paper, `cllt:ostrowski-laws`, Paragraph "Comparison with Problem 5": tools for
`OstProblemFiveStatement`.

* the density condition holds for eventually periodic expansions (`ost_density_periodic`),
* the data `P(n) = n`, `b = 0`, `j₀ = 0`, `r_* = s_* = 1` for `d = 1`,
* the power savings `(log L)^n ≤ (n/δ)^n L^δ`,
* all fixed residue laws `Pr(z(n) ≡ w mod m) = 1/m + O(X^{−c_m})` (`ost_residue_law`), from
  (cllt:o-phibound) with `d = 1`,
* the bound `|∑ e(tz(n))| ≪ X^{1−c‖t‖²/2} log³(2X)` (`ost_sum_bound`), from
  Theorem `c:ostrowski-character` and the trivial bound by the geometric mean.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Targets

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### The density condition for eventually periodic expansions -/

theorem ost_periodic_iter {p N : ℕ} (hper : OstEventuallyPeriodic a p N) {i : ℕ} (hi : N ≤ i)
    (m : ℕ) : a (i + m * p) = a i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + (m + 1) * p = (i + m * p) + p by ring, hper.2 _ (by nlinarith), ih]

theorem ost_card_filter_le {P : ℕ → Prop} {inst : DecidablePred P} {M : ℕ}
    (h : ∀ i, M ≤ i → ¬ P i) (n : ℕ) : (@Finset.filter ℕ P inst (range n)).card ≤ M := by
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_range M).le
  rw [Finset.mem_filter, Finset.mem_range] at hi
  rw [Finset.mem_range]
  by_contra hc
  exact h i (by omega) hi.2

theorem ost_card_filter_ge {P : ℕ → Prop} {inst : DecidablePred P} {n : ℕ} (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < n ∧ P i) : s.card ≤ (@Finset.filter ℕ P inst (range n)).card :=
  Finset.card_le_card fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hs i hi).1, (hs i hi).2⟩

theorem ost_posDensity_iff {p N : ℕ} (hper : OstEventuallyPeriodic a p N) (x : ℕ) :
    PosLowerDensity {i | a i = x} ↔ ∀ M, ∃ i, M ≤ i ∧ a i = x := by
  constructor
  · rintro ⟨c, hc, N₀, hN₀⟩ M
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := exists_nat_gt ((M : ℝ) / c)
    have h := hN₀ (max n N₀) (le_max_right _ _)
    have h2 : (n : ℝ) ≤ ((max n N₀ : ℕ) : ℝ) := by exact_mod_cast le_max_left n N₀
    have h3 : c * ((max n N₀ : ℕ) : ℝ) ≤ M :=
      h.trans (by exact_mod_cast ost_card_filter_le (fun i hi => hno i hi) _)
    rw [div_lt_iff₀ hc] at hn
    nlinarith
  · intro hinf
    obtain ⟨i₀, hi₀, hai⟩ := hinf N
    have hp : 1 ≤ p := hper.1
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    refine ⟨1 / (2 * p), by positivity, 2 * (i₀ + p), fun n hn => ?_⟩
    have hinj : ((range ((n - i₀) / p)).image (fun j => i₀ + j * p)).card = (n - i₀) / p := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        have : j₁ * p = j₂ * p := by simpa using h
        exact Nat.eq_of_mul_eq_mul_right (by omega) this), Finset.card_range]
    refine le_trans ?_ (Nat.cast_le.mpr (ost_card_filter_ge
      ((range ((n - i₀) / p)).image (fun j => i₀ + j * p)) fun i hi => ?_))
    rotate_left
    · rw [Finset.mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rw [Finset.mem_range] at hj
      refine ⟨?_, ?_⟩
      · have h1 : (j + 1) * p ≤ (n - i₀) / p * p := Nat.mul_le_mul_right p hj
        have h2 : (n - i₀) / p * p ≤ n - i₀ := Nat.div_mul_le_self _ _
        have h3 : (j + 1) * p = j * p + p := by ring
        omega
      · show a (i₀ + j * p) = x
        rw [ost_periodic_iter hper hi₀, hai]
    rw [hinj]
    have hdm := Nat.div_add_mod (n - i₀) p
    have hml := Nat.mod_lt (n - i₀) (by omega : p > 0)
    have hlt : n < i₀ + p * ((n - i₀) / p) + p := by omega
    have hltR : (n : ℝ) < i₀ + p * (((n - i₀) / p : ℕ) : ℝ) + p := by exact_mod_cast hlt
    have hnR : (2 * ((i₀ : ℝ) + p)) ≤ n := by exact_mod_cast hn
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith

open Classical in
/-- The density condition holds for eventually periodic expansions. -/
theorem ost_density_periodic {p N : ℕ} (hper : OstEventuallyPeriodic a p N) :
    DensityCondition a A := by
  unfold DensityCondition dAlpha
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => ost_posDensity_iff hper x

/-! ### The data `P(n) = n`, `b = 0` -/

theorem ost_intEval_X (n : ℕ) : intEval (Polynomial.X : Polynomial ℚ) n = n := by
  simp [intEval]

theorem ost_X_intValued : IntegerValued (Polynomial.X : Polynomial ℚ) :=
  fun n => ⟨n, by simp⟩

theorem ost_X_natDegree : 1 ≤ (Polynomial.X : Polynomial ℚ).natDegree := by
  rw [Polynomial.natDegree_X]

theorem ost_X_leading : 0 < (Polynomial.X : Polynomial ℚ).leadingCoeff := by
  rw [Polynomial.leadingCoeff_X]; norm_num

theorem ost_score_X (a : ℕ → ℕ) (n : ℕ) : ostScore a (ostV Polynomial.X 0 n) = z a n := by
  simp [ostScore, ostV, ost_intEval_X]

theorem ost_phi_X (a : ℕ → ℕ) (prime : Bool) (X t : ℝ) :
    ostPhi a Polynomial.X 0 prime X t = ostMeanC prime X (fun n => eR (t * (z a n : ℝ))) := by
  unfold ostPhi
  simp only [ost_score_X]

theorem ost_resChoice_one (a : ℕ → ℕ) : ResChoice a 1 0 1 1 :=
  ⟨fun _ _ => by simp, by simp [Int.ModEq], by simp [Int.ModEq]⟩

theorem ost_eR_zero : eR 0 = 1 := by simp [eR]

/-! ### Power savings -/

/-- `(log L)^n ≤ (n/δ)^n L^δ` for `L ≥ 1`. -/
theorem ost_logpow_le {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (n : ℕ) (hn : 1 ≤ n) :
    Real.log L ^ n ≤ ((n : ℝ) / δ) ^ n * L ^ δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := by linarith
  have h1 := Real.log_le_rpow_div hL0 (by positivity : 0 < δ / n)
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have e : L ^ (δ / n) / (δ / n) = (n / δ) * L ^ (δ / n) := by field_simp
  rw [e] at h1
  calc Real.log L ^ n ≤ ((n / δ) * L ^ (δ / n)) ^ n := pow_le_pow_left₀ hlog0 h1 n
    _ = (n / δ) ^ n * (L ^ (δ / n)) ^ n := mul_pow _ _ _
    _ = (n / δ) ^ n * L ^ δ := by
        rw [← Real.rpow_natCast (L ^ (δ / n)), ← Real.rpow_mul hL0, div_mul_cancel₀ δ hn'.ne']

/-- `(log L)^9/L ≤ (9/ε)^9 c^{ε−1} (log X)^{−1+ε}` for `c log X ≤ L`, `ε < 1`. -/
theorem ost_err_nine {L lX c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1) (hL : 1 ≤ L)
    (hlX : 0 < lX) (hcL : c * lX ≤ L) :
    Real.log L ^ 9 / L ≤ (9 / ε) ^ 9 * c ^ (ε - 1) * lX ^ (-1 + ε) := by
  have h1 : Real.log L ^ 9 ≤ (9 / ε) ^ 9 * L ^ ε := by
    have := ost_logpow_le hL hε 9 (by norm_num)
    push_cast at this
    exact this
  have hL0 : 0 < L := by linarith
  have h2 : Real.log L ^ 9 / L ≤ (9 / ε) ^ 9 * L ^ (ε - 1) := by
    rw [Real.rpow_sub_one hL0.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hL0.le
  have h3 : L ^ (ε - 1) ≤ (c * lX) ^ (ε - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hcL (by linarith)
  rw [Real.mul_rpow hc.le hlX.le] at h3
  rw [show -1 + ε = ε - 1 by ring, mul_assoc]
  calc Real.log L ^ 9 / L ≤ (9 / ε) ^ 9 * L ^ (ε - 1) := h2
    _ ≤ (9 / ε) ^ 9 * (c ^ (ε - 1) * lX ^ (ε - 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `(log L)^8 ≤ (8/ν)^8 C^ν (log X)^ν` for `1 ≤ L ≤ C log X`. -/
theorem ost_err_eight {L lX C ν : ℝ} (hν : 0 < ν) (hL : 1 ≤ L) (hLC : L ≤ C * lX)
    (hlX : 0 ≤ lX) : Real.log L ^ 8 ≤ (8 / ν) ^ 8 * C ^ ν * lX ^ ν := by
  have h1 : Real.log L ^ 8 ≤ (8 / ν) ^ 8 * L ^ ν := by
    have := ost_logpow_le hL hν 8 (by norm_num)
    push_cast at this
    exact this
  have hC : 0 ≤ C := by
    by_contra h
    push Not at h
    have : C * lX ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hlX
    linarith
  have h2 : L ^ ν ≤ (C * lX) ^ ν := Real.rpow_le_rpow (by linarith) hLC hν.le
  rw [Real.mul_rpow hC hlX] at h2
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- `L^7 X^{−2κ} ≤ (7C/κ)^7 X^{−κ}` for `0 ≤ L ≤ C log X`, `X ≥ 1`. -/
theorem ost_L7_rpow {L X C κ : ℝ} (hX : 1 ≤ X) (hL0 : 0 ≤ L) (hC : 0 ≤ C)
    (hLC : L ≤ C * Real.log X) (hκ : 0 < κ) :
    L ^ 7 * X ^ (-(2 * κ)) ≤ (C / (κ / 7)) ^ 7 * X ^ (-κ) := by
  have hX0 : 0 < X := by linarith
  have h1 := Real.log_le_rpow_div hX0.le (by positivity : 0 < κ / 7)
  have h2 : L ≤ C / (κ / 7) * X ^ (κ / 7) := by
    calc L ≤ C * Real.log X := hLC
      _ ≤ C * (X ^ (κ / 7) / (κ / 7)) := mul_le_mul_of_nonneg_left h1 hC
      _ = C / (κ / 7) * X ^ (κ / 7) := by ring
  have h3 : L ^ 7 ≤ (C / (κ / 7)) ^ 7 * X ^ κ := by
    calc L ^ 7 ≤ (C / (κ / 7) * X ^ (κ / 7)) ^ 7 := pow_le_pow_left₀ hL0 h2 7
      _ = (C / (κ / 7)) ^ 7 * (X ^ (κ / 7)) ^ 7 := mul_pow _ _ _
      _ = (C / (κ / 7)) ^ 7 * X ^ κ := by
          rw [← Real.rpow_natCast (X ^ (κ / 7)), ← Real.rpow_mul hX0.le]
          norm_num
  have h4 : X ^ κ * X ^ (-(2 * κ)) = X ^ (-κ) := by
    rw [← Real.rpow_add hX0]; ring_nf
  calc L ^ 7 * X ^ (-(2 * κ)) ≤ (C / (κ / 7)) ^ 7 * X ^ κ * X ^ (-(2 * κ)) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (C / (κ / 7)) ^ 7 * X ^ (-κ) := by rw [mul_assoc, h4]

/-! ### Residue laws -/

theorem ost_distZ_div_ge {m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j < m) :
    1 / (m : ℝ) ≤ distZ ((j : ℝ) / m) := by
  unfold distZ
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = round ((j : ℝ) / m) := ⟨_, rfl⟩
  rw [← hr]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hne : (j : ℤ) - m * r ≠ 0 := by
    intro h
    have hdvd : (m : ℤ) ∣ (j : ℤ) := ⟨r, by linarith⟩
    have := Int.le_of_dvd (by omega) hdvd
    omega
  have h1 : (1 : ℝ) ≤ |(((j : ℤ) - m * r : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |(j : ℤ) - m * r| := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : (((j : ℤ) - m * r : ℤ) : ℝ) = m * ((j : ℝ) / m - r) := by
    push_cast
    field_simp
  rw [h2, abs_mul, abs_of_pos hm0] at h1
  rw [div_le_iff₀ hm0]
  linarith

theorem ost_prob_nonneg (prime : Bool) (X : ℝ) (E : ℕ → Prop) : 0 ≤ ostProb prime X E := by
  unfold ostProb; positivity

theorem ost_prob_le_one (prime : Bool) (X : ℝ) (E : ℕ → Prop) : ostProb prime X E ≤ 1 := by
  classical
  unfold ostProb
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_filter_le _ _

/-- The Fourier expansion of a residue law modulo `m' + 1`, the term `j = 0` split off. -/
theorem ost_res_split (prime : Bool) {X : ℝ} (hX : 2 ≤ X) (m' : ℕ) (w : ℤ) :
    ((ostProb prime X (fun n => (z a n : ℤ) ≡ w [ZMOD ((m' + 1 : ℕ) : ℤ)]) : ℝ) : ℂ) -
        1 / ((m' + 1 : ℕ) : ℂ) =
      ((m' + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ range m', eR (-(((j + 1 : ℕ) : ℝ) * w / (m' + 1 : ℕ))) *
        ostMeanC prime X (fun n => eR (((j + 1 : ℕ) : ℝ) * (z a n : ℝ) / (m' + 1 : ℕ)) * 1) := by
  have hexp := ost_res_expand prime X (d := m' + 1) (by omega) (z a) (fun _ => 1) w
  rw [Finset.sum_range_succ'] at hexp
  have hprob := ost_prob_eq_meanC prime X (fun n => (z a n : ℤ) ≡ w [ZMOD ((m' + 1 : ℕ) : ℤ)])
  have h0 : eR (-(((0 : ℕ) : ℝ) * w / (m' + 1 : ℕ))) *
      ostMeanC prime X (fun n => eR (((0 : ℕ) : ℝ) * (z a n : ℝ) / (m' + 1 : ℕ)) * 1) = 1 := by
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ost_eR_zero, one_mul]
    unfold ostMeanC
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self]
    exact_mod_cast (ostSample_card_pos prime hX).ne'
  rw [h0] at hexp
  rw [hprob, ← hexp]
  rw [one_div]
  ring

/-- Paper: Paragraph "Comparison with Problem 5": all fixed residue laws, `d = 1`. -/
theorem ost_residue_law (hb : Bounded a A) (hdens : DensityCondition a A) (hd : dAlpha a A = 1) :
    ∀ m : ℕ, 1 ≤ m → ∃ cm C : ℝ, 0 < cm ∧ ∀ (prime : Bool) (X : ℝ), 2 ≤ X → ∀ w : ℤ,
      |ostProb prime X (fun n => (z a n : ℤ) ≡ w [ZMOD (m : ℤ)]) - 1 / (m : ℝ)| ≤
        C * X ^ (-cm) := by
  intro m hm
  obtain ⟨cφ, Cφ, Xφ, hcφ, hφ⟩ :=
    ostPhiBound_holds a A hb hdens Polynomial.X ost_X_intValued ost_X_natDegree ost_X_leading
  obtain ⟨c₁, C₁, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb 1 le_rfl
  simp only [Polynomial.natDegree_X] at hφ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set κ := cφ / (2 * (m : ℝ) ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set X₂ := max (max Xφ X₁) 3 with hX₂
  set Cm := |Cφ| * (|C₁| / (κ / 7)) ^ 7 with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  refine ⟨κ, Cm + X₂ ^ κ, hκ0, fun prime X hX w => ?_⟩
  have hX0 : 0 < X := by linarith
  have hXκ : 0 ≤ X ^ (-κ) := by positivity
  have hX2κ : 0 ≤ X₂ ^ κ := by
    have : (0 : ℝ) < X₂ := by have : (3 : ℝ) ≤ X₂ := le_max_right _ _; linarith
    positivity
  rcases le_or_gt X₂ X with hXX | hXX
  · -- the main range
    have hXφ : Xφ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXX
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXX
    have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hXX
    obtain ⟨-, -, hlow, hupp⟩ := hcut X hX1
    set L := ostCut a 1 X with hL
    -- the bound for one frequency
    have hone : ∀ j : ℕ, 1 ≤ j → j < m →
        ‖ostMeanC prime X (fun n => eR ((j : ℝ) * (z a n : ℝ) / m) * 1)‖ ≤ Cm * X ^ (-κ) := by
      intro j hj1 hjm
      have hmean : ostMeanC prime X (fun n => eR ((j : ℝ) * (z a n : ℝ) / m) * 1) =
          ostPhi a Polynomial.X 0 prime X ((j : ℝ) / m) := by
        rw [ost_phi_X]
        congr 1
        funext n
        rw [mul_one]
        congr 1
        ring
      rw [hmean]
      have h1 := hφ prime X hXφ 0 ((j : ℝ) / m)
      rw [hd, Nat.cast_one, one_mul] at h1
      have hdist := ost_distZ_div_ge hm hj1 hjm
      have hexp : -(cφ * distZ ((j : ℝ) / m) ^ 2) ≤ -(2 * κ) := by
        have : (1 / (m : ℝ)) ^ 2 ≤ distZ ((j : ℝ) / m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdist 2
        have e : 2 * κ = cφ * (1 / (m : ℝ)) ^ 2 := by
          rw [hκ]; field_simp
        rw [e]
        have := mul_le_mul_of_nonneg_left this hcφ.le
        linarith
      have h2 : X ^ (-(cφ * distZ ((j : ℝ) / m) ^ 2)) ≤ X ^ (-(2 * κ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have hLC : (L : ℝ) ≤ |C₁| * Real.log X := by
        have : C₁ * Real.log X ≤ |C₁| * Real.log X :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))
        linarith
      have h3 := ost_L7_rpow (by linarith : (1 : ℝ) ≤ X) hL0 (abs_nonneg _) hLC hκ0
      calc ‖ostPhi a Polynomial.X 0 prime X ((j : ℝ) / m)‖
          ≤ Cφ * (L : ℝ) ^ 7 * X ^ (-(cφ * distZ ((j : ℝ) / m) ^ 2)) := h1
        _ ≤ |Cφ| * ((L : ℝ) ^ 7 * X ^ (-(cφ * distZ ((j : ℝ) / m) ^ 2))) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)
        _ ≤ |Cφ| * ((L : ℝ) ^ 7 * X ^ (-(2 * κ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
              (abs_nonneg _)
        _ ≤ |Cφ| * ((|C₁| / (κ / 7)) ^ 7 * X ^ (-κ)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = Cm * X ^ (-κ) := by rw [hCm]; ring
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hsplit := ost_res_split (a := a) prime (by linarith : (2 : ℝ) ≤ X) m' w
    have hnorm : |ostProb prime X (fun n => (z a n : ℤ) ≡ w [ZMOD ((m' + 1 : ℕ) : ℤ)]) -
        1 / ((m' + 1 : ℕ) : ℝ)| =
        ‖(((ostProb prime X (fun n => (z a n : ℤ) ≡ w [ZMOD ((m' + 1 : ℕ) : ℤ)]) : ℝ) : ℂ) -
          1 / ((m' + 1 : ℕ) : ℂ))‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    rw [hnorm, hsplit, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ j ∈ range m', eR (-(((j + 1 : ℕ) : ℝ) * w / (m' + 1 : ℕ))) *
        ostMeanC prime X (fun n => eR (((j + 1 : ℕ) : ℝ) * (z a n : ℝ) / (m' + 1 : ℕ)) * 1)‖ ≤
        m' * (Cm * X ^ (-κ)) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ j ∈ range m', ‖eR (-(((j + 1 : ℕ) : ℝ) * w / (m' + 1 : ℕ))) *
          ostMeanC prime X (fun n => eR (((j + 1 : ℕ) : ℝ) * (z a n : ℝ) / (m' + 1 : ℕ)) * 1)‖ ≤
          Cm * X ^ (-κ) := by
        intro j hj
        rw [norm_mul, cchar_norm_eR, one_mul]
        exact hone (j + 1) (by omega) (by rw [Finset.mem_range] at hj; omega)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
    have hle : ((m' + 1 : ℕ) : ℝ)⁻¹ * (m' * (Cm * X ^ (-κ))) ≤ Cm * X ^ (-κ) := by
      rw [← mul_assoc]
      have : ((m' + 1 : ℕ) : ℝ)⁻¹ * m' ≤ 1 := by
        rw [inv_mul_le_iff₀ hm1]; push_cast; linarith
      have h0 : 0 ≤ Cm * X ^ (-κ) := by positivity
      nlinarith
    calc ((m' + 1 : ℕ) : ℝ)⁻¹ * ‖∑ j ∈ range m', eR (-(((j + 1 : ℕ) : ℝ) * w / (m' + 1 : ℕ))) *
          ostMeanC prime X (fun n => eR (((j + 1 : ℕ) : ℝ) * (z a n : ℝ) / (m' + 1 : ℕ)) * 1)‖
        ≤ ((m' + 1 : ℕ) : ℝ)⁻¹ * (m' * (Cm * X ^ (-κ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ Cm * X ^ (-κ) := hle
      _ ≤ (Cm + X₂ ^ κ) * X ^ (-κ) := by nlinarith
  · -- `2 ≤ X < X₂`: the trivial bound
    have hX₂0 : 0 < X₂ := by linarith
    have h1 : |ostProb prime X (fun n => (z a n : ℤ) ≡ w [ZMOD (m : ℤ)]) - 1 / (m : ℝ)| ≤ 1 := by
      have := ost_prob_nonneg prime X (fun n => (z a n : ℤ) ≡ w [ZMOD (m : ℤ)])
      have := ost_prob_le_one prime X (fun n => (z a n : ℤ) ≡ w [ZMOD (m : ℤ)])
      have : 0 < 1 / (m : ℝ) := by positivity
      have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hmR
      rw [abs_le]; constructor <;> linarith
    have h2 : X₂ ^ (-κ) ≤ X ^ (-κ) := Real.rpow_le_rpow_of_nonpos hX0 hXX.le (by linarith)
    have h3 : X₂ ^ κ * X₂ ^ (-κ) = 1 := by
      rw [← Real.rpow_add hX₂0, add_neg_cancel, Real.rpow_zero]
    have h4 : 1 ≤ X₂ ^ κ * X ^ (-κ) := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hX2κ
    nlinarith

/-! ### The exponential sum -/

theorem ost_sample_card_le (prime : Bool) (X : ℝ) : (ostSample prime X).card ≤ ⌊X⌋₊ := by
  have : (ostSample prime X).card ≤ (Icc 1 ⌊X⌋₊).card := by
    apply Finset.card_le_card
    cases prime <;> simp [ostSample, Finset.filter_subset]
  simpa using this

/-- Paper: Paragraph "Comparison with Problem 5": "The first bound of the exponential-sum
assertion follows from Theorem `c:ostrowski-character`, interpolating its right side with `O(X)`
by the geometric mean". -/
theorem ost_sum_bound (hb : Bounded a A) (hdens : DensityCondition a A) (hd : dAlpha a A = 1) :
    ∃ c C : ℝ, 0 < c ∧ ∀ (prime : Bool) (X : ℝ), 2 ≤ X → ∀ t : ℝ,
      ‖∑ n ∈ ostSample prime X, eR (t * (z a n : ℝ))‖ ≤
        C * X ^ (1 - c * distZ t ^ 2 / 2) * Real.log (2 * X) ^ 3 := by
  obtain ⟨c₂, hc₂, C, hC0, hchar⟩ :=
    ostrowskiCharacter_holds a A hb hdens Polynomial.X ost_X_intValued ost_X_natDegree
      ost_X_leading {0} (by simp) (fun _ => by simp) 0
  refine ⟨c₂, Real.sqrt C, hc₂, fun prime X hX t => ?_⟩
  have hX0 : 0 < X := by linarith
  have hbnd := hchar X hX (ostWeight prime) (ostFullCut X) le_rfl le_rfl
    (fun _ => 0) (fun _ => t) 0 (by simp) 0 (by simp)
  simp only [Polynomial.eval_zero, zero_add, Finset.sum_singleton, add_zero, Nat.cast_zero]
    at hbnd
  rw [ost_sample_sum prime hX0.le, hd, Nat.cast_one, one_mul] at hbnd
  have hS : ∑ n ∈ ostSample prime X, eR (t * (costxScore a (intEval Polynomial.X n) : ℝ)) =
      ∑ n ∈ ostSample prime X, eR (t * (z a n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [costxScore, costsScore, ost_intEval_X]
  rw [hS] at hbnd
  obtain ⟨S, hSdef⟩ : ∃ S, S = ‖∑ n ∈ ostSample prime X, eR (t * (z a n : ℝ))‖ := ⟨_, rfl⟩
  rw [← hSdef] at hbnd ⊢
  have hS0 : 0 ≤ S := by rw [hSdef]; exact norm_nonneg _
  have htriv : S ≤ X := by
    rw [hSdef]
    refine (norm_sum_le _ _).trans ?_
    simp only [cchar_norm_eR, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ((ostSample prime X).card : ℝ) ≤ ⌊X⌋₊ := by
      exact_mod_cast ost_sample_card_le prime X
    exact h1.trans (Nat.floor_le hX0.le)
  set δ := distZ t
  obtain ⟨E, hEdef⟩ : ∃ E, E = X ^ (-(c₂ * δ ^ 2 / 2)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hE2 : X ^ (-(c₂ * δ ^ 2)) = E * E := by
    rw [hEdef, ← Real.rpow_add hX0]; ring_nf
  have hE1 : X ^ (1 - c₂ * δ ^ 2 / 2) = X * E := by
    rw [hEdef, show 1 - c₂ * δ ^ 2 / 2 = 1 + -(c₂ * δ ^ 2 / 2) by ring, Real.rpow_add hX0,
      Real.rpow_one]
  rw [hE2] at hbnd
  rw [hE1]
  set lg := Real.log (2 * X)
  have hlg : 0 ≤ lg := Real.log_nonneg (by linarith)
  have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC0
  have hR0 : 0 ≤ Real.sqrt C * (X * E) * lg ^ 3 := by positivity
  have hS2 : S ^ 2 ≤ (Real.sqrt C * (X * E) * lg ^ 3) ^ 2 := by
    have e : (Real.sqrt C * (X * E) * lg ^ 3) ^ 2 = X * (C * X * lg ^ 6 * (E * E)) := by
      rw [show (Real.sqrt C * (X * E) * lg ^ 3) ^ 2 =
        Real.sqrt C ^ 2 * (X * (X * lg ^ 6 * (E * E))) by ring, hsq]
      ring
    rw [e]
    calc S ^ 2 = S * S := by ring
      _ ≤ X * (C * X * lg ^ 6 * (E * E)) := mul_le_mul htriv hbnd hS0 hX0.le
  nlinarith [sq_nonneg (S - Real.sqrt C * (X * E) * lg ^ 3)]

end GelfondSarnak.LocalLaws
