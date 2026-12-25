import GelfondSarnak.Morphic.ExpProfile

/-!
# Retained exponential tiles

Paper, Appendix E, proof of Lemma `d:exponential-phase`, second paragraph: "A retained tile of
length `l` and start `A` has `(A+r)^{it} = A^{it} exp(i(tl/A)r/l) + O_{R,K,δ}(s/N)`. Its frequency
has modulus between `R` and `KR/δ`, and all retained levels tend to infinity uniformly. The
profile convergence therefore bounds the upper normalized sum by
`max_b sup_{|y|≥R} |∫_0^1 e^{iyx} dρ_b(x)|`. This tends to zero with `R` by the Riemann–Lebesgue
lemma, since the profiles have bounded densities and form a finite list."

Results:
* `norm_phaseSum_sub_fourier_le`: the Taylor step;
* `exists_expDecay`: the uniform Riemann–Lebesgue bound over the exponential letters;
* `retained_phase`: the phase bound for tiles of length in `[Rs, KRs]`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset Complex

/-- `|log(1+x) − x| ≤ x²` for `x ≥ 0`. -/
theorem abs_log_one_add_sub_le {x : ℝ} (hx : 0 ≤ x) : |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)
    linarith
  have h2 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos (by linarith)
  have h3 : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    have hx1 : (0 : ℝ) < 1 + x := by linarith
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [this, le_div_iff₀ hx1]
    nlinarith [pow_nonneg hx 3]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x]

/-- The Taylor step: on a word of length `l` placed at `A > 0`,
`∑ w_r (A+r)^{it} = A^{it} l Φ_w(tl/A) + O(l |t| (l/A)²)`. -/
theorem norm_phaseSum_sub_fourier_le (t A : ℝ) (hA : 0 < A) {w : List ℂ}
    (hw : ∀ z ∈ w, ‖z‖ ≤ 1) (hl : w ≠ []) :
    ‖phaseSum t A w - phase t A * ((w.length : ℂ) * fourierMean w (t * w.length / A))‖ ≤
      w.length * (|t| * ((w.length : ℝ) / A) ^ 2) := by
  have hl0 : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hl
  have hfm : phase t A * ((w.length : ℂ) * fourierMean w (t * w.length / A)) =
      ∑ r ∈ range w.length, w.getD r 0 * (phase t A * exp (((t * r / A : ℝ) : ℂ) * I)) := by
    unfold fourierMean
    rw [mul_div_cancel₀ _ (by exact_mod_cast hl0.ne' : (w.length : ℂ) ≠ 0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : t * w.length / A * r / w.length = t * r / A := by field_simp
    rw [this]
    ring
  rw [hfm, phaseSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ range w.length, ‖w.getD r 0 * phase t (A + r) -
      w.getD r 0 * (phase t A * exp (((t * r / A : ℝ) : ℂ) * I))‖ ≤
        |t| * ((w.length : ℝ) / A) ^ 2 := by
    intro r hr
    have hr' : (r : ℝ) ≤ w.length := by exact_mod_cast (Finset.mem_range.mp hr).le
    rw [← mul_sub, norm_mul]
    have hph : phase t A * exp (((t * r / A : ℝ) : ℂ) * I) =
        exp (((t * Real.log A + t * r / A : ℝ) : ℂ) * I) := by
      unfold phase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hph]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_getD_le hw r)).trans ?_
    unfold phase
    refine (norm_cexp_sub_le _ _).trans ?_
    have hx : 0 ≤ (r : ℝ) / A := by positivity
    have hlog : Real.log (A + r) = Real.log A + Real.log (1 + r / A) := by
      rw [← Real.log_mul hA.ne' (by positivity)]
      congr 1
      field_simp
    rw [hlog, show t * (Real.log A + Real.log (1 + r / A)) - (t * Real.log A + t * r / A) =
      t * (Real.log (1 + r / A) - r / A) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_log_one_add_sub_le hx).trans ?_) (abs_nonneg t)
    have : (r : ℝ) / A ≤ w.length / A := div_le_div_of_nonneg_right hr' hA.le
    exact pow_le_pow_left₀ hx this 2
  refine (Finset.sum_le_sum hterm).trans ?_
  simp

/-! ### Exponential letters -/

namespace MorphicPresentation

variable {Q : MorphicPresentation}

/-- An exponential letter has a growth type with rate `λ > 1`. -/
theorem exists_expType (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) {b : Q.Letter} (hb : ¬ Q.IsPolyLetter b) :
    ∃ lam : ℝ, 1 < lam ∧ ∃ d : ℕ, ∃ κ : ℝ, 0 < κ ∧
      GrowthLim (fun j => (Q.tileLength j b : ℝ)) d lam κ := by
  obtain ⟨lam, hlam, d, κ, hκ, hgb⟩ := exists_growthLim hPF hne hcl b
  refine ⟨lam, ?_, d, κ, hκ, hgb⟩
  have h1 : 1 ≤ lam := hgb.one_le_lam hlam fun j => by
    exact_mod_cast one_le_tileLength hne j b
  rcases h1.lt_or_eq with h | h
  · exact h
  · subst h
    exact absurd (isPolyLetter_of_growthLim_one hgb) hb

/-- The uniform Riemann–Lebesgue bound: for every `η > 0` there is `R₀` such that for every
`Y`, eventually every complete word of every exponential letter has `|Φ(y)| ≤ η` on
`R₀ ≤ |y| ≤ Y`. -/
theorem exists_expDecay (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, ∀ Y : ℝ, ∀ᶠ n in atTop, ∀ c : Q.Letter, ¬ Q.IsPolyLetter c →
      ∀ y : ℝ, R₀ ≤ |y| → |y| ≤ Y → ‖fourierMean (Q.tile n c) y‖ ≤ η := by
  classical
  have key : ∀ c : Q.Letter, ∃ R : ℝ, ∀ Y : ℝ, ∀ᶠ n in atTop, ¬ Q.IsPolyLetter c →
      ∀ y : ℝ, R ≤ |y| → |y| ≤ Y → ‖fourierMean (Q.tile n c) y‖ ≤ η := by
    intro c
    by_cases hc : Q.IsPolyLetter c
    · exact ⟨0, fun Y => Eventually.of_forall fun n h => absurd hc h⟩
    obtain ⟨G, hG⟩ := exists_expProfile hPF hne hcl hob c hc
    obtain ⟨lam, hlam1, d, κ, hκ, hgc⟩ := exists_expType hPF hne hcl hc
    have hlen : Tendsto (fun n => ((Q.tile n c).length : ℝ)) atTop atTop :=
      hgc.tendsto_atTop hlam1 hκ
    obtain ⟨hLip, hconv⟩ := profile_limit (fun n => mem_tile_norm_le Q hob n c)
      (fun n => tile_ne_nil Q hne n c) hlen hG
    obtain ⟨R, hR⟩ := hLip.decay (η / 2) (by positivity)
    refine ⟨R, fun Y => ?_⟩
    filter_upwards [hconv Y (η / 2) (by positivity)] with n hn _ y hy1 hy2
    have e1 := hn y hy2
    have e2 := hR y hy1
    calc ‖fourierMean (Q.tile n c) y‖
        = ‖(fourierMean (Q.tile n c) y - profileFourier G y) + profileFourier G y‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖fourierMean (Q.tile n c) y - profileFourier G y‖ + ‖profileFourier G y‖ :=
          norm_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add e1 e2
      _ = η := by ring
  choose R hR using key
  refine ⟨∑ c, |R c|, fun Y => ?_⟩
  filter_upwards [Filter.eventually_all.mpr fun c => hR c Y] with n hn c hc y hy1 hy2
  have hRc : R c ≤ ∑ c, |R c| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun c => |R c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c))
  exact hn c hc y (hRc.trans hy1) hy2

end MorphicPresentation

/-- Along scale data, `s = N/|t| → ∞`. -/
theorem ScaleSeq.tendsto_s {N : ℕ → ℕ} {t : ℕ → ℝ} (h : ScaleSeq N t) :
    Tendsto (fun j => (N j : ℝ) / |t j|) atTop atTop := by
  obtain ⟨hN, ht, htN⟩ := h
  have hpos : ∀ᶠ j in atTop, 0 < |t j| / N j := by
    filter_upwards [ht.eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop.comp hN).eventually_gt_atTop (0 : ℝ)] with j h1 h2
    exact div_pos h1 h2
  have h0 : Tendsto (fun j => |t j| / N j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htN, hpos⟩
  refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
  filter_upwards [hpos] with j _
  simp [Function.comp_apply, inv_div]

namespace MorphicPresentation

variable {Q : MorphicPresentation}

/-- Paper, Appendix E, proof of Lemma `d:exponential-phase`, retained tiles: for every `η > 0`
there is `R₀` such that for all `R ≥ R₀` and `K ≥ 1`, eventually every complete word of an
exponential letter with length in `[Rs, KRs]` has phase sum at most `ηL` in every admissible
placement. -/
theorem retained_phase (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) {δ : ℝ} (hδ : 0 < δ) {N : ℕ → ℕ}
    {t : ℕ → ℝ} (hNt : ScaleSeq N t) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ K : ℝ, 1 ≤ K → ∀ᶠ j in atTop,
      ∀ c : Q.Letter, ¬ Q.IsPolyLetter c → ∀ i : ℕ,
        R * ((N j : ℝ) / |t j|) ≤ Q.tileLength i c →
        (Q.tileLength i c : ℝ) ≤ K * R * ((N j : ℝ) / |t j|) →
          PhaseBound (t j) δ (N j) (η * Q.tileLength i c) (Q.tile i c) := by
  classical
  obtain ⟨R₁, hR₁⟩ := exists_expDecay hPF hne hcl hob (η / 2) (by positivity)
  refine ⟨|R₁| + 1, by positivity, fun R hR K hK => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (hR₁ (K * R / δ))
  set Lmax : ℝ := ∑ i ∈ range n0, ∑ c, (Q.tileLength i c : ℝ) with hLmax
  have hsmall : ∀ i < n0, ∀ c, (Q.tileLength i c : ℝ) ≤ Lmax := fun i hi c =>
    (Finset.single_le_sum (f := fun c => (Q.tileLength i c : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun i => ∑ c, (Q.tileLength i c : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hi))
  have hsT := hNt.tendsto_s
  obtain ⟨hN, ht, htN⟩ := hNt
  filter_upwards [hsT.eventually_gt_atTop (Lmax / R),
    ht.eventually_ge_atTop (2 * (K * R / δ) ^ 2 / η + 1),
    (tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop (1 : ℝ)]
    with j hsj htj hNj c hc i hlo hhi
  simp only [Function.comp_apply] at hNj
  set s : ℝ := (N j : ℝ) / |t j| with hs
  set L : ℝ := (Q.tileLength i c : ℝ) with hL
  have ht0 : 0 < |t j| := lt_of_lt_of_le (by positivity) htj
  have hRs : Lmax < R * s := by
    rw [div_lt_iff₀ hR0] at hsj
    linarith
  have hi : n0 ≤ i := by
    by_contra h
    push Not at h
    have := hsmall i h c
    linarith
  have hL1 : (1 : ℝ) ≤ L := by rw [hL]; exact_mod_cast one_le_tileLength hne i c
  intro A hA1 hA2
  have hlen : ((Q.tile i c).length : ℝ) = L := rfl
  rw [hlen] at hA2
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hAN : A ≤ N j := by linarith
  have hts : |t j| * s = N j := by rw [hs]; field_simp
  -- the frequency range
  set y : ℝ := t j * L / A with hy
  have hyabs : |y| = |t j| * L / A := by
    rw [hy, abs_div, abs_mul, abs_of_pos hA, abs_of_pos (by linarith : (0 : ℝ) < L)]
  have hylo : R₁ ≤ |y| := by
    rw [hyabs, le_div_iff₀ hA]
    have h1 : |t j| * (R * s) ≤ |t j| * L := mul_le_mul_of_nonneg_left hlo ht0.le
    have h2 : |t j| * (R * s) = R * N j := by rw [← hts]; ring
    have h3 : R₁ * A ≤ R * A := mul_le_mul_of_nonneg_right ((le_abs_self R₁).trans
      (by linarith)) hA.le
    have h4 : R * A ≤ R * N j := mul_le_mul_of_nonneg_left hAN hR0.le
    linarith
  have hyhi : |y| ≤ K * R / δ := by
    rw [hyabs, div_le_iff₀ hA]
    have h1 : |t j| * L ≤ |t j| * (K * R * s) := mul_le_mul_of_nonneg_left hhi ht0.le
    have h2 : |t j| * (K * R * s) = K * R * N j := by rw [← hts]; ring
    have h3 : K * R / δ * (δ * N j) ≤ K * R / δ * A :=
      mul_le_mul_of_nonneg_left hA1 (by positivity)
    have h4 : K * R / δ * (δ * N j) = K * R * N j := by field_simp
    linarith
  have hF := hn0 i hi c hc y hylo hyhi
  -- the Taylor error
  have hLA : L / A ≤ K * R / (δ * |t j|) := by
    rw [div_le_div_iff₀ hA (by positivity)]
    have h1 : L * (δ * |t j|) ≤ K * R * s * (δ * |t j|) :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    have h2 : K * R * s * (δ * |t j|) = K * R * (δ * N j) := by rw [← hts]; ring
    have h3 : K * R * (δ * N j) ≤ K * R * A := mul_le_mul_of_nonneg_left hA1 (by positivity)
    linarith
  have herr : |t j| * (L / A) ^ 2 ≤ η / 2 := by
    have h0 : 0 ≤ L / A := by positivity
    have h1 : (L / A) ^ 2 ≤ (K * R / (δ * |t j|)) ^ 2 := pow_le_pow_left₀ h0 hLA 2
    have h2 : |t j| * (K * R / (δ * |t j|)) ^ 2 = (K * R / δ) ^ 2 / |t j| := by
      field_simp
    have h3 : (K * R / δ) ^ 2 / |t j| ≤ η / 2 := by
      rw [div_le_iff₀ ht0]
      have : 2 * (K * R / δ) ^ 2 / η * η = 2 * (K * R / δ) ^ 2 := by field_simp
      nlinarith
    calc |t j| * (L / A) ^ 2 ≤ |t j| * (K * R / (δ * |t j|)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 ht0.le
      _ ≤ η / 2 := by rw [h2]; exact h3
  have hT := norm_phaseSum_sub_fourier_le (t j) A hA (mem_tile_norm_le Q hob i c)
    (tile_ne_nil Q hne i c)
  rw [hlen] at hT
  have hmain : ‖phase (t j) A * ((L : ℂ) * fourierMean (Q.tile i c) y)‖ ≤ L * (η / 2) := by
    rw [norm_mul, norm_phase, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < L)]
    exact mul_le_mul_of_nonneg_left hF (by linarith)
  have hlenC : ((Q.tile i c).length : ℂ) = (L : ℂ) := by rw [← hlen]; push_cast; rfl
  rw [hlenC] at hT
  calc ‖phaseSum (t j) A (Q.tile i c)‖
      = ‖(phaseSum (t j) A (Q.tile i c) - phase (t j) A * ((L : ℂ) * fourierMean (Q.tile i c) y)) +
          phase (t j) A * ((L : ℂ) * fourierMean (Q.tile i c) y)‖ := by rw [sub_add_cancel]
    _ ≤ L * (|t j| * (L / A) ^ 2) + L * (η / 2) := (norm_add_le _ _).trans (add_le_add hT hmain)
    _ ≤ L * (η / 2) + L * (η / 2) := by
        gcongr
    _ = η * L := by ring

end MorphicPresentation

end

end GelfondSarnak.Morphic
