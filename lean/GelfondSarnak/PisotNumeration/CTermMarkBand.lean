import GelfondSarnak.PisotNumeration.CTermMarkWeyl
import GelfondSarnak.PisotNumeration.CTermPoly

/-!
# Separated trials in a band of levels

Paper, Lemma `c:marker-failure` (proof).  With `G`-separated levels `h_i = h₀ + Gi`, `i < T`,
the joint frequency `λ_F = ∑_i ξ(F_i)β^{−h_i}` of a nonzero family is dominated by its lowest
nonzero level (geometric dominance, `β^G ≫ M_ξ/μ_ξ`):
`(μ/2)β^{−(h₀+GT)} ≤ |λ_F| ≤ 2M β^{−h₀}`.  The Weyl bound for `θ = λ_F/c` then gives the
number of `n ≤ N` whose input `(P(n) + b)/c` fails all `T` trials:

`≤ q^T N + 3^T C N (β^{−κh₀} + N^{−κ})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

/-- Geometric dominance of the lowest nonzero term. -/
theorem cterm_geom_lower {𝕜 : Type*} [NormedField 𝕜] (a : ℕ → 𝕜) (T : ℕ) (ρ : 𝕜)
    {μ Mx : ℝ} (hρ1 : ‖ρ‖ < 1) (hdom : Mx * ‖ρ‖ / (1 - ‖ρ‖) ≤ μ / 2)
    (hMx : ∀ i, ‖a i‖ ≤ Mx) {i0 : ℕ} (hi0 : i0 < T) (hμ : μ ≤ ‖a i0‖)
    (hz : ∀ i < i0, a i = 0) :
    μ / 2 * ‖ρ‖ ^ i0 ≤ ‖∑ i ∈ range T, a i * ρ ^ i‖ := by
  have hr0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have hsplit : ∑ i ∈ range T, a i * ρ ^ i =
      a i0 * ρ ^ i0 + ∑ i ∈ Ico (i0 + 1) T, a i * ρ ^ i := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le i0) hi0.le,
      sum_eq_zero (fun i hi => by rw [hz i (mem_Ico.1 hi).2, zero_mul]), zero_add,
      sum_eq_sum_Ico_succ_bot hi0]
  have htail : ‖∑ i ∈ Ico (i0 + 1) T, a i * ρ ^ i‖ ≤ Mx * (‖ρ‖ ^ (i0 + 1) / (1 - ‖ρ‖)) := by
    refine (norm_sum_le _ _).trans ?_
    have hMx0 : 0 ≤ Mx := (norm_nonneg _).trans (hMx 0)
    calc ∑ i ∈ Ico (i0 + 1) T, ‖a i * ρ ^ i‖ ≤ ∑ i ∈ Ico (i0 + 1) T, Mx * ‖ρ‖ ^ i := by
          refine sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (hMx i) (pow_nonneg hr0 _)
      _ = Mx * ∑ i ∈ Ico (i0 + 1) T, ‖ρ‖ ^ i := by rw [mul_sum]
      _ ≤ Mx * (‖ρ‖ ^ (i0 + 1) / (1 - ‖ρ‖)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hρ1) hMx0
  have hkey : Mx * (‖ρ‖ ^ (i0 + 1) / (1 - ‖ρ‖)) ≤ μ / 2 * ‖ρ‖ ^ i0 := by
    have : Mx * (‖ρ‖ ^ (i0 + 1) / (1 - ‖ρ‖)) = (Mx * ‖ρ‖ / (1 - ‖ρ‖)) * ‖ρ‖ ^ i0 := by
      rw [pow_succ]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hdom (pow_nonneg hr0 _)
  rw [hsplit]
  have h1 : ‖a i0 * ρ ^ i0‖ ≤ ‖a i0 * ρ ^ i0 + ∑ i ∈ Ico (i0 + 1) T, a i * ρ ^ i‖ +
      ‖∑ i ∈ Ico (i0 + 1) T, a i * ρ ^ i‖ := by
    have := norm_sub_le (a i0 * ρ ^ i0 + ∑ i ∈ Ico (i0 + 1) T, a i * ρ ^ i)
      (∑ i ∈ Ico (i0 + 1) T, a i * ρ ^ i)
    rwa [add_sub_cancel_right] at this
  rw [norm_mul, norm_pow] at h1
  have h2 : μ * ‖ρ‖ ^ i0 ≤ ‖a i0‖ * ‖ρ‖ ^ i0 := mul_le_mul_of_nonneg_right hμ (pow_nonneg hr0 _)
  linarith

/-- The upper bound for a geometric sum with bounded coefficients. -/
theorem cterm_geom_upper {𝕜 : Type*} [NormedField 𝕜] (a : ℕ → 𝕜) (T : ℕ) (ρ : 𝕜) {Mx : ℝ}
    (hρ1 : ‖ρ‖ < 1) (hMx : ∀ i, ‖a i‖ ≤ Mx) :
    ‖∑ i ∈ range T, a i * ρ ^ i‖ ≤ Mx / (1 - ‖ρ‖) := by
  have hr0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have hMx0 : 0 ≤ Mx := (norm_nonneg _).trans (hMx 0)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range T, ‖a i * ρ ^ i‖ ≤ ∑ i ∈ range T, Mx * ‖ρ‖ ^ i := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (hMx i) (pow_nonneg hr0 _)
    _ = Mx * ∑ i ∈ range T, ‖ρ‖ ^ i := by rw [mul_sum]
    _ ≤ Mx * (‖ρ‖ ^ 0 / (1 - ‖ρ‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hMx0
        rw [range_eq_Ico]
        exact geom_sum_Ico_le_of_lt_one hr0 hρ1
    _ = Mx / (1 - ‖ρ‖) := by rw [pow_zero]; ring

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The levels `h₀ + Gi`. -/
def ctermLev (h0 G : ℕ) {T : ℕ} : Fin T → ℕ := fun i => h0 + G * (i : ℕ)

/-- Paper: c:marker-failure (proof). Geometric dominance for `G`-separated levels. -/
theorem cterm_lam_bounds (hβ : 1 < β) (m : ℕ) : ∃ (G0 : ℕ) (μ Mx : ℝ), 1 ≤ G0 ∧ 0 < μ ∧ 0 ≤ Mx ∧
    ∀ G, G0 ≤ G → ∀ (h0 T : ℕ) (F : Fin T → Fin (dimP β) → ℤ), (∀ i k, |F i k| ≤ m) → F ≠ 0 →
      μ / 2 * (β ^ (h0 + G * T))⁻¹ ≤ |ctermLam β (ctermLev h0 G) F| ∧
        |ctermLam β (ctermLev h0 G) F| ≤ 2 * Mx * (β ^ h0)⁻¹ := by
  obtain ⟨μ, Mx, hμ, hMx, hb⟩ := exists_xiF_bounds (β := β) m
  obtain ⟨G0, hG0⟩ := pow_unbounded_of_one_lt (4 * Mx / μ + 2) hβ
  have hβ0 : 0 < β := by linarith
  have hG1 : 1 ≤ G0 := by
    rcases Nat.eq_zero_or_pos G0 with h | h
    · subst h; rw [pow_zero] at hG0
      have : 0 ≤ 4 * Mx / μ := by positivity
      linarith
    · exact h
  refine ⟨G0, μ, Mx, hG1, hμ, hMx, fun G hGG h0 T F hF hF0 => ?_⟩
  have hG : 4 * Mx / μ + 2 < β ^ G := hG0.trans_le (pow_le_pow_right₀ hβ.le hGG)
  set ρ : ℝ := (β ^ G)⁻¹ with hρ
  have hβG : 0 < β ^ G := pow_pos hβ0 G
  have hρ0 : 0 < ρ := inv_pos.2 hβG
  have hρ2 : ρ ≤ 1 / 2 := by
    rw [hρ, inv_eq_one_div, div_le_div_iff₀ hβG (by norm_num)]
    have : 0 ≤ 4 * Mx / μ := by positivity
    linarith
  have hρ1 : ρ < 1 := by linarith
  have hdom : Mx * ‖ρ‖ / (1 - ‖ρ‖) ≤ μ / 2 := by
    rw [Real.norm_eq_abs, abs_of_pos hρ0, div_le_iff₀ (by linarith)]
    have h1 : ρ * (4 * Mx / μ + 2) ≤ 1 := by
      rw [hρ, inv_mul_le_iff₀ hβG, mul_one]; exact hG.le
    have h2 : ρ * (4 * Mx + 2 * μ) ≤ μ := by
      have : ρ * (4 * Mx / μ + 2) * μ = ρ * (4 * Mx + 2 * μ) := by field_simp
      nlinarith
    nlinarith
  set a : ℕ → ℝ := fun i => if h : i < T then xiF β (F ⟨i, h⟩) else 0 with ha
  have hlam : ctermLam β (ctermLev h0 G) F = (β ^ h0)⁻¹ * ∑ i ∈ range T, a i * ρ ^ i := by
    unfold ctermLam ctermLev
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => (β ^ h0)⁻¹ * (a i * ρ ^ i))]
    refine sum_congr rfl fun i _ => ?_
    simp only [ha, dif_pos i.2, Fin.eta, hρ, pow_add, pow_mul, inv_pow]
    field_simp
  have haM : ∀ i, ‖a i‖ ≤ Mx := by
    intro i
    simp only [ha]
    split_ifs with h
    · exact (hb _ (fun k => hF _ k)).1
    · simpa using hMx
  have hex : ∃ i, i < T ∧ a i ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, F i ≠ 0 := by
      by_contra h; push Not at h; exact hF0 (funext h)
    refine ⟨i, i.2, ?_⟩
    simp only [ha, dif_pos i.2, Fin.eta]
    exact xiF_ne_zero hi
  classical
  set i0 := Nat.find hex with hi0
  have hi0T : i0 < T := (Nat.find_spec hex).1
  have hai0 : a i0 ≠ 0 := (Nat.find_spec hex).2
  have hz : ∀ i < i0, a i = 0 := by
    intro i hi
    have := Nat.find_min hex hi
    push Not at this
    exact this (hi.trans hi0T)
  have hμi0 : μ ≤ ‖a i0‖ := by
    have hF' : F ⟨i0, hi0T⟩ ≠ 0 := by
      intro h; apply hai0; simp only [ha, dif_pos hi0T, h]; simp [xiF]
    have := (hb _ (fun k => hF _ k)).2 hF'
    simpa [ha, dif_pos hi0T, Real.norm_eq_abs] using this
  have hlow := cterm_geom_lower a T ρ (by rwa [Real.norm_eq_abs, abs_of_pos hρ0]) hdom haM
    hi0T hμi0 hz
  have hup := cterm_geom_upper a T ρ (by rwa [Real.norm_eq_abs, abs_of_pos hρ0]) haM
  simp only [Real.norm_eq_abs, abs_of_pos hρ0] at hlow hup
  have hinv0 : 0 < (β ^ h0)⁻¹ := inv_pos.2 (pow_pos hβ0 h0)
  rw [hlam, abs_mul, abs_of_pos hinv0]
  constructor
  · have h1 : ρ ^ T ≤ ρ ^ i0 := pow_le_pow_of_le_one hρ0.le hρ1.le hi0T.le
    have h2 : (β ^ (h0 + G * T))⁻¹ = (β ^ h0)⁻¹ * ρ ^ T := by
      rw [hρ, pow_add, pow_mul, mul_inv, inv_pow]
    rw [h2]
    have h3 : μ / 2 * ρ ^ T ≤ |∑ i ∈ range T, a i * ρ ^ i| := by
      have : μ / 2 * ρ ^ T ≤ μ / 2 * ρ ^ i0 := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    calc μ / 2 * ((β ^ h0)⁻¹ * ρ ^ T) = (β ^ h0)⁻¹ * (μ / 2 * ρ ^ T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hinv0.le
  · have h1 : Mx / (1 - ρ) ≤ 2 * Mx := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc (β ^ h0)⁻¹ * |∑ i ∈ range T, a i * ρ ^ i| ≤ (β ^ h0)⁻¹ * (2 * Mx) :=
          mul_le_mul_of_nonneg_left (hup.trans h1) hinv0.le
      _ = 2 * Mx * (β ^ h0)⁻¹ := by ring

theorem cterm_Q_nonneg (d m : ℕ) (ε : ℝ) : 0 ≤ ctermQ d m ε := by
  unfold ctermQ
  have h1 : (1 / ((m : ℝ) + 1) ^ 2) ^ d ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 := pow_nonneg (cterm_U0_nonneg ε) m
  linarith

theorem cterm_input_eq {P : Polynomial ℚ} (hPI : IntegerValued P) (b : ℤ) (c : ℝ) (n : ℕ) :
    (((intEval P n + b : ℤ) : ℝ) / c) = ((ctermPR P).eval (n : ℝ) + b) / c := by
  rw [cterm_PR_eval_nat, ← cterm_intEval_cast hPI n]
  push_cast; ring

/-- Paper: c:marker-failure (proof). The number of `n ≤ N` whose input `(P(n) + b)/c` fails the
`T` box trials at the separated levels `h₀ + Gi`. -/
theorem cterm_band_count (hβ : 1 < β) {P : Polynomial ℚ} (hPI : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {c : ℝ} (hc : 0 < c) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (p : Fin (dimP β) → ℝ) :
    ∃ (G0 : ℕ) (q C μ' M' : ℝ), 1 ≤ G0 ∧ 0 ≤ q ∧ q < 1 ∧ 0 < C ∧ 0 < μ' ∧ 0 < M' ∧
      ∀ G, G0 ≤ G → ∀ N : ℕ, 1 ≤ N → ∀ h0 T : ℕ,
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ μ' * (β ^ (h0 + G * T))⁻¹ →
        M' * (β ^ h0)⁻¹ ≤ 1 / (4 * P.natDegree.factorial) → ∀ b : ℤ,
        ((((Icc 1 N).filter fun n => ∀ i : Fin T, ¬ ∀ k,
            dZ (ctermY β (((intEval P n + b : ℤ) : ℝ) / c) (ctermLev h0 G i) k - p k) < ε).card :
              ℕ) : ℝ) ≤
          q ^ T * N + 3 ^ T * (C * N * (((β ^ h0)⁻¹) ^ ctermKappa P.natDegree +
            (N : ℝ) ^ (-ctermKappa P.natDegree))) := by
  obtain ⟨m, hm⟩ := cterm_exists_m (d := dimP β) hε hε2
  obtain ⟨G0, μ, Mx, hG1, hμ, hMx, hlam⟩ := cterm_lam_bounds (β := β) hβ m
  obtain ⟨C1, hC1, hW⟩ := cterm_phase_weyl P hdeg hlc
  set κ := ctermKappa P.natDegree with hκ
  have hκ0 : 0 < κ := cterm_kappa_pos hdeg
  set lc : ℝ := (P.leadingCoeff : ℝ) with hlcd
  have hlc0 : 0 < lc := by rw [hlcd]; exact_mod_cast hlc
  set C : ℝ := C1 * ((2 * Mx / c) ^ κ + 1) with hC
  have hC0 : 0 < C := by
    have : 0 ≤ (2 * Mx / c) ^ κ := Real.rpow_nonneg (by positivity) κ
    positivity
  refine ⟨G0, ctermQ (dimP β) m ε, C, μ * lc / (2 * c), 2 * Mx * lc / c + 1, hG1,
    cterm_Q_nonneg _ _ _, hm, hC0, by positivity, by positivity,
    fun G hGG N hN h0 T hlo hhi b => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ0 : 0 < β := by linarith
  have hinv0 : 0 < (β ^ h0)⁻¹ := inv_pos.2 (pow_pos hβ0 h0)
  set E : ℝ := C * N * (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ)) with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ ((β ^ h0)⁻¹) ^ κ := Real.rpow_nonneg hinv0.le κ
    have : 0 ≤ (N : ℝ) ^ (-κ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hcount := cterm_trial_count (Icc 1 N) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun n => (((intEval P n + b : ℤ) : ℝ) / c)) m hε hε2 p (ctermLev h0 G (T := T)) E hE0 ?_
  · simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, add_tsub_cancel_right] at hcount
    exact hcount
  intro F hF hF0
  obtain ⟨hl1, hl2⟩ := hlam G hGG h0 T F hF hF0
  set lam := ctermLam β (ctermLev h0 G) F with hlam_def
  set θ := lam / c with hθ
  have hθabs : |θ| = |lam| / c := by rw [hθ, abs_div, abs_of_pos hc]
  have hsum : ∑ n ∈ Icc 1 N, ((1 : ℝ) : ℂ) * e ((((intEval P n + b : ℤ) : ℝ) / c) * lam) =
      ∑ n ∈ Icc 1 N, e (θ * ((ctermPR P).eval (n : ℝ) + b)) := by
    refine sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_one, one_mul, cterm_input_eq hPI]
    congr 1; rw [hθ]; ring
  rw [hsum]
  have hlo' : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |θ| * lc := by
    refine hlo.trans ?_
    rw [hθabs]
    calc μ * lc / (2 * c) * (β ^ (h0 + G * T))⁻¹ = μ / 2 * (β ^ (h0 + G * T))⁻¹ * lc / c := by
          field_simp
      _ ≤ |lam| * lc / c := by
          apply div_le_div_of_nonneg_right _ hc.le
          exact mul_le_mul_of_nonneg_right hl1 hlc0.le
      _ = |lam| / c * lc := by ring
  have hθup : |θ| ≤ 2 * Mx / c * (β ^ h0)⁻¹ := by
    rw [hθabs, div_le_iff₀ hc]
    calc |lam| ≤ 2 * Mx * (β ^ h0)⁻¹ := hl2
      _ = 2 * Mx / c * (β ^ h0)⁻¹ * c := by field_simp
  have hhi' : |θ| * lc ≤ 1 / (4 * P.natDegree.factorial) := by
    refine le_trans ?_ hhi
    calc |θ| * lc ≤ 2 * Mx / c * (β ^ h0)⁻¹ * lc := mul_le_mul_of_nonneg_right hθup hlc0.le
      _ = 2 * Mx * lc / c * (β ^ h0)⁻¹ := by ring
      _ ≤ (2 * Mx * lc / c + 1) * (β ^ h0)⁻¹ := by nlinarith
  refine (hW N hN θ hlo' hhi' b).trans ?_
  have hθκ : |θ| ^ κ ≤ (2 * Mx / c) ^ κ * ((β ^ h0)⁻¹) ^ κ := by
    rw [← Real.mul_rpow (by positivity) hinv0.le]
    exact Real.rpow_le_rpow (abs_nonneg θ) hθup hκ0.le
  have hX0 : 0 ≤ ((β ^ h0)⁻¹) ^ κ := Real.rpow_nonneg hinv0.le κ
  have hN0 : 0 ≤ (N : ℝ) ^ (-κ) := Real.rpow_nonneg (by linarith) _
  have hM0 : 0 ≤ (2 * Mx / c) ^ κ := Real.rpow_nonneg (by positivity) κ
  have h1 : |θ| ^ κ + (N : ℝ) ^ (-κ) ≤ ((2 * Mx / c) ^ κ + 1) *
      (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ)) := by nlinarith
  calc C1 * N * (|θ| ^ κ + (N : ℝ) ^ (-κ)) ≤
      C1 * N * (((2 * Mx / c) ^ κ + 1) * (((β ^ h0)⁻¹) ^ κ + (N : ℝ) ^ (-κ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = E := by rw [hE, hC]; ring

end GelfondSarnak.PisotNumeration
