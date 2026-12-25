import GelfondSarnak.PisotNumeration.CXFtrTrial

/-!
# The joint frequency of separated negative trials

Paper, proof of Theorem `c:full-automata` ("Apply (c:negative-frequency) …; choose `A₄` so rows
through `H³` at depths `(A₄ ± 1)w` lie in its coefficient range"). For a nonzero family `F` of
rows `|F_i| ≤ m` at the `G`-separated depths `m₀ + Gi`, `i < T`:

* `∑_i φ_{m₀+Gi}(F_i) = φ_{m₀}(k_F)` with `k_F = ∑_i F_iA^{Gi}` (`cxftr_freq_family`);
* `k_F ≠ 0` for `G ≥ G₀`: its real trace-dual value `∑_i ξ(F_i)β^{Gi}` is dominated by the
  highest nonzero term (`cxftr_geom_ne_zero`);
* `‖k_F‖ ≤ T m C_A^{GT}` (`cxftr_vecMul_pow_abs`);
* `cxftr_theta_bounds`: by `c:negative-frequency`, `ρ^{m₀}e^{−δ'm₀} ≤ |∑_i φ_{m₀+Gi}(F_i)|`
  once `T m C_A^{GT} ≤ e^{ηm₀}`, and `|∑_i φ_{m₀+Gi}(F_i)| ≤ C ρ^{m₀}` (`cnegS_freq_upper`).
* `cxftr_band_count`: for a band of negative places `[base, base + w]`, `T = ⌊w/G⌋` box trials
  at the depths `m₀ + Gi`, `m₀ = base − J`, each forcing the reset word at `base + Gi`; the
  number of inputs without a reset in the band is at most `q^T #S + 3^T E`, where `E` bounds
  the phase sums `∑_{n ∈ S} e(v_n θ)` for all `ρ^{m₀}e^{−δ'm₀} ≤ |θ| ≤ C ρ^{m₀}`
  ("Weyl's inequality and fixed-gap Fourier trials give the negative reset bound").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### Rows of `A^j` -/

variable (β) in
/-- A bound `C_A ≥ 1` for the dual action of `A` on rows. -/
def cxftrCA : ℝ := 1 + ∑ i, ∑ l, |((calgA β i l : ℤ) : ℝ)|

theorem cxftr_one_le_CA : 1 ≤ cxftrCA β := by
  unfold cxftrCA
  have : 0 ≤ ∑ i, ∑ l, |((calgA β i l : ℤ) : ℝ)| := by positivity
  linarith

theorem cxftr_vecMul_abs (k : Fin (dimP β) → ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ i, |((k i : ℤ) : ℝ)| ≤ B) (l : Fin (dimP β)) :
    |(((k ᵥ* calgA β) l : ℤ) : ℝ)| ≤ cxftrCA β * B := by
  rw [vecMul, dotProduct]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ i, |((k i : ℤ) : ℝ) * ((calgA β i l : ℤ) : ℝ)| ≤
      ∑ i, B * |((calgA β i l : ℤ) : ℝ)| := by
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hk i) (abs_nonneg _)
  refine h1.trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hB
  unfold cxftrCA
  have h2 : ∑ i, |((calgA β i l : ℤ) : ℝ)| ≤ ∑ i, ∑ l', |((calgA β i l' : ℤ) : ℝ)| :=
    sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun l' => |((calgA β i l' : ℤ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (mem_univ l)
  linarith

theorem cxftr_vecMul_pow_abs (k : Fin (dimP β) → ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ i, |((k i : ℤ) : ℝ)| ≤ B) (j : ℕ) (l : Fin (dimP β)) :
    |(((k ᵥ* (calgA β ^ j)) l : ℤ) : ℝ)| ≤ cxftrCA β ^ j * B := by
  induction j generalizing l with
  | zero => simpa using hk l
  | succ j ih =>
    rw [pow_succ, ← vecMul_vecMul]
    have hCA : 0 ≤ cxftrCA β ^ j * B := mul_nonneg (pow_nonneg (by linarith [cxftr_one_le_CA (β := β)]) _) hB
    refine (cxftr_vecMul_abs _ hCA ih l).trans (le_of_eq ?_)
    ring

/-! ### Geometric dominance at the real place -/

/-- A sum `∑_{i<T} a_i X^i` with `|a_i| ≤ M`, nonzero coefficients of size `≥ μ` and
`X > 1 + 2M/μ` does not vanish unless all coefficients vanish. -/
theorem cxftr_geom_ne_zero {Mx μ X : ℝ} (hμ : 0 < μ) (hMx : 0 ≤ Mx) (hX : 1 + 2 * Mx / μ < X)
    (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ Mx) (hlow : ∀ i, a i ≠ 0 → μ ≤ |a i|) :
    ∀ T, (∃ i < T, a i ≠ 0) → ∑ i ∈ range T, a i * X ^ i ≠ 0 := by
  have h2M : 0 ≤ 2 * Mx / μ := by positivity
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hXm : 0 < X - 1 := by linarith
  have hup : ∀ T, |∑ i ∈ range T, a i * X ^ i| ≤ Mx * X ^ T / (X - 1) := by
    intro T
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ i ∈ range T, |a i * X ^ i| ≤ ∑ i ∈ range T, Mx * X ^ i := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_pos (pow_pos hX0 i)]
      exact mul_le_mul_of_nonneg_right (ha i) (pow_pos hX0 i).le
    refine h1.trans ?_
    rw [← Finset.mul_sum, geom_sum_eq hX1.ne', mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hXm.le
    nlinarith
  have hMμ : Mx ≤ μ / 2 * (X - 1) := by
    have : 2 * Mx / μ < X - 1 := by linarith
    rw [div_lt_iff₀ hμ] at this
    linarith
  intro T
  induction T with
  | zero => rintro ⟨i, hi, -⟩; omega
  | succ T ih =>
    rintro ⟨i, hi, hai⟩
    rw [sum_range_succ]
    by_cases hT : a T = 0
    · rw [hT, zero_mul, add_zero]
      refine ih ⟨i, ?_, hai⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h
      · exact absurd (h ▸ hT) hai
    · intro h0
      have h1 : |a T * X ^ T| ≤ |∑ i ∈ range T, a i * X ^ i| := by
        rw [show a T * X ^ T = -(∑ i ∈ range T, a i * X ^ i) by linarith, abs_neg]
      have h2 : μ * X ^ T ≤ |a T * X ^ T| := by
        rw [abs_mul, abs_of_pos (pow_pos hX0 T)]
        exact mul_le_mul_of_nonneg_right (hlow T hT) (pow_pos hX0 T).le
      have h3 := hup T
      have h4 : Mx * X ^ T / (X - 1) ≤ μ / 2 * X ^ T := by
        rw [div_le_iff₀ hXm]
        nlinarith [pow_pos hX0 T]
      nlinarith [pow_pos hX0 T]

/-- For `G ≥ G₀`, the combined row `k_F = ∑_i F_iA^{Gi}` of a nonzero family of rows
`|F_i| ≤ m` is nonzero. -/
theorem cxftr_family_ne_zero (hβ : 1 < β) (m : ℕ) :
    ∃ G0 : ℕ, 1 ≤ G0 ∧ ∀ G, G0 ≤ G → ∀ (T : ℕ) (F : Fin T → Fin (dimP β) → ℤ),
      (∀ i k, |F i k| ≤ m) → F ≠ 0 → ∑ i, F i ᵥ* (calgA β ^ (G * (i : ℕ))) ≠ 0 := by
  obtain ⟨μ, Mx, hμ, hMx, hb⟩ := exists_xiF_bounds (β := β) m
  obtain ⟨G1, hG1⟩ := pow_unbounded_of_one_lt (1 + 2 * Mx / μ) hβ
  refine ⟨max G1 1, le_max_right _ _, fun G hG T F hF hF0 h0 => ?_⟩
  have hX : 1 + 2 * Mx / μ < β ^ G :=
    hG1.trans_le (pow_le_pow_right₀ hβ.le (le_trans (le_max_left _ _) hG))
  set a : ℕ → ℝ := fun i => if h : i < T then xiF β (F ⟨i, h⟩) else 0 with ha
  have haM : ∀ i, |a i| ≤ Mx := by
    intro i
    simp only [ha]
    split_ifs with h
    · exact (hb _ (fun k => hF _ k)).1
    · simpa using hMx
  have hlow : ∀ i, a i ≠ 0 → μ ≤ |a i| := by
    intro i hi
    simp only [ha] at hi ⊢
    split_ifs with h
    · rw [dite_eq_left h] at hi
      refine (hb _ (fun k => hF _ k)).2 fun h' => hi ?_
      rw [show F ⟨i, h⟩ = 0 from h']; simp [xiF]
    · rw [dite_eq_right h] at hi; exact absurd rfl hi
  have hex : ∃ i < T, a i ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, F i ≠ 0 := by
      by_contra h; push Not at h; exact hF0 (funext h)
    refine ⟨i, i.2, ?_⟩
    simp only [ha, dite_eq_left i.2, Fin.eta]
    exact xiF_ne_zero hi
  have hne := cxftr_geom_ne_zero hμ hMx hX a haM hlow T hex
  apply hne
  have hx := congrArg (xiF β) h0
  rw [cxftr_xiF_sum] at hx
  simp_rw [calg_xiF_vecMul_pow] at hx
  have hx0 : xiF β (0 : Fin (dimP β) → ℤ) = 0 := by simp [xiF]
  rw [hx0] at hx
  rw [← hx, ← Fin.sum_univ_eq_sum_range (fun i => a i * (β ^ G) ^ i)]
  refine sum_congr rfl fun i _ => ?_
  simp only [ha, dite_eq_left i.2, Fin.eta, ← pow_mul]
  ring

/-! ### The frequency bounds -/

open Classical in
/-- Paper: c:negative-frequency, applied to the joint frequency of `T` box trials at the
`G`-separated negative depths `m₀ + Gi` (proof of c:full-automata). -/
theorem cxftr_theta_bounds (hP : IsPisot β) (hint : ∀ n : ℤ, β ≠ n) (hNF : CNegativeFrequency)
    (m : ℕ) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ (G0 j₀ : ℕ) (η Cup : ℝ), 1 ≤ G0 ∧ 0 < η ∧ 0 < Cup ∧ ∀ G, G0 ≤ G → ∀ m₀ T : ℕ,
      j₀ ≤ m₀ → (T : ℝ) * m * cxftrCA β ^ (G * T) ≤ Real.exp (η * m₀) →
      ∀ F : Fin T → Fin (dimP β) → ℤ, (∀ i k, |F i k| ≤ m) → F ≠ 0 →
        csampRho β ^ m₀ * Real.exp (-(δ' * m₀)) ≤
            |∑ i, (cnegFreq β (F i) (m₀ + G * (i : ℕ))).re| ∧
          |∑ i, (cnegFreq β (F i) (m₀ + G * (i : ℕ))).re| ≤ Cup * csampRho β ^ m₀ := by
  have hβ : 1 < β := hP.2.1
  have hd : 2 ≤ dimP β := two_le_dimP fun n h => hint n h.symm
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  obtain ⟨η, hη, j₀, hfreq⟩ := hNF β hP (fun n h => hint n h.symm) δ' hδ'
  obtain ⟨G0, hG01, hne⟩ := cxftr_family_ne_zero hβ m
  have hDM : 0 ≤ cnegSDualM β := by unfold cnegSDualM; positivity
  set Cup : ℝ := m * cnegSDualM β / (1 - csampRho β) + 1 with hCup
  have hCup0 : 0 < Cup := by
    have : 0 ≤ m * cnegSDualM β / (1 - csampRho β) := div_nonneg (by positivity) (by linarith)
    linarith
  refine ⟨G0, j₀, η, Cup, hG01, hη, hCup0, fun G hG m₀ T hj₀ hTm F hF hF0 => ?_⟩
  have hG1 : 1 ≤ G := le_trans hG01 hG
  have hre : ∑ i, (cnegFreq β (F i) (m₀ + G * (i : ℕ))).re =
      (cnegFreq β (∑ i, F i ᵥ* (calgA β ^ (G * (i : ℕ)))) m₀).re := by
    rw [← cxftr_freq_family, Complex.re_sum]
  constructor
  · rw [hre]
    have hk0 := hne G hG T F hF hF0
    have hnorm : (‖∑ i, F i ᵥ* (calgA β ^ (G * (i : ℕ)))‖ : ℝ) ≤ Real.exp (η * m₀) := by
      refine le_trans ?_ hTm
      have hCA0 : 0 ≤ cxftrCA β := by linarith [cxftr_one_le_CA (β := β)]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
      rw [Int.norm_eq_abs, Finset.sum_apply]
      push_cast
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hCA1 := cxftr_one_le_CA (β := β)
      calc ∑ i : Fin T, |(((F i ᵥ* calgA β ^ (G * (i : ℕ))) l : ℤ) : ℝ)| ≤
          ∑ _i : Fin T, cxftrCA β ^ (G * T) * m := by
            refine sum_le_sum fun i _ => ?_
            refine (cxftr_vecMul_pow_abs (F i) (Nat.cast_nonneg m)
              (fun k => by exact_mod_cast hF i k) _ l).trans ?_
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCA1
              (Nat.mul_le_mul_left G i.2.le)) (Nat.cast_nonneg m)
        _ = (T : ℝ) * m * cxftrCA β ^ (G * T) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h := hfreq m₀ hj₀ _ hk0 hnorm
    rw [cnegS_freq_eq_re, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin T, |(cnegFreq β (F i) (m₀ + G * (i : ℕ))).re| ≤
        m * cnegSDualM β * csampRho β ^ m₀ * csampRho β ^ (i : ℕ) := by
      intro i
      refine (Complex.abs_re_le_norm _).trans ((cnegS_freq_upper hP hd (F i) _).trans ?_)
      have hFi : ‖F i‖ ≤ (m : ℝ) := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg m)).2 fun k => by
        rw [Int.norm_eq_abs]; exact_mod_cast hF i k
      have hρi : csampRho β ^ (m₀ + G * (i : ℕ)) ≤ csampRho β ^ m₀ * csampRho β ^ (i : ℕ) := by
        rw [pow_add]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le ?_) (by positivity)
        exact Nat.le_mul_of_pos_left _ hG1
      calc ‖F i‖ * cnegSDualM β * csampRho β ^ (m₀ + G * (i : ℕ)) ≤
          m * cnegSDualM β * (csampRho β ^ m₀ * csampRho β ^ (i : ℕ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hFi hDM) hρi (by positivity) (by positivity)
        _ = m * cnegSDualM β * csampRho β ^ m₀ * csampRho β ^ (i : ℕ) := by ring
    refine (sum_le_sum fun i _ => hterm i).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => csampRho β ^ i)]
    have hgeom : ∑ i ∈ range T, csampRho β ^ i ≤ 1 / (1 - csampRho β) := by
      rw [geom_sum_eq hρ1.ne, le_div_iff₀ (by linarith)]
      have : (csampRho β ^ T - 1) / (csampRho β - 1) * (1 - csampRho β) =
          1 - csampRho β ^ T := by
        field_simp [sub_ne_zero.2 hρ1.ne]; ring
      rw [this]
      have := pow_pos hρ0 T
      linarith
    calc m * cnegSDualM β * csampRho β ^ m₀ * ∑ i ∈ range T, csampRho β ^ i ≤
        m * cnegSDualM β * csampRho β ^ m₀ * (1 / (1 - csampRho β)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = m * cnegSDualM β / (1 - csampRho β) * csampRho β ^ m₀ := by ring
      _ ≤ Cup * csampRho β ^ m₀ := by
          rw [hCup]
          have : 0 ≤ csampRho β ^ m₀ := by positivity
          nlinarith

/-! ### A band of negative reset trials -/

open Classical in
/-- Paper: c:full-automata (proof), the negative reset bound by fixed-gap box trials, with an
abstract bound `E` on the phase sums of the admissible frequencies. -/
theorem cxftr_band_count (hW : WeakFiniteness) (hNF : CNegativeFrequency) (hP : IsPisot β)
    (hint : ∀ n : ℤ, β ≠ n) {S : Type} [Fintype S] [DecidableEq S]
    {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ (J G0 j₀ m : ℕ) (η Cup q : ℝ), 1 ≤ G0 ∧ 0 < η ∧ 0 < Cup ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ G, G0 ≤ G → ∀ (Sn : Finset ℕ) (v : ℕ → ℕ) (base w : ℕ) (E : ℝ), 0 ≤ E →
        J + j₀ ≤ base →
        (w : ℝ) * m * cxftrCA β ^ w ≤ Real.exp (η * ((base - J : ℕ) : ℝ)) →
        (∀ θ : ℝ, csampRho β ^ (base - J) * Real.exp (-(δ' * ((base - J : ℕ) : ℝ))) ≤ |θ| →
          |θ| ≤ Cup * csampRho β ^ (base - J) → ‖∑ n ∈ Sn, e ((v n : ℝ) * θ)‖ ≤ E) →
        (((Sn.filter fun n => ¬ ∃ j ∈ Icc base (base + w),
            cxftbNegLFAt β (v n) j (cTermRho Fr).length =
              toLetters β (cTermRho Fr)).card : ℕ) : ℝ) ≤
          q ^ (w / G) * Sn.card + 3 ^ (w / G) * E := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨J, p, ε, hε, hreset⟩ := cxftr_neg_reset_trial hW hP Fr
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'2 : ε' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨m, hm⟩ := cterm_exists_m (d := dimP β) hε'0 hε'2
  obtain ⟨G0, j₀, η, Cup, hG01, hη, hCup, hθ⟩ := cxftr_theta_bounds hP hint hNF m hδ'
  refine ⟨J, G0, j₀, m, η, Cup, ctermQ (dimP β) m ε', hG01, hη, hCup, cterm_Q_nonneg _ _ _, hm,
    fun G hG Sn v base w E hE0 hbase hheight hsum => ?_⟩
  have hG1 : 1 ≤ G := le_trans hG01 hG
  set T := w / G with hT
  have hGT : G * T ≤ w := Nat.mul_div_le w G
  set m₀ := base - J with hm₀
  have hj₀ : j₀ ≤ m₀ := by omega
  -- the failures of the band fail all trials
  have hsub : (Sn.filter fun n => ¬ ∃ j ∈ Icc base (base + w),
      cxftbNegLFAt β (v n) j (cTermRho Fr).length = toLetters β (cTermRho Fr)) ⊆
      Sn.filter fun n => ∀ i : Fin T, ¬ ∀ k,
        dZ (cnegPt β ((fun i : Fin T => m₀ + G * (i : ℕ)) i) (((v n : ℕ) : ℤ) : ℝ) k - p k) < ε' := by
    intro n hn
    rw [mem_filter] at hn ⊢
    refine ⟨hn.1, fun i hi => hn.2 ⟨m₀ + G * (i : ℕ) + J, ?_, ?_⟩⟩
    · have : G * (i : ℕ) ≤ G * T := Nat.mul_le_mul_left G i.2.le
      rw [mem_Icc]; omega
    · refine hreset (v n) _ fun k => ?_
      have := hi k
      rw [Int.cast_natCast] at this
      exact lt_of_lt_of_le this (min_le_left _ _)
  refine le_trans (Nat.cast_le.2 (card_le_card hsub)) ?_
  refine cxftr_neg_trial_count hβ Sn (fun n => ((v n : ℕ) : ℤ)) m hε'0 hε'2 p
    (fun i : Fin T => m₀ + G * (i : ℕ)) E hE0 fun F hF hF0 => ?_
  have hCA1 := cxftr_one_le_CA (β := β)
  have hTm : (T : ℝ) * m * cxftrCA β ^ (G * T) ≤ Real.exp (η * m₀) := by
    refine le_trans ?_ hheight
    have hTw : (T : ℝ) ≤ w := by
      have : T ≤ w := le_trans (Nat.le_mul_of_pos_left T hG1) hGT
      exact_mod_cast this
    have hp : cxftrCA β ^ (G * T) ≤ cxftrCA β ^ w := pow_le_pow_right₀ hCA1 hGT
    have hp0 : 0 ≤ cxftrCA β ^ (G * T) := pow_nonneg (by linarith) _
    calc (T : ℝ) * m * cxftrCA β ^ (G * T) ≤ (w : ℝ) * m * cxftrCA β ^ (G * T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTw (Nat.cast_nonneg m)) hp0
      _ ≤ (w : ℝ) * m * cxftrCA β ^ w := mul_le_mul_of_nonneg_left hp (by positivity)
  obtain ⟨hlo, hhi⟩ := hθ G hG m₀ T hj₀ hTm F hF hF0
  have h := hsum (-(∑ i, (cnegFreq β (F i) (m₀ + G * (i : ℕ))).re)) (by rwa [abs_neg])
    (by rwa [abs_neg])
  simpa only [Int.cast_natCast] using h

end GelfondSarnak.PisotNumeration
