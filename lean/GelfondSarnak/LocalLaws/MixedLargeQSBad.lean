import GelfondSarnak.LocalLaws.MixedLargeQSGtAct
import GelfondSarnak.PisotNumeration.COstSBad

/-!
# Mixed character bounds, case Q: the deleted points of one box

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, "Replacements
before translation" (as in the proof of `c:ostrowski-sampling`): the points of a box at which the
grid version of the summand may differ from the actual summand, and the points at which the
high Zeckendorf words change under the translations.

* `mixedQGridBad`: some used Zeckendorf upper coordinate `R_i(z) b_{h_r}` (`H_z < r ≤ J_z`) is
  `1/⌈Q^5⌉`-near a cell frontier; `mixedQ_copy_count` (copy of `PisotNumeration.COst.costs_copy_count`
  for the windows `h_r = mixedQZh` of case Q) and `mixedQ_gridbad_card` count them;
* `mixedQTermChange`: a Zeckendorf digit at a place `≥ L_p` of some `R_i` changes within `Z`
  steps; `mixedQ_termchange_card` (copy of `PisotNumeration.COst.costs_termchange_card`);
* `mixedQSmoothBad`: some circle coordinate `φ R_i(z)` is `ρ`-near a right endpoint of the
  level-`h_{H_z}` arcs (where the smoothed lower function may differ from the exact one);
  `mixedQ_smoothbad_card` counts them by `MixedQArcStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Polynomial

/-! ## The grid-bad points -/

open Classical in
/-- Copy of `PisotNumeration.COst.costs_copy_count` for the windows `h_r = mixedQZh` of case Q
(`a ≡ 1`, `A = 1`): the points of a box of length `L` at which `V(z) b_{h_r}` is within `1/R` of
a frontier number at most `C_A · 2Q (L/R + R L^{1−κ})`. -/
theorem mixedQ_copy_count {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ (q : ℕ) (ε N : ℝ), (2 : ℝ) < mixedQRadix q ε N →
      ∀ r : ℕ, 5 ≤ r → ∀ R : ℕ, 16 ≤ R → (R : ℝ) ≤ 2 * (mixedQRadix q ε N : ℝ) ^ (5 : ℕ) →
      ∀ L : ℕ, L₀ ≤ L → ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ s → ∀ (Bp : ℕ) (Λ : ℝ), 0 < Bp →
      1 / (Bp : ℝ) ≤ |V.coeff s| → |V.coeff s| ≤ Λ →
      (R : ℝ) * Λ ≤ 4 * (mixedQRadix q ε N : ℝ) ^ r * (L : ℝ) ^ (-η) →
      4 * (mixedQRadix q ε N : ℝ) ^ r * R * Bp ≤ (L : ℝ) ^ ((s : ℝ) - η) →
      (((range L).filter (fun x : ℕ => V.eval ((A₀ + (x : ℤ) : ℤ) : ℝ) •
          bvec mixedZeckA (mixedQZh q ε N r) ∈
            costlNearB mixedZeckA (mixedQZh q ε N (r - 1)) (mixedQZh q ε N r) (1 / R))).card : ℝ) ≤
        costsCA 1 * (2 * (mixedQRadix q ε N : ℝ)) * (L / R + R * (L : ℝ) ^ (1 - κ)) := by
  have hb := mixedZeckA_bounded
  obtain ⟨κ, L₀, hκ, hwc⟩ := costs_window_count hb hs hη hη1
  refine ⟨κ, max L₀ 1, hκ, fun q ε N hQ r hr R hR16 hR2 L hL A₀ V hV Bp Λ hBp hlo hΛ hup hlow
    => ?_⟩
  set Q : ℝ := (mixedQRadix q ε N : ℝ) with hQd
  have hQ1 : 1 < Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hr1 : 1 ≤ r := by omega
  have hlt := mixedQZh_lt hQ (r := r) hr1
  have hlo1 : 1 ≤ mixedQZh q ε N (r - 1) := mixedQZh_pos hQ1 (by omega)
  obtain ⟨hqge, hqle⟩ := mixedQZh_bounds hQ1 hr1
  obtain ⟨hqm, -⟩ := mixedQZh_bounds hQ1 (r := r - 1) (by omega)
  have hL1 : (1 : ℝ) ≤ L := le_of_max_le_right hL
  have hRpos : (0 : ℝ) < R := by
    have : (16 : ℝ) ≤ R := by exact_mod_cast hR16
    linarith
  have hqpos : (0 : ℝ) < COst.q mixedZeckA (mixedQZh q ε N r) := cost_q_pos_real hb _
  have hqlo : (0 : ℝ) < COst.q mixedZeckA (mixedQZh q ε N (r - 1)) := cost_q_pos_real hb _
  have hQ5 : Q ^ (5 : ℕ) ≤ Q ^ r := pow_le_pow_right₀ hQ1.le hr
  have hcond : ∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ m, |k m| ≤ (R / 8 - 1 : ℕ)) →
      (L : ℝ) ^ (η - s) ≤ |cupRow k (bvec mixedZeckA (mixedQZh q ε N r)) * V.coeff s| ∧
      |cupRow k (bvec mixedZeckA (mixedQZh q ε N r)) * V.coeff s| ≤ (L : ℝ) ^ (-η) := by
    intro k hk hkm
    have hR8 : ((R / 8 - 1 : ℕ) : ℝ) ≤ (R : ℝ) / 8 := by
      have h1 : ((R / 8 - 1 : ℕ) : ℝ) ≤ ((R / 8 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      exact h1.trans Nat.cast_div_le
    have hkn : ‖k‖ ≤ (R : ℝ) / 8 := costs_norm_le_of_comp k (by positivity) fun m =>
      (by exact_mod_cast hkm m : ((|k m| : ℤ) : ℝ) ≤ ((R / 8 - 1 : ℕ) : ℝ)).trans hR8
    have hk1 := costs_one_le_norm k hk
    have hkq : ‖k‖ < COst.q mixedZeckA (mixedQZh q ε N r) := by
      have : (R : ℝ) / 8 < Q ^ (5 : ℕ) := by
        have : 0 < Q ^ (5 : ℕ) := by positivity
        linarith
      linarith
    obtain ⟨hd1, hd2⟩ := costs_dual_cupRow hb _ k hk hkq
    rw [abs_mul]
    have hA1 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [hA1] at hd1
    constructor
    · have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
      have e1 : (1 : ℝ) / (4 * Q ^ r * R * Bp) ≤
          |cupRow k (bvec mixedZeckA (mixedQZh q ε N r))| * |V.coeff s| := by
        have h1 : (1 : ℝ) / (8 * 2) / (2 * Q ^ r * ((R : ℝ) / 8)) ≤
            1 / (8 * 2) / (COst.q mixedZeckA (mixedQZh q ε N r) * ‖k‖) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul hqle hkn (norm_nonneg _) (by positivity)
        have h2 : (1 : ℝ) / (4 * Q ^ r * R * Bp) =
            1 / (8 * 2) / (2 * Q ^ r * ((R : ℝ) / 8)) * (1 / Bp) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul (h1.trans hd1) hlo (by positivity) (abs_nonneg _)
      refine le_trans ?_ e1
      rw [show (η - s : ℝ) = -((s : ℝ) - η) by ring, Real.rpow_neg (by positivity),
        ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hlow
    · calc |cupRow k (bvec mixedZeckA (mixedQZh q ε N r))| * |V.coeff s|
          ≤ (2 * ‖k‖ / COst.q mixedZeckA (mixedQZh q ε N r)) * Λ :=
            mul_le_mul hd2 hΛ (abs_nonneg _) (by positivity)
        _ ≤ (2 * ((R : ℝ) / 8) / Q ^ r) * Λ := by
            have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
            refine mul_le_mul_of_nonneg_right ?_ hΛ0
            exact div_le_div₀ (by positivity) (by linarith) (by positivity) hqge
        _ = (R : ℝ) * Λ / (4 * Q ^ r) := by ring
        _ ≤ (L : ℝ) ^ (-η) := by
            rw [div_le_iff₀ (by positivity)]
            linarith
  have hcount := hwc (mixedQZh q ε N (r - 1)) (mixedQZh q ε N r) R hlo1 hlt hR16 L
    (le_of_max_le_left hL) A₀ V hV (bvec mixedZeckA (mixedQZh q ε N r)) hcond
  refine hcount.trans ?_
  have hrat : (COst.q mixedZeckA (mixedQZh q ε N r) : ℝ) /
      COst.q mixedZeckA (mixedQZh q ε N (r - 1)) ≤ 2 * Q := by
    rw [div_le_iff₀ hqlo]
    have hQpow : Q ^ r = Q * Q ^ (r - 1) := by
      rw [← pow_succ']; congr 1; omega
    calc (COst.q mixedZeckA (mixedQZh q ε N r) : ℝ) ≤ 2 * Q ^ r := hqle
      _ = 2 * Q * Q ^ (r - 1) := by rw [hQpow]; ring
      _ ≤ 2 * Q * COst.q mixedZeckA (mixedQZh q ε N (r - 1)) :=
          mul_le_mul_of_nonneg_left hqm (by positivity)
  have hCA : 0 ≤ costsCA 1 := (costsCA_pos 1).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hCA) (by positivity)

section bad

variable {sh : MixedQShape} (pp : MixedQSPoly sh) (Lstar ε N : ℝ) (Jz : ℕ)

/-- Some used Zeckendorf upper coordinate is `1/⌈Q^5⌉`-close to a cell frontier. -/
def mixedQGridBad (z : ℤ) : Prop :=
  ∃ i, ∃ k : Fin (mixedQnZ sh.q sh.s Lstar ε N), mixedQHz sh.q sh.s ε N + 1 + (k : ℕ) ≤ Jz ∧
    ((mixedQVN pp i z : ℕ) : ℝ) •
        bvec mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k)) ∈
      costlNearB mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + k))
        (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + k))
        (1 / (⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ : ℝ))

/-- A Zeckendorf digit at a place `≥ L_p` of some `R_i` changes within `Z` steps. -/
def mixedQTermChange (Lp Z : ℕ) (z : ℤ) : Prop :=
  ∃ i, ∃ w ≤ Z, ∃ l, Lp ≤ l ∧
    digit mixedZeckA l (mixedQVN pp i (z + w)) ≠ digit mixedZeckA l (mixedQVN pp i z)

/-- Some circle coordinate `φ R_i(z)` is `ρ`-close to a right endpoint of the arcs of level
`h_{H_z}`. -/
def mixedQSmoothBad (ρ : ℝ) (z : ℤ) : Prop :=
  ∃ i, ∃ u < COst.q mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N)),
    circleNorm (mixedPhi * mixedQVR pp i z - mixedQZBreak (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N)) u) ≤ ρ

/-- The leading coefficient of `R_i` is `A m_i^s`, at least `1/B₀` in modulus when `B₀ A` is a
positive integer. -/
theorem mixedQVR_coeff (i : Fin sh.ng) :
    (mixedQPoly pp.P (pp.mm i) 0).coeff sh.s = (pp.P.leadingCoeff : ℝ) * (pp.mm i : ℝ) ^ sh.s := by
  rw [← pp.deg, ← mixedQPoly_natDegree (pp.mm_ne i) 0, Polynomial.coeff_natDegree,
    mixedQPoly_leadingCoeff (pp.mm_ne i), mixedQPoly_natDegree (pp.mm_ne i)]

theorem mixedQVR_degree (i : Fin sh.ng) : (mixedQPoly pp.P (pp.mm i) 0).natDegree = sh.s := by
  rw [mixedQPoly_natDegree (pp.mm_ne i), pp.deg]

theorem mixedQ_lead_ge (hlead : 0 < pp.P.leadingCoeff)
    (hB : ((pp.B₀ : ℚ) * pp.P.leadingCoeff).den = 1) (i : Fin sh.ng) :
    1 / (pp.B₀ : ℝ) ≤ |(pp.P.leadingCoeff : ℝ) * (pp.mm i : ℝ) ^ sh.s| := by
  have hB0 : (0 : ℝ) < pp.B₀ := by exact_mod_cast pp.B₀_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ((pp.B₀ : ℚ) * pp.P.leadingCoeff) = n :=
    ⟨((pp.B₀ : ℚ) * pp.P.leadingCoeff).num, (Rat.coe_int_num_of_den_eq_one hB).symm⟩
  have hnpos : (0 : ℚ) < n := by
    rw [← hn]; exact mul_pos (by exact_mod_cast pp.B₀_pos) hlead
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hnpos
    exact_mod_cast this
  have hlc : (pp.P.leadingCoeff : ℝ) = n / pp.B₀ := by
    rw [eq_div_iff hB0.ne']
    have : ((pp.B₀ : ℚ) * pp.P.leadingCoeff : ℚ) = (n : ℚ) := hn
    have h2 : (((pp.B₀ : ℚ) * pp.P.leadingCoeff : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by rw [this]
    push_cast at h2
    linarith
  rw [abs_mul, abs_pow, hlc, abs_div, Nat.abs_cast]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [abs_of_pos (by linarith)]; exact hn1
  have h2 : (1 : ℝ) ≤ |(pp.mm i : ℝ)| ^ sh.s := by
    refine one_le_pow₀ ?_
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (pp.mm_ne i)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hB0]
  nlinarith

open Classical in
/-- Paper: `cllt:mixed-translation`, case Q (as in `c:ostrowski-sampling`): the grid-bad
points of a box, summed over the groups and the Zeckendorf upper windows. -/
theorem mixedQ_gridbad_card {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ {sh : MixedQShape} (pp : MixedQSPoly sh), sh.s = s →
      0 < pp.P.leadingCoeff → ((pp.B₀ : ℚ) * pp.P.leadingCoeff).den = 1 →
      ∀ (Lstar ε N : ℝ) (Jz : ℕ), (2 : ℝ) < mixedQRadix sh.q ε N →
      4 ≤ mixedQHz sh.q sh.s ε N →
      ∀ L : ℕ, L₀ ≤ L → ∀ A₀ : ℤ,
      (∀ i (z : ℤ), A₀ ≤ z → ((mixedQVN pp i z : ℕ) : ℝ) = mixedQVR pp i z) →
      ∀ Λ : ℝ, (∀ i, |(pp.P.leadingCoeff : ℝ) * (pp.mm i : ℝ) ^ sh.s| ≤ Λ) →
      (⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ : ℝ) * Λ ≤
        4 * (mixedQRadix sh.q ε N : ℝ) ^ (mixedQHz sh.q sh.s ε N + 1) * (L : ℝ) ^ (-η) →
      4 * (mixedQRadix sh.q ε N : ℝ) ^ Jz * ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ * pp.B₀ ≤
        (L : ℝ) ^ ((s : ℝ) - η) →
      (((range L).filter (fun n : ℕ => mixedQGridBad pp Lstar ε N Jz (A₀ + n))).card : ℝ) ≤
        (sh.ng * mixedQnZ sh.q sh.s Lstar ε N : ℕ) *
          (costsCA 1 * (2 * (mixedQRadix sh.q ε N : ℝ)) *
            (L / ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ +
              ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ * (L : ℝ) ^ (1 - κ))) := by
  obtain ⟨κ, L₀, hκ, hcc⟩ := mixedQ_copy_count hs hη hη1
  refine ⟨κ, L₀, hκ, fun {sh} pp hss hlead hBl Lstar ε N Jz hQ hH4 L hL A₀ hVN Λ hΛ hup hlow
    => ?_⟩
  set Q : ℝ := (mixedQRadix sh.q ε N : ℝ) with hQd
  set H := mixedQHz sh.q sh.s ε N with hHd
  set R := ⌈Q ^ 5⌉₊ with hRd
  have hQ1 : 1 < Q := by linarith
  have hR16 : 16 ≤ R := by
    have h5 : (2 : ℝ) ^ 5 ≤ Q ^ 5 := pow_le_pow_left₀ (by norm_num) hQ.le 5
    have : (16 : ℝ) ≤ Q ^ 5 := by linarith
    exact Nat.cast_le.mp (le_trans (by exact_mod_cast this.trans (Nat.le_ceil _)) le_rfl)
  have hR2 : (R : ℝ) ≤ 2 * Q ^ (5 : ℕ) := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Q ^ 5 by positivity)
    have : (1 : ℝ) ≤ Q ^ 5 := one_le_pow₀ hQ1.le
    linarith
  set Bnd := costsCA 1 * (2 * Q) * (L / R + R * (L : ℝ) ^ (1 - κ)) with hBnd
  have hBnd0 : 0 ≤ Bnd := by
    have := (costsCA_pos 1).le
    have : (0 : ℝ) < Q := by linarith
    positivity
  set T : Fin sh.ng × Fin (mixedQnZ sh.q sh.s Lstar ε N) → Finset ℕ := fun c =>
    (range L).filter (fun n : ℕ => H + 1 + (c.2 : ℕ) ≤ Jz ∧
      ((mixedQVN pp c.1 (A₀ + n) : ℕ) : ℝ) • bvec mixedZeckA (mixedQZh sh.q ε N (H + 1 + c.2)) ∈
        costlNearB mixedZeckA (mixedQZh sh.q ε N (H + c.2)) (mixedQZh sh.q ε N (H + 1 + c.2))
          (1 / R)) with hT
  have hsub : (range L).filter (fun n : ℕ => mixedQGridBad pp Lstar ε N Jz (A₀ + n)) ⊆
      univ.biUnion T := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hnL, i, k, hk, hin⟩ := hn
    rw [mem_biUnion]
    exact ⟨(i, k), mem_univ _, mem_filter.mpr ⟨hnL, hk, hin⟩⟩
  have hTc : ∀ c, ((T c).card : ℝ) ≤ Bnd := by
    rintro ⟨i, k⟩
    by_cases hk : H + 1 + (k : ℕ) ≤ Jz
    · set V := mixedQPoly pp.P (pp.mm i) 0 with hV
      have hVd := mixedQVR_degree pp i
      have hcoeff := mixedQVR_coeff pp i
      have hsub' : T (i, k) ⊆ (range L).filter (fun x : ℕ =>
          V.eval ((A₀ + (x : ℤ) : ℤ) : ℝ) • bvec mixedZeckA (mixedQZh sh.q ε N (H + 1 + k)) ∈
            costlNearB mixedZeckA (mixedQZh sh.q ε N (H + 1 + k - 1))
              (mixedQZh sh.q ε N (H + 1 + k)) (1 / R)) := by
        intro n hn
        rw [hT, mem_filter] at hn
        rw [mem_filter]
        refine ⟨hn.1, ?_⟩
        rw [show H + 1 + (k : ℕ) - 1 = H + k by omega]
        have := hVN i (A₀ + n) (by omega)
        unfold mixedQVR at this
        rw [← this]
        exact hn.2.2
      have hQr1 : Q ^ (H + 1) ≤ Q ^ (H + 1 + (k : ℕ)) := pow_le_pow_right₀ hQ1.le (by omega)
      have hQrJ : Q ^ (H + 1 + (k : ℕ)) ≤ Q ^ Jz := pow_le_pow_right₀ hQ1.le hk
      have hB0 : (0 : ℝ) ≤ pp.B₀ := Nat.cast_nonneg _
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hLη : (0 : ℝ) ≤ (L : ℝ) ^ (-η) := by positivity
      refine (Nat.cast_le.mpr (card_le_card hsub')).trans ?_
      refine hcc sh.q ε N hQ (H + 1 + k) (by omega) R hR16 hR2 L hL A₀ V (by rw [hVd, hss])
        pp.B₀ (Λ := Λ) pp.B₀_pos (by rw [← hss, hcoeff]; exact mixedQ_lead_ge pp hlead hBl i)
        (by rw [← hss, hcoeff]; exact hΛ i) (hup.trans (by gcongr)) (le_trans ?_ hlow)
      gcongr
    · have : T (i, k) = ∅ := by
        rw [hT]
        exact filter_eq_empty_iff.mpr fun n _ h => hk h.1
      rw [this, card_empty, Nat.cast_zero]
      exact hBnd0
  calc (((range L).filter (fun n : ℕ => mixedQGridBad pp Lstar ε N Jz (A₀ + n))).card : ℝ)
      ≤ ((univ.biUnion T).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ c, ((T c).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c : Fin sh.ng × Fin (mixedQnZ sh.q sh.s Lstar ε N), Bnd :=
        sum_le_sum fun c _ => hTc c
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]

open Classical in
/-- Paper: `cllt:mixed-translation`, case Q (copy of `PisotNumeration.COst.costs_termchange_card`): the
points of a box with a high-word change within `Z`. -/
theorem mixedQ_termchange_card (A₀ : ℤ) (L Lp Z : ℕ) (hLp : 1 ≤ Lp)
    (hmono : ∀ i, Monotone (fun n : ℕ => mixedQVN pp i (A₀ + n))) (Dmax : ℕ)
    (hD : ∀ i, mixedQVN pp i (A₀ + ((L + Z : ℕ) : ℤ)) ≤ mixedQVN pp i A₀ + Dmax) :
    (((range L).filter (fun n : ℕ => mixedQTermChange pp Lp Z (A₀ + n))).card : ℝ) ≤
      (sh.ng : ℕ) * (Z * (((Dmax + COst.q mixedZeckA Lp) /
        COst.q mixedZeckA (Lp - 1) : ℕ) + 1 : ℝ)) := by
  have hb := mixedZeckA_bounded
  set T : Fin sh.ng → Finset ℕ := fun c =>
    (range L).filter (fun n => ∃ w ≤ Z, ∃ i, Lp ≤ i ∧
      digit mixedZeckA i ((fun n : ℕ => mixedQVN pp c (A₀ + n)) (n + w)) ≠
        digit mixedZeckA i ((fun n : ℕ => mixedQVN pp c (A₀ + n)) n)) with hT
  have hsub : (range L).filter (fun n : ℕ => mixedQTermChange pp Lp Z (A₀ + n)) ⊆
      univ.biUnion T := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hnL, i, w, hw, l, hl, hne⟩ := hn
    rw [mem_biUnion]
    refine ⟨i, mem_univ _, mem_filter.mpr ⟨hnL, w, hw, l, hl, ?_⟩⟩
    simp only
    rwa [show A₀ + ((n + w : ℕ) : ℤ) = A₀ + n + w by push_cast; ring]
  have hTc : ∀ c, ((T c).card : ℝ) ≤ Z * (((Dmax + COst.q mixedZeckA Lp) /
      COst.q mixedZeckA (Lp - 1) : ℕ) + 1 : ℝ) := by
    intro i
    set top := max (Lp + 1) (mixedQVN pp i (A₀ + ((L + Z : ℕ) : ℤ)) + 1) with htop
    have htopq : (fun n : ℕ => mixedQVN pp i (A₀ + n)) (L + Z) < COst.q mixedZeckA top := by
      simp only
      calc mixedQVN pp i (A₀ + ((L + Z : ℕ) : ℤ))
          < COst.q mixedZeckA (mixedQVN pp i (A₀ + ((L + Z : ℕ) : ℤ)) + 1) := cost_lt_q_succ hb _
        _ ≤ COst.q mixedZeckA top := cost_q_mono hb (le_max_right _ _)
    have h := costs_high_count hb hLp (by omega : Lp < top) _ (hmono i) L Z htopq
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : (mixedQVN pp i (A₀ + ((L + Z : ℕ) : ℤ)) - mixedQVN pp i (A₀ + ((0 : ℕ) : ℤ)) +
        COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) ≤
          (Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) :=
      Nat.div_le_div_right (by
        have := hD i
        have e0 : A₀ + ((0 : ℕ) : ℤ) = A₀ := by simp
        rw [e0]; omega)
    exact_mod_cast Nat.add_le_add_right this 1
  calc (((range L).filter (fun n : ℕ => mixedQTermChange pp Lp Z (A₀ + n))).card : ℝ)
      ≤ ((univ.biUnion T).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ c, ((T c).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c : Fin sh.ng, (Z * (((Dmax + COst.q mixedZeckA Lp) /
        COst.q mixedZeckA (Lp - 1) : ℕ) + 1 : ℝ)) := sum_le_sum fun c _ => hTc c
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]

/-- Off the high-word changes, the high parts are constant on the translates. -/
theorem mixedQ_high_const (Lp Z : ℕ) (z : ℤ) (hz : ¬ mixedQTermChange pp Lp Z z) (w : ℕ)
    (hw : w ≤ Z) (i : Fin sh.ng) :
    costsHigh mixedZeckA Lp (mixedQVN pp i (z + w)) = costsHigh mixedZeckA Lp (mixedQVN pp i z) :=
  costs_high_eq mixedZeckA_bounded fun l hl => by
    by_contra hne
    exact hz ⟨i, w, hw, l, hl, hne⟩

open Classical in
/-- Paper: `cllt:mixed-translation`, case Q, "It differs only near … endpoints": the points of a
box at which some `φ R_i(z)` is `N^{-A_*}`-near a right endpoint of the level-`h_{H_z}` arcs, by
`MixedQArcStatement`, given the gap `‖f φ A m_i^s‖ ≥ N^{-2K^4}` (`1 ≤ |f| ≤ N^{2K}`). -/
theorem mixedQ_smoothbad_card (harc : MixedQArcStatement) {s : ℕ} (hs : 1 ≤ s) {K : ℕ}
    (hK : 10 ^ 8 * (s + 1) ^ 6 * 4 ^ s ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ {sh : MixedQShape} (pp : MixedQSPoly sh), sh.s = s →
      ∀ ε : ℝ,
      (∀ i, ∀ f : ℤ, 1 ≤ |(f : ℝ)| → |(f : ℝ)| ≤ N ^ (2 * (K : ℝ)) →
        N ^ (-(2 * (K : ℝ) ^ 4)) ≤
          circleNorm ((f : ℝ) * (mixedPhi * ((pp.P.leadingCoeff : ℝ) * (pp.mm i : ℝ) ^ s)))) →
      ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      (((range L).filter (fun n : ℕ =>
          mixedQSmoothBad pp ε N (N ^ (-mixedAstar s)) (A₀ + n))).card : ℝ) ≤
        sh.ng * (3 * COst.q mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N)) *
          N ^ (-mixedAstar s) * L) := by
  obtain ⟨N₀, hN₀⟩ := harc s hs K hK
  refine ⟨max N₀ 1, fun N hN' {sh} pp hss ε hgap L hL A₀ => ?_⟩
  have hN : N₀ ≤ N := le_of_max_le_left hN'
  have hN1 : (1 : ℝ) ≤ N := le_of_max_le_right hN'
  set h := mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N) with hh
  set B : Finset ℝ := (range (COst.q mixedZeckA h)).image (mixedQZBreak h) with hB
  have hBc : (B.card : ℝ) ≤ COst.q mixedZeckA h := by
    exact_mod_cast card_image_le.trans (card_range _).le
  set T : Fin sh.ng → Finset ℕ := fun i => (range L).filter (fun n : ℕ => ∃ b ∈ B,
    circleNorm ((Polynomial.C mixedPhi * mixedQPoly pp.P (pp.mm i) 0).eval
      ((A₀ + n : ℤ) : ℝ) - b) ≤ N ^ (-mixedAstar s)) with hT
  have hsub : (range L).filter (fun n : ℕ =>
      mixedQSmoothBad pp ε N (N ^ (-mixedAstar s)) (A₀ + n)) ⊆ univ.biUnion T := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hnL, i, u, hu, hc⟩ := hn
    rw [mem_biUnion]
    refine ⟨i, mem_univ _, mem_filter.mpr ⟨hnL, mixedQZBreak h u,
      mem_image.mpr ⟨u, mem_range.mpr hu, rfl⟩, ?_⟩⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact hc
  have hTc : ∀ i, ((T i).card : ℝ) ≤
      3 * COst.q mixedZeckA h * N ^ (-mixedAstar s) * L := by
    intro i
    have hdeg : (Polynomial.C mixedPhi * mixedQPoly pp.P (pp.mm i) 0).natDegree ≤ s := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [mixedQVR_degree pp i, hss]
    have hco : (Polynomial.C mixedPhi * mixedQPoly pp.P (pp.mm i) 0).coeff s =
        mixedPhi * ((pp.P.leadingCoeff : ℝ) * (pp.mm i : ℝ) ^ s) := by
      rw [Polynomial.coeff_C_mul, ← hss, mixedQVR_coeff pp i]
    have h1 := hN₀ N hN _ hdeg (fun f hf1 hf2 => by rw [hco]; exact hgap i f hf1 hf2) L hL A₀ B
    refine h1.trans ?_
    have hN0 : (0 : ℝ) ≤ N ^ (-mixedAstar s) := by
      have : (0 : ℝ) < N := by linarith
      positivity
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBc (by norm_num : (0 : ℝ) ≤ 3))
      (mul_nonneg hN0 hL0)
    nlinarith
  calc (((range L).filter (fun n : ℕ =>
        mixedQSmoothBad pp ε N (N ^ (-mixedAstar s)) (A₀ + n))).card : ℝ)
      ≤ ((univ.biUnion T).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ c, ((T c).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c : Fin sh.ng, 3 * COst.q mixedZeckA h * N ^ (-mixedAstar s) * L :=
        sum_le_sum fun c _ => hTc c
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]

end bad

end GelfondSarnak.LocalLaws
