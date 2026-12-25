import GelfondSarnak.LocalLaws.RankPlltScore
import GelfondSarnak.LocalLaws.RankMnLaws
import GelfondSarnak.PisotNumeration.CAlgResidue

/-!
# Theorem `cllt:pllt` and Corollary `cllt:multinacci`, from the moment comparison

Paper, `appendices/pisot-laws.tex`, Theorem `cllt:pllt` and its proof (Sections
`cllt:pmarkov`, `cllt:pisot-inner`, "The common local inversion"), and Corollary
`cllt:multinacci`.

The theorems of this file have one hypothesis `hM`, the moment comparison (cllt:pmom)
`PlltMomentInputStatement`, proved as `plltMomentInput_holds` in `RankMomStage2.lean`:

* `plltStatement_of : PlltMomentInputStatement → PlltStatement`;
* `plltResonanceReplacement_of : PlltMomentInputStatement → PlltResonanceReplacementStatement`;
* `clltMultinacci_of : PlltMomentInputStatement → CLLTMultinacciStatement`.

The proof uses the cap constants (`RankPlltCap`), the common inversion
(`pllt_inversion_core`), the score comparison (`pllt_scoreInner`), the full-torus bound from
`c:pisot-character`/`c:rank-character` (`pllt_offCentre`, Barge's weak finiteness), and the
multinacci residue law (`multinacciResidue_holds`, from `rankCongruenceInput_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-! ### Elementary facts -/

theorem pllt_polylog_lt_sqrt (C a : ℝ) (ha : 0 < a) :
    ∃ L₂ : ℝ, 1 ≤ L₂ ∧ ∀ L : ℝ, L₂ ≤ L → C * Real.log L ^ 12 < a * Real.sqrt L := by
  have hev := Real.tendsto_sqrt_atTop.eventually
    ((eventually_polylog_le 12 (2 ^ 13 * (|C| + 1) / a)).and (eventually_ge_atTop 1))
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 hev
  refine ⟨max L₂ 1, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨h1, h2⟩ := hL₂ L (le_trans (le_max_left _ _) hL)
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  set u := Real.sqrt L with hu
  have hu0 : 0 < u := lt_of_lt_of_le one_pos h2
  have hlog : Real.log L = 2 * Real.log u := by
    rw [hu, Real.log_sqrt (by linarith)]; ring
  have hlu : 0 ≤ Real.log u := Real.log_nonneg h2
  have hC1 : 0 < |C| + 1 := by positivity
  have h3 : (Real.log u) ^ 12 ≤ a * u / (2 ^ 13 * (|C| + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have := h1
    rw [div_mul_eq_mul_div, div_le_iff₀ ha] at this
    linarith
  have h4 : C * Real.log L ^ 12 ≤ |C| * (2 ^ 12 * Real.log u ^ 12) := by
    rw [hlog, mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) le_rfl
  have h5 : |C| * (2 ^ 12 * Real.log u ^ 12) ≤ |C| * (2 ^ 12 * (a * u / (2 ^ 13 * (|C| + 1)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (abs_nonneg _)
  have h6 : |C| * (2 ^ 12 * (a * u / (2 ^ 13 * (|C| + 1)))) = a * u * (|C| / (2 * (|C| + 1))) := by
    field_simp
  have h7 : |C| / (2 * (|C| + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
  have h8 : a * u * (|C| / (2 * (|C| + 1))) < a * u := by
    have : 0 < a * u := mul_pos ha hu0
    nlinarith
  linarith

theorem exists_prime_of_plawProb_pos {X : ℝ} {E : ℕ → Prop} (h : 0 < plawProb true X E) :
    ∃ p : ℕ, p.Prime ∧ E p := by
  classical
  by_contra hne
  push Not at hne
  have hzero : plawCount true X E = 0 := by
    unfold plawCount
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hE : E n
    · have hp : ¬ n.Prime := fun hp => hne n hp hE
      simp [hE, mainSamplingWeight, ArithmeticWeight.value, hp]
    · simp [hE]
  unfold plawProb at h
  rw [hzero, zero_div] at h
  exact lt_irrefl 0 h

/-! ### The scores and their digit systems -/

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

theorem pllt_scoreDigits_of_score {z : ℤ → ℤ} (hz : PlltScore β z) :
    ∃ (a : ℕ → ℕ → ℕ) (c : ℝ), PlltScoreDigits β z a c := by
  rcases hz with hz | ⟨m, bstar, c, hm, hc, htr, hz⟩
  · exact ⟨_, 1, Or.inl ⟨hz, rfl, rfl⟩⟩
  · exact ⟨rankDigitAt β m, c, Or.inr ⟨m, bstar, c, hm, hc, htr, hz, rfl, rfl⟩⟩

/-! ### The local law -/

/-- Paper: Theorem `cllt:pllt`, (cllt:plltformula) with the exact residue probability, for one
score, one polynomial, one `C₀` and one sample, from (cllt:pmom). -/
theorem pllt_localLaw_of (hM : PlltMomentInputStatement) (hP : IsPisot β)
    (hnon : ∀ n : ℤ, (n : ℝ) ≠ β) {μ σsq : ℝ} (hc : PlltCapConstants β μ σsq) {z : ℤ → ℤ}
    (hz : PlltScore β z) (P : Polynomial ℚ) (hint : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (C₀ : ℝ) (ps : Bool) :
    PlltLocalLaw β (resonanceD β) μ σsq z P C₀ ps := by
  obtain ⟨a, c, hzd⟩ := pllt_scoreDigits_of_score β hz
  obtain ⟨cm, Cm, X₀m, hcm, hmom⟩ := hM β hP hnon μ σsq hc z a c hzd P hint hdeg hlead C₀
  obtain ⟨CR, X₁, hinner⟩ := pllt_scoreInner β hP hzd P hdeg C₀
  obtain ⟨Aoff, coff, hA, hco, hoff⟩ := pllt_offCentre β hP hnon z hz P hint hdeg hlead
  have hD : 1 ≤ resonanceD β := calg_resonanceD_pos hP
  obtain ⟨C, X₀i, hinv⟩ := pllt_inversion_core hP hc P.natDegree (resonanceD β) hdeg hD cm Cm
    CR Aoff coff hcm hA hco
  refine ⟨C, max (max X₀m X₁) (max X₀i 2), fun X hX b hb k => ?_⟩
  have hXm : X₀m ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXi : X₀i ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  exact hinv X hXi ps (fun n => z (intEval P n + b))
    (fun n => plltInnerSum β P.natDegree X a (intEval P n + b) - μ * plawL β P.natDegree X)
    (hmom X hXm ps b hb)
    (fun n hn => Eq.trans_le (by congr 1; ring) (hinner X hX1 b hb n hn))
    (fun θ => hoff X hX2 ps b θ) k

/-! ### Prime attainment -/

/-- Paper: Theorem `cllt:pllt`, last sentence: "For positive limiting prime probability at
fixed `b`, take `X = β^{k/(sμ_+)}`. The main term is `≫ k^{−1/2}` and the error is
`o(k^{−1/2})`, proving prime attainment." -/
theorem pllt_primeAttain_of_law {β : ℝ} (hβ : 1 < β) {D : ℕ} (hD : 1 ≤ D) {μ σsq : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σsq) {z : ℤ → ℤ} {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree)
    (hlaw : ∀ C₀ : ℝ, PlltLocalLaw β D μ σsq z P C₀ true) : PlltPrimeAttainment D z P := by
  intro b r ⟨δ, hδ, hev⟩
  obtain ⟨C, X₀, hlaw'⟩ := hlaw b
  obtain ⟨Xδ, hXδ⟩ := eventually_atTop.1 hev
  set s := P.natDegree with hsdef
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hdeg
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hβ0 : 0 < β := by linarith
  set a : ℝ := D * δ / Real.sqrt (2 * Real.pi * σsq) with hadef
  have ha : 0 < a := by positivity
  obtain ⟨L₂, hL₂1, hL₂⟩ := pllt_polylog_lt_sqrt |C| a ha
  set M : ℝ := max (max X₀ Xδ) 2 with hM
  have hM0 : 0 < M := lt_of_lt_of_le two_pos (le_max_right _ _)
  set k₀ : ℝ := max (s * μ * Real.logb β M) (μ * L₂) with hk₀
  refine eventually_atTop.2 ⟨⌈k₀⌉, fun k hk hkr => ?_⟩
  have hkk₀ : k₀ ≤ k := Int.ceil_le.1 hk
  set X : ℝ := β ^ ((k : ℝ) / (s * μ)) with hX
  have hXM : M ≤ X := by
    have h1 : Real.logb β M ≤ (k : ℝ) / (s * μ) := by
      rw [le_div_iff₀ (by positivity)]
      have := le_trans (le_max_left _ _) hkk₀
      linarith
    calc M = β ^ Real.logb β M := (Real.rpow_logb hβ0 hβ.ne' hM0).symm
      _ ≤ X := Real.rpow_le_rpow_of_exponent_le hβ.le h1
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hXM
  have hL : plawL β s X = k / μ := by
    unfold plawL
    rw [hX, Real.logb_rpow hβ0 hβ.ne']
    field_simp
  have hLL₂ : L₂ ≤ k / μ := by
    rw [le_div_iff₀ hμ]
    have := le_trans (le_max_right _ _) hkk₀
    linarith
  set L : ℝ := k / μ with hLdef
  have hL1 : 1 ≤ L := le_trans hL₂1 hLL₂
  have hL0 : 0 < L := by linarith
  have hXs : 1 ≤ X ^ s := one_le_pow₀ (by linarith)
  have hb : (b : ℝ) ≤ b * X ^ s := le_mul_of_one_le_right (Nat.cast_nonneg _) hXs
  have h1 := hlaw' X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXM) b hb k
  rw [hL] at h1
  have hρ : δ ≤ plawResidue true D z P X b k := by
    have h2 := hXδ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXM)
    have hEq : (fun n => z (intEval P n + b) ≡ k [ZMOD (D : ℤ)]) =
        (fun n => z (intEval P n + b) ≡ r [ZMOD (D : ℤ)]) :=
      funext fun n => propext ⟨fun h => h.trans hkr, fun h => h.trans hkr.symm⟩
    unfold plawResidue at h2 ⊢
    rw [hEq]; exact h2
  have hG : plawGauss μ σsq L k = 1 / Real.sqrt (2 * Real.pi * σsq * L) := by
    unfold plawGauss
    rw [hLdef, mul_div_cancel₀ _ hμ.ne', sub_self]
    simp
  rw [hG] at h1
  have hsq : Real.sqrt (2 * Real.pi * σsq * L) = Real.sqrt (2 * Real.pi * σsq) * Real.sqrt L :=
    Real.sqrt_mul (by positivity) L
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsq0 : 0 < Real.sqrt (2 * Real.pi * σsq) := Real.sqrt_pos.2 (by positivity)
  have hmain : a / Real.sqrt L ≤ D * plawResidue true D z P X b k *
      (1 / Real.sqrt (2 * Real.pi * σsq * L)) := by
    rw [hsq, hadef]
    have : D * δ ≤ D * plawResidue true D z P X b k := mul_le_mul_of_nonneg_left hρ hD0.le
    rw [div_div, mul_one_div]
    exact div_le_div_of_nonneg_right this (by positivity)
  have herr : |C| * Real.log L ^ 12 / L < a / Real.sqrt L := by
    have h3 := hL₂ L hLL₂
    have hLs : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL0.le).symm
    rw [div_lt_div_iff₀ hL0 hsqL]
    calc |C| * Real.log L ^ 12 * Real.sqrt L < a * Real.sqrt L * Real.sqrt L :=
          mul_lt_mul_of_pos_right h3 hsqL
      _ = a * L := by rw [mul_assoc, ← hLs]
  have hC : C * Real.log L ^ 12 / L ≤ |C| * Real.log L ^ 12 / L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (pow_nonneg (Real.log_nonneg hL1) 12)) hL0.le
  have hpos : 0 < plawProb true X (fun n => z (intEval P n + b) = k) := by
    have := (abs_le.1 h1).1
    linarith
  exact exists_prime_of_plawProb_pos hpos

/-! ### Theorem `cllt:pllt` -/

/-- Paper: Theorem `cllt:pllt` (= `cllt:gllt`), from the moment comparison (cllt:pmom). -/
theorem plltStatement_of (hM : PlltMomentInputStatement) : PlltStatement := by
  intro β _ hP hnon
  refine ⟨pllt_capConstants_exist hP, fun μ σsq hc => ⟨pllt_mu_pos hP hc, pllt_sigma_pos hP hc,
    fun z hz P hint hdeg hlead => ⟨fun C₀ ps =>
      pllt_localLaw_of β hM hP hnon hc hz P hint hdeg hlead C₀ ps, ?_⟩⟩⟩
  exact pllt_primeAttain_of_law hP.2.1 (calg_resonanceD_pos hP) (pllt_mu_pos hP hc)
    (pllt_sigma_pos hP hc) hdeg
    (fun C₀ => pllt_localLaw_of β hM hP hnon hc hz P hint hdeg hlead C₀ true)

end GelfondSarnak.LocalLaws
