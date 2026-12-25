import GelfondSarnak.PisotNumeration.CXFcmDecomp
import GelfondSarnak.PisotNumeration.CFCmpTransfer

/-!
# Box bounds of the two centred halves and the weight transfer

Paper, proof of Theorem `c:full-automata`, the end of the paragraph before (c:full-centred):
"Theorem `c:matrix-cube` and weight transfer give, uniformly in shifts, intervals, progressions
and twists, (c:full-centred)". As in `c:finite-state-comparison`, the transfer of the proof of
`c:pisot-character` (`cfcmp_dyadic_bound`) turns Type I and averaged Type II box
bounds of a one-bounded summand into the power estimate for the five standard weights. It is
applied to each of the two centred halves `D_±` of `cxfcm_decomp` separately (the final sum is
linear in the summand, so no mixed Type II bounds are needed).

* `cxfcmHalf D P b Q₀ n = ½ e(Q₀(n)) D((P(n))_+ + b)`: the halved summand of a half;
* `CXFcmBoxBounds D P k bexp κ Cb Z₀`: Type I and averaged Type II box bounds (saving `Z^{-κ}`)
  of the halved summand at every scale `Z ≥ Z₀`, uniformly in the shift and the twist of
  degree `≤ k` (the analogue of `CFCmpBoxBounds`, without a cut);
* `cxfcm_power_of_box`: box bounds with twist degree `max k 1` give the power estimate for a
  summand bounded by `2`;
* `CXFcmPosBoxStatement`, `CXFcmNegBoxStatement`: the box bounds of the positive centred half
  `D_+` (positive retained window, case (B)) and of the negative centred half `D_−` (negative
  retained window of `c:negative-window`);
* `cxfcm_comparison_of_boxes`: the two box statements give `CXFcmStatement`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Arithmetic GelfondSarnak.Targets
  Finset

/-! ### The halved summand and its box bounds -/

/-- The halved summand `½ e(Q₀(n)) D((P(n))_+ + b)` of a half `D`. -/
def cxfcmHalf (D : ℕ → ℂ) (P : Polynomial ℚ) (b : ℕ) (Q₀ : Polynomial ℝ) (n : ℕ) : ℂ :=
  (1 / 2 : ℂ) * (eR (Q₀.eval (n : ℝ)) * D (cxfcmArg P b n))

/-- Type I and averaged Type II box bounds of the halved summand at all scales `Z ≥ Z₀`,
uniformly in the shift and the twist of degree `≤ k`. -/
def CXFcmBoxBounds (D : ℕ → ℂ) (P : Polynomial ℚ) (k : ℕ) (bexp κ Cb Z₀ : ℝ) : Prop :=
  ∀ Z : ℝ, Z₀ ≤ Z → ∀ (b : ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
    CFCmpBoxAt (cxfcmHalf D P b Q₀) Z bexp κ Cb

theorem cxfcm_half_norm_le {D : ℕ → ℂ} (hD : ∀ v, ‖D v‖ ≤ 2) (P : Polynomial ℚ) (b : ℕ)
    (Q₀ : Polynomial ℝ) (n : ℕ) : ‖cxfcmHalf D P b Q₀ n‖ ≤ 1 := by
  unfold cxfcmHalf
  rw [norm_mul, norm_mul, cchar_norm_eR, one_mul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h2]; linarith [hD (cxfcmArg P b n)]

/-- A linear phase is absorbed into the twist of the halved summand. -/
theorem cxfcm_half_linear (D : ℕ → ℂ) (P : Polynomial ℚ) (b : ℕ) (Q₀ : Polynomial ℝ)
    (θ' : ℝ) :
    (fun n : ℕ => cxfcmHalf D P b Q₀ n * e (θ' * (n : ℝ))) =
      cxfcmHalf D P b (Q₀ + Polynomial.C θ' * Polynomial.X) := by
  funext n
  unfold cxfcmHalf
  rw [cchar_eR_eq_e, cchar_eR_eq_e]
  have : e ((Q₀ + Polynomial.C θ' * Polynomial.X).eval (n : ℝ)) =
      e (Q₀.eval (n : ℝ)) * e (θ' * (n : ℝ)) := by
    rw [← e_add]; congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [this]; ring

/-- The lower end of a cut may be raised to `1`: the indices are positive integers. -/
def cxfcmCutOne (cut : ProgressionCut) : ProgressionCut :=
  { cut with lower := max cut.lower 1 }

theorem cxfcm_cutOne_indices (cut : ProgressionCut) (N : ℕ) :
    (cxfcmCutOne cut).indices N = cut.indices N := by
  classical
  ext n
  simp only [ProgressionCut.indices, cxfcmCutOne, Finset.mem_filter, Finset.mem_Icc,
    max_le_iff]
  constructor
  · rintro ⟨h1, ⟨h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨h2, by exact_mod_cast h1.1⟩, h3⟩

set_option maxHeartbeats 400000 in
/-- Paper: c:full-automata, (c:full-centred), the weight transfer for one half: box bounds of
the halved summand with twist degree `max k 1` give the power estimate for the five weights,
uniformly in the shift, intervals, progressions and twists of degree `≤ k`, with `η = κ/8`. -/
theorem cxfcm_power_of_box {D : ℕ → ℂ} (hD : ∀ v, ‖D v‖ ≤ 2)
    (P : Polynomial ℚ) (k : ℕ) {bexp κ Cb Z₀ : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hbb : CXFcmBoxBounds D P (max k 1) bexp κ Cb Z₀) :
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (w : ArithmeticWeight) (b : ℕ) (cut : ProgressionCut), cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
            (eR (Q₀.eval (n : ℝ)) * D (cxfcmArg P b n))‖ ≤ C * X ^ (1 - η) := by
  obtain ⟨C₀, hC₀, hdy⟩ := cfcmp_dyadic_bound (Cb := Cb) (Z₀ := Z₀) hb0 hb1 hκ0 hκ1
  refine ⟨κ / 8, 4 * C₀ * (48 / κ) ^ 6, by positivity, ?_⟩
  intro X hX w b cut hu Q₀ hQ₀
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set g : ℕ → ℂ := cxfcmHalf D P b Q₀ with hg
  have hgb : ∀ n, ‖g n‖ ≤ 1 := fun n => cxfcm_half_norm_le hD P b Q₀ n
  have hbox : ∀ Z : ℝ, Z₀ ≤ Z → X ^ (1 / 2 : ℝ) ≤ Z → Z ≤ X →
      ∀ θ' : ℝ, CFCmpBoxAt (fun n => g n * e (θ' * (n : ℝ))) Z bexp κ Cb := by
    intro Z hZ₀ _ _ θ'
    rw [hg, cxfcm_half_linear D P b Q₀ θ']
    exact hbb Z hZ₀ b _ (cchar_natDegree_linear Q₀ θ' hQ₀)
  have hmain := hdy X hX g hgb hbox w (cxfcmCutOne cut) (le_max_right _ _) hu
  rw [cxfcm_cutOne_indices] at hmain
  have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
        (eR (Q₀.eval (n : ℝ)) * D (cxfcmArg P b n)) =
      2 * ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * g n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hg, cxfcmHalf]; ring
  rw [hsum, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hlog := cfcmp_log_pow_le hκ0 hX1
  have h2X : (2 * X) ^ (κ / 8) ≤ 2 * X ^ (κ / 8) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    have : (2 : ℝ) ^ (κ / 8) ≤ 2 := by
      calc (2 : ℝ) ^ (κ / 8) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hX0.le _)
  have hXa : X * X ^ (κ / 8) * X ^ (-(κ / 4)) = X ^ (1 - κ / 8) := by
    rw [← Real.rpow_one_add' hX0.le (by positivity), ← Real.rpow_add hX0]
    · congr 1; ring
  have hc6 : 0 ≤ (48 / κ) ^ 6 := by positivity
  have hXc : 0 ≤ X ^ (-(κ / 4)) := Real.rpow_nonneg hX0.le _
  calc 2 * ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * g n‖
      ≤ 2 * (C₀ * X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ ≤ 2 * (C₀ * X * ((48 / κ) ^ 6 * (2 * X ^ (κ / 8))) * X ^ (-(κ / 4))) := by
        gcongr
        exact hlog.trans (mul_le_mul_of_nonneg_left h2X hc6)
    _ = 4 * C₀ * (48 / κ) ^ 6 * (X * X ^ (κ / 8) * X ^ (-(κ / 4))) := by ring
    _ = 4 * C₀ * (48 / κ) ^ 6 * X ^ (1 - κ / 8) := by rw [hXa]

/-! ### The box statements of the two halves -/

/-- Paper: proof of c:full-automata, the first term of (c:full-centred): the Type I and
averaged Type II box bounds of the positive centred half `D_+ = o (T_+ − T̄_+) T_− e_in`
(positive retained entry, sampling case (B), the four tests of c:arithmetic-sampling), for every
twist degree. -/
def CXFcmPosBoxStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
    M.step 0 M.initial = M.initial →
  ∀ (FrP : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ), (∀ s x, ‖o s x‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ, ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 / 2 ∧
    CXFcmBoxBounds (cxfcmPos FrP rad o) P k bexp κ Cb Z₀

/-- Paper: proof of c:full-automata, the second term of (c:full-centred): the Type I and
averaged Type II box bounds of the negative centred half `D_− = o T̄_+ (T_− − T̄_−) e_in`
(negative retained entry of c:negative-window), for every twist degree. -/
def CXFcmNegBoxStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
    M.step 0 M.initial = M.initial →
  ∀ (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ),
    (∀ s x, ‖o s x‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ, ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 / 2 ∧
    CXFcmBoxBounds (cxfcmNeg FrP FrN rad o) P k bexp κ Cb Z₀

/-- Paper: c:full-automata, (c:full-centred): the box bounds of the two centred halves give the
centred comparison of the complete preperiod (two-factor decomposition and weight transfer). -/
theorem cxfcm_comparison_of_boxes (hpos : CXFcmPosBoxStatement) (hneg : CXFcmNegBoxStatement) :
    CXFcmStatement := by
  intro β _ hP hβZ hB S _ _ M h0 FrP FrN rad o ho P hPI hP1 hlead hPpos k
  have hβ : 1 < β := hP.2.1
  obtain ⟨b₁, κ₁, C₁, Z₁, hb₁0, hb₁1, hκ₁0, hκ₁1, hbox₁⟩ :=
    hpos β hP hβZ hB S M h0 FrP rad o ho P hPI hP1 hlead hPpos (max k 1)
  obtain ⟨b₂, κ₂, C₂, Z₂, hb₂0, hb₂1, hκ₂0, hκ₂1, hbox₂⟩ :=
    hneg β hP hβZ hB S M h0 FrP FrN rad o ho P hPI hP1 hlead hPpos (max k 1)
  obtain ⟨η₁, D₁, hη₁, hT₁⟩ := cxfcm_power_of_box (cxfcm_pos_norm_le FrP rad ho) P k hb₁0
    hb₁1 hκ₁0 hκ₁1 hbox₁
  obtain ⟨η₂, D₂, hη₂, hT₂⟩ := cxfcm_power_of_box (cxfcm_neg_norm_le FrP FrN rad ho) P k
    hb₂0 hb₂1 hκ₂0 hκ₂1 hbox₂
  refine ⟨min η₁ η₂, max D₁ 0 + max D₂ 0, lt_min hη₁ hη₂, ?_⟩
  intro X hX w b cut hu Q₀ hQ₀
  have hX1 : 1 ≤ X := by linarith
  have hsplit : ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * cxfcmSummand FrP FrN rad o P b Q₀ n =
      ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
          (eR (Q₀.eval (n : ℝ)) * cxfcmPos FrP rad o (cxfcmArg P b n)) +
        ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
          (eR (Q₀.eval (n : ℝ)) * cxfcmNeg FrP FrN rad o (cxfcmArg P b n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold cxfcmSummand
    rw [cxfcm_decomp hβ h0]
    ring
  have hmono : ∀ η : ℝ, min η₁ η₂ ≤ η → X ^ (1 - η) ≤ X ^ (1 - min η₁ η₂) := fun η h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXp : 0 ≤ X ^ (1 - min η₁ η₂) := Real.rpow_nonneg (by linarith) _
  have e1 := hT₁ X hX w b cut hu Q₀ hQ₀
  have e2 := hT₂ X hX w b cut hu Q₀ hQ₀
  have e1' : D₁ * X ^ (1 - η₁) ≤ max D₁ 0 * X ^ (1 - min η₁ η₂) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left (hmono η₁ (min_le_left _ _)) (le_max_right _ _))
  have e2' : D₂ * X ^ (1 - η₂) ≤ max D₂ 0 * X ^ (1 - min η₁ η₂) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left (hmono η₂ (min_le_right _ _)) (le_max_right _ _))
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ max D₁ 0 * X ^ (1 - min η₁ η₂) + max D₂ 0 * X ^ (1 - min η₁ η₂) := by linarith
    _ = (max D₁ 0 + max D₂ 0) * X ^ (1 - min η₁ η₂) := by ring

end GelfondSarnak.PisotNumeration
