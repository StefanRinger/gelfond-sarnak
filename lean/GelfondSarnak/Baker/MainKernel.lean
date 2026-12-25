import GelfondSarnak.Baker.Plan
import LambertDigits.Transcendence.LinearForms.DyadicClosure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Combining the five steps of Cijsouw–Waldschmidt for three logarithms

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Cijsouw–Waldschmidt, Compositio Math. 34 (1977),
§4, Step 2 (descent induction) and Step 3 (terminal polynomial). This file proves
`TripleKernelStatement`: the five statements of `GelfondSarnak/Baker/Plan.lean` give
`BakerTripleStatement`. Structure follows `LambertDigits/Transcendence/LinearForms/
Kernel.lean`, with three exponential indices and the explicit choice `ℓ = log₂ H + 1`, `W = ν +
log₂ B + log₂ H + 2`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms Height

/-! ## Terminal step -/

theorem triple_terminal_zero {P : TripleParameters} {J : ℕ} {c : TripleCoefficients P}
    (hs : tripleSupport P J c) (h₁ : P.L₁ < 2 ^ J) (h₂ : P.L₂ < 2 ^ J) (h₃ : P.L₃ < 2 ^ J)
    (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1))
    (hne : i ≠ 0 ∨ j ≠ 0 ∨ l ≠ 0) : c t i j l = 0 := by
  apply hs t i j l
  have key : ∀ (n L : ℕ), L < 2 ^ J → n ≠ 0 → L < n * 2 ^ J := by
    intro n L hL hn
    have : 2 ^ J ≤ n * 2 ^ J := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ J) (Nat.one_le_iff_ne_zero.mpr hn)
    exact hL.trans_le this
  rcases hne with hi | hj | hl
  · exact Or.inl (key _ _ h₁ (fun h => hi (Fin.ext h)))
  · exact Or.inr (Or.inl (key _ _ h₂ (fun h => hj (Fin.ext h))))
  · exact Or.inr (Or.inr (key _ _ h₃ (fun h => hl (Fin.ext h))))

theorem triple_terminal_slice_nonzero {P : TripleParameters} {J : ℕ}
    {c : TripleCoefficients P}
    (hs : tripleSupport P J c) (h₁ : P.L₁ < 2 ^ J) (h₂ : P.L₂ < 2 ^ J) (h₃ : P.L₃ < 2 ^ J)
    (hc : tripleNonzero P c) : ∃ t, c t 0 0 0 ≠ 0 := by
  obtain ⟨t, i, j, l, h⟩ := hc
  have hi : i = 0 := by
    by_contra hi
    exact h (triple_terminal_zero hs h₁ h₂ h₃ t i j l (Or.inl hi))
  have hj : j = 0 := by
    by_contra hj
    exact h (triple_terminal_zero hs h₁ h₂ h₃ t i j l (Or.inr (Or.inl hj)))
  have hl : l = 0 := by
    by_contra hl
    exact h (triple_terminal_zero hs h₁ h₂ h₃ t i j l (Or.inr (Or.inr hl)))
  subst hi hj hl
  exact ⟨t, h⟩

/-- At a terminal stage the jet of order zero is the Feldman polynomial of the `(0,0,0)` slice. -/
theorem tripleJet_terminal_eq (b : BakerPair) (w : b.K) {P : TripleParameters} (b₁ b₂ : ℤ)
    (N : ℕ) {J : ℕ} {c : TripleCoefficients P}
    (hs : tripleSupport P J c) (h₁ : P.L₁ < 2 ^ J) (h₂ : P.L₂ < 2 ^ J) (h₃ : P.L₃ < 2 ^ J)
    (z : ℝ) :
    tripleJet b w P b₁ b₂ N J 0 0 0 c z =
      (dyadicFeldmanPolynomial P.R P.M (fun t => (c t 0 0 0 : ℝ))).eval (z / (2 : ℝ) ^ J) := by
  classical
  unfold tripleJet
  simp only [Nat.mul_zero, pow_zero, inv_one, one_mul, Function.iterate_zero, id_eq, mul_one]
  have hzero : ∀ (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1))
      (l : Fin (P.L₃ + 1)), (i ≠ 0 ∨ j ≠ 0 ∨ l ≠ 0) → c t i j l = 0 :=
    fun t i j l h => triple_terminal_zero hs h₁ h₂ h₃ t i j l h
  rw [dyadicFeldmanPolynomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (0 : Fin (P.L₁ + 1))]
  · rw [Finset.sum_eq_single (0 : Fin (P.L₂ + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (P.L₃ + 1))]
      · simp [Polynomial.eval_smul, smul_eq_mul]
      · intro l _ hl
        rw [hzero t 0 0 l (Or.inr (Or.inr hl))]
        simp
      · simp
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro l _
      rw [hzero t 0 j l (Or.inr (Or.inl hj))]
      simp
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro l _
    rw [hzero t i j l (Or.inl hi)]
    simp
  · simp

/-- CW §4, Step 3: the terminal integer jets are impossible. -/
theorem triple_terminal_contradiction (b : BakerPair) (w : b.K) {P : TripleParameters}
    (b₁ b₂ : ℤ) (N : ℕ) {c : TripleCoefficients P} (hP : TripleParameterFacts P)
    (hs : tripleSupport P P.last c) (hc : tripleNonzero P c)
    (hj : tripleIntegerJets b w P b₁ b₂ N P.last c) : False := by
  obtain ⟨h₁, h₂, h₃⟩ := hP.support_ends
  apply dyadic_feldman_odd_roots_contradiction (F := ℝ) (fun t => (c t 0 0 0 : ℝ))
    (by
      obtain ⟨t, ht⟩ := triple_terminal_slice_nonzero hs h₁ h₂ h₃ hc
      exact ⟨t, by exact_mod_cast ht⟩)
    hP.roots_exceed_degree
  intro s hs' hodd
  rw [← tripleJet_terminal_eq b w b₁ b₂ N hs h₁ h₂ h₃ (s : ℝ)]
  exact hj 0 0 0 s (by simpa using hP.T_pos) hs' hodd

/-! ## Descent -/

/-- Finite descent induction with a fixed coefficient bound (CW §4, Step 2). -/
theorem triple_descent_contradiction (hK : tripleKummerParitySeparation)
    (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) (hKum : KummerTriple b w)
    (P : TripleParameters) (b₁ b₂ : ℤ) (N : ℕ) (hN : 1 ≤ N) (K : ℝ)
    (hP : TripleParameterFacts P)
    (hinit : ∃ c : TripleCoefficients P, tripleSupport P 0 c ∧ tripleNonzero P c ∧
      tripleCoefficientBound P c K ∧ tripleIntegerJets b w P b₁ b₂ N 0 c)
    (hhalf : ∀ J : ℕ, J < P.last → ∀ c : TripleCoefficients P,
      tripleSupport P J c → tripleCoefficientBound P c K →
        tripleIntegerJets b w P b₁ b₂ N J c → tripleHalfIntegerJets b w P b₁ b₂ N J c) :
    False := by
  have hstage : ∀ J : ℕ, J ≤ P.last →
      ∃ c : TripleCoefficients P, tripleSupport P J c ∧ tripleNonzero P c ∧
        tripleCoefficientBound P c K ∧ tripleIntegerJets b w P b₁ b₂ N J c := by
    intro J
    induction J with
    | zero => intro _; exact hinit
    | succ J ih =>
      intro hJ
      obtain ⟨c, hs, hc, hb, hj⟩ := ih (by omega)
      exact hK b w hw hKum P b₁ b₂ N hN J c K hs hc hb (hhalf J (by omega) c hs hb hj)
  obtain ⟨c, hs, hc, _hb, hj⟩ := hstage P.last le_rfl
  exact triple_terminal_contradiction b w b₁ b₂ N hP hs hc hj

/-- The five statements at one parameter point give the lower bound `exp(-scale 11) < |Λ|`. -/
theorem triple_lower_bound_at (hK : tripleKummerParitySeparation)
    (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) (hKum : KummerTriple b w)
    (ν H ℓ W : ℕ) (b₁ b₂ : ℤ) (N : ℕ) (hN : 1 ≤ N) (a_c g : ℝ)
    (hP : TripleParameterFacts (tripleParameters b.degree ν H ℓ W))
    (hsep : g * tripleScale ν 9 H ℓ W < tripleScale ν 10 H ℓ W / 1000)
    (hinit : let P := tripleParameters b.degree ν H ℓ W
      ∃ c : TripleCoefficients P, tripleSupport P 0 c ∧ tripleNonzero P c ∧
        tripleCoefficientBound P c (Real.exp (a_c * tripleScale ν 9 H ℓ W)) ∧
        tripleIntegerJets b w P b₁ b₂ N 0 c)
    (hgap : let P := tripleParameters b.degree ν H ℓ W
      ∀ J : ℕ, J < P.last → ∀ c : TripleCoefficients P, tripleSupport P J c →
        tripleCoefficientBound P c (Real.exp (a_c * tripleScale ν 9 H ℓ W)) →
        ∀ r k₁ k₂ s : ℕ, (r + k₁ + k₂) * 2 ^ (J + 1) < P.T →
          s < 2 ^ (J + 1) * P.S → Odd s →
          tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2) = 0 ∨
            Real.exp (-g * tripleScale ν 9 H ℓ W) ≤
              |tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2)|)
    (hupper : |tripleLinearForm b w b₁ b₂ N| ≤ Real.exp (-tripleScale ν 11 H ℓ W) →
      let P := tripleParameters b.degree ν H ℓ W
      ∀ J : ℕ, J < P.last → ∀ c : TripleCoefficients P, tripleSupport P J c →
        tripleCoefficientBound P c (Real.exp (a_c * tripleScale ν 9 H ℓ W)) →
        tripleIntegerJets b w P b₁ b₂ N J c →
        ∀ r k₁ k₂ s : ℕ, (r + k₁ + k₂) * 2 ^ (J + 1) < P.T →
          s < 2 ^ (J + 1) * P.S → Odd s →
          |tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2)| ≤
            Real.exp (-(tripleScale ν 10 H ℓ W / 1000))) :
    Real.exp (-tripleScale ν 11 H ℓ W) < |tripleLinearForm b w b₁ b₂ N| := by
  by_contra h
  have hsmall := le_of_not_gt h
  apply triple_descent_contradiction hK b w hw hKum (tripleParameters b.degree ν H ℓ W)
    b₁ b₂ N hN (Real.exp (a_c * tripleScale ν 9 H ℓ W)) hP hinit
  intro J hJ c hs hb hj r k₁ k₂ s hr hs' hodd
  rcases hgap J hJ c hs hb r k₁ k₂ s hr hs' hodd with hz | hl
  · exact hz
  · exfalso
    have hu := hupper hsmall J hJ c hs hb hj r k₁ k₂ s hr hs' hodd
    have hlt : Real.exp (-(tripleScale ν 10 H ℓ W / 1000)) <
        Real.exp (-g * tripleScale ν 9 H ℓ W) := by
      apply Real.exp_lt_exp.mpr
      linarith
    exact (not_le_of_gt hlt) (hl.trans hu)

/-! ## Choice of `ℓ` and `W` -/

theorem log_natCast_le_natLog_succ (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_lt_log hnpos
    exact_mod_cast hlt
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hk : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem natLog_le_log_div (n : ℕ) : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
  have h := Real.natLog_le_logb n 2
  simpa [Real.logb] using h

theorem log_two_bounds : (0.69 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- `ℓ = log₂ H + 1 ≤ 3 log H` for `H ≥ 2`. -/
theorem ell_le_three_log (H : ℕ) (hH : 2 ≤ H) :
    ((Nat.log 2 H + 1 : ℕ) : ℝ) ≤ 3 * Real.log H := by
  obtain ⟨h1, h2⟩ := log_two_bounds
  have hlogH : Real.log 2 ≤ Real.log H :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hH)
  have hb := natLog_le_log_div H
  push_cast
  have hdiv : Real.log H / Real.log 2 ≤ Real.log H / 0.69 :=
    div_le_div_of_nonneg_left ((Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hlogH)
      (by norm_num) h1.le
  have hone : (1 : ℝ) ≤ Real.log H / 0.69 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have : Real.log H / 0.69 ≤ 1.45 * Real.log H := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hlogH]
  linarith

/-- `W = ν + log₂ B + log₂ H + 2 ≤ (ν + 4) log (B H)` for `B, H ≥ 2`. -/
theorem W_le_log (ν B H : ℕ) (hB : 2 ≤ B) (hH : 2 ≤ H) :
    ((ν + Nat.log 2 B + Nat.log 2 H + 2 : ℕ) : ℝ) ≤
      ((ν : ℝ) + 4) * Real.log ((B : ℝ) * H) := by
  obtain ⟨h1, h2⟩ := log_two_bounds
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlogB : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have hlogH : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) (by exact_mod_cast hH)
  have hBH : Real.log ((B : ℝ) * H) = Real.log B + Real.log H :=
    Real.log_mul hBpos.ne' hHpos.ne'
  have hbB := natLog_le_log_div B
  have hbH := natLog_le_log_div H
  have hsum : Real.log B / Real.log 2 + Real.log H / Real.log 2 ≤
      (Real.log B + Real.log H) / 0.69 := by
    rw [← add_div]
    apply div_le_div_of_nonneg_left _ (by norm_num) h1.le
    linarith
  have hge1 : (1 : ℝ) ≤ Real.log B + Real.log H := by linarith
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  push_cast
  rw [hBH]
  have h069 : (Real.log B + Real.log H) / 0.69 ≤ 2 * (Real.log B + Real.log H) := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  nlinarith

/-! ## The kernel -/

/-- **Kernel.** The five statements give the Baker core `BakerTripleStatement`. -/
theorem tripleKernel : TripleKernelStatement := by
  intro hAux hGap hAna hKum hPar b
  obtain ⟨a_c, ha, NA, hNA, hA⟩ := hAux b
  obtain ⟨g, hg, NG, hNG, hG⟩ := hGap b a_c ha
  obtain ⟨NE, hNE, hE⟩ := hAna b a_c ha
  let N₀ := max NA (max NG NE)
  have hN₀ : 2 ≤ N₀ := hNA.trans (le_max_left _ _)
  obtain ⟨ν, hν, hPν⟩ := hPar b.degree b.degree_pos g hg N₀ hN₀
  have hAν : NA ≤ ν := (le_max_left _ _).trans hν
  have hGν : NG ≤ ν := (le_trans (le_max_left NG NE) (le_max_right NA _)).trans hν
  have hEν : NE ≤ ν := (le_trans (le_max_right NG NE) (le_max_right NA _)).trans hν
  have hνpos : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  refine ⟨3 * (ν : ℝ) ^ 11 * ((ν : ℝ) + 4), by positivity, ?_⟩
  intro w H B hw hH hB hheight hK b₁ b₂ N hN hb₁ hb₂ hNB
  let ℓ : ℕ := Nat.log 2 H + 1
  let W : ℕ := ν + Nat.log 2 B + Nat.log 2 H + 2
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hrange : TripleRange b ν w B H ℓ W := by
    refine ⟨hw, hH, hB, hheight, by omega, ?_, ?_, ?_⟩
    · exact log_natCast_le_natLog_succ H (by omega)
    · exact Nat.log_lt_self 2 (by omega)
    · have h1 := log_natCast_le_natLog_succ B (by omega)
      have h2 := log_natCast_le_natLog_succ H (by omega)
      dsimp only [W]
      push_cast at h1 h2 ⊢
      linarith
  have hcoeff : TripleCoeffRange B b₁ b₂ N := ⟨hN, hNB, hb₁, hb₂⟩
  obtain ⟨hFacts, hsep⟩ := hPν H ℓ W hH (by omega) (by omega)
  have hmain := triple_lower_bound_at hKum b w hw hK ν H ℓ W b₁ b₂ N hN a_c g hFacts hsep
    (hA ν hAν w B H ℓ W hrange b₁ b₂ N hcoeff)
    (hG ν hGν w B H ℓ W hrange b₁ b₂ N hcoeff)
    (fun hsmall J hJ c hs hb hj => hE ν hEν w B H ℓ W hrange b₁ b₂ N hcoeff J hJ c hs hb hj hsmall)
  refine le_trans ?_ hmain.le
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hℓ := ell_le_three_log H hH
  have hW := W_le_log ν B H hB hH
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  have hν0 : (0 : ℝ) ≤ (ν : ℝ) ^ 11 := by positivity
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
  unfold tripleScale
  calc (ν : ℝ) ^ 11 * H * ℓ * W
      ≤ (ν : ℝ) ^ 11 * H * (3 * Real.log H) * (((ν : ℝ) + 4) * Real.log ((B : ℝ) * H)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hℓ (by positivity)) hW (Nat.cast_nonneg _)
        positivity
    _ = 3 * (ν : ℝ) ^ 11 * ((ν : ℝ) + 4) * H * Real.log H * Real.log ((B : ℝ) * H) := by ring

end GelfondSarnak.Baker
