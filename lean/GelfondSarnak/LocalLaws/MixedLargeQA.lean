import GelfondSarnak.LocalLaws.MixedLargeQSZDefs
import GelfondSarnak.Supplements.PowerCylindersTools
import GelfondSarnak.Selection.ClosedMultiplicationGeometry
import GelfondSarnak.Differencing.Weyl

/-!
# Mixed character bounds, case Q: the arc count

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q: "For the original
`y` we claim arc discrepancy `O(N^{-2A_*})` for `φR_{i0}(y)` … The lower bounds … are at least
`N^{-K^6}`, giving Fourier means `O(N^{-20A_*})` by the estimate (`a:weyl`), or a geometric sum,
followed by the Fejér estimate (`a:fejer`). Hence this replacement costs `O(N^{-2})`."

We prove `MixedQArcStatement` (counting form, see `MixedLargeQSZDefs`):

* For every centre `b` the points `V(A₀ + n)`, `n < L`, at circle distance `≤ δ = N^{-A_*}` from
  `b` lie in the closed arc `[b - δ, b + δ]` (`mixedLargeQAArc`, an `ArcSet` of length `2δ`).
  The Fejér estimate `a:fejer` (`Supplements.pp_arc_count`) with `H = ⌈16 N^{2A_*}⌉` counts them by
  `2δL + 2L/√H + H W ≤ 3δL`, where `W ≤ L N^{-3A_*}/34` bounds the Fourier sums of frequencies
  `0 < |k| < H` (`mixedLargeQA_count_le`).
* The Fourier sums: for `s ≥ 2` the interval Weyl estimate `a:weyl`
  (`GelfondSarnak.interval_weyl`) for `k V` with differencing range `B` and gap `N^{-2K^4}`
  (the multipliers `s! k ∏ h_i` have size `≤ s! H B^{s-1} ≤ N^{2K}`); for `s = 1` the
  geometric sum (`norm_intervalMean_linear_le_of_lower`) (`mixedLargeQA_mean_pow_le`).
* A union bound over `b ∈ B` (`mixedLargeQA_union_le`).

All error terms are absorbed by `L ≥ N^{K^{11}}`; the exponents are checked in
`mixedLargeQA_exps` from `K ≥ 10^8 (s+1)^6 4^s`.

Main result: `mixedQArc_holds : MixedQArcStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Polynomial Finset

/-! ## Closed arcs and the Fejér count -/

/-- The closed arc `[b - δ, b + δ]` of the circle as an `ArcSet` of length `2δ`. -/
def mixedLargeQAArc (b δ : ℝ) (h0 : 0 ≤ δ) (h1 : 2 * δ ≤ 1) : ArcSet :=
  CircleArc.closedHull ⟨b - δ, 2 * δ, by linarith, h1⟩

theorem mixedLargeQA_arc_length (b δ : ℝ) (h0 : 0 ≤ δ) (h1 : 2 * δ ≤ 1) :
    (mixedLargeQAArc b δ h0 h1).length = 2 * δ := rfl

theorem mixedLargeQA_mem_arc {b δ x : ℝ} (h0 : 0 ≤ δ) (h1 : 2 * δ ≤ 1)
    (hx : circleNorm (x - b) ≤ δ) :
    ((x : ℝ) : UnitAddCircle) ∈ (mixedLargeQAArc b δ h0 h1).carrier := by
  show _ ∈ closedArcHull (b - δ) (2 * δ)
  have hr : |x - b - (round (x - b) : ℝ)| ≤ δ := by
    rw [← circleNorm_eq_abs_sub_round]; exact hx
  refine ⟨x - (round (x - b) : ℝ), ⟨by linarith [(abs_le.mp hr).1],
    by linarith [(abs_le.mp hr).2]⟩, ?_⟩
  have hz : (((round (x - b) : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    rw [show ((round (x - b) : ℤ) : ℝ) = (round (x - b)) • (1 : ℝ) by simp,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [AddCircle.coe_sub, hz, sub_zero]

/-- Paper: `a:fejer` for the closed arc `[b - δ, b + δ]`: the number of `n < L` with
`‖φ(n) - b‖ ≤ δ` is at most `2δL + 2L/√H + H W` when the Fourier sums of frequencies
`0 < |k| < H` are at most `W`. -/
theorem mixedLargeQA_count_le (L : ℕ) (φ : ℕ → ℝ) {H : ℕ} (hH : 0 < H) {W : ℝ} (hW : 0 ≤ W)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖∑ n ∈ Finset.range L, e ((k : ℝ) * φ n)‖ ≤ W)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : 2 * δ ≤ 1) (b : ℝ) :
    (((Finset.range L).filter (fun n => circleNorm (φ n - b) ≤ δ)).card : ℝ) ≤
      2 * δ * L + L * (2 / Real.sqrt H) + H * W := by
  classical
  have harc := Supplements.pp_arc_count (Finset.range L) φ hH hW hmode (mixedLargeQAArc b δ h0 h1)
  rw [mixedLargeQA_arc_length, Finset.card_range] at harc
  have hle : ((Finset.range L).filter (fun n => circleNorm (φ n - b) ≤ δ)).card ≤
      Supplements.arcCount (Finset.range L) φ (mixedLargeQAArc b δ h0 h1) := by
    unfold Supplements.arcCount
    exact Finset.card_le_card
      (Finset.monotone_filter_right _ fun n _ hn => mixedLargeQA_mem_arc h0 h1 hn)
  have hle' : (((Finset.range L).filter (fun n => circleNorm (φ n - b) ≤ δ)).card : ℝ) ≤
      Supplements.arcCount (Finset.range L) φ (mixedLargeQAArc b δ h0 h1) := by exact_mod_cast hle
  have := (abs_le.mp harc).2
  linarith

/-- The union bound over the centres. -/
theorem mixedLargeQA_union_le (L : ℕ) (φ : ℕ → ℝ) (B : Finset ℝ) (δ C : ℝ)
    (hC : ∀ b, (((Finset.range L).filter (fun n => circleNorm (φ n - b) ≤ δ)).card : ℝ) ≤ C)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ n, p n → ∃ b ∈ B, circleNorm (φ n - b) ≤ δ) :
    (((Finset.range L).filter p).card : ℝ) ≤ B.card * C := by
  classical
  have hsub : (Finset.range L).filter p ⊆
      B.biUnion (fun b => (Finset.range L).filter (fun n => circleNorm (φ n - b) ≤ δ)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨b, hb, hnb⟩ := hp n hn.2
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hn.1, hnb⟩⟩
  have h1 : (((Finset.range L).filter p).card : ℝ) ≤
      ∑ b ∈ B, (((Finset.range L).filter (fun n => circleNorm (φ n - b) ≤ δ)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ _ := h1
    _ ≤ ∑ _b ∈ B, C := Finset.sum_le_sum fun b _ => hC b
    _ = B.card * C := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Fourier means: Weyl and the geometric sum -/

/-- Paper: `a:weyl` (for `s ≥ 2`) and the geometric sum (for `s = 1`): the Fourier mean of
`k V` over an interval of length `L`, where all multipliers `f ≠ 0` with
`|f| ≤ s! |k| B^{s-1}` satisfy `‖f V_s‖ ≥ gap`. -/
theorem mixedLargeQA_mean_pow_le {s : ℕ} (hs : 1 ≤ s) {V : ℝ[X]} (hV : V.natDegree ≤ s)
    (k : ℤ) (hk : k ≠ 0) (A₀ : ℤ) {L : ℕ} (hL : 0 < L) {B : ℕ} (hB : 0 < B) {gap : ℝ}
    (hgap : 0 < gap)
    (hsep : ∀ f : ℤ, f ≠ 0 → |(f : ℝ)| ≤ (s.factorial : ℝ) * |(k : ℝ)| * (B : ℝ) ^ (s - 1) →
      gap ≤ circleNorm ((f : ℝ) * V.coeff s)) :
    ‖intervalMean A₀ L (fun y => e ((k : ℝ) * V.eval (y : ℝ)))‖ ^ (2 ^ (s - 1)) ≤
      ((s - 1 : ℕ) : ℝ) / B + vdError (s - 1) B L + 1 / (2 * L * gap) := by
  rcases (show s = 1 ∨ 2 ≤ s by omega) with rfl | hs2
  · have hfun : (fun y : ℤ => e ((k : ℝ) * V.eval (y : ℝ))) =
        fun y : ℤ => e (((k : ℝ) * V.coeff 1) * y + (k : ℝ) * V.coeff 0) := by
      funext y
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hV]
      congr 1
      simp only [eval_add, eval_mul, eval_C, eval_X]
      ring
    have h1 := hsep k hk (by simp)
    rw [hfun]
    simp only [Nat.sub_self, pow_zero, pow_one, Nat.cast_zero, zero_div, zero_add, vdError,
      sub_self, mul_zero, zero_mul]
    exact norm_intervalMean_linear_le_of_lower hL A₀ _ _ gap hgap h1
  · set P : ℝ[X] := C (k : ℝ) * V with hP
    have hPdeg : P.natDegree ≤ s := (natDegree_C_mul_le _ _).trans hV
    have hfun : (fun y : ℤ => e ((k : ℝ) * V.eval (y : ℝ))) = fun y : ℤ => e (P.eval (y : ℝ)) := by
      funext y; simp only [hP, eval_mul, eval_C]
    rw [hfun]
    refine interval_weyl hs2 hB hL P hPdeg A₀ gap hgap fun h hh => ?_
    set f : ℤ := (s.factorial : ℤ) * k * ∏ i, (h i : ℤ) with hf
    have hexpr : (s.factorial : ℝ) * P.coeff s * ∏ i, (h i : ℝ) = (f : ℝ) * V.coeff s := by
      rw [hP, coeff_C_mul, hf]; push_cast; ring
    rw [hexpr]
    refine hsep f ?_ ?_
    · refine mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero s) hk) ?_
      rw [Finset.prod_ne_zero_iff]
      intro i _
      have := (hh i).1
      exact_mod_cast (show h i ≠ 0 by omega)
    · have hprod : (∏ i, (h i : ℝ)) ≤ (B : ℝ) ^ (s - 1) := by
        have hn : ∏ i, h i ≤ B ^ (s - 1) := by
          have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin (s - 1))) h B
            fun i _ => (hh i).2
          simpa using this
        exact_mod_cast hn
      have hprod0 : 0 ≤ ∏ i, (h i : ℝ) := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
      rw [hf]; push_cast
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hprod0]
      gcongr

/-! ## Parameters -/

/-- The exponent inequalities, from `K ≥ 10^8 (s+1)^6 4^s` with `a = 10(s+5)`,
`m = 2^{s-1}`. -/
theorem mixedLargeQA_exps (s K : ℕ) (hs : 1 ≤ s) (hK : 10 ^ 8 * (s + 1) ^ 6 * 4 ^ s ≤ K) :
    (3 * (10 * (s + 5)) + 1) * (1 + 2 ^ (s - 1) * (s - 1)) + 1 ≤ 2 * K ∧
    (3 * (10 * (s + 5)) + 1) * (2 * 2 ^ (s - 1)) + 1 ≤ K ^ 11 ∧
    2 * K ^ 4 + (3 * (10 * (s + 5)) + 1) * 2 ^ (s - 1) + 1 ≤ K ^ 11 := by
  set m := 2 ^ (s - 1) with hm
  set G := (3 * (10 * (s + 5)) + 1) * (m * (s + 1) + 1) + 2 with hG
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have h2m : 2 * m ≤ 4 ^ s := by
    have : 2 * m = 2 ^ s := by
      rw [hm, ← pow_succ']; congr 1; omega
    rw [this]; exact Nat.pow_le_pow_left (by norm_num) s
  have hq1 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have hP6 : (s + 1) ^ 2 ≤ (s + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hGK : G ≤ 2 * K := by
    have e1 : 3 * (10 * (s + 5)) + 1 ≤ 181 * (s + 1) := by omega
    have e2 : m * (s + 1) + 1 ≤ 4 ^ s * (s + 1) := by nlinarith
    have e3 : G ≤ 181 * (s + 1) * (4 ^ s * (s + 1)) + 2 := by
      rw [hG]; exact Nat.add_le_add_right (Nat.mul_le_mul e1 e2) 2
    have e4 : 181 * (s + 1) * (4 ^ s * (s + 1)) + 2 ≤ 183 * (s + 1) ^ 6 * 4 ^ s := by
      have : 181 * (s + 1) * (4 ^ s * (s + 1)) = 181 * (s + 1) ^ 2 * 4 ^ s := by ring
      rw [this]
      have h1 : 1 ≤ (s + 1) ^ 6 * 4 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have e5 : 183 * (s + 1) ^ 6 * 4 ^ s ≤ 10 ^ 8 * (s + 1) ^ 6 * 4 ^ s := by
      have : 0 ≤ (s + 1) ^ 6 * 4 ^ s := Nat.zero_le _
      nlinarith
    omega
  have hK1 : 1 ≤ K := by
    have : 1 ≤ (s + 1) ^ 6 * 4 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hK2 : 2 * K ≤ K ^ 4 := by
    have hK3 : 3 ≤ K := by
      have : 1 ≤ (s + 1) ^ 6 * 4 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have : K ^ 4 = K * K ^ 3 := by ring
    rw [this]
    have : 2 ≤ K ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) K)
    nlinarith
  have hK4 : 3 * K ^ 4 ≤ K ^ 11 := by
    have hK3 : 3 ≤ K := by
      have : 1 ≤ (s + 1) ^ 6 * 4 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have : K ^ 11 = K ^ 4 * K ^ 7 := by ring
    rw [this]
    have : 3 ≤ K ^ 7 := le_trans hK3 (Nat.le_self_pow (by norm_num) K)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : 1 + m * (s - 1) ≤ m * (s + 1) + 1 := by
      have := Nat.mul_le_mul_left m (show s - 1 ≤ s + 1 by omega); omega
    have := Nat.mul_le_mul_left (3 * (10 * (s + 5)) + 1) this
    omega
  · have : 2 * m ≤ m * (s + 1) + 1 := by nlinarith
    have := Nat.mul_le_mul_left (3 * (10 * (s + 5)) + 1) this
    have : 4 * K ≤ K ^ 4 + K ^ 4 := by omega
    omega
  · have : m ≤ m * (s + 1) + 1 := by nlinarith
    have := Nat.mul_le_mul_left (3 * (10 * (s + 5)) + 1) this
    omega

/-- Absorbing a constant: `c N^{e₁} ≤ N^{e₂}` for `c ≤ N`, `1 ≤ N`, `e₁ < e₂`. -/
theorem mixedLargeQA_pow_absorb {N c : ℝ} (hN : 1 ≤ N) (hc : c ≤ N) {e₁ e₂ : ℕ}
    (he : e₁ + 1 ≤ e₂) : c * N ^ e₁ ≤ N ^ e₂ :=
  calc c * N ^ e₁ ≤ N * N ^ e₁ :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _)
    _ = N ^ (e₁ + 1) := by ring
    _ ≤ N ^ e₂ := pow_le_pow_right₀ hN he

/-! ## Assembly -/

/-- The Fejér count `a:fejer` for all centres at once: with `2/√H ≤ δ/2`, `Hμ ≤ δ/2` and
Fourier sums `≤ Lμ` for `0 < |k| < H`, at most `3|B|δL` indices `n < L` have `φ(n)` within
`δ` of a point of `B`. -/
theorem mixedLargeQA_core (L : ℕ) (φ : ℕ → ℝ) (B : Finset ℝ) {δ μ : ℝ} {H : ℕ} (hH : 0 < H)
    (hδ0 : 0 ≤ δ) (hδ1 : 2 * δ ≤ 1) (hμ : 0 ≤ μ) (hsqrt : 2 / Real.sqrt H ≤ δ / 2)
    (hHμ : (H : ℝ) * μ ≤ δ / 2)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖∑ n ∈ Finset.range L, e ((k : ℝ) * φ n)‖ ≤ L * μ)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ n, p n → ∃ b ∈ B, circleNorm (φ n - b) ≤ δ) :
    (((Finset.range L).filter p).card : ℝ) ≤ 3 * B.card * δ * L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hone : ∀ b : ℝ, (((Finset.range L).filter
      (fun n => circleNorm (φ n - b) ≤ δ)).card : ℝ) ≤ 3 * δ * L := by
    intro b
    have h := mixedLargeQA_count_le L φ hH (by positivity) hmode hδ0 hδ1 b
    have e1 : (L : ℝ) * (2 / Real.sqrt H) ≤ L * (δ / 2) := mul_le_mul_of_nonneg_left hsqrt hL
    have e2 : (H : ℝ) * (L * μ) ≤ L * (δ / 2) := by
      rw [show (H : ℝ) * (L * μ) = L * (H * μ) by ring]
      exact mul_le_mul_of_nonneg_left hHμ hL
    linarith
  have h := mixedLargeQA_union_le L φ B δ (3 * δ * L) hone p hp
  calc _ ≤ _ := h
    _ = 3 * B.card * δ * L := by ring

/-- Weyl (or the geometric sum) in the form used by the Fejér count: if the three error terms
of `a:weyl` are at most `μ^{2^{s-1}}`, the Fourier sum of `k V` over `[A₀, A₀ + L)` is at most
`Lμ`. -/
theorem mixedLargeQA_sum_le {s : ℕ} (hs : 1 ≤ s) {V : ℝ[X]} (hV : V.natDegree ≤ s)
    (k : ℤ) (hk : k ≠ 0) (A₀ : ℤ) {L : ℕ} (hL : 0 < L) {BB : ℕ} (hBB : 0 < BB) {gap μ : ℝ}
    (hgap : 0 < gap) (hμ : 0 ≤ μ)
    (hsep : ∀ f : ℤ, f ≠ 0 → |(f : ℝ)| ≤ (s.factorial : ℝ) * |(k : ℝ)| * (BB : ℝ) ^ (s - 1) →
      gap ≤ circleNorm ((f : ℝ) * V.coeff s))
    (herr : ((s - 1 : ℕ) : ℝ) / BB + vdError (s - 1) BB L + 1 / (2 * L * gap) ≤
      μ ^ (2 ^ (s - 1))) :
    ‖∑ n ∈ Finset.range L, e ((k : ℝ) * V.eval ((A₀ + n : ℤ) : ℝ))‖ ≤ L * μ := by
  have hmean := mixedLargeQA_mean_pow_le hs hV k hk A₀ hL hBB hgap hsep
  have hmean' : ‖intervalMean A₀ L (fun y => e ((k : ℝ) * V.eval (y : ℝ)))‖ ≤ μ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hμ (by positivity)).mp (hmean.trans herr)
  have hsum : (∑ n ∈ Finset.range L, e ((k : ℝ) * V.eval ((A₀ + n : ℤ) : ℝ))) =
      (L : ℂ) * intervalMean A₀ L (fun y => e ((k : ℝ) * V.eval (y : ℝ))) := by
    unfold intervalMean intervalSum
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_mul]
  rw [hsum, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hmean' (Nat.cast_nonneg _)

/-- The error terms of `a:weyl` for the parameters of `mixedQArc_holds`: with `X ≥ 1`,
`τ X^m = 1`, `B ≥ 3(s-1)/τ`, `18 m B X^m ≤ L` and `3 N^{2K^4} X^m ≤ L`, `N^{2K^4} gap = 1`,
each of the three terms is at most `τ/3`. -/
theorem mixedLargeQA_err_le {s : ℕ} {L BB : ℕ} {τ X P gap : ℝ} (hτ0 : 0 < τ)
    (hτX : τ * X ^ (2 ^ (s - 1)) = 1) (hBBr : (0 : ℝ) < BB)
    (hBB1 : 3 * ((s - 1 : ℕ) : ℝ) / τ ≤ BB) (hLr : (0 : ℝ) < L)
    (hbig1 : 18 * ((2 ^ (s - 1) : ℕ) : ℝ) * BB * X ^ (2 ^ (s - 1)) ≤ L)
    (hgap0 : 0 < gap) (hPgap : P * gap = 1)
    (hbig2 : 3 * P * X ^ (2 ^ (s - 1)) ≤ L) :
    ((s - 1 : ℕ) : ℝ) / BB + vdError (s - 1) BB L + 1 / (2 * L * gap) ≤ τ := by
  set m : ℕ := 2 ^ (s - 1) with hm
  have hW1 : ((s - 1 : ℕ) : ℝ) / BB ≤ τ / 3 := by
    rw [div_le_iff₀ hBBr]
    have := (div_le_iff₀ hτ0).mp hBB1
    linarith
  have hW2 : vdError (s - 1) BB L ≤ τ / 3 := by
    have hm' : ((2 : ℝ) ^ (s - 1) - 1) ≤ m := by
      rw [hm, Nat.cast_pow, Nat.cast_ofNat]; exact sub_le_self _ zero_le_one
    have h0 : 0 ≤ (2 : ℝ) ^ (s - 1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    unfold vdError
    rw [div_le_iff₀ hLr]
    calc 6 * ((2 : ℝ) ^ (s - 1) - 1) * BB ≤ 6 * m * BB := by gcongr
      _ = τ / 3 * (18 * m * BB * X ^ m) := by
          linear_combination (-(6 * (m : ℝ) * BB)) * hτX
      _ ≤ τ / 3 * L := by gcongr
  have hW3 : 1 / (2 * L * gap) ≤ τ / 3 := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = τ / 3 * (2 * (3 * P * X ^ m) * gap) / 2 := by
          linear_combination (-(P * gap)) * hτX - hPgap
      _ ≤ τ / 3 * (2 * L * gap) / 2 := by gcongr
      _ ≤ τ / 3 * (2 * L * gap) := by
          have : 0 ≤ τ / 3 * (2 * L * gap) := by positivity
          linarith
  linarith

/-- Paper: `cllt:mixed-translation`, case Q, the arc discrepancy for the replacement of the
Zeckendorf lower functions, in counting form: `a:weyl` (or the geometric sum for `s = 1`)
followed by `a:fejer`. -/
theorem mixedQArc_holds : MixedQArcStatement := by
  intro s hs K hK
  obtain ⟨G1, G2, G3⟩ := mixedLargeQA_exps s K hs hK
  generalize ha : 10 * (s + 5) = a at G1 G2 G3
  generalize hm : 2 ^ (s - 1) = m at G1 G2 G3
  have hm0 : m ≠ 0 := by rw [← hm]; positivity
  refine ⟨34 + (s.factorial : ℝ) * (3 * s + 2) ^ (s - 1) + 18 * m * (3 * s + 2),
    fun N hN V hV hsepV L hL A₀ B => ?_⟩
  have hc₁0 : 0 ≤ (s.factorial : ℝ) * (3 * s + 2) ^ (s - 1) := by positivity
  have hc₂0 : 0 ≤ 18 * (m : ℝ) * (3 * s + 2) := by positivity
  have hN34 : 34 ≤ N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNc₁ : (s.factorial : ℝ) * (3 * s + 2) ^ (s - 1) ≤ N := by linarith
  have hNc₂ : 18 * (m : ℝ) * (3 * s + 2) ≤ N := by linarith
  clear hN
  -- the length `L ≥ N^{K^{11}}`
  have hLN : N ^ (K ^ 11) ≤ (L : ℝ) := by
    rw [show ((K : ℝ) ^ 11) = ((K ^ 11 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hL
    exact hL
  clear hL
  have hLr : (0 : ℝ) < L := lt_of_lt_of_le (pow_pos hN0 _) hLN
  have hL0 : 0 < L := by exact_mod_cast hLr
  -- the scale `D = N^{A_*}`, `δ = D⁻¹`
  have hδ : N ^ (-mixedAstar s) = (N ^ a)⁻¹ := by
    rw [Real.rpow_neg hN0.le, ← Real.rpow_natCast]
    congr 2
    unfold mixedAstar
    rw [← ha]; push_cast; ring
  have hND : N ≤ N ^ a := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ a := pow_le_pow_right₀ hN1 (by omega)
  -- `X = 34 D³`
  have hXN : 34 * (N ^ a) ^ 3 ≤ N ^ (3 * a + 1) := by
    calc 34 * (N ^ a) ^ 3 = 34 * N ^ (3 * a) := by rw [← pow_mul, mul_comm a 3]
      _ ≤ N ^ (3 * a + 1) := mixedLargeQA_pow_absorb hN1 hN34 le_rfl
  generalize hD : N ^ a = D at hδ hND hXN
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
  have hD23 : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD1 (by norm_num)
  generalize hX : 34 * D ^ 3 = X at hXN
  have hX1 : 1 ≤ X := by rw [← hX]; linarith
  have hX0 : 0 < X := by linarith
  have hXpow : ∀ j : ℕ, X ^ j ≤ N ^ ((3 * a + 1) * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ hX0.le hXN j
  have hXm1 : 1 ≤ X ^ m := one_le_pow₀ hX1
  have hXm0 : 0 < X ^ m := by positivity
  -- `τ = X^{-m} = μ^m`
  have hτX : (X⁻¹) ^ m * X ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ hXm0.ne']
  have hτ0 : 0 < (X⁻¹) ^ m := by positivity
  -- the Fejér level `H`
  obtain ⟨H, hH1, hH2⟩ : ∃ H : ℕ, 16 * D ^ 2 ≤ H ∧ (H : ℝ) ≤ 17 * D ^ 2 := by
    refine ⟨⌈16 * D ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 * D ^ 2 by positivity)
    linarith
  have hHX : (H : ℝ) ≤ X := by rw [← hX]; linarith
  have hHpos : 0 < H := by
    have : (0 : ℝ) < H := by linarith
    exact_mod_cast this
  -- the differencing range `B`
  obtain ⟨BB, hBBpos, hBB1, hBB2⟩ : ∃ BB : ℕ, 0 < BB ∧ 3 * ((s - 1 : ℕ) : ℝ) / (X⁻¹) ^ m ≤ BB ∧
      (BB : ℝ) ≤ (3 * s + 2) * X ^ m := by
    refine ⟨⌈3 * ((s - 1 : ℕ) : ℝ) / (X⁻¹) ^ m⌉₊ + 1, by omega, ?_, ?_⟩
    · have := Nat.le_ceil (3 * ((s - 1 : ℕ) : ℝ) / (X⁻¹) ^ m)
      push_cast; linarith
    · have h1 := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ 3 * ((s - 1 : ℕ) : ℝ) / (X⁻¹) ^ m by positivity)
      have h2 : 3 * ((s - 1 : ℕ) : ℝ) / (X⁻¹) ^ m = 3 * ((s - 1 : ℕ) : ℝ) * X ^ m := by
        rw [inv_pow, div_inv_eq_mul]
      have h3 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
      have h4 : 3 * ((s - 1 : ℕ) : ℝ) * X ^ m ≤ 3 * s * X ^ m := by gcongr
      push_cast
      linarith
  have hBBr : (0 : ℝ) < BB := by exact_mod_cast hBBpos
  -- the multiplier bound `s! H B^{s-1} ≤ N^{2K}`
  have hmult : (s.factorial : ℝ) * H * (BB : ℝ) ^ (s - 1) ≤ N ^ (2 * K) := by
    calc (s.factorial : ℝ) * H * (BB : ℝ) ^ (s - 1)
        ≤ (s.factorial : ℝ) * X * ((3 * s + 2) * X ^ m) ^ (s - 1) := by gcongr
      _ = ((s.factorial : ℝ) * (3 * s + 2) ^ (s - 1)) * X ^ (1 + m * (s - 1)) := by
          rw [mul_pow, ← pow_mul, pow_add, pow_one]; ring
      _ ≤ ((s.factorial : ℝ) * (3 * s + 2) ^ (s - 1)) * N ^ ((3 * a + 1) * (1 + m * (s - 1))) := by
          gcongr; exact hXpow _
      _ ≤ N ^ ((3 * a + 1) * (1 + m * (s - 1)) + 1) := mixedLargeQA_pow_absorb hN1 hNc₁ le_rfl
      _ ≤ N ^ (2 * K) := pow_le_pow_right₀ hN1 G1
  have hN2K : N ^ (2 * (K : ℝ)) = N ^ (2 * K) := by
    rw [show (2 * (K : ℝ)) = ((2 * K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  -- the gap `N^{-2K^4}`
  have hgap0 : 0 < N ^ (-(2 * (K : ℝ) ^ 4)) := Real.rpow_pos_of_pos hN0 _
  have hgapN : N ^ (2 * K ^ 4) * N ^ (-(2 * (K : ℝ) ^ 4)) = 1 := by
    rw [Real.rpow_neg hN0.le,
      show (2 * (K : ℝ) ^ 4) = ((2 * K ^ 4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  generalize hgap : N ^ (-(2 * (K : ℝ) ^ 4)) = gap at hgap0 hgapN hsepV
  -- the two size conditions on `L`
  have hbig1 : 18 * ((2 ^ (s - 1) : ℕ) : ℝ) * BB * X ^ (2 ^ (s - 1)) ≤ L := by
    rw [hm]
    calc 18 * (m : ℝ) * BB * X ^ m ≤ 18 * m * ((3 * s + 2) * X ^ m) * X ^ m := by gcongr
      _ = (18 * m * (3 * s + 2)) * X ^ (2 * m) := by rw [two_mul, pow_add]; ring
      _ ≤ (18 * m * (3 * s + 2)) * N ^ ((3 * a + 1) * (2 * m)) := by gcongr; exact hXpow _
      _ ≤ N ^ ((3 * a + 1) * (2 * m) + 1) := mixedLargeQA_pow_absorb hN1 hNc₂ le_rfl
      _ ≤ N ^ (K ^ 11) := pow_le_pow_right₀ hN1 G2
      _ ≤ L := hLN
  have hbig2 : 3 * N ^ (2 * K ^ 4) * X ^ (2 ^ (s - 1)) ≤ L := by
    rw [hm]
    calc 3 * N ^ (2 * K ^ 4) * X ^ m ≤ 3 * N ^ (2 * K ^ 4) * N ^ ((3 * a + 1) * m) := by
          gcongr; exact hXpow _
      _ = 3 * N ^ (2 * K ^ 4 + (3 * a + 1) * m) := by rw [pow_add]; ring
      _ ≤ N ^ (2 * K ^ 4 + (3 * a + 1) * m + 1) :=
          mixedLargeQA_pow_absorb hN1 (by linarith) le_rfl
      _ ≤ N ^ (K ^ 11) := pow_le_pow_right₀ hN1 G3
      _ ≤ L := hLN
  have herr := mixedLargeQA_err_le (s := s) (P := N ^ (2 * K ^ 4)) (gap := gap)
    (by rw [← hm] at hτ0; exact hτ0) (by rw [hm]; exact hτX) hBBr
    (by rw [hm]; exact hBB1) hLr hbig1 hgap0 hgapN hbig2
  -- the Fourier sums
  have hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖∑ n ∈ Finset.range L, e ((k : ℝ) * V.eval ((A₀ + n : ℤ) : ℝ))‖ ≤ L * X⁻¹ := by
    intro k hk hkH
    have hkH' : |(k : ℝ)| ≤ H := by
      have : |k| ≤ (H : ℤ) := hkH.le
      exact_mod_cast this
    refine mixedLargeQA_sum_le hs hV k hk A₀ hL0 hBBpos hgap0 (by positivity) (fun f hf hfle => ?_)
      herr
    refine hsepV f ?_ ?_
    · exact_mod_cast Int.one_le_abs hf
    · rw [hN2K]
      refine hfle.trans (le_trans ?_ hmult)
      gcongr
  -- the Fejér count
  have hδ1 : 2 * D⁻¹ ≤ 1 := by
    have : D⁻¹ ≤ 1 / 34 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsqrt : 2 / Real.sqrt H ≤ D⁻¹ / 2 := by
    have h4 : 4 * D ≤ Real.sqrt H := by
      rw [show 4 * D = Real.sqrt ((4 * D) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by rw [mul_pow]; norm_num; linarith)
    calc 2 / Real.sqrt H ≤ 2 / (4 * D) := div_le_div_of_nonneg_left (by norm_num)
          (by positivity) h4
      _ = D⁻¹ / 2 := by field_simp; ring
  have hHμ : (H : ℝ) * X⁻¹ ≤ D⁻¹ / 2 := by
    rw [← hX, show (H : ℝ) * (34 * D ^ 3)⁻¹ = H / (34 * D ^ 3) by ring,
      div_le_iff₀ (by positivity)]
    calc (H : ℝ) ≤ 17 * D ^ 2 := hH2
      _ = D⁻¹ / 2 * (34 * D ^ 3) := by field_simp; ring
  have hfin := mixedLargeQA_core L (fun n => V.eval ((A₀ + n : ℤ) : ℝ)) B hHpos (by positivity)
    hδ1 (by positivity) hsqrt hHμ hmode
    (fun n : ℕ => ∃ b ∈ B, circleNorm (V.eval ((A₀ + n : ℤ) : ℝ) - b) ≤ N ^ (-mixedAstar s))
    (fun n hn => by rw [hδ] at hn; exact hn)
  have hfin' := hfin.trans (le_of_eq (show 3 * (B.card : ℝ) * D⁻¹ * L =
    3 * B.card * N ^ (-mixedAstar s) * L by rw [hδ]))
  convert hfin'

end GelfondSarnak.LocalLaws
