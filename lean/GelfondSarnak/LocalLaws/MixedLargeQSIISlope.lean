import GelfondSarnak.LocalLaws.MixedLargeQSIIGap

/-!
# Case Q, Type II: the pairs failing the slope tests

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q", Type II: "We prove the exclusions on average over the Type II
multiplier box … total failure mass `O(Q^{-10})` on average." The test of case Q
(`MixedLocalHypQ.slope`) asks for failure mass `≤ Q^{-1}` per data measure, i.e. per pair
`(m₁, m₂)`. From the averaged statement `mixedQSlopeMassII_holds` (average over
`m₂` for fixed `m₁` and `x`), averaging over `x` and Markov's inequality over `m₂` show that at
most `C M² Q^{-9}` pairs have averaged failure mass `> Q^{-1}`. The retained sets `Gd(m₁, m₂)`
and weights are arbitrary (with the mean property `cllt:jointweight`), so they can be chosen
independent of the summation interval.

* `mixedQII_markov`: Markov's inequality for a finite sum;
* `mixedQII_slope_pairs`: the count of the pairs failing the slope tests.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open Classical in
/-- Markov's inequality: at most `A/t` indices of `S` have `E > t` when `∑_S E ≤ A`. -/
theorem mixedQII_markov (S : Finset ℕ) (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m) {A t : ℝ} (ht : 0 < t)
    (h : ∑ m ∈ S, E m ≤ A) : ((S.filter (fun m => t < E m)).card : ℝ) ≤ A / t := by
  rw [le_div_iff₀ ht]
  calc ((S.filter (fun m => t < E m)).card : ℝ) * t = ∑ _m ∈ S.filter (fun m => t < E m), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S.filter (fun m => t < E m), E m :=
        Finset.sum_le_sum fun m hm => (Finset.mem_filter.mp hm).2.le
    _ ≤ ∑ m ∈ S, E m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => hE m
    _ ≤ A := h

/-- The slopes of the pair `(m₁, m₂)` as the vector of the averaged statement. -/
theorem mixedQII_omega_vec (P : Polynomial ℚ) (B₀ D₀ : ℕ) (m₁ m₂ : ℕ) (u y x : ℤ) :
    (fun i : Fin 2 => mixedQOmega P B₀ D₀ u ((![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) i) y x) =
      ![mixedQOmega P B₀ D₀ u m₁ y x, mixedQOmega P B₀ D₀ u m₂ y x] := by
  funext i
  fin_cases i <;> rfl

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-tests`, case Q, Type II: for retained sets `Gd(m₁, m₂) ⊂ [Y, 2Y)` and
nonnegative weights with the mean property `cllt:jointweight` at the retained points, at most
`C M² Q^{-9}` pairs `(m₁, m₂) ∈ [M, 2M)²` have slope failure mass (averaged over `x`)
larger than `Q^{-1}`. -/
theorem mixedQII_slope_pairs {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (cs : MixedShapeConsts) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N →
    ∀ M : ℕ, N ^ 2 ≤ (M : ℝ) → ∀ Y U : ℕ, N ^ 2 ≤ (Y : ℝ) → 1 ≤ U →
    ∀ Gd : ℕ → ℕ → Finset ℤ, (∀ m₁ m₂, Gd m₁ m₂ ⊆ Finset.Ico (Y : ℤ) (2 * Y)) →
    ∀ W : ℕ → ℕ → ℤ → ℤ → ℝ, (∀ m₁ m₂ y u, 0 ≤ W m₁ m₂ y u) →
    (∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), ∀ y ∈ Gd m₁ m₂, ∀ β : ℚ,
      (β * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (W m₁ m₂ y u : ℂ) * eR ((u : ℝ) * β)) -
        (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ)) →
    (((Finset.Ico M (2 * M) ×ˢ Finset.Ico M (2 * M)).filter (fun p : ℕ × ℕ =>
      ((mixedQRadix q ε N : ℝ))⁻¹ < mixedQIIFailAvg (mixedQShapeOf P.natDegree hP1 q hq 2
        (Or.inr rfl) cs) P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
        (![(p.1 : ℤ), (p.2 : ℤ)] : Fin 2 → ℤ) ε N Y U (Gd p.1 p.2) (W p.1 p.2))).card : ℝ) ≤
      C * (M : ℝ) ^ 2 * ((mixedQRadix q ε N : ℝ)) ^ (-9 : ℝ) := by
  obtain ⟨ε₁, hε₁, h⟩ := mixedQSlopeMassII_holds P hP1 hlead (csmp4Bp P) (csmp4Bp_pos P)
    (mixedQ_Bp_den P) q hq cs
  refine ⟨ε₁, hε₁, fun ε hε hεε => ?_⟩
  obtain ⟨C, N₀, hC⟩ := h ε hε hεε
  refine ⟨max C 0, max N₀ 1, le_max_right _ _,
    fun N hN M hM Y U hY hU Gd hGd W hW hmean => ?_⟩
  set sh := mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs with hsh
  set Q : ℝ := (mixedQRadix q ε N : ℝ) with hQd
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < Q := by
    have : 1 ≤ mixedQRadix q ε N := mixedQ_radix_one_le (by omega) ε N
    rw [hQd]; exact_mod_cast this
  have hM1 : (1 : ℝ) ≤ M := by nlinarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hNf : (1 : ℝ) ≤ (⌊N ^ 2⌋₊ : ℝ) := by
    have : 1 ≤ ⌊N ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
    exact_mod_cast this
  set C' := max C 0 with hC'
  -- the sum over `m₂` for fixed `m₁`
  have hsum : ∀ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      mixedQIIFailAvg sh P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
        (![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) ε N Y U (Gd m₁ m₂) (W m₁ m₂) ≤
      M * (C' * Q ^ (-10 : ℝ)) := by
    intro m₁ hm₁
    have hm₁1 : 1 ≤ m₁ := by
      have := (Finset.mem_Ico.mp hm₁).1
      have : 1 ≤ M := by exact_mod_cast hM1
      omega
    have hII := hC N (le_of_max_le_left hN) m₁ M hm₁1 hM Y U hY hU (Gd m₁) (hGd m₁) (W m₁)
      (hW m₁) (hmean m₁ hm₁)
    -- per `x`
    have hx : ∀ n ∈ Finset.Icc 1 ⌊N ^ 2⌋₊, ∑ m₂ ∈ Finset.Ico M (2 * M),
        mixedQIIFail sh P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
          (![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) ε N Y U (Gd m₁ m₂) (W m₁ m₂) (n : ℤ) ≤
        M * (C' * Q ^ (-10 : ℝ)) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have h1 := hII (n : ℤ) (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
      have hfe : ∀ m₂ : ℕ, mixedQIIFail sh P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
          (![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) ε N Y U (Gd m₁ m₂) (W m₁ m₂) (n : ℤ) =
          ((Y : ℝ) * U)⁻¹ * ∑ y ∈ Gd m₁ m₂, ∑ u ∈ Finset.Icc (1 : ℤ) U,
            (if MixedQSlopeTests sh ε N
                ![mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N) u m₁ y n,
                  mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N) u m₂ y n]
              then 0 else W m₁ m₂ y u) := by
        intro m₂
        unfold mixedQIIFail
        congr 1
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
        erw [mixedQII_omega_vec]
      rw [Finset.sum_congr rfl fun m₂ _ => hfe m₂]
      have h2 : (M : ℝ)⁻¹ * ∑ m₂ ∈ Finset.Ico M (2 * M), ((Y : ℝ) * U)⁻¹ *
          ∑ y ∈ Gd m₁ m₂, ∑ u ∈ Finset.Icc (1 : ℤ) U,
            (if MixedQSlopeTests sh ε N
                ![mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N) u m₁ y n,
                  mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N) u m₂ y n]
              then 0 else W m₁ m₂ y u) ≤ C' * Q ^ (-10 : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      rw [inv_mul_le_iff₀ hM0] at h2
      exact h2
    unfold mixedQIIFailAvg
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc (⌊N ^ 2⌋₊ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊N ^ 2⌋₊, ∑ m₂ ∈ Finset.Ico M (2 * M),
          mixedQIIFail sh P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
            (![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) ε N Y U (Gd m₁ m₂) (W m₁ m₂) (n : ℤ)
        ≤ (⌊N ^ 2⌋₊ : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 ⌊N ^ 2⌋₊, M * (C' * Q ^ (-10 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hx) (by positivity)
      _ = M * (C' * Q ^ (-10 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, ← mul_assoc,
            inv_mul_cancel₀ (by linarith), one_mul]
  -- Markov over `m₂`
  have hQ9 : M * (C' * Q ^ (-10 : ℝ)) / Q⁻¹ = M * C' * Q ^ (-9 : ℝ) := by
    rw [div_eq_mul_inv, inv_inv]
    have : Q ^ (-10 : ℝ) * Q = Q ^ (-9 : ℝ) := by
      rw [← Real.rpow_add_one hQ0.ne']; norm_num
    rw [← this]; ring
  have hcnt : ∀ m₁ ∈ Finset.Ico M (2 * M), (((Finset.Ico M (2 * M)).filter (fun m₂ : ℕ =>
      Q⁻¹ < mixedQIIFailAvg sh P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
        (![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) ε N Y U (Gd m₁ m₂) (W m₁ m₂))).card : ℝ) ≤
      M * C' * Q ^ (-9 : ℝ) := by
    intro m₁ hm₁
    rw [← hQ9]
    exact mixedQII_markov _ _ (fun m₂ : ℕ => mixedQIIFailAvg_nonneg sh P _ _ _ ε N hY0 U _
      (hW m₁ m₂)) (inv_pos.mpr hQ0) (hsum m₁ hm₁)
  rw [csmp3_card_filter_prod, Nat.cast_sum]
  calc ∑ a ∈ Finset.Ico M (2 * M), ((((Finset.Ico M (2 * M)).filter (fun b : ℕ =>
        Q⁻¹ < mixedQIIFailAvg sh P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
          (![((a, b).1 : ℤ), ((a, b).2 : ℤ)] : Fin 2 → ℤ) ε N Y U (Gd (a, b).1 (a, b).2)
          (W (a, b).1 (a, b).2))).card : ℕ) : ℝ)
      ≤ ∑ _a ∈ Finset.Ico M (2 * M), M * C' * Q ^ (-9 : ℝ) := Finset.sum_le_sum hcnt
    _ = C' * (M : ℝ) ^ 2 * Q ^ (-9 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2 * M - M = M by omega]
        ring

end GelfondSarnak.LocalLaws
