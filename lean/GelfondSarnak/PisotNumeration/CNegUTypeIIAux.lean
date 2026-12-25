import GelfondSarnak.PisotNumeration.CNegURepII
import GelfondSarnak.PisotNumeration.CNegUTypeIAux

/-!
# Case (B) sampling, Type II: auxiliary estimates

Paper, Proposition `c:arithmetic-sampling`, case (B), Type II (`Λ = M Y`, `N = Y^ζ`): the
elementary estimates for the averaged negative grid-bad error. The Weyl conditions of the
negative cell count on the window `[MY, 4MY)` (`cnegU4_upII`, `cnegU4_lowII`) follow from
`ρ^{(H₋−1)W} ≤ N^{−1}`, `Y^{1/4} ≤ ρ^{J₋W} Λ^s` and `Λ^η ≤ Y^{ζ/4}`. Then the averaged error
is bounded by the divisor bound (`cnegU4_negPairs`, the analogue of `csmp4_T2II` at the
negative coordinates), and we have the bookkeeping of the bad pairs and of the final error.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
/-- The bad pairs of the Type II box in case (B). -/
theorem cnegU4_bad_le4 {M Y ζ κ cerr C : ℝ} (hY1 : 1 ≤ Y)
    (h : cerr ≤ ζ * κ / 4) (hC : 4 ≤ C) :
    4 * M ^ 2 * (Y ^ ζ) ^ (-(κ / 4)) ≤ C * M ^ 2 * Y ^ (-cerr) := by
  have hY0 : 0 < Y := by linarith
  have e : (Y ^ ζ) ^ (-(κ / 4)) = Y ^ (-(ζ * κ / 4)) := by
    rw [← Real.rpow_mul hY0.le]; ring_nf
  rw [e]
  have h1 : Y ^ (-(ζ * κ / 4)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have h2 : 4 * M ^ 2 * Y ^ (-(ζ * κ / 4)) ≤ 4 * M ^ 2 * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 4 * M ^ 2 * Y ^ (-cerr) ≤ C * M ^ 2 * Y ^ (-cerr) := by
    have : 0 ≤ M ^ 2 * Y ^ (-cerr) := mul_nonneg hM2 (Real.rpow_nonneg hY0.le _)
    nlinarith
  linarith

omit [Fact (IsIntegral ℤ β)] in
/-- The error of one long Type II box in case (B). -/
theorem cnegU4_final_II {Y N Cbox C3 C4 cerr ζ g g' : ℝ} (hY1 : 1 ≤ Y) (hN : N = Y ^ ζ)
    (hCbox : 0 ≤ Cbox) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) (h1 : cerr ≤ 2 * ζ)
    (h4 : cerr ≤ 1 / 2) :
    Cbox * N ^ (-2 : ℝ) + 2 * g / Y + 2 * g' / Y + C3 * Y ^ (-(1 / 2 : ℝ)) +
        C4 * Y ^ (-(1 / 2 : ℝ)) + 1 / Y ≤
      (Cbox + C3 + C4 + 3) * Y ^ (-cerr) + 2 * g / Y + 2 * g' / Y := by
  have hf := csmp4_final_II (C3 := C3 + C4) (g := g) hY1 hN hCbox (by linarith) h1 h4
  linarith

omit [Fact (IsIntegral ℤ β)] in
/-- The upper Weyl condition at the negative coordinates on the window `[MY, 4MY)`. -/
theorem cnegU4_upII {R Q N ρH Λ L3 η ε D lc : ℝ} (hR : R ≤ 2 * Q ^ 10)
    (hQ0 : 0 ≤ Q) (hQN : Q ≤ N ^ ε) (hε : ε ≤ 1 / 100) (hN1 : 1 ≤ N)
    (hD : 0 ≤ D) (hρ0 : 0 ≤ ρH) (hρH : ρH ≤ N ^ (-1 : ℝ)) (hlc : 0 ≤ lc) (hΛ1 : 1 ≤ Λ)
    (hL3 : L3 = 3 * Λ) (hη1 : η ≤ 1) (hΛη : Λ ^ (2 * η) ≤ N ^ (1 / 2 : ℝ))
    (hbig : (6 * D * lc) ^ 2 ≤ N) :
    R * D * ρH * lc ≤ L3 ^ (-η) := by
  have hN0 : 0 < N := by linarith
  have hΛ0 : 0 < Λ := by linarith
  -- `R ≤ 2 N^{1/10}`
  have hQ10 : Q ^ 10 ≤ N ^ (1 / 10 : ℝ) := by
    have h1 : Q ^ 10 ≤ (N ^ ε) ^ 10 := pow_le_pow_left₀ hQ0 hQN 10
    have h2 : (N ^ ε) ^ 10 = N ^ (10 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    have h3 : N ^ (10 * ε) ≤ N ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  have hRN : R ≤ 2 * N ^ (1 / 10 : ℝ) := by linarith
  -- `6 D lc ≤ N^{1/2}`
  have h6 : 6 * D * lc ≤ N ^ (1 / 2 : ℝ) := by
    have h1 : ((6 * D * lc) ^ 2) ^ (1 / 2 : ℝ) ≤ N ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbig (by norm_num)
    have h2 : ((6 * D * lc) ^ 2) ^ (1 / 2 : ℝ) = 6 * D * lc := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  -- `L3^η ≤ 3 N^{1/4}`
  have hΛη' : Λ ^ η ≤ N ^ (1 / 4 : ℝ) := by
    have h1 : (Λ ^ (2 * η)) ^ (1 / 2 : ℝ) ≤ (N ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hΛ0.le _) hΛη (by norm_num)
    rw [← Real.rpow_mul hΛ0.le, ← Real.rpow_mul hN0.le] at h1
    have e1 : 2 * η * (1 / 2 : ℝ) = η := by ring
    have e2 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
    rwa [e1, e2] at h1
  have h3η : (3 : ℝ) ^ η ≤ 3 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hη1
    rwa [Real.rpow_one] at this
  have hL3η : L3 ^ η ≤ 3 * N ^ (1 / 4 : ℝ) := by
    rw [hL3, Real.mul_rpow (by norm_num) hΛ0.le]
    exact mul_le_mul h3η hΛη' (Real.rpow_nonneg hΛ0.le _) (by norm_num)
  have hL3η0 : 0 < L3 ^ η := Real.rpow_pos_of_pos (by rw [hL3]; linarith) _
  have hrhs : L3 ^ (-η) = (L3 ^ η)⁻¹ := Real.rpow_neg (by rw [hL3]; linarith) _
  -- combine
  have hN14 : 0 < N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have hlhs : R * D * ρH * lc ≤ 2 * N ^ (1 / 10 : ℝ) * D * N ^ (-1 : ℝ) * lc := by
    have h1 : R * D ≤ 2 * N ^ (1 / 10 : ℝ) * D := mul_le_mul_of_nonneg_right hRN hD
    have h2 : R * D * ρH ≤ 2 * N ^ (1 / 10 : ℝ) * D * N ^ (-1 : ℝ) :=
      mul_le_mul h1 hρH hρ0 (by positivity)
    exact mul_le_mul_of_nonneg_right h2 hlc
  have hkey : 2 * N ^ (1 / 10 : ℝ) * D * N ^ (-1 : ℝ) * lc * (3 * N ^ (1 / 4 : ℝ)) ≤ 1 := by
    have e : 2 * N ^ (1 / 10 : ℝ) * D * N ^ (-1 : ℝ) * lc * (3 * N ^ (1 / 4 : ℝ)) =
        (6 * D * lc) * N ^ (1 / 10 + -1 + 1 / 4 : ℝ) := by
      rw [Real.rpow_add hN0, Real.rpow_add hN0]; ring
    rw [e]
    have h1 : (6 * D * lc) * N ^ (1 / 10 + -1 + 1 / 4 : ℝ) ≤
        N ^ (1 / 2 : ℝ) * N ^ (1 / 10 + -1 + 1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hN0.le _)
    have h2 : N ^ (1 / 2 : ℝ) * N ^ (1 / 10 + -1 + 1 / 4 : ℝ) = N ^ (-(3 / 20) : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    have h3 : N ^ (-(3 / 20) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    linarith
  have hfin : 2 * N ^ (1 / 10 : ℝ) * D * N ^ (-1 : ℝ) * lc ≤ (L3 ^ η)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hL3η0]
    have hpos : 0 ≤ 2 * N ^ (1 / 10 : ℝ) * D * N ^ (-1 : ℝ) * lc := by positivity
    exact (mul_le_mul_of_nonneg_left hL3η hpos).trans hkey
  rw [hrhs]
  exact hlhs.trans hfin

omit [Fact (IsIntegral ℤ β)] in
/-- The lower Weyl condition at the negative coordinates on the window `[MY, 4MY)`. -/
theorem cnegU4_lowII {Y Λ L3 ρJ η ζ lc : ℝ} {s : ℕ} (hY1 : 1 ≤ Y) (hΛ1 : 1 ≤ Λ)
    (hL3 : L3 = 3 * Λ) (hηs : η ≤ s) (hΛη : Λ ^ η ≤ Y ^ (ζ / 4))
    (hJlo : Y ^ (1 / 4 : ℝ) ≤ ρJ * Λ ^ s) (hbig3 : 1 ≤ lc * Y ^ (1 / 8 - ζ / 4))
    (hlc : 0 ≤ lc) :
    L3 ^ (η - s) ≤ ρJ * Y ^ (-(1 / 8 : ℝ)) * lc := by
  have hY0 : 0 < Y := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have h1 : L3 ^ (η - s) ≤ Λ ^ (η - s) := by
    rw [hL3]; exact Real.rpow_le_rpow_of_nonpos hΛ0 (by linarith) (by linarith)
  have h2 : Λ ^ (η - s) = Λ ^ η / Λ ^ s := by
    rw [Real.rpow_sub hΛ0, Real.rpow_natCast]
  have hΛs : 0 < Λ ^ s := pow_pos hΛ0 _
  rw [h2] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ hΛs]
  have h3 : Y ^ (ζ / 4) ≤ Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 8 : ℝ)) * lc := by
    have e0 : Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 8 : ℝ)) = Y ^ (ζ / 4) * Y ^ (1 / 8 - ζ / 4) := by
      rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; ring_nf
    have e : Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 8 : ℝ)) * lc =
        Y ^ (ζ / 4) * (lc * Y ^ (1 / 8 - ζ / 4)) := by
      rw [e0]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hbig3 (Real.rpow_nonneg hY0.le (ζ / 4))
    linarith
  have h4 : Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 8 : ℝ)) * lc ≤
      ρJ * Λ ^ s * Y ^ (-(1 / 8 : ℝ)) * lc := by
    apply mul_le_mul_of_nonneg_right _ hlc
    exact mul_le_mul_of_nonneg_right hJlo (Real.rpow_nonneg hY0.le _)
  have e2 : ρJ * Λ ^ s * Y ^ (-(1 / 8 : ℝ)) * lc = ρJ * Y ^ (-(1 / 8 : ℝ)) * lc * Λ ^ s := by
    ring
  linarith

omit [Fact (IsIntegral ℤ β)] in
/-- The deep label `J₋` satisfies `ρ^{J₋ W} ≥ Y^{−A s}` when `Λ ≤ Y^A`. -/
theorem cnegU4_rhoJ_lowII {Y Λ ρJ A : ℝ} {s : ℕ} (hY1 : 1 ≤ Y) (hΛ1 : 1 ≤ Λ)
    (hΛA : Λ ≤ Y ^ A) (hlo : Y ^ (1 / 4 : ℝ) ≤ ρJ * Λ ^ s) : Y ^ (-(A * s)) ≤ ρJ := by
  have hY0 : 0 < Y := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛs : 0 < Λ ^ s := pow_pos hΛ0 _
  have h1 : 1 ≤ ρJ * Λ ^ s := (Real.one_le_rpow hY1 (by norm_num)).trans hlo
  have h2 : Λ ^ s ≤ (Y ^ A) ^ s := pow_le_pow_left₀ hΛ0.le hΛA s
  have h3 : (Y ^ A) ^ s = Y ^ (A * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
  have h4 : Y ^ (-(A * s)) = (Y ^ (A * s))⁻¹ := Real.rpow_neg hY0.le _
  rw [h4, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hY0 _)]
  have hρ : 0 ≤ ρJ := by
    by_contra h
    have h : ρJ < 0 := lt_of_not_ge h
    have : ρJ * Λ ^ s < 0 := mul_neg_of_neg_of_pos h hΛs
    linarith
  calc 1 ≤ ρJ * Λ ^ s := h1
    _ ≤ ρJ * Y ^ (A * s) := mul_le_mul_of_nonneg_left (by rw [← h3]; exact h2) hρ

open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type II: the averaged negative grid-bad error.
The bad `w = m y ∈ [MY, 4MY)` at the negative coordinates are counted by the negative cell
count (`cnegU4_E_countN`, with the Weyl conditions `cnegU4_upII`, `cnegU4_lowII`), and each
`w` has at most `C_ξ (4Λ)^ξ` representations `w = m y` (`csmp4_pairs_GB`, `csmp4_T2II`). -/
theorem cnegU4_negPairs (hP : IsPisot β) (hd : 2 ≤ dimP β) (sh : CSampLocalShape β)
    (a : ℕ → ℤ) (Bp : ℕ) (hBp : 0 < Bp) (has : 0 < a sh.s) (jj : Fin sh.nS → ℕ)
    (bsh : ℕ → ℕ) (hdiv : ∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), a l * x ^ l)
    {ε ζ : ℝ} (Y : ℕ) (hζ0 : 0 ≤ ζ) (hε1 : ε ≤ 1 / 100)
    (hR0 : 0 < ⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊)
    (hR16 : 16 ≤ ⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊)
    (hRle : (⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ) ≤ 2 * csampQ β ε ((Y : ℝ) ^ ζ) ^ 10)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊))
    {Cw' cw : ℝ} (hCw' : 0 ≤ Cw') (hcw : 0 ≤ cw)
    (hvol : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε ((Y : ℝ) ^ ζ) ^ (-cw)))
    {η κN L₀N : ℝ} (hκN : 0 < κN)
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀N ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ sh.s →
      (∀ n : ℕ, ∃ m : ℤ, V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) = m) → ∀ j : ℕ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        (L : ℝ) ^ (η - sh.s) ≤ ‖cnegFreq β k j‖ * |V.coeff sh.s| ∧
        ‖cnegFreq β k j‖ * |V.coeff sh.s| ≤ (L : ℝ) ^ (-η)) →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)).card : ℝ) ≤
        64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κN)))
    (Jm M : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y) (hL₀ : L₀N ≤ (Y : ℝ))
    {A : ℝ}
    (hfl : ∀ (Y' : ℝ) (J : ℕ), 1 ≤ Y' →
      Y' ^ (-(A * sh.s)) ≤ csampRho β ^ (J * csampW β ε ((Y : ℝ) ^ ζ)) →
      ∀ jj : ℕ, (cnegHm β ε ((Y : ℝ) ^ ζ) - 1) * csampW β ε ((Y : ℝ) ^ ζ) ≤ jj →
      jj ≤ J * csampW β ε ((Y : ℝ) ^ ζ) →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
        (‖k‖ : ℝ) ≤ (⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ : ℕ) →
        csampRho β ^ (J * csampW β ε ((Y : ℝ) ^ ζ)) * Y' ^ (-(1 / 8 : ℝ)) ≤
          ‖cnegFreq β k jj‖)
    (hJlo : (Y : ℝ) ^ (1 / 4 : ℝ) ≤
      csampRho β ^ (Jm * csampW β ε ((Y : ℝ) ^ ζ)) * ((M : ℝ) * Y) ^ sh.s)
    (hρH : csampRho β ^ ((cnegHm β ε ((Y : ℝ) ^ ζ) - 1) * csampW β ε ((Y : ℝ) ^ ζ)) ≤
      ((Y : ℝ) ^ ζ) ^ (-1 : ℝ))
    (hQ1 : 1 ≤ csampQ β ε ((Y : ℝ) ^ ζ))
    (hQN : csampQ β ε ((Y : ℝ) ^ ζ) ≤ ((Y : ℝ) ^ ζ) ^ ε)
    (hNQ : ((Y : ℝ) ^ ζ) ^ ε ≤ β * csampQ β ε ((Y : ℝ) ^ ζ))
    (hAη : A * η = ζ / 4) (hη0 : 0 < η) (hη1 : η ≤ 1) (hηs : η ≤ sh.s)
    (hbig3 : 1 ≤ (a sh.s : ℝ) / Bp * (Y : ℝ) ^ (1 / 8 - ζ / 4))
    (hbig6 : (6 * cnegSDualM β * ((a sh.s : ℝ) / Bp)) ^ 2 ≤ (Y : ℝ) ^ ζ)
    {ξ Cdiv CcntN : ℝ} (hξ0 : 0 < ξ) (hCdiv1 : 1 ≤ Cdiv)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ ξ)
    (hεκ : 10 * ε * (dimP β : ℝ) * ζ ≤ min κN 1 / 4)
    (hΛA : 4 * ((M : ℝ) * Y) ≤ (Y : ℝ) ^ A)
    (hξ1 : A * ξ ≤ ζ * ε * cw / 2) (hξ2 : A * ξ ≤ min κN 1 / 4)
    (hcnt : (cnegUpperCount sh ε ((Y : ℝ) ^ ζ) : ℝ) ≤ CcntN) (hε : 0 ≤ ε) :
    2 * (2 * (M : ℝ) * (∑ m ∈ Finset.Ico M (2 * M),
      (((Finset.Ico Y (2 * Y)).filter (fun y : ℕ =>
        cnegU4GBN sh a Bp jj bsh ε ((Y : ℝ) ^ ζ) hR0 cellBad Jm ((m : ℝ) * y))).card : ℝ))) /
        Y ≤
      12 * (M : ℝ) ^ 2 * ((sh.nS : ℝ) * CcntN * 64 ^ dimP β * Cw' * Cdiv *
        (β ^ cw + 2 ^ dimP β)) * ((Y : ℝ) ^ (-(ζ * ε * cw / 2)) + (Y : ℝ) ^ (-(min κN 1 / 2))) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : 1 ≤ ((Y : ℝ) ^ ζ) := Real.one_le_rpow hY1 hζ0
  have hN0 : 0 < ((Y : ℝ) ^ ζ) := by linarith
  have hQ0 : 0 < csampQ β ε ((Y : ℝ) ^ ζ) := by linarith
  set Λ : ℝ := (M : ℝ) * Y with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hMr hY1
  have hΛ0 : 0 < Λ := by linarith
  have hΛA' : Λ ≤ (Y : ℝ) ^ A := by linarith
  have hBp0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hlc : (0 : ℝ) ≤ (a sh.s : ℝ) / Bp := div_nonneg (by exact_mod_cast has.le) hBp0.le
  have hρ0 := csep_rho_pos hP hd
  -- `Λ^η ≤ Y^{ζ/4}` and `Λ^{2η} ≤ ((Y : ℝ) ^ ζ)^{1/2}`
  have hΛη : Λ ^ η ≤ (Y : ℝ) ^ (ζ / 4) := by
    have h1 : Λ ^ η ≤ ((Y : ℝ) ^ A) ^ η := Real.rpow_le_rpow hΛ0.le hΛA' hη0.le
    rwa [← Real.rpow_mul hY0.le, hAη] at h1
  have hΛ2η : Λ ^ (2 * η) ≤ ((Y : ℝ) ^ ζ) ^ (1 / 2 : ℝ) := by
    have h1 : Λ ^ (2 * η) ≤ ((Y : ℝ) ^ A) ^ (2 * η) :=
      Real.rpow_le_rpow hΛ0.le hΛA' (by linarith)
    have h2 : ((Y : ℝ) ^ A) ^ (2 * η) = ((Y : ℝ) ^ ζ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_mul hY0.le]; congr 1; linarith
    linarith
  -- the Weyl conditions on `[MY, 4MY)`
  have e3 : ((3 * M * Y : ℕ) : ℝ) = 3 * Λ := by rw [hΛ]; push_cast; ring
  have hYJ := cnegU4_rhoJ_lowII hY1 hΛ1 hΛA' hJlo
  have hfreq : ∀ jj' : ℕ, (cnegHm β ε ((Y : ℝ) ^ ζ) - 1) * csampW β ε ((Y : ℝ) ^ ζ) ≤ jj' →
      jj' ≤ (Jm - 1) * csampW β ε ((Y : ℝ) ^ ζ) → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
        (‖k‖ : ℝ) ≤ (⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ : ℕ) →
        csampRho β ^ (Jm * csampW β ε ((Y : ℝ) ^ ζ)) * (Y : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ‖cnegFreq β k jj'‖ :=
    fun jj' h1 h2 => hfl Y Jm hY1 hYJ jj' h1 (h2.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hup := cnegU4_upII (R := (⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ)) (L3 := ((3 * M * Y : ℕ) : ℝ))
    hRle hQ0.le hQN hε1 hN1 (cnegS_dualM_nonneg (β := β)) (pow_nonneg hρ0.le _) hρH hlc hΛ1
    e3 hη1 hΛ2η hbig6
  have hlow := cnegU4_lowII (L3 := ((3 * M * Y : ℕ) : ℝ)) hY1 hΛ1 e3 hηs hΛη hJlo hbig3 hlc
  have hL₀' : L₀N ≤ ((3 * M * Y : ℕ) : ℝ) := by
    rw [e3]
    have : (Y : ℝ) ≤ Λ := le_mul_of_one_le_left hY0.le hMr
    linarith
  have hE := cnegU4_E_countN hP hd sh a Bp hBp has jj bsh ε ((Y : ℝ) ^ ζ) hR0 hR16 cellBad hCw' hvol
    hcell hdiv Jm M Y hL₀' hfreq hup hlow
  have hpairs := csmp4_pairs_GB (fun w => cnegU4GBN sh a Bp jj bsh ε ((Y : ℝ) ^ ζ) hR0 cellBad Jm w) M Y
    hM hY hξ0 hCdiv
  have e4 : ((4 * M * Y : ℕ) : ℝ) = 4 * Λ := by rw [hΛ]; push_cast; ring
  rw [e4] at hpairs
  rw [e3] at hE
  have hT := csmp4_T2II (d := dimP β) (M := (M : ℝ)) (Y := (Y : ℝ)) (Λ := Λ)
    (Q := csampQ β ε ((Y : ℝ) ^ ζ)) (R := (⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ))
    (cnt := ((cnegUpperCount sh ε ((Y : ℝ) ^ ζ) : ℕ) : ℝ)) (Ccnt := CcntN) (Cw := Cw') (cw := cw)
    (κ := κN) (ε := ε) (ζ := ζ) (nS := (sh.nS : ℝ)) (bβ := β ^ cw) (ξ := ξ) (Cdiv := Cdiv)
    (A := A) hY1 hMr rfl hQ1 hcw (Real.rpow_nonneg hβ0.le cw)
    (csmp4_Qneg hY1 rfl hζ0 hε hQ0 hNQ hβ0 hcw) (Nat.cast_nonneg _)
    (csmp4_Rpow (Nat.cast_nonneg _) hRle hQ0.le hQN hY0.le rfl) hκN hεκ hξ0.le hΛA hξ1 hξ2
    (Nat.cast_nonneg _) hcnt (Nat.cast_nonneg _) hCw' (by linarith only [hCdiv1]) hpairs hE
  refine hT.trans (le_of_eq ?_)
  ring

end GelfondSarnak.PisotNumeration
