import GelfondSarnak.PisotNumeration.CSepSlope
import GelfondSarnak.PisotNumeration.CSmp2SlopeForm
import GelfondSarnak.PisotNumeration.CSmp2Data
import GelfondSarnak.PisotNumeration.CSmp3Params

/-!
# The slope test

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests": "Each
slope test is `u ∑_i a_iR_i^*(y)` for a nonzero integral array … Apply
\eqref{c:reserved-row-law} … the slope exclusions cost `O(Q^{−1})`."

The finite family of nonzero forms is `csepSlopeForms` (`csep_slope_reduction`, paper
`c:pisot-separation`). For the datum `csmp2Datum pp y u` the form value is
`u · R^*(arr_f)(y)` with the reserved array `arr_f = s a_s λ f` (`csmp3_formVal_datum`).
`csmp2_slope_mass` then bounds the weighted measure of the slope failures; with
`γ = Q^{−10dF_1}`, `H_n = ⌈Q^{20dF_1}⌉` and `#forms ≤ 8(H+2)9^dQ^{2dF_1}` it is at most `Q^{−1}`.

The weight multipliers `mmW` and the factors `λ` encode both types: Type II `mmW = m`, `λ = 1`;
Type I `mmW = 1`, `λ = m_1^s`. The only assumption on the size of the datum is
`|s a_s λ_i| ≤ N^{1/100}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Parameters Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The slope form value of the sampled datum is `u` times a reserved array value. -/
theorem csmp3_formVal_datum {sh : CSampLocalShape β} (pp : CSmp2Poly sh) {lset : Finset ℕ}
    (hsl : sh.s ∈ lset) (mmW lam : Fin sh.ng → ℤ)
    (hlam : ∀ i, pp.mm i ^ sh.s = lam i * mmW i ^ sh.s) (y : ℤ) (u : ℕ) (hu : 1 ≤ u)
    (f : Fin sh.ng → Fin (dimP β - 1) → ℤ) :
    csepFormVal f (csmp2Datum pp y u hu).vel = ((u : ℤ) : ℝ) * csmp2ResVal (csampAlpha β) mmW
      (csmp2Arr (s := sh.s) (lset := lset) ((sh.s : ℤ) * pp.a sh.s) lam f) (y : ℝ) := by
  unfold csepFormVal
  refine csmp2_form_eq sh.s_pos hsl (csampAlpha β) mmW _ lam (y : ℝ) (u : ℤ) _ (fun i c => ?_) f
  have h := congrArg (fun z : ℤ => (z : ℝ)) (hlam i)
  simp only [Int.cast_mul, Int.cast_pow] at h
  simp only [csmp2Datum]
  rw [h]
  push_cast
  ring

/-- A bound on the height `H` of the windows: `H < 2/ε + 1`. -/
theorem csmp3_H_le (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → (csampH β ε N : ℝ) + 2 ≤ 2 / ε + 3 := by
  obtain ⟨N₀, -, h⟩ := csmp3_scale hP hε 0
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨-, hW1, -, hWu, -, hHu, -, -⟩ := h N hN
  have hW : (1 : ℝ) ≤ csampW β ε N := by exact_mod_cast hW1
  set H : ℝ := (csampH β ε N : ℝ)
  set W : ℝ := (csampW β ε N : ℝ)
  set L := Real.logb β N
  have h1 : ε * (H * W) < ε * (L + W) := mul_lt_mul_of_pos_left hHu hε
  have h2 : (ε * H) * W < (2 + ε) * W := by nlinarith
  have h3 : ε * H < 2 + ε := lt_of_mul_lt_mul_right h2 (by linarith)
  have h4 : H < 2 / ε + 1 := by
    rw [div_add_one hε.ne', lt_div_iff₀ hε]; linarith
  linarith

/-- Paper: c:arithmetic-sampling, the slope test (test 3) for the sampled data. -/
theorem csmp3_slope_test (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) (hc : c ≠ 0)
    {s A K : ℕ} (hA : 20 ≤ A) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (dimP β - 1 + 1) * (A + 20 * csampA1 β + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ (sh : CSampLocalShape β), sh.s = s → 1 ≤ sh.slopeBound →
      ∀ (pp : CSmp2Poly sh) (lset : Finset ℕ), s ∈ lset →
      ∀ (mmW lam : Fin sh.ng → ℤ), (∀ i, lam i ≠ 0) →
        (∀ i, pp.mm i ^ sh.s = lam i * mmW i ^ sh.s) →
        (∀ i, |((sh.s : ℤ) * pp.a sh.s * lam i : ℝ)| ≤ N ^ (1 / 100 : ℝ)) →
      ∀ (Jg : Finset ℤ), (∀ y ∈ Jg, CSampRowIndep sh.ng (dimP β - 1) s lset (csampAlpha β) mmW
          N K (y : ℝ)) →
      ∀ U : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U →
      ∀ (Y : ℝ) (hY : 0 < Y), (Jg.card : ℝ) ≤ Y →
      ∀ (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u),
        (∀ y u, w y u = csampRowWeight sh.ng (dimP β - 1) s lset 1 N A (csampAlpha β) mmW
          (y : ℝ) u) →
      ∃ bad : Finset (Fin (csmp2Data pp Jg U Y hY.le w hw).count),
        ∑ ι ∈ bad, (csmp2Data pp Jg U Y hY.le w hw).mass ι ≤
          sh.slopeBound * (csampQ β ε N) ^ (-1 : ℝ) ∧
        ∀ ι, 0 < (csmp2Data pp Jg U Y hY.le w hw).mass ι → ι ∉ bad →
          CSampSlopeTests c sh ε N ((csmp2Data pp Jg U Y hY.le w hw).datum ι) := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨ε₀, hε₀, hred⟩ := csep_slope_reduction hP hd c hc
  obtain ⟨N₁, hmass⟩ := csmp2_slope_mass (dimP β - 1) A (20 * csampA1 β) K s hA hs hK
  obtain ⟨-, -, -, -, -, -, -, -, -, hA1n, hF1⟩ := csep_exponents hP hd
  have hA1 : 1 ≤ csampA1 β := by
    have : 4 ≤ dimP β * dimP β := Nat.mul_le_mul hd hd
    have h200 : 200 * dimP β * dimP β = 200 * (dimP β * dimP β) := by ring
    omega
  have hK1 : 1 ≤ K := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hK
  set d : ℕ := dimP β with hd'
  set F₁ : ℕ := csampF1 β with hF₁'
  have hdF : (1 : ℝ) ≤ (d : ℝ) * F₁ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have : (1 : ℝ) ≤ F₁ := by exact_mod_cast hF1
    nlinarith
  refine ⟨min ε₀ (1 / (40 * ((d : ℝ) * F₁))), lt_min hε₀ (by positivity),
    fun ε hε hεle => ?_⟩
  have hεε₀ : ε ≤ ε₀ := hεle.trans (min_le_left _ _)
  have hεd : ε * (40 * ((d : ℝ) * F₁)) ≤ 1 := by
    have := hεle.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨N₂, hN₂⟩ := hred ε hε hεε₀
  obtain ⟨N₃, hH⟩ := csmp3_H_le hP hε
  set CH : ℝ := 2 / ε + 3 with hCH
  have hCH0 : 0 < CH := by positivity
  obtain ⟨Wmin, hWmin⟩ := pow_unbounded_of_one_lt (max 4 (192 * CH * 9 ^ d)) hβ1
  obtain ⟨N₄, -, hpow⟩ := csmp3_pow_facts hP hε Wmin
  have ev := (eventually_ge_atTop (max (max N₁ N₂) (max N₃ N₄))).and <|
    (eventually_ge_atTop (1 : ℝ)).and <|
    (csamp_ev_mul_le 2 (p := 1 / 2 + 1 / 100 + 10 * (csampA1 β : ℝ))
      (q := 20 * (csampA1 β : ℝ)) (by
        have : (1 : ℝ) ≤ csampA1 β := by exact_mod_cast hA1
        linarith)).and
    (csamp_ev_mul_le (128 * CH * 9 ^ d) (p := 1 - 20 * (K : ℝ)) (q := 0) (by
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh hsh hsB pp lset hsl mmW lam hlam hmm hsize Jg hind U hU Y hY hJY w hw
    hwdef => ?_⟩
  obtain ⟨hNmax, hN1, eA, eB⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNmax
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNmax
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNmax
  have hNN₄ : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNmax
  have hN0 : 0 < N := by linarith
  obtain ⟨hWm, -, -, -, -, hQ1, hQN, -⟩ := hpow N hNN₄
  set Q := csampQ β ε N with hQdef
  have hQ0 : 0 < Q := by linarith
  have hQbig : max 4 (192 * CH * 9 ^ d) ≤ Q := by
    refine hWmin.le.trans ?_
    rw [hQdef, csampQ]
    exact pow_le_pow_right₀ hβ1.le hWm
  have hQ4 : 4 ≤ Q := le_trans (le_max_left _ _) hQbig
  have hQC : 192 * CH * 9 ^ d ≤ Q := le_trans (le_max_right _ _) hQbig
  obtain ⟨hforms, hcard, hslope⟩ := hN₂ N hNN₂ sh
  have hng : (sh.ng : ℝ) ≤ 2 := by
    rcases sh.ng_mem with h | h <;> rw [h] <;> norm_num
  have hHb := hH N hNN₃
  subst hsh
  -- the parameters of the slope mass
  set T := csepSlopeForms c sh ε N with hT
  set F : ℤ := (sh.s : ℤ) * pp.a sh.s with hF
  set arr : (Fin sh.ng → Fin (d - 1) → ℤ) →
      CSampResv sh.ng (d - 1) sh.s lset → ℤ :=
    fun f => csmp2Arr (s := sh.s) (lset := lset) F lam f with harr
  set γ : ℝ := Q ^ (-(10 * (d : ℝ) * F₁)) with hγ
  set Hn : ℕ := ⌈Q ^ (20 * d * F₁)⌉₊ with hHn
  have hQe : ∀ x : ℝ, 0 ≤ x → Q ^ x ≤ N ^ (ε * x) := fun x hx => by
    rw [Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow hQ0.le hQN hx
  have hγ0 : 0 < γ := by positivity
  have hγ4 : γ ≤ 1 / 4 := by
    have h1 : γ ≤ Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : Q ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) hQ4
    linarith
  have hQpow1 : (1 : ℝ) ≤ Q ^ (20 * d * F₁) := one_le_pow₀ (by linarith)
  have hHn1 : 1 ≤ Hn := Nat.one_le_iff_ne_zero.mpr (by
    rw [hHn]; positivity)
  have hHnle : (Hn : ℝ) ≤ 2 * N ^ (1 / 2 : ℝ) := by
    have h1 : (Hn : ℝ) ≤ Q ^ (20 * d * F₁) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : Q ^ (20 * d * F₁) ≤ N ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]
      refine (hQe _ (by positivity)).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      push_cast
      nlinarith
    have h3 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    linarith
  have hγHn : 1 / (γ * Hn) ≤ γ := by
    have hHnQ : Q ^ (20 * d * F₁) ≤ (Hn : ℝ) := Nat.le_ceil _
    have hprod : γ * Q ^ (20 * d * F₁) = Q ^ (10 * (d : ℝ) * F₁) := by
      rw [hγ, ← Real.rpow_natCast, ← Real.rpow_add hQ0]
      push_cast; ring_nf
    have hγinv : γ = (Q ^ (10 * (d : ℝ) * F₁))⁻¹ := by
      rw [hγ, Real.rpow_neg hQ0.le]
    rw [one_div]
    calc (γ * Hn)⁻¹ ≤ (γ * Q ^ (20 * d * F₁))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hHnQ hγ0.le)
      _ = γ := by rw [hprod, hγinv]
  -- the arrays are nonzero and of size at most `N^B`
  have harr0 : ∀ t ∈ T, arr t ≠ 0 := fun t ht =>
    csmp2_arr_ne_zero sh.s_pos hsl
      (mul_ne_zero (by exact_mod_cast (by have := sh.s_pos; omega : sh.s ≠ 0)) pp.lead_ne)
      hlam (hforms t ht).1
  have hbd : ∀ t ∈ T, ∀ h : ℤ, |h| ≤ Hn → ∀ R, |((h * arr t R : ℤ) : ℝ)| ≤
      N ^ ((20 * csampA1 β : ℕ) : ℝ) := by
    intro t ht h hh R
    have hent : |((t R.1.grp R.1.coord : ℤ) : ℝ)| ≤ N ^ (10 * (csampA1 β : ℝ)) := by
      have h1 : |((t R.1.grp R.1.coord : ℤ) : ℝ)| ≤ ‖t R.1.grp‖ := by
        have := norm_le_pi_norm (t R.1.grp) R.1.coord
        rwa [Int.norm_eq_abs] at this
      refine h1.trans ((hforms t ht).2 R.1.grp |>.trans (le_of_eq ?_))
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    have hh' : |(h : ℝ)| ≤ 2 * N ^ (1 / 2 : ℝ) := by
      have : |(h : ℝ)| ≤ (Hn : ℝ) := by exact_mod_cast hh
      linarith
    have hF' := hsize R.1.grp
    have heq : ((h * arr t R : ℤ) : ℝ) = (h : ℝ) * (((sh.s : ℤ) * pp.a sh.s * lam R.1.grp : ℤ) : ℝ) *
        ((t R.1.grp R.1.coord : ℤ) : ℝ) := by
      simp only [harr, csmp2Arr, hF]; push_cast; ring
    rw [heq, abs_mul, abs_mul]
    have hF'' : |(((sh.s : ℤ) * pp.a sh.s * lam R.1.grp : ℤ) : ℝ)| ≤ N ^ (1 / 100 : ℝ) := by
      push_cast; exact hF'
    calc |(h : ℝ)| * |(((sh.s : ℤ) * pp.a sh.s * lam R.1.grp : ℤ) : ℝ)| *
          |((t R.1.grp R.1.coord : ℤ) : ℝ)|
        ≤ 2 * N ^ (1 / 2 : ℝ) * N ^ (1 / 100 : ℝ) * N ^ (10 * (csampA1 β : ℝ)) :=
          mul_le_mul (mul_le_mul hh' hF'' (abs_nonneg _) (by positivity)) hent
            (abs_nonneg _) (by positivity)
      _ = 2 * N ^ (1 / 2 + 1 / 100 + 10 * (csampA1 β : ℝ)) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0]; ring
      _ ≤ N ^ (20 * (csampA1 β : ℝ)) := eA
      _ = N ^ ((20 * csampA1 β : ℕ) : ℝ) := by push_cast; ring_nf
  have hwm := hmass N hNN₁ sh.ng (by rcases sh.ng_mem with h | h <;> omega) lset (csampAlpha β)
    mmW Jg hind U hU T arr harr0 Hn hHn1 hbd γ hγ0 hγ4
  -- the arithmetic
  have hTc : (T.card : ℝ) ≤ 8 * CH * 9 ^ d * Q ^ (2 * d * F₁) := by
    refine hcard.trans ?_
    have hQp : 0 ≤ Q ^ (2 * d * F₁) := by positivity
    show 4 * (sh.ng : ℝ) * ((csampH β ε N : ℝ) + 2) * 9 ^ d * Q ^ (2 * d * F₁) ≤ _
    calc 4 * (sh.ng : ℝ) * ((csampH β ε N : ℝ) + 2) * 9 ^ d * Q ^ (2 * d * F₁)
        ≤ 4 * 2 * CH * 9 ^ d * Q ^ (2 * d * F₁) := by
          have h9 : (0 : ℝ) ≤ 9 ^ d := by positivity
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h9) hQp
          exact mul_le_mul (by linarith only [hng]) hHb (by positivity) (by norm_num)
      _ = 8 * CH * 9 ^ d * Q ^ (2 * d * F₁) := by ring
  have hY' : Y⁻¹ * (Jg.card : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]; exact hJY
  have hbracket : 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn)) ≤
      12 * γ + 8 * N ^ (-(20 * (K : ℝ))) :=
    calc 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn))
        ≤ 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + γ) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hγHn _) (by norm_num)
      _ = 12 * γ + 8 * N ^ (-(20 * (K : ℝ))) := by ring
  -- the two pieces
  have hP1 : 8 * CH * 9 ^ d * Q ^ (2 * d * F₁) * (12 * γ) ≤ Q ^ (-1 : ℝ) / 2 := by
    have hexp : Q ^ (2 * d * F₁) * γ = Q ^ (-1 : ℝ) * Q ^ (-((8 * (d : ℝ) * F₁) - 1)) := by
      rw [hγ, ← Real.rpow_natCast, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
      push_cast; ring_nf
    have hQm : Q ^ (-((8 * (d : ℝ) * F₁) - 1)) ≤ Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hQ4) (by linarith only [hdF])
    have hQinv : Q ^ (-1 : ℝ) * Q = 1 := by
      rw [Real.rpow_neg_one]; field_simp
    have hQ1' : 0 < Q ^ (-1 : ℝ) := by positivity
    calc 8 * CH * 9 ^ d * Q ^ (2 * d * F₁) * (12 * γ)
        = 96 * CH * 9 ^ d * (Q ^ (2 * d * F₁) * γ) := by ring
      _ = 96 * CH * 9 ^ d * Q ^ (-1 : ℝ) * Q ^ (-((8 * (d : ℝ) * F₁) - 1)) := by
          rw [hexp]; ring
      _ ≤ 96 * CH * 9 ^ d * Q ^ (-1 : ℝ) * Q ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left hQm (by positivity)
      _ ≤ Q / 2 * Q ^ (-1 : ℝ) * Q ^ (-1 : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hQ1'.le) hQ1'.le
          linarith only [hQC]
      _ = Q ^ (-1 : ℝ) / 2 := by
          rw [show Q / 2 * Q ^ (-1 : ℝ) * Q ^ (-1 : ℝ) = (Q ^ (-1 : ℝ) * Q) * Q ^ (-1 : ℝ) / 2
            by ring, hQinv, one_mul]
  have hP2 : 8 * CH * 9 ^ d * Q ^ (2 * d * F₁) * (8 * N ^ (-(20 * (K : ℝ)))) ≤
      Q ^ (-1 : ℝ) / 2 := by
    have hQ2 : Q ^ (2 * d * F₁) * Q ≤ N := by
      have : Q ^ (2 * d * F₁) * Q = Q ^ ((2 * (d : ℝ) * F₁) + 1) := by
        rw [Real.rpow_add hQ0, Real.rpow_one, ← Real.rpow_natCast]; push_cast; ring_nf
      rw [this]
      refine (hQe _ (by positivity)).trans ?_
      calc N ^ (ε * (2 * (d : ℝ) * F₁ + 1)) ≤ N ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith only [hεd, hdF, hε])
        _ = N := Real.rpow_one N
    have hNK : N * N ^ (-(20 * (K : ℝ))) = N ^ (1 - 20 * (K : ℝ)) := by
      rw [show (1 - 20 * (K : ℝ)) = 1 + -(20 * (K : ℝ)) by ring, Real.rpow_add hN0,
        Real.rpow_one]
    have hB : 128 * CH * 9 ^ d * N ^ (1 - 20 * (K : ℝ)) ≤ 1 := by
      have := eB; rw [Real.rpow_zero] at this; exact this
    have hQinv : Q ^ (-1 : ℝ) * Q = 1 := by
      rw [Real.rpow_neg_one]; field_simp
    have hNK0 : 0 ≤ N ^ (-(20 * (K : ℝ))) := by positivity
    have hQ1' : 0 < Q ^ (-1 : ℝ) := by positivity
    calc 8 * CH * 9 ^ d * Q ^ (2 * d * F₁) * (8 * N ^ (-(20 * (K : ℝ))))
        = Q ^ (-1 : ℝ) / 2 * (128 * CH * 9 ^ d * (Q ^ (2 * d * F₁) * Q) *
            N ^ (-(20 * (K : ℝ)))) := by
          rw [show Q ^ (-1 : ℝ) / 2 * (128 * CH * 9 ^ d * (Q ^ (2 * d * F₁) * Q) *
            N ^ (-(20 * (K : ℝ)))) = (Q ^ (-1 : ℝ) * Q) * (64 * CH * 9 ^ d * Q ^ (2 * d * F₁) *
            N ^ (-(20 * (K : ℝ)))) by ring, hQinv]
          ring
      _ ≤ Q ^ (-1 : ℝ) / 2 * (128 * CH * 9 ^ d * N * N ^ (-(20 * (K : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hNK0
          exact mul_le_mul_of_nonneg_left hQ2 (by positivity)
      _ = Q ^ (-1 : ℝ) / 2 * (128 * CH * 9 ^ d * N ^ (1 - 20 * (K : ℝ))) := by
          rw [← hNK]; ring
      _ ≤ Q ^ (-1 : ℝ) / 2 * 1 := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = Q ^ (-1 : ℝ) / 2 := mul_one _
  have hTcard0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hbr0 : 0 ≤ 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn)) := by positivity
  have hC8 : 0 ≤ 8 * CH * 9 ^ d * Q ^ (2 * d * F₁) := by positivity
  have hQi : 0 ≤ Q ^ (-1 : ℝ) := by positivity
  have hYi : 0 ≤ Y⁻¹ := inv_nonneg.mpr hY.le
  -- the bad set
  set data := csmp2Data pp Jg U Y hY.le w hw with hdata
  let G : ℤ × ℕ → ℝ := fun p => if ∃ t ∈ T, circleNorm (((p.2 : ℤ) : ℝ) *
    csmp2ResVal (csampAlpha β) mmW (arr t) (p.1 : ℝ)) < γ then 1 else 0
  refine ⟨Finset.univ.filter (fun ι => ¬ ∀ f ∈ T, γ ≤ distZ (csepFormVal f (data.datum ι).vel)),
    ?_, fun ι _ hι => hslope _ (by
      rw [Finset.mem_filter] at hι
      push Not at hι
      exact hι (Finset.mem_univ _))⟩
  have hGι : ∀ ι, (if ¬ ∀ f ∈ T, γ ≤ distZ (csepFormVal f (data.datum ι).vel) then (1 : ℝ)
      else 0) = G (csmp2Atom Jg U ι).1 := by
    intro ι
    have hval : ∀ f, csepFormVal f (data.datum ι).vel = (((csmp2Atom Jg U ι).1.2 : ℤ) : ℝ) *
        csmp2ResVal (csampAlpha β) mmW (arr f) ((csmp2Atom Jg U ι).1.1 : ℝ) := fun f =>
      csmp3_formVal_datum pp hsl mmW lam hmm _ _ (csmp2Atoms_u (csmp2Atom Jg U ι)) f
    simp only [G, hval, distZ, ← circleNorm_eq_abs_sub_round, not_forall, not_le, exists_prop]
  have hsum : ∑ ι ∈ Finset.univ.filter (fun ι =>
      ¬ ∀ f ∈ T, γ ≤ distZ (csepFormVal f (data.datum ι).vel)), data.mass ι =
      Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => csampRowWeight sh.ng (dimP β - 1) sh.s lset 1 N A
        (csampAlpha β) mmW (y : ℝ) u *
        (if ∃ t ∈ T, circleNorm (u * csmp2ResVal (csampAlpha β) mmW (arr t) (y : ℝ)) < γ
          then 1 else 0)) := by
    rw [Finset.sum_filter]
    have h1 : ∀ ι, (if ¬ ∀ f ∈ T, γ ≤ distZ (csepFormVal f (data.datum ι).vel) then data.mass ι
        else 0) = data.mass ι * G (csmp2Atom Jg U ι).1 := by
      intro ι; rw [← hGι]; split_ifs <;> simp
    simp only [h1]
    rw [csmp2Data_sum pp Jg U Y hY.le w hw G]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold cupRealMean
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun n _ => ?_)
    simp only [hwdef, G, Int.toNat_natCast]
  rw [hsum]
  calc Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => csampRowWeight sh.ng (dimP β - 1) sh.s lset 1 N A
        (csampAlpha β) mmW (y : ℝ) u *
        (if ∃ t ∈ T, circleNorm (u * csmp2ResVal (csampAlpha β) mmW (arr t) (y : ℝ)) < γ
          then 1 else 0))
      ≤ Y⁻¹ * (Jg.card * (T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) +
          1 / (γ * Hn))))) := mul_le_mul_of_nonneg_left hwm hYi
    _ = (Y⁻¹ * Jg.card) * (T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) +
          1 / (γ * Hn)))) := by ring
    _ ≤ 1 * (T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn)))) :=
        mul_le_mul_of_nonneg_right hY' (mul_nonneg hTcard0 hbr0)
    _ ≤ (8 * CH * 9 ^ d * Q ^ (2 * d * F₁)) * (12 * γ + 8 * N ^ (-(20 * (K : ℝ)))) := by
        rw [one_mul]
        exact mul_le_mul hTc hbracket hbr0 hC8
    _ ≤ Q ^ (-1 : ℝ) / 2 + Q ^ (-1 : ℝ) / 2 := by rw [mul_add]; exact add_le_add hP1 hP2
    _ = 1 * Q ^ (-1 : ℝ) := by ring
    _ ≤ sh.slopeBound * Q ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right hsB hQi

end GelfondSarnak.PisotNumeration
