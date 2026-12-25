import GelfondSarnak.PisotNumeration.COstSOffW
import GelfondSarnak.PisotNumeration.CSampReserved

/-!
# Ostrowski sampling: the Weyl means of the offsets in Type I

Paper, proof of Proposition `c:ostrowski-sampling`, test 4 in Type I: the offsets
`α(R_gj − R_gj_*)` have degree `s − 1` and leading coefficient `α c/B_p`,
`c = a_s s m_1^{s−1}(j − j_*) ≠ 0`; the Liouville bound for `α` separates `q k c α/B_p` from the
integers for `q k ≪ N^{1/10}`, and the Weyl bound `csmp3_poly_mean` gives
`|E_n e(k α(R_gj − R_gj_*)(n))| ≤ N^{-b/2^{s−1}} ≤ Q^{-6}` for `0 < |k| ≤ ⌈Q^9⌉` once
`ε ≤ 1/(600 s 2^s)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- The offset bound on `ε`. -/
def costsEpsOff (s : ℕ) : ℝ := 1 / (600 * (s : ℝ) * 2 ^ s)

theorem costsEpsOff_pos {s : ℕ} (hs : 1 ≤ s) : 0 < costsEpsOff s := by
  unfold costsEpsOff
  have : (0 : ℝ) < s := by exact_mod_cast hs
  positivity

/-- `|c| ≤ s C_a N^{1/1000} J` for the offset constant. -/
theorem costs_offC_le {sh : COstLShape} (pp : COstSPoly sh) (j : Fin sh.nS) {N Ca J : ℝ}
    (hN : 1 ≤ N) (ha : |(pp.cf sh.s : ℝ)| ≤ Ca) (hm1 : 1 ≤ pp.mm sh.g₀)
    (hmm : |(pp.mm sh.g₀ : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ)) (hj : ∀ j, (pp.jj j : ℝ) ≤ J) :
    |(costsOffC pp j : ℝ)| ≤ sh.s * Ca * N ^ (1 / 1000 : ℝ) * J := by
  unfold costsOffC
  push_cast
  rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have hm : (1 : ℝ) ≤ |(pp.mm sh.g₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hm1.trans (le_abs_self _)
  have hpow : |(pp.mm sh.g₀ : ℝ)| ^ (sh.s - 1) ≤ N ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ hm (Nat.sub_le _ _)).trans hmm
  have hdj : |((pp.jj j : ℤ) : ℝ) - ((pp.jj sh.jstar : ℤ) : ℝ)| ≤ J := by
    push_cast
    rw [abs_le]
    have h1 := hj j
    have h2 := hj sh.jstar
    have h3 : (0 : ℝ) ≤ pp.jj j := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ pp.jj sh.jstar := Nat.cast_nonneg _
    constructor <;> linarith
  have hCa : 0 ≤ Ca := (abs_nonneg _).trans ha
  calc |(pp.cf sh.s : ℝ)| * (sh.s : ℝ) * |(pp.mm sh.g₀ : ℝ)| ^ (sh.s - 1) *
        |((pp.jj j : ℤ) : ℝ) - ((pp.jj sh.jstar : ℤ) : ℝ)|
      ≤ Ca * sh.s * N ^ (1 / 1000 : ℝ) * J := by
        gcongr
    _ = _ := by ring

theorem costs_offC_ne {sh : COstLShape} (pp : COstSPoly sh) (hinj : Function.Injective pp.jj)
    {j : Fin sh.nS} (hj : j ≠ sh.jstar) : costsOffC pp j ≠ 0 := by
  unfold costsOffC
  have h1 : pp.cf sh.s ≠ 0 := pp.lead_ne
  have h2 : (sh.s : ℤ) ≠ 0 := by have := sh.s_pos; omega
  have h3 : pp.mm sh.g₀ ^ (sh.s - 1) ≠ 0 := pow_ne_zero _ (pp.mm_ne _)
  have h4 : (pp.jj j : ℤ) - pp.jj sh.jstar ≠ 0 := by
    intro h
    exact hj (hinj (by exact_mod_cast (sub_eq_zero.mp h)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

/-- Paper: c:ostrowski-sampling, the Weyl hypothesis of test 4 in Type I. -/
theorem costs_offset_weylI (hb : Bounded a A) {s : ℕ} (hs : 2 ≤ s) (Bp : ℕ) (hBp : Bp ≠ 0)
    {Ca J : ℝ} {ε : ℝ} (hε : 0 < ε) (hεo : ε ≤ costsEpsOff s) (hε1 : ε ≤ 1 / 100) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ {sh : COstLShape} (pp : COstSPoly sh),
      sh.s = s → pp.Bp = Bp → |(pp.cf sh.s : ℝ)| ≤ Ca → 1 ≤ pp.mm sh.g₀ →
      |(pp.mm sh.g₀ : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ) → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj → ∀ L : ℕ, N ^ (2 : ℝ) ≤ L → ∀ A₀ : ℤ,
      ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 → |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
        ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
          (alpha a * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ) := by
  set b : ℝ := 1 / (100 * s) with hbdef
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 100 := by
    rw [hbdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨N₁, hN₁, hW⟩ := costs_offset_weyl hs hb0 hb1
  have hexp : b * ((s - 1 - 1 : ℕ) : ℝ) + 9 * ε + 1 / 1000 < 1 / 2 := by
    have : b * ((s - 1 - 1 : ℕ) : ℝ) ≤ 1 / 100 := by
      have h1 : ((s - 1 - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : s - 1 - 1 ≤ s)
      calc b * ((s - 1 - 1 : ℕ) : ℝ) ≤ b * s := mul_le_mul_of_nonneg_left h1 hb0.le
        _ = 1 / 100 := by rw [hbdef]; field_simp
    linarith
  have ev := (csamp_ev_mul_le (4 * ((A : ℝ) + 1) * Bp * (s - 1).factorial * 2 * (s * |Ca| * |J|))
    hexp).and (eventually_ge_atTop (max N₁ 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ev
  refine ⟨max N₂ (max N₁ 1), le_trans (le_max_right _ _) (le_max_right _ _),
    fun N hN sh pp hss hpB ha hm1 hmm hj hinj L hL A₀ j hjs k hk hkQ => ?_⟩
  obtain ⟨hcond, hNN⟩ := hN₂ N (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hNN
  have hN0 : 0 < N := by linarith
  have hNW : N₁ ≤ N := le_trans (le_max_left _ _) hNN
  set Q := costlQ ε N with hQd
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hN1 hε.le
  have hQ9 : Q ^ (9 : ℝ) = N ^ (9 * ε) := by
    rw [hQd, costlQ, ← Real.rpow_mul hN0.le]; ring_nf
  -- the separation
  have hsep : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (s - 1).factorial * N ^ (b * ((s - 1 - 1 : ℕ) : ℝ)) →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (((q * k * costsOffC pp j : ℤ) : ℝ) * alpha a / pp.Bp) := by
    intro q hq hqX
    have hc : k * costsOffC pp j ≠ 0 := mul_ne_zero hk (costs_offC_ne pp hinj hjs)
    have hkle : |(k : ℝ)| ≤ 2 * N ^ (9 * ε) := by
      have h1 : ((|k| : ℤ) : ℝ) ≤ (⌈Q ^ (9 : ℝ)⌉₊ : ℝ) := by exact_mod_cast hkQ
      have h2 : (⌈Q ^ (9 : ℝ)⌉₊ : ℝ) ≤ Q ^ (9 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h3 : (1 : ℝ) ≤ N ^ (9 * ε) := Real.one_le_rpow hN1 (by positivity)
      rw [← hQ9] at h3 ⊢
      rw [Int.cast_abs] at h1
      linarith
    have hoff := costs_offC_le pp j hN1 ha hm1 hmm hj
    rw [hss] at hoff
    have hcX : 4 * ((A : ℝ) + 1) * pp.Bp * ((s - 1).factorial * N ^ (b * ((s - 1 - 1 : ℕ) : ℝ))) *
        |((k * costsOffC pp j : ℤ) : ℝ)| ≤ N ^ (1 / 2 : ℝ) := by
      refine le_trans ?_ hcond
      push_cast
      rw [abs_mul, hpB]
      have hJ0 : 0 ≤ |J| := abs_nonneg J
      have hN1000 : 0 ≤ N ^ (1 / 1000 : ℝ) := by positivity
      have hoff' : |(costsOffC pp j : ℝ)| ≤ (s : ℝ) * |Ca| * N ^ (1 / 1000 : ℝ) * |J| := by
        refine hoff.trans ?_
        have e1 : (s : ℝ) * Ca ≤ (s : ℝ) * |Ca| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
        have e2 : (s : ℝ) * Ca * N ^ (1 / 1000 : ℝ) ≤ (s : ℝ) * |Ca| * N ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right e1 hN1000
        have e3 : (0 : ℝ) ≤ (s : ℝ) * |Ca| * N ^ (1 / 1000 : ℝ) := by positivity
        calc (s : ℝ) * Ca * N ^ (1 / 1000 : ℝ) * J ≤ (s : ℝ) * Ca * N ^ (1 / 1000 : ℝ) * |J| := by
              have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans ha
              exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right e2 hJ0
      have hNb : 0 ≤ N ^ (b * ((s - 1 - 1 : ℕ) : ℝ)) := by positivity
      calc 4 * ((A : ℝ) + 1) * Bp * ((s - 1).factorial * N ^ (b * ((s - 1 - 1 : ℕ) : ℝ))) *
            (|(k : ℝ)| * |(costsOffC pp j : ℝ)|)
          ≤ 4 * ((A : ℝ) + 1) * Bp * ((s - 1).factorial * N ^ (b * ((s - 1 - 1 : ℕ) : ℝ))) *
            ((2 * N ^ (9 * ε)) * (s * |Ca| * N ^ (1 / 1000 : ℝ) * |J|)) := by
            gcongr
        _ = 4 * ((A : ℝ) + 1) * Bp * (s - 1).factorial * 2 * (s * |Ca| * |J|) *
            (N ^ (b * ((s - 1 - 1 : ℕ) : ℝ)) * N ^ (9 * ε) * N ^ (1 / 1000 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    have := costs_offsep_typeI hb hN1 (B := pp.Bp) pp.Bp_pos hc hcX q hq hqX
    rwa [show (q : ℤ) * (k * costsOffC pp j) = q * k * costsOffC pp j by ring] at this
  have hmean := hW N hNW pp hss j k hsep L hL A₀
  refine hmean.trans ?_
  -- `N^{-b/2^{s-1}} ≤ Q^{-6}`
  rw [hQd, costlQ, ← Real.rpow_mul hN0.le]
  refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
  have h2 : (2 : ℝ) ^ (s - 1) * 2 = 2 ^ s := by
    rw [← pow_succ]; congr 1; omega
  have hε6 : 6 * ε ≤ b / 2 ^ (s - 1) := by
    rw [le_div_iff₀ (by positivity)]
    have : ε * (600 * s * 2 ^ s) ≤ 1 := by
      have h := hεo
      unfold costsEpsOff at h
      rwa [le_div_iff₀ (by positivity)] at h
    rw [hbdef]
    rw [le_div_iff₀ (by positivity)]
    have e : 6 * ε * 2 ^ (s - 1) * (100 * (s : ℝ)) = (ε * (600 * s * 2 ^ s)) / 2 := by
      rw [← h2]; ring
    rw [e]; linarith
  linarith

end GelfondSarnak.PisotNumeration.COst
