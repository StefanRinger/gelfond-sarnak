import GelfondSarnak.LocalLaws.MixedLargeSCopy
import GelfondSarnak.LocalLaws.MixedLargeSDir
import GelfondSarnak.LocalLaws.MixedLargeSRoot
import GelfondSarnak.PisotNumeration.COstSTypeIIm

/-!
# Case Z, Type II: auxiliary facts and the offset test

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Z, Type II (`g = 2`, `m_i = B_m + n_i`).

* `mixedsII_ord_facts`, `mixedsII_D0_le`, `mixedsII_wmean_le_two`, `mixedsII_zetaK`: the
  ordinary parameters for `q_a ≤ N^{ε/2}`, `D_0 ≤ N^{2r}`, the weight mean at most two and the
  translation budget. These are copies (under new names) of `mixeds_ord_facts`,
  `mixeds_D0_le`, `mixeds_wmean_le_two`, `mixeds_zetaK` (file
  `LocalLaws/MixedLargeSBoxI.lean`).
* `mixedsII_offset`: the original-offset test of Type II, "For `j ≠ j_*` in `S_z` the required
  mass on an arc `I` of the original offset is `O(|I| + Q^{-3})`": the Weyl means of the
  offsets are `≤ Q^{-6}` from the row independence at one sample point with `K = mixedK r s`.
  Copy of `PisotNumeration.COst.costs_bII_facts` and `PisotNumeration.COst.costs_offsetII` (file
  `PisotNumeration/COstSOffII.lean`) with `costsK s` replaced by `mixedK r s`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Filter

/-! ## The ordinary parameters (copies from `MixedLargeSBoxI`) -/

/-- Paper: `cllt:mixed-translation`, case Z, "ordinary windows": for `q ≤ N^{ε/2}`,
`0 < ε ≤ 1`, `N > 1`: `W_a ≥ 1`, `Q_a ≥ 2`, `N ≤ Q_a^{H_a}`, `H_a ≤ M_a`,
`N^{L_*} ≤ Q_a^{M_a}` and `Q_a^{H_a} ≤ N^2`. Copy of `mixeds_ord_facts` (`MixedLargeSBoxI.lean`). -/
theorem mixedsII_ord_facts {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 1 < N) (hqN : (q : ℝ) ≤ N ^ (ε / 2)) {Lstar : ℝ} (hL : 1 ≤ Lstar) :
    1 ≤ mixedsOW q ε N ∧ 2 ≤ mixedsOQ q ε N ∧
      N ≤ (mixedsOQ q ε N : ℝ) ^ mixedsOH q ε N ∧
      mixedsOH q ε N ≤ mixedsOM q Lstar ε N ∧
      N ^ Lstar ≤ (mixedsOQ q ε N : ℝ) ^ mixedsOM q Lstar ε N ∧
      (mixedsOQ q ε N : ℝ) ^ mixedsOH q ε N ≤ N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < costlQ ε N := by unfold costlQ; exact Real.one_lt_rpow hN hε
  have hqQ : (q : ℝ) ≤ costlQ ε N := by
    unfold costlQ
    exact hqN.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith))
  obtain ⟨hQa2, hQaQ, -⟩ := mixeds_oq_facts hq hQ1 hqQ
  have hW : 1 ≤ mixedsOW q ε N := by
    by_contra h
    have h0 : mixedsOW q ε N = 0 := by omega
    have : mixedsOQ q ε N = 1 := by unfold mixedsOQ; rw [h0, pow_zero]
    omega
  have hQa1 : (1 : ℝ) < mixedsOQ q ε N := by exact_mod_cast (show 1 < mixedsOQ q ε N by omega)
  have hlog : 0 ≤ Real.logb (mixedsOQ q ε N) N := Real.logb_nonneg hQa1 hN.le
  obtain ⟨hH1, hH2, -⟩ := mixeds_oh_facts hQa2 hN.le (c := 1) zero_le_one
  obtain ⟨hM1, -, -⟩ := mixeds_oh_facts hQa2 hN.le (c := Lstar) (by linarith)
  rw [one_mul, Real.rpow_one] at hH1 hH2
  refine ⟨hW, hQa2, hH1, ?_, hM1, ?_⟩
  · unfold mixedsOH mixedsOM
    exact Nat.ceil_mono (by nlinarith)
  · have hQN : (mixedsOQ q ε N : ℝ) ≤ N := by
      refine hQaQ.trans ?_
      unfold costlQ
      calc N ^ ε ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN.le hε1
        _ = N := Real.rpow_one N
    calc (mixedsOQ q ε N : ℝ) ^ mixedsOH q ε N ≤ (mixedsOQ q ε N : ℝ) * N := hH2
      _ ≤ N * N := mul_le_mul_of_nonneg_right hQN hN0.le
      _ = N ^ 2 := by ring

/-- `D_0 ≤ N^{2r}`. Copy of `mixeds_D0_le` (`MixedLargeSBoxI.lean`). -/
theorem mixedsII_D0_le {r : ℕ} {q : Fin r → ℕ} (hq : ∀ a, 2 ≤ q a) {ε N : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hN : 1 < N) (hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2)) :
    (mixedsD0 q ε N : ℝ) ≤ N ^ (2 * r) := by
  unfold mixedsD0
  push_cast
  calc ∏ a, (mixedsOQ (q a) ε N : ℝ) ^ mixedsOH (q a) ε N ≤ ∏ _a : Fin r, N ^ 2 := by
        gcongr with a
        exact (mixedsII_ord_facts (hq a) hε hε1 hN (hqN a) le_rfl).2.2.2.2.2
    _ = N ^ (2 * r) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- The weight mean at a point of row independence is at most two. Copy of
`mixeds_wmean_le_two` (`MixedLargeSBoxI.lean`). -/
theorem mixedsII_wmean_le_two (r s : ℕ) (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ)
      (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g 1 s lset α mm N (mixedK r s) y →
      ∀ D₀ : ℕ, 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
      ∀ U : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U →
        cupRealMean U (fun u => mixedsW g s lset 1 N D₀ α mm y u) ≤ 2 := by
  obtain ⟨N₀, hN₀⟩ := mixeds_mean r s hs
  refine ⟨max N₀ 1, fun N hN g hg lset α mm y hind D₀ hD1 hD U hU => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := le_of_max_le_right hN
  have h := hN₀ N (le_of_max_le_left hN) g hg lset α mm y hind D₀ hD1 hD U hU 1 (Or.inl rfl) 0
    (fun i => by simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity)
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    eR_eq_e, GelfondSarnak.e_zero, mul_one, ite_true] at h
  rw [csamp_intervalMean_one, csamp_cupMean_ofReal, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have hK : (0 : ℝ) ≤ 20 * (mixedK r s : ℝ) := by positivity
  have h1 : N ^ (-(20 * (mixedK r s : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have := (abs_le.mp h).2
  linarith

/-- The constant `K + 2r` of the translation budget. Copy of `mixeds_zetaK`
(`MixedLargeSBoxI.lean`). -/
theorem mixedsII_zetaK {r s : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ mixedsZeta1 r s) :
    ζ * ((mixedK r s + 2 * r : ℕ) : ℝ) ^ 11 ≤ csmp3Tau s := by
  have hK1 : 1 ≤ mixedK r s := (mixeds_K_facts r s).2.1
  have hK2 : 2 * r ≤ mixedK r s := by
    unfold mixedK
    have : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have h6 : s + r + 1 ≤ (s + r + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    nlinarith
  have hK11 : 2 ^ 11 ≤ mixedK r s := by
    unfold mixedK
    have : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ (s + r + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hKr : ((mixedK r s : ℝ) : ℝ) ^ 12 * ζ ≤ csmp3Tau s := by
    unfold mixedsZeta1 at hζ1
    have hKp : (0 : ℝ) < (mixedK r s : ℝ) ^ 12 := by
      have : (1 : ℝ) ≤ mixedK r s := by exact_mod_cast hK1
      positivity
    rw [le_div_iff₀ hKp] at hζ1
    linarith
  have hb : ((mixedK r s + 2 * r : ℕ) : ℝ) ^ 11 ≤ (mixedK r s : ℝ) ^ 12 := by
    have h1 : ((mixedK r s + 2 * r : ℕ) : ℝ) ≤ 2 * (mixedK r s : ℝ) := by
      have : mixedK r s + 2 * r ≤ 2 * mixedK r s := by omega
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ 11 ≤ (mixedK r s : ℝ) := by exact_mod_cast hK11
    calc ((mixedK r s + 2 * r : ℕ) : ℝ) ^ 11 ≤ (2 * (mixedK r s : ℝ)) ^ 11 :=
          pow_le_pow_left₀ (by positivity) h1 11
      _ = 2 ^ 11 * (mixedK r s : ℝ) ^ 11 := by ring
      _ ≤ (mixedK r s : ℝ) * (mixedK r s : ℝ) ^ 11 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (mixedK r s : ℝ) ^ 12 := by ring
  nlinarith

/-! ## The offset test of Type II -/

/-- The Weyl exponent of Type II for `K = mixedK r s` (copy of `PisotNumeration.COst.costsBII`). -/
def mixedsIIB (r s : ℕ) : ℝ := 1 / (16 * (mixedK r s : ℝ) ^ 2 * s)

theorem mixedsII_two_le_K (r s : ℕ) : (2 : ℝ) ≤ mixedK r s := by
  have : 2 ≤ mixedK r s := by
    unfold mixedK
    have h1 : 1 ≤ (s + r + 1) ^ 6 * 4 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ≤ 10 ^ 8 * 1 := by norm_num
      _ ≤ 10 ^ 8 * ((s + r + 1) ^ 6 * 4 ^ s) := Nat.mul_le_mul_left _ h1
      _ = 10 ^ 8 * (s + r + 1) ^ 6 * 4 ^ s := by ring
  exact_mod_cast this

/-- The exponent facts of the Type II offsets (copy of `PisotNumeration.COst.costs_bII_facts` with
`K = mixedK r s`). -/
theorem mixedsII_bII_facts (r : ℕ) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (hεE : ε ≤ costsEpsOff s) :
    0 < mixedsIIB r s ∧ mixedsIIB r s ≤ 1 / 100 ∧
      (2 * (mixedK r s : ℝ) ^ 4 + 2) * mixedsIIB r s * ((s - 1 - 1 : ℕ) : ℝ) ≤
        (mixedK r s : ℝ) ^ 2 / 4 ∧
      6 * ε ≤ (2 * (mixedK r s : ℝ) ^ 4 + 2) * (mixedsIIB r s / 2 ^ (s - 1)) ∧
      2 * (2 * (mixedK r s : ℝ) ^ 4 + 2) ≤ (mixedK r s : ℝ) ^ 11 ∧
      (mixedK r s : ℝ) ^ 2 / 4 + 1 < (mixedK r s : ℝ) ^ 2 := by
  have hK := mixedsII_two_le_K r s
  set K : ℝ := (mixedK r s : ℝ) with hKdef
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hK2 : 4 ≤ K ^ 2 := by nlinarith
  have hK4 : 16 ≤ K ^ 4 := by nlinarith
  have hb0 : 0 < mixedsIIB r s := by unfold mixedsIIB; positivity
  refine ⟨hb0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mixedsIIB
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · have hs' : ((s - 1 - 1 : ℕ) : ℝ) ≤ s := by
      have : s - 1 - 1 ≤ s := by omega
      exact_mod_cast this
    unfold mixedsIIB
    rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 * K ^ 4 + 2) * ((s - 1 - 1 : ℕ) : ℝ) ≤ (4 * K ^ 4) * s := by
      have h0 : (0 : ℝ) ≤ ((s - 1 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hKs : 0 ≤ K ^ 2 * s := by positivity
    nlinarith
  · have hp : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hX : 1 / (8 * (s : ℝ) * 2 ^ (s - 1)) ≤
        (2 * K ^ 4 + 2) * (mixedsIIB r s / 2 ^ (s - 1)) := by
      unfold mixedsIIB
      rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hK42 : 16 * K ^ 2 ≤ (2 * K ^ 4 + 2) * 8 := by nlinarith
      have hs0 : 0 ≤ (s : ℝ) * 2 ^ (s - 1) := by positivity
      nlinarith
    have hY : 6 * ε ≤ 1 / (8 * (s : ℝ) * 2 ^ (s - 1)) := by
      unfold costsEpsOff at hεE
      rw [hp, le_div_iff₀ (by positivity)] at hεE
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ ε * s * 2 ^ (s - 1) := by positivity
      nlinarith
    linarith
  · have h7 : 128 ≤ K ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK 7; norm_num at this; linarith
    have : K ^ 11 = K ^ 4 * K ^ 7 := by ring
    nlinarith
  · nlinarith

variable {a : ℕ → ℕ}

open Classical in
/-- Paper: `cllt:mixed-tests`, case Z, Type II, the original-offset test: the Weyl means of the
offsets from the row independence at one point (`K = mixedK r s`). Copy of
`PisotNumeration.COst.costs_offsetII`. -/
theorem mixedsII_offset (r : ℕ) {s : ℕ} (hs : 2 ≤ s) (Bp : ℕ) (hBp : 0 < Bp) {Ca J : ℝ}
    (_hJ : 1 ≤ J) {ε : ℝ} (hε : 0 < ε) (hεE : ε ≤ costsEpsOff s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ {sh : COstLShape} (pp : COstSPoly sh), sh.s = s →
      pp.Bp = Bp → |(pp.cf sh.s : ℝ)| ≤ Ca → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj → ∀ (mm : Fin 2 → ℤ), mm 1 = pp.mm sh.g₀ → ∀ y₀ : ℝ,
      CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha a) mm N (mixedK r s) y₀ →
      ∀ L : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 → |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
        ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
          (alpha a * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ) := by
  obtain ⟨hb0, hb1, hbq, hbε, hb11, hbK⟩ := mixedsII_bII_facts r hs hε hεE
  set K : ℝ := (mixedK r s : ℝ) with hKdef
  set b := mixedsIIB r s with hbdef
  have hK := mixedsII_two_le_K r s
  have hε1 : ε ≤ 1 / 100 := by
    have : costsEpsOff s ≤ 1 / 100 := by
      unfold costsEpsOff
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
      have : (2 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    linarith
  obtain ⟨N₁, hN₁, hW⟩ := costs_offset_weyl (a := a) hs hb0 hb1
  set Cq : ℝ := ((s - 1).factorial : ℝ) * 2 * |Ca| * s * J with hCq
  have ev := (eventually_ge_atTop (max N₁ (max (Bp : ℝ) 1))).and
    (csamp_ev_mul_le Cq (p := K ^ 2 / 4 + 1) (q := K ^ 2) hbK)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh pp hsh hpB hCa hj hjinj mm hmm y₀ hind L hL A₀ j hjs k hk hkQ => ?_⟩
  obtain ⟨hNmax, hNq⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNmax
  have hNB : (Bp : ℝ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNmax
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNmax
  have hN0 : 0 < N := by linarith
  set N' : ℝ := N ^ (2 * K ^ 4 + 2) with hN'
  have hNN' : N ≤ N' := by
    rw [hN']
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (2 * K ^ 4 + 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hN'p : ∀ x : ℝ, N' ^ x = N ^ ((2 * K ^ 4 + 2) * x) := fun x => by
    rw [hN', ← Real.rpow_mul hN0.le]
  -- the Weyl hypothesis at the scale `N'`
  have hsep : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (s - 1).factorial * N' ^ (b * ((s - 1 - 1 : ℕ) : ℝ)) →
      N' ^ (-(1 / 2 : ℝ)) ≤ circleNorm (((q * k * costsOffC pp j : ℤ) : ℝ) * alpha a / pp.Bp) := by
    intro q hq hqN
    set c : ℤ := q * k * (pp.cf sh.s * sh.s * ((pp.jj j : ℤ) - pp.jj sh.jstar)) with hc
    have hΔ : (pp.jj j : ℤ) - pp.jj sh.jstar ≠ 0 := by
      intro h
      have : pp.jj j = pp.jj sh.jstar := by omega
      exact hjs (hjinj this)
    have hc0 : c ≠ 0 := by
      rw [hc]
      refine mul_ne_zero (mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)) hk)
        (mul_ne_zero (mul_ne_zero pp.lead_ne ?_) hΔ)
      have : 1 ≤ sh.s := sh.s_pos
      exact_mod_cast (show sh.s ≠ 0 by omega)
    -- size of `c`
    have hqb : (q : ℝ) ≤ (s - 1).factorial * N ^ (K ^ 2 / 4) := by
      refine hqN.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [hN'p]
      exact Real.rpow_le_rpow_of_exponent_le hN1
        ((le_of_eq (mul_assoc _ _ _).symm).trans hbq)
    have hkb : |(k : ℝ)| ≤ 2 * N := by
      have h1 : ((|k| : ℤ) : ℝ) ≤ (⌈costlQ ε N ^ (9 : ℝ)⌉₊ : ℝ) := by exact_mod_cast hkQ
      rw [Int.cast_abs] at h1
      have hQ9 : costlQ ε N ^ (9 : ℝ) ≤ N := by
        unfold costlQ; rw [← Real.rpow_mul hN0.le]
        calc N ^ (ε * 9) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = N := Real.rpow_one N
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ costlQ ε N ^ (9 : ℝ) by
        unfold costlQ; positivity)
      linarith
    have hΔb : |(((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ) : ℝ)| ≤ J := by
      push_cast
      rw [abs_le]
      have h1 := hj j
      have h2 := hj sh.jstar
      have h3 : (0 : ℝ) ≤ pp.jj j := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ pp.jj sh.jstar := Nat.cast_nonneg _
      constructor <;> linarith
    have hcN : |(c : ℝ)| ≤ N ^ (K ^ 2) := by
      have e1 : |(c : ℝ)| = (q : ℝ) * |(k : ℝ)| * (|(pp.cf sh.s : ℝ)| * s *
          |(((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ) : ℝ)|) := by
        rw [hc]; push_cast
        rw [abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast, hsh, Nat.abs_cast]
      rw [e1]
      have hCa0 : 0 ≤ |(pp.cf sh.s : ℝ)| := abs_nonneg _
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      have h3 : |(pp.cf sh.s : ℝ)| * s * |(((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ) : ℝ)| ≤
          |Ca| * s * J :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hCa.trans (le_abs_self _)) hs0) hΔb
          (abs_nonneg _) (by positivity)
      have h4 : (q : ℝ) * |(k : ℝ)| ≤ (s - 1).factorial * N ^ (K ^ 2 / 4) * (2 * N) :=
        mul_le_mul hqb hkb (abs_nonneg _) (by positivity)
      have h5 : N ^ (K ^ 2 / 4) * N = N ^ (K ^ 2 / 4 + 1) := by
        rw [Real.rpow_add hN0, Real.rpow_one]
      calc (q : ℝ) * |(k : ℝ)| * (|(pp.cf sh.s : ℝ)| * s *
            |(((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ) : ℝ)|)
          ≤ (s - 1).factorial * N ^ (K ^ 2 / 4) * (2 * N) * (|Ca| * s * J) :=
            mul_le_mul h4 h3 (by positivity) (by positivity)
        _ = Cq * N ^ (K ^ 2 / 4 + 1) := by rw [hCq, ← h5]; ring
        _ ≤ N ^ (K ^ 2) := hNq
    have hB0 : Bp ≠ 0 := by omega
    have h := costs_offsep_typeII (a := a) hs mm y₀ hind c hc0 hcN hB0
    have hid : ((c * mm 1 ^ (s - 1) : ℤ) : ℝ) = ((q * k * costsOffC pp j : ℤ) : ℝ) := by
      rw [hmm, hc]; unfold costsOffC; rw [hsh]; push_cast; ring
    rw [hid, ← hpB] at h
    refine le_trans ?_ h
    -- `N'^{-1/2} ≤ N^{-K^4} / B_p`
    rw [hN'p, hpB, le_div_iff₀ (by exact_mod_cast hBp)]
    have e1 : N ^ ((2 * K ^ 4 + 2) * -(1 / 2 : ℝ)) * N = N ^ (-K ^ 4) := by
      rw [← Real.rpow_add_one hN0.ne']; ring_nf
    have e2 : N ^ ((2 * K ^ 4 + 2) * -(1 / 2 : ℝ)) * Bp ≤
        N ^ ((2 * K ^ 4 + 2) * -(1 / 2 : ℝ)) * N :=
      mul_le_mul_of_nonneg_left hNB (by positivity)
    rw [e1] at e2
    exact e2
  have hLN' : N' ^ (2 : ℝ) ≤ L := by
    rw [hN'p]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_) hL
    linarith
  have hmean := hW N' (hNN₁.trans hNN') pp hsh j k hsep L hLN' A₀
  refine hmean.trans ?_
  -- `N'^{-b/2^{s-1}} ≤ Q^{-6}`
  have hQ6 : costlQ ε N ^ (-6 : ℝ) = N ^ (-(6 * ε)) := by
    unfold costlQ; rw [← Real.rpow_mul hN0.le]; ring_nf
  rw [hQ6, hN'p]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

end GelfondSarnak.LocalLaws
