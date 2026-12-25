import GelfondSarnak.LocalLaws.MixedLargeSIIOff

/-!
# Case Z, Type II: the per-pair box

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Z, Type II (`g = 2`, `m_i = B_m + n_i`, `n ∈ [M]²`, `N = Y^ζ`, `0 < ζ ≤ ζ_1`,
`K = mixedK r s`): outside `2 M² N^{-κ/4}` pairs (row independence `N^{-10K}` and the root tests
`cllt:jointroot` at all upper labels of the frame, "In Type II fix `m_1` and vary `m_2`"), on
every interval `[A₀, A₀+L)` with `N^{K^{11}} ≤ L ≤ Y`: the exceptional set of `cllt:jointtrans`,
the weighted translation with step `B_p D_0 u` and all tests of case Z for the same measure of
mass at most two.

Modelled on `PisotNumeration.COst.costs_typeII_box` (file `PisotNumeration/COstSBoxII.lean`) and on
`mixeds_typeI_box` (file `LocalLaws/MixedLargeSBoxI.lean`).

* `mixedsII_frameOK`: the frame of case Z satisfies the hypotheses of `c:upper-tree` with the
  constants `mixedsCS`;
* `mixedsWII`: the Type II weight at the progression `D_0 u`;
* `mixedsII_box`: the per-pair statement.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Filter

/-- Paper: Table `cllt:upper-parameter-table`: the frame `mixedsFr` satisfies the hypotheses of
`c:upper-tree` with the constants `mixedsCS` (band constant of `costl_band 1`, at least one), for
`q_a ≤ N^{ε/2}`, `0 < ε ≤ 1`, `N > 1`. -/
theorem mixedsII_frameOK (r s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ)
    (jstar : Fin nS) (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a) {ε N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 1 < N) (hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2))
    (hne : 0 < costlUpperCount (mixedsShF s hs ng hng nS jstar r) ε) :
    MixedFrameOK (mixedsFr s hs ng hng nS jstar r q ε N hne) N (costlQ ε N) ε
      (mixedsCS r s hs q).C₀ (mixedsCS r s hs q).CA (mixedsCS r s hs q).cgrid
      (mixedsCS r s hs q).Lb := by
  have hL3 : 3 ≤ (mixedsShF s hs ng hng nS jstar r).Lstar := mixedsLstar_ge r s
  have hng2 : (mixedsShF s hs ng hng nS jstar r).ng ≤ 2 := by
    show ng ≤ 2
    rcases hng with h | h <;> omega
  obtain ⟨-, hband⟩ := Classical.choose_spec (costl_band 1)
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < costlQ ε N := by unfold costlQ; exact Real.one_lt_rpow hN hε
  set Lstar := (mixedsShF s hs ng hng nS jstar r).Lstar with hLs
  have hLs0 : (0 : ℝ) ≤ Lstar := by linarith
  -- the heights of the Zeckendorf labels (as in `mixeds_frameOK`)
  have hM : (costlM Lstar ε : ℝ) ≤ Lstar / ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hZht : ∀ k : Fin (costlUpperCount (mixedsShF s hs ng hng nS jstar r) ε),
      ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤ (r + 1) * (Lstar + 1) := by
    intro k
    have hk : (k : ℕ) < costlM Lstar ε - costlH ε := k.2
    have hle : costlH ε + 1 + (k : ℕ) ≤ costlM Lstar ε := by omega
    have : ((costlH ε + 1 + k : ℕ) : ℝ) ≤ Lstar / ε + 1 := (Nat.cast_le.mpr hle).trans hM
    calc ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤ ε * (Lstar / ε + 1) :=
          mul_le_mul_of_nonneg_left this hε.le
      _ = Lstar + ε := by field_simp
      _ ≤ 1 * (Lstar + 1) := by linarith
      _ ≤ (r + 1) * (Lstar + 1) := by
          gcongr; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
  exact mixeds_frameOK (mixedsShF s hs ng hng nS jstar r) hng2 r q hq hε hε1 hN hqN hL3
    (fun Lb _ => mixeds_band_mono (hband mixedZeckA mixedZeckA_bounded _ ε N _ hε hQ1 hN.le hZht)
      hN0.le (by linarith) (le_max_left _ _) le_rfl) mixedsCA_ge

/-- The number of labels of the frame is at most `⌈4 L_b/ε + 40⌉`. -/
theorem mixedsII_card_le (r s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ)
    (jstar : Fin nS) (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a) {ε N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 1 < N) (hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2))
    (hne : 0 < costlUpperCount (mixedsShF s hs ng hng nS jstar r) ε) :
    Fintype.card (mixedsFr s hs ng hng nS jstar r q ε N hne).L ≤
      ⌈4 * ((r + 1) * (mixedsLstar r s + 1)) / ε + 40⌉₊ := by
  have h := (mixedsII_frameOK r s hs ng hng nS jstar q hq hε hε1 hN hqN hne).card
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

/-- The Type II weight `𝒲(y, u)` at the progression `D_0 u` (rows `α m_i^l y^v`, `l ≤ s`,
`A_r = 100(s+5)`). -/
def mixedsWII (s : ℕ) (N : ℝ) (D₀ : ℕ) (mm : Fin 2 → ℤ) : ℤ → ℤ → ℝ := fun y u =>
  mixedsW 2 s (Finset.Icc 1 s) 1 N D₀ (costsAlpha mixedZeckA) mm (y : ℝ) u

theorem mixedsWII_nonneg {s : ℕ} {N : ℝ} (hN : 0 < N) (D₀ : ℕ) (mm : Fin 2 → ℤ) (y u : ℤ) :
    0 ≤ mixedsWII s N D₀ mm y u :=
  mixedsW_nonneg one_pos hN D₀ _ _ _ u

/-- The small upper coordinates: every label of the frame has `|k · v_b| ≤ 2N^{1/10}/N` for
`|k| ≤ N^υ`, `υ ≤ 1/10`. -/
theorem mixedsII_v_small (r s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ)
    (jstar : Fin nS) (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a) {ε N υ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 1 < N) (hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2)) (hυ : υ ≤ 1 / 10)
    (hne : 0 < costlUpperCount (mixedsShF s hs ng hng nS jstar r) ε)
    (b : (mixedsFr s hs ng hng nS jstar r q ε N hne).L) (k : Fin 2 → ℤ)
    (hk : ∀ m, |(k m : ℝ)| ≤ N ^ υ) :
    |cupRow k ((mixedsFr s hs ng hng nS jstar r q ε N hne).v b)| ≤ 2 * N ^ (1 / 10 : ℝ) / N := by
  have hN1 : 1 ≤ N := hN.le
  have hQ1 : 1 < costlQ ε N := by unfold costlQ; exact Real.one_lt_rpow hN hε
  rcases b with b | b
  · exact costs_bdot_small mixedZeckA_bounded hε hN1 hQ1
      (by omega : costlH ε < costlH ε + 1 + (b.2 : ℕ)) hυ k hk
  · have hf := mixedsII_ord_facts (hq b.2.1) hε hε1 hN (hqN b.2.1)
      (Lstar := mixedsLstar r s) (by have := mixedsLstar_ge r s; linarith)
    have hQ1' : (1 : ℝ) ≤ (mixedsOQ (q b.2.1) ε N : ℝ) := by
      exact_mod_cast (show 1 ≤ mixedsOQ (q b.2.1) ε N by omega)
    refine mixeds_ordV_small hN1 hυ ?_ k hk
    exact hf.2.2.1.trans (pow_le_pow_right₀ hQ1' (by unfold mixedsOU; omega))

set_option maxHeartbeats 1600000 in
open Classical in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Z, Type II box: outside a
power-small proportion of the multiplier pairs, weighted translation with step `B_p D_0 u` and
all tests of case Z on one measure of mass at most two. -/
theorem mixedsII_box (r s : ℕ) (hs : 1 ≤ s) (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a)
    (Bp : ℕ) (hBp : 0 < Bp) (cf : ℕ → ℤ) (hcf : cf s ≠ 0) {Ca J : ℝ} (hJ : 1 ≤ J)
    (hCa : ∀ l ≤ s, |(cf l : ℝ)| ≤ Ca) :
    ∀ ε : ℝ, 0 < ε → ε ≤ costsEps0 s → ∀ ζ : ℝ, 0 < ζ → ζ ≤ mixedsZeta1 r s →
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ (nS : ℕ) (zc : Finset (Fin nS)) (jstar : Fin nS), (s = 1 → ∀ j ∈ zc, j = jstar) →
    ∀ (M : ℕ) (Bm : ℤ), (Y ^ ζ) ^ ((mixedK r s : ℝ) ^ 11) ≤ M →
    ∃ good : Finset (ℕ × ℕ), good ⊆ Finset.range M ×ˢ Finset.range M ∧
      (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
        2 * (M : ℝ) ^ 2 * (Y ^ ζ) ^ (-(costsKappa s / 4)) ∧
    ∀ n ∈ good, ∀ pp : COstSPoly (mixedsShF s hs 2 (Or.inr rfl) nS jstar r), pp.cf = cf →
      pp.Bp = Bp → (∀ j, (pp.jj j : ℝ) ≤ J) → Function.Injective pp.jj →
      (∀ i : Fin 2, pp.mm i = csmp2Mult Bm n i) →
    ∀ (A₀ : ℤ) (L : ℕ), (Y ^ ζ) ^ ((mixedK r s : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
    ∃ bad : Finset ℤ,
      (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * (Y ^ ζ) ^ (-(10 * (mixedK r s : ℝ))) ∧
      (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                csampLocalMean ⌊Y ^ (2 * csmp3Tau s)⌋₊ ⌊(Y ^ ζ) ^ 2⌋₊ (costlT ε (Y ^ ζ))
                  (pp.Bp * mixedsD0 q ε (Y ^ ζ))
                  (mixedsWII s (Y ^ ζ) (mixedsD0 q ε (Y ^ ζ)) (csmp2Mult Bm n) (A₀ + n')) F
                  (A₀ + n')‖ ≤
            C * (Y ^ ζ) ^ (-2 : ℝ)) ∧
      ∃ (hY : 0 ≤ Y)
        (hw : ∀ y u, 0 ≤ mixedsWII s (Y ^ ζ) (mixedsD0 q ε (Y ^ ζ)) (csmp2Mult Bm n) y u),
        ∀ hne, MixedLocalHypZ (mixedsSh s hs 2 (Or.inr rfl) nS zc jstar r q)
          (mixedsFr s hs 2 (Or.inr rfl) nS jstar r q ε (Y ^ ζ) hne) ε (Y ^ ζ)
          (mixedsData mixedZeckA (mixedsPPost zc q pp) (csmp3Jg A₀ L bad)
            ⌊Y ^ (2 * csmp3Tau s)⌋₊ Y hY
            (mixedsWII s (Y ^ ζ) (mixedsD0 q ε (Y ^ ζ)) (csmp2Mult Bm n)) hw
            (mixedsD0 q ε (Y ^ ζ)) (mixedsD0_pos hq ε (Y ^ ζ))) := by
  intro ε hε hεle ζ hζ hζle
  have hε1 : ε ≤ 1 / 100000 := hεle.trans (min_le_left _ _)
  have hεoff : ε ≤ costsEpsOff s := hεle.trans (min_le_right _ _)
  have hε1' : ε ≤ 1 := by linarith
  have hK1 : 1 ≤ mixedK r s := (mixeds_K_facts r s).2.1
  have hK1r : (1 : ℝ) ≤ mixedK r s := by exact_mod_cast hK1
  have hκ := costsKappa_pos hs
  have hκ1 := costsKappa_le hs
  set υ₀ : ℝ := min (1 / 10) (costsKappa s / 8) with hυ₀
  set nL : ℕ := ⌈4 * ((r + 1) * (mixedsLstar r s + 1)) / ε + 40⌉₊ with hnL
  obtain ⟨C, N₀tr, hC, htr⟩ := mixeds_typeII_translation r s hs (Ct := 1) zero_le_one
  obtain ⟨N₀rt, hrt⟩ := mixeds_root_typeII (a := mixedZeckA) mixedZeckA_bounded hs hcf
    (Bp := Bp) hBp.ne' nL
  obtain ⟨N₀dir, hdir⟩ := mixeds_dir_test mixedZeckA_bounded r s hs ε hε hε1
  obtain ⟨N₀wm, hwm⟩ := mixedsII_wmean_le_two r s hs
  obtain ⟨N₀off, hoff⟩ : ∃ N₀ : ℝ, 2 ≤ s → ∀ N : ℝ, N₀ ≤ N → ∀ {sh : COstLShape}
      (pp : COstSPoly sh), sh.s = s →
      pp.Bp = Bp → |(pp.cf sh.s : ℝ)| ≤ Ca → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj → ∀ (mm : Fin 2 → ℤ), mm 1 = pp.mm sh.g₀ → ∀ y₀ : ℝ,
      CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha mixedZeckA) mm N (mixedK r s) y₀ →
      ∀ L : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 → |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
        ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
          (alpha mixedZeckA * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ) := by
    rcases Nat.lt_or_ge s 2 with h | h
    · exact ⟨1, fun h' => absurd h' (by omega)⟩
    · obtain ⟨N₀, hW⟩ := mixedsII_offset (a := mixedZeckA) r h Bp hBp (Ca := Ca) hJ hε hεoff
      exact ⟨N₀, fun _ => hW⟩
  have ev := (csamp_ev_mul_le 2 (p := 1 / 10) (q := 1) (by norm_num)).and <|
    (csamp_ev_mul_le (((s : ℝ) + 1) ^ 4 * |Ca| * 48 ^ s * J ^ s) (p := -19) (q := -4)
      (by norm_num)).and <|
    (csamp_ev_mul_le ((s : ℝ) * |Ca|) (p := 0) (q := 1 / 100) (by norm_num)).and <|
    (csamp_ev_mul_le 4 (p := 0) (q := ε) hε).and <|
    (csamp_ev_mul_le (Bp : ℝ) (p := 0) (q := 2) (by norm_num)).and <|
    (csamp_ev_mul_le (∑ a, (q a : ℝ)) (p := 0) (q := ε / 2) (by positivity)).and
      (eventually_ge_atTop (max (max (max N₀tr N₀dir) (max N₀wm N₀off)) (max N₀rt 2)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ev
  obtain ⟨Y₀, hY₀1, hY₀⟩ := csmp3_chain_scale hζ (csmp3Tau_pos s) (csmp3Tau_le hs)
    (K := mixedK r s + 2 * r) (by omega) (mixedsII_zetaK hζ hζle) one_pos N₁ 0
  refine ⟨C, Y₀, hC, hY₀1, fun Y hY nS zc jstar hzc1 M Bm hM => ?_⟩
  obtain ⟨hNN₁, hN1, -, hKU', -, h2N3, hrest⟩ := hY₀ Y hY
  set N : ℝ := Y ^ ζ with hNdef
  set U : ℕ := ⌊Y ^ (2 * csmp3Tau s)⌋₊ with hUdef
  obtain ⟨eT, eA, eD, eQ, eB, eq, hNbig⟩ := hN₁ N hNN₁
  have hN0 : 0 < N := by linarith
  have hY0 : 0 ≤ Y := by
    have : (0 : ℝ) < Y ^ ζ := hN0
    by_contra h; push Not at h
    have h1 : (1 : ℝ) ≤ Y₀ := hY₀1
    linarith
  have hge : ∀ x : ℝ, x ≤ max (max (max N₀tr N₀dir) (max N₀wm N₀off)) (max N₀rt 2) → x ≤ N :=
    fun x hx => hx.trans hNbig
  have hN2 : 2 ≤ N := hge _ (by simp)
  have hN1' : 1 < N := by linarith
  rw [Real.rpow_zero, mul_one] at eQ eB eD eq
  rw [Real.rpow_one] at eT
  obtain ⟨hT1, hTN⟩ := costs_T_le hε hε1 hN1 eT
  have hBpN : (Bp : ℝ) ≤ N ^ 2 := by rw [Real.rpow_two] at eB; exact eB
  have hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2) := fun a =>
    le_trans (Finset.single_le_sum (fun b _ => Nat.cast_nonneg (q b)) (Finset.mem_univ a)) eq
  set D₀ := mixedsD0 q ε N with hD₀def
  have hD₀1 : 1 ≤ D₀ := mixedsD0_pos hq ε N
  have hD₀N : (D₀ : ℝ) ≤ N ^ (2 * r) := mixedsII_D0_le hq hε hε1' hN1' hqN
  have hD₀N' : (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact hD₀N.trans (pow_le_pow_right₀ hN1 (by omega))
  have hKK : ((mixedK r s : ℝ)) ^ 11 ≤ ((mixedK r s + 2 * r : ℕ) : ℝ) ^ 11 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show mixedK r s ≤ mixedK r s + 2 * r
      by omega)) 11
  have hKU : N ^ ((mixedK r s : ℝ) ^ 11) ≤ U :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hN1 hKK) hKU'
  obtain ⟨htrans', -⟩ := hrest Bp (costlT ε N) hBpN hTN
  have htrans : N ^ (mixedK r s : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * costlT ε N) ≤
      1 * N ^ (-2 : ℝ) * Y := by
    have hsplit : N ^ (((mixedK r s + 2 * r : ℕ) : ℝ)) = N ^ (mixedK r s : ℝ) * N ^ (2 * r) := by
      rw [show (((mixedK r s + 2 * r : ℕ) : ℝ)) = (mixedK r s : ℝ) + ((2 * r : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_add hN0, Real.rpow_natCast N (2 * r)]
    have hD1 : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀1
    have hin : N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * costlT ε N ≤
        N ^ (2 * r) * (N ^ 2 + (Bp : ℝ) * U * costlT ε N) := by
      push_cast
      have h0 : 0 ≤ (Bp : ℝ) * U * costlT ε N := by positivity
      have h1 : N ^ 2 + (Bp : ℝ) * D₀ * U * costlT ε N ≤
          D₀ * (N ^ 2 + (Bp : ℝ) * U * costlT ε N) := by
        nlinarith [sq_nonneg N]
      exact h1.trans (mul_le_mul_of_nonneg_right hD₀N (by positivity))
    calc N ^ (mixedK r s : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * costlT ε N)
        ≤ N ^ (mixedK r s : ℝ) * (N ^ (2 * r) * (N ^ 2 + (Bp : ℝ) * U * costlT ε N)) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = N ^ (((mixedK r s + 2 * r : ℕ) : ℝ)) * (N ^ 2 + (Bp : ℝ) * U * costlT ε N) := by
          rw [hsplit]; ring
      _ ≤ 1 * N ^ (-2 : ℝ) * Y := htrans'
  have hN2M : N ^ (2 : ℝ) ≤ M := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_) hM
    have h2K : (2 : ℝ) ≤ mixedK r s := mixedsII_two_le_K r s
    have : (mixedK r s : ℝ) ≤ (mixedK r s : ℝ) ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  -- the frame
  have hne₀ : 0 < costlUpperCount (mixedsShF s hs 2 (Or.inr rfl) nS jstar r) ε :=
    mixeds_upperCount_pos _ hε hε1' (mixedsLstar_ge r s)
  set fr := mixedsFr s hs 2 (Or.inr rfl) nS jstar r q ε N hne₀ with hfr
  have hcard := mixedsII_card_le r s hs 2 (Or.inr rfl) nS jstar q hq hε hε1' hN1' hqN hne₀
  have hvs := mixedsII_v_small r s hs 2 (Or.inr rfl) nS jstar q hq hε hε1' hN1' hqN
    (υ := υ₀) (min_le_left _ _) hne₀
  -- the pair exclusions
  obtain ⟨good₁, hgood₁, hcard₁, htr'⟩ := htr N (hge _ (by simp)) M hM Bm
  have hrt' := hrt N (hge _ (by simp)) υ₀ (le_of_lt (lt_min (by norm_num) (by positivity)))
    (min_le_right _ _) fr.L hcard fr.v (fun b k hk => hvs b k hk) M hN2M Bm
  set rootOK : ℕ × ℕ → Prop := fun n => ∀ (i : Fin 2) (b : fr.L), CUpRootTest s 1 N υ₀
    (fun m => (cf s : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s * fr.v b m)
    (fun _ : Fin 1 => (cf s : ℝ) / Bp * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s * alpha mixedZeckA)
    with hrootOK
  refine ⟨good₁.filter rootOK, (Finset.filter_subset _ _).trans hgood₁, ?_, ?_⟩
  · -- counting the excluded pairs
    have hsub : (Finset.range M ×ˢ Finset.range M) \ good₁.filter rootOK ⊆
        ((Finset.range M ×ˢ Finset.range M) \ good₁) ∪
          ((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)) := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      by_cases h1 : n ∈ good₁
      · exact Or.inr ⟨hn.1, fun h2 => hn.2 (Finset.mem_filter.mpr ⟨h1, h2⟩)⟩
      · exact Or.inl ⟨hn.1, h1⟩
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have htrc : (((Finset.range M ×ˢ Finset.range M) \ good₁).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(costsKappa s / 4)) := by
      refine hcard₁.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity))
      linarith
    have hroot : (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(costsKappa s / 4)) := hrt'
    have : (((Finset.range M ×ˢ Finset.range M) \ good₁.filter rootOK).card : ℝ) ≤
        (((Finset.range M ×ˢ Finset.range M) \ good₁).card : ℝ) +
          (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)).card : ℝ) := by
      exact_mod_cast hc1
    linarith
  · -- the retained pairs
    intro n hn pp hpa hpB hj hjinj hmm A₀ L hL hLY
    obtain ⟨hn1, hnroot⟩ := Finset.mem_filter.mp hn
    have hmmeq : pp.mm = csmp2Mult Bm n := funext fun i => hmm i
    obtain ⟨bad, hbad, hind, htrF⟩ := htr' n hn1 Y A₀ L hL hLY U (costlT ε N) Bp D₀ hKU hT1
      hBpN hTN hD₀1 hD₀N' htrans
    have hw : ∀ y u, 0 ≤ mixedsWII s N D₀ (csmp2Mult Bm n) y u := fun y u =>
      mixedsWII_nonneg hN0 D₀ _ y u
    refine ⟨bad, hbad, fun F hF => by rw [hpB]; exact (htrF F hF).1, hY0, hw, fun hne => ?_⟩
    set Jg := csmp3Jg A₀ L bad with hJg
    have hJind : ∀ y ∈ Jg, CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha mixedZeckA)
        (csmp2Mult Bm n) N (mixedK r s) (y : ℝ) := by
      intro y hy
      obtain ⟨n', hn', hnb, rfl⟩ := csmp3Jg_mem hy
      exact hind n' hn' hnb
    have hwmean : ∀ y ∈ Jg, cupRealMean U (mixedsWII s N D₀ (csmp2Mult Bm n) y) ≤ 2 :=
      fun y hy => hwm N (hge _ (by simp)) 2 le_rfl (Finset.Icc 1 s) (costsAlpha mixedZeckA)
        (csmp2Mult Bm n) (y : ℝ) (hJind y hy) D₀ hD₀1 hD₀N' U hKU
    have hmass2 := (htrF (fun _ => 0) (fun _ => by simp)).2
    have hpa' : ∀ l ≤ s, |(pp.cf l : ℝ)| ≤ Ca := fun l hl => by rw [hpa]; exact hCa l hl
    have hYpos : 0 < Y := by
      have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hL
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- mass
      exact costs_mass_le_two (a := mixedZeckA) (mixedsPPost zc q pp) U Y hY0 A₀ L bad _ hw hmass2
    · -- root tests at all upper labels
      intro ι _ b
      have e1 : ∀ i : Fin 2, (cf s : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s =
          (pp.cf s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ s := fun i => by
        rw [hpa, hpB]; exact congrArg (fun x : ℤ => (cf s : ℝ) / Bp * (x : ℝ) ^ s) (hmm i).symm
      have h := hnroot (fr.grp b) b
      refine (congrArg₂ (CUpRootTest s 1 N υ₀) ?_ ?_).mp h
      · funext m
        exact congrArg (· * fr.v b m) (e1 _)
      · funext m
        exact congrArg (· * alpha mixedZeckA) (e1 _)
    · -- affine test
      intro ι hι
      have hW := mixeds_mass_pos (a := mixedZeckA) (mixedsPPost zc q pp) Jg U Y hY0 _ hw D₀
        hD₀1 ι hι
      refine costs_affine_typeII (sh := (mixedsSh s hs 2 (Or.inr rfl) nS zc jstar r q).ost) rfl
        (mixedsPPost zc q pp) ε N (csmp2Atom Jg U ι).1.1 (D₀ * (csmp2Atom Jg U ι).1.2)
        (Nat.mul_pos hD₀1 (csmp2Atoms_u (csmp2Atom Jg U ι))) (Ar := 100 * (s + 5)) (by omega) hN1 hTN
        (by rw [show (mixedsPPost zc q pp).Bp = pp.Bp from rfl, hpB]; exact hBpN) hJ hj hpa' ?_ ?_
      · have hJs : 0 ≤ J ^ s := pow_nonneg (by linarith) _
        have hAr : N ^ (1 - ((100 * (s + 5) : ℕ) : ℝ)) ≤ N ^ (-19 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; nlinarith)
        calc ((s : ℝ) + 1) ^ 4 * (Ca * 48 ^ s * J ^ s * 1 * 1 *
              N ^ (1 - ((100 * (s + 5) : ℕ) : ℝ)))
            ≤ ((s : ℝ) + 1) ^ 4 * (|Ca| * 48 ^ s * J ^ s * 1 * 1 * N ^ (-19 : ℝ)) := by
              gcongr
              exact le_abs_self _
          _ = ((s : ℝ) + 1) ^ 4 * |Ca| * 48 ^ s * J ^ s * N ^ (-19 : ℝ) := by ring
          _ ≤ N ^ (-4 : ℝ) := eA
      · have e : (((D₀ * (csmp2Atom Jg U ι).1.2 : ℕ) : ℤ)) =
            (D₀ : ℤ) * (((csmp2Atom Jg U ι).1.2 : ℕ) : ℤ) := by push_cast; ring
        have hmm' : (fun i => (mixedsPPost zc q pp).mm (Fin.cast (rfl : (2 : ℕ) = 2) i)) =
            csmp2Mult Bm n := by
          funext i; exact hmm i
        change csampRowWeight 2 1 s (Finset.Icc 1 s) 1 N (100 * (s + 5)) (costsAlpha mixedZeckA)
          (fun i => (mixedsPPost zc q pp).mm (Fin.cast (rfl : (2 : ℕ) = 2) i))
          ((csmp2Atom Jg U ι).1.1 : ℝ) ((D₀ * (csmp2Atom Jg U ι).1.2 : ℕ) : ℤ) ≠ 0
        rw [hmm', e]
        exact hW
    · -- slope tests
      exact hdir N (hge _ (by simp)) _ rfl (le_of_eq rfl) le_rfl
        (mixedsPPost zc q pp) (Finset.Icc 1 s) (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
        (csmp2Mult Bm n) (fun _ => 1) (fun _ => one_ne_zero)
        (fun i => (congrArg (· ^ s) (hmm i)).trans (one_mul _).symm)
        (fun i => by
          push_cast
          rw [abs_mul, abs_mul, Nat.abs_cast, abs_one, mul_one]
          calc (s : ℝ) * |(pp.cf s : ℝ)| ≤ s * |Ca| :=
                mul_le_mul_of_nonneg_left ((hpa' s le_rfl).trans (le_abs_self _))
                  (Nat.cast_nonneg _)
            _ ≤ N ^ (1 / 100 : ℝ) := eD)
        Jg hJind D₀ hD₀1 hD₀N U hKU Y hYpos
        (by
          have h := csmp4_Jg_card A₀ L bad
          have h' : ((csmp3Jg A₀ L bad).card : ℝ) ≤ L := by exact_mod_cast h
          linarith)
        _ hw (fun y u => rfl)
    · -- original-offset tests at the Zeckendorf copies
      intro j hjzc hjs b ℓ hℓ0 hℓ1
      rcases Nat.lt_or_ge s 2 with hs2 | hs2
      · exfalso
        have hjzc' : j ∈ insert jstar zc := hjzc
        have hjz : j ∈ zc := (Finset.mem_insert.mp hjzc').resolve_left hjs
        exact hjs (hzc1 (by omega) j hjz)
      · have hL0 : 0 < L := by
          have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hL
          exact_mod_cast this
        have hQ3 : costlQ ε N ^ (3 : ℝ) ≤ N := by
          unfold costlQ
          rw [← Real.rpow_mul hN0.le]
          calc N ^ (ε * 3) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
            _ = N := Real.rpow_one N
        have hMY : (⌊N ^ 2⌋₊ : ℝ) ≤ Y * costlQ ε N ^ (-3 : ℝ) := by
          have hQpos : 0 < costlQ ε N ^ (3 : ℝ) := by unfold costlQ; positivity
          rw [Real.rpow_neg (by unfold costlQ; positivity), ← div_eq_mul_inv,
            le_div_iff₀ hQpos]
          have h1 : (⌊N ^ 2⌋₊ : ℝ) ≤ N ^ 2 := Nat.floor_le (by positivity)
          have h2 : (N ^ 2 : ℝ) * N ≤ Y := by
            have e3 : N ^ (3 : ℝ) = N ^ 2 * N := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
            have h3 : 2 * N ^ (3 : ℝ) ≤ Y := h2N3
            have h4 : 0 ≤ N ^ 2 * N := by positivity
            rw [e3] at h3
            have h5 : N ^ 2 * N ≤ 2 * (N ^ 2 * N) := by linarith
            exact h5.trans h3
          calc (⌊N ^ 2⌋₊ : ℝ) * costlQ ε N ^ (3 : ℝ) ≤ N ^ 2 * N :=
                mul_le_mul h1 hQ3 hQpos.le (by positivity)
            _ ≤ Y := h2
        exact costs_offset_test' (mixedsPPost zc q pp) Jg U hYpos _ hw hwmean A₀ L hL0 hLY
          csmp3Jg_bounds eQ hMY (le_of_eq rfl)
          (fun hJne j' hj' k hk hkQ => by
            obtain ⟨y, hy⟩ := hJne
            exact hoff hs2 N (hge _ (by simp)) (mixedsPPost zc q pp) rfl hpB (hpa' s le_rfl) hj
              hjinj (csmp2Mult Bm n) (hmm 1).symm (y : ℝ) (hJind y hy) L hL A₀ j' hj' k hk hkQ)
          j hjs b ℓ hℓ0 hℓ1

end GelfondSarnak.LocalLaws
