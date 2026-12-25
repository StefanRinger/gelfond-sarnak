import GelfondSarnak.PisotNumeration.COstSOffII
import GelfondSarnak.PisotNumeration.COstSRootII

/-!
# Ostrowski sampling: the Type II box

Paper, proof of Proposition `c:ostrowski-sampling`, Type II (`g = 2`, `m_i = B_m + n_i`,
`n ∈ [M]²`): outside `2 M² N^{-κ/4}` pairs (row independence `N^{-10K}`, root test
`N^{-κ/4}`, `costs_root_typeII`), on every interval `[A₀, A₀+L)` with `Y/2 ≤ A₀`,
`N^{K^{11}} ≤ L ≤ Y`: the exceptional set of c:weighted-translation, the weighted translation
identity and `OstrowskiLocalHypotheses` for the same measure of mass at most two
(`costs_typeII_box`).  Test 4 comes from the row independence at one sample point
(`costs_offsetII`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- The Type II weights `w(y, u)` of c:weighted-translation. -/
def costsWII (a : ℕ → ℕ) (s : ℕ) (N : ℝ) (mm : Fin 2 → ℤ) : ℤ → ℤ → ℝ := fun y u =>
  csampRowWeight 2 1 s (Finset.Icc 1 s) 1 N 20 (costsAlpha a) mm (y : ℝ) u

theorem costs_weightII_nonneg {s : ℕ} {N : ℝ} (hN : 0 < N) (mm : Fin 2 → ℤ) (y u : ℤ) :
    0 ≤ costsWII a s N mm y u :=
  csampWeight_nonneg one_pos hN _ _ _ _

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper: c:ostrowski-sampling, Type II box: outside a power-small proportion of the
multiplier pairs, weighted translation and all four tests of `c:ostrowski-local` on one
measure of mass at most two. -/
theorem costs_typeII_box (hb : Bounded a A) {s : ℕ} (hs : 1 ≤ s) (Bp : ℕ) (hBp : 0 < Bp)
    (cf : ℕ → ℤ) (hcf : cf s ≠ 0) {Ca J : ℝ} (hJ : 1 ≤ J) (hCa : ∀ l ≤ s, |(cf l : ℝ)| ≤ Ca)
    (Lstar : ℝ) :
    ∀ ε : ℝ, 0 < ε → ε ≤ costsEps0 s → ∀ ζ : ℝ, 0 < ζ → ζ ≤ costsZeta1 s →
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ (sh : COstLShape) (hng : sh.ng = 2), sh.s = s → sh.g₀.val = 1 → sh.Lstar = Lstar →
      (s = 1 → sh.nS = 1) → 0 ≤ sh.υ → sh.υ ≤ costsKappa s / 8 → 2 ≤ sh.massBound →
      1 ≤ sh.slopeBound → 20 ≤ sh.C₁ →
    ∀ (M : ℕ) (Bm : ℤ), (Y ^ ζ) ^ ((costsK s : ℝ) ^ 11) ≤ M → 1 ≤ Bm →
    ∃ good : Finset (ℕ × ℕ), good ⊆ Finset.range M ×ˢ Finset.range M ∧
      (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
        2 * (M : ℝ) ^ 2 * (Y ^ ζ) ^ (-(costsKappa s / 4)) ∧
    ∀ n ∈ good, ∀ pp : COstSPoly sh, pp.cf = cf → pp.Bp = Bp → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj →
      (∀ i : Fin sh.ng, pp.mm i = csmp2Mult Bm n ⟨i.val, hng ▸ i.isLt⟩) →
    ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ → (Y ^ ζ) ^ ((costsK s : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
    ∃ bad : Finset ℤ,
      (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * (Y ^ ζ) ^ (-(10 * (costsK s : ℝ))) ∧
      (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                csampLocalMean ⌊Y ^ (2 * csmp3Tau s)⌋₊ ⌊(Y ^ ζ) ^ 2⌋₊ (costlT ε (Y ^ ζ))
                  pp.Bp (costsWII a s (Y ^ ζ) (csmp2Mult Bm n) (A₀ + n')) F (A₀ + n')‖ ≤
            C * (Y ^ ζ) ^ (-2 : ℝ)) ∧
      ∃ (hY : 0 ≤ Y) (hw : ∀ y u, 0 ≤ costsWII a s (Y ^ ζ) (csmp2Mult Bm n) y u),
        OstrowskiLocalHypotheses a sh ε (Y ^ ζ)
          (costsData a pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau s)⌋₊ Y hY
            (costsWII a s (Y ^ ζ) (csmp2Mult Bm n)) hw) := by
  intro ε hε hεle ζ hζ hζle
  have hε1 : ε ≤ 1 / 100000 := hεle.trans (min_le_left _ _)
  have hεoff : ε ≤ costsEpsOff s := hεle.trans (min_le_right _ _)
  have hK : 10 ^ 6 * (1 + 1) * (20 + 4 + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ costsK s := le_rfl
  have hK1 := costsK_one_le s
  have hK2 := costs_two_le_K s
  have hκ := costsKappa_pos hs
  have hκ1 := costsKappa_le hs
  obtain ⟨C, N₀tr, hC, htr⟩ := costs_typeII_translation hb 20 4 (costsK s) s (by norm_num) hs hK
    (Ct := 1) zero_le_one
  obtain ⟨N₀rt, hrt⟩ := costs_root_typeII hb hs hcf hBp.ne' Lstar hε
  obtain ⟨N₀dir, hdir⟩ := costs_dir_test hb (Ar := 20) (K := costsK s) (by norm_num) hs hK ε hε hε1
  obtain ⟨N₀wm, hwm⟩ := csmp3_weight_mean_le_two 1 20 4 (costsK s) s (by norm_num) hs hK
  obtain ⟨N₀off, hoff⟩ : ∃ N₀ : ℝ, 2 ≤ s → ∀ N : ℝ, N₀ ≤ N → ∀ {sh : COstLShape}
      (pp : COstSPoly sh), sh.s = s →
      pp.Bp = Bp → |(pp.cf sh.s : ℝ)| ≤ Ca → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj → ∀ (mm : Fin 2 → ℤ), mm 1 = pp.mm sh.g₀ → ∀ y₀ : ℝ,
      CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha a) mm N (costsK s) y₀ →
      ∀ L : ℕ, N ^ ((costsK s : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 → |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
        ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
          (alpha a * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ) := by
    rcases Nat.lt_or_ge s 2 with h | h
    · exact ⟨1, fun h' => absurd h' (by omega)⟩
    · obtain ⟨N₀, hW⟩ := costs_offsetII (a := a) h Bp hBp (Ca := Ca) hJ hε hεoff
      exact ⟨N₀, fun _ => hW⟩
  have ev := (csamp_ev_mul_le 2 (p := 1 / 10) (q := 1) (by norm_num)).and <|
    (csamp_ev_mul_le (((s : ℝ) + 1) ^ 4 * |Ca| * 48 ^ s * J ^ s) (p := -19) (q := -4)
      (by norm_num)).and <|
    (csamp_ev_mul_le ((s : ℝ) * |Ca|) (p := 0) (q := 1 / 100) (by norm_num)).and <|
    (csamp_ev_mul_le 4 (p := 0) (q := ε) hε).and <|
    (csamp_ev_mul_le (Bp : ℝ) (p := 0) (q := 2) (by norm_num)).and
      (eventually_ge_atTop (max (max (max N₀tr N₀dir) (max N₀wm N₀off)) (max N₀rt 2)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ev
  obtain ⟨Y₀, hY₀1, hY₀⟩ := csmp3_chain_scale hζ (csmp3Tau_pos s) (csmp3Tau_le hs) hK1
    (costs_zetaK hζ hζle) one_pos N₁ 0
  refine ⟨C, Y₀, hC, hY₀1, fun Y hY sh hng hsh hg hLs hs1 hυ0 hυ hmB hsB hC1 M Bm hM hBm =>
    ?_⟩
  obtain ⟨hNN₁, hN1, -, hKU, -, h2N3, hrest⟩ := hY₀ Y hY
  set N : ℝ := Y ^ ζ with hNdef
  set U : ℕ := ⌊Y ^ (2 * csmp3Tau s)⌋₊ with hUdef
  obtain ⟨eT, eA, eD, eQ, eB, hNbig⟩ := hN₁ N hNN₁
  have hN0 : 0 < N := by linarith
  have hY0 : 0 ≤ Y := by
    have : (0 : ℝ) < Y ^ ζ := hN0
    by_contra h; push Not at h
    have h1 : (1 : ℝ) ≤ Y₀ := hY₀1
    linarith
  rw [Real.rpow_zero, mul_one] at eQ eB eD
  rw [Real.rpow_one] at eT
  obtain ⟨hT1, hTN⟩ := costs_T_le hε hε1 hN1 eT
  have hBpN : (Bp : ℝ) ≤ N ^ 2 := by rw [Real.rpow_two] at eB; exact eB
  obtain ⟨htrans, -⟩ := hrest Bp (costlT ε N) hBpN hTN
  have hge : ∀ x : ℝ, x ≤ max (max (max N₀tr N₀dir) (max N₀wm N₀off)) (max N₀rt 2) → x ≤ N :=
    fun x hx => hx.trans hNbig
  have hN2M : N ^ (2 : ℝ) ≤ M := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_) hM
    have : (costsK s : ℝ) ≤ (costsK s : ℝ) ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  -- the pair exclusions
  obtain ⟨good₁, hgood₁, hcard₁, htr'⟩ := htr N (hge _ (by simp)) M hM Bm
  -- destructure the shape: two groups
  obtain ⟨s', hs', ng, g₀, nS, jstar, υ, hυ0', hυ1, Lstar', hLs', mB, sB, C1⟩ := sh
  dsimp only at hng hsh hg hLs hs1 hυ0 hυ hmB hsB hC1 ⊢
  subst hsh hng hLs
  have hg1 : g₀ = 1 := Fin.ext (by simpa using hg)
  subst hg1
  have hrt' := hrt N (hge _ (by simp)) υ hυ0 hυ M hN2M Bm
  set rootOK : ℕ × ℕ → Prop := fun n => costsRootPair a s' ε N υ Lstar'
    (fun i => (cf s' : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s') with hrootOK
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
        (M : ℝ) ^ 2 * N ^ (-(costsKappa s' / 4)) := by
      refine hcard₁.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity))
      have : (1 : ℝ) ≤ costsK s' := by exact_mod_cast hK1
      linarith
    have hroot : (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(costsKappa s' / 4)) := hrt'
    have : (((Finset.range M ×ˢ Finset.range M) \ good₁.filter rootOK).card : ℝ) ≤
        (((Finset.range M ×ˢ Finset.range M) \ good₁).card : ℝ) +
          (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)).card : ℝ) := by
      exact_mod_cast hc1
    linarith
  · -- the retained pairs
    intro n hn pp hpa hpB hj hjinj hmm A₀ L hA₀ hL hLY
    obtain ⟨hn1, hnroot⟩ := Finset.mem_filter.mp hn
    have hmmeq : pp.mm = csmp2Mult Bm n := funext fun i => hmm i
    have hmm1 : ∀ i, 1 ≤ pp.mm i := by
      intro i; rw [hmmeq]
      fin_cases i <;> simp [csmp2Mult] <;> omega
    obtain ⟨bad, hbad, hind, htrF⟩ := htr' n hn1 Y A₀ L hL hLY U (costlT ε N) pp.Bp hKU hT1
      (by rw [hpB]; exact hBp) (by rw [hpB]; exact hBpN) hTN (by rw [hpB]; exact htrans)
    have hw : ∀ y u, 0 ≤ costsWII a s' N (csmp2Mult Bm n) y u := costs_weightII_nonneg hN0 _
    refine ⟨bad, hbad, fun F hF => (htrF F hF).1, hY0, hw, ?_⟩
    set Jg := csmp3Jg A₀ L bad with hJg
    have hJind : ∀ y ∈ Jg, CSampRowIndep 2 1 s' (Finset.Icc 1 s') (costsAlpha a)
        (csmp2Mult Bm n) N (costsK s') (y : ℝ) := by
      intro y hy
      obtain ⟨n', hn', hnb, rfl⟩ := csmp3Jg_mem hy
      exact hind n' hn' hnb
    have hwmean : ∀ y ∈ Jg, cupRealMean U (costsWII a s' N (csmp2Mult Bm n) y) ≤ 2 :=
      fun y hy => hwm N (hge _ (by simp)) 2 le_rfl (Finset.Icc 1 s') (costsAlpha a)
        (csmp2Mult Bm n) (y : ℝ) (hJind y hy) U hKU
    have hmass2 := (htrF (fun _ => 0) (fun _ => by simp)).2
    have hpa' : ∀ l ≤ s', |(pp.cf l : ℝ)| ≤ Ca := fun l hl => by rw [hpa]; exact hCa l hl
    have hQ1 : 1 < costlQ ε N := by unfold costlQ; linarith
    refine ⟨(costs_mass_le_two pp U Y hY0 A₀ L bad _ hw hmass2).trans hmB, ?_, ?_, ?_, ?_⟩
    · -- root test
      intro ι _
      refine costs_rootTest_of_pair ε N rfl rfl _ _ (fun i => ?_) hnroot
      change (pp.cf s' : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ s' = _
      rw [hpa, hpB, hmm i]
    · -- affine test
      intro ι hι
      refine costs_affine_typeII rfl pp ε N _ _ (csmp2Atoms_u _) (Ar := 20) (by norm_num) hN1
        hTN (by rw [hpB]; exact hBpN) hJ hj hpa' ?_ ?_
      · have hJs : 0 ≤ J ^ s' := pow_nonneg (by linarith) _
        calc ((s' : ℝ) + 1) ^ 4 * (Ca * 48 ^ s' * J ^ s' * 1 * 1 * N ^ (1 - ((20 : ℕ) : ℝ)))
            ≤ ((s' : ℝ) + 1) ^ 4 * (|Ca| * 48 ^ s' * J ^ s' * 1 * 1 *
                N ^ (1 - ((20 : ℕ) : ℝ))) := by
              gcongr
              exact le_abs_self _
          _ = ((s' : ℝ) + 1) ^ 4 * |Ca| * 48 ^ s' * J ^ s' * N ^ (-19 : ℝ) := by
              norm_num; ring
          _ ≤ N ^ (-4 : ℝ) := eA
      · have := costs_mass_pos pp Jg U Y hY0 _ hw ι hι
        change csampRowWeight 2 1 s' (Finset.Icc 1 s') 1 N 20 (costsAlpha a) pp.mm _ _ ≠ 0
        rw [hmmeq]; exact this
    · -- direction tests
      have hYpos : 0 < Y := by
        have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hL
        linarith
      exact hdir N (hge _ (by simp)) _ rfl hsB le_rfl pp (Finset.Icc 1 s')
        (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩) (csmp2Mult Bm n) (fun _ => 1) (fun _ => one_ne_zero)
        (fun i => by rw [hmmeq, one_mul])
        (fun i => by
          push_cast
          rw [abs_mul, abs_mul, Nat.abs_cast, abs_one, mul_one]
          calc (s' : ℝ) * |(pp.cf s' : ℝ)| ≤ s' * |Ca| :=
                mul_le_mul_of_nonneg_left ((hpa' s' le_rfl).trans (le_abs_self _))
                  (Nat.cast_nonneg _)
            _ ≤ N ^ (1 / 100 : ℝ) := eD)
        Jg hJind U hKU Y hYpos
        (by
          have h := csmp4_Jg_card A₀ L bad
          have h' : ((csmp3Jg A₀ L bad).card : ℝ) ≤ L := by exact_mod_cast h
          linarith)
        _ hw (fun y u => rfl)
    · -- offset test
      rcases Nat.lt_or_ge s' 2 with hs2 | hs2
      · have h1 : nS = 1 := hs1 (by omega)
        subst h1
        intro j hj
        exact absurd (Subsingleton.elim j jstar) hj
      · have hYpos : 0 < Y := by
          have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hL
          linarith
        have hL0 : 0 < L := by
          have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hL
          exact_mod_cast this
        refine costs_offset_test' pp Jg U hYpos _ hw hwmean A₀ L hL0 hLY csmp3Jg_bounds ?_ ?_
          hC1 ?_
        · exact eQ
        · -- `⌊N²⌋ ≤ Y Q^{-3}`
          have hQ3 : costlQ ε N ^ (3 : ℝ) ≤ N := by
            unfold costlQ
            rw [← Real.rpow_mul hN0.le]
            calc N ^ (ε * 3) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
              _ = N := Real.rpow_one N
          have hQpos : 0 < costlQ ε N ^ (3 : ℝ) := by positivity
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
        · intro hne j hjs k hk hkQ
          obtain ⟨y, hy⟩ := hne
          refine hoff hs2 N (hge _ (by simp)) pp rfl hpB (hpa' s' le_rfl) hj hjinj
            (csmp2Mult Bm n) ?_ (y : ℝ) (hJind y hy) L hL A₀ j hjs k hk hkQ
          rw [hmm 1]

end GelfondSarnak.PisotNumeration.COst
