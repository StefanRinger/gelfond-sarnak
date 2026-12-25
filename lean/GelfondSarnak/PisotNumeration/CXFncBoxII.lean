import GelfondSarnak.PisotNumeration.CNegUBoxII
import GelfondSarnak.PisotNumeration.CXFnbSlope
import GelfondSarnak.PisotNumeration.CXFnbRootII
import GelfondSarnak.PisotNumeration.CXFnwSepOppTwo
import GelfondSarnak.PisotNumeration.CXFnbBoxIIStmt

/-!
# The Type II box with the negative target

Paper, proof of Lemma `c:negative-window`, "Arithmetic root and slope tests", on the Type II
boxes of Proposition `c:arithmetic-sampling` (case (B), `g = 2`, one copy): the analogue of
`cnegU4_typeII_box` for `CXFnwLocalHyp`, built directly (not via `CNegLocalHyp`, whose budget
`4 M² N^{−κ_s/4}` of excluded pairs is used up by the case-(P) exclusions).

Outside at most `2 M² N^{−κ_s/4}` multiplier pairs (the pairs excluded by c:weighted-translation
and the pairs failing the root test with the negative target, `cxfnb_root_typeII`; stated with
the budget `4 M² N^{−κ_s/4}` of `CXFsmBoxTestsII`), on every
long interval we get the exceptional set, the weighted translation identity and on the same
positive measure the tests of `CXFnwLocalHyp`: mass, the root test with the negative target
(`cxfnb_rootTest_of_pair`, for `υ ≤ υ₀`), the affine test (`csmp4_affine_typeII`), the
negative affine test (`cnegT_affine_typeII`) and the slope tests with the negative target off a
set of mass `≤ slopeBound · Q^{−1}` (`cxfnb_slope_test`, given the opposite-side rows
`CXFnwSepOppAtScale`). The offset test is vacuous for one copy.

* `cxfnc_typeII_box`: the box with the tests `CXFnwLocalHyp` (the analogue of
  `cnegU4_typeII_box`); the exponent `υ₀` is that of `cxfnb_root_typeII`.
* `cxfnc_boxII_of_freq`: `CXFnbBoxIIStatement β` from `c:negative-frequency` at `β` and the
  opposite-side mixed rows (as `cxfsm_boxII_pos` is obtained from `cnegU4_typeII_box`).
* `cxfnc_boxII_holds`: `CXFnbBoxIIStatement β` for every nonintegral Pisot number of case (B),
  from c:small-coefficients (`CSmallCoefficientsStatement`) only: the frequency bound is its
  second part, the opposite-side rows are `cxfnw_sepOpp_holds` of its first part.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:negative-window on the Type II box of c:arithmetic-sampling (case (B)): outside
`4 M² N^{−κ_s/4}` multiplier pairs, weighted translation and the tests `CXFnwLocalHyp` with one
copy on one positive measure of mass at most two, for `υ ≤ υ₀`, given c:negative-frequency
(`hF`) and the opposite-side mixed rows (`hopp`). -/
theorem cxfnc_typeII_box (hP : IsPisot β) (hd : 2 ≤ dimP β) (hF : CXFnbFreq β)
    (hopp : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CXFnwSepOppAtScale β ε N) :
    ∃ υ₀ : ℝ, 0 < υ₀ ∧ ∀ {s : ℕ}, 1 ≤ s → ∀ (Bp : ℕ), 0 < Bp → ∀ (a : ℕ → ℤ) {Ca J : ℝ},
    1 ≤ J → (∀ l ≤ s, |(a l : ℝ)| ≤ Ca) →
    (∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (s + 1), a l * x ^ l) → 0 < a s →
    ∀ (Lstar : ℝ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ζ : ℝ, 0 < ζ → ζ ≤ csmp3Zeta1 β s →
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ (sh : CSampLocalShape β) (hng : sh.ng = 2), sh.s = s → sh.nS = 1 → sh.Lstar = Lstar →
      (dimP β : ℝ) * sh.υ ≤ csmp3Kappa s / 8 → sh.υ ≤ υ₀ → 2 ≤ sh.massBound →
      1 ≤ sh.slopeBound →
    ∀ jj : Fin sh.nS → ℕ, (∀ j, (jj j : ℝ) ≤ J) →
    ∀ (M : ℕ) (Bm : ℤ), (Y ^ ζ) ^ ((csmp3K0 β s : ℝ) ^ 11) ≤ M → 1 ≤ Bm →
    ∃ good : Finset (ℕ × ℕ), good ⊆ Finset.range M ×ˢ Finset.range M ∧
      (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
        4 * (M : ℝ) ^ 2 * (Y ^ ζ) ^ (-(csmp3Kappa s / 4)) ∧
    ∀ n ∈ good, ∀ pp : CSmp2Poly sh, pp.a = a → pp.Bp = Bp → pp.jj = jj →
      (∀ i : Fin sh.ng, pp.mm i = csmp2Mult Bm n ⟨i.val, hng ▸ i.isLt⟩) →
      pp.Dst = pp.Bp * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε (Y ^ ζ)) →
    ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ → (Y ^ ζ) ^ ((csmp3K0 β s : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
    ∃ bad : Finset ℤ,
      (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * (Y ^ ζ) ^ (-(10 * (csmp3K0 β s : ℝ))) ∧
      (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                csampLocalMean ⌊Y ^ (2 * csmp3Tau s)⌋₊ ⌊(Y ^ ζ) ^ 2⌋₊ (csampT β ε (Y ^ ζ))
                  pp.Dst (csmp4WII β s (Y ^ ζ) (csmp2Mult Bm n) (A₀ + n')) F (A₀ + n')‖ ≤
            C * (Y ^ ζ) ^ (-2 : ℝ)) ∧
      ∃ (hY : 0 ≤ Y) (hw : ∀ y u, 0 ≤ csmp4WII β s (Y ^ ζ) (csmp2Mult Bm n) y u),
        CXFnwLocalHyp sh ε (Y ^ ζ)
          (csmp2Data pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau s)⌋₊ Y hY
            (csmp4WII β s (Y ^ ζ) (csmp2Mult Bm n)) hw) := by
  classical
  obtain ⟨υ₀, hυ₀, hrtII⟩ := cxfnb_root_typeII hP hd hF
  obtain ⟨ε₀s, hε₀s, hsepε⟩ := hopp
  refine ⟨υ₀, hυ₀, fun {s} hs Bp hBp a Ca J hJ ha hint has Lstar => ?_⟩
  set c : Fld β := 1 with hcdef
  have hBp0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  obtain ⟨hA20, hK1, hKc⟩ := csmp3_chain_AK hP hd s
  have hK2 : 2 ≤ csmp3K0 β s := csmp4_two_le_K hKc
  obtain ⟨ε₀nsl, hε₀nsl, hnsl⟩ := cxfnb_slope_test hP hd hA20 hs hKc
  have hF0 : (0 : ℝ) ≤ csampF2 β := Nat.cast_nonneg _
  have hκ := csmp3Kappa_pos hs
  refine ⟨min (min (1 / 100) (1 / (2 * (csampF2 β + 1)))) (min ε₀nsl ε₀s), by positivity,
    fun ε hε hεle' ζ hζ hζle => ?_⟩
  have hεle := hεle'.trans (min_le_left _ _)
  have hεnsl : ε ≤ ε₀nsl := hεle'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : ε ≤ ε₀s := hεle'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 / 100 := hεle.trans (min_le_left _ _)
  have hεF' : ε ≤ 1 / (2 * (csampF2 β + 1)) := hεle.trans (min_le_right _ _)
  have hεF : ε * csampF2 β ≤ 1 / 2 := by
    have h1 : ε * (2 * (csampF2 β + 1)) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hεF'; exact hεF'
    nlinarith
  obtain ⟨C, N₀tr, hC, htr⟩ := csmp2_typeII_translation β (csmp3A2 β s) (20 * csampA1 β)
    (csmp3K0 β s) s hA20 hs hKc (Ct := 1) zero_le_one
  obtain ⟨N₀aff, -, haff⟩ := csmp4_affine_typeII hP hd c hs hε hεF hε1 (A := csmp3A2 β s)
    (by omega) Bp hBp (Ca := Ca) hJ
  obtain ⟨N₀rt, hrt⟩ := hrtII ε hε hε1 (a s) Bp has.ne' hBp s hs Lstar
  obtain ⟨N₀wm, hwm⟩ := csmp3_weight_mean_le_two (dimP β - 1) (csmp3A2 β s) (20 * csampA1 β)
    (csmp3K0 β s) s hA20 hs hKc
  obtain ⟨N₀DT, -, hDT⟩ := csmp4_DT_le hP hd c hε hεF hε1 Bp
  obtain ⟨N₀sz, hsz⟩ := csmp4_ev_sizes s Bp hBp Ca J
  obtain ⟨N₀naff, -, hnaff⟩ := cnegT_affine_typeII hP hd (s := s) hε hεF hε1
    (A := csmp3A2 β s) (cnegT_A2_ge hP hd s) Bp (Ca := Ca) hJ
  obtain ⟨N₀nsl, hnslN⟩ := hnsl ε hε hεnsl
  obtain ⟨N₀s2, hs2⟩ := hsepε ε hε hεs
  set N₁ : ℝ := max (max (max N₀tr N₀aff) (max N₀rt N₀wm))
    (max (max N₀DT N₀sz) (max (max N₀naff N₀nsl) (max N₀s2 1))) with hN₁
  obtain ⟨hζ1, hζK⟩ := csmp3_zeta_chain hP hd s hζle
  obtain ⟨Y₀, hY₀1, hY₀⟩ := csmp3_chain_scale hζ (csmp3Tau_pos s) (csmp3Tau_le hs) hK1 hζK
    one_pos N₁ (1 + s * Ca)
  refine ⟨C, Y₀, hC, hY₀1, fun Y hY sh hng hsh hnS hLs hυ hυυ₀ hmB hsB jj hj M Bm hM hBm =>
    ?_⟩
  obtain ⟨hNN₁, hN1, -, hKU, -, -, hrest⟩ := hY₀ Y hY
  set N : ℝ := Y ^ ζ with hNdef
  set U : ℕ := ⌊Y ^ (2 * csmp3Tau s)⌋₊ with hUdef
  have hge : ∀ x : ℝ, x ≤ N₁ → x ≤ N := fun x hx => hx.trans hNN₁
  have hN0 : 0 < N := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hN2M : N ^ (2 : ℝ) ≤ M := (csmp4_sq_le_pow hN1 hK2).trans hM
  obtain ⟨hT1, hTle, hDle', hQ1, hQN⟩ := hDT N (hge _ (by simp [hN₁]))
  obtain ⟨hszC, hszJ, hszS⟩ := hsz N (hge _ (by simp [hN₁]))
  -- destructure the shape: two groups
  obtain ⟨s', hs', ng, hngm, g₀, hg₀, nS', jstar, υ, hυ0', hυ1, Lstar', hLs', mB, sB, Cdom, C1,
    CF⟩ := sh
  dsimp only at hng hsh hnS hLs hυ hυυ₀ hmB hsB jj hj ⊢
  subst hsh hng hnS hLs
  have hg1 : g₀ = 1 := Fin.ext (by have := g₀.isLt; simp at hg₀ ⊢; omega)
  subst hg1
  set sh : CSampLocalShape β := ⟨s', hs', 2, hngm, 1, hg₀, 1, jstar, υ, hυ0', hυ1, Lstar',
    hLs', mB, sB, Cdom, C1, CF⟩ with hshdef
  -- the pair exclusions
  obtain ⟨good₁, hgood₁, hcard₁, htr'⟩ := htr N (hge _ (by simp [hN₁])) M hM Bm
  have hrt' := hrt N (hge _ (by simp [hN₁])) υ hυ0'.le hυυ₀ hυ M hN2M Bm
  let rootOK : ℕ × ℕ → Prop := fun n => cxfnbRootPair β s' ε N υ Lstar'
    (fun i => (a s' : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s')
  refine ⟨good₁.filter rootOK, (Finset.filter_subset _ _).trans hgood₁, ?_, ?_⟩
  · -- counting the excluded pairs
    have hsub : (Finset.range M ×ˢ Finset.range M) \ good₁.filter rootOK ⊆
        ((Finset.range M ×ˢ Finset.range M) \ good₁) ∪
          (Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n) := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      by_cases h1 : n ∈ good₁
      · right; exact ⟨hn.1, fun h2 => hn.2 (Finset.mem_filter.mpr ⟨h1, h2⟩)⟩
      · left; exact ⟨hn.1, h1⟩
    have htrc : (((Finset.range M ×ˢ Finset.range M) \ good₁).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) := by
      refine hcard₁.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity))
      have : csmp3Kappa s' ≤ 1 / 2000 := csmp3Kappa_le hs
      have : (1 : ℝ) ≤ csmp3K0 β s' := by exact_mod_cast hK1
      linarith
    have hroot : (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) := hrt'
    have hc : (((Finset.range M ×ˢ Finset.range M) \ good₁.filter rootOK).card : ℝ) ≤
        (((Finset.range M ×ˢ Finset.range M) \ good₁).card : ℝ) +
        (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h0 : 0 ≤ (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) := by positivity
    linarith
  · -- the retained pairs
    intro n hn pp hpa hpB hpj hmm hD A₀ L hA₀ hL hLY
    obtain ⟨hn1, hnroot⟩ := Finset.mem_filter.mp hn
    have hmmeq : pp.mm = csmp2Mult Bm n := funext fun i => hmm i
    have hmm1 : ∀ i, 1 ≤ pp.mm i := by
      intro i; rw [hmmeq]
      fin_cases i <;> simp [csmp2Mult] <;> omega
    have hDle : (pp.Dst : ℝ) ≤ N ^ 2 := by rw [hD, hpB]; exact hDle'
    obtain ⟨htrans, hcont⟩ := hrest pp.Dst (csampT β ε N) hDle hTle
    obtain ⟨bad, hbad, hind, htrF⟩ := htr' n hn1 Y A₀ L hL hLY U (csampT β ε N) pp.Dst hKU hT1
      pp.Dst_pos hDle hTle htrans
    have hw : ∀ y u, 0 ≤ csmp4WII β s' N (csmp2Mult Bm n) y u := csmp4WII_nonneg hN0 _
    refine ⟨bad, hbad, fun F hF => (htrF F hF).1, hY0, hw, ?_⟩
    set Jg := csmp3Jg A₀ L bad with hJg
    have hJind : ∀ y ∈ Jg, CSampRowIndep 2 (dimP β - 1) s' (Finset.Icc 1 s') (csampAlpha β)
        (csmp2Mult Bm n) N (csmp3K0 β s') (y : ℝ) := by
      intro y hy
      obtain ⟨n', hn', hnb, rfl⟩ := csmp3Jg_mem hy
      exact hind n' hn' hnb
    have hmass2 := (htrF (fun _ => 0) (fun _ => by simp)).2
    have hpa' : ∀ l ≤ s', |(pp.a l : ℝ)| ≤ Ca := fun l hl => by rw [hpa]; exact ha l hl
    have hpint : ∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (s' + 1), pp.a l * x ^ l := by
      rw [hpa]; exact hint
    have hpas : 0 < pp.a s' := by rw [hpa]; exact has
    have hpj' : ∀ j, (pp.jj j : ℝ) ≤ J := by rw [hpj]; exact hj
    have hJY : ((csmp3Jg A₀ L bad).card : ℝ) ≤ Y := by
      have h := csmp4_Jg_card A₀ L bad
      have h' : ((csmp3Jg A₀ L bad).card : ℝ) ≤ L := by exact_mod_cast h
      linarith
    refine ⟨(csmp3_mass_le_two pp A₀ L bad U Y hY0 _ hw hmass2).trans hmB, ?_, ?_, ?_, ?_, ?_⟩
    · -- the root test with the negative target
      intro ι _
      refine cxfnb_rootTest_of_pair ε N rfl _ _ (fun i => ?_) hnroot
      change (pp.a s' : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ s' = _
      rw [hpa, hpB, hmm i]
    · -- affine test
      intro ι hι
      obtain ⟨hyJ, hu1, huU⟩ := csmp4_atom_mem Jg U ι
      refine haff N (hge _ (by simp [hN₁])) sh rfl pp hpB hD hpa' hpj' hpint hpas hmm1
        (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 (csmp2Atoms_u _) ?_ ?_
      · have h1 := hcont _ huU
        have h2 := (csmp3Jg_bounds _ hyJ).1
        have h3 : Y / 2 ≤ ((csmp2Atom Jg U ι).1.1 : ℝ) := hA₀.trans (by exact_mod_cast h2)
        push_cast at h1 ⊢
        linarith
      · have := csmp4_mass_pos pp Jg U Y hY0 _ hw ι hι
        change csampRowWeight 2 (dimP β - 1) s' (Finset.Icc 1 s') 1 N (csmp3A2 β s')
          (csampAlpha β) pp.mm _ _ ≠ 0
        rw [hmmeq]; exact this
    · -- the affine test at the negative heights
      intro ι hι
      have := csmp4_mass_pos pp Jg U Y hY0 _ hw ι hι
      refine hnaff N (hge _ (by simp [hN₁])) sh rfl pp hpB hD hpa' hpj'
        (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 (csmp2Atoms_u _) ?_
      change csampRowWeight 2 (dimP β - 1) s' (Finset.Icc 1 s') 1 N (csmp3A2 β s')
        (csampAlpha β) pp.mm _ _ ≠ 0
      rw [hmmeq]; exact this
    · -- the slope tests with the negative target
      refine hnslN N (hge _ (by simp [hN₁])) (hs2 N (hge _ (by simp [hN₁]))) sh rfl hsB pp
        (Finset.Icc 1 s') (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩) (csmp2Mult Bm n) (fun _ => 1)
        (fun _ => one_ne_zero) (fun i => by rw [hmmeq, one_mul]) ?_ Jg hJind U hKU Y
        (by linarith) hJY _ hw (fun y u => rfl)
      intro i
      have has' := hpa' s' le_rfl
      push_cast
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_one, mul_one]
      have h1 : (1 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      calc (s' : ℝ) * |(pp.a s' : ℝ)| ≤ s' * |Ca| * 1 := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (has'.trans (le_abs_self _)) (Nat.cast_nonneg _)
        _ ≤ s' * |Ca| * N ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ N ^ (1 / 100 : ℝ) := hszS
    · -- the offset test is vacuous for one copy
      intro j hj
      exact absurd (Subsingleton.elim (α := Fin 1) _ _) hj

/-- Paper: c:negative-window, the Type II box tests of `CXFnwLocalHyp` with one copy
(`CXFnbBoxIIStatement`), given c:negative-frequency at `β` (`hF`) and the opposite-side mixed
rows (`hopp`). -/
theorem cxfnc_boxII_of_freq (hP : IsPisot β) (hd : 2 ≤ dimP β) (hF : CXFnbFreq β)
    (hopp : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CXFnwSepOppAtScale β ε N) :
    CXFnbBoxIIStatement β := by
  obtain ⟨υ₀, hυ₀, h⟩ := cxfnc_typeII_box hP hd hF hopp
  refine ⟨υ₀, hυ₀, fun P hP1 jstar υ Lstar hυ hL hPI hlead hdυ hυυ₀ ζ hζ0 hζ1 => ?_⟩
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  have hjjJ : ∀ j, (ccharEnum ({0} : Finset ℕ) j : ℝ) ≤ 1 := fun j => by
    rw [cfcmS_enum_zero]; norm_num
  obtain ⟨ε₀, hε₀, h'⟩ := h hP1 (csmp4Bp P) (csmp4Bp_pos P) (csmp4A P) (Ca := Ca) (J := 1)
    le_rfl (fun l hl => hCa l hl) (csmp4_hint hPI) (csmp4_A_pos hlead) Lstar
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨C, Y₀, hC, hY₀, h''⟩ := h' ε hε hεle ζ hζ0 hζ1
  refine ⟨C, Y₀, hC, hY₀, fun Y hY M hMK hM => ?_⟩
  have hκ8 : (dimP β : ℝ) * υ ≤ csmp3Kappa P.natDegree / 8 := by
    have := csmp3Kappa_pos hP1; linarith
  obtain ⟨good, -, hgcard, hgood⟩ := h'' Y hY
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1
      hυ hL) rfl rfl (Finset.card_singleton 0) rfl hκ8 hυυ₀ (show (2 : ℝ) ≤ 2 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl) (ccharEnum ({0} : Finset ℕ)) hjjJ M (M : ℤ) hMK
    (by exact_mod_cast hM)
  refine ⟨good, hgcard, fun n hn pp ha hBp hjj hmm hDst A₀ L hA hL1 hL2 => ?_⟩
  obtain ⟨bad, -, htr, hYnn, hw, hPLH⟩ := hgood n hn pp ha hBp hjj hmm hDst A₀ L hA hL1 hL2
  exact ⟨bad, htr, hYnn, hw, hPLH⟩

/-- Paper: c:negative-window, "Arithmetic root and slope tests", Type II boxes of
c:arithmetic-sampling (case (B)), one copy: for every nonintegral Pisot number with
`d ≥ 3` or `N(β) > 1`, the Type II box tests of `CXFnwLocalHyp` hold for the arithmetic
parameters `υ ≤ υ₀(β)`, assuming c:small-coefficients. -/
theorem cxfnc_boxII_holds : CSmallCoefficientsStatement → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)],
    IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) → (3 ≤ dimP β ∨ 1 < calgNβ β) →
    CXFnbBoxIIStatement β := by
  intro hS β _ hP hint hcase
  exact cxfnc_boxII_of_freq hP (two_le_dimP hint) (hS.2 β hP hint)
    (cxfnw_sepOpp_holds hS.1 β hP hint hcase)

end GelfondSarnak.PisotNumeration
