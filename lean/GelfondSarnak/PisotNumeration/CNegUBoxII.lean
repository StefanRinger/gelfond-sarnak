import GelfondSarnak.PisotNumeration.CSmp4BoxII
import GelfondSarnak.PisotNumeration.CNegUSlopeMass
import GelfondSarnak.PisotNumeration.CNegURootII

/-!
# Case (B) sampling: the Type II box

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), Type II (`g = 2`, `c = 1`):
the analogue of `csmp4_typeII_box`. Outside at most `4 M² N^{−κ_s/4}` multiplier pairs (the
case-(P) exclusions and the pairs failing the root test at the negative labels,
`cnegU4_root_typeII`), on every long interval we get the exceptional set and the weighted
translation identity, and on the same positive measure all hypotheses of the local theorem in
case (B) (`CNegLocalHyp`): the case-(P) tests with `c = 1`, the negative root test, the affine
test at the negative heights (`cnegT_affine_typeII`) and the negative slope tests
(`cnegU4_slope_test`, from part 2 of `c:pisot-separation` in case (B), a hypothesis here).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling, case (B), Type II box: outside a power-small proportion of
the multiplier pairs (now also excluding the pairs failing the root test at the negative labels,
`cnegU4_root_typeII`), weighted translation and all tests of case (B) (`CNegLocalHyp`) on one
positive measure of mass at most two, given part 2 of `c:pisot-separation` in case (B). -/
theorem cnegU4_typeII_box (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (hsep : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CNegSepTwoAtScale β ε N)
    {s : ℕ} (hs : 1 ≤ s) (Bp : ℕ) (hBp : 0 < Bp) (a : ℕ → ℤ) {Ca J : ℝ} (hJ : 1 ≤ J)
    (ha : ∀ l ≤ s, |(a l : ℝ)| ≤ Ca)
    (hint : ∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (s + 1), a l * x ^ l) (has : 0 < a s)
    (nS : ℕ) (Lstar : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ζ : ℝ, 0 < ζ → ζ ≤ csmp3Zeta1 β s →
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ (sh : CSampLocalShape β) (hng : sh.ng = 2), sh.s = s → sh.nS = nS → sh.Lstar = Lstar →
      (s = 1 → sh.nS = 1) → 0 ≤ sh.υ →
      (dimP β : ℝ) * sh.υ ≤ csmp3Kappa s / 8 → 2 ≤ sh.massBound → 1 ≤ sh.slopeBound →
      2 ≤ sh.Cdom → 1 ≤ sh.CF → 1 ≤ sh.C₁ →
    ∀ jj : Fin sh.nS → ℕ, (∀ j, (jj j : ℝ) ≤ J) → Function.Injective jj →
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
        CNegLocalHyp sh ε (Y ^ ζ)
          (csmp2Data pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau s)⌋₊ Y hY
            (csmp4WII β s (Y ^ ζ) (csmp2Mult Bm n)) hw) := by
  classical
  set c : Fld β := 1 with hcdef
  have hc : c ≠ 0 := one_ne_zero
  have hc' : (c : ℝ) ≠ 0 := fun h => hc (by exact_mod_cast h)
  obtain ⟨ε₀s, hε₀s, hsepε⟩ := hsep
  have hBp0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hA0 : (a s : ℝ) / Bp ≠ 0 := div_ne_zero (by exact_mod_cast has.ne') hBp0.ne'
  obtain ⟨hA20, hK1, hKc⟩ := csmp3_chain_AK hP hd s
  have hK2 : 2 ≤ csmp3K0 β s := csmp4_two_le_K hKc
  obtain ⟨ε₀sl, hε₀sl, hsl⟩ := csmp3_slope_test hP hd c hc hA20 hs hKc
  obtain ⟨ε₀nsl, hε₀nsl, hnsl⟩ := cnegU4_slope_test hP hd hA20 hs hKc
  have hF0 : (0 : ℝ) ≤ csampF2 β := Nat.cast_nonneg _
  have hκ := csmp3Kappa_pos hs
  have hoff0 : 0 < csmp3EpsOff s := by
    unfold csmp3EpsOff
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  refine ⟨min (min (min ε₀sl (1 / 100)) (min (1 / (2 * (csampF2 β + 1))) (csmp3EpsOff s)))
    (min ε₀nsl ε₀s), by positivity, fun ε hε hεle' ζ hζ hζle => ?_⟩
  have hεle := hεle'.trans (min_le_left _ _)
  have hεnsl : ε ≤ ε₀nsl := hεle'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : ε ≤ ε₀s := hεle'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεsl : ε ≤ ε₀sl := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : ε ≤ 1 / 100 := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεF' : ε ≤ 1 / (2 * (csampF2 β + 1)) :=
    hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεoff : ε ≤ csmp3EpsOff s := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεF : ε * csampF2 β ≤ 1 / 2 := by
    have h1 : ε * (2 * (csampF2 β + 1)) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hεF'; exact hεF'
    nlinarith
  obtain ⟨C, N₀tr, hC, htr⟩ := csmp2_typeII_translation β (csmp3A2 β s) (20 * csampA1 β)
    (csmp3K0 β s) s hA20 hs hKc (Ct := 1) zero_le_one
  obtain ⟨N₀aff, -, haff⟩ := csmp4_affine_typeII hP hd c hs hε hεF hε1 (A := csmp3A2 β s)
    (by omega) Bp hBp (Ca := Ca) hJ
  obtain ⟨N₀rt, hrt⟩ := csmp3_root_typeII hP hc' hε hε1 hA0 hs Lstar
  obtain ⟨N₀sl, hslN⟩ := hsl ε hε hεsl
  obtain ⟨N₀wm, hwm⟩ := csmp3_weight_mean_le_two (dimP β - 1) (csmp3A2 β s) (20 * csampA1 β)
    (csmp3K0 β s) s hA20 hs hKc
  obtain ⟨N₀DT, -, hDT⟩ := csmp4_DT_le hP hd c hε hεF hε1 Bp
  obtain ⟨N₀off, hoff⟩ := csmp4_ex_imp (fun h2 : 2 ≤ s =>
    csmp3_offset_test hP h2 hε hεoff)
  obtain ⟨N₀os, hos⟩ := csmp4_ex_imp (fun h2 : 2 ≤ s =>
    csmp3_offSep_typeII hP hd hc' h2 hε hεoff Bp hBp nS)
  obtain ⟨N₀sz, hsz⟩ := csmp4_ev_sizes s Bp hBp Ca J
  obtain ⟨N₀naff, -, hnaff⟩ := cnegT_affine_typeII hP hd (s := s) hε hεF hε1
    (A := csmp3A2 β s) (cnegT_A2_ge hP hd s) Bp (Ca := Ca) hJ
  obtain ⟨N₀nrt, hnrt⟩ := cnegU4_root_typeII hP hd hε hε1 hA0 hs Lstar
  obtain ⟨N₀nsl, hnslN⟩ := hnsl ε hε hεnsl
  obtain ⟨N₀s2, hs2⟩ := hsepε ε hε hεs
  set N₁ : ℝ := max (max (max (max N₀tr N₀aff) (max N₀rt N₀sl))
    (max (max N₀wm N₀DT) (max (max N₀off N₀os) (max N₀sz 1))))
    (max (max N₀naff N₀nrt) (max N₀nsl N₀s2)) with hN₁
  obtain ⟨hζ1, hζK⟩ := csmp3_zeta_chain hP hd s hζle
  obtain ⟨Y₀, hY₀1, hY₀⟩ := csmp3_chain_scale hζ (csmp3Tau_pos s) (csmp3Tau_le hs) hK1 hζK
    one_pos N₁ (1 + s * Ca)
  refine ⟨C, Y₀, hC, hY₀1, fun Y hY sh hng hsh hnS hLs hs1 hυ0 hυ hmB hsB hCd hCF hC1 jj hj
    hjinj M Bm hM hBm => ?_⟩
  obtain ⟨hNN₁, hN1, -, hKU, -, h2N3, hrest⟩ := hY₀ Y hY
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
  dsimp only at hng hsh hnS hLs hs1 hυ0 hυ hmB hsB hCd hCF hC1 jj hj hjinj ⊢
  subst hsh hng hnS hLs
  have hg1 : g₀ = 1 := Fin.ext (by have := g₀.isLt; simp at hg₀ ⊢; omega)
  subst hg1
  set sh : CSampLocalShape β := ⟨s', hs', 2, hngm, 1, hg₀, nS', jstar, υ, hυ0', hυ1, Lstar',
    hLs', mB, sB, Cdom, C1, CF⟩ with hshdef
  -- the pair exclusions
  obtain ⟨good₁, hgood₁, hcard₁, htr'⟩ := htr N (hge _ (by simp [hN₁])) M hM Bm
  have hrt' := hrt N (hge _ (by simp [hN₁])) υ hυ0 hυ M hN2M Bm
  let ppf : ℕ → CSmp2Poly sh := csmp4PPf sh a Bp hBp.ne' has.ne' jj Bm hBm
  let offOK : ℕ → Prop := fun n2 => 2 ≤ s' → ∀ j, j ≠ jstar →
    csmp3OffSep (c : ℝ) ε N (ppf n2) j
  let rootOK : ℕ × ℕ → Prop := fun n => csmp3RootPair (β := β) (c : ℝ) s' ε N υ Lstar'
    (fun i => (a s' : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s')
  let rootOKN : ℕ × ℕ → Prop := fun n => cnegU4RootPairN (β := β) s' ε N υ Lstar'
    (fun i => (a s' : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s')
  have hcount₂ : (((Finset.range M ×ˢ Finset.range M) \
      good₁.filter (fun n => rootOK n ∧ offOK n.2)).card : ℝ) ≤
      3 * (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) := by
    have hsub : (Finset.range M ×ˢ Finset.range M) \ good₁.filter (fun n => rootOK n ∧ offOK n.2)
        ⊆ ((Finset.range M ×ˢ Finset.range M) \ good₁) ∪
          (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)) ∪
            ((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ offOK n.2))) := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_filter]
      by_cases h1 : n ∈ good₁
      · right
        have : ¬ (rootOK n ∧ offOK n.2) := fun h => hn.2 (Finset.mem_filter.mpr ⟨h1, h⟩)
        by_cases h2 : rootOK n
        · exact Or.inr ⟨hn.1, fun h3 => this ⟨h2, h3⟩⟩
        · exact Or.inl ⟨hn.1, h2⟩
      · exact Or.inl ⟨hn.1, h1⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le ((Finset.range M ×ˢ Finset.range M) \ good₁)
      (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)) ∪
            ((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ offOK n.2)))
    have hc3 := Finset.card_union_le
      ((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n))
      ((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ offOK n.2))
    have hroot : (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) := hrt'
    have hoffc : (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ offOK n.2)).card : ℝ)
        ≤ (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) := by
      rw [csmp4_card_snd M (fun n2 => ¬ offOK n2)]
      push_cast
      rcases Nat.lt_or_ge s' 2 with hs2 | hs2
      · have : (Finset.range M).filter (fun n2 => ¬ offOK n2) = ∅ :=
          Finset.filter_false_of_mem fun n2 _ h => h (fun h' => absurd h' (by omega))
        rw [this]; simp; positivity
      · have h := hos N (hge _ (by simp [hN₁])) hs2 sh rfl rfl ppf Bm M hN2M (fun _ => rfl)
          (fun n => by simp [ppf, csmp4PPf]) (fun _ => rfl) (fun _ => rfl)
          ((ha s' le_rfl).trans hszC) (fun j => (hj j).trans hszJ) hjinj
        have h' : (((Finset.range M).filter (fun n2 => ¬ offOK n2)).card : ℝ) ≤
            M * N ^ (-(csmp3Kappa s' / 2)) := by
          refine le_trans ?_ h
          refine Nat.cast_le.mpr (Finset.card_le_card fun n2 hn2 => ?_)
          rw [Finset.mem_filter] at hn2 ⊢
          exact ⟨hn2.1, fun h3 => hn2.2 (fun _ => h3)⟩
        have hpow : N ^ (-(csmp3Kappa s' / 2)) ≤ N ^ (-(csmp3Kappa s' / 4)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        calc (M : ℝ) * ((Finset.range M).filter (fun n2 => ¬ offOK n2)).card
            ≤ M * (M * N ^ (-(csmp3Kappa s' / 2))) :=
              mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
          _ ≤ M * (M * N ^ (-(csmp3Kappa s' / 4))) := by gcongr
          _ = (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) := by ring
    have htrc : (((Finset.range M ×ˢ Finset.range M) \ good₁).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) := by
      refine hcard₁.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity))
      have : csmp3Kappa s' ≤ 1 / 2000 := csmp3Kappa_le hs
      have : (1 : ℝ) ≤ csmp3K0 β s' := by exact_mod_cast hK1
      linarith
    have : (((Finset.range M ×ˢ Finset.range M) \
        good₁.filter (fun n => rootOK n ∧ offOK n.2)).card : ℝ) ≤
        (((Finset.range M ×ˢ Finset.range M) \ good₁).card : ℝ) +
          ((((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOK n)).card : ℝ) +
          (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ offOK n.2)).card : ℝ)) := by
      exact_mod_cast hc1.trans (hc2.trans (Nat.add_le_add_left hc3 _))
    linarith
  refine ⟨(good₁.filter (fun n => rootOK n ∧ offOK n.2)).filter rootOKN,
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hgood₁, ?_, ?_⟩
  · -- counting the excluded pairs
    have hsubN : (Finset.range M ×ˢ Finset.range M) \
        (good₁.filter (fun n => rootOK n ∧ offOK n.2)).filter rootOKN ⊆
        ((Finset.range M ×ˢ Finset.range M) \ good₁.filter (fun n => rootOK n ∧ offOK n.2)) ∪
          (Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOKN n) := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      rw [Finset.mem_union, Finset.mem_sdiff]
      by_cases h1 : n ∈ good₁.filter (fun n => rootOK n ∧ offOK n.2)
      · right; exact Finset.mem_filter.mpr ⟨hn.1, fun h2 => hn.2 (Finset.mem_filter.mpr ⟨h1, h2⟩)⟩
      · left; exact ⟨hn.1, h1⟩
    have hrtN : (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOKN n)).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s' / 4)) :=
      hnrt N (hge _ (by simp [hN₁])) υ hυ0 hυ M hN2M Bm
    have hcN : (((Finset.range M ×ˢ Finset.range M) \
        (good₁.filter (fun n => rootOK n ∧ offOK n.2)).filter rootOKN).card : ℝ) ≤
        (((Finset.range M ×ˢ Finset.range M) \
          good₁.filter (fun n => rootOK n ∧ offOK n.2)).card : ℝ) +
        (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ rootOKN n)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsubN).trans (Finset.card_union_le _ _)
    linarith
  · -- the retained pairs
    intro n hn pp hpa hpB hpj hmm hD A₀ L hA₀ hL hLY
    obtain ⟨hn12, hnrootN⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnroot, hnoff⟩ := Finset.mem_filter.mp hn12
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
    have hwmean : ∀ y ∈ Jg, cupRealMean U (csmp4WII β s' N (csmp2Mult Bm n) y) ≤ 2 :=
      fun y hy => hwm N (hge _ (by simp [hN₁])) 2 le_rfl (Finset.Icc 1 s') (csampAlpha β)
        (csmp2Mult Bm n) (y : ℝ) (hJind y hy) U hKU
    have hmass2 := (htrF (fun _ => 0) (fun _ => by simp)).2
    have hpa' : ∀ l ≤ s', |(pp.a l : ℝ)| ≤ Ca := fun l hl => by rw [hpa]; exact ha l hl
    have hpint : ∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (s' + 1), pp.a l * x ^ l := by
      rw [hpa]; exact hint
    have hpas : 0 < pp.a s' := by rw [hpa]; exact has
    have hpj' : ∀ j, (pp.jj j : ℝ) ≤ J := by rw [hpj]; exact hj
    refine ⟨⟨(csmp3_mass_le_two pp A₀ L bad U Y hY0 _ hw hmass2).trans hmB, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_⟩
    · -- root test
      intro ι _
      refine csmp3_rootTest_of_pair c ε N rfl _ _ (fun i => ?_) hnroot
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
    · -- slope tests
      refine hslN N (hge _ (by simp [hN₁])) sh rfl hsB pp (Finset.Icc 1 s')
        (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩) (csmp2Mult Bm n) (fun _ => 1) (fun _ => one_ne_zero)
        (fun i => by rw [hmmeq, one_mul]) ?_ Jg hJind U hKU Y (by linarith) (by
          have h := csmp4_Jg_card A₀ L bad
          have h' : ((csmp3Jg A₀ L bad).card : ℝ) ≤ L := by exact_mod_cast h
          linarith) _ hw (fun y u => rfl)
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
    · -- offset test
      rcases Nat.lt_or_ge s' 2 with hs2 | hs2
      · have h1 : nS' = 1 := hs1 (by omega)
        subst h1
        exact csmp3_offset_trivial c ε N _ (fun j => Subsingleton.elim _ _)
      · refine hoff N (hge _ (by simp [hN₁])) hs2 c sh rfl hCd hCF pp ?_ Jg U
          (by linarith : (0 : ℝ) < Y) _ hw hwmean A₀ L ((csmp4_sq_le_pow hN1 hK2).trans hL) hLY
          (csmp3Jg_bounds) (csmp4_C1_cond hN1 h2N3 (by linarith) hQN (by linarith) hC1)
        intro j hj
        refine (csmp4_offSep_congr (c : ℝ) ε N pp (ppf n.2) (by rw [hpa]; rfl) hpB ?_ hpj j).mpr
          (hnoff hs2 j hj)
        rw [hmm 1]
        simp [ppf, csmp4PPf, csmp2Mult]
    · -- the root test at the negative labels
      intro ι _
      refine cnegU4_rootTest_of_pair ε N rfl _ _ (fun i => ?_) hnrootN
      change (pp.a s' : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ s' = _
      rw [hpa, hpB, hmm i]
    · -- the affine test at the negative heights
      intro ι hι
      have := csmp4_mass_pos pp Jg U Y hY0 _ hw ι hι
      refine hnaff N (hge _ (by simp [hN₁])) sh rfl pp hpB hD hpa' hpj'
        (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 (csmp2Atoms_u _) ?_
      change csampRowWeight 2 (dimP β - 1) s' (Finset.Icc 1 s') 1 N (csmp3A2 β s')
        (csampAlpha β) pp.mm _ _ ≠ 0
      rw [hmmeq]; exact this
    · -- the negative slope tests
      refine hnslN N (hge _ (by simp [hN₁])) (hs2 N (hge _ (by simp [hN₁]))) sh rfl hsB pp
        (Finset.Icc 1 s') (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩) (csmp2Mult Bm n) (fun _ => 1)
        (fun _ => one_ne_zero) (fun i => by rw [hmmeq, one_mul]) ?_ Jg hJind U hKU Y
        (by linarith) (by
          have h := csmp4_Jg_card A₀ L bad
          have h' : ((csmp3Jg A₀ L bad).card : ℝ) ≤ L := by exact_mod_cast h
          linarith) _ hw (fun y u => rfl)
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

end GelfondSarnak.PisotNumeration
