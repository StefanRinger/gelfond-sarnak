import GelfondSarnak.PisotNumeration.CSmp4BoxI
import GelfondSarnak.PisotNumeration.CNegUBoxI
import GelfondSarnak.PisotNumeration.CXFnbSlope
import GelfondSarnak.PisotNumeration.CXFnbRootI

/-!
# The Type I box with the negative target

Paper, proof of Lemma `c:negative-window`, "Arithmetic root and slope tests", on the Type I
boxes of Proposition `c:arithmetic-sampling` (case (B), `g = 1`, one copy): the analogue of
`cnegU4_typeI_box` for `CXFnwLocalHyp`. On an interval `[A₀, A₀ + L)` we get the exceptional
set of `c:weighted-translation`, the translation identity with error `O(N^{−2})`, and on the
same measure the tests of `CXFnwLocalHyp`: mass, affine test (`csmp4_affine_typeI`), negative
affine test (`cnegT_affine_typeI`), the root test with the negative target
(`cxfnb_root_typeI`, for `υ ≤ υ₀`) and the slope tests with the negative target off a set of
mass `≤ slopeBound · Q^{−1}` (`cxfnb_slope_test`). The last needs the opposite-side rows
(`CXFnwSepOppAtScale`), a hypothesis here; the offset test is vacuous for one copy.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:negative-window on the Type I box of c:arithmetic-sampling (case (B)):
weighted translation and the tests `CXFnwLocalHyp` with one copy on one positive measure of mass
at most two, for `υ ≤ υ₀`, given c:negative-frequency (`hF`) and the opposite-side rows. -/
theorem cxfnb_typeI_box (hP : IsPisot β) (hd : 2 ≤ dimP β) (hF : CXFnbFreq β)
    (hopp : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CXFnwSepOppAtScale β ε N) :
    ∃ υ₀ : ℝ, 0 < υ₀ ∧ ∀ {s : ℕ} (hs : 1 ≤ s) (Bp : ℕ) (hBp : 0 < Bp) {Ca J : ℝ} (hJ : 1 ≤ J),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ζ : ℝ, 0 < ζ → ζ ≤ csmp3Zeta1 β s →
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ (sh : CSampLocalShape β), sh.s = s → sh.ng = 1 → sh.nS = 1 →
      (dimP β : ℝ) * sh.υ ≤ 1 / 100 → sh.υ ≤ υ₀ → 2 ≤ sh.massBound → 1 ≤ sh.slopeBound →
    ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
      pp.Dst = pp.Bp * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε (Y ^ ζ)) →
      (∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj →
      (∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), pp.a l * x ^ l) →
      0 < pp.a sh.s → (∀ i, 1 ≤ pp.mm i) →
      (∀ i, |(pp.mm i : ℝ)| ^ s ≤ (Y ^ ζ) ^ (1 / 1000 : ℝ)) →
    ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ → (Y ^ ζ) ^ ((csmp3K0 β s : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
    ∃ bad : Finset ℤ,
      (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * (Y ^ ζ) ^ (-(10 * (csmp3K0 β s : ℝ))) ∧
      (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean ⌊Y ^ (2 * csmp3Tau s)⌋₊ ⌊(Y ^ ζ) ^ 2⌋₊ (csampT β ε (Y ^ ζ))
                  pp.Dst (csmp4WI β s (Y ^ ζ) (A₀ + n)) F (A₀ + n)‖ ≤
            C * (Y ^ ζ) ^ (-2 : ℝ)) ∧
      ∃ (hY : 0 ≤ Y) (hw : ∀ y u, 0 ≤ csmp4WI β s (Y ^ ζ) y u),
        CXFnwLocalHyp sh ε (Y ^ ζ)
          (csmp2Data pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau s)⌋₊ Y hY
            (csmp4WI β s (Y ^ ζ)) hw) := by
  obtain ⟨υ₀, hυ₀, hrt₀⟩ := cxfnb_root_typeI hP hd hF
  refine ⟨υ₀, hυ₀, fun {s} hs Bp hBp {Ca J} hJ => ?_⟩
  classical
  set c : Fld β := 1 with hcdef
  have hc : c ≠ 0 := one_ne_zero
  have hc' : (c : ℝ) ≠ 0 := fun h => hc (by exact_mod_cast h)
  obtain ⟨ε₀s, hε₀s, hsepε⟩ := hopp
  obtain ⟨hA20, hK1, hKc⟩ := csmp3_chain_AK hP hd s
  have hK2 : 2 ≤ csmp3K0 β s := csmp4_two_le_K hKc
  obtain ⟨ε₀nsl, hε₀nsl, hnsl⟩ := cxfnb_slope_test hP hd hA20 hs hKc
  have hF0 : (0 : ℝ) ≤ csampF2 β := Nat.cast_nonneg _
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
  obtain ⟨C, N₀tr, hC, htr⟩ := csamp_typeI_translation β (csmp3A2 β s) (20 * csampA1 β)
    (csmp3K0 β s) s hA20 hs hKc (Ct := 1) zero_le_one
  obtain ⟨N₀aff, -, haff⟩ := csmp4_affine_typeI hP hd c hs hε hεF hε1 (A := csmp3A2 β s)
    (by omega) Bp hBp (Ca := Ca) hJ
  obtain ⟨N₀rt, hrt⟩ := hrt₀ ε hε hε1 Bp hBp
  obtain ⟨N₀DT, -, hDT⟩ := csmp4_DT_le hP hd c hε hεF hε1 Bp
  obtain ⟨N₀sz, hsz⟩ := csmp4_ev_sizes s Bp hBp Ca J
  obtain ⟨N₀naff, -, hnaff⟩ := cnegT_affine_typeI hP hd (s := s) hε hεF hε1
    (A := csmp3A2 β s) (cnegT_A2_ge hP hd s) Bp (Ca := Ca) hJ
  obtain ⟨N₀nsl, hnslN⟩ := hnsl ε hε hεnsl
  obtain ⟨N₀s2, hs2⟩ := hsepε ε hε hεs
  set N₁ : ℝ := max (max (max N₀tr N₀aff) (max N₀rt N₀DT))
    (max (max N₀sz 1) (max N₀naff (max N₀nsl N₀s2))) with hN₁
  obtain ⟨hζ1, hζK⟩ := csmp3_zeta_chain hP hd s hζle
  obtain ⟨Y₀, hY₀1, hY₀⟩ := csmp3_chain_scale hζ (csmp3Tau_pos s) (csmp3Tau_le hs) hK1 hζK
    one_pos N₁ (1 + s * Ca)
  refine ⟨C, Y₀, hC, hY₀1, fun Y hY sh hsh hng hs1 hυ hυυ₀ hmB hsB pp hpB hD ha hj
    hjinj hint has hmm hmms A₀ L hA₀ hL hLY => ?_⟩
  obtain ⟨hNN₁, hN1, -, hKU, -, h2N3, hrest⟩ := hY₀ Y hY
  set N : ℝ := Y ^ ζ with hNdef
  set U : ℕ := ⌊Y ^ (2 * csmp3Tau s)⌋₊ with hUdef
  have hge : ∀ x : ℝ, x ≤ N₁ → x ≤ N := fun x hx => hx.trans hNN₁
  have hN0 : 0 < N := by linarith
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨hT1, hTle, hDle', hQ1, hQN⟩ := hDT N (hge _ (by simp [hN₁]))
  have hDle : (pp.Dst : ℝ) ≤ N ^ 2 := by rw [hD, hpB]; exact hDle'
  obtain ⟨htrans, hcont⟩ := hrest pp.Dst (csampT β ε N) hDle hTle
  obtain ⟨bad, hbad, hind, htrF⟩ := htr N (hge _ (by simp [hN₁])) Y A₀ L hL hLY U
    (csampT β ε N) pp.Dst hKU hT1 pp.Dst_pos hDle hTle htrans
  obtain ⟨hszC, hszJ, hszS⟩ := hsz N (hge _ (by simp [hN₁]))
  have hw : ∀ y u, 0 ≤ csmp4WI β s N y u := csmp4WI_nonneg hN0
  refine ⟨bad, hbad, fun F hF => (htrF F hF).1, hY0, hw, ?_⟩
  -- the retained sample points: row independence and the mean weight
  set Jg := csmp3Jg A₀ L bad with hJg
  have hJind : ∀ y ∈ Jg, CSampRowIndep 1 (dimP β - 1) s {s} (csampAlpha β) (fun _ => (1 : ℤ))
      N (csmp3K0 β s) (y : ℝ) := by
    intro y hy
    obtain ⟨n, hn, hnb, rfl⟩ := csmp3Jg_mem hy
    exact hind n hn hnb
  have hmass2 := (htrF (fun _ => 0) (fun _ => by simp)).2
  -- destructure the shape: one group
  obtain ⟨s', hs', ng, hngm, g₀, hg₀, nS, jstar, υ, hυ0, hυ1, Lstar, hLs, mB, sB, Cdom, C1,
    CF⟩ := sh
  dsimp only at hsh hng hs1 hυ hυυ₀ hmB hsB
  subst hsh
  subst hng
  subst hs1
  have hasz : |((pp.a s' : ℤ) : ℝ)| ≤ Bp * N ^ (1 / 1000 : ℝ) := (ha s' le_rfl).trans hszC
  refine ⟨(csmp3_mass_le_two pp A₀ L bad U Y hY0 _ hw hmass2).trans hmB, ?_, ?_, ?_, ?_, ?_⟩
  · -- the root test with the negative target
    intro ι _
    exact hrt N (hge _ (by simp [hN₁])) _ rfl hυυ₀ hυ pp hpB hasz (hmms _)
      (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 (csmp2Atoms_u _)
  · -- affine test
    intro ι hι
    obtain ⟨hyJ, hu1, huU⟩ := csmp4_atom_mem Jg U ι
    refine haff N (hge _ (by simp [hN₁])) _ rfl pp hpB hD ha hj hint has hmm hmms
      (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 (csmp2Atoms_u _) ?_
      (csmp4_mass_pos pp Jg U Y hY0 _ hw ι hι)
    have h1 := hcont _ huU
    have h2 := (csmp3Jg_bounds _ hyJ).1
    have h3 : Y / 2 ≤ ((csmp2Atom Jg U ι).1.1 : ℝ) := hA₀.trans (by exact_mod_cast h2)
    push_cast at h1 ⊢
    linarith
  · -- the affine test at the negative heights
    intro ι hι
    exact hnaff N (hge _ (by simp [hN₁])) _ rfl pp hpB hD ha hj hmms (csmp2Atom Jg U ι).1.1
      (csmp2Atom Jg U ι).1.2 (csmp2Atoms_u _) (csmp4_mass_pos pp Jg U Y hY0 _ hw ι hι)
  · -- the slope tests with the negative target
    refine hnslN N (hge _ (by simp [hN₁])) (hs2 N (hge _ (by simp [hN₁]))) _ rfl hsB pp {s'}
      (Finset.mem_singleton_self _) (fun _ => (1 : ℤ)) (fun i => pp.mm i ^ s')
      (fun i => pow_ne_zero _ (pp.mm_ne i)) (fun i => by simp) ?_ Jg hJind U hKU Y
      (by linarith)
      (by
        have h := csmp4_Jg_card A₀ L bad
        have h' : ((csmp3Jg A₀ L bad).card : ℝ) ≤ L := by exact_mod_cast h
        linarith)
      _ hw (fun y u => rfl)
    intro i
    have hm := hmms i
    have has' := ha s' le_rfl
    push_cast
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (s' : ℝ) * |(pp.a s' : ℝ)| * |(pp.mm i : ℝ)| ^ s'
        ≤ s' * |Ca| * N ^ (1 / 1000 : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (has'.trans (le_abs_self _))
            (Nat.cast_nonneg _)) hm (by positivity) (by positivity)
      _ ≤ N ^ (1 / 100 : ℝ) := hszS
  · -- the offset test is vacuous for one copy
    intro j hj
    have hj1 := j.2
    have hj2 := jstar.2
    exact absurd (Fin.ext (by dsimp only at hj1 hj2 ⊢; omega)) hj

end GelfondSarnak.PisotNumeration
