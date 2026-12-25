import GelfondSarnak.PisotNumeration.COstSDirMass
import GelfondSarnak.PisotNumeration.COstSOffI
import GelfondSarnak.PisotNumeration.COstSRoot
import GelfondSarnak.PisotNumeration.COstSAffine
import GelfondSarnak.PisotNumeration.CSmp3Chain
import GelfondSarnak.PisotNumeration.CSmp3Mass
import GelfondSarnak.PisotNumeration.CSmp4Scale

/-!
# Ostrowski sampling: the per-box assembly in Type I

Paper, proof of Proposition `c:ostrowski-sampling`, Type I (`g = 1`, `Y = X/m_1`), with the
parameters of Table `c:row-parameter-table`, row "Ostrowski" (`r = 1`, row vector `α`):
`N = Y^ζ` (`0 < ζ ≤ ζ_1 = τ K^{-12}`), `U = ⌊Y^{2τ}⌋`, `T = ⌈Q^{10^4}⌉`, step `B_p u`, the row
weight `𝒲` with `A_r = 20`, `K = 10^6 · 2 · (s + 25)(s+1)^3 4^s`. On a box `[A₀, A₀ + L)` with
`Y/2 ≤ A₀`, `N^{K^{11}} ≤ L ≤ Y`, row independence (from the Liouville bound for `α`) gives the
exceptional set of `c:weighted-translation` and the weighted translation with error `O(N^{-2})`,
and on the same measure of mass `𝒲(y,u)/(YU)` all four tests of `c:ostrowski-local` hold.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- `K = 10^6 · 2 · (A_r + 4 + s + 1)(s+1)^3 4^s` with `A_r = 20`. -/
def costsK (s : ℕ) : ℕ := 10 ^ 6 * (1 + 1) * (20 + 4 + s + 1) * (s + 1) ^ 3 * 4 ^ s

/-- `ζ_1 = τ K^{-12}`. -/
def costsZeta1 (s : ℕ) : ℝ := csmp3Tau s / (costsK s : ℝ) ^ 12

/-- The Type I row weight `𝒲(y, u)` (rows `α y^s`, multiplier one, `A_r = 20`). -/
def costsWI (a : ℕ → ℕ) (s : ℕ) (N : ℝ) : ℤ → ℤ → ℝ := fun y u =>
  csampRowWeight 1 1 s {s} 1 N 20 (costsAlpha a) (fun _ => (1 : ℤ)) (y : ℝ) u

/-- The admissible `ε`. -/
def costsEps0 (s : ℕ) : ℝ := min (1 / 100000) (costsEpsOff s)

theorem costsK_one_le (s : ℕ) : 1 ≤ costsK s :=
  Nat.one_le_iff_ne_zero.mpr (by unfold costsK; positivity)

theorem costsZeta1_pos (s : ℕ) : 0 < costsZeta1 s := by
  unfold costsZeta1
  have := costsK_one_le s
  have := csmp3Tau_pos s
  positivity

theorem costs_zetaK {s : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ costsZeta1 s) :
    ζ * (costsK s : ℝ) ^ 11 ≤ csmp3Tau s := by
  have hK : (1 : ℝ) ≤ costsK s := by exact_mod_cast costsK_one_le s
  have h1 : ζ * (costsK s : ℝ) ^ 12 ≤ csmp3Tau s := by
    unfold costsZeta1 at hζ1
    rwa [le_div_iff₀ (by positivity)] at hζ1
  have h2 : (costsK s : ℝ) ^ 11 ≤ (costsK s : ℝ) ^ 12 := pow_le_pow_right₀ hK (by norm_num)
  nlinarith

theorem costs_weightI_nonneg {s : ℕ} {N : ℝ} (hN : 0 < N) (y u : ℤ) : 0 ≤ costsWI a s N y u :=
  csampWeight_nonneg one_pos hN _ _ _ _

theorem costs_T_le {ε N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) (hN : 1 ≤ N)
    (h2 : 2 * N ^ (1 / 10 : ℝ) ≤ N) : 1 ≤ costlT ε N ∧ (costlT ε N : ℝ) ≤ N := by
  have hN0 : 0 < N := by linarith
  have hT : costlQ ε N ^ (10000 : ℝ) = N ^ (10000 * ε) := by
    unfold costlQ; rw [← Real.rpow_mul hN0.le]; ring_nf
  unfold costlT costcT
  rw [hT]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  have h1 : N ^ (10000 * ε) ≤ N ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have h3 : (1 : ℝ) ≤ N ^ (1 / 10 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ N ^ (10000 * ε) by positivity)
  linarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: c:ostrowski-sampling, Type I box: weighted translation and all four tests of
`c:ostrowski-local` on one measure of mass at most two. -/
theorem costs_typeI_box (hb : Bounded a A) {s : ℕ} (hs : 1 ≤ s) (Bp : ℕ) (hBp : 0 < Bp)
    {Ca J : ℝ} (hJ : 1 ≤ J) :
    ∀ ε : ℝ, 0 < ε → ε ≤ costsEps0 s → ∀ ζ : ℝ, 0 < ζ → ζ ≤ costsZeta1 s →
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ (sh : COstLShape), sh.s = s → sh.ng = 1 → (s = 1 → sh.nS = 1) → 2 ≤ sh.massBound →
      1 ≤ sh.slopeBound → 20 ≤ sh.C₁ →
    ∀ pp : COstSPoly sh, pp.Bp = Bp → (∀ l ≤ sh.s, |(pp.cf l : ℝ)| ≤ Ca) →
      (∀ j, (pp.jj j : ℝ) ≤ J) → Function.Injective pp.jj → (∀ i, 1 ≤ pp.mm i) →
      (∀ i, |(pp.mm i : ℝ)| ^ s ≤ (Y ^ ζ) ^ (1 / 1000 : ℝ)) →
    ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ → (Y ^ ζ) ^ ((costsK s : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
    ∃ bad : Finset ℤ,
      (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * (Y ^ ζ) ^ (-(10 * (costsK s : ℝ))) ∧
      (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean ⌊Y ^ (2 * csmp3Tau s)⌋₊ ⌊(Y ^ ζ) ^ 2⌋₊ (costlT ε (Y ^ ζ))
                  pp.Bp (costsWI a s (Y ^ ζ) (A₀ + n)) F (A₀ + n)‖ ≤
            C * (Y ^ ζ) ^ (-2 : ℝ)) ∧
      ∃ (hY : 0 ≤ Y) (hw : ∀ y u, 0 ≤ costsWI a s (Y ^ ζ) y u),
        OstrowskiLocalHypotheses a sh ε (Y ^ ζ)
          (costsData a pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau s)⌋₊ Y hY
            (costsWI a s (Y ^ ζ)) hw) := by
  intro ε hε hεle ζ hζ hζle
  have hε1 : ε ≤ 1 / 100000 := hεle.trans (min_le_left _ _)
  have hεoff : ε ≤ costsEpsOff s := hεle.trans (min_le_right _ _)
  have hK : 10 ^ 6 * (1 + 1) * (20 + 4 + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ costsK s := le_rfl
  have hK1 := costsK_one_le s
  have hCa0 : ∀ N : ℝ, 0 ≤ |Ca| := fun _ => abs_nonneg _
  obtain ⟨C, N₀tr, hC, htr⟩ := costs_typeI_translation hb 20 4 (costsK s) s (by norm_num) hs hK
    (Ct := 1) zero_le_one
  obtain ⟨N₀dir, hdir⟩ := costs_dir_test hb (Ar := 20) (K := costsK s) (by norm_num) hs hK ε hε hε1
  obtain ⟨N₀wm, hwm⟩ := csmp3_weight_mean_le_two 1 20 4 (costsK s) s (by norm_num) hs hK
  obtain ⟨N₀off, -, hoff⟩ : ∃ N₀ : ℝ, 1 ≤ N₀ ∧ (2 ≤ s → ∀ N : ℝ, N₀ ≤ N →
      ∀ {sh : COstLShape} (pp : COstSPoly sh),
      sh.s = s → pp.Bp = Bp → |(pp.cf sh.s : ℝ)| ≤ Ca → 1 ≤ pp.mm sh.g₀ →
      |(pp.mm sh.g₀ : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ) → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj → ∀ L : ℕ, N ^ (2 : ℝ) ≤ L → ∀ A₀ : ℤ,
      ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 → |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
        ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
          (alpha a * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ)) := by
    rcases Nat.lt_or_ge s 2 with h | h
    · exact ⟨1, le_rfl, fun h' => absurd h' (by omega)⟩
    · obtain ⟨N₀, hN₀, hW⟩ := costs_offset_weylI hb h Bp hBp.ne' (Ca := Ca) (J := J) hε hεoff
        (by linarith)
      exact ⟨N₀, hN₀, fun _ => hW⟩
  have ev := (csamp_ev_mul_le 2 (p := 1 / 10) (q := 1) (by norm_num)).and <|
    (csamp_ev_mul_le (8 * ((A : ℝ) + 1) * Bp * |Ca|) (p := 3 / 10 + 1 / 1000) (q := 1 / 2)
      (by norm_num)).and <|
    (csamp_ev_mul_le (((s : ℝ) + 1) ^ 4 * |Ca| * 48 ^ s * J ^ s) (p := 1 / 1000 - 19) (q := -4)
      (by norm_num)).and <|
    (csamp_ev_mul_le ((s : ℝ) * |Ca|) (p := 1 / 1000) (q := 1 / 100) (by norm_num)).and <|
    (csamp_ev_mul_le 4 (p := 0) (q := ε) hε).and <|
    (csamp_ev_mul_le (Bp : ℝ) (p := 0) (q := 2) (by norm_num)).and
      (eventually_ge_atTop (max (max (max N₀tr N₀dir) (max N₀wm N₀off)) 2))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ev
  obtain ⟨Y₀, hY₀1, hY₀⟩ := csmp3_chain_scale hζ (csmp3Tau_pos s) (csmp3Tau_le hs) hK1
    (costs_zetaK hζ hζle) one_pos N₁ 0
  refine ⟨C, Y₀, hC, hY₀1, fun Y hY sh hsh hng hs1 hmB hsB hC1 pp hpB ha hj hjinj hmm hmms
    A₀ L hA₀ hL hLY => ?_⟩
  obtain ⟨hNN₁, hN1, -, hKU, hUle, h2N3, hrest⟩ := hY₀ Y hY
  set N : ℝ := Y ^ ζ with hNdef
  set U : ℕ := ⌊Y ^ (2 * csmp3Tau s)⌋₊ with hUdef
  obtain ⟨eT, eR, eA, eD, eQ, eB, hNbig⟩ := hN₁ N hNN₁
  have hN0 : 0 < N := by linarith
  have hY0 : 0 ≤ Y := by
    have : (0 : ℝ) < Y ^ ζ := hN0
    by_contra h; push Not at h
    have h1 : (1 : ℝ) ≤ Y₀ := hY₀1
    linarith
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNbig
  rw [Real.rpow_zero, mul_one] at eQ eB
  rw [Real.rpow_one] at eT
  obtain ⟨hT1, hTN⟩ := costs_T_le hε hε1 hN1 eT
  have hBpN : (Bp : ℝ) ≤ N ^ 2 := by
    rw [Real.rpow_two] at eB
    exact eB
  obtain ⟨htrans, -⟩ := hrest Bp (costlT ε N) hBpN hTN
  obtain ⟨bad, hbad, hind, htrF⟩ := htr N (le_trans (le_trans (le_max_left _ _)
    (le_max_left _ _)) (le_trans (le_max_left _ _) hNbig)) Y A₀ L hL hLY U (costlT ε N) Bp hKU
    hT1 hBp hBpN hTN htrans
  have hw : ∀ y u, 0 ≤ costsWI a s N y u := costs_weightI_nonneg hN0
  refine ⟨bad, hbad, fun F hF => by rw [hpB]; exact (htrF F hF).1, hY0, hw, ?_⟩
  set Jg := csmp3Jg A₀ L bad with hJg
  have hJind : ∀ y ∈ Jg, CSampRowIndep 1 1 s {s} (costsAlpha a) (fun _ => (1 : ℤ)) N
      (costsK s) (y : ℝ) := by
    intro y hy
    obtain ⟨n, hn, hnb, rfl⟩ := csmp3Jg_mem hy
    exact hind n hn hnb
  have hwmean : ∀ y ∈ Jg, cupRealMean U (costsWI a s N y) ≤ 2 := fun y hy =>
    hwm N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) hNbig)) 1 (by norm_num) {s} (costsAlpha a)
      (fun _ => (1 : ℤ)) (y : ℝ) (hJind y hy) U hKU
  have hmass2 := (htrF (fun _ => 0) (fun _ => by simp)).2
  -- destructure the shape: one group
  obtain ⟨s', hs', ng, g₀, nS, jstar, υ, hυ0, hυ1, Lstar, hLs, mB, sB, C1⟩ := sh
  dsimp only at hsh hng hs1 hmB hsB hC1
  subst hsh
  subst hng
  have hCa : |((pp.cf s' * pp.mm g₀ ^ s' : ℤ) : ℝ)| ≤ |Ca| * N ^ (1 / 1000 : ℝ) := by
    push_cast
    rw [abs_mul, abs_pow]
    exact mul_le_mul ((ha s' le_rfl).trans (le_abs_self _)) (hmms g₀) (by positivity)
      (abs_nonneg _)
  have hQ1 : 1 < costlQ ε N := by unfold costlQ; linarith
  refine ⟨(costs_mass_le_two pp U Y hY0 A₀ L bad _ hw hmass2).trans hmB, ?_, ?_, ?_, ?_⟩
  · -- root test
    intro ι _
    refine costs_root_typeI hb pp _ _ (csmp2Atoms_u _) hε hN1 hQ1
      (fun i => congrArg pp.mm (Subsingleton.elim i g₀)) hCa ?_
    calc 8 * ((A : ℝ) + 1) * pp.Bp * (|Ca| * N ^ (1 / 1000 : ℝ)) * N ^ (3 / 10 : ℝ) =
        8 * ((A : ℝ) + 1) * Bp * |Ca| * N ^ (3 / 10 + 1 / 1000 : ℝ) := by
          rw [hpB, Real.rpow_add hN0]; ring
      _ ≤ N ^ (1 / 2 : ℝ) := eR
  · -- affine test
    intro ι hι
    refine costs_affine_typeI pp ε N _ _ (csmp2Atoms_u _) (Ar := 20) (by norm_num) hN1 hTN
      (by rw [hpB]; exact hBpN) hJ hj ha ?_ hmms (fun i i' => congrArg pp.mm
        (Subsingleton.elim i i')) (costs_mass_pos pp Jg U Y hY0 _ hw ι hι) g₀
    intro Mf hMf0 hMf
    have hJs : 0 ≤ J ^ s' := pow_nonneg (by linarith) _
    calc ((s' : ℝ) + 1) ^ 4 * (Ca * 48 ^ s' * J ^ s' * 1 * Mf * N ^ (1 - ((20 : ℕ) : ℝ)))
        ≤ ((s' : ℝ) + 1) ^ 4 * (|Ca| * 48 ^ s' * J ^ s' * 1 * N ^ (1 / 1000 : ℝ) *
            N ^ (1 - ((20 : ℕ) : ℝ))) := by
          gcongr
          · exact le_abs_self _
      _ = ((s' : ℝ) + 1) ^ 4 * |Ca| * 48 ^ s' * J ^ s' * N ^ (1 / 1000 - 19 : ℝ) := by
          rw [show (1 / 1000 - 19 : ℝ) = 1 / 1000 + (1 - ((20 : ℕ) : ℝ)) by norm_num,
            Real.rpow_add hN0]; ring
      _ ≤ N ^ (-4 : ℝ) := eA
  · -- direction tests
    have hYpos : 0 < Y := by
      have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hL
      linarith
    exact hdir N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hNbig)) _ rfl hsB (by simp) pp {s'}
      (Finset.mem_singleton_self _) (fun _ => (1 : ℤ)) (fun i => pp.mm i ^ s')
      (fun i => pow_ne_zero _ (pp.mm_ne i)) (fun i => by simp)
      (fun i => by
        push_cast
        rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
        calc (s' : ℝ) * |(pp.cf s' : ℝ)| * |(pp.mm i : ℝ)| ^ s'
            ≤ s' * |Ca| * N ^ (1 / 1000 : ℝ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left ((ha s' le_rfl).trans
                (le_abs_self _)) (Nat.cast_nonneg _)) (hmms i) (by positivity) (by positivity)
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
      have hLN2 : N ^ (2 : ℝ) ≤ L := by
        refine le_trans ?_ hL
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        have : (2 : ℝ) ≤ (costsK s' : ℝ) := by
          have : 2 ≤ costsK s' := by
            have hpos : 1 ≤ (20 + 4 + s' + 1) * (s' + 1) ^ 3 * 4 ^ s' :=
              Nat.one_le_iff_ne_zero.mpr (by positivity)
            calc 2 ≤ 10 ^ 6 * (1 + 1) * 1 := by norm_num
              _ ≤ 10 ^ 6 * (1 + 1) * ((20 + 4 + s' + 1) * (s' + 1) ^ 3 * 4 ^ s') :=
                  Nat.mul_le_mul_left _ hpos
              _ = costsK s' := by unfold costsK; ring
          exact_mod_cast this
        have : (costsK s' : ℝ) ≤ (costsK s' : ℝ) ^ 11 :=
          le_self_pow₀ (by linarith) (by norm_num)
        linarith
      refine costs_offset_test pp Jg U hYpos _ hw hwmean A₀ L hL0 hLY csmp3Jg_bounds ?_ ?_ hC1
        ?_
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
      · intro j hjs k hk hkQ
        exact hoff hs2 N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
          (le_trans (le_max_left _ _) hNbig)) pp rfl hpB (ha s' le_rfl) (hmm g₀) (hmms g₀) hj
          hjinj L hLN2 A₀ j hjs k hk hkQ

end GelfondSarnak.PisotNumeration.COst
