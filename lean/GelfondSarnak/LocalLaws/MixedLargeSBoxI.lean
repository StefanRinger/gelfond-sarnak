import GelfondSarnak.LocalLaws.MixedLargeSCopy
import GelfondSarnak.LocalLaws.MixedLargeSDir
import GelfondSarnak.LocalLaws.MixedLargeSRoot
import GelfondSarnak.PisotNumeration.COstSBoxI

/-!
# Case Z, Type I: the per-box tests

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Z, Type I (`g = 1`, `Y = X/m_1`, `N = Y^ζ`, `0 < ζ ≤ ζ_1 = τ K^{-12}`, `K = mixedK r s`):
on a box `[A₀, A₀ + L)` with `Y/2 ≤ A₀`, `N^{K^{11}} ≤ L ≤ Y`, row independence gives the
exceptional set and the weighted translation with step `B_p D_0 u` (`D_0 = ∏_a Q_a^{H_a}`) and
error `O(N^{-2})`, and on the same measure all tests of case Z hold: root tests at all upper
labels of the frame (Zeckendorf and ordinary), the affine test, the slope tests and the
original-offset tests at the Zeckendorf copies.

Modelled on `PisotNumeration.COst.costs_typeI_box` (file `PisotNumeration/COstSBoxI.lean`).

* `mixeds_ord_facts`: the ordinary parameters for `q_a ≤ N^{ε/2}`;
* `mixedsWI`: the Type I weight; `mixeds_wmean_le_two`: its mean is at most two;
* `mixeds_root_lead`: the root test with the leading coefficient `c_s m^s / B_p`;
* `mixeds_typeI_box`: the per-box statement.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Filter

/-! ## The ordinary parameters -/

/-- Paper: `cllt:mixed-translation`, case Z, "ordinary windows": for `q ≤ N^{ε/2}`,
`0 < ε ≤ 1`, `N > 1`: `W_a ≥ 1`, `Q_a ≥ 2`, `N ≤ Q_a^{H_a}`, `H_a ≤ M_a`,
`N^{L_*} ≤ Q_a^{M_a}` and `Q_a^{H_a} ≤ N^2`. -/
theorem mixeds_ord_facts {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : 1 < N)
    (hqN : (q : ℝ) ≤ N ^ (ε / 2)) {Lstar : ℝ} (hL : 1 ≤ Lstar) :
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

/-- `D_0 ≤ N^{2r}`. -/
theorem mixeds_D0_le {r : ℕ} {q : Fin r → ℕ} (hq : ∀ a, 2 ≤ q a) {ε N : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hN : 1 < N) (hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2)) :
    (mixedsD0 q ε N : ℝ) ≤ N ^ (2 * r) := by
  unfold mixedsD0
  push_cast
  calc ∏ a, (mixedsOQ (q a) ε N : ℝ) ^ mixedsOH (q a) ε N ≤ ∏ _a : Fin r, N ^ 2 := by
        gcongr with a
        exact (mixeds_ord_facts (hq a) hε hε1 hN (hqN a) le_rfl).2.2.2.2.2
    _ = N ^ (2 * r) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-! ## The Type I weight -/

/-- The Type I weight `𝒲(y, u)` at the progression `D_0 u` (rows `α y^s`, multiplier one,
`A_r = 100(s+5)`). -/
def mixedsWI (s : ℕ) (N : ℝ) (D₀ : ℕ) : ℤ → ℤ → ℝ := fun y u =>
  mixedsW 1 s {s} 1 N D₀ (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) (y : ℝ) u

theorem mixedsWI_nonneg {s : ℕ} {N : ℝ} (hN : 0 < N) (D₀ : ℕ) (y u : ℤ) :
    0 ≤ mixedsWI s N D₀ y u :=
  mixedsW_nonneg one_pos hN D₀ _ _ _ u

/-- The weight mean at a point of row independence is at most two. -/
theorem mixeds_wmean_le_two (r s : ℕ) (hs : 1 ≤ s) :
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

/-! ## The root test with the leading coefficient -/

/-- Paper: `cllt:jointroot`: the root test for the coordinate `w` with the leading
coefficient `c_s m^s / B_p`. -/
theorem mixeds_root_lead (s : ℕ) {Bp : ℕ} (hB : Bp ≠ 0) (cf m : ℤ) (hcf : cf ≠ 0)
    (hm : m ≠ 0) {Ca N υ : ℝ} (hN1 : 1 ≤ N) (hυ : υ ≤ 1 / 10)
    (hcC : |((cf * m ^ s : ℤ) : ℝ)| ≤ Ca)
    (hNC : 8 * (((1 : ℕ) : ℝ) + 1) * Bp * Ca * N ^ (3 / 10 : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (w : Fin 2 → ℝ)
    (hw : ∀ k : Fin 2 → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ υ) → |cupRow k w| ≤ 2 * N ^ (1 / 10 : ℝ) / N) :
    CUpRootTest s 1 N υ (fun k => (cf : ℝ) / Bp * (m : ℝ) ^ s * w k)
      (fun _ : Fin 1 => (cf : ℝ) / Bp * (m : ℝ) ^ s * alpha mixedZeckA) := by
  have h := mixeds_root_one mixedZeckA_bounded s hB (cf * m ^ s)
    (mul_ne_zero hcf (pow_ne_zero _ hm)) hN1 hυ hcC hNC w hw
  have e1 : (fun k => (cf : ℝ) / Bp * (m : ℝ) ^ s * w k) =
      fun k => ((cf * m ^ s : ℤ) : ℝ) / Bp * w k := by
    funext k; push_cast; ring
  have e2 : (fun _ : Fin 1 => (cf : ℝ) / Bp * (m : ℝ) ^ s * alpha mixedZeckA) =
      fun _ : Fin 1 => ((cf * m ^ s : ℤ) : ℝ) / Bp * alpha mixedZeckA := by
    funext k; push_cast; ring
  rw [e1, e2]
  exact h

/-- The constant `K + 2r` of the translation budget. -/
theorem mixeds_zetaK {r s : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ mixedsZeta1 r s) :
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

/-- The root test at a datum whose groups share the multiplier of the group `i₀`. -/
theorem mixeds_root_datum {sh : COstLShape} (pp : COstSPoly sh) (y : ℤ) (u : ℕ) (hu : 1 ≤ u)
    {N υ Ca : ℝ} (hN1 : 1 ≤ N) (hυ : υ ≤ 1 / 10) (i i₀ : Fin sh.ng) (hii : pp.mm i = pp.mm i₀)
    (hCa : |((pp.cf sh.s * pp.mm i₀ ^ sh.s : ℤ) : ℝ)| ≤ Ca)
    (hNC : 8 * (((1 : ℕ) : ℝ) + 1) * pp.Bp * Ca * N ^ (3 / 10 : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (w : Fin 2 → ℝ)
    (hw : ∀ k : Fin 2 → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ υ) → |cupRow k w| ≤ 2 * N ^ (1 / 10 : ℝ) / N) :
    CUpRootTest sh.s 1 N υ (fun m => (costsDatum mixedZeckA pp y u hu).lead i * w m)
      (fun _ : Fin 1 => (costsDatum mixedZeckA pp y u hu).lead i₀ * alpha mixedZeckA) := by
  show CUpRootTest sh.s 1 N υ (fun m => (pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s * w m)
    (fun _ : Fin 1 => (pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i₀ : ℝ) ^ sh.s * alpha mixedZeckA)
  rw [hii]
  exact mixeds_root_lead sh.s pp.Bp_pos (pp.cf sh.s) (pp.mm i₀) pp.lead_ne (pp.mm_ne i₀) hN1 hυ
    hCa hNC w hw

/-! ## The per-box statement -/

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Z, Type I box: weighted
translation with step `B_p D_0 u` and all tests of case Z on one measure of mass at most two. -/
theorem mixeds_typeI_box (r s : ℕ) (hs : 1 ≤ s) (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a)
    (Bp : ℕ) (hBp : 0 < Bp) {Ca J : ℝ} (hJ : 1 ≤ J) :
    ∀ ε : ℝ, 0 < ε → ε ≤ costsEps0 s → ∀ ζ : ℝ, 0 < ζ → ζ ≤ mixedsZeta1 r s →
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ (nS : ℕ) (zc : Finset (Fin nS)) (jstar : Fin nS), (s = 1 → ∀ j ∈ zc, j = jstar) →
    ∀ pp : COstSPoly (mixedsShF s hs 1 (Or.inl rfl) nS jstar r), pp.Bp = Bp →
      (∀ l ≤ s, |(pp.cf l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ J) → Function.Injective pp.jj →
      (∀ i, 1 ≤ pp.mm i) → (∀ i, |(pp.mm i : ℝ)| ^ s ≤ (Y ^ ζ) ^ (1 / 1000 : ℝ)) →
    ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ → (Y ^ ζ) ^ ((mixedK r s : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
    ∃ bad : Finset ℤ,
      (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * (Y ^ ζ) ^ (-(10 * (mixedK r s : ℝ))) ∧
      (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean ⌊Y ^ (2 * csmp3Tau s)⌋₊ ⌊(Y ^ ζ) ^ 2⌋₊ (costlT ε (Y ^ ζ))
                  (pp.Bp * mixedsD0 q ε (Y ^ ζ))
                  (mixedsWI s (Y ^ ζ) (mixedsD0 q ε (Y ^ ζ)) (A₀ + n)) F (A₀ + n)‖ ≤
            C * (Y ^ ζ) ^ (-2 : ℝ)) ∧
      ∃ (hY : 0 ≤ Y) (hw : ∀ y u, 0 ≤ mixedsWI s (Y ^ ζ) (mixedsD0 q ε (Y ^ ζ)) y u),
        ∀ hne, MixedLocalHypZ (mixedsSh s hs 1 (Or.inl rfl) nS zc jstar r q)
          (mixedsFr s hs 1 (Or.inl rfl) nS jstar r q ε (Y ^ ζ) hne) ε (Y ^ ζ)
          (mixedsData mixedZeckA (mixedsPPost zc q pp) (csmp3Jg A₀ L bad)
            ⌊Y ^ (2 * csmp3Tau s)⌋₊ Y hY (mixedsWI s (Y ^ ζ) (mixedsD0 q ε (Y ^ ζ))) hw
            (mixedsD0 q ε (Y ^ ζ)) (mixedsD0_pos hq ε (Y ^ ζ))) := by
  intro ε hε hεle ζ hζ hζle
  have hε1 : ε ≤ 1 / 100000 := hεle.trans (min_le_left _ _)
  have hεoff : ε ≤ costsEpsOff s := hεle.trans (min_le_right _ _)
  have hε1' : ε ≤ 1 := by linarith
  have hK1 : 1 ≤ mixedK r s := (mixeds_K_facts r s).2.1
  obtain ⟨C, N₀tr, hC, htr⟩ := mixeds_typeI_translation r s hs (Ct := 1) zero_le_one
  obtain ⟨N₀dir, hdir⟩ := mixeds_dir_test mixedZeckA_bounded r s hs ε hε hε1
  obtain ⟨N₀wm, hwm⟩ := mixeds_wmean_le_two r s hs
  obtain ⟨N₀off, -, hoff⟩ : ∃ N₀ : ℝ, 1 ≤ N₀ ∧ (2 ≤ s → ∀ N : ℝ, N₀ ≤ N →
      ∀ {sh : COstLShape} (pp : COstSPoly sh),
      sh.s = s → pp.Bp = Bp → |(pp.cf sh.s : ℝ)| ≤ Ca → 1 ≤ pp.mm sh.g₀ →
      |(pp.mm sh.g₀ : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ) → (∀ j, (pp.jj j : ℝ) ≤ J) →
      Function.Injective pp.jj → ∀ L : ℕ, N ^ (2 : ℝ) ≤ L → ∀ A₀ : ℤ,
      ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ k : ℤ, k ≠ 0 → |k| ≤ ⌈costlQ ε N ^ (9 : ℝ)⌉₊ →
        ‖intervalMean A₀ L (fun n => GelfondSarnak.e ((k : ℝ) *
          (alpha mixedZeckA * (costsOffP pp j).eval (n : ℝ))))‖ ≤ costlQ ε N ^ (-6 : ℝ)) := by
    rcases Nat.lt_or_ge s 2 with h | h
    · exact ⟨1, le_rfl, fun h' => absurd h' (by omega)⟩
    · obtain ⟨N₀, hN₀, hW⟩ := costs_offset_weylI mixedZeckA_bounded h Bp hBp.ne' (Ca := Ca)
        (J := J) hε hεoff (by linarith)
      exact ⟨N₀, hN₀, fun _ => hW⟩
  have ev := (csamp_ev_mul_le 2 (p := 1 / 10) (q := 1) (by norm_num)).and <|
    (csamp_ev_mul_le (8 * (((1 : ℕ) : ℝ) + 1) * Bp * |Ca|) (p := 3 / 10 + 1 / 1000)
      (q := 1 / 2) (by norm_num)).and <|
    (csamp_ev_mul_le (((s : ℝ) + 1) ^ 4 * |Ca| * 48 ^ s * J ^ s) (p := 1 / 1000 - 19) (q := -4)
      (by norm_num)).and <|
    (csamp_ev_mul_le ((s : ℝ) * |Ca|) (p := 1 / 1000) (q := 1 / 100) (by norm_num)).and <|
    (csamp_ev_mul_le 4 (p := 0) (q := ε) hε).and <|
    (csamp_ev_mul_le (Bp : ℝ) (p := 0) (q := 2) (by norm_num)).and <|
    (csamp_ev_mul_le (∑ a, (q a : ℝ)) (p := 0) (q := ε / 2) (by positivity)).and
      (eventually_ge_atTop (max (max (max N₀tr N₀dir) (max N₀wm N₀off)) 2))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ev
  obtain ⟨Y₀, hY₀1, hY₀⟩ := csmp3_chain_scale hζ (csmp3Tau_pos s) (csmp3Tau_le hs)
    (K := mixedK r s + 2 * r) (by omega) (mixeds_zetaK hζ hζle) one_pos N₁ 0
  refine ⟨C, Y₀, hC, hY₀1, fun Y hY nS zc jstar hzc1 pp hpB ha hj hjinj hmm hmms
    A₀ L hA₀ hL hLY => ?_⟩
  obtain ⟨hNN₁, hN1, -, hKU', -, h2N3, hrest⟩ := hY₀ Y hY
  set N : ℝ := Y ^ ζ with hNdef
  set U : ℕ := ⌊Y ^ (2 * csmp3Tau s)⌋₊ with hUdef
  obtain ⟨eT, eR, eA, eD, eQ, eB, eq, hNbig⟩ := hN₁ N hNN₁
  have hN0 : 0 < N := by linarith
  have hY0 : 0 ≤ Y := by
    have : (0 : ℝ) < Y ^ ζ := hN0
    by_contra h; push Not at h
    have h1 : (1 : ℝ) ≤ Y₀ := hY₀1
    linarith
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNbig
  have hN1' : 1 < N := by linarith
  rw [Real.rpow_zero, mul_one] at eQ eB eq
  rw [Real.rpow_one] at eT
  obtain ⟨hT1, hTN⟩ := costs_T_le hε hε1 hN1 eT
  have hBpN : (Bp : ℝ) ≤ N ^ 2 := by
    rw [Real.rpow_two] at eB
    exact eB
  have hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2) := fun a =>
    le_trans (Finset.single_le_sum (fun b _ => Nat.cast_nonneg (q b)) (Finset.mem_univ a)) eq
  set D₀ := mixedsD0 q ε N with hD₀def
  have hD₀1 : 1 ≤ D₀ := mixedsD0_pos hq ε N
  have hD₀N : (D₀ : ℝ) ≤ N ^ (2 * r) := mixeds_D0_le hq hε hε1' hN1' hqN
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
  obtain ⟨bad, hbad, hind, htrF⟩ := htr N (le_trans (le_trans (le_max_left _ _)
    (le_max_left _ _)) (le_trans (le_max_left _ _) hNbig)) Y A₀ L hL hLY U (costlT ε N) Bp D₀
    hKU hT1 hBpN hTN hD₀1 hD₀N' htrans
  have hw : ∀ y u, 0 ≤ mixedsWI s N D₀ y u := fun y u => mixedsWI_nonneg hN0 D₀ y u
  refine ⟨bad, hbad, fun F hF => by rw [hpB]; exact (htrF F hF).1, hY0, hw, fun hne => ?_⟩
  set Jg := csmp3Jg A₀ L bad with hJg
  have hJind : ∀ y ∈ Jg, CSampRowIndep 1 1 s {s} (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) N
      (mixedK r s) (y : ℝ) := by
    intro y hy
    obtain ⟨n, hn, hnb, rfl⟩ := csmp3Jg_mem hy
    exact hind n hn hnb
  have hwmean : ∀ y ∈ Jg, cupRealMean U (mixedsWI s N D₀ y) ≤ 2 := fun y hy =>
    hwm N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) hNbig)) 1 (by norm_num) {s} (costsAlpha mixedZeckA)
      (fun _ => (1 : ℤ)) (y : ℝ) (hJind y hy) D₀ hD₀1 hD₀N' U hKU
  have hmass2 := (htrF (fun _ => 0) (fun _ => by simp)).2
  have hYpos : 0 < Y := by
    have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hL
    linarith
  have hQ1 : 1 < costlQ ε N := by unfold costlQ; linarith
  have hng1 : (mixedsShF s hs 1 (Or.inl rfl) nS jstar r).ng = 1 := rfl
  have hsub : ∀ i i' : Fin (mixedsShF s hs 1 (Or.inl rfl) nS jstar r).ng, i = i' := fun i i' =>
    Fin.ext (by have h1 : (i : ℕ) < 1 := i.2; have h2 : (i' : ℕ) < 1 := i'.2; omega)
  have hCa : ∀ i, |((pp.cf s * pp.mm i ^ s : ℤ) : ℝ)| ≤ |Ca| * N ^ (1 / 1000 : ℝ) := by
    intro i
    push_cast
    rw [abs_mul, abs_pow]
    exact mul_le_mul ((ha s le_rfl).trans (le_abs_self _)) (hmms i) (by positivity)
      (abs_nonneg _)
  have hNC : 8 * (((1 : ℕ) : ℝ) + 1) * pp.Bp * (|Ca| * N ^ (1 / 1000 : ℝ)) *
      N ^ (3 / 10 : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
    calc 8 * (((1 : ℕ) : ℝ) + 1) * pp.Bp * (|Ca| * N ^ (1 / 1000 : ℝ)) * N ^ (3 / 10 : ℝ) =
        8 * (((1 : ℕ) : ℝ) + 1) * Bp * |Ca| * N ^ (3 / 10 + 1 / 1000 : ℝ) := by
          rw [hpB, Real.rpow_add hN0]; ring
      _ ≤ N ^ (1 / 2 : ℝ) := eR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- mass
    exact costs_mass_le_two (a := mixedZeckA) (mixedsPPost zc q pp) U Y hY0 A₀ L bad _ hw hmass2
  · -- root tests at all upper labels
    intro ι _ b
    have hwb : ∀ k : Fin 2 → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ (min (1 / 10 : ℝ) (costsKappa s / 8))) →
        |cupRow k ((mixedsFr s hs 1 (Or.inl rfl) nS jstar r q ε N hne).v b)| ≤
          2 * N ^ (1 / 10 : ℝ) / N := by
      intro k hk
      rcases b with b | b
      · exact costs_bdot_small mixedZeckA_bounded hε hN1 hQ1
          (by omega : costlH ε < costlH ε + 1 + (b.2 : ℕ)) (min_le_left _ _) k hk
      · have hf := mixeds_ord_facts (hq b.2.1) hε hε1' hN1' (hqN b.2.1)
          (Lstar := mixedsLstar r s) (by have := mixedsLstar_ge r s; linarith)
        have hQ1' : (1 : ℝ) ≤ (mixedsOQ (q b.2.1) ε N : ℝ) := by
          exact_mod_cast (show 1 ≤ mixedsOQ (q b.2.1) ε N by omega)
        refine mixeds_ordV_small hN1 (min_le_left _ _) ?_ k hk
        exact hf.2.2.1.trans (pow_le_pow_right₀ hQ1' (by unfold mixedsOU; omega))
    exact mixeds_root_datum (mixedsPPost zc q pp) (csmp2Atom Jg U ι).1.1
      (D₀ * (csmp2Atom Jg U ι).1.2) (Nat.mul_pos hD₀1 (csmp2Atoms_u (csmp2Atom Jg U ι))) hN1
      (min_le_left _ _) ((mixedsFr s hs 1 (Or.inl rfl) nS jstar r q ε N hne).grp b)
      (mixedsSh s hs 1 (Or.inl rfl) nS zc jstar r q).g₀ (congrArg pp.mm (hsub _ _))
      (hCa _) hNC _ hwb
  · -- affine test
    intro ι hι
    have hW := mixeds_mass_pos mixedZeckA (mixedsPPost zc q pp) Jg U Y hY0 _ hw D₀ hD₀1 ι hι
    refine costs_affine_typeI (mixedsPPost zc q pp) ε N (csmp2Atom Jg U ι).1.1
      (D₀ * (csmp2Atom Jg U ι).1.2) (Nat.mul_pos hD₀1 (csmp2Atoms_u (csmp2Atom Jg U ι)))
      (Ar := 100 * (s + 5)) (by omega)
      hN1 hTN (by rw [show (mixedsPPost zc q pp).Bp = pp.Bp from rfl, hpB]; exact hBpN) hJ hj
      ha ?_ hmms (fun i i' => congrArg pp.mm (hsub i i')) ?_
      (mixedsSh s hs 1 (Or.inl rfl) nS zc jstar r q).g₀
    · intro Mf hMf0 hMf
      have hJs : 0 ≤ J ^ s := pow_nonneg (by linarith) _
      have hAr : N ^ (1 - ((100 * (s + 5) : ℕ) : ℝ)) ≤ N ^ (1 - ((20 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; nlinarith)
      calc ((s : ℝ) + 1) ^ 4 * (Ca * 48 ^ s * J ^ s * 1 * Mf *
            N ^ (1 - ((100 * (s + 5) : ℕ) : ℝ)))
          ≤ ((s : ℝ) + 1) ^ 4 * (|Ca| * 48 ^ s * J ^ s * 1 * N ^ (1 / 1000 : ℝ) *
              N ^ (1 - ((20 : ℕ) : ℝ))) := by
            gcongr
            · exact le_abs_self _
        _ = ((s : ℝ) + 1) ^ 4 * |Ca| * 48 ^ s * J ^ s * N ^ (1 / 1000 - 19 : ℝ) := by
            rw [show (1 / 1000 - 19 : ℝ) = 1 / 1000 + (1 - ((20 : ℕ) : ℝ)) by norm_num,
              Real.rpow_add hN0]; ring
        _ ≤ N ^ (-4 : ℝ) := eA
    · have e : (((D₀ * (csmp2Atom Jg U ι).1.2 : ℕ) : ℤ)) =
          (D₀ : ℤ) * (((csmp2Atom Jg U ι).1.2 : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      exact hW
  · -- slope tests
    exact hdir N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hNbig)) _ rfl (le_of_eq rfl) (show 1 ≤ 2 by norm_num)
      (mixedsPPost zc q pp) {s} (Finset.mem_singleton_self _) (fun _ => (1 : ℤ))
      (fun i => pp.mm i ^ s) (fun i => pow_ne_zero _ (pp.mm_ne i))
      (fun i => by simp only [one_pow, mul_one]; rfl)
      (fun i => by
        push_cast
        rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
        calc (s : ℝ) * |(pp.cf s : ℝ)| * |(pp.mm i : ℝ)| ^ s
            ≤ s * |Ca| * N ^ (1 / 1000 : ℝ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left ((ha s le_rfl).trans
                (le_abs_self _)) (Nat.cast_nonneg _)) (hmms i) (by positivity) (by positivity)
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
      have hLN2 : N ^ (2 : ℝ) ≤ L := by
        refine le_trans ?_ hL
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        have h2K : (2 : ℝ) ≤ (mixedK r s : ℝ) := by
          have : 2 ≤ mixedK r s := by
            have := (mixeds_K_facts r s).2.2
            have h1 : 1 ≤ (s + 1) ^ 3 * 4 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
            nlinarith
          exact_mod_cast this
        have : (mixedK r s : ℝ) ≤ (mixedK r s : ℝ) ^ 11 :=
          le_self_pow₀ (by linarith) (by norm_num)
        linarith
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
      exact costs_offset_test (mixedsPPost zc q pp) Jg U hYpos _ hw hwmean A₀ L hL0 hLY
        csmp3Jg_bounds eQ hMY (le_of_eq rfl)
        (fun j' hj' k hk hkQ => hoff hs2 N (le_trans (le_trans (le_max_right _ _)
          (le_max_right _ _)) (le_trans (le_max_left _ _) hNbig)) (mixedsPPost zc q pp) rfl hpB
          (ha s le_rfl) (hmm _) (hmms _) hj hjinj L hLN2 A₀ j' hj' k hk hkQ)
        j hjs b ℓ hℓ0 hℓ1

end GelfondSarnak.LocalLaws
