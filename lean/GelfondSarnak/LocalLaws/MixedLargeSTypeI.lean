import GelfondSarnak.LocalLaws.MixedLargeSBoxI
import GelfondSarnak.PisotNumeration.COstSTypeIm

/-!
# Case Z, Type I: one long box

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Z, Type I (`g = 1`, `1 ≤ m_1 ≤ X^{2b}`, `Y = X/m_1`, `N = Y^{ζ_1}`): on a long box
`[A₀, A₀ + L)` of an interval `J ⊆ [Y, 2Y)` the weighted translation with step `B_p D_0 u`,
the tests (`mixeds_typeI_box`), the grid readings of the Zeckendorf upper windows
`H < r ≤ J_t` (`Q^{J_t} ≤ X^s Y^{-1/100} < Q^{J_t+1}`), the exact ordinary readings (all values
are below `N^{L_*} ≤ Q_a^{M_a}`) and the constant high words give the representation with error
`O(Y^{-ζ_1 ε})`.

Modelled on `PisotNumeration.COst.costs_typeI_long` (file `PisotNumeration/COstSTypeI.lean`).

* `mixeds_zeta_facts`, `mixedsLstar_zeta`: the exponent facts;
* `mixeds_frameOK_cs`: the frame of case Z satisfies the hypotheses of `c:upper-tree` with the
  constants `mixedsCS`;
* `mixedsBoxI`: the conclusion of `mixeds_typeI_box` for fixed constants;
* `mixeds_typeI_long`: one long box represented on `J`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Filter

/-- `ζ_1 (K + 2r + 3) ≤ τ`, `ζ_1 ≤ τ`. -/
theorem mixeds_zeta_facts (r s : ℕ) :
    mixedsZeta1 r s * (((mixedK r s + 2 * r : ℕ) : ℝ) + 3) ≤ csmp3Tau s ∧
      mixedsZeta1 r s ≤ csmp3Tau s := by
  have hK1 : 1 ≤ mixedK r s := (mixeds_K_facts r s).2.1
  have hK2 : 2 * r + 3 ≤ 3 * mixedK r s := by
    unfold mixedK
    have : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have h6 : s + r + 1 ≤ (s + r + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    nlinarith
  have hK3 : 4 ≤ mixedK r s := by
    unfold mixedK
    have : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ (s + r + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hKr : (1 : ℝ) ≤ mixedK r s := by exact_mod_cast hK1
  have hKp : (0 : ℝ) < (mixedK r s : ℝ) ^ 12 := by positivity
  have hζ : mixedsZeta1 r s * (mixedK r s : ℝ) ^ 12 = csmp3Tau s := by
    unfold mixedsZeta1; field_simp
  have hζ0 := mixedsZeta1_pos r s
  have hb : ((mixedK r s + 2 * r : ℕ) : ℝ) + 3 ≤ (mixedK r s : ℝ) ^ 12 := by
    have h1 : ((mixedK r s + 2 * r : ℕ) : ℝ) + 3 ≤ 4 * (mixedK r s : ℝ) := by
      have : mixedK r s + 2 * r + 3 ≤ 4 * mixedK r s := by omega
      exact_mod_cast this
    have h4 : (4 : ℝ) ≤ mixedK r s := by exact_mod_cast hK3
    have h2 : 4 * (mixedK r s : ℝ) ≤ (mixedK r s : ℝ) * (mixedK r s : ℝ) ^ 11 := by
      have : (4 : ℝ) ≤ (mixedK r s : ℝ) ^ 11 := h4.trans (le_self_pow₀ hKr (by norm_num))
      nlinarith
    calc ((mixedK r s + 2 * r : ℕ) : ℝ) + 3 ≤ 4 * (mixedK r s : ℝ) := h1
      _ ≤ (mixedK r s : ℝ) * (mixedK r s : ℝ) ^ 11 := h2
      _ = (mixedK r s : ℝ) ^ 12 := by ring
  constructor
  · calc mixedsZeta1 r s * (((mixedK r s + 2 * r : ℕ) : ℝ) + 3)
        ≤ mixedsZeta1 r s * (mixedK r s : ℝ) ^ 12 := mul_le_mul_of_nonneg_left hb hζ0.le
      _ = csmp3Tau s := hζ
  · calc mixedsZeta1 r s = mixedsZeta1 r s * 1 := (mul_one _).symm
      _ ≤ mixedsZeta1 r s * (mixedK r s : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hKr) hζ0.le
      _ = csmp3Tau s := hζ

/-- `2(s + 2) ≤ L_* ζ_1`. -/
theorem mixedsLstar_zeta (r s : ℕ) : 2 * ((s : ℝ) + 2) ≤ mixedsLstar r s * mixedsZeta1 r s := by
  have hζ0 := mixedsZeta1_pos r s
  have h1 : 2 * ((s : ℝ) + 2) / mixedsZeta1 r s ≤ mixedsLstar r s := by
    unfold mixedsLstar
    have := le_max_left (2 * ((s : ℝ) + 2) / mixedsZeta1 r s)
      (((s : ℝ) + 3) / (mixedsBexp r s * mixedsZeta2 r s))
    linarith
  rwa [div_le_iff₀ hζ0] at h1

/-- Paper: `cllt:jointtree`, case Z: the frame of case Z satisfies the hypotheses of
`c:upper-tree` with the constants `mixedsCS` (band hypothesis of `COst` at the Zeckendorf labels,
diagonal bands at the ordinary labels). -/
theorem mixeds_frameOK_cs {s : ℕ} (hs : 1 ≤ s) {ng : ℕ} (hng : ng = 1 ∨ ng = 2) {nS : ℕ}
    (jstar : Fin nS) {r : ℕ} (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a) {ε N : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hN : 1 < N) (hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2))
    (hne : 0 < costlUpperCount (mixedsShF s hs ng hng nS jstar r) ε) :
    MixedFrameOK (mixedsFr s hs ng hng nS jstar r q ε N hne) N (costlQ ε N) ε
      (mixedsCS r s hs q).C₀ (mixedsCS r s hs q).CA (mixedsCS r s hs q).cgrid
      (mixedsCS r s hs q).Lb := by
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < costlQ ε N := by unfold costlQ; exact Real.one_lt_rpow hN hε
  have hspec := Classical.choose_spec (costl_band 1)
  set sh := mixedsShF s hs ng hng nS jstar r with hsh
  have hM : (costlM sh.Lstar ε : ℝ) ≤ sh.Lstar / ε + 1 :=
    (Nat.ceil_lt_add_one (by have := mixedsLstar_ge r s; positivity)).le
  have hZht : ∀ k : Fin (costlUpperCount sh ε), ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤
      (r + 1) * (sh.Lstar + 1) := by
    intro k
    have hk : (k : ℕ) < costlM sh.Lstar ε - costlH ε := k.2
    have hle : costlH ε + 1 + (k : ℕ) ≤ costlM sh.Lstar ε := by omega
    have : ((costlH ε + 1 + k : ℕ) : ℝ) ≤ sh.Lstar / ε + 1 := (Nat.cast_le.mpr hle).trans hM
    calc ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤ ε * (sh.Lstar / ε + 1) :=
          mul_le_mul_of_nonneg_left this hε.le
      _ = sh.Lstar + ε := by field_simp
      _ ≤ 1 * (sh.Lstar + 1) := by linarith
      _ ≤ (r + 1) * (sh.Lstar + 1) := by
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          have : (0 : ℝ) ≤ sh.Lstar + 1 := by
            have := mixedsLstar_ge r s; show (0 : ℝ) ≤ mixedsLstar r s + 1; linarith
          nlinarith
  exact mixeds_frameOK sh (by show ng ≤ 2; omega) r q hq hε hε1
    hN hqN (mixedsLstar_ge r s)
    (fun Lb _ => mixeds_band_mono (hspec.2 mixedZeckA mixedZeckA_bounded _ ε N _ hε hQ1 hN.le hZht)
      hN0.le (by linarith) (le_max_left _ _) le_rfl) mixedsCA_ge

/-- The conclusion of `mixeds_typeI_box` for fixed constants `C`, `Y₀`. -/
def mixedsBoxI (r s : ℕ) (hs : 1 ≤ s) (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a) (Bp : ℕ)
    (Ca J ε ζ C Y₀ : ℝ) :
    Prop :=
  ∀ Y : ℝ, Y₀ ≤ Y →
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
            (mixedsD0 q ε (Y ^ ζ)) (mixedsD0_pos hq ε (Y ^ ζ)))

end GelfondSarnak.LocalLaws
