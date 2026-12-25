import GelfondSarnak.LocalLaws.MixedLargeQSLongB
import GelfondSarnak.LocalLaws.MixedLargeQA
import GelfondSarnak.LocalLaws.MixedLargeQTMain

/-!
# Mixed character bounds, case Q, Type I: one long box

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Q, Type I (`g = 1`, multiplier `m_1`, `Y = X/m_1`): on a long box `[A₀, A₀ + L)` of an
interval `J ⊂ [Y, 2Y)` (`L ≥ Y^{1−c'}`, at most one point of `J` outside the box) the weighted
translation with step `B_p D_0 u` (`U = ⌈N^{K^{11}}⌉`), the tests of case Q
(`mixedQ_hyp_typeI`), the grid readings of the Zeckendorf upper windows `H_z < r ≤ J_z`
(`Q^{J_z} ≤ X^s Y^{-1/100} < Q^{J_z+1}`), the exact ordinary readings (all values are below
`N^{L_*} ≤ Q^{J_top}`), the smoothing of the lower Zeckendorf functions (arcs of radius
`N^{-A_*}`) and the constant Zeckendorf high words give the representation of the box sum with
an explicit error.

Modelled on `PisotNumeration.COst.costs_typeI_long` (file `PisotNumeration/COstSTypeI.lean`).

* `mixedQ_Mb_le`, `mixedQ_D0_le_Mb`: `D_0 ≤ M_b ≤ Q^{s+2} N^{s+1}`;
* `MixedQTransI`, `MixedQGB`, `MixedQSmB`, `MixedQMR`, `MixedQSlI`: the bodies of the
  translation, the grid-bad count, the smoothing count, the weight mean and the slope mass
  statement (after their constants);
* `mixedQ_typeI_long`: one long box.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ## `D_0` and `M_b` -/

/-- `M_b = Q^{H_1} ≤ Q^{s+2} N^{s+1}`. -/
theorem mixedQ_Mb_le {q s : ℕ} {ε N : ℝ} (hε : 0 < ε) (hsc : MixedQScaleOK q ε N) :
    (mixedQMb q s ε N : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ (s + 2) * N ^ ((s : ℝ) + 1) := by
  set Q : ℝ := (mixedQRadix q ε N : ℝ) with hQd
  have hQ1 : 1 ≤ Q := hsc.Q_gt.le
  have hN1 : 1 ≤ N := hsc.N_gt.le
  have hN0 : 0 < N := by linarith
  have e34 := mixedQ_pow_exp_le hε (by norm_num : (0 : ℝ) < 3 / 4) hsc
  have e15 := mixedQ_pow_exp_le hε (by norm_num : (0 : ℝ) < 1 / 5) hsc
  rw [← hQd] at e34 e15
  have hQs : Q ≤ Q ^ (s + 2) := le_self_pow₀ hQ1 (by omega)
  unfold mixedQMb mixedQH1
  push_cast
  rw [← hQd]
  split_ifs with h1
  · subst h1
    calc Q ^ mixedQExp q ε N (3 / 4) ≤ Q * N ^ (3 / 4 : ℝ) := e34
      _ ≤ Q ^ (1 + 2) * N ^ ((1 : ℕ) + (1 : ℝ)) := by
          apply mul_le_mul hQs (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
            (by positivity) (by positivity)
  · have hle : Q ^ ((s + 1) * mixedQExp q ε N (3 / 4) + mixedQExp q ε N (1 / 5) -
        mixedQExp q ε N (1 / 4)) ≤
        Q ^ ((s + 1) * mixedQExp q ε N (3 / 4) + mixedQExp q ε N (1 / 5)) :=
      pow_le_pow_right₀ hQ1 (Nat.sub_le _ _)
    refine hle.trans ?_
    rw [pow_add, pow_mul']
    have h1 : (Q ^ mixedQExp q ε N (3 / 4)) ^ (s + 1) ≤ (Q * N ^ (3 / 4 : ℝ)) ^ (s + 1) :=
      pow_le_pow_left₀ (by positivity) e34 _
    have h2 : (Q * N ^ (3 / 4 : ℝ)) ^ (s + 1) * (Q * N ^ (1 / 5 : ℝ)) =
        Q ^ (s + 2) * N ^ ((3 / 4 : ℝ) * ((s : ℝ) + 1) + 1 / 5) := by
      rw [Real.rpow_add hN0, Real.rpow_mul hN0.le, mul_pow, ← Real.rpow_natCast
        (N ^ (3 / 4 : ℝ)) (s + 1)]
      push_cast
      ring
    calc (Q ^ mixedQExp q ε N (3 / 4)) ^ (s + 1) * Q ^ mixedQExp q ε N (1 / 5)
        ≤ (Q * N ^ (3 / 4 : ℝ)) ^ (s + 1) * (Q * N ^ (1 / 5 : ℝ)) :=
          mul_le_mul h1 e15 (by positivity) (by positivity)
      _ = Q ^ (s + 2) * N ^ ((3 / 4 : ℝ) * ((s : ℝ) + 1) + 1 / 5) := h2
      _ ≤ Q ^ (s + 2) * N ^ ((s : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hN1
          have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          linarith

/-- `D_0 ≤ M_b`. -/
theorem mixedQ_D0_le_Mb {q s : ℕ} {ε N : ℝ} (hε : 0 < ε) (hsc : MixedQScaleOK q ε N) :
    (mixedQD0 q s ε N : ℝ) ≤ mixedQMb q s ε N := by
  unfold mixedQD0 mixedQMb
  push_cast
  exact pow_le_pow_right₀ hsc.Q_gt.le (le_trans (Nat.sub_le _ _) (mixedQ_hstar_le hε hsc))

/-! ## The bodies of the external statements -/

open Classical in
/-- The body of `mixedQ_typeI_translation 1 s` (`C_t = 1`) after its constants `C, N₀`. -/
def MixedQTransI (s : ℕ) (C N₀ : ℝ) : Prop :=
  ∀ N : ℝ, N₀ ≤ N → ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ),
    N ^ ((mixedK 1 (s + 1) : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
    ∀ U T Bp D₀ : ℕ, N ^ ((mixedK 1 (s + 1) : ℝ) ^ 11) ≤ U → 1 ≤ T → (Bp : ℝ) ≤ N ^ 2 →
      (T : ℝ) ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * 1 + (s + 1) + 3 : ℕ) : ℝ) →
      N ^ (mixedK 1 (s + 1) : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) ≤
        1 * N ^ (-2 : ℝ) * Y →
    ∃ bad : Finset ℤ,
      (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
        Y * N ^ (-(10 * (mixedK 1 (s + 1) : ℝ))) ∧
      (∀ n < L, A₀ + n ∉ bad → CSampRowIndep 1 1 (s + 1) {s} (costsAlpha mixedZeckA)
        (fun _ => (1 : ℤ)) N (mixedK 1 (s + 1)) ((A₀ + n : ℤ) : ℝ)) ∧
      ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
        ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
            ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
              csampLocalMean U ⌊N ^ 2⌋₊ T (Bp * D₀)
                (fun u => mixedsW 1 (s + 1) {s} 1 N D₀ (costsAlpha mixedZeckA)
                  (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) F (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
        Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          cupRealMean U (fun u => mixedsW 1 (s + 1) {s} 1 N D₀ (costsAlpha mixedZeckA)
            (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) ≤ 2

theorem mixedQ_transI (s : ℕ) (hs : 1 ≤ s) : ∃ C N₀ : ℝ, 0 ≤ C ∧ MixedQTransI s C N₀ :=
  mixedQ_typeI_translation 1 s hs zero_le_one

open Classical in
/-- The body of `mixedQ_gridbad_card` after its constants `κ, L₀`. -/
def MixedQGB (s : ℕ) (η κ L₀ : ℝ) : Prop :=
  ∀ {sh : MixedQShape} (pp : MixedQSPoly sh), sh.s = s →
    0 < pp.P.leadingCoeff → ((pp.B₀ : ℚ) * pp.P.leadingCoeff).den = 1 →
    ∀ (Lstar ε N : ℝ) (Jz : ℕ), (2 : ℝ) < mixedQRadix sh.q ε N →
    4 ≤ mixedQHz sh.q sh.s ε N →
    ∀ L : ℕ, L₀ ≤ L → ∀ A₀ : ℤ,
    (∀ i (z : ℤ), A₀ ≤ z → ((mixedQVN pp i z : ℕ) : ℝ) = mixedQVR pp i z) →
    ∀ Λ : ℝ, (∀ i, |(pp.P.leadingCoeff : ℝ) * (pp.mm i : ℝ) ^ sh.s| ≤ Λ) →
    (⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ : ℝ) * Λ ≤
      4 * (mixedQRadix sh.q ε N : ℝ) ^ (mixedQHz sh.q sh.s ε N + 1) * (L : ℝ) ^ (-η) →
    4 * (mixedQRadix sh.q ε N : ℝ) ^ Jz * ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ * pp.B₀ ≤
      (L : ℝ) ^ ((s : ℝ) - η) →
    (((range L).filter (fun n : ℕ => mixedQGridBad pp Lstar ε N Jz (A₀ + n))).card : ℝ) ≤
      (sh.ng * mixedQnZ sh.q sh.s Lstar ε N : ℕ) *
        (costsCA 1 * (2 * (mixedQRadix sh.q ε N : ℝ)) *
          (L / ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ +
            ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊ * (L : ℝ) ^ (1 - κ)))

theorem mixedQ_gb {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ MixedQGB s η κ L₀ :=
  mixedQ_gridbad_card hs hη hη1

open Classical in
/-- The body of `mixedQ_smoothbad_card` after its constant `N₀`. -/
def MixedQSmB (s K : ℕ) (N₀ : ℝ) : Prop :=
  ∀ N : ℝ, N₀ ≤ N → ∀ {sh : MixedQShape} (pp : MixedQSPoly sh), sh.s = s →
    ∀ ε : ℝ,
    (∀ i, ∀ f : ℤ, 1 ≤ |(f : ℝ)| → |(f : ℝ)| ≤ N ^ (2 * (K : ℝ)) →
      N ^ (-(2 * (K : ℝ) ^ 4)) ≤
        circleNorm ((f : ℝ) * (mixedPhi * ((pp.P.leadingCoeff : ℝ) * (pp.mm i : ℝ) ^ s)))) →
    ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
    (((range L).filter (fun n : ℕ =>
        mixedQSmoothBad pp ε N (N ^ (-mixedAstar s)) (A₀ + n))).card : ℝ) ≤
      sh.ng * (3 * COst.q mixedZeckA (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N)) *
        N ^ (-mixedAstar s) * L)

/-- `10^8 (s+1)^6 4^s ≤ K = mixedK 1 (s+1)`. -/
theorem mixedQ_K_arc (s : ℕ) : 10 ^ 8 * (s + 1) ^ 6 * 4 ^ s ≤ mixedK 1 (s + 1) := by
  unfold mixedK
  have h1 : (s + 1) ^ 6 ≤ (s + 1 + 1 + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 4 ^ s ≤ 4 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 10 ^ 8 * (s + 1) ^ 6 * 4 ^ s ≤ 10 ^ 8 * (s + 1 + 1 + 1) ^ 6 * 4 ^ (s + 1) := by gcongr
    _ = 10 ^ 8 * (s + 1 + 1 + 1) ^ 6 * 4 ^ (s + 1) := rfl

theorem mixedQ_smB {s : ℕ} (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, MixedQSmB s (mixedK 1 (s + 1)) N₀ :=
  mixedQ_smoothbad_card mixedQArc_holds hs (mixedQ_K_arc s)

/-- The body of `mixedQ_mean_rat 1 (s + 1)` after its constant `N₀`. -/
def MixedQMR (s : ℕ) (N₀ : ℝ) : Prop :=
  ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ)
    (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g 1 (s + 1) lset α mm N (mixedK 1 (s + 1)) y →
    ∀ D₀ : ℕ, 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * 1 + (s + 1) + 3 : ℕ) : ℝ) →
    ∀ Mb : ℕ, 1 ≤ Mb → (Mb : ℝ) ≤ N ^ ((s + 1 + 2 : ℕ) : ℝ) →
    ∀ U : ℕ, N ^ ((mixedK 1 (s + 1) : ℝ) ^ 11) ≤ U →
    ∀ β : ℚ, (β * Mb).den = 1 →
      ‖intervalMean 1 U (fun u => (mixedsW g (s + 1) lset 1 N D₀ α mm y u : ℂ) *
          eR ((u : ℝ) * β)) - (if β.den = 1 then 1 else 0)‖ ≤
        N ^ (-(20 * (mixedK 1 (s + 1) : ℝ)))

theorem mixedQ_MR (s : ℕ) : ∃ N₀ : ℝ, MixedQMR s N₀ :=
  mixedQ_mean_rat 1 (s + 1) (by omega)

open Classical in
/-- The body of `MixedQSlopeMassStatementI` (with `B₀ = B_p`) after its constants `C, N₀`. -/
def MixedQSlI (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (q : ℕ) (hq : 2 ≤ q)
    (cs : MixedShapeConsts) (ε C N₀ : ℝ) : Prop :=
  ∀ N : ℝ, N₀ ≤ N →
  ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ^ P.natDegree ≤ N ^ (1 / 1000 : ℝ) →
  ∀ Y U : ℕ, N ^ 2 ≤ (Y : ℝ) → 1 ≤ U →
  ∀ Gd : Finset ℤ, Gd ⊆ Finset.Ico (Y : ℤ) (2 * Y) →
  ∀ W : ℤ → ℤ → ℝ, (∀ y u, 0 ≤ W y u) →
    (∀ y ∈ Gd, ∀ β : ℚ, (β * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (W y u : ℂ) * eR ((u : ℝ) * β)) -
        (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ)) →
  ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) →
    ((Y : ℝ) * U)⁻¹ * ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
      (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N
          (fun _ => mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N) u m₁ y x)
        then 0 else W y u) ≤
      C * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ)

theorem mixedQ_slI {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {q : ℕ} (hq : 2 ≤ q) (cs : MixedShapeConsts) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ C N₀ : ℝ, MixedQSlI P hP1 q hq cs ε C N₀ :=
  mixedQSlopeMassI_holds P hP1 hlead (csmp4Bp P) (csmp4Bp_pos P) (mixedQ_Bp_den P) q hq cs

end GelfondSarnak.LocalLaws
