import GelfondSarnak.LocalLaws.MixedLargeSIIPair

/-!
# Case Z, Type II: the statement `MixedSamplingTypeIIZ`

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Z, Type II (`g = 2`, `M, Y > X^b/2`, `X/4 < MY < 2X`, `N = Y^{ζ_2}`, `ζ_2 = b ζ_1`,
`b = mixedsBexp`): the multiplier pairs outside the exceptional set of `mixedsII_box` (at most
`2M² N^{-κ/4}` pairs), the error
`e(m₁, m₂) = C N^{-2} + O(Y^{-ζ_2 ε}) + 1/Y + 2 Y^{-c'} + 2 #{grid-bad y}/Y`, independent of the
interval, whose sum over the pairs is `O(M² Y^{-c})` (`PisotNumeration.COst.costs_gbII_sum` for the
Zeckendorf digits `a ≡ 1`), and the retained pairs (`mixedsII_pair`).

Modelled on `PisotNumeration.COst.costs_typeII` (file `PisotNumeration/COstSTypeIIm.lean`).

* `mixedsII_sum_le`: the sum of the errors over the pairs;
* `mixedSamplingTypeIIZ_holds`: the statement `MixedSamplingTypeIIZ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic Finset

open scoped ComplexConjugate

/-- The sum of the errors `ea + 2 G(m₁, m₂)/Y` over the pairs `(m₁, m₂) ∈ [M, 2M)²` (the
arithmetic of the sum in `PisotNumeration.COst.costs_typeII`). -/
theorem mixedsII_sum_le {Y C CTC2 B3 c' cerr ζ ε N2 : ℝ} (M : ℕ) (G12 : ℕ → ℕ → ℝ)
    (hY1 : 1 ≤ Y) (hC : 0 ≤ C) (hCTC2 : 0 ≤ CTC2) (hB3 : 0 ≤ B3)
    (hcerrζε : cerr ≤ ζ * ε) (hcerrc' : cerr ≤ c') (hc'1 : c' ≤ 1 / 200)
    (hN2 : N2 ≤ Y ^ (-cerr))
    (hgs : 2 * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), G12 m₁ m₂) / Y ≤
      B3 * (M : ℝ) ^ 2 * Y ^ (-(ζ * ε))) :
    (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      (C * N2 + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y + 2 * Y ^ (-c') + 2 * G12 m₁ m₂ / Y)) ≤
      (C + CTC2 + B3 + 6) * (M : ℝ) ^ 2 * Y ^ (-cerr) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  set ea := C * N2 + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y + 2 * Y ^ (-c') with hea_def
  rw [csmp4_sum_e (Finset.Ico M (2 * M)) ea Y G12]
  have hIc : (Finset.Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
  rw [hIc]
  have hYc : ∀ x : ℝ, cerr ≤ x → Y ^ (-x) ≤ Y ^ (-cerr) := fun x hx =>
    csmp4_rpow_le_rpow_neg hY1 hx
  have h1Y : 1 / Y ≤ Y ^ (-cerr) := by
    rw [one_div, ← Real.rpow_neg_one]; exact hYc _ (by linarith only [hcerrc', hc'1])
  have a1 : C * N2 ≤ C * Y ^ (-cerr) := mul_le_mul_of_nonneg_left hN2 hC
  have a2 : CTC2 * Y ^ (-(ζ * ε)) ≤ CTC2 * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_left (hYc _ hcerrζε) hCTC2
  have a3 : Y ^ (-c') ≤ Y ^ (-cerr) := hYc _ hcerrc'
  have hea : ea ≤ (C + CTC2 + 3) * Y ^ (-cerr) := by
    have : ea ≤ C * Y ^ (-cerr) + CTC2 * Y ^ (-cerr) + Y ^ (-cerr) + 2 * Y ^ (-cerr) := by
      rw [hea_def]; linarith only [a1, a2, a3, h1Y]
    linarith only [this]
  have hM2 : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
  have b1 : (M : ℝ) ^ 2 * ea ≤ (M : ℝ) ^ 2 * ((C + CTC2 + 3) * Y ^ (-cerr)) :=
    mul_le_mul_of_nonneg_left hea hM2
  have b2 : B3 * (M : ℝ) ^ 2 * Y ^ (-(ζ * ε)) ≤ B3 * (M : ℝ) ^ 2 * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_left (hYc _ hcerrζε) (by positivity)
  have b3 : 0 ≤ (M : ℝ) ^ 2 * Y ^ (-cerr) := by positivity
  have e1 : (C + CTC2 + B3 + 6) * (M : ℝ) ^ 2 * Y ^ (-cerr) =
      (M : ℝ) ^ 2 * ((C + CTC2 + 3) * Y ^ (-cerr)) + B3 * (M : ℝ) ^ 2 * Y ^ (-cerr) +
        3 * ((M : ℝ) ^ 2 * Y ^ (-cerr)) := by ring
  rw [e1]
  linarith only [b1, b2, b3, hgs]

set_option maxHeartbeats 1600000 in
open Classical in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Z, Type II: the
statement `MixedSamplingTypeIIZ` (parameters `b = mixedsBexp`, `ζ_2 = mixedsZeta2`, constants
`mixedsCS`). -/
theorem mixedSamplingTypeIIZ_holds : MixedSamplingTypeIIZ := by
  intro P hP hP1 hlead r q hq _hqi Sz S hSz _hS hsz k
  have hPI : IntegerValued P := mixeds_integerValued hP
  obtain ⟨hb0, hb8, hζ0, hζζ₁, hζKw, hζ1, hζK, hLs⟩ := mixedsII_param_facts r hP1
  set bexp := mixedsBexp r P.natDegree with hbexp_def
  set ζ := mixedsZeta2 r P.natDegree with hζ_def
  have hτ1 := csmp3Tau_le hP1
  have hK0 : (0 : ℝ) ≤ mixedK r P.natDegree := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hζK' : ζ * (mixedK r P.natDegree : ℝ) ^ 11 ≤ 1 / 200 := by
    linarith only [hζK, hb8]
  have hζτ : 2 * csmp3Tau P.natDegree + 2 * ζ + (2 * r : ℝ) * ζ < 1 := by
    have : 2 * ζ + (2 * r : ℝ) * ζ ≤ ζ * ((mixedK r P.natDegree : ℝ) + 2 * r + 3) := by
      nlinarith
    linarith only [this, hζKw, hτ1]
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le P.natDegree (csmp4A P) hBp
  have hPS : (mixedPositions Sz S).Nonempty := hSz.mono Finset.subset_union_left
  set JS : ℝ := ((mixedPositions Sz S).max' hPS : ℝ) + 1 with hJS_def
  have hJS1 : 1 ≤ JS := by
    have := Nat.cast_nonneg (α := ℝ) ((mixedPositions Sz S).max' hPS); linarith only [this]
  have hjjJ : ∀ j, (ccharEnum (mixedPositions Sz S) j : ℝ) ≤ JS := fun j => by
    have h1 := (mixedPositions Sz S).le_max' _ (csmp4_ccharEnum_mem _ j)
    have : (ccharEnum (mixedPositions Sz S) j : ℝ) ≤ ((mixedPositions Sz S).max' hPS : ℝ) := by
      exact_mod_cast h1
    linarith only [this]
  -- the grid count
  obtain ⟨κ, L₀, hκ, hgb⟩ := costs_gridbad_card mixedZeckA_bounded hP1 (η := bexp * ζ / 4)
    (by positivity) (by nlinarith)
  have hκ'0 : 0 < min κ (1 / 2) := lt_min hκ (by norm_num)
  have hE0 : 0 < costsEps0 P.natDegree := lt_min (by norm_num) (costsEpsOff_pos hP1)
  refine ⟨min (costsEps0 P.natDegree) (min κ (1 / 2) / (8 * ζ)), lt_min hE0 (by positivity),
    fun ε hε hεε₁ => ?_⟩
  rw [lt_min_iff] at hεε₁
  obtain ⟨hεE, hεκ⟩ := hεε₁
  have hε1 : ε ≤ 1 / 100000 := hεE.le.trans (min_le_left _ _)
  have h8 : 8 * (ζ * ε) ≤ min κ (1 / 2) := by
    rw [lt_div_iff₀ (by positivity)] at hεκ; linarith only [hεκ]
  obtain ⟨Cdiv, hCdiv1, hCdiv⟩ := csamp_divisor_bound (show 0 < bexp * (ζ * ε) by positivity)
  obtain ⟨C, Y₀b, hC, hY₀b, hbox⟩ := mixedsII_box r P.natDegree hP1 q hq (csmp4Bp P) hBp
    (csmp4A P) has.ne' hJS1 hCa ε hε hεE.le ζ hζ0 hζζ₁
  obtain ⟨Y₁, hY₁, hev⟩ := mixedsII_ev (s := P.natDegree) 1 (csmp4Bp P) L₀ x₀ JS Ca CR
    (∑ a, (q a : ℝ)) (ρ := (2 * r : ℝ)) hε hε1 hζ0 hζ1 hζτ hb0
  -- constants
  set c' := costsCut P.natDegree with hc'_def
  have hc'0 : 0 < c' := costsCut_pos _
  have hc'1 : c' ≤ 1 / 200 := costsCut_le _
  have hκs0 := costsKappa_pos hP1
  set cerr := min (ζ * ε) (min c' (ζ * costsKappa P.natDegree / 4)) with hcerr_def
  have hcerr0 : 0 < cerr := lt_min (by positivity) (lt_min hc'0 (by positivity))
  have hcerrζε : cerr ≤ ζ * ε := min_le_left _ _
  have hcerrc' : cerr ≤ c' := (min_le_right _ _).trans (min_le_left _ _)
  have hcerrκ : cerr ≤ ζ * costsKappa P.natDegree / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  set B3 : ℝ := 576 * ((1 * (mixedPositions Sz S).card *
      (costlM (mixedsLstar r P.natDegree) ε - costlH ε) : ℕ) : ℝ) *
      (costsCA 1 * (((1 : ℕ) : ℝ) + 1)) * Cdiv with hB3_def
  set CTC2 := costsCTC2 1 (2 * (mixedPositions Sz S).card) (csmp4Bp P) P.natDegree CR
    with hCTC2_def
  have hCdiv0 : 0 ≤ Cdiv := by linarith only [hCdiv1]
  have hB3 : 0 ≤ B3 := by rw [hB3_def]; have := costsCA_pos 1; positivity
  have hCTC2 : 0 ≤ CTC2 := by rw [hCTC2_def]; unfold costsCTC2; positivity
  set Cerr := C + CTC2 + B3 + 6 with hCerr_def
  have hCerr0 : 0 ≤ Cerr := by linarith only [hC, hCTC2, hB3]
  set Ym := max Y₀b Y₁ with hYm_def
  have hYm1 : 1 ≤ Ym := le_trans hY₁ (le_max_right _ _)
  refine ⟨Cerr, cerr, (2 * Ym) ^ (1 / bexp), hCerr0, hcerr0,
    Real.one_le_rpow (by linarith only [hYm1]) (by positivity),
    fun X hX θ α D hD jstar hjs M Yn hM hYn hXM hXY hXMY1 hXMY2 => ?_⟩
  -- the scales
  have hX1 : 1 ≤ X := le_trans (Real.one_le_rpow (by linarith only [hYm1]) (by positivity)) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  have hXb : 2 * Ym ≤ X ^ bexp := by
    have h1 : ((2 * Ym) ^ (1 / bexp)) ^ bexp ≤ X ^ bexp :=
      Real.rpow_le_rpow (by positivity) hX hb0.le
    rwa [← Real.rpow_mul (by linarith only [hYm1]), one_div_mul_cancel hb0.ne',
      Real.rpow_one] at h1
  set Y : ℝ := (Yn : ℝ) with hYdef
  have hYmY : Ym ≤ Y := by linarith only [hXb, hXY]
  have hY1 : 1 ≤ Y := le_trans hYm1 hYmY
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  obtain ⟨eQ, ex₀, eZ, eT, eL₀, eup, elow, eM, eR, eq⟩ :=
    hev Y (le_trans (le_max_right _ _) hYmY)
  have hYb : Y₀b ≤ Y := le_trans (le_max_left _ _) hYmY
  have hXle := costs_X_le hb0 hX0.le hXY
  have hΛ : (M : ℝ) * Y ≤ 2 * (2 * Y) ^ (1 / bexp) := by linarith only [hXle, hXMY2]
  have e9 : (2 : ℝ) ^ P.natDegree * 2 ^ ((P.natDegree : ℝ) / bexp) *
      Y ^ ((P.natDegree : ℝ) / bexp) ≤ Y ^ (((P.natDegree : ℝ) + 1) / bexp) := by
    have h0 : 0 ≤ (2 : ℝ) ^ P.natDegree * 2 ^ ((P.natDegree : ℝ) / bexp) *
        Y ^ ((P.natDegree : ℝ) / bexp) := by positivity
    have h1 : 0 ≤ CR * 9 ^ P.natDegree := by positivity
    have h2 : (CR * 9 ^ P.natDegree + 1) * ((2 : ℝ) ^ P.natDegree *
        2 ^ ((P.natDegree : ℝ) / bexp)) * Y ^ ((P.natDegree : ℝ) / bexp) =
        CR * 9 ^ P.natDegree * ((2 : ℝ) ^ P.natDegree * 2 ^ ((P.natDegree : ℝ) / bexp) *
          Y ^ ((P.natDegree : ℝ) / bexp)) + (2 : ℝ) ^ P.natDegree *
          2 ^ ((P.natDegree : ℝ) / bexp) * Y ^ ((P.natDegree : ℝ) / bexp) := by ring
    have h3 := mul_nonneg h1 h0
    linarith only [eR, h2, h3]
  have hXL : ((M : ℝ) * Y) ^ P.natDegree ≤ Y ^ (ζ * mixedsLstar r P.natDegree) :=
    costs_XL_bound hY1 hb0 (by positivity) hΛ e9 hLs
  have hRL : CR * (9 * ((M : ℝ) * Y)) ^ P.natDegree < Y ^ (ζ * mixedsLstar r P.natDegree) :=
    mixedsII_readout hY1 (by positivity) hΛ hCR0 eR hLs
  have hYX : Y ≤ 2 * X := by
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hMbox : (Y ^ ζ) ^ ((mixedK r P.natDegree : ℝ) ^ 11) ≤ M :=
    costs_Mbox hY1 hb0 (by linarith only [hb8]) hX0.le hYX hXM hζ0.le hζK eM
  have eQ' : ((1 : ℕ) : ℝ) + 2 ≤ Y ^ (ζ * ε) := by
    have h := eQ; rw [Real.rpow_zero, mul_one] at h; exact h
  have eL₀' : L₀ ≤ Y := by
    have h := eL₀; rw [Real.rpow_zero, mul_one, Real.rpow_one] at h; exact h
  have ex₀' : x₀ ≤ Y := by
    have h := ex₀; rw [Real.rpow_zero, mul_one, Real.rpow_one] at h
    linarith only [h, hx₀, hJS1]
  have hqN : ∀ a, (q a : ℝ) ≤ (Y ^ ζ) ^ (ε / 2) := by
    intro a
    have h := eq; rw [Real.rpow_zero, mul_one] at h
    have h1 : (q a : ℝ) ≤ ∑ a, (q a : ℝ) :=
      Finset.single_le_sum (f := fun a => (q a : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ a)
    rw [← Real.rpow_mul hY0.le, show ζ * (ε / 2) = ζ * ε / 2 by ring]
    linarith only [h, h1]
  -- the box
  obtain ⟨good, -, hgood_card, hgood⟩ := hbox Y hYb (mixedPositions Sz S).card (mixedZc Sz S)
    jstar (mixedsII_zc_single Sz S jstar hjs hsz) M (M : ℤ) hMbox
  -- the exceptional pairs
  set sq := range M ×ˢ range M with hsq
  set bad := (sq \ good).image (fun n : ℕ × ℕ => (n.1 + M, n.2 + M)) with hbad_def
  have hbad : (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * Y ^ (-cerr) := by
    have h1 : (bad.card : ℝ) ≤ ((sq \ good).card : ℝ) := by exact_mod_cast card_image_le
    have h2 := csmp4_bad_le (M := (M : ℝ)) hY1 hζ0.le hcerrκ
      (show 3 ≤ Cerr by linarith only [hC, hCTC2, hB3])
    have h3 : 0 ≤ (M : ℝ) ^ 2 * (Y ^ ζ) ^ (-(costsKappa P.natDegree / 4)) := by positivity
    linarith only [h1, h2, h3, hgood_card]
  -- the error of the pairs
  set G12 : ℕ → ℕ → ℝ := fun m₁ m₂ => (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      mixedsIIGB P hP1 hlead Sz S jstar ε ((Yn : ℝ) ^ ζ)
        ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊
        (costsJt2 ε ζ (mixedsLstar r P.natDegree) P.natDegree M Yn) ((m₁ * y : ℕ) : ℤ) ∨
      mixedsIIGB P hP1 hlead Sz S jstar ε ((Yn : ℝ) ^ ζ)
        ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊
        (costsJt2 ε ζ (mixedsLstar r P.natDegree) P.natDegree M Yn)
        ((m₂ * y : ℕ) : ℤ))).card : ℝ) with hG12_def
  have hG120 : ∀ m₁ m₂, 0 ≤ G12 m₁ m₂ := fun m₁ m₂ => Nat.cast_nonneg _
  set ea : ℝ := C * (Y ^ ζ) ^ (-2 : ℝ) + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y + 2 * Y ^ (-c')
    with hea_def
  have hea0 : 0 ≤ ea := by
    have h1 : 0 ≤ C * (Y ^ ζ) ^ (-2 : ℝ) := mul_nonneg hC (by positivity)
    have h2 : 0 ≤ CTC2 * Y ^ (-(ζ * ε)) := mul_nonneg hCTC2 (by positivity)
    have h3 : 0 ≤ 1 / Y := by positivity
    have h4 : 0 ≤ 2 * Y ^ (-c') := by positivity
    linarith only [h1, h2, h3, h4]
  refine ⟨bad, hbad, fun m₁ m₂ => ea + 2 * G12 m₁ m₂ / Y,
    fun m₁ m₂ => add_nonneg hea0 (div_nonneg (mul_nonneg zero_le_two (hG120 m₁ m₂)) hY0.le),
    ?_, ?_⟩
  · -- the sum over the pairs
    have hgs := costs_gbII_sum mixedZeckA_bounded P hPI hP1 hlead (mixedPositions Sz S) jstar
      (mixeds_upsilon _ hP1) (mixedsLstar_gt r _) (fun _ => 0) hb0 (by linarith only [hb8])
      hζ0 hζ1 hε hε1 hgb h8 hCdiv0 hCdiv (fun x hx => (hRmono x x hx le_rfl).1)
      (hCa P.natDegree le_rfl) M Yn hM hY1 hΛ hXL eQ' eL₀' ex₀' eup elow
    have hgs' : 2 * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), G12 m₁ m₂) / Y ≤
        B3 * (M : ℝ) ^ 2 * Y ^ (-(ζ * ε)) := hgs
    have hN2 : (Y ^ ζ) ^ (-2 : ℝ) ≤ Y ^ (-cerr) := by
      rw [← Real.rpow_mul hY0.le, show ζ * (-2 : ℝ) = -(2 * ζ) by ring]
      exact csmp4_rpow_le_rpow_neg hY1 (by nlinarith)
    exact mixedsII_sum_le M G12 hY1 hC hCTC2 hB3 hcerrζε hcerrc' hc'1 hN2 hgs'
  · -- one retained pair
    intro m₁ hm₁ m₂ hm₂ hnb J
    rw [Finset.mem_Ico] at hm₁ hm₂
    have hn : ((m₁ - M, m₂ - M) : ℕ × ℕ) ∈ good := by
      by_contra hng
      apply hnb
      rw [hbad_def, Finset.mem_image]
      refine ⟨(m₁ - M, m₂ - M), Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show m₁ - M < M by omega),
          Finset.mem_range.mpr (show m₂ - M < M by omega)⟩, hng⟩, ?_⟩
      exact Prod.ext (show m₁ - M + M = m₁ by omega) (show m₂ - M + M = m₂ by omega)
    exact mixedsII_pair P hPI hP1 hlead q hq Sz S k θ α D hD jstar hjs M m₁ m₂ Yn hM hm₁ hm₂
      hε hε1 hζ0 hζKw hζK' hc'1 hY1 hXL hC hx₀ hRmono hCR0 hCR hRL hJS1 hjjJ hqN eQ ex₀ eZ eT
      (hgood (m₁ - M, m₂ - M) hn) J

end GelfondSarnak.LocalLaws
