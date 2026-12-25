import GelfondSarnak.PisotNumeration.COstSTypeIIv

/-!
# Ostrowski sampling: the Type II statement

Paper, proof of Proposition `c:ostrowski-sampling`, Type II (`g = 2`, `M, Y > X^b/2`,
`X/4 < MY < 2X`, `N = Y^{ζ_2}`, `ζ_2 = b ζ_1`): the multiplier pairs outside the exceptional
set of `costs_typeII_box` (at most `2M² N^{-κ/4}` pairs), the error
`e(m₁, m₂) = C N^{-2} + O(Y^{-ζ_2 ε}) + 1/Y + 2 Y^{-c'} + 2 #{grid-bad y}/Y`, independent of the
interval, whose sum over the pairs is `O(M² Y^{-c})` (`costs_gbII_sum`), the short intervals
(empty data measure) and the long boxes (`costs_typeII_long`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration GelfondSarnak.Arithmetic Finset

open scoped ComplexConjugate

variable {a : ℕ → ℕ} {A : ℕ}

set_option maxHeartbeats 8000000 in
open Classical in
/-- Paper: c:ostrowski-sampling, Type II (`g = 2`): outside `O(M² Y^{-c})` multiplier pairs,
every summation interval `J ⊆ [Y, 2Y)` admits the local representation of c:ostrowski-local at
`N = Y^{ζ_2}` with an error `e(m₁, m₂)` independent of `J` and of total `O(M² Y^{-c})`. -/
theorem costs_typeII (hb : Bounded a A) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) {bexp υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4)
    (hυκ : υ ≤ costsKappa P.natDegree / 8)
    (hLs : ((P.natDegree : ℝ) + 1) / bexp ≤ bexp * costsZeta1 P.natDegree * Lstar) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            COstCharLocalRep a
              (costsShape P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 20 hυ hL)
              ε ((Y : ℝ) ^ (bexp * costsZeta1 P.natDegree)) k θ (ccharEnum S) Y
              (fun y => costsF a P S b θ Q₀ (m₁ * y) * conj (costsF a P S b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂) := by
  set s := P.natDegree with hs_def
  set ζ := bexp * costsZeta1 s with hζ_def
  have hζ₁0 := costsZeta1_pos s
  obtain ⟨hζKw₁, hζτ₁⟩ := costs_zeta_facts s
  have hτ1 := csmp3Tau_le hP1
  have hζ0 : 0 < ζ := mul_pos hb0 hζ₁0
  have hζζ₁ : ζ ≤ costsZeta1 s := by
    rw [hζ_def]; nlinarith
  have hKw0 : (0 : ℝ) ≤ costsKw s := Nat.cast_nonneg _
  have hζKw : ζ * ((costsKw s : ℝ) + 3) ≤ csmp3Tau s :=
    (mul_le_mul_of_nonneg_right hζζ₁ (by linarith only [hKw0])).trans hζKw₁
  have hζ1 : ζ ≤ 1 / 200 := by linarith only [hζζ₁, hζτ₁, hτ1]
  have hζK : ζ * (costsK s : ℝ) ^ 11 ≤ bexp / 200 := by
    have h := costs_zetaK hζ₁0 (le_refl (costsZeta1 s))
    calc ζ * (costsK s : ℝ) ^ 11 = bexp * (costsZeta1 s * (costsK s : ℝ) ^ 11) := by
          rw [hζ_def]; ring
      _ ≤ bexp * csmp3Tau s := mul_le_mul_of_nonneg_left h hb0.le
      _ ≤ bexp / 200 := by nlinarith
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le P.natDegree (csmp4A P) hBp
  set JS : ℝ := (S.max' hS : ℝ) + 1 with hJS_def
  have hJS1 : 1 ≤ JS := by have := Nat.cast_nonneg (α := ℝ) (S.max' hS); linarith only [this]
  have hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS := fun j => by
    have h1 := S.le_max' _ (csmp4_ccharEnum_mem S j)
    have : (ccharEnum S j : ℝ) ≤ (S.max' hS : ℝ) := by exact_mod_cast h1
    linarith only [this]
  -- the grid count
  obtain ⟨κ, L₀, hκ, hgb⟩ := costs_gridbad_card hb hP1 (η := bexp * ζ / 4) (by positivity)
    (by nlinarith)
  have hκ'0 : 0 < min κ (1 / 2) := lt_min hκ (by norm_num)
  have hE0 : 0 < costsEps0 s := lt_min (by norm_num) (costsEpsOff_pos hP1)
  refine ⟨min (costsEps0 s) (min κ (1 / 2) / (8 * ζ)), lt_min hE0 (by positivity),
    fun ε hε hεε₁ => ?_⟩
  rw [lt_min_iff] at hεε₁
  obtain ⟨hεE, hεκ⟩ := hεε₁
  have hε1 : ε ≤ 1 / 100000 := hεE.le.trans (min_le_left _ _)
  have h8 : 8 * (ζ * ε) ≤ min κ (1 / 2) := by
    rw [lt_div_iff₀ (by positivity)] at hεκ; linarith only [hεκ]
  obtain ⟨Cdiv, hCdiv1, hCdiv⟩ := csamp_divisor_bound (show 0 < bexp * (ζ * ε) by positivity)
  obtain ⟨C, Y₀b, hC, hY₀b, hbox⟩ := costs_typeII_box hb hP1 (csmp4Bp P) hBp (csmp4A P)
    has.ne' hJS1 hCa Lstar ε hε hεE.le ζ hζ0 hζζ₁
  obtain ⟨Y₁, hY₁, hev⟩ := costs_typeII_ev hP1 A (csmp4Bp P) L₀ x₀ JS Ca hε hε1 hζ0 hζ1
    (by linarith only [hτ1, hζ1]) hb0
  -- constants
  set c' := costsCut s with hc'_def
  have hc'0 : 0 < c' := costsCut_pos _
  have hc'1 : c' ≤ 1 / 200 := costsCut_le _
  have hκs0 := costsKappa_pos hP1
  set cerr := min (ζ * ε) (min c' (ζ * costsKappa s / 4)) with hcerr_def
  have hcerr0 : 0 < cerr := lt_min (by positivity) (lt_min hc'0 (by positivity))
  have hcerrζε : cerr ≤ ζ * ε := min_le_left _ _
  have hcerrc' : cerr ≤ c' := (min_le_right _ _).trans (min_le_left _ _)
  have hcerrκ : cerr ≤ ζ * costsKappa s / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set B : ℝ := ((1 * S.card * (costlM Lstar ε - costlH ε) : ℕ) : ℝ) with hB_def
  set CAA : ℝ := costsCA A * ((A : ℝ) + 1) with hCAA_def
  set CTC2 := costsCTC2 A (2 * S.card) (csmp4Bp P) s CR with hCTC2_def
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hCAA : 0 ≤ CAA := by rw [hCAA_def]; unfold costsCA; positivity
  have hCTC2 : 0 ≤ CTC2 := by rw [hCTC2_def]; unfold costsCTC2; positivity
  have hCdiv0 : 0 ≤ Cdiv := by linarith only [hCdiv1]
  have hBCC : 0 ≤ 576 * B * CAA * Cdiv := by positivity
  set Cerr := C + CTC2 + 576 * B * CAA * Cdiv + 6 with hCerr_def
  have hCerr0 : 0 ≤ Cerr := by linarith only [hC, hCTC2, hBCC]
  set Ym := max Y₀b Y₁ with hYm_def
  have hYm1 : 1 ≤ Ym := le_trans hY₁ (le_max_right _ _)
  refine ⟨Cerr, cerr, (2 * Ym) ^ (1 / bexp), hCerr0, hcerr0,
    Real.one_le_rpow (by linarith only [hYm1]) (by positivity),
    fun X hX b θ Q₀ hQ₀ jstar M Yn hM hYn hXM hXY hXMY1 hXMY2 => ?_⟩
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
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨eQ, ex₀, eZ, eT, eL₀, eup, elow, eM, eXL⟩ := hev Y (le_trans (le_max_right _ _) hYmY)
  have hYb : Y₀b ≤ Y := le_trans (le_max_left _ _) hYmY
  have hXle := costs_X_le hb0 hX0.le hXY
  have hΛ : (M : ℝ) * Y ≤ 2 * (2 * Y) ^ (1 / bexp) := by linarith only [hXle, hXMY2]
  have hXL : ((M : ℝ) * Y) ^ s ≤ Y ^ (ζ * Lstar) :=
    costs_XL_bound hY1 hb0 (by positivity) hΛ eXL (by rw [mul_assoc] at hLs ⊢; exact hLs)
  have hYX : Y ≤ 2 * X := by nlinarith
  have hMbox : (Y ^ ζ) ^ ((costsK s : ℝ) ^ 11) ≤ M :=
    costs_Mbox hY1 hb0 (by linarith only [hb4]) hX0.le hYX hXM hζ0.le hζK eM
  have eQ' : (A : ℝ) + 2 ≤ Y ^ (ζ * ε) := by
    have h := eQ; rw [Real.rpow_zero, mul_one] at h; exact h
  have eL₀' : L₀ ≤ Y := by
    have h := eL₀; rw [Real.rpow_zero, mul_one, Real.rpow_one] at h; exact h
  have ex₀' : x₀ ≤ Y := by
    have h := ex₀; rw [Real.rpow_zero, mul_one, Real.rpow_one] at h
    linarith only [h, hx₀, hJS1]
  -- the box
  obtain ⟨good, -, hgood_card, hgood⟩ := hbox Y hYb
    (costsShape s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 20 hυ hL) rfl rfl rfl rfl hS1
    hυ.1.le hυκ le_rfl le_rfl le_rfl M (M : ℤ) hMbox (by exact_mod_cast hM)
  -- the exceptional pairs
  set sq := range M ×ˢ range M with hsq
  set bad := (sq \ good).image (fun n : ℕ × ℕ => (n.1 + M, n.2 + M)) with hbad_def
  have hbad : (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * Y ^ (-cerr) := by
    have h1 : (bad.card : ℝ) ≤ ((sq \ good).card : ℝ) := by exact_mod_cast card_image_le
    have h2 := csmp4_bad_le (M := (M : ℝ)) hY1 hζ0.le hcerrκ
      (show 3 ≤ Cerr by linarith only [hC, hCTC2, hBCC])
    have h3 : 0 ≤ (M : ℝ) ^ 2 * (Y ^ ζ) ^ (-(costsKappa s / 4)) := by positivity
    linarith only [h1, h2, h3, hgood_card]
  -- the error of the pairs
  set G12 : ℕ → ℕ → ℝ := fun m₁ m₂ => (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₁ * y : ℕ) : ℤ) ∨
          costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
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
    beta_reduce
    rw [csmp4_sum_e (Finset.Ico M (2 * M)) ea Y G12]
    have hIc : (Finset.Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
    rw [hIc]
    have hgs := costs_gbII_sum hb P hPI hP1 hlead S jstar hυ hL b hb0 hb4 hζ0 hζ1 hε hε1 hgb h8
      hCdiv0 hCdiv (fun x hx => (hRmono x x hx le_rfl).1) (hCa s le_rfl) M Yn hM hY1 hΛ hXL
      eQ' eL₀' ex₀' eup elow
    have hgs' : 2 * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), G12 m₁ m₂) / Y ≤
        576 * B * CAA * Cdiv * (M : ℝ) ^ 2 * Y ^ (-(ζ * ε)) := hgs
    have hYc : ∀ x : ℝ, cerr ≤ x → Y ^ (-x) ≤ Y ^ (-cerr) := fun x hx =>
      csmp4_rpow_le_rpow_neg hY1 hx
    have hN2 : (Y ^ ζ) ^ (-2 : ℝ) ≤ Y ^ (-cerr) := by
      rw [← Real.rpow_mul hY0.le, show ζ * (-2 : ℝ) = -(2 * ζ) by ring]
      exact hYc _ (by nlinarith)
    have h1Y : 1 / Y ≤ Y ^ (-cerr) := by
      rw [one_div, ← Real.rpow_neg_one]; exact hYc _ (by linarith only [hcerrc', hc'1])
    have a1 : C * (Y ^ ζ) ^ (-2 : ℝ) ≤ C * Y ^ (-cerr) := mul_le_mul_of_nonneg_left hN2 hC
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
    have b2 : 576 * B * CAA * Cdiv * (M : ℝ) ^ 2 * Y ^ (-(ζ * ε)) ≤
        576 * B * CAA * Cdiv * (M : ℝ) ^ 2 * Y ^ (-cerr) :=
      mul_le_mul_of_nonneg_left (hYc _ hcerrζε) (by positivity)
    have b3 : 0 ≤ (M : ℝ) ^ 2 * Y ^ (-cerr) := by positivity
    have e1 : Cerr * (M : ℝ) ^ 2 * Y ^ (-cerr) = (M : ℝ) ^ 2 * ((C + CTC2 + 3) * Y ^ (-cerr)) +
        576 * B * CAA * Cdiv * (M : ℝ) ^ 2 * Y ^ (-cerr) + 3 * ((M : ℝ) ^ 2 * Y ^ (-cerr)) := by
      rw [hCerr_def]; ring
    rw [e1]
    linarith only [b1, b2, b3, hgs']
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
    have hG : ∀ n, ‖(fun y => costsF a P S b θ Q₀ (m₁ * y) *
        conj (costsF a P S b θ Q₀ (m₂ * y))) n‖ ≤ 1 := fun n => by
      show ‖costsF a P S b θ Q₀ (m₁ * n) * conj (costsF a P S b θ Q₀ (m₂ * n))‖ ≤ 1
      rw [norm_mul, Complex.norm_conj]
      have h1 : ‖costsF a P S b θ Q₀ (m₁ * n)‖ = 1 := by
        simp only [costsF]; rw [eR_eq_e, GelfondSarnak.norm_e]
      have h2 : ‖costsF a P S b θ Q₀ (m₂ * n)‖ = 1 := by
        simp only [costsF]; rw [eR_eq_e, GelfondSarnak.norm_e]
      rw [h1, h2]; norm_num
    have hQpos : 0 < costlQ ε (Y ^ ζ) := by unfold costlQ; positivity
    have hshort : ((J.indices).card : ℝ) ≤ Y ^ (1 - c') + 1 →
        COstCharLocalRep a (costsShape s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 20 hυ hL)
          ε (Y ^ ζ) k θ (ccharEnum S) Y
          (fun y => costsF a P S b θ Q₀ (m₁ * y) * conj (costsF a P S b θ Q₀ (m₂ * y)))
          J.indices (ea + 2 * G12 m₁ m₂ / Y) := fun hcard => by
      refine costs_rep_mono (costs_rep_empty (costs_olh_empty _ ε (Y ^ ζ)
        (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) ≤ 20 by norm_num) hQpos) hY0 hG) ?_
      have e1 : (Y ^ (1 - c') + 1) / Y = Y ^ (-c') + 1 / Y := by
        rw [add_div, Real.rpow_sub hY0, Real.rpow_one, Real.rpow_neg hY0.le]
        field_simp
      have h1 : ((J.indices).card : ℝ) / Y ≤ (Y ^ (1 - c') + 1) / Y :=
        div_le_div_of_nonneg_right hcard hY0.le
      have h3 : 1 / Y ≤ Y ^ (-c') := by
        rw [one_div, ← Real.rpow_neg_one]
        exact csmp4_rpow_le_rpow_neg hY1 (by linarith only [hc'1])
      have h4 : 0 ≤ C * (Y ^ ζ) ^ (-2 : ℝ) := mul_nonneg hC (by positivity)
      have h5 : 0 ≤ CTC2 * Y ^ (-(ζ * ε)) := mul_nonneg hCTC2 (by positivity)
      have h6 : 0 ≤ 1 / Y := by positivity
      have h7 : 0 ≤ 2 * G12 m₁ m₂ / Y :=
        div_nonneg (mul_nonneg zero_le_two (hG120 m₁ m₂)) hY0.le
      linarith only [e1, h1, h3, h4, h5, h6, h7, hea_def]
    by_cases hne : J.indices.Nonempty
    swap
    · apply hshort
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ Y ^ (1 - c') := Real.rpow_nonneg hY0.le _
      linarith only [this]
    obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ :=
      csmp4_Jbox J.indices J.orderConnected J.lower J.upper hne
    by_cases hlong : Y ^ (1 - c') ≤ L
    swap
    · apply hshort
      have : ((J.indices).card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
      linarith only [this, not_le.mp hlong]
    have hLK : (Y ^ ζ) ^ ((costsK s : ℝ) ^ 11) ≤ L := by
      rw [← Real.rpow_mul hY0.le]
      refine le_trans (costs_rpow_le hY1 ?_) hlong
      linarith only [hζK, hb4, hc'1]
    obtain ⟨bad', -, htr, hYnn, hw, hOLH⟩ := hgood (m₁ - M, m₂ - M) hn
      (costsPP2 P hP1 hlead S jstar υ Lstar hυ hL b M m₁ m₂ hM) rfl rfl hjjJ
      (csmp4_ccharEnum_injective S) (fun i => rfl) (Anat : ℤ) L
      (by push_cast; linarith only [hAY, hY0]) hLK hLY
    have hJY : ∀ y ∈ J.indices, Yn ≤ y ∧ y < 2 * Yn := fun y hy => by
      have h1 : (Yn : ℝ) ≤ (y : ℝ) := J.lower y hy
      have h2 : (y : ℝ) < 2 * (Yn : ℝ) := J.upper y hy
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hrep := costs_typeII_long hb P hPI hP1 hlead S k hυ hL b θ Q₀ hQ₀ jstar M m₁ m₂ Yn
      hM hm₁.1 hm₂.1 hm₁.2 hm₂.2 hε hε1 hζ0 hζKw hY1 hXL hC hx₀ hRmono hCR0 hCR hJS1 hjjJ
      eQ ex₀ eZ eT J.indices hJY Anat L hAY hAL hsub hdiff bad' htr hYnn hw hOLH
    refine costs_rep_mono hrep ?_
    have h4 : 0 ≤ 2 * Y ^ (-c') := by positivity
    have hfin : C * (Y ^ ζ) ^ (-2 : ℝ) + 2 * G12 m₁ m₂ / Y + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y ≤
        ea + 2 * G12 m₁ m₂ / Y := by
      rw [hea_def]; linarith only [h4]
    exact hfin


end GelfondSarnak.PisotNumeration.COst
