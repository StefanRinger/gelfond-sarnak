import GelfondSarnak.LocalLaws.MixedLargeSTypeIL

/-!
# Case Z, Type I: the statement

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Z, Type I (`g = 1`, `1 ≤ m_1 ≤ X^{2b}`, `Y = X/m_1 ≥ X^{1/2}`, `N = Y^{ζ_1}`): the eventual
scale conditions (`mixeds_typeI_ev`), the short intervals (`|J| ≤ Y^{1-c'} + 1`, empty data
measure) and the long boxes (`mixeds_typeI_long`), with error `O(Y^{-min(ζ_1 ε, c')})`.

Modelled on `PisotNumeration.COst.costs_typeI` (file `PisotNumeration/COstSTypeIm.lean`).

* `mixeds_typeI_ev`: the eventual scale conditions of a long box;
* `mixedSamplingTypeIZ_holds : MixedSamplingTypeIZ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic
  GelfondSarnak.Transfer Finset Filter

/-- The eventual scale conditions of a long Type I box of case Z. -/
theorem mixeds_typeI_ev {s : ℕ} (hs : 1 ≤ s) (r Bp : ℕ) (L₀ x₀ JS Ca qs CR : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) :
    ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y →
      (((1 : ℕ) : ℝ) + 2) * Y ^ (0 : ℝ) ≤ Y ^ (mixedsZeta1 r s * ε) ∧
      L₀ * Y ^ (0 : ℝ) ≤ Y ^ (1 - costsCut s) ∧
      2 * (x₀ + JS + 2) * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ) ∧
      Ca * Y ^ (mixedsZeta1 r s * (5 * ε + 1 / 1000)) ≤ Y ^ (mixedsZeta1 r s / 2) ∧
      2 * (((1 : ℕ) : ℝ) + 1) ^ 2 * Bp *
          Y ^ (mixedsZeta1 r s * (5 * ε + 1 / 1000) + s - 1 / 100) ≤
        Y ^ ((1 - costsCut s) * (s - mixedsZeta1 r s / 2)) ∧
      (1 + (Bp : ℝ)) * Y ^ (2 * csmp3Tau s + 2 * mixedsZeta1 r s + 2 * r * mixedsZeta1 r s) ≤
        Y ^ (1 : ℝ) ∧
      2 * Y ^ (mixedsZeta1 r s / 10) ≤ Y ^ mixedsZeta1 r s ∧
      qs * Y ^ (0 : ℝ) ≤ Y ^ (mixedsZeta1 r s * (ε / 2)) ∧
      (CR * 5 ^ s + 1) * Y ^ (mixedsZeta1 r s / 1000 + s) ≤
        Y ^ (mixedsZeta1 r s * mixedsLstar r s) := by
  have hζ0 := mixedsZeta1_pos r s
  obtain ⟨hζKw, hζτ⟩ := mixeds_zeta_facts r s
  have hτ1 := csmp3Tau_le hs
  have hKc : (((mixedK r s + 2 * r : ℕ) : ℝ)) = (mixedK r s : ℝ) + 2 * r := by push_cast; ring
  have hK0 : 0 ≤ mixedsZeta1 r s * (mixedK r s : ℝ) := by positivity
  have hr0 : 0 ≤ mixedsZeta1 r s * (r : ℝ) := by positivity
  rw [hKc] at hζKw
  have hζ6 : mixedsZeta1 r s * 3 ≤ 1 / 200 := by nlinarith [hK0, hr0]
  have hζr : mixedsZeta1 r s * (2 * r + 3) ≤ 1 / 200 := by nlinarith [hK0, hr0]
  have hc1 := costsCut_le s
  have hc0 := costsCut_pos s
  have hcs := costs_cut_s s
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hL := mixedsLstar_zeta r s
  have hcζ : 0 ≤ costsCut s * mixedsZeta1 r s := by positivity
  have hζε : mixedsZeta1 r s * ε ≤ mixedsZeta1 r s * (1 / 100000) :=
    mul_le_mul_of_nonneg_left hε1 hζ0.le
  have hζ1 : mixedsZeta1 r s ≤ 1 := hζτ.trans (by linarith only [hτ1])
  have e1 := csamp_ev_mul_le (((1 : ℕ) : ℝ) + 2)
    (show (0 : ℝ) < mixedsZeta1 r s * ε by positivity)
  have e2 := csamp_ev_mul_le L₀ (show (0 : ℝ) < 1 - costsCut s by linarith)
  have e3 := csamp_ev_mul_le (2 * (x₀ + JS + 2)) (show (0 : ℝ) < 1 by norm_num)
  have e4 := csamp_ev_mul_le Ca
    (show mixedsZeta1 r s * (5 * ε + 1 / 1000) < mixedsZeta1 r s / 2 by nlinarith)
  have e5 := csamp_ev_mul_le (2 * (((1 : ℕ) : ℝ) + 1) ^ 2 * Bp)
    (show mixedsZeta1 r s * (5 * ε + 1 / 1000) + s - 1 / 100 <
      (1 - costsCut s) * (s - mixedsZeta1 r s / 2) by nlinarith)
  have e6 := csamp_ev_mul_le (1 + (Bp : ℝ))
    (show 2 * csmp3Tau s + 2 * mixedsZeta1 r s + 2 * r * mixedsZeta1 r s < 1 by nlinarith)
  have e7 := csamp_ev_mul_le 2 (show mixedsZeta1 r s / 10 < mixedsZeta1 r s by linarith)
  have e8 := csamp_ev_mul_le qs (show (0 : ℝ) < mixedsZeta1 r s * (ε / 2) by positivity)
  have e9 := csamp_ev_mul_le (CR * 5 ^ s + 1)
    (show mixedsZeta1 r s / 1000 + s < mixedsZeta1 r s * mixedsLstar r s by nlinarith)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and e9))))))))
  exact ⟨max Y₁ 1, le_max_right _ _, fun Y hY => hY₁ Y (le_trans (le_max_left _ _) hY)⟩

/-- With `s = 1` and `|S_z| = 1` the only Zeckendorf copy is the reference copy. -/
theorem mixeds_zc_single {r : ℕ} {Sz : Finset ℕ} {S : Fin r → Finset ℕ} (hSz1 : Sz.card = 1)
    (jstar : Fin (mixedPositions Sz S).card)
    (hj : ccharEnum (mixedPositions Sz S) jstar ∈ Sz) :
    ∀ j ∈ mixedZc Sz S, j = jstar := by
  intro j hjz
  have hj' : ccharEnum (mixedPositions Sz S) j ∈ Sz := (Finset.mem_filter.mp hjz).2
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hSz1
  have hmem : ∀ x ∈ Sz, x = p := fun x hx => by
    rw [hp] at hx; exact Finset.mem_singleton.mp hx
  exact csmp4_ccharEnum_injective _ ((hmem _ hj').trans (hmem _ hj).symm)

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Z, Type I (`g = 1`): for
`1 ≤ m_1 ≤ X^{2b}` every summation interval `J ⊆ [Y, 2Y)`, `Y = X/m_1`, has the local
representation of case Z at `N = Y^{ζ_1}` with error `O(Y^{-c})`. -/
theorem mixedSamplingTypeIZ_holds : MixedSamplingTypeIZ := by
  intro P hPpos hP1 hlead r q hq _hqi Sz S hSz _hS hsz k
  have hPI : IntegerValued P := mixeds_integerValued hPpos
  set s := P.natDegree with hs_def
  set ζ := mixedsZeta1 r s with hζ_def
  set bexp := mixedsBexp r s with hbexp_def
  set Ps := mixedPositions Sz S with hPs
  have hζ0 : 0 < ζ := mixedsZeta1_pos r s
  obtain ⟨-, hζτ⟩ := mixeds_zeta_facts r s
  have hτ1 := csmp3Tau_le hP1
  have hζ1 : ζ ≤ 1 := hζτ.trans (by linarith only [hτ1])
  have hb0 : 0 < bexp := mixedsBexp_pos r hP1
  have hb4 : bexp ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hP1
  have hbζ : 4000 * (s : ℝ) * bexp ≤ ζ := by
    have h := min_le_right (1 / 8 : ℝ) (ζ / (4000 * s))
    have h' : bexp ≤ ζ / (4000 * s) := h
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le P.natDegree (csmp4A P) hBp
  have hPsne : Ps.Nonempty := by
    obtain ⟨p, hp⟩ := hSz
    exact ⟨p, by simp only [hPs, mixedPositions, Finset.mem_union]; exact Or.inl hp⟩
  set JS : ℝ := (Ps.max' hPsne : ℝ) + 1 with hJS_def
  have hJS1 : 1 ≤ JS := by
    have := Nat.cast_nonneg (α := ℝ) (Ps.max' hPsne); linarith only [this]
  have hjjJ : ∀ j, (ccharEnum Ps j : ℝ) ≤ JS := fun j => by
    have h1 := Ps.le_max' _ (csmp4_ccharEnum_mem Ps j)
    have : (ccharEnum Ps j : ℝ) ≤ (Ps.max' hPsne : ℝ) := by exact_mod_cast h1
    linarith only [this]
  -- the grid count
  obtain ⟨κ, L₀, hκ, hgb⟩ := costs_gridbad_card mixedZeckA_bounded hP1 (η := ζ / 2)
    (by positivity) (by linarith only [hζ1])
  set κ' := min κ (1 / 2) with hκ'_def
  have hκ'0 : 0 < κ' := lt_min hκ (by norm_num)
  have hE0 : 0 < costsEps0 s := lt_min (by norm_num) (costsEpsOff_pos hP1)
  refine ⟨min (costsEps0 s) (κ' / (7 * ζ)), lt_min hE0 (by positivity), fun ε hε hεε₁ => ?_⟩
  rw [lt_min_iff] at hεε₁
  obtain ⟨hεE, hεκ⟩ := hεε₁
  have hε1 : ε ≤ 1 / 100000 := hεE.le.trans (min_le_left _ _)
  have h7 : 7 * (ζ * ε) ≤ κ' := by
    rw [lt_div_iff₀ (by positivity)] at hεκ; linarith only [hεκ]
  obtain ⟨C, Y₀b, hC, hY₀b, hbox⟩ := mixeds_typeI_box r s hP1 q hq (csmp4Bp P) hBp (Ca := Ca)
    hJS1 ε hε hεE.le ζ hζ0 le_rfl
  obtain ⟨Y₁, hY₁, hev⟩ := mixeds_typeI_ev hP1 r (csmp4Bp P) L₀ x₀ JS Ca (∑ a, (q a : ℝ)) CR hε
    hε1
  set c' := costsCut s with hc'_def
  have hc'0 : 0 < c' := costsCut_pos _
  have hc'1 : c' ≤ 1 / 200 := costsCut_le _
  set cerr := min (ζ * ε) c' with hcerr_def
  have hcerr0 : 0 < cerr := lt_min (by positivity) hc'0
  set C0 := C + costsCGB 1 Ps.card (costlM (mixedsLstar r s) ε - costlH ε) +
    costsCTC 1 Ps.card (csmp4Bp P) s CR + 1 with hC0_def
  have hC0 : 0 ≤ C0 := by
    have h1 : 0 ≤ costsCGB 1 Ps.card (costlM (mixedsLstar r s) ε - costlH ε) := by
      unfold costsCGB costsCA; positivity
    have h2 : 0 ≤ costsCTC 1 Ps.card (csmp4Bp P) s CR := by
      unfold costsCTC; positivity
    linarith only [h1, h2, hC]
  set Y₀ := max Y₀b Y₁ with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₁ (le_max_right _ _)
  refine ⟨C0 + 2, cerr, Y₀ ^ 2, by linarith only [hC0], hcerr0, one_le_pow₀ hY₀1,
    fun X hX θ α Q₀ hQ₀ jstar hj m₁ hm₁ hm₁X J => ?_⟩
  have hS1 : s = 1 → ∀ j ∈ mixedZc Sz S, j = jstar := by
    intro h1
    rcases hsz with h | h
    · exfalso; omega
    · exact mixeds_zc_single h jstar hj
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hY₀1) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  suffices key : ∀ Y : ℝ, Y = X / m₁ → ∀ Jf : Finset ℕ, Set.OrdConnected (Jf : Set ℕ) →
      (∀ n ∈ Jf, Y ≤ n) → (∀ n ∈ Jf, (n : ℝ) < 2 * Y) →
      MixedCharLocalRepZ (mixedsSh s hP1 1 (Or.inl rfl) Ps.card (mixedZc Sz S) jstar r q)
        ε (Y ^ ζ) k (θ (ccharEnum Ps jstar)) Y (fun y => mixedPhase P q Sz S θ α Q₀ (m₁ * y)) Jf
        ((C0 + 2) * Y ^ (-cerr)) by
    exact key _ rfl J.indices J.orderConnected J.lower J.upper
  intro Y hYdef Jf hJo hJl hJu
  have hm₁0 : (0 : ℝ) < m₁ := lt_of_lt_of_le one_pos hm₁r
  have hXY : X = m₁ * Y := by rw [hYdef]; field_simp
  have hYX12 : X ^ (1 / 2 : ℝ) ≤ Y := by
    have h1 : X / X ^ (2 * bexp) ≤ Y := by
      rw [hYdef]; exact div_le_div_of_nonneg_left hX0.le hm₁0 hm₁X
    have h2 : X / X ^ (2 * bexp) = X ^ (1 - 2 * bexp) := by
      rw [Real.rpow_sub hX0, Real.rpow_one]
    have h3 : X ^ (1 / 2 : ℝ) ≤ X ^ (1 - 2 * bexp) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hb4])
    rw [h2] at h1; exact h3.trans h1
  have hY₀Y : Y₀ ≤ Y := by
    refine le_trans ?_ hYX12
    refine csmp4_le_rpow_of (by linarith only [hY₀1]) (by norm_num) ?_
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hX
  have hY1 : 1 ≤ Y := le_trans hY₀1 hY₀Y
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hms : (m₁ : ℝ) ^ s ≤ (Y ^ ζ) ^ (1 / 1000 : ℝ) := by
    have h1 : (m₁ : ℝ) ^ s ≤ (X ^ (2 * bexp)) ^ s :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm₁X _
    have h2 : (X ^ (2 * bexp)) ^ s = X ^ (2 * bexp * s) := by
      rw [← Real.rpow_mul_natCast hX0.le]
    have h3 : X ^ (2 * bexp * s) ≤ X ^ ((1 / 2 : ℝ) * (ζ / 1000)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hbζ])
    have h4 : X ^ ((1 / 2 : ℝ) * (ζ / 1000)) = (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) :=
      Real.rpow_mul hX0.le _ _
    have h5 : (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) ≤ Y ^ (ζ / 1000) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hYX12 (by positivity)
    have h6 : (Y ^ ζ) ^ (1 / 1000 : ℝ) = Y ^ (ζ / 1000) := by
      rw [← Real.rpow_mul hY0.le]; ring_nf
    rw [h6]; rw [h2] at h1; rw [h4] at h3; exact h1.trans (h3.trans h5)
  have hYb : Y₀b ≤ Y := le_trans (le_max_left _ _) hY₀Y
  obtain ⟨eQ, eL₀, ex₀, eup, elow, eZ, eT, eqq, eV⟩ := hev Y (le_trans (le_max_right _ _) hY₀Y)
  have hG : ∀ n, ‖(fun y => mixedPhase P q Sz S θ α Q₀ (m₁ * y)) n‖ ≤ 1 := fun n => by
    simp only [mixedPhase]; rw [eR_eq_e, GelfondSarnak.norm_e]
  have hYc : ∀ x : ℝ, cerr ≤ x → Y ^ (-x) ≤ Y ^ (-cerr) := fun x hx =>
    csmp4_rpow_le_rpow_neg hY1 hx
  have hYpos : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have hQpos : 0 < costlQ ε (Y ^ ζ) := by unfold costlQ; positivity
  -- the frame for the short intervals
  have hε1' : ε ≤ 1 := by linarith only [hε1]
  have hN0 : 0 < Y ^ ζ := by positivity
  have hN1' : 1 < Y ^ ζ := by
    rw [Real.rpow_zero, mul_one] at eQ
    by_contra h
    push Not at h
    have : (Y ^ ζ) ^ ε ≤ 1 := Real.rpow_le_one hN0.le h hε.le
    have e : (Y ^ ζ) ^ ε = Y ^ (ζ * ε) := by rw [← Real.rpow_mul hY0.le]
    push_cast at eQ
    linarith
  have hqN : ∀ a, (q a : ℝ) ≤ (Y ^ ζ) ^ (ε / 2) := by
    intro a
    rw [Real.rpow_zero, mul_one] at eqq
    have h1 : (q a : ℝ) ≤ ∑ b, (q b : ℝ) :=
      Finset.single_le_sum (fun b _ => Nat.cast_nonneg (q b)) (Finset.mem_univ a)
    have h2 : (Y ^ ζ) ^ (ε / 2) = Y ^ (ζ * (ε / 2)) := by rw [← Real.rpow_mul hY0.le]
    rw [h2]; linarith
  have hne : 0 < costlUpperCount (mixedsShF s hP1 1 (Or.inl rfl) Ps.card jstar r) ε :=
    mixeds_upperCount_pos _ hε hε1' (mixedsLstar_ge r s)
  have hfr := mixeds_frameOK_cs hP1 (Or.inl rfl) jstar q hq hε hε1' hN1' hqN hne
  have hshort : (Jf.card : ℝ) ≤ Y ^ (1 - c') + 1 →
      MixedCharLocalRepZ (mixedsSh s hP1 1 (Or.inl rfl) Ps.card (mixedZc Sz S) jstar r q)
        ε (Y ^ ζ) k (θ (ccharEnum Ps jstar)) Y (fun y => mixedPhase P q Sz S θ α Q₀ (m₁ * y)) Jf
        ((C0 + 2) * Y ^ (-cerr)) := fun hcard => by
    refine mixeds_rep_mono (mixeds_rep_empty _ hfr (mixeds_hypZ_empty _ _ ε (Y ^ ζ)
      (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
      (show (0 : ℝ) ≤ 20 by norm_num) hQpos) hY0 hG) ?_
    have e1 : (Y ^ (1 - c') + 1) / Y = Y ^ (-c') + 1 / Y := by
      rw [add_div, Real.rpow_sub hY0, Real.rpow_one, Real.rpow_neg hY0.le]
      field_simp
    have h1 : (Jf.card : ℝ) / Y ≤ (Y ^ (1 - c') + 1) / Y :=
      div_le_div_of_nonneg_right hcard hY0.le
    have h2 : Y ^ (-c') ≤ Y ^ (-cerr) := hYc _ (min_le_right _ _)
    have h3 : 1 / Y ≤ Y ^ (-cerr) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact hYc _ (le_trans (min_le_right _ _) (by linarith only [hc'1]))
    have h4 : 2 * Y ^ (-cerr) ≤ (C0 + 2) * Y ^ (-cerr) :=
      mul_le_mul_of_nonneg_right (by linarith only [hC0]) hYpos
    linarith only [e1, h1, h2, h3, h4]
  by_cases hJne : Jf.Nonempty
  swap
  · apply hshort
    rw [Finset.not_nonempty_iff_eq_empty.mp hJne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Y ^ (1 - c') := Real.rpow_nonneg hY0.le _
    linarith only [this]
  obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ := csmp4_Jbox Jf hJo hJl hJu hJne
  by_cases hlong : Y ^ (1 - c') ≤ L
  swap
  · apply hshort
    have : (Jf.card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
    linarith only [this, not_le.mp hlong]
  have hrep := mixeds_typeI_long P hPI hP1 hlead q hq Sz S k θ α Q₀ hQ₀ jstar hj hS1 m₁ hm₁
    hε hεE.le hgb (min_le_left _ _) hκ'0 (min_le_right _ _) h7 hbox hC hCa hx₀ hRmono hCR0
    hCR hJS1 hjjJ hXY hY1 hms hYb eQ eL₀ ex₀ eup elow eZ eT eqq eV Jf Anat L hAY hLY hAL hsub
    hdiff hlong
  refine mixeds_rep_mono hrep ?_
  have h1 : Y ^ (-(ζ * ε)) ≤ Y ^ (-cerr) := hYc _ (min_le_left _ _)
  have h2 : C0 * Y ^ (-(ζ * ε)) ≤ (C0 + 2) * Y ^ (-cerr) :=
    mul_le_mul (by linarith only) h1 (Real.rpow_nonneg hY0.le _) (by linarith only [hC0])
  exact h2

end GelfondSarnak.LocalLaws
