import GelfondSarnak.AutomataComparison.PowerSupport
import GelfondSarnak.AutomataComparison.TypeIPreparation
import GelfondSarnak.Automata.UniformAutomaticSubstitution
import GelfondSarnak.Power.TypeIScaleParameters
import GelfondSarnak.Power.OriginalTaylorUniform
import GelfondSarnak.Power.OriginalRowBadBudget
import GelfondSarnak.Power.TypeIRowNonresonance
import GelfondSarnak.Power.OriginalShiftedPowerCounting
import GelfondSarnak.Power.EventualActualLowerSlopes
import GelfondSarnak.Power.PolynomialModels

/-! # Type-I `WindowTranslation` preparation for nonintegral-power inputs

Constructs the unconditional Type-I branch of `Targets.WindowPreparation` for
every nonintegral real power input `x ↦ scale * x ^ c` (`0 < scale`, `1 < c`,
`c ∉ ℤ`), base `q ≥ 2`, finite family of `ResetFrame` automata at injective
integer shifts `position`, bounded zero-invariant outputs, and twist degree
`1 ≤ twistDegree`.

Uses `powerLocalFixedCapped` (from `PowerSupport.lean`) to discharge the condition
`localEpsilon fixed ≤ cap` for the `Targets.WindowTemplate` / `Targets.WindowConfiguration` records,
together with `Automata.exists_eventual_automaticWindowSubstitution` and the shared
`power_intervalSum_sub_windowSubstitutionMean_le` error bridge.

The proof follows the decomposition of `Power/PowerTypeI.lean`
(`powerTypeI_eventual_Y_misc`, `powerTypeI_scale_and_modulus_prep`,
`powerTypeI_row_and_root_prep`, `powerTypeI_translation_bound`,
`powerTypeI_offset_tests`, `powerTypeI_piece_floorBounds`,
`powerTypeI_piece_match`, `powerTypeI_single_piece`) so Lean never unfolds
`denom_zeta`, `weightF`, or `weightG` inside per-modulus elaboration. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators
open Polynomial Parameters Targets Filter Transfer PowerTransfer TestGeometry Local Arithmetic

/-! ### Auxiliary lemmas -/

private def ptiRowLabelEquiv (s : ℕ) :
    Fin s ≃ OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s) where
  toFun j := ((⟨0, by decide⟩ : Fin 1), ⟨(⟨0, by decide⟩ : Fin 1), j⟩)
  invFun row := row.2.2
  left_inv _ := rfl
  right_inv row := by
    rcases row with ⟨g, ⟨h, j⟩⟩
    have hg : g = ⟨0, by decide⟩ := Fin.ext (by omega)
    have hh : h = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hg; subst hh; rfl

private def ptiLocalDatum (shape : LocalShape) (c scale : ℝ)
    (hnonint : c ∉ Set.range Int.cast) (hscale : 0 < scale)
    (positions : LocalLabel shape → ℕ) (twist : Polynomial ℝ)
    (htwist : twist.natDegree ≤ shape.twistDegree)
    (center : ℝ) (hcenter : 0 < center) (m : ℕ) (hm : 1 ≤ m)
    (step : ℕ) (hstep : 1 ≤ step) : LocalDatum shape where
  polynomial label :=
    powerTypeIPolynomial c scale shape.degree center (m : ℝ) (positions label : ℝ)
  exactDegree label :=
    powerTypeIPolynomial_exactDegree hnonint hcenter hscale.ne'
      (by exact_mod_cast (by omega : 0 < m)) shape.degree (positions label : ℝ)
  leading _ := scale * (m : ℝ) ^ c * powerBinomial c shape.degree * center ^ (c - (shape.degree : ℝ))
  leading_eq label := by
    rw [Polynomial.leadingCoeff,
      powerTypeIPolynomial_exactDegree hnonint hcenter hscale.ne'
        (by exact_mod_cast (by omega : 0 < m)) shape.degree (positions label : ℝ)]
    exact powerTypeIPolynomial_top hnonint hcenter scale shape.degree (m : ℝ) (positions label : ℝ)
  step := step
  step_pos := hstep
  returnModulus := 1
  returnModulus_pos := by decide
  twist := powerShiftedTwist shape twist (fun _ => (m : ℝ)) center
  twistDegree_le := powerShiftedTwist_natDegree_le shape twist (fun _ => (m : ℝ)) center htwist

private theorem pti_floorBad_average_le {shape : LocalShape} {L : ℕ} {Y Ccount decay : ℝ}
    (hY : 0 < Y) (A : ℤ) (c scale gain : ℝ) (m : ℕ)
    (positions : LocalLabel shape → ℕ)
    (hlabel : ∀ label : LocalLabel shape,
      ((Finset.Ico A (A + (L : ℤ))).filter (fun z : ℤ =>
        circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain))).card / Y ≤ Ccount * Y ^ (-decay)) :
    Y⁻¹ * ∑ n ∈ Finset.range L,
      (if ∃ label : LocalLabel shape,
        circleNorm (scale * ((m : ℝ) * ((A + (n : ℤ)) : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain) then (1 : ℝ) else 0) ≤
    (Fintype.card (LocalLabel shape) : ℝ) * Ccount * Y ^ (-decay) := by
  let S : Finset ℤ := Finset.Ico A (A + (L : ℤ))
  have hsum_eq :
      ∑ n ∈ Finset.range L,
        (if ∃ label : LocalLabel shape,
          circleNorm (scale * ((m : ℝ) * ((A + (n : ℤ)) : ℝ) + (positions label : ℝ)) ^ c) ≤
            Y ^ (-gain) then (1 : ℝ) else 0) =
      ((S.filter (fun z : ℤ => ∃ label : LocalLabel shape,
        circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_nbij (fun n : ℕ => A + (n : ℤ))
      (fun n hn => by
        obtain ⟨hr, hcond⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by dsimp only; omega, by have := Finset.mem_range.mp hr; dsimp only; omega⟩,
            by simpa only [Int.cast_add, Int.cast_natCast] using hcond⟩)
      (fun _ _ _ _ h => by dsimp only at h; omega)
      (fun z hz => by
        obtain ⟨hzS, hcond⟩ := Finset.mem_filter.mp hz
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hzS
        refine ⟨(z - A).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by dsimp only; omega⟩
        have hcast : A + (((z - A).toNat : ℕ) : ℤ) = z := by omega
        simpa only [hcast] using hcond) :
      ((Finset.range L).filter _).card = (S.filter _).card)
  rw [hsum_eq]
  have hsub :
      S.filter (fun z : ℤ => ∃ label : LocalLabel shape,
        circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain)) ⊆
      (Finset.univ : Finset (LocalLabel shape)).biUnion (fun label =>
        S.filter (fun z : ℤ =>
          circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
            Y ^ (-gain))) := by
    intro z hz
    obtain ⟨hzS, label, hnear⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨label, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzS, hnear⟩⟩
  have hcard :
      ((S.filter (fun z : ℤ => ∃ label : LocalLabel shape,
        circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain))).card : ℝ) ≤
      ∑ label : LocalLabel shape,
        ((S.filter (fun z : ℤ =>
          circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
            Y ^ (-gain))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc Y⁻¹ * _
      ≤ Y⁻¹ * ∑ label : LocalLabel shape,
          ((S.filter (fun z : ℤ =>
            circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
              Y ^ (-gain))).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr hY.le)
    _ = ∑ label : LocalLabel shape,
          ((S.filter (fun z : ℤ =>
            circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
              Y ^ (-gain))).card : ℝ) / Y := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; rw [div_eq_inv_mul]
    _ ≤ ∑ _label : LocalLabel shape, Ccount * Y ^ (-decay) :=
        Finset.sum_le_sum (fun label _ => hlabel label)
    _ = (Fintype.card (LocalLabel shape) : ℝ) * Ccount * Y ^ (-decay) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem pti_eventually_localAffineForm {shape : LocalShape}
    (fixed : LocalFixed shape) {c scale epsilon : ℝ}
    (heps : 0 < epsilon) (hepsCap : epsilon ≤ 1 / 1000000) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (grid : LocalGrid fixed epsilon N) {count : ℕ}
        (data : LocalData shape count) (omega : ℝ)
        (center : Fin count → ℝ) (multiplier : Fin count → ℕ)
        (position : LocalLabel shape → ℕ),
        (∀ label : LocalLabel shape, (position label : ℝ) ≤ N ^ (2 : ℕ)) →
        (∀ index : Fin count, 0 < data.mass index →
          1 ≤ multiplier index ∧
          originalPowerRowWeight (Group := Fin 1) (fun _ : Fin 1 => shape.degree) c scale N
            (((multiplier index ^ shape.degree * grid.commonModulus : ℕ) : ℝ))
            (fun _ => (multiplier index : ℝ)) (center index) (fun _ => omega)
            ((data.datum index).step : ℤ) ≠ 0 ∧
          ∀ label : LocalLabel shape,
            (data.datum index).polynomial label =
              powerTypeIPolynomial c scale shape.degree (center index)
                (multiplier index : ℝ) (position label : ℝ)) →
        LocalAffineForm grid data (fun _ _ _ => omega) := by
  let cTail : ℝ := (shape.degree : ℝ) * (4 : ℝ) ^ shape.degree
  have hEv1 : ∀ᶠ N : ℝ in atTop, cTail * N ^ (-(8 : ℝ)) ≤ N ^ (-(1 : ℝ)) :=
    eventually_const_mul_rpow_le cTail (by norm_num : (-8 : ℝ) < -1)
  have hEv3 : ∀ᶠ N : ℝ in atTop, 3 * (localInnerLength fixed epsilon N : ℝ) ≤ N ^ (2 : ℕ) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with N hN
    have hRefGe2 : 2 ≤ shape.base fixed.reference.2.1 := shape.base_ge_two _
    have hSel := (primeScale_bounds hRefGe2 (by linarith) heps.le).2
    have hQ : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
      simpa only [localRadix, selectedRadix, primeScaleHeight, Real.logb, Int.floor_toNat] using hSel
    have hIn1 : (localInnerLength fixed epsilon N : ℝ) ≤ N := by
      change ((localRadix fixed epsilon N ^ 300 : ℕ) : ℝ) ≤ N
      rw [Nat.cast_pow]
      calc (localRadix fixed epsilon N : ℝ) ^ 300
          ≤ (N ^ epsilon) ^ 300 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
        _ = N ^ (300 * epsilon) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
        _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = N := Real.rpow_one N
    nlinarith
  filter_upwards [eventually_ge_atTop (3 : ℝ), hEv1, hEv3] with N hN3 hTail hInner
  intro grid count data omega center multiplier position hPos hData index hmass x
  refine ⟨fun _ _ => rfl, ?_⟩
  intro z hz _ label
  obtain ⟨hmPos, hSupport, hPoly⟩ := hData index hmass
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  obtain ⟨remainder, hdeg, hcongr, hremBound⟩ := powerTypeI_local_affine_single
    (c := c) (scale := scale) (N := N) (center := center index) (omega := omega)
    (s := shape.degree) (commonModulus := grid.commonModulus) (multiplier := multiplier index)
    (step := (data.datum index).step) (position := position label)
    shape.degree_pos hNpos grid.commonModulus_pos hmPos hSupport z
  refine ⟨remainder, hdeg, ?_, ?_⟩
  · intro t _
    obtain ⟨multiple, hmult⟩ := hcongr t
    exact ⟨multiple, by rw [hPoly label]; exact hmult⟩
  · intro u hu
    have hzLe : |(z : ℝ)| ≤ 2 * N ^ (2 : ℕ) := by simpa only [Real.rpow_natCast] using hz
    have huLe : |u| ≤ N ^ (2 : ℕ) := hu.trans hInner
    have hSumMax : |(z : ℝ)| + (position label : ℝ) + |u| ≤ 4 * N ^ (2 : ℕ) := by
      have hp := hPos label
      have hN2nn : 0 ≤ N ^ (2 : ℕ) := by positivity
      linarith
    have hTerm : ∀ j ∈ Finset.Icc 1 shape.degree,
        N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + (position label : ℝ) + |u|) ^ j ≤
        (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) := by
      intro j hj
      obtain ⟨hj1, hjS⟩ := Finset.mem_Icc.mp hj
      have h4 : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ shape.degree :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hjS
      have hNpow : N ^ (-((10 * j : ℕ) : ℝ)) * (N ^ (2 : ℕ)) ^ j = N ^ (-((8 * j : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast N 2, ← Real.rpow_natCast (N ^ ((2 : ℕ) : ℝ)) j,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
        congr 1; push_cast; ring
      have h8le : -((8 * j : ℕ) : ℝ) ≤ -(8 : ℝ) := by
        have : (8 : ℝ) ≤ ((8 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 8 * j)
        linarith
      calc N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + (position label : ℝ) + |u|) ^ j
          ≤ N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ (2 : ℕ)) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSumMax j)
              (Real.rpow_nonneg hNpos.le _)
        _ = (4 : ℝ) ^ j * (N ^ (-((10 * j : ℕ) : ℝ)) * (N ^ (2 : ℕ)) ^ j) := by
            rw [mul_pow]; ring
        _ = (4 : ℝ) ^ j * N ^ (-((8 * j : ℕ) : ℝ)) := by rw [hNpow]
        _ ≤ (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) :=
            mul_le_mul h4 (Real.rpow_le_rpow_of_exponent_le hN1 h8le)
              (Real.rpow_nonneg hNpos.le _) (by positivity)
    have hCard : ((Finset.Icc 1 shape.degree).card : ℝ) ≤ shape.degree := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : shape.degree + 1 - 1 ≤ shape.degree)
    have hBound :
        ∑ j ∈ Finset.Icc 1 shape.degree,
          N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + (position label : ℝ) + |u|) ^ j ≤
        cTail * N ^ (-(8 : ℝ)) := by
      calc _ ≤ ∑ _j ∈ Finset.Icc 1 shape.degree, (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) :=
            Finset.sum_le_sum hTerm
        _ = ((Finset.Icc 1 shape.degree).card : ℝ) * ((4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (shape.degree : ℝ) * ((4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ))) :=
            mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = cTail * N ^ (-(8 : ℝ)) := by dsimp only [cTail]; ring
    have hRefGe2 : 2 ≤ shape.base fixed.reference.2.1 := shape.base_ge_two _
    have hSel := primeScale_bounds hRefGe2 hN1 heps.le
    have hQpos : (0 : ℝ) < (localRadix fixed epsilon N : ℝ) ^ 10 := by
      have h1 : (0 : ℝ) < N ^ epsilon / (shape.base fixed.reference.2.1 : ℝ) := by positivity
      have h2 : (0 : ℝ) < (localRadix fixed epsilon N : ℝ) :=
        h1.trans_le (by simpa only [localRadix, selectedRadix, primeScaleHeight, Real.logb, Int.floor_toNat] using hSel.1)
      positivity
    have hQ10LeN : (localRadix fixed epsilon N : ℝ) ^ 10 ≤ N := by
      have hQ : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
        simpa only [localRadix, selectedRadix, primeScaleHeight, Real.logb, Int.floor_toNat] using hSel.2
      calc (localRadix fixed epsilon N : ℝ) ^ 10
          ≤ (N ^ epsilon) ^ 10 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
        _ = N ^ (10 * epsilon) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
        _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N
    have hQinv : N ^ (-(1 : ℝ)) ≤ ((localRadix fixed epsilon N : ℝ) ^ 10)⁻¹ := by
      rw [Real.rpow_neg hNpos.le, Real.rpow_one]; exact inv_anti₀ hQpos hQ10LeN
    exact ((hremBound u).trans hBound).trans (hTail.trans hQinv)

/-- Opaque-parameter eventual elementary growth bounds in `Y` for Type-I power inputs. -/
private theorem powerTypeI_eventual_Y_misc
    {scale c rhoUpper tau zeta gain_taylor tau_arc epsilon_loc_max errExp rootExp windowLen : ℝ}
    {r_an : ℕ}
    (hscale : 0 < scale) (hc : 1 < c) (hrhoPos : 0 < rhoUpper) (hrAnPos : 0 < r_an)
    (htauPos : 0 < tau) (htauSixth : tau ≤ 1 / 6)
    (hzetaPos : 0 < zeta) (hzetaTau100 : zeta ≤ tau / 100)
    (hepsLocArc : 3 * zeta * epsilon_loc_max ≤ min gain_taylor tau_arc / 2)
    (hgainTaylorPos : 0 < gain_taylor) (htauArcPos : 0 < tau_arc)
    (hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen)
    (herrZeta : errExp ≤ zeta / rhoUpper)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (herrFloor : errExp ≤ gain_taylor / (4 * (r_an : ℝ) * rhoUpper))
    (hrootLeZeta : rootExp ≤ zeta / 4) :
    ∀ᶠ Y : ℝ in atTop,
      (4 : ℝ) ≤ Y ^ zeta ∧
      (2 : ℝ) ≤ Y ^ (2 * tau) ∧
      Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau) ∧
      Y ^ (3 * tau) ≤ Y ∧
      Y ^ (2 * zeta) + 1 ≤ Y ∧
      scale * (5 : ℝ) ^ c ≤ Y ^ (2 : ℝ) ∧
      Y ^ (-gain_taylor) ≤ 1 / 2 ∧
      1 ≤ scale * Y ^ c ∧
      Y ^ (2 + c * rhoUpper) + 2 ≤ Y ^ (zeta * windowLen) ∧
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
        6 * Y ^ (-(3 * zeta * epsilon_loc_max)) ∧
      (Y ^ zeta) ^ (-(1 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) ∧
      (Y ^ zeta) ^ (-(9 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) ∧
      (Y ^ zeta) ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper) ∧
      Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) ≤ Y ^ (-errExp * rhoUpper) := by
  have h4 : ∀ᶠ Y : ℝ in atTop, (4 : ℝ) ≤ Y ^ zeta :=
    (tendsto_rpow_atTop hzetaPos).eventually (eventually_ge_atTop 4)
  have h2tau : ∀ᶠ Y : ℝ in atTop, (2 : ℝ) ≤ Y ^ (2 * tau) :=
    (tendsto_rpow_atTop (by positivity)).eventually (eventually_ge_atTop 2)
  have hsumTau : ∀ᶠ Y : ℝ in atTop, Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_const_mul_rpow_le (2 : ℝ) (show 2 * tau + zeta < 3 * tau by linarith)]
      with Y hY1 h2
    have h1 : Y ^ (2 * zeta) ≤ Y ^ (2 * tau + zeta) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    linarith
  have h3tauLe : ∀ᶠ Y : ℝ in atTop, Y ^ (3 * tau) ≤ Y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by linarith : 3 * tau ≤ 1)
  have h2zeta1 : ∀ᶠ Y : ℝ in atTop, Y ^ (2 * zeta) + 1 ≤ Y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_const_mul_rpow_le (2 : ℝ) (show 2 * zeta < 1 by linarith)] with Y hY1 h2
    have h1 : (1 : ℝ) ≤ Y ^ (2 * zeta) := by
      have hexp : (0 : ℝ) ≤ 2 * zeta := by positivity
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hY1 hexp
    rw [Real.rpow_one] at h2; linarith
  have hsc : ∀ᶠ Y : ℝ in atTop, scale * (5 : ℝ) ^ c ≤ Y ^ (2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).eventually (eventually_ge_atTop _)
  have htayHalf : ∀ᶠ Y : ℝ in atTop, Y ^ (-gain_taylor) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop hgainTaylorPos).eventually (eventually_ge_atTop (2 : ℝ))]
      with Y hY1 hY
    rw [Real.rpow_neg (by linarith)]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hY
  have hlow1 : ∀ᶠ Y : ℝ in atTop, 1 ≤ scale * Y ^ c := by
    filter_upwards [(tendsto_rpow_atTop (by linarith : 0 < c)).eventually
      (eventually_ge_atTop (1 / scale))] with Y hY
    have h := mul_le_mul_of_nonneg_left hY hscale.le
    rw [mul_one_div_cancel hscale.ne'] at h
    exact h
  have hwinRoom : ∀ᶠ Y : ℝ in atTop, Y ^ (2 + c * rhoUpper) + 2 ≤ Y ^ (zeta * windowLen) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_const_mul_rpow_le (3 : ℝ) (show 2 + c * rhoUpper < zeta * windowLen by linarith)]
      with Y hY1 h3
    have h1 : (1 : ℝ) ≤ Y ^ (2 + c * rhoUpper) :=
      Real.one_le_rpow hY1 (by nlinarith only [hc, hrhoPos])
    linarith
  have harc : ∀ᶠ Y : ℝ in atTop,
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
      6 * Y ^ (-(3 * zeta * epsilon_loc_max)) := by
    have hlt1 : -gain_taylor < -(3 * zeta * epsilon_loc_max) := by
      linarith [min_le_left gain_taylor tau_arc]
    have hlt2 : -tau_arc < -(3 * zeta * epsilon_loc_max) := by
      linarith [min_le_right gain_taylor tau_arc]
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      eventually_const_mul_rpow_le (16 / 3 : ℝ) hlt1,
      eventually_const_mul_rpow_le (2 * max (powerRetainedArcConstant c scale r_an) 0 / 3) hlt2]
      with Y hY0 h1 h2
    have hcp := le_max_left (powerRetainedArcConstant c scale r_an) 0
    have hnn : 0 ≤ Y ^ (-tau_arc) := Real.rpow_nonneg hY0 _
    nlinarith
  have hE1 : ∀ᶠ Y : ℝ in atTop, (Y ^ zeta) ^ (-(1 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    rw [← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have := (le_div_iff₀ hrhoPos).mp herrZeta; linarith
  have hE9 : ∀ᶠ Y : ℝ in atTop, (Y ^ zeta) ^ (-(9 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    rw [← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have := (le_div_iff₀ hrhoPos).mp herrZeta; linarith
  have hER1 : ∀ᶠ Y : ℝ in atTop, (Y ^ zeta) ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    rw [← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have hre' : errExp * rhoUpper ≤ rootExp := (le_div_iff₀ hrhoPos).mp herrRoot
    linarith
  have hEF : ∀ᶠ Y : ℝ in atTop, Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) ≤ Y ^ (-errExp * rhoUpper) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have hrPos : (0 : ℝ) < 4 * (r_an : ℝ) := by positivity
    have := (le_div_iff₀ (mul_pos hrPos hrhoPos)).mp herrFloor
    have hdiv : errExp * rhoUpper ≤ gain_taylor / (4 * (r_an : ℝ)) := by
      rw [le_div_iff₀ hrPos]; linarith
    linarith
  filter_upwards [h4, h2tau, hsumTau, h3tauLe, h2zeta1, hsc, htayHalf, hlow1, hwinRoom,
    harc, hE1, hE9, hER1, hEF]
    with Y h1 h2 h3 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- Auxiliary lemma proving all scale, modulus, shift, frequency cutoff, and radius bounds. -/
private theorem powerTypeI_scale_and_modulus_prep
    {shape : LocalShape} (fixed : LocalFixed shape)
    {s r_wt B D baseCount0 H : ℕ} (hShapeBase : shape.baseCount = baseCount0)
    {v tau zeta b rhoUpper eta epsilon_in epsilon epsilon_loc Xreal Y N : ℝ}
    {m A_nat L U Z T : ℕ}
    (hYeq : Y = Xreal / (m : ℝ)) (hNeq : N = Y ^ zeta)
    (hX1 : 1 ≤ Xreal) (hm : 1 ≤ m) (hmUpper : (m : ℝ) ≤ Xreal ^ (2 * b))
    (hYge2 : 2 ≤ Y) (hNge2 : 2 ≤ N)
    (hbPos : 0 < b) (h1m2bPos : 0 < 1 - 2 * b) (hrhoUpperDef : rhoUpper = (1 - 2 * b)⁻¹)
    (hbDegBudget : 2 * b * (s : ℝ) / (1 - 2 * b) ≤ zeta / 1000)
    (hzetaPos : 0 < zeta) (hzetaMod : zeta * ((11 * shape.baseCount + 1 : ℕ) : ℝ) ≤ v / 2)
    (hzetaFreq : zeta * (weightF r_wt B : ℝ) ≤ v / 2)
    (hetaPos : 0 < eta) (hepsLocEta : zeta * ((D : ℝ) * epsilon_loc) ≤ eta)
    (hepsNn : 0 ≤ epsilon) (hepsIn : epsilon ≤ epsilon_in) (hepsPosN2 : epsilon * rhoUpper ≤ 2 * zeta)
    (grid : LocalGrid fixed epsilon_loc N)
    (hRetEq : grid.retainedHeight = D)
    (hQref4 : 4 ≤ localRadix fixed epsilon_loc N)
    (hQrefHi : (localRadix fixed epsilon_loc N : ℝ) ≤ N ^ epsilon_loc)
    (hComHi : (grid.commonModulus : ℝ) ≤ N ^ ((11 * shape.baseCount : ℕ) : ℝ))
    (hOutHi : (Z : ℝ) ≤ N ^ (2 : ℕ)) (hInHi : (T : ℝ) ≤ N)
    (h4Z : (4 : ℝ) ≤ N) (h2tauZ : (2 : ℝ) ≤ Y ^ (2 * tau))
    (hsumTauZ : Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau))
    (hLpos : 0 < L) (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (posLabel : LocalLabel shape → ℕ)
    (hpos : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon)
    (hUeq : U = ⌊Y ^ (2 * tau)⌋₊)
    (hHeq : H = ⌊N ^ (weightF r_wt B : ℕ)⌋₊) :
    let rho := Real.log Xreal / Real.log Y
    let modulus := ((m ^ s * grid.commonModulus : ℕ) : ℝ)
    Xreal = Y ^ rho ∧ 1 ≤ rho ∧ rho ≤ rhoUpper ∧
    normalizedPowerMultiplier Xreal Y (m : ℝ) = 1 ∧
    (L : ℝ) ≤ 2 * Y ∧
    1 ≤ grid.targetModulus ∧ (grid.targetModulus : ℝ) ≤ Xreal ^ eta ∧
    1 ≤ modulus ∧ modulus ≤ N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) ∧ modulus ≤ Y ^ (v / 2) ∧
    (∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon_in) ∧
    (∀ label, (posLabel label : ℝ) ≤ N ^ (2 : ℕ)) ∧
    1 ≤ U ∧
    (∀ (u : Fin U) (xt : Fin Z × Fin T),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau)) ∧
    (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ) ∧ (H : ℝ) ≤ Y ^ (v / 2) ∧
    (∀ i : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s),
      originalPowerRowRadius (Fin 1) (d := 0) (fun _ : Fin 1 => s) N modulus i ≤ 1 / 4) := by
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hXpos : 0 < Xreal := by linarith
  have hYleX : Y ≤ Xreal := by rw [hYeq]; exact div_le_self (by linarith) hmReal
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let rho : ℝ := Real.log Xreal / Real.log Y
  have hlogYpos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hXeqRho : Xreal = Y ^ rho := by
    rw [Real.rpow_def_of_pos hYpos, show Real.log Y * rho = Real.log Xreal by
      dsimp only [rho]; field_simp [hlogYpos.ne']]
    exact (Real.exp_log hXpos).symm
  have hrhoGe1 : 1 ≤ rho := (one_le_div hlogYpos).mpr (Real.log_le_log hYpos hYleX)
  have hYlo : Xreal ^ (1 - 2 * b) ≤ Y := by
    rw [hYeq, le_div_iff₀ hmPos]
    calc Xreal ^ (1 - 2 * b) * (m : ℝ)
        ≤ Xreal ^ (1 - 2 * b) * Xreal ^ (2 * b) :=
          mul_le_mul_of_nonneg_left hmUpper (Real.rpow_nonneg (by linarith) _)
      _ = Xreal ^ (1 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
      _ = Xreal := Real.rpow_one Xreal
  have hrhoLe : rho ≤ rhoUpper := by
    rw [hrhoUpperDef]; dsimp only [rho]
    rw [div_le_iff₀ hlogYpos]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hYlo
    rw [Real.log_rpow hXpos] at hlog
    have h1 := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1m2bPos.le)
    rw [← mul_assoc, inv_mul_cancel₀ h1m2bPos.ne', one_mul] at h1
    exact h1
  have hnormMult : normalizedPowerMultiplier Xreal Y (m : ℝ) = 1 := by
    unfold normalizedPowerMultiplier; rw [hYeq]; field_simp [hmPos.ne', hXpos.ne']
  have hLle2Y : (L : ℝ) ≤ 2 * Y := by
    have hlast := (hInRange (A_nat + L - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
    have hfirst := (hInRange A_nat (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
    have hcast : ((A_nat + L - 1 : ℕ) : ℝ) = (A_nat : ℝ) + (L : ℝ) - 1 := by
      have h1 : 1 ≤ A_nat + L := by omega
      push_cast [h1]; ring
    linarith
  have hTargPos : 1 ≤ grid.targetModulus := by
    change 1 ≤ localRadix fixed epsilon_loc N ^ grid.retainedHeight
    exact Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 4) hQref4)
  have hTargLeEta : (grid.targetModulus : ℝ) ≤ Xreal ^ eta := by
    have h1 : (grid.targetModulus : ℝ) ≤ Y ^ (zeta * ((D : ℝ) * epsilon_loc)) := by
      change ((localRadix fixed epsilon_loc N ^ grid.retainedHeight : ℕ) : ℝ) ≤ _
      rw [hRetEq, Nat.cast_pow]
      calc (localRadix fixed epsilon_loc N : ℝ) ^ D
          ≤ (N ^ epsilon_loc) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hQrefHi D
        _ = Y ^ (zeta * ((D : ℝ) * epsilon_loc)) := by
            rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le,
              ← Real.rpow_mul hYpos.le]; congr 1; ring
    have h2 : Y ^ (zeta * ((D : ℝ) * epsilon_loc)) ≤ Y ^ eta :=
      Real.rpow_le_rpow_of_exponent_le hY1 hepsLocEta
    exact (h1.trans h2).trans (Real.rpow_le_rpow hYpos.le hYleX hetaPos.le)
  let modulus : ℝ := ((m ^ s * grid.commonModulus : ℕ) : ℝ)
  have hmodGe1 : 1 ≤ modulus := by
    have h1 : 1 ≤ m ^ s * grid.commonModulus :=
      Nat.mul_pos (Nat.pow_pos (by omega : 0 < m)) grid.commonModulus_pos
    change (1 : ℝ) ≤ ((m ^ s * grid.commonModulus : ℕ) : ℝ)
    exact_mod_cast h1
  have hmsLeN : ((m ^ s : ℕ) : ℝ) ≤ N := by
    have h1 : (m : ℝ) ^ s ≤ (Xreal ^ (2 * b)) ^ s := pow_le_pow_left₀ hmPos.le hmUpper s
    have h2 : (Xreal ^ (2 * b)) ^ s ≤ Y ^ zeta := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, hXeqRho, ← Real.rpow_mul hYpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have hprod : rho * (2 * b * (s : ℝ)) ≤ 2 * b * (s : ℝ) / (1 - 2 * b) := by
        rw [div_eq_inv_mul, ← hrhoUpperDef]
        exact mul_le_mul_of_nonneg_right hrhoLe (by positivity)
      linarith [hbDegBudget]
    exact_mod_cast h1.trans (h2.trans_eq hNeq.symm)
  have hmodLeN11 : modulus ≤ N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) := by
    dsimp only [modulus]; rw [Nat.cast_mul]
    rw [hShapeBase] at hComHi
    calc ((m ^ s : ℕ) : ℝ) * (grid.commonModulus : ℝ)
        ≤ N * N ^ ((11 * baseCount0 : ℕ) : ℝ) :=
          mul_le_mul hmsLeN hComHi (Nat.cast_nonneg _) hNpos.le
      _ = N ^ (1 : ℝ) * N ^ ((11 * baseCount0 : ℕ) : ℝ) := by rw [Real.rpow_one]
      _ = N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hmodLeYv : modulus ≤ Y ^ (v / 2) := by
    calc modulus ≤ N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) := hmodLeN11
      _ = Y ^ (zeta * ((11 * shape.baseCount + 1 : ℕ) : ℝ)) := by
          rw [hShapeBase, hNeq, ← Real.rpow_mul hYpos.le]
      _ ≤ Y ^ (v / 2) := Real.rpow_le_rpow_of_exponent_le hY1 hzetaMod
  have hposX : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon_in := fun label =>
    (hpos label).trans (Real.rpow_le_rpow_of_exponent_le hX1 hepsIn)
  have hposN2 : ∀ label, (posLabel label : ℝ) ≤ N ^ (2 : ℕ) := fun label => by
    calc (posLabel label : ℝ)
        ≤ Xreal ^ epsilon := hpos label
      _ = Y ^ (rho * epsilon) := by rw [hXeqRho, ← Real.rpow_mul hYpos.le]
      _ ≤ Y ^ (2 * zeta) := Real.rpow_le_rpow_of_exponent_le hY1 (by
          have := mul_le_mul_of_nonneg_right hrhoLe hepsNn; linarith)
      _ = N ^ (2 : ℕ) := by
          rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
  have hUpos : 1 ≤ U := by rw [hUeq]; exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hshiftLe : ∀ (u : Fin U) (xt : Fin Z × Fin T),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau) := by
    intro u xt
    have hnn : 0 ≤ (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ) := by positivity
    have hcast : (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) =
        (xt.1.val : ℝ) + (1 + (u.val : ℝ)) * (xt.2.val : ℝ) := by
      have hz : (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℤ) =
          (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ) := Int.natAbs_of_nonneg hnn
      exact_mod_cast hz
    rw [hcast]
    have hxLe : (xt.1.val : ℝ) ≤ Y ^ (2 * zeta) := by
      calc (xt.1.val : ℝ) ≤ (Z : ℝ) := by exact_mod_cast xt.1.isLt.le
        _ ≤ N ^ (2 : ℕ) := hOutHi
        _ = Y ^ (2 * zeta) := by rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
    have htLe : (xt.2.val : ℝ) ≤ Y ^ zeta :=
      (by exact_mod_cast xt.2.isLt.le : (xt.2.val : ℝ) ≤ (T : ℝ)).trans (hInHi.trans_eq hNeq)
    have huLe : 1 + (u.val : ℝ) ≤ Y ^ (2 * tau) := by
      have hUle : (U : ℝ) ≤ Y ^ (2 * tau) := by rw [hUeq]; exact Nat.floor_le (by positivity)
      exact (by exact_mod_cast (show 1 + u.val ≤ U by omega) : 1 + (u.val : ℝ) ≤ (U : ℝ)).trans hUle
    calc (xt.1.val : ℝ) + (1 + (u.val : ℝ)) * (xt.2.val : ℝ)
        ≤ Y ^ (2 * zeta) + Y ^ (2 * tau) * Y ^ zeta :=
          add_le_add hxLe (mul_le_mul huLe htLe (Nat.cast_nonneg _) (by positivity))
      _ = Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) := by rw [← Real.rpow_add hYpos]
      _ ≤ Y ^ (3 * tau) := hsumTauZ
  have hHleN : (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ) := by rw [hHeq]; exact Nat.floor_le (by positivity)
  have hHleYv : (H : ℝ) ≤ Y ^ (v / 2) := by
    calc (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ) := hHleN
      _ = Y ^ (zeta * (weightF r_wt B : ℝ)) := by
          rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
      _ ≤ Y ^ (v / 2) := Real.rpow_le_rpow_of_exponent_le hY1 hzetaFreq
  have hrowRadHi : ∀ i : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s),
      originalPowerRowRadius (Fin 1) (d := 0) (fun _ : Fin 1 => s) N modulus i ≤ 1 / 4 := by
    intro i; dsimp only [originalPowerRowRadius]
    have hj1 : 1 ≤ originalPowerRowJ i.1 := (originalPowerRow_bounds i.1).2.1
    have h1 : N ^ (-((10 * originalPowerRowJ i.1 : ℕ) : ℝ)) ≤ N ^ (-(10 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have : (10 : ℝ) ≤ ((10 * originalPowerRowJ i.1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    have h2 : N ^ (-(10 : ℝ)) ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ N ^ (10 : ℝ) :=
        calc (4 : ℝ) ≤ N := h4Z
          _ = N ^ (1 : ℝ) := (Real.rpow_one N).symm
          _ ≤ N ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      rw [Real.rpow_neg hNpos.le, inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
    exact (div_le_div₀ (by positivity) h1 (by norm_num) hmodGe1).trans (by simpa using h2)
  exact ⟨hXeqRho, hrhoGe1, hrhoLe, hnormMult, hLle2Y, hTargPos, hTargLeEta,
    hmodGe1, hmodLeN11, hmodLeYv, hposX, hposN2, hUpos, hshiftLe, hHleN, hHleYv, hrowRadHi⟩

/-- Auxiliary lemma proving row nonresonance, weight-mean bound, and bad-root-center bound. -/
private theorem powerTypeI_row_and_root_prep
    {shape : LocalShape} (fixed : LocalFixed shape)
    {s r_an r_wt B : ℕ} (hDeg : shape.degree = s) (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B)
    {c scale v tau zeta epsilon_loc targetExp rhoUpper errExp rootExp Xreal Y N modulus omega : ℝ}
    {m A_nat L U H : ℕ} (hUpos : 1 ≤ U) (hHdef : H = ⌊N ^ (weightF r_wt B : ℕ)⌋₊)
    (hNeq : N = Y ^ zeta) (hXeqRho : Xreal = Y ^ (Real.log Xreal / Real.log Y))
    (hYpos : 0 < Y) (hY1 : 1 ≤ Y) (hN1 : 1 ≤ N) (hNge2 : 2 ≤ N)
    (hmPos : 0 < (m : ℝ)) (hnormMult : normalizedPowerMultiplier Xreal Y (m : ℝ) = 1)
    (hrhoGe1 : 1 ≤ Real.log Xreal / Real.log Y) (_hrhoLe : Real.log Xreal / Real.log Y ≤ rhoUpper)
    (hrhoUpperPos : 0 < rhoUpper)
    (hSRange : (s : ℝ) + v ≤ c * (Real.log Xreal / Real.log Y) ∧
      c * (Real.log Xreal / Real.log Y) ≤ (s : ℝ) + 1 - v)
    (hvPos : 0 < v) (hzetaPos : 0 < zeta) (htauPos : 0 < tau) (htauKappa : tau ≤ largeDerivativeKappa r_an / 200)
    (hmodGe1 : 1 ≤ modulus) (hmodLeYv : modulus ≤ Y ^ (v / 2))
    (hHleN : (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ)) (hHleYv : (H : ℝ) ≤ Y ^ (v / 2))
    (grid : LocalGrid fixed epsilon_loc N)
    (hTargMod : (grid.targetModulus : ℝ) ≤ N ^ targetExp)
    (hQrefLo : N ^ (epsilon_loc / 2) ≤ (localRadix fixed epsilon_loc N : ℝ))
    (hrootEq : rootExp = if s = 1 then 15 * zeta * epsilon_loc else zeta / 4)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (hER1Z : N ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper))
    (A : ℤ) (_hAdef : A = (A_nat : ℤ)) (sample : Finset ℤ) (hSampleDef : sample = Finset.Ico A (A + (L : ℤ)))
    (hsampleOrd : ((sample : Set ℤ)).OrdConnected)
    (hsampleRange : ∀ n ∈ sample, (n : ℝ) / Y ∈ Set.Icc (1 : ℝ) 3)
    (hsampleIcc : ∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y)
    (rowData : RowCoordinates (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s))
      (OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s)))
    (rowRadius : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ)
    (rowValue : ℤ → OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s) → ℝ)
    (rowTarget : ℤ → OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ)
    (weight : ℤ → Fin U → ℝ)
    (hrowOrder : ∀ i, rowData.order i ≤ r_wt)
    (hrowMult : ∀ i, (rowData.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ)))
    (hrowRadLo : ∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rowRadius i)
    (hrowRadHi : ∀ i, rowRadius i ≤ 1 / 4)
    (hrowValDef : ∀ n row, rowValue n row =
      originalPowerTaylorRow c scale modulus (m : ℝ) 0 (row.2.2.val + 1) (n : ℝ))
    (hweightDef : ∀ n u, weight n u = rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val))
    (rootDatum : ℤ → LocalDatum shape)
    (hrootRet : ∀ n ∈ sample, (rootDatum n).returnModulus = 1)
    (hrootLead : ∀ n ∈ sample, ∀ g, (rootDatum n).leading g =
      scale * (m : ℝ) ^ c * powerBinomial c shape.degree * (n : ℝ) ^ (c - (shape.degree : ℝ)))
    (hRowY : ∀ (X mult mod0 rho0 : ℝ) (smp : Finset ℤ) (H0 : ℕ) (t : ℝ),
      X = Y ^ rho0 → 0 < mult →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult → normalizedPowerMultiplier X Y mult ≤ 4 →
      (s : ℝ) + v ≤ c * rho0 → c * rho0 ≤ (s : ℝ) + 1 - v →
      1 ≤ mod0 → mod0 ≤ Y ^ (v / 2) → (H0 : ℝ) ≤ Y ^ (v / 2) → (smp : Set ℤ).OrdConnected →
      0 < t → t < largeDerivativeKappa r_an / 100 →
      (∀ n ∈ smp, (n : ℝ) / Y ∈ Set.Icc 1 3) →
      ((originalPowerRowBadCenters c scale mod0 (fun _ : Fin s => mult) (fun _ => 0)
        (fun row => row.val + 1) smp H0 (Y ^ (-t))).card : ℝ) / Y ≤
        (((2 * H0 + 1) ^ s : ℕ) : ℝ) * finitePowerCountConstant c s r_an *
          Y ^ (-(t / (4 * (r_an : ℝ)))) ∧
      ∀ n ∈ smp, n ∉ originalPowerRowBadCenters c scale mod0 (fun _ : Fin s => mult)
        (fun _ => 0) (fun row => row.val + 1) smp H0 (Y ^ (-t)) →
        Transfer.RowNonresonance (fun row : Fin s =>
          originalPowerTaylorRow c scale mod0 mult 0 (row.val + 1) (n : ℝ)) (H0 : ℝ) (Y ^ (-t)))
    (hFreqY : ∀ (N0 : ℝ) (H0 : ℕ), N0 = N → (H0 : ℝ) ≤ N0 ^ (weightF r_wt B : ℝ) →
      (((2 * H0 + 1) ^ s : ℕ) : ℝ) * finitePowerCountConstant c s r_an *
        Y ^ (-(tau / (4 * (r_an : ℝ)))) ≤ N0 ^ (-(10 * (weightG r_wt B : ℝ))))
    (hWtY : ∀ (rd : RowCoordinates (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s))
        (OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s))),
      (∀ i, rd.order i ≤ r_wt) →
      (∀ i, (rd.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ))) →
      ∀ (rad : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ),
      (∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rad i) →
      (∀ i, rad i ≤ 1 / 4) →
      ∀ (val : OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s) → ℝ),
      Transfer.RowNonresonance val (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau)) →
      ∀ (tgt : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ) (A0 : ℤ),
      ‖intervalMean A0 U (fun u => (rd.weight rad val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))) ∧
      ‖intervalMean A0 U (fun u => (rd.weight (fun i => 2 * rad i) val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))))
    (hRootCapY : ∀ (X rho0 : ℝ) (g0 : LocalGrid fixed epsilon_loc N)
      (mult : Fin shape.groups → ℝ) (dat : ℤ → LocalDatum shape) (smp : Finset ℤ),
      X = Y ^ rho0 → 1 ≤ rho0 →
      -(zeta / 1000) ≤ c * rho0 - (shape.degree : ℝ) →
      c * rho0 - (shape.degree : ℝ) ≤ 1 - v →
      (g0.targetModulus : ℝ) ≤ N ^ targetExp →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X Y (mult g) ∧
        normalizedPowerMultiplier X Y (mult g) ≤ 4) →
      (∀ n ∈ smp, (dat n).returnModulus = 1) →
      (∀ n ∈ smp, ∀ g, (dat n).leading g =
        scale * mult g ^ c * powerBinomial c shape.degree * (n : ℝ) ^ (c - (shape.degree : ℝ))) →
      (∀ n ∈ smp, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
      ((powerRootBadCenters g0 dat smp).card : ℝ) ≤
        Y * (if shape.degree = 1
          then (localRadix fixed epsilon_loc N : ℝ) ^ (-(30 : ℝ))
          else N ^ (-(1 / 4 : ℝ)))) :
    let badRow := (originalPowerRowBadCenters c scale modulus (fun _ : Fin s => (m : ℝ)) (fun _ => 0)
      (fun row => row.val + 1) sample H (Y ^ (-tau))).image (fun z => (z - A).toNat)
    let badRoot := (powerRootBadCenters grid rootDatum sample).image (fun z => (z - A).toNat)
    ((Finset.range L ∩ badRow).card : ℝ) ≤ 1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) ∧
    (∀ n ∈ Finset.range L, n ∉ badRow →
      Transfer.RowNonresonance (rowValue (A + (n : ℤ))) (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau))) ∧
    (∀ n ∈ Finset.range L, n ∉ badRow → Drawing.weightMean (weight (A + (n : ℤ))) ≤ 2) ∧
    (badRoot.card : ℝ) / Y ≤ Y ^ (-errExp * rhoUpper) := by
  have _ := omega
  let rho := Real.log Xreal / Real.log Y
  have hRowRes := hRowY Xreal (m : ℝ) modulus rho sample H tau hXeqRho hmPos
    (by linarith [hnormMult]) (by linarith [hnormMult]) hSRange.1 hSRange.2
    hmodGe1 hmodLeYv hHleYv hsampleOrd htauPos (by linarith [htauKappa]) hsampleRange
  let badRowZ := originalPowerRowBadCenters c scale modulus (fun _ : Fin s => (m : ℝ)) (fun _ => 0)
    (fun row => row.val + 1) sample H (Y ^ (-tau))
  let badRow := badRowZ.image (fun z => (z - A).toNat)
  have hbadRowCard : ((Finset.range L ∩ badRow).card : ℝ) ≤
      1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) := by
    have hcardLe : (Finset.range L ∩ badRow).card ≤ badRowZ.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    have hfb := hFreqY N H rfl (by rw [Real.rpow_natCast]; exact hHleN)
    calc ((Finset.range L ∩ badRow).card : ℝ)
        ≤ (badRowZ.card : ℝ) := by exact_mod_cast hcardLe
      _ = ((badRowZ.card : ℝ) / Y) * Y := (div_mul_cancel₀ _ hYpos.ne').symm
      _ ≤ (((2 * H + 1) ^ s : ℕ) : ℝ) * finitePowerCountConstant c s r_an *
            Y ^ (-(tau / (4 * (r_an : ℝ)))) * Y := mul_le_mul_of_nonneg_right hRowRes.1 hYpos.le
      _ ≤ N ^ (-(10 * (weightG r_wt B : ℝ))) * Y := mul_le_mul_of_nonneg_right hfb hYpos.le
      _ = 1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) := by ring
  have hRowGood : ∀ n ∈ Finset.range L, n ∉ badRow →
      Transfer.RowNonresonance (rowValue (A + (n : ℤ))) (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau)) := by
    intro n hn hnbad
    have hmemS : A + (n : ℤ) ∈ sample := by
      rw [hSampleDef]; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
    have hnotZ : A + (n : ℤ) ∉ badRowZ := fun hz =>
      hnbad (Finset.mem_image.mpr ⟨A + (n : ℤ), hz, by omega⟩)
    have hnr1 := rowNonresonance_equiv (ptiRowLabelEquiv s) (value₂ := rowValue (A + (n : ℤ)))
      (fun j => (hrowValDef (A + (n : ℤ)) (ptiRowLabelEquiv s j)).symm)
      (hRowRes.2 (A + (n : ℤ)) hmemS hnotZ)
    rw [Real.rpow_natCast]
    rw [hHdef] at hnr1
    exact rowNonresonance_of_floor (by positivity) hnr1
  have hweightMeanLe : ∀ n ∈ Finset.range L, n ∉ badRow →
      Drawing.weightMean (weight (A + (n : ℤ))) ≤ 2 := by
    intro n hn hnbad
    have hwm := (hWtY rowData hrowOrder hrowMult rowRadius hrowRadLo hrowRadHi
      (rowValue (A + (n : ℤ))) (hRowGood n hn hnbad) (rowTarget (A + (n : ℤ))) 1).1
    have hG1 : (1 / 10 : ℝ) ≤ (weightG r_wt B : ℝ) := by
      have hGpos : 0 < weightG r_wt B := (weight_parameters_pos hrWt1 hBge).2.1
      have : (1 : ℝ) ≤ (weightG r_wt B : ℝ) := by exact_mod_cast hGpos
      linarith
    have hfun : weight (A + (n : ℤ)) = fun u => rowData.weight rowRadius (rowValue (A + (n : ℤ))) (rowTarget (A + (n : ℤ))) (1 + u.val) :=
      funext (hweightDef (A + (n : ℤ)))
    rw [hfun]
    exact weightMean_drawWeight_le_two rowData rowRadius (rowValue (A + (n : ℤ)))
      (rowTarget (A + (n : ℤ))) hUpos hNge2 hG1 hwm
  let badRootZ := powerRootBadCenters grid rootDatum sample
  let badRoot := badRootZ.image (fun z => (z - A).toNat)
  have hbadRootCard : (badRoot.card : ℝ) / Y ≤ Y ^ (-errExp * rhoUpper) := by
    have hleZ : (badRoot.card : ℝ) ≤ (badRootZ.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hrootBound := hRootCapY Xreal rho grid (fun _ => (m : ℝ)) rootDatum sample hXeqRho hrhoGe1
      (by rw [hDeg]; linarith [hSRange.1])
      (by rw [hDeg]; linarith [hSRange.2])
      hTargMod (fun _ => ⟨hmPos, by linarith [hnormMult], by linarith [hnormMult]⟩)
      hrootRet hrootLead hsampleIcc
    by_cases hsEq : s = 1
    · have h1 : (badRootZ.card : ℝ) ≤ Y * (localRadix fixed epsilon_loc N : ℝ) ^ (-(30 : ℝ)) := by
        simpa only [hDeg, hsEq, ite_true] using hrootBound
      have hlo : (localRadix fixed epsilon_loc N : ℝ) ^ (-(30 : ℝ)) ≤
          (Y ^ (zeta * epsilon_loc / 2)) ^ (-(30 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hYpos _)
          (calc Y ^ (zeta * epsilon_loc / 2)
              = (Y ^ zeta) ^ (epsilon_loc / 2) := by
                  rw [← Real.rpow_mul hYpos.le]; congr 1; ring
            _ = N ^ (epsilon_loc / 2) := by rw [← hNeq]
            _ ≤ (localRadix fixed epsilon_loc N : ℝ) := hQrefLo)
          (by norm_num)
      have hpow : (Y ^ (zeta * epsilon_loc / 2)) ^ (-(30 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) := by
        rw [← Real.rpow_mul hYpos.le]
        apply Real.rpow_le_rpow_of_exponent_le hY1
        have hre' : errExp * rhoUpper ≤ rootExp := (le_div_iff₀ hrhoUpperPos).mp herrRoot
        have hr1 : rootExp = 15 * zeta * epsilon_loc := by simp only [hrootEq, hsEq, ite_true]
        linarith
      calc (badRoot.card : ℝ) / Y
          ≤ (badRootZ.card : ℝ) / Y := div_le_div_of_nonneg_right hleZ hYpos.le
        _ ≤ (localRadix fixed epsilon_loc N : ℝ) ^ (-(30 : ℝ)) := by
            rw [div_le_iff₀ hYpos]; linarith [h1]
        _ ≤ Y ^ (-errExp * rhoUpper) := hlo.trans hpow
    · have hne : shape.degree ≠ 1 := by rw [hDeg]; exact hsEq
      have h0 := hrootBound
      simp only [hne, ite_false] at h0
      rw [show (-(1 / 4 : ℝ)) = -(1 : ℝ) / 4 by ring] at h0
      calc (badRoot.card : ℝ) / Y
          ≤ (badRootZ.card : ℝ) / Y := div_le_div_of_nonneg_right hleZ hYpos.le
        _ ≤ N ^ (-(1 : ℝ) / 4) := by rw [div_le_iff₀ hYpos]; linarith [h0]
        _ ≤ Y ^ (-errExp * rhoUpper) := hER1Z
  exact ⟨hbadRowCard, hRowGood, hweightMeanLe, hbadRootCard⟩

/-- Auxiliary lemma applying `common_weight_translation_average_inner` with coordinate movement. -/
private theorem powerTypeI_translation_bound
    {s r_wt B : ℕ} {scale c v tau zeta Xreal Y N rho modulus omega : ℝ}
    {m A_nat L U Z T : ℕ} {A : ℤ} (hAdef : A = (A_nat : ℤ))
    (inner : FiniteLaw (Fin Z × Fin T)) [NeZero U]
    (rowData : RowCoordinates (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s))
      (OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s)))
    (rowRadius : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ)
    (rowValue : ℤ → OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s) → ℝ)
    (rowTarget : ℤ → OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ)
    (weight : ℤ → Fin U → ℝ) (badRow : Finset ℕ) (shift : Fin U → Fin Z × Fin T → ℤ)
    (hNeq : N = Y ^ zeta) (hXeqRho : Xreal = Y ^ rho)
    (hYpos : 0 < Y) (hN1 : 1 ≤ N) (hmodPos : 0 < modulus) (hmPos : 0 < (m : ℝ))
    (hnormMult : normalizedPowerMultiplier Xreal Y (m : ℝ) = 1)
    (hSUp : c * rho ≤ (s : ℝ) + 1 - v)
    (hLle2Y : (L : ℝ) ≤ 2 * Y) (hOutHi : (Z : ℝ) ≤ N ^ (2 : ℕ)) (hInHi : (T : ℝ) ≤ N)
    (hUeq : U = ⌊Y ^ (2 * tau)⌋₊) (h3tauLeZ : Y ^ (3 * tau) ≤ Y)
    (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hshiftDef : ∀ u xt, shift u xt = (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ))
    (hshiftLe : ∀ u xt, ((shift u xt).natAbs : ℝ) ≤ Y ^ (3 * tau))
    (hrowOrder : ∀ i, rowData.order i ≤ r_wt)
    (hrowMult : ∀ i, (rowData.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ)))
    (hrowRadLo : ∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rowRadius i)
    (hrowRadHi : ∀ i, rowRadius i ≤ 1 / 4)
    (hbadRowCard : ((Finset.range L ∩ badRow).card : ℝ) ≤
      1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))))
    (hRowGood : ∀ n ∈ Finset.range L, n ∉ badRow →
      Transfer.RowNonresonance (rowValue (A + (n : ℤ))) (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau)))
    (hrowDataDef : rowData = originalPowerRowCoordinates (Fin 1) (d := 0) (fun _ : Fin 1 => s))
    (hrowRadDef : rowRadius = originalPowerRowRadius (Fin 1) (d := 0) (fun _ : Fin 1 => s) N modulus)
    (hrowValDef : rowValue = fun (n : ℤ) => originalPowerRowValue (Group := Fin 1) (d := 0)
      (fun _ : Fin 1 => s) c scale modulus (fun _ => (m : ℝ)) (n : ℝ))
    (hrowTgtDef : rowTarget = fun _ => originalPowerRowTarget (Group := Fin 1) (d := 0)
      (fun _ : Fin 1 => s) modulus (fun _ => omega))
    (hweightDef : ∀ n u, weight n u = rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val))
    (hTransY : ∀ (U0 : ℕ) [NeZero U0], U0 = ⌊Y ^ (2 * tau)⌋₊ →
      ∀ (aux : FiniteLaw Unit)
        (rd : RowCoordinates (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s))
          (OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s))),
      (∀ i, rd.order i ≤ r_wt) →
      (∀ i, (rd.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ))) →
      ∀ (rad : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ),
      (∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rad i) →
      (∀ i, rad i ≤ 1 / 4) →
      ∀ (val : ℤ → OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s) → ℝ)
        (tgt : ℤ → OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ)
        (A0 : ℤ) (L0 : ℕ), (L0 : ℝ) ≤ 2 * Y →
      ∀ (bad : Finset ℕ),
      ((Finset.range L0 ∩ bad).card : ℝ) ≤ 1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) →
      (∀ n ∈ Finset.range L0, n ∉ bad →
        Transfer.RowNonresonance (val (A0 + (n : ℤ))) (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau))) →
      ∀ (sh : Fin U0 × Unit → ℤ),
      (∀ p, ((sh p).natAbs : ℝ) ≤ Y ^ (3 * tau)) →
      (∀ n ∈ Finset.range L0, ∀ p,
        rd.drawWeight rad val tgt (A0 + (n : ℤ)) p ≠ 0 ∨
          rd.drawWeight rad val tgt (A0 + (n : ℤ) + sh p) p ≠ 0 →
        ∀ i, ‖rd.coordinate (val (A0 + (n : ℤ) + sh p)) (tgt (A0 + (n : ℤ) + sh p)) (1 + (p.1.val : ℤ)) i -
              rd.coordinate (val (A0 + (n : ℤ))) (tgt (A0 + (n : ℤ))) (1 + (p.1.val : ℤ)) i‖ ≤
          1 * N ^ (-3 : ℝ) * rad i) →
      ∀ (F : ℤ → ℂ), (∀ z : ℤ, ‖F z‖ ≤ 1) →
      ‖(Complex.ofReal Y)⁻¹ * intervalSum A0 L0 F -
        (Complex.ofReal Y)⁻¹ * intervalSum A0 L0 (fun n =>
          ((FiniteLaw.uniform (Fin U0)).prod aux).complex (fun p =>
            (rd.drawWeight rad val tgt n p : ℂ) * F (n + sh p)))‖ ≤ N ^ (-(1 : ℝ)))
    (hMoveY : ∀ (X rho0 mod0 : ℝ) (mult om : Fin 1 → ℝ) (center x t u : ℤ),
      X = Y ^ rho0 → 0 < mod0 →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X Y (mult g) ∧
        normalizedPowerMultiplier X Y (mult g) ≤ 4) →
      (∀ h : Fin 1, (c - (h.val : ℝ)) * rho0 - (s : ℝ) ≤ 1 - v) →
      (Y ≤ (center : ℝ) ∧ (center : ℝ) ≤ 3 * Y) →
      (Y ≤ ((center + (x + u * t) : ℤ) : ℝ) ∧ ((center + (x + u * t) : ℤ) : ℝ) ≤ 3 * Y) →
      |(x : ℝ)| ≤ N ^ (2 : ℕ) → |(t : ℝ)| ≤ N ^ (2 : ℕ) →
      |(u : ℝ)| ≤ Y ^ (2 * tau) → |((x + u * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) →
      originalPowerRowWeight (fun _ : Fin 1 => s) c scale N mod0 mult (center : ℝ) om u ≠ 0 ∨
        originalPowerRowWeight (fun _ : Fin 1 => s) c scale N mod0 mult ((center + (x + u * t) : ℤ) : ℝ) om u ≠ 0 →
      ∀ coord : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s),
      ‖(originalPowerRowCoordinates (Fin 1) (fun _ : Fin 1 => s)).coordinate
          (originalPowerRowValue (fun _ : Fin 1 => s) c scale mod0 mult ((center + (x + u * t) : ℤ) : ℝ))
          (originalPowerRowTarget (fun _ : Fin 1 => s) mod0 om) u coord -
        (originalPowerRowCoordinates (Fin 1) (fun _ : Fin 1 => s)).coordinate
          (originalPowerRowValue (fun _ : Fin 1 => s) c scale mod0 mult (center : ℝ))
          (originalPowerRowTarget (fun _ : Fin 1 => s) mod0 om) u coord‖ ≤
        1 * N ^ (-3 : ℝ) * originalPowerRowRadius (Fin 1) (fun _ : Fin 1 => s) N mod0 coord) :
    ∀ (F : ℤ → ℂ), (∀ z : ℤ, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A L F -
        (Y : ℂ)⁻¹ * intervalSum A L (fun n =>
          ((FiniteLaw.uniform (Fin U)).prod inner).complex (fun p =>
            (weight n p.1 : ℂ) * F (n + shift p.1 p.2)))‖ ≤ N ^ (-(1 : ℝ)) := by
  intro F hF
  have _ := hNeq
  simp_rw [hweightDef]
  refine common_weight_translation_average_inner rowData rowRadius rowValue rowTarget inner
    Y A L shift F (fun xt => ?_)
  refine hTransY U hUeq (FiniteLaw.uniform Unit) rowData hrowOrder hrowMult
    rowRadius hrowRadLo hrowRadHi rowValue rowTarget A L hLle2Y badRow hbadRowCard hRowGood
    (fun p => shift p.1 xt) (fun p => hshiftLe p.1 xt) (fun n hn p hsupp coord => ?_) F hF
  have hmem : A_nat + n ∈ Finset.Ico A_nat (A_nat + L) :=
    Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
  have hcenter0 := hInRange (A_nat + n) hmem
  push_cast at hcenter0
  have hcenter : Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
    rw [hAdef]; push_cast; constructor <;> linarith [hcenter0.1, hcenter0.2, hYpos]
  have hshiftAbs : |(shift p.1 xt : ℝ)| ≤ Y ^ (3 * tau) := by
    have hz : (|shift p.1 xt| : ℤ) = ((shift p.1 xt).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    have hcast : |(shift p.1 xt : ℝ)| = ((shift p.1 xt).natAbs : ℝ) := by
      calc |(shift p.1 xt : ℝ)| = ((|shift p.1 xt| : ℤ) : ℝ) := Int.cast_abs.symm
        _ = (((shift p.1 xt).natAbs : ℤ) : ℝ) := by rw [hz]
        _ = ((shift p.1 xt).natAbs : ℝ) := Int.cast_natCast _
    linarith [hshiftLe p.1 xt]
  have hshifted : Y ≤ ((A + (n : ℤ) + shift p.1 xt : ℤ) : ℝ) ∧
      ((A + (n : ℤ) + shift p.1 xt : ℤ) : ℝ) ≤ 3 * Y := by
    have hsh0 : 0 ≤ (shift p.1 xt : ℝ) := by rw [hshiftDef]; positivity
    have hshHi : (shift p.1 xt : ℝ) ≤ Y := (le_abs_self _).trans (hshiftAbs.trans h3tauLeZ)
    rw [Int.cast_add]; constructor <;> linarith [hcenter.1, hcenter.2, hsh0, hshHi, hYpos, hcenter0.2,
      (show ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y by rw [hAdef]; push_cast; linarith [hcenter0.2])]
  have hxLe : |(xt.1.val : ℝ)| ≤ N ^ (2 : ℕ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (by exact_mod_cast xt.1.isLt.le : (xt.1.val : ℝ) ≤ (Z : ℝ)).trans hOutHi
  have htLe : |(xt.2.val : ℝ)| ≤ N ^ (2 : ℕ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (by exact_mod_cast xt.2.isLt.le : (xt.2.val : ℝ) ≤ (T : ℝ)).trans
      (hInHi.trans (by rw [pow_two]; exact le_mul_of_one_le_right (by linarith) hN1))
  have huLe : |((1 + p.1.val : ℤ) : ℝ)| ≤ Y ^ (2 * tau) := by
    rw [abs_of_nonneg (by positivity)]
    have hUle : (U : ℝ) ≤ Y ^ (2 * tau) := by rw [hUeq]; exact Nat.floor_le (by positivity)
    have h1 : ((1 + p.1.val : ℤ) : ℝ) ≤ (U : ℝ) := by
      have hnat : ((1 + p.1.val : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 + p.1.val ≤ U by omega)
      push_cast at hnat ⊢; exact hnat
    exact h1.trans hUle
  have hmv := hMoveY Xreal rho modulus (fun _ => (m : ℝ)) (fun _ => omega)
    (A + (n : ℤ)) (xt.1.val : ℤ) (xt.2.val : ℤ) (1 + p.1.val : ℤ)
    hXeqRho hmodPos (fun _ => ⟨hmPos, by linarith [hnormMult], by linarith [hnormMult]⟩)
    (fun h => by
      have h0 : h.val = 0 := by omega
      simp only [h0, Nat.cast_zero, sub_zero]; linarith [hSUp])
    hcenter
    (by rw [← hshiftDef p.1 xt]; exact hshifted)
    hxLe htLe huLe
    (by rw [show ((xt.1.val : ℤ) + (1 + (p.1.val : ℤ)) * (xt.2.val : ℤ)) = shift p.1 xt from (hshiftDef p.1 xt).symm]; exact hshiftAbs)
    (by
      rw [hrowDataDef, hrowRadDef, hrowValDef, hrowTgtDef] at hsupp
      simpa only [RowCoordinates.drawWeight, originalPowerRowWeight, hshiftDef, add_assoc] using hsupp)
    coord
  rw [hrowDataDef, hrowRadDef, hrowValDef, hrowTgtDef]
  simpa only [hshiftDef, add_assoc] using hmv

/-- Auxiliary lemma proving `LocalOffsetTests` for the Type-I power model. -/
private theorem powerTypeI_offset_tests
    {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon_loc N Y Xreal rho c scale : ℝ)
    (m : ℕ) (posLabel : LocalLabel shape → ℕ)
    (hinj_pos : ∀ (g : Fin shape.groups) (a : Fin shape.baseCount) (j₁ j₂ : Fin (shape.positionCount a)),
      posLabel ⟨g, a, j₁⟩ = posLabel ⟨g, a, j₂⟩ → j₁ = j₂)
    (grid : LocalGrid fixed epsilon_loc N)
    (A : ℤ) (A_nat L U Z : ℕ)
    (bad : Finset ℕ) (weight : ℤ → Fin U → ℝ) (hweightNn : ∀ n u, 0 ≤ weight n u)
    (datum : Fin L → Fin U → LocalDatum shape)
    (tau zeta gain_taylor epsilon_in eta tau_arc rhoUpper v' : ℝ) (r_an : ℕ)
    (hYpos : 0 < Y) (hY1 : 1 ≤ Y) (hUpos : 0 < U) (hZpos : 0 < Z) (hLpos : 0 < L)
    (hZeq : Z = localOuterLength N) (hNeq : N = Y ^ zeta) (hAdef : A = (A_nat : ℤ))
    (hXeqRho : Xreal = Y ^ rho) (hrhoGe1 : 1 ≤ rho) (hrhoLe : rho ≤ rhoUpper)
    (hmPos : 0 < (m : ℝ)) (hmReal : 1 ≤ (m : ℝ))
    (hnormMult : normalizedPowerMultiplier Xreal Y (m : ℝ) = 1)
    (hSUp : c * rho ≤ (shape.degree : ℝ) + 1 - v')
    (hposX : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon_in)
    (h2zetaTau : 2 * zeta ≤ 3 * tau)
    (h2zeta1Z : Y ^ (2 * zeta) + 1 ≤ Y)
    (hTargPos : 1 ≤ grid.targetModulus)
    (hTargLeEta : (grid.targetModulus : ℝ) ≤ Xreal ^ eta)
    (hQref4 : 4 ≤ localRadix fixed epsilon_loc N)
    (hQrefHi : (localRadix fixed epsilon_loc N : ℝ) ≤ N ^ epsilon_loc)
    (hOutHi : (Z : ℝ) ≤ N ^ (2 : ℕ))
    (hLle2Y : (L : ℝ) ≤ 2 * Y)
    (hFixedOff : fixed.offsetBound = 6)
    (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hweightMeanLe : ∀ n ∈ Finset.range L, n ∉ bad →
      Drawing.weightMean (fun u => weight (A + (n : ℤ)) u) ≤ 2)
    (hpolyEq : ∀ n u label, (datum n u).polynomial label =
      powerTypeIPolynomial c scale shape.degree ((A + (n.val : ℤ) : ℤ) : ℝ) (m : ℝ) (posLabel label : ℝ))
    (harcZ : 16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
      6 * Y ^ (-(3 * zeta * epsilon_loc)))
    (hTayY : ∀ (X rho mult center pos z : ℝ),
      X = Y ^ rho → rho ≤ rhoUpper → 1 ≤ mult →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult →
      normalizedPowerMultiplier X Y mult ≤ 4 →
      c * rho ≤ (shape.degree : ℝ) + 1 - v' →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIPolynomial c scale shape.degree center mult pos)| ≤
        Y ^ (-gain_taylor))
    (hArcY : ∀ (X rho mult : ℝ) (pos ref Q Dh : ℕ) (A0 : ℤ) (L0 : ℕ) (I : CircleArc),
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < mult →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult →
      normalizedPowerMultiplier X Y mult ≤ 4 →
      (pos : ℝ) ≤ X ^ epsilon_in → (ref : ℝ) ≤ X ^ epsilon_in → pos ≠ ref →
      1 ≤ Q → (Q : ℝ) ^ Dh ≤ X ^ eta → Y ≤ (A0 : ℝ) →
      (A0 : ℝ) + (L0 : ℝ) ≤ 3 * Y →
      ((Finset.univ.filter (fun p : Fin L0 =>
        I.contains (originalRetainedPowerPhase c scale mult ((Q : ℝ) ^ Dh) pos ref ((A0 + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) /
        Y ≤
        (L0 : ℝ) / Y * I.length +
          powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc)) :
    LocalOffsetTests grid
      (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg hYpos.le bad)
        (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum) := by
  have _ := hQref4
  apply power_localOffsetTests_of_arc_count fixed grid hYpos hUpos
    (err := 2 * Y ^ (-gain_taylor)) (arcErr := powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc))
    (by positivity) bad weight hweightNn A hweightMeanLe datum
    (fun label z => originalRetainedPowerPhase c scale (m : ℝ) (grid.targetModulus : ℝ)
      (posLabel label) (posLabel fixed.reference) (z : ℝ))
    (fun label _ _ n _ u x => by
      have hmem : A_nat + n.val ∈ Finset.Ico A_nat (A_nat + L) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hcenter0 := hInRange (A_nat + n.val) hmem
      push_cast at hcenter0
      have hcenter : Y ≤ ((A + (n.val : ℤ) : ℤ) : ℝ) ∧ ((A + (n.val : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
        rw [hAdef]; push_cast; constructor <;> linarith [hcenter0.1, hcenter0.2, hYpos]
      have hxLe : |(x.val : ℝ)| ≤ Y ^ (3 * tau) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        calc (x.val : ℝ) ≤ (Z : ℝ) := by rw [hZeq]; exact_mod_cast x.isLt.le
          _ ≤ N ^ (2 : ℕ) := hOutHi
          _ = Y ^ (2 * zeta) := by
              rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
          _ ≤ Y ^ (3 * tau) := Real.rpow_le_rpow_of_exponent_le hY1 h2zetaTau
      have herr (lbl) :
          |Polynomial.eval (x.val : ℝ) ((datum n u).polynomial lbl) -
            scale * ((m : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel lbl : ℝ)) ^ c| ≤
          Y ^ (-gain_taylor) := by
        rw [hpolyEq n u lbl]
        have h1 := hTayY Xreal rho (m : ℝ) ((A + (n.val : ℤ) : ℤ) : ℝ) (posLabel lbl : ℝ) (x.val : ℝ)
          hXeqRho hrhoLe hmReal (by linarith [hnormMult]) (by linarith [hnormMult])
          hSUp hcenter.1 hcenter.2
          (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX lbl) hxLe
        rw [abs_sub_comm] at h1
        have hcast : ((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ) =
            ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) := by push_cast; ring
        rwa [hcast] at h1
      have hQ1 : (1 : ℝ) ≤ (grid.targetModulus : ℝ) := by exact_mod_cast hTargPos
      dsimp only [originalRetainedPowerPhase]
      rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < grid.targetModulus)]
      have hnum :
          |(Polynomial.eval (x.val : ℝ) ((datum n u).polynomial label) -
              Polynomial.eval (x.val : ℝ) ((datum n u).polynomial fixed.reference)) -
            scale * (((m : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel label : ℝ)) ^ c -
              ((m : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel fixed.reference : ℝ)) ^ c)| ≤
          2 * Y ^ (-gain_taylor) := by
        rw [show (Polynomial.eval (x.val : ℝ) ((datum n u).polynomial label) -
              Polynomial.eval (x.val : ℝ) ((datum n u).polynomial fixed.reference)) -
            scale * (((m : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel label : ℝ)) ^ c -
              ((m : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel fixed.reference : ℝ)) ^ c) =
            (Polynomial.eval (x.val : ℝ) ((datum n u).polynomial label) -
              scale * ((m : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel label : ℝ)) ^ c) -
            (Polynomial.eval (x.val : ℝ) ((datum n u).polynomial fixed.reference) -
              scale * ((m : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel fixed.reference : ℝ)) ^ c) by ring]
        exact (abs_sub _ _).trans (by linarith [herr label, herr fixed.reference])
      exact (div_le_div₀ (by positivity) hnum (by norm_num) hQ1).trans (by simp))
    (by omega)
    (fun label hret hne x I => by
      have hposNe : posLabel label ≠ posLabel fixed.reference := by
        intro heq; apply hne
        have hgrp := (fixed.retained_group_base label hret).1
        have hbase := (fixed.retained_group_base label hret).2
        rcases label with ⟨g, ⟨b0, j⟩⟩
        rcases hrf : fixed.reference with ⟨g0, ⟨b1, j0⟩⟩
        simp only [hrf] at hgrp hbase heq
        subst hgrp; subst hbase
        have hj : j = j0 := hinj_pos _ _ j j0 heq
        subst hj; rfl
      have hAxL : ((A + (x.val : ℤ) : ℤ) : ℝ) + (L : ℝ) ≤ 3 * Y := by
        have hxLe : (x.val : ℝ) ≤ Y ^ (2 * zeta) := by
          calc (x.val : ℝ) ≤ (Z : ℝ) := by rw [hZeq]; exact_mod_cast x.isLt.le
            _ ≤ N ^ (2 : ℕ) := hOutHi
            _ = Y ^ (2 * zeta) := by
                rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
        have hAL : (A_nat : ℝ) + (L : ℝ) ≤ 2 * Y + 1 := by
          have := (hInRange (A_nat + L - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
          have hcast : ((A_nat + L - 1 : ℕ) : ℝ) = (A_nat : ℝ) + (L : ℝ) - 1 := by
            have h1 : 1 ≤ A_nat + L := by omega
            push_cast [h1]; ring
          linarith
        rw [hAdef]; push_cast; linarith [h2zeta1Z]
      have hAlow : Y ≤ ((A + (x.val : ℤ) : ℤ) : ℝ) := by
        have h1 := (hInRange A_nat (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
        rw [hAdef]; push_cast; linarith
      have hTargCast : (localRadix fixed epsilon_loc N : ℝ) ^ grid.retainedHeight = (grid.targetModulus : ℝ) := by
        change (localRadix fixed epsilon_loc N : ℝ) ^ grid.retainedHeight =
          ((localRadix fixed epsilon_loc N ^ grid.retainedHeight : ℕ) : ℝ)
        exact (Nat.cast_pow _ _).symm
      have hcnt := hArcY Xreal rho (m : ℝ) (posLabel label) (posLabel fixed.reference)
        (localRadix fixed epsilon_loc N) grid.retainedHeight (A + (x.val : ℤ)) L I
        hXeqRho hrhoGe1 hrhoLe hmPos (by linarith [hnormMult]) (by linarith [hnormMult])
        (hposX label) (hposX fixed.reference) hposNe (by omega)
        (hTargCast.le.trans hTargLeEta) hAlow hAxL
      rw [hTargCast] at hcnt
      have hLdiv : (L : ℝ) / Y ≤ 2 := (div_le_iff₀ hYpos).mpr hLle2Y
      calc _ ≤ (L : ℝ) / Y * I.length + powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) := hcnt
        _ ≤ 2 * I.length + powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) := by
            nlinarith only [hLdiv, I.length_nonneg])
    (by
      have hQinv : Y ^ (-(3 * zeta * epsilon_loc)) ≤ ((localRadix fixed epsilon_loc N : ℝ) ^ 3)⁻¹ := by
        have h1 : (localRadix fixed epsilon_loc N : ℝ) ^ 3 ≤ Y ^ (3 * zeta * epsilon_loc) := by
          calc (localRadix fixed epsilon_loc N : ℝ) ^ 3
              ≤ (N ^ epsilon_loc) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQrefHi 3
            _ = Y ^ (3 * zeta * epsilon_loc) := by
                rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le,
                  ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
        rw [Real.rpow_neg hYpos.le]
        exact inv_anti₀ (by exact_mod_cast Nat.pow_pos (by omega : 0 < localRadix fixed epsilon_loc N)) h1
      rw [hFixedOff]; linarith)
    (by rw [hFixedOff]; norm_num)

/-- Auxiliary lemma assembling `LocalHypotheses` for a Type-I datum for power inputs. -/
private theorem powerTypeI_piece_localHypotheses
    {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon_loc N Y c scale : ℝ}
    (grid : LocalGrid fixed epsilon_loc N)
    (hFixedMass : fixed.massBound = 6)
    (hYpos : 0 < Y) (hN1 : 1 ≤ N)
    {m A_nat L U : ℕ} (hm : 1 ≤ m) (hLle2Y : (L : ℝ) ≤ 2 * Y)
    (A : ℤ) (_hAdef : A = (A_nat : ℤ))
    (sample : Finset ℤ) (hSampleDef : sample = Finset.Ico A (A + (L : ℤ)))
    (badRow badRoot : Finset ℕ) (badRootZ : Finset ℤ)
    (hbadRootDef : badRoot = badRootZ.image (fun z => (z - A).toNat))
    (weight : ℤ → Fin U → ℝ) (hweightNn : ∀ n u, 0 ≤ weight n u)
    (hweightMeanLe : ∀ n ∈ Finset.range L, n ∉ badRow →
      Drawing.weightMean (weight (A + (n : ℤ))) ≤ 2)
    (datum : Fin L → Fin U → LocalDatum shape) (rootDatum : ℤ → LocalDatum shape)
    (hbadRootZDef : badRootZ = powerRootBadCenters grid rootDatum sample)
    (slope : Fin shape.groups → ℝ) (omega : ℝ)
    (hslopeEq : ∀ g, slope g = omega)
    (posLabel : LocalLabel shape → ℕ) (hposN2 : ∀ label, (posLabel label : ℝ) ≤ N ^ (2 : ℕ))
    (hdatumMod : ∀ n u, (datum n u).returnModulus = 1)
    (hrootMod : ∀ z, (rootDatum z).returnModulus = 1)
    (hleadEq : ∀ n u z g, z = A + (n.val : ℤ) → z ∈ sample → (rootDatum z).leading g = (datum n u).leading g)
    (hstepEq : ∀ n u, ((datum n u).step : ℤ) = (1 + u.val : ℤ))
    (hpolyEq : ∀ n u label, (datum n u).polynomial label =
      powerTypeIPolynomial c scale shape.degree ((A + (n.val : ℤ) : ℤ) : ℝ) (m : ℝ) (posLabel label : ℝ))
    (hwtEq : ∀ n u, weight n u =
      originalPowerRowWeight (Group := Fin 1) (fun _ : Fin 1 => shape.degree) c scale
        N (((m ^ shape.degree * grid.commonModulus : ℕ) : ℝ))
        (fun _ => (m : ℝ)) (n : ℝ) (fun _ => omega) (1 + u.val : ℤ))
    (hSlopeAll : ∀ count (d : LocalData shape count), LocalSlopeTests grid d (fun _ _ label => slope label.1))
    (hAffAll : ∀ (g0 : LocalGrid fixed epsilon_loc N) {count : ℕ}
      (d : LocalData shape count) (om : ℝ) (center : Fin count → ℝ) (multiplier : Fin count → ℕ)
      (pos : LocalLabel shape → ℕ),
      (∀ label, (pos label : ℝ) ≤ N ^ (2 : ℕ)) →
      (∀ index, 0 < d.mass index →
        1 ≤ multiplier index ∧
        originalPowerRowWeight (Group := Fin 1) (fun _ : Fin 1 => shape.degree) c scale
          N (((multiplier index ^ shape.degree * g0.commonModulus : ℕ) : ℝ))
          (fun _ => (multiplier index : ℝ)) (center index) (fun _ => om)
          ((d.datum index).step : ℤ) ≠ 0 ∧
        ∀ label, (d.datum index).polynomial label =
          powerTypeIPolynomial c scale shape.degree (center index)
            (multiplier index : ℝ) (pos label : ℝ)) →
      LocalAffineForm g0 d (fun _ _ _ => om))
    (hOffset : LocalOffsetTests grid
      (originalPairData (originalIntervalMass Y (badRow ∪ badRoot))
        (originalIntervalMass_nonneg hYpos.le (badRow ∪ badRoot))
        (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum)) :
    LocalHypotheses grid
      (originalPairData (originalIntervalMass Y (badRow ∪ badRoot))
        (originalIntervalMass_nonneg hYpos.le (badRow ∪ badRoot))
        (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum) := by
  let pairData := originalPairData (originalIntervalMass Y (badRow ∪ badRoot))
    (originalIntervalMass_nonneg hYpos.le (badRow ∪ badRoot))
    (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum
  have hMass : ∑ index, pairData.mass index ≤ fixed.massBound :=
    (originalPairData_mass_le_of_good hYpos hLle2Y (badRow ∪ badRoot)
      (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum
      (fun n hnot => hweightMeanLe n.val (Finset.mem_range.mpr n.isLt)
        (fun hb => hnot (Finset.mem_union_left _ hb)))).trans (by rw [hFixedMass]; norm_num)
  have hRoots : ∀ index, 0 < pairData.mass index →
      ((pairData.datum index).returnModulus : ℝ) ≤ N.rpow (19 / 25) ∧ LocalRootTests grid (pairData.datum index) := by
    intro index hmass
    let p := originalPairEnumeration L U index
    have hnotU : p.1.val ∉ badRow ∪ badRoot := by
      by_contra hbad
      have hzero : pairData.mass index = 0 := by
        change (if p.1.val ∈ badRow ∪ badRoot then (0 : ℝ) else Y⁻¹) *
          weight (A + (p.1.val : ℤ)) p.2 / (U : ℝ) = 0
        simp [hbad]
      linarith
    have hmemS : A + (p.1.val : ℤ) ∈ sample := by
      rw [hSampleDef]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hnotRootZ : A + (p.1.val : ℤ) ∉ powerRootBadCenters grid rootDatum sample := fun hz =>
      hnotU (Finset.mem_union_right _ (by
        rw [hbadRootDef, hbadRootZDef]
        exact Finset.mem_image.mpr ⟨A + (p.1.val : ℤ), hz, by omega⟩))
    have hrt := localRootTests_congr grid (d₂ := datum p.1 p.2)
      ((hrootMod _).trans (hdatumMod p.1 p.2).symm)
      (fun g => hleadEq p.1 p.2 (A + (p.1.val : ℤ)) g rfl hmemS)
      (localRootTests_of_not_mem_powerRootBadCenters grid rootDatum sample hmemS hnotRootZ)
    have hret1 : (1 : ℝ) ≤ N.rpow (19 / 25 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    exact ⟨by
      change ((datum p.1 p.2).returnModulus : ℝ) ≤ N.rpow (19 / 25 : ℝ)
      rw [hdatumMod, Nat.cast_one]
      exact hret1,
      by simpa only [pairData, originalPairData, p] using hrt⟩
  have hAff : LocalAffineForm grid pairData (fun _ _ _ => omega) :=
    hAffAll grid pairData omega
      (fun index => ((A + (originalPairEnumeration L U index).1.val : ℤ) : ℝ))
      (fun _ => m) posLabel hposN2
      (fun index hmass => by
        let p := originalPairEnumeration L U index
        have hsupp : weight (A + (p.1.val : ℤ)) p.2 ≠ 0 := by
          intro h0
          have hzero : pairData.mass index = 0 := by
            change originalIntervalMass Y (badRow ∪ badRoot) p.1 *
              weight (A + (p.1.val : ℤ)) p.2 / (U : ℝ) = 0
            rw [h0, mul_zero, zero_div]
          linarith
        refine ⟨hm, ?_, fun label => hpolyEq p.1 p.2 label⟩
        change originalPowerRowWeight (Group := Fin 1) (fun _ : Fin 1 => shape.degree) c scale
          N (((m ^ shape.degree * grid.commonModulus : ℕ) : ℝ))
          (fun _ => (m : ℝ)) ((A + (p.1.val : ℤ) : ℤ) : ℝ) (fun _ => omega)
          ((datum p.1 p.2).step : ℤ) ≠ 0
        rw [hstepEq p.1 p.2, ← hwtEq (A + (p.1.val : ℤ)) p.2]
        exact hsupp)
  have hsf : (fun (_ : Fin (Fintype.card (Fin L × Fin U))) (_ : Fin (localOuterLength N))
      (label : LocalLabel shape) => slope label.1) = (fun _ _ _ => omega) :=
    funext fun _ => funext fun _ => funext fun label => hslopeEq label.1
  have hSlopeOm : LocalSlopeTests grid pairData (fun _ _ _ => omega) := by
    rw [← hsf]; exact hSlopeAll _ pairData
  exact ⟨hMass, hRoots, ⟨fun _ _ _ => omega, hAff, hSlopeOm⟩, hOffset⟩

/-- Auxiliary lemma proving `Automata.originalAutomaticFloorBounds` for Type-I power inputs. -/
private theorem powerTypeI_piece_floorBounds
    {q : ℕ} {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q (.power scale c hscale hc hnonint) positions twistDegree)
    {X scalePower : ℝ} {m : ℕ} {twist : ℝ[X]}
    (cfg : WindowConfiguration template X scalePower 1 m m twist)
    {Y rho rhoUpper tau zeta gain_taylor epsilon_in epsilon windowLen v' : ℝ}
    {A_nat L U : ℕ} {A : ℤ} (hAdef : A = (A_nat : ℤ))
    (hcount : cfg.count = Fintype.card (Fin L × Fin U))
    (hcenterEq : ∀ idx, cfg.center idx = A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ))
    (hstepEq : ∀ idx, (cfg.data.datum idx).step = 1 + (originalPairEnumeration L U (Fin.cast hcount idx)).2.val)
    (hpolyEq : ∀ idx label, (cfg.data.datum idx).polynomial label =
      powerTypeIPolynomial c scale template.shape.degree (cfg.center idx : ℝ) (m : ℝ)
        (template.position label.2.1 label.2.2 : ℝ))
    (hYpos : 0 < Y) (hYgt1 : 1 < Y) (hXpos : 0 < X) (hX1 : 1 ≤ X)
    (hmPos : 0 < (m : ℝ)) (hmReal : 1 ≤ (m : ℝ))
    (hYeq : Y = X / (m : ℝ)) (hNeq : cfg.scale = Y ^ zeta)
    (hXeqRho : X = Y ^ rho) (hrhoLe : rho ≤ rhoUpper)
    (hnormMult : normalizedPowerMultiplier X Y (m : ℝ) = 1)
    (hSUp : c * rho ≤ (template.shape.degree : ℝ) + 1 - v')
    (hFixedWin : template.fixed.windowLength = windowLen)
    (hUpH : ∀ a, cfg.scale ^ template.fixed.windowLength ≤
      (localBaseRadix template.fixed (localEpsilon template.fixed) cfg.scale a : ℝ) ^
        localUpperHeight template.fixed (localEpsilon template.fixed) cfg.scale a)
    (h3tauLeZ : Y ^ (3 * tau) ≤ Y)
    (hUeq : U = ⌊Y ^ (2 * tau)⌋₊)
    (hshiftLe : ∀ (u : Fin U) (xt : Fin (localOuterLength cfg.scale) ×
        Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau))
    (hscZ : scale * (5 : ℝ) ^ c ≤ Y ^ (2 : ℝ))
    (htayHalf : Y ^ (-gain_taylor) ≤ 1 / 2)
    (hlow1 : 1 ≤ scale * Y ^ c)
    (hwinRoom : Y ^ (2 + c * rhoUpper) + 2 ≤ Y ^ (zeta * windowLen))
    (hepsLe1 : epsilon ≤ 1)
    (hpos : ∀ label : LocalLabel template.shape, (template.position label.2.1 label.2.2 : ℝ) ≤ X ^ epsilon)
    (hposX : ∀ label : LocalLabel template.shape, (template.position label.2.1 label.2.2 : ℝ) ≤ X ^ epsilon_in)
    (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hTayY : ∀ (X0 rho0 mult center pos z : ℝ),
      X0 = Y ^ rho0 → rho0 ≤ rhoUpper → 1 ≤ mult →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult →
      normalizedPowerMultiplier X0 Y mult ≤ 4 →
      c * rho0 ≤ (template.shape.degree : ℝ) + 1 - v' →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X0 ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIPolynomial c scale template.shape.degree center mult pos)| ≤
        Y ^ (-gain_taylor)) :
    Automata.originalAutomaticFloorBounds cfg := by
  have _ := hUeq
  intro idx x t label
  let p := originalPairEnumeration L U (Fin.cast hcount idx)
  have hmem : A_nat + p.1.val ∈ Finset.Ico A_nat (A_nat + L) :=
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcenter0 := hInRange (A_nat + p.1.val) hmem
  push_cast at hcenter0
  have hcenterLo : Y ≤ (cfg.center idx : ℝ) := by
    rw [hcenterEq idx, hAdef]; push_cast; linarith [hcenter0.1]
  have hcenterHi2 : (cfg.center idx : ℝ) ≤ 2 * Y := by
    rw [hcenterEq idx, hAdef]; push_cast; linarith [hcenter0.2]
  have hcenterHi3 : (cfg.center idx : ℝ) ≤ 3 * Y := by linarith
  let zInt : ℤ := (x.val : ℤ) + (1 + p.2.val : ℤ) * (t.val : ℤ)
  have hzAbs : |(zInt : ℝ)| ≤ Y ^ (3 * tau) := by
    have hz : (|zInt| : ℤ) = (zInt.natAbs : ℤ) := (Int.natCast_natAbs _).symm
    have hcast : |(zInt : ℝ)| = (zInt.natAbs : ℝ) := by
      calc |(zInt : ℝ)| = ((|zInt| : ℤ) : ℝ) := Int.cast_abs.symm
        _ = ((zInt.natAbs : ℤ) : ℝ) := by rw [hz]
        _ = (zInt.natAbs : ℝ) := Int.cast_natCast _
    linarith [hshiftLe p.2 (x, t)]
  have hzEq : (x.val : ℝ) + ((cfg.data.datum idx).step : ℝ) * (t.val : ℝ) = (zInt : ℝ) := by
    rw [hstepEq idx]; dsimp only [zInt]; push_cast; ring
  have happrox : |scale * ((m : ℝ) * ((cfg.center idx : ℝ) + (zInt : ℝ)) +
        (template.position label.2.1 label.2.2 : ℝ)) ^ c -
      ((cfg.data.datum idx).polynomial label).eval
        ((x.val : ℝ) + ((cfg.data.datum idx).step : ℝ) * (t.val : ℝ))| ≤ 1 / 2 := by
    rw [hzEq, hpolyEq idx label]
    exact (hTayY X rho (m : ℝ) (cfg.center idx : ℝ)
      (template.position label.2.1 label.2.2 : ℝ) (zInt : ℝ)
      hXeqRho hrhoLe hmReal (by linarith [hnormMult]) (by linarith [hnormMult])
      hSUp hcenterLo hcenterHi3
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label) hzAbs).trans htayHalf
  have hzNn : 0 ≤ (zInt : ℝ) := by dsimp only [zInt]; positivity
  have hzLeY : (zInt : ℝ) ≤ Y := (le_abs_self _).trans (hzAbs.trans h3tauLeZ)
  have hargLo : Y ≤ (m : ℝ) * ((cfg.center idx : ℝ) + (zInt : ℝ)) +
      (template.position label.2.1 label.2.2 : ℝ) := by
    have hposNn : (0 : ℝ) ≤ (template.position label.2.1 label.2.2 : ℝ) := Nat.cast_nonneg _
    nlinarith only [hmReal, hcenterLo, hzNn, hposNn, hYpos]
  have hlo : 1 ≤ scale * ((m : ℝ) * ((cfg.center idx : ℝ) + (zInt : ℝ)) +
      (template.position label.2.1 label.2.2 : ℝ)) ^ c := by
    calc (1 : ℝ) ≤ scale * Y ^ c := hlow1
      _ ≤ scale * ((m : ℝ) * ((cfg.center idx : ℝ) + (zInt : ℝ)) +
          (template.position label.2.1 label.2.2 : ℝ)) ^ c :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hYpos.le hargLo (by linarith)) hscale.le
  have hmY : (m : ℝ) * Y = X := by rw [hYeq]; field_simp [hmPos.ne']
  have hpX : (template.position label.2.1 label.2.2 : ℝ) ≤ X :=
    (hpos label).trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hepsLe1)
  have hargHi : (m : ℝ) * ((cfg.center idx : ℝ) + (zInt : ℝ)) +
      (template.position label.2.1 label.2.2 : ℝ) ≤ 5 * X := by
    nlinarith only [hcenterHi2, hzLeY, hmY, hmPos, hpX]
  let M : ℕ := localBaseRadix template.fixed (localEpsilon template.fixed) cfg.scale label.2.1 ^
    localUpperHeight template.fixed (localEpsilon template.fixed) cfg.scale label.2.1
  have hhi : scale * ((m : ℝ) * ((cfg.center idx : ℝ) + (zInt : ℝ)) +
      (template.position label.2.1 label.2.2 : ℝ)) ^ c ≤ (M : ℝ) - 2 := by
    have h1 : scale * ((m : ℝ) * ((cfg.center idx : ℝ) + (zInt : ℝ)) +
        (template.position label.2.1 label.2.2 : ℝ)) ^ c ≤
        scale * (5 : ℝ) ^ c * X ^ c := by
      calc _ ≤ scale * (5 * X) ^ c :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hargHi (by linarith)) hscale.le
        _ = scale * (5 : ℝ) ^ c * X ^ c := by rw [Real.mul_rpow (by norm_num) hXpos.le]; ring
    have h2 : scale * (5 : ℝ) ^ c * X ^ c ≤ Y ^ (2 + c * rhoUpper) := by
      calc _ ≤ Y ^ (2 : ℝ) * (Y ^ rho) ^ c := by
            rw [hXeqRho]; exact mul_le_mul_of_nonneg_right hscZ (Real.rpow_nonneg (by positivity) _)
        _ = Y ^ (2 + c * rho) := by rw [← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]; congr 1; ring
        _ ≤ Y ^ (2 + c * rhoUpper) := Real.rpow_le_rpow_of_exponent_le hYgt1.le (by nlinarith only [hc, hrhoLe])
    have hMge : Y ^ (zeta * windowLen) ≤ (M : ℝ) := by
      calc Y ^ (zeta * windowLen)
          = (Y ^ zeta) ^ windowLen := Real.rpow_mul hYpos.le zeta windowLen
        _ = cfg.scale ^ template.fixed.windowLength := by rw [← hNeq, hFixedWin]
        _ ≤ (M : ℝ) := by simpa only [M, Nat.cast_pow] using hUpH label.2.1
    linarith [h1, h2, hwinRoom, hMge]
  have hfb := power_model_floor_bounds_of_approx happrox hlo hhi
  simpa only [M, Nat.cast_pow] using hfb

/-- Auxiliary lemma proving pointwise comparison-piece agreement with
`sub.translated` outside `floorBad` for Type-I power inputs. -/
private theorem powerTypeI_piece_match
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    (template : WindowTemplate q (.power scale c hscale hc hnonint) positions twistDegree)
    {X scalePower : ℝ} {m : ℕ} {twist : ℝ[X]}
    (cfg : WindowConfiguration template X scalePower 1 m m twist)
    {family : WindowCellFamily familyCount} {termCap : ℕ}
    {coeffBound retPow retConst : ℝ}
    (sub : WindowSubstitution cfg family termCap coeffBound retPow retConst)
    (machineEquiv : LocalLabel template.shape ≃ Fin s)
    (hpos : ∀ label, template.position label.2.1 label.2.2 = position (machineEquiv label))
    (sel : Fin s)
    (hsubEq : ∀ idx x t, sub.translated idx x t =
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => machineEquiv label)
        (fun label => comparisonRowKindAt sel (machineEquiv label))
        (fun _ => 0) (cfg.data.datum idx) x.val t.val)
    (hfloorCfg : Automata.originalAutomaticFloorBounds cfg)
    {Y rho rhoUpper tau gain_taylor epsilon_in v' : ℝ}
    {A_nat L U : ℕ} {A : ℤ} (hAdef : A = (A_nat : ℤ))
    (hcount : cfg.count = Fintype.card (Fin L × Fin U))
    (hcenterEq : ∀ idx, cfg.center idx = A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ))
    (hstepEq : ∀ idx, (cfg.data.datum idx).step = 1 + (originalPairEnumeration L U (Fin.cast hcount idx)).2.val)
    (hpolyEq : ∀ idx label, (cfg.data.datum idx).polynomial label =
      powerTypeIPolynomial c scale template.shape.degree (cfg.center idx : ℝ) (m : ℝ)
        (position (machineEquiv label) : ℝ))
    (hYpos : 0 < Y) (hmReal : 1 ≤ (m : ℝ))
    (hXeqRho : X = Y ^ rho) (hrhoLe : rho ≤ rhoUpper)
    (hnormMult : normalizedPowerMultiplier X Y (m : ℝ) = 1)
    (hSUp : c * rho ≤ (template.shape.degree : ℝ) + 1 - v')
    (hshiftLe : ∀ (u : Fin U) (xt : Fin (localOuterLength cfg.scale) ×
        Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau))
    (hposX : ∀ label : LocalLabel template.shape, (position (machineEquiv label) : ℝ) ≤ X ^ epsilon_in)
    (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hTayY : ∀ (X0 rho0 mult center pos z : ℝ),
      X0 = Y ^ rho0 → rho0 ≤ rhoUpper → 1 ≤ mult →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult →
      normalizedPowerMultiplier X0 Y mult ≤ 4 →
      c * rho0 ≤ (template.shape.degree : ℝ) + 1 - v' →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X0 ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIPolynomial c scale template.shape.degree center mult pos)| ≤
        Y ^ (-gain_taylor)) :
    ∀ (idx : Fin cfg.count) (x : Fin (localOuterLength cfg.scale))
      (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)),
      ‖typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output sel m twist
          (A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ) +
            ((x.val : ℤ) + (1 + (originalPairEnumeration L U (Fin.cast hcount idx)).2.val : ℤ) * (t.val : ℤ))) -
        sub.translated idx x t‖ ≤
      2 * (if ∃ label : LocalLabel template.shape,
          circleNorm (scale * ((m : ℝ) *
            ((A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ) +
              ((x.val : ℤ) + (1 + (originalPairEnumeration L U (Fin.cast hcount idx)).2.val : ℤ) * (t.val : ℤ)) : ℤ) : ℝ) +
            (position (machineEquiv label) : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
        then (1 : ℝ) else 0) := by
  intro idx x t
  let p := originalPairEnumeration L U (Fin.cast hcount idx)
  let sh : ℤ := (x.val : ℤ) + (1 + p.2.val : ℤ) * (t.val : ℤ)
  let zAll : ℤ := A + (p.1.val : ℤ) + sh
  have hzCenter : cfg.center idx + (x.val : ℤ) + ((cfg.data.datum idx).step : ℤ) * (t.val : ℤ) = zAll := by
    rw [hcenterEq idx, hstepEq idx]; dsimp only [zAll, sh, p]; push_cast; ring
  by_cases hfb : ∃ label : LocalLabel template.shape,
      circleNorm (scale * ((m : ℝ) * (zAll : ℝ) + (position (machineEquiv label) : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
  · rw [ite_eq_left (by simpa only [zAll, sh, p] using hfb), mul_one]
    have h1 := norm_typeIComparisonPiece_le_one frames hq (.power scale c hscale hc hnonint)
      position output houtput sel m twist zAll
    have h2 : ‖sub.translated idx x t‖ ≤ 1 := by
      rw [hsubEq idx x t]
      exact norm_automaticLocalProduct_le_one frames hq output houtput _ _ _ _ _ _
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [ite_eq_right (by simpa only [zAll, sh, p] using hfb), mul_zero]
    push Not at hfb
    have hmem : A_nat + p.1.val ∈ Finset.Ico A_nat (A_nat + L) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hcenter0 := hInRange (A_nat + p.1.val) hmem
    push_cast at hcenter0
    have hcenter : Y ≤ (cfg.center idx : ℝ) ∧ (cfg.center idx : ℝ) ≤ 3 * Y := by
      rw [hcenterEq idx, hAdef]; push_cast; constructor <;> linarith [hcenter0.1, hcenter0.2, hYpos]
    have hzAbs : |(sh : ℝ)| ≤ Y ^ (3 * tau) := by
      have hz : (|sh| : ℤ) = (sh.natAbs : ℤ) := (Int.natCast_natAbs _).symm
      have hcast : |(sh : ℝ)| = (sh.natAbs : ℝ) := by
        calc |(sh : ℝ)| = ((|sh| : ℤ) : ℝ) := Int.cast_abs.symm
          _ = ((sh.natAbs : ℤ) : ℝ) := by rw [hz]
          _ = (sh.natAbs : ℝ) := Int.cast_natCast _
      linarith [hshiftLe p.2 (x, t)]
    have hzEq : (x.val : ℝ) + ((cfg.data.datum idx).step : ℝ) * (t.val : ℝ) = (sh : ℝ) := by
      rw [hstepEq idx]; dsimp only [sh, p]; push_cast; ring
    have hargEq : (cfg.center idx : ℝ) + (sh : ℝ) = (zAll : ℝ) := by
      rw [hcenterEq idx]; dsimp only [zAll, sh, p]; push_cast; ring
    have hfloorEq : ∀ label : LocalLabel template.shape,
        Int.floor (((cfg.data.datum idx).polynomial label).eval
          ((x.val : ℝ) + ((cfg.data.datum idx).step : ℝ) * (t.val : ℝ))) =
        Int.floor (scale * ((m : ℝ) * (zAll : ℝ) + (position (machineEquiv label) : ℝ)) ^ c) := by
      intro label
      rw [hzEq, hpolyEq idx label]
      have happrox := hTayY X rho (m : ℝ) (cfg.center idx : ℝ)
        (position (machineEquiv label) : ℝ) (sh : ℝ)
        hXeqRho hrhoLe hmReal (by linarith [hnormMult]) (by linarith [hnormMult])
        hSUp hcenter.1 hcenter.2
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label) hzAbs
      rw [hargEq] at happrox
      exact (int_floor_eq_of_approx_of_circleNorm_gt (by positivity) happrox (hfb label)).symm
    have hprod := powerTypeIComparisonPiece_eq_automaticLocalProduct_of_floor_eq frames hq
      hscale hc hnonint position output template cfg machineEquiv hpos sel idx x t
      (fun label => by rw [hzCenter]; exact hfloorEq label)
      (fun label => (hfloorCfg idx x t label).1)
    rw [hzCenter] at hprod
    rw [hsubEq idx x t, ← hprod, sub_self, norm_zero]

private def powerTypeITemplate {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree)
    (s_deg : ℕ) (hs1 : 1 ≤ s_deg)
    (fixed : LocalFixed (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 1 hs1 (Or.inl rfl))) :
    WindowTemplate q (.power scale c hscale hc hnonint) (Finset.univ.image position) twistDegree where
  shape := globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 1 hs1 (Or.inl rfl)
  one_base := rfl
  base_eq := fun _ => rfl
  twistDegree_eq := rfl
  fixed := fixed
  position := fun _ j => position j
  position_injective := fun _ => hinj
  position_image := fun _ => rfl
  powerOrder := fun h => s_deg - h
  input_order := ⟨Nat.sub_zero s_deg, fun _ _ => le_rfl⟩

/-- Opaque per-piece Type-I construction for nonintegral-power inputs, isolating all
`LocalHypotheses`, floor-bound, matching, and substitution proofs from the outer `let`-bindings in
`exists_powerComparison_typeI_preparation`. -/
private theorem powerTypeI_single_piece
    {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree)
    {s_deg r_an r_wt B : ℕ} (hs1 : 1 ≤ s_deg) (hsLeR : s_deg ≤ r_an)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B)
    (hrAnWt : r_an ≤ r_wt) (hbaseWt : 1 ≤ r_wt)
    (hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg)) ≤ B)
    (fixed : LocalFixed (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 1 hs1 (Or.inl rfl)))
    {windowLen : ℝ} (hFixedWin : fixed.windowLength = windowLen)
    (hFixedOff : fixed.offsetBound = 6) (hFixedMass : fixed.massBound = 6)
    (sel : Fin s)
    {v tau zeta b rhoUpper gain_taylor epsilon_in eta tau_arc epsilon rootExp errExp C_floor C_piece : ℝ}
    (hvPos : 0 < v) (htauPos : 0 < tau) (hzetaPos : 0 < zeta) (hzetaTau100 : zeta ≤ tau / 100)
    (hzetaMod : zeta * ((11 * (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 1 hs1 (Or.inl rfl)).baseCount + 1 : ℕ) : ℝ) ≤ v / 2)
    (hzetaFreq : zeta * (weightF r_wt B : ℝ) ≤ v / 2)
    (hbPos : 0 < b) (h1m2bPos : 0 < 1 - 2 * b) (hrhoUpperDef : rhoUpper = (1 - 2 * b)⁻¹)
    (hbDegBudget : 2 * b * (s_deg : ℝ) / (1 - 2 * b) ≤ zeta / 1000)
    (hbRange : ∀ rho : ℝ, 1 ≤ rho → rho ≤ rhoUpper →
      (s_deg : ℝ) + v ≤ c * rho ∧ c * rho ≤ (s_deg : ℝ) + 1 - v)
    (htauKappa : tau ≤ largeDerivativeKappa r_an / 200)
    (hgainTaylorPos : 0 < gain_taylor) (hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200)
    (hetaPos : 0 < eta) (hepsLocEta : zeta * ((120 : ℝ) * localEpsilon fixed) ≤ eta)
    (hepsPos : 0 < epsilon) (hepsLe1 : epsilon ≤ 1) (hepsIn : epsilon ≤ epsilon_in)
    (hepsPosN2 : epsilon * rhoUpper ≤ 2 * zeta)
    (hrootEq : rootExp = if s_deg = 1 then 15 * zeta * localEpsilon fixed else zeta / 4)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (hCfloorDef : C_floor = (Fintype.card (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 1 hs1 (Or.inl rfl))) : ℝ) *
      originalShiftedPowerCountConstant c r_an)
    (hCfloorNn : 0 ≤ C_floor)
    (hCpieceDef : C_piece = 6 + 2 * C_floor)
    (params : WindowTransferParameters)
    {saving subC : ℝ} {tCap : ℕ} (hsubCPos : 0 < subC)
    (htCapLe : tCap ≤ params.termCap) (hsubCLe : subC ≤ params.constant)
    (hretLe : params.retainedPower ≤ saving)
    {X Y N : ℝ} {twist : ℝ[X]} {m A_nat L : ℕ} {A : ℤ}
    (hYeq : Y = X / (m : ℝ)) (hNeq : N = Y ^ zeta) (hAdef : A = (A_nat : ℤ))
    (hX1 : 1 ≤ X) (hm : 1 ≤ m) (hmPower : (m : ℝ) ≤ X ^ (2 * b))
    (hYge2 : 2 ≤ Y) (hNge2 : 2 ≤ N) (hN_scale : X ^ params.scalePower ≤ N)
    (htwistDeg : twist.natDegree ≤ twistDegree)
    (hLpos : 0 < L) (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hposCap : ∀ j : Fin s, (position j : ℝ) ≤ X ^ epsilon)
    (hGridEx : ∃ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (slope : Fin (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
          s_deg 1 hs1 (Or.inl rfl)).groups → ℝ),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed (localEpsilon fixed) N a) N (fixed.heightScale a)) ∧
      grid.retainedHeight = powerTargetHeight (powerBaseSeparation
        (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
          s_deg 1 hs1 (Or.inl rfl)).base fixed.reference.2.1) ∧
      grid.commonModulus = originalPowerModulus fixed (localEpsilon fixed) N ∧
      (∀ group, slope group ∈ Set.Ico 0 (grid.commonModulus : ℝ)) ∧
      (∀ label ∈ fixed.retained, slope label.1 = slope fixed.reference.1) ∧
      ∀ (count : ℕ) (data : LocalData (globalLocalShape
          (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 1 hs1 (Or.inl rfl)) count),
        LocalSlopeTests grid data (fun _ _ label => slope label.1))
    (hModAll : ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed (localEpsilon fixed) N a) N (fixed.heightScale a)) →
      grid.retainedHeight = powerTargetHeight (powerBaseSeparation
        (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
          s_deg 1 hs1 (Or.inl rfl)).base fixed.reference.2.1) →
      grid.commonModulus = originalPowerModulus fixed (localEpsilon fixed) N →
      1 < N ∧
      (∀ a, 2 ≤ localBaseRadix fixed (localEpsilon fixed) N a) ∧
      4 ≤ localRadix fixed (localEpsilon fixed) N ∧
      N ^ (localEpsilon fixed / 2) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
      (localRadix fixed (localEpsilon fixed) N : ℝ) ≤ N ^ localEpsilon fixed ∧
      1 ≤ localOuterLength N ∧ (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) ∧
      1 ≤ localInnerLength fixed (localEpsilon fixed) N ∧
      (localInnerLength fixed (localEpsilon fixed) N : ℝ) ≤ N ∧
      1 ≤ grid.commonModulus ∧
      (grid.commonModulus : ℝ) ≤ N ^ ((11 * (globalLocalShape
        (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 1 hs1 (Or.inl rfl)).baseCount : ℕ) : ℝ) ∧
      (grid.targetModulus : ℝ) ≤ N ^ (120 * localEpsilon fixed) ∧
      ∀ a, N ^ fixed.windowLength ≤
        (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) ^
          localUpperHeight fixed (localEpsilon fixed) N a)
    (hAffAll : ∀ (g0 : LocalGrid fixed (localEpsilon fixed) N) {count : ℕ}
      (d : LocalData (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 1 hs1 (Or.inl rfl)) count) (om : ℝ)
      (center : Fin count → ℝ) (multiplier : Fin count → ℕ)
      (pos : LocalLabel (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 1 hs1 (Or.inl rfl)) → ℕ),
      (∀ label, (pos label : ℝ) ≤ N ^ (2 : ℕ)) →
      (∀ index, 0 < d.mass index →
        1 ≤ multiplier index ∧
        originalPowerRowWeight (Group := Fin 1) (fun _ : Fin 1 => s_deg) c scale
          N (((multiplier index ^ s_deg * g0.commonModulus : ℕ) : ℝ))
          (fun _ => (multiplier index : ℝ)) (center index) (fun _ => om)
          ((d.datum index).step : ℤ) ≠ 0 ∧
        ∀ label, (d.datum index).polynomial label =
          powerTypeIPolynomial c scale s_deg (center index)
            (multiplier index : ℝ) (pos label : ℝ)) →
      LocalAffineForm g0 d (fun _ _ _ => om))
    (hRootCapY : ∀ (X0 rho0 : ℝ) (g0 : LocalGrid fixed (localEpsilon fixed) N)
      (mult : Fin (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 1 hs1 (Or.inl rfl)).groups → ℝ)
      (dat : ℤ → LocalDatum (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 1 hs1 (Or.inl rfl))) (smp : Finset ℤ),
      X0 = Y ^ rho0 → 1 ≤ rho0 →
      -(zeta / 1000) ≤ c * rho0 - (s_deg : ℝ) →
      c * rho0 - (s_deg : ℝ) ≤ 1 - v →
      (g0.targetModulus : ℝ) ≤ N ^ (120 * localEpsilon fixed) →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X0 Y (mult g) ∧
        normalizedPowerMultiplier X0 Y (mult g) ≤ 4) →
      (∀ n ∈ smp, (dat n).returnModulus = 1) →
      (∀ n ∈ smp, ∀ g, (dat n).leading g =
        scale * mult g ^ c * powerBinomial c s_deg * (n : ℝ) ^ (c - (s_deg : ℝ))) →
      (∀ n ∈ smp, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
      ((powerRootBadCenters g0 dat smp).card : ℝ) ≤
        Y * (if s_deg = 1
          then (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-(30 : ℝ))
          else N ^ (-(1 / 4 : ℝ))))
    (hSubAtN : ∀ (X0 scalePower0 : ℝ) (groups0 first0 second0 : ℕ) (twist0 : ℝ[X])
      (configuration : WindowConfiguration
        (powerTypeITemplate hq hs hscale hc hnonint position hinj twistDegree htwist s_deg hs1 fixed)
        X0 scalePower0 groups0 first0 second0 twist0),
      configuration.scale = N → Automata.originalAutomaticFloorBounds configuration →
      ∃ substitution : WindowSubstitution configuration (Automata.comparisonCellFamily frames hq)
          tCap subC saving subC,
        substitution.translated = fun index x t =>
          Automata.automaticLocalProduct frames hq
            (uniformOutputMap output) (uniformOutputTest output)
            (fun label => label.2.2) (fun label => comparisonRowKindAt sel label.2.2)
            (fun _ => 0) (configuration.data.datum index) x.val t.val)
    (hRowY : ∀ (X0 mult mod0 rho0 : ℝ) (smp : Finset ℤ) (H0 : ℕ) (t : ℝ),
      X0 = Y ^ rho0 → 0 < mult →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult → normalizedPowerMultiplier X0 Y mult ≤ 4 →
      (s_deg : ℝ) + v ≤ c * rho0 → c * rho0 ≤ (s_deg : ℝ) + 1 - v →
      1 ≤ mod0 → mod0 ≤ Y ^ (v / 2) → (H0 : ℝ) ≤ Y ^ (v / 2) → (smp : Set ℤ).OrdConnected →
      0 < t → t < largeDerivativeKappa r_an / 100 →
      (∀ n ∈ smp, (n : ℝ) / Y ∈ Set.Icc 1 3) →
      ((originalPowerRowBadCenters c scale mod0 (fun _ : Fin s_deg => mult) (fun _ => 0)
        (fun row => row.val + 1) smp H0 (Y ^ (-t))).card : ℝ) / Y ≤
        (((2 * H0 + 1) ^ s_deg : ℕ) : ℝ) * finitePowerCountConstant c s_deg r_an *
          Y ^ (-(t / (4 * (r_an : ℝ)))) ∧
      ∀ n ∈ smp, n ∉ originalPowerRowBadCenters c scale mod0 (fun _ : Fin s_deg => mult)
        (fun _ => 0) (fun row => row.val + 1) smp H0 (Y ^ (-t)) →
        Transfer.RowNonresonance (fun row : Fin s_deg =>
          originalPowerTaylorRow c scale mod0 mult 0 (row.val + 1) (n : ℝ)) (H0 : ℝ) (Y ^ (-t)))
    (hFreqY : ∀ (N0 : ℝ) (H0 : ℕ), N0 = N → (H0 : ℝ) ≤ N0 ^ (weightF r_wt B : ℝ) →
      (((2 * H0 + 1) ^ s_deg : ℕ) : ℝ) * finitePowerCountConstant c s_deg r_an *
        Y ^ (-(tau / (4 * (r_an : ℝ)))) ≤ N0 ^ (-(10 * (weightG r_wt B : ℝ))))
    (hWtY : ∀ (rd : RowCoordinates (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg))
        (OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s_deg))),
      (∀ i, rd.order i ≤ r_wt) →
      (∀ i, (rd.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ))) →
      ∀ (rad : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg) → ℝ),
      (∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rad i) →
      (∀ i, rad i ≤ 1 / 4) →
      ∀ (val : OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s_deg) → ℝ),
      Transfer.RowNonresonance val (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau)) →
      ∀ (tgt : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg) → ℝ) (A0 : ℤ),
      ‖intervalMean A0 ⌊Y ^ (2 * tau)⌋₊ (fun u => (rd.weight rad val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))) ∧
      ‖intervalMean A0 ⌊Y ^ (2 * tau)⌋₊ (fun u => (rd.weight (fun i => 2 * rad i) val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))))
    (hTransY : ∀ (U0 : ℕ) [NeZero U0], U0 = ⌊Y ^ (2 * tau)⌋₊ →
      ∀ (aux : FiniteLaw Unit)
        (rd : RowCoordinates (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg))
          (OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s_deg))),
      (∀ i, rd.order i ≤ r_wt) →
      (∀ i, (rd.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ))) →
      ∀ (rad : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg) → ℝ),
      (∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rad i) →
      (∀ i, rad i ≤ 1 / 4) →
      ∀ (val : ℤ → OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s_deg) → ℝ)
        (tgt : ℤ → OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg) → ℝ)
        (A0 : ℤ) (L0 : ℕ), (L0 : ℝ) ≤ 2 * Y →
      ∀ (bad : Finset ℕ),
      ((Finset.range L0 ∩ bad).card : ℝ) ≤ 1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) →
      (∀ n ∈ Finset.range L0, n ∉ bad →
        Transfer.RowNonresonance (val (A0 + (n : ℤ))) (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau))) →
      ∀ (sh : Fin U0 × Unit → ℤ),
      (∀ p, ((sh p).natAbs : ℝ) ≤ Y ^ (3 * tau)) →
      (∀ n ∈ Finset.range L0, ∀ p,
        rd.drawWeight rad val tgt (A0 + (n : ℤ)) p ≠ 0 ∨
          rd.drawWeight rad val tgt (A0 + (n : ℤ) + sh p) p ≠ 0 →
        ∀ i, ‖rd.coordinate (val (A0 + (n : ℤ) + sh p)) (tgt (A0 + (n : ℤ) + sh p)) (1 + (p.1.val : ℤ)) i -
              rd.coordinate (val (A0 + (n : ℤ))) (tgt (A0 + (n : ℤ))) (1 + (p.1.val : ℤ)) i‖ ≤
          1 * N ^ (-3 : ℝ) * rad i) →
      ∀ (F : ℤ → ℂ), (∀ z : ℤ, ‖F z‖ ≤ 1) →
      ‖(Complex.ofReal Y)⁻¹ * intervalSum A0 L0 F -
        (Complex.ofReal Y)⁻¹ * intervalSum A0 L0 (fun n =>
          ((FiniteLaw.uniform (Fin U0)).prod aux).complex (fun p =>
            (rd.drawWeight rad val tgt n p : ℂ) * F (n + sh p)))‖ ≤ N ^ (-(1 : ℝ)))
    (hMoveY : ∀ (X0 rho0 mod0 : ℝ) (mult om : Fin 1 → ℝ) (center x t u : ℤ),
      X0 = Y ^ rho0 → 0 < mod0 →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X0 Y (mult g) ∧
        normalizedPowerMultiplier X0 Y (mult g) ≤ 4) →
      (∀ h : Fin 1, (c - (h.val : ℝ)) * rho0 - (s_deg : ℝ) ≤ 1 - v) →
      (Y ≤ (center : ℝ) ∧ (center : ℝ) ≤ 3 * Y) →
      (Y ≤ ((center + (x + u * t) : ℤ) : ℝ) ∧ ((center + (x + u * t) : ℤ) : ℝ) ≤ 3 * Y) →
      |(x : ℝ)| ≤ N ^ (2 : ℕ) → |(t : ℝ)| ≤ N ^ (2 : ℕ) →
      |(u : ℝ)| ≤ Y ^ (2 * tau) → |((x + u * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) →
      originalPowerRowWeight (fun _ : Fin 1 => s_deg) c scale N mod0 mult (center : ℝ) om u ≠ 0 ∨
        originalPowerRowWeight (fun _ : Fin 1 => s_deg) c scale N mod0 mult ((center + (x + u * t) : ℤ) : ℝ) om u ≠ 0 →
      ∀ coord : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg),
      ‖(originalPowerRowCoordinates (Fin 1) (fun _ : Fin 1 => s_deg)).coordinate
          (originalPowerRowValue (fun _ : Fin 1 => s_deg) c scale mod0 mult ((center + (x + u * t) : ℤ) : ℝ))
          (originalPowerRowTarget (fun _ : Fin 1 => s_deg) mod0 om) u coord -
        (originalPowerRowCoordinates (Fin 1) (fun _ : Fin 1 => s_deg)).coordinate
          (originalPowerRowValue (fun _ : Fin 1 => s_deg) c scale mod0 mult (center : ℝ))
          (originalPowerRowTarget (fun _ : Fin 1 => s_deg) mod0 om) u coord‖ ≤
        1 * N ^ (-3 : ℝ) * originalPowerRowRadius (Fin 1) (fun _ : Fin 1 => s_deg) N mod0 coord)
    (hTayY : ∀ (X0 rho0 mult center pos z : ℝ),
      X0 = Y ^ rho0 → rho0 ≤ rhoUpper → 1 ≤ mult →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult →
      normalizedPowerMultiplier X0 Y mult ≤ 4 →
      c * rho0 ≤ (s_deg : ℝ) + 1 - v →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X0 ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIPolynomial c scale s_deg center mult pos)| ≤
        Y ^ (-gain_taylor))
    (hNearY : ∀ (X0 rho0 mult pos : ℝ) (smp : Finset ℤ) (g0 : ℝ),
      X0 = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult →
      normalizedPowerMultiplier X0 Y mult ≤ 4 →
      |pos| ≤ X0 ^ epsilon_in → (smp : Set ℤ).OrdConnected →
      (∀ n ∈ smp, (n : ℝ) / Y ∈ Set.Icc (1 : ℝ) 3) →
      0 < g0 → g0 < largeDerivativeKappa r_an / 100 → g0 ≤ gain_taylor →
      ((smp.filter (fun z : ℤ =>
        circleNorm (scale * (mult * (z : ℝ) + pos) ^ c) ≤ Y ^ (-g0))).card : ℝ) / Y ≤
        originalShiftedPowerCountConstant c r_an * Y ^ (-(g0 / (4 * (r_an : ℝ)))))
    (hArcY : ∀ (X0 rho0 mult : ℝ) (pos ref Q Dh : ℕ) (A0 : ℤ) (L0 : ℕ) (I : CircleArc),
      X0 = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult →
      normalizedPowerMultiplier X0 Y mult ≤ 4 →
      (pos : ℝ) ≤ X0 ^ epsilon_in → (ref : ℝ) ≤ X0 ^ epsilon_in → pos ≠ ref →
      1 ≤ Q → (Q : ℝ) ^ Dh ≤ X0 ^ eta → Y ≤ (A0 : ℝ) →
      (A0 : ℝ) + (L0 : ℝ) ≤ 3 * Y →
      ((Finset.univ.filter (fun p : Fin L0 =>
        I.contains (originalRetainedPowerPhase c scale mult ((Q : ℝ) ^ Dh) pos ref ((A0 + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) /
        Y ≤
        (L0 : ℝ) / Y * I.length +
          powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc))
    (h4Z : (4 : ℝ) ≤ N) (h2tauZ : (2 : ℝ) ≤ Y ^ (2 * tau))
    (hsumTauZ : Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau))
    (h3tauLeZ : Y ^ (3 * tau) ≤ Y) (h2zeta1Z : Y ^ (2 * zeta) + 1 ≤ Y)
    (hscZ : scale * (5 : ℝ) ^ c ≤ Y ^ (2 : ℝ))
    (htayHalf : Y ^ (-gain_taylor) ≤ 1 / 2)
    (hlow1 : 1 ≤ scale * Y ^ c)
    (hwinRoom : Y ^ (2 + c * rhoUpper) + 2 ≤ Y ^ (zeta * windowLen))
    (harcZ : 16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
      6 * Y ^ (-(3 * zeta * localEpsilon fixed)))
    (hE1Z : N ^ (-(1 : ℝ)) ≤ Y ^ (-errExp * rhoUpper))
    (hE9Z : N ^ (-(9 : ℝ)) ≤ Y ^ (-errExp * rhoUpper))
    (hER1Z : N ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper))
    (hEFZ : Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) ≤ Y ^ (-errExp * rhoUpper)) :
    ∃ (cfg : WindowConfiguration
          (powerTypeITemplate hq hs hscale hc hnonint position hinj twistDegree htwist s_deg hs1 fixed)
          X params.scalePower 1 m m twist)
      (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
        params.termCap params.constant params.retainedPower params.constant),
      ‖(Y : ℂ)⁻¹ * intervalSum A L
          (typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output sel m twist) -
        windowSubstitutionMean sub‖ ≤
        C_piece * Y ^ (-errExp * rhoUpper) := by
  let shape := globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 1 hs1 (Or.inl rfl)
  let template := powerTypeITemplate hq hs hscale hc hnonint position hinj twistDegree htwist s_deg hs1 fixed
  let star : Fin shape.baseCount := ⟨0, by change 0 < 1; omega⟩
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hXpos : 0 < X := by linarith
  have hN1 : 1 ≤ N := by linarith
  obtain ⟨grid, slope, hLowEq, hRetEq, hComEq, _, _, hSlopeAll⟩ := hGridEx
  obtain ⟨_, _hQa, hQref4, hQrefLo, hQrefHi, hOut1, hOutHi, hIn1, hInHi,
    _, hComHi, hTargMod, hUpH⟩ := hModAll grid hLowEq hRetEq hComEq
  let posLabel : LocalLabel shape → ℕ := fun label => position label.2.2
  let Z : ℕ := localOuterLength N
  let T : ℕ := localInnerLength fixed (localEpsilon fixed) N
  let U : ℕ := ⌊Y ^ (2 * tau)⌋₊
  let H : ℕ := ⌊N ^ (weightF r_wt B : ℕ)⌋₊
  let rho : ℝ := Real.log X / Real.log Y
  let modulus : ℝ := ((m ^ s_deg * grid.commonModulus : ℕ) : ℝ)
  have hRet120 : grid.retainedHeight = 120 := hRetEq.trans (powerTargetHeight_one_base rfl fixed.reference.2.1)
  obtain ⟨hXeqRho, hrhoGe1, hrhoLe, hnormMult, hLle2Y, hTargPos, hTargLeEta,
    hmodGe1, hmodLeN11, hmodLeYv, hposX, hposN2, hUpos, hshiftLe, hHleN, hHleYv, hrowRadHi⟩ :=
    powerTypeI_scale_and_modulus_prep fixed (s := s_deg) (r_wt := r_wt) (B := B) (D := 120)
      (baseCount0 := shape.baseCount) (H := H) (v := v) (tau := tau)
      (zeta := zeta) (b := b) (rhoUpper := rhoUpper) (eta := eta)
      (epsilon_in := epsilon_in) (epsilon := epsilon) (epsilon_loc := localEpsilon fixed)
      (Xreal := X) (Y := Y) (N := N) (m := m) (A_nat := A_nat) (L := L) (U := U) (Z := Z) (T := T)
      rfl hYeq hNeq hX1 hm hmPower hYge2 hNge2 hbPos h1m2bPos hrhoUpperDef hbDegBudget
      hzetaPos hzetaMod hzetaFreq hetaPos hepsLocEta hepsPos.le hepsIn hepsPosN2
      grid hRet120 hQref4 hQrefHi hComHi hOutHi hInHi h4Z h2tauZ hsumTauZ hLpos hInRange
      posLabel (fun label => hposCap label.2.2) rfl rfl
  have hSRange := hbRange rho hrhoGe1 hrhoLe
  have : Nonempty (Fin Z) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hOut1⟩⟩
  have : Nonempty (Fin T) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hIn1⟩⟩
  have : Nonempty (Fin U) := ⟨⟨0, by omega⟩⟩
  have : NeZero U := ⟨by omega⟩
  let inner : FiniteLaw (Fin Z × Fin T) := FiniteLaw.uniform (Fin Z × Fin T)
  let shift : Fin U → Fin Z × Fin T → ℤ :=
    fun u xt => (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)
  let sample : Finset ℤ := Finset.Ico A (A + (L : ℤ))
  have hsampleOrd : ((sample : Set ℤ)).OrdConnected := by
    rw [show (sample : Set ℤ) = Set.Ico A (A + (L : ℤ)) by simp [sample]]
    exact Set.ordConnected_Ico
  have hsampleRange : ∀ n ∈ sample, (n : ℝ) / Y ∈ Set.Icc (1 : ℝ) 3 := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    have hnn : 0 ≤ n := by omega
    obtain ⟨hlo, hhi⟩ := hInRange n.toNat (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hncast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hncast] at hlo hhi
    exact ⟨(one_le_div hYpos).mpr hlo, (div_le_iff₀ hYpos).mpr (by linarith)⟩
  have hsampleIcc : ∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y := fun n hn => by
    obtain ⟨h1, h2⟩ := hsampleRange n hn
    exact ⟨(one_le_div hYpos).mp h1, (div_le_iff₀ hYpos).mp h2⟩
  let omega : ℝ := slope ⟨0, by change 0 < 1; omega⟩
  let rowData := originalPowerRowCoordinates (Fin 1) (d := 0) (fun _ : Fin 1 => s_deg)
  let rowRadius := originalPowerRowRadius (Fin 1) (d := 0) (fun _ : Fin 1 => s_deg) N modulus
  let rowValue : ℤ → OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s_deg) → ℝ :=
    fun (n : ℤ) => originalPowerRowValue (Group := Fin 1) (d := 0) (fun _ : Fin 1 => s_deg)
      c scale modulus (fun _ => (m : ℝ)) (n : ℝ)
  let rowTarget : ℤ → OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg) → ℝ :=
    fun _ => originalPowerRowTarget (Group := Fin 1) (d := 0) (fun _ : Fin 1 => s_deg)
      modulus (fun _ => omega)
  let weight : ℤ → Fin U → ℝ := fun n u =>
    rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val)
  have hrowOrder : ∀ i, rowData.order i ≤ r_wt := fun i =>
    (originalPowerRowCoordinates_order_le (fun _ : Fin 1 => s_deg) (fun _ => by simp) i).trans
      (hsLeR.trans hrAnWt)
  have hrowMult : ∀ i, (rowData.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ)) := by
    intro i
    have hm1 : (rowData.multiplier i : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
    rw [hm1]; exact Real.one_le_rpow hN1 (by positivity)
  have hrowRadLo : ∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rowRadius i := fun i =>
    power_weightH_radius_lower hN1 (by linarith) hrWt1 (hsLeR.trans hrAnWt) hbaseWt
      (originalPowerRow_bounds i.1).2.2 hmodLeN11
  have hweightBds : ∀ (n : ℤ) (u : Fin U),
      0 ≤ weight n u ∧ weight n u ≤ N ^ (weightG r_wt B : ℝ) := fun n u =>
    rowData.drawWeight_bounds (ν := Unit) hrWt1 hBge hCardCoord hN1
      rowRadius hrowRadLo rowValue rowTarget n (u, ())
  have hweightNn : ∀ (n : ℤ) (u : Fin U), 0 ≤ weight n u := fun n u => (hweightBds n u).1
  have hweightHi : ∀ (n : ℤ) (u : Fin U), weight n u ≤ N ^ (weightG r_wt B : ℝ) :=
    fun n u => (hweightBds n u).2
  let datum : Fin L → Fin U → LocalDatum shape :=
    fun n u => ptiLocalDatum shape c scale hcNonint hscale posLabel twist htwistDeg
      ((A + (n.val : ℤ) : ℤ) : ℝ)
      (by linarith [(hsampleIcc (A + (n.val : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1])
      m hm (1 + u.val) (by omega)
  let rootDatum : ℤ → LocalDatum shape := fun z =>
    ptiLocalDatum shape c scale hcNonint hscale posLabel twist htwistDeg
      (if 1 ≤ z then (z : ℝ) else 1)
      (by split_ifs with hz1; exact_mod_cast (by omega : 0 < z); norm_num)
      m hm 1 le_rfl
  let badRow := (originalPowerRowBadCenters c scale modulus (fun _ : Fin s_deg => (m : ℝ)) (fun _ => 0)
    (fun row => row.val + 1) sample H (Y ^ (-tau))).image (fun z => (z - A).toNat)
  let badRootZ := powerRootBadCenters grid rootDatum sample
  let badRoot := badRootZ.image (fun z => (z - A).toNat)
  obtain ⟨hbadRowCard, hRowGood, hweightMeanLe, hbadRootCard⟩ :=
    powerTypeI_row_and_root_prep (omega := omega) fixed rfl hrWt1 hBge hUpos rfl hNeq hXeqRho hYpos hY1 hN1 hNge2
      hmPos hnormMult hrhoGe1 hrhoLe (by linarith) hSRange hvPos hzetaPos htauPos htauKappa
      hmodGe1 hmodLeYv hHleN hHleYv grid hTargMod hQrefLo hrootEq herrRoot hER1Z
      A hAdef sample rfl hsampleOrd hsampleRange hsampleIcc
      rowData rowRadius rowValue rowTarget weight
      hrowOrder hrowMult hrowRadLo hrowRadHi
      (fun n row => by
        have h0 : row.2.1.val = 0 := by omega
        change originalPowerTaylorRow c scale modulus (m : ℝ) row.2.1.val (row.2.2.val + 1) (n : ℝ) = _
        rw [h0])
      (fun _ _ => rfl)
      rootDatum (fun _ _ => rfl)
      (fun n hn _ => by
        have h1z : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith [(hsampleIcc n hn).1])
        dsimp only [rootDatum, ptiLocalDatum]
        rw [ite_eq_left h1z])
      hRowY hFreqY hWtY hRootCapY
  have hTransApply := powerTypeI_translation_bound hAdef inner rowData rowRadius rowValue rowTarget weight
    badRow shift hNeq hXeqRho hYpos hN1 (by linarith) hmPos hnormMult hSRange.2 hLle2Y hOutHi hInHi
    rfl h3tauLeZ hInRange (fun _ _ => rfl) hshiftLe hrowOrder hrowMult hrowRadLo hrowRadHi
    hbadRowCard hRowGood rfl rfl rfl rfl (fun _ _ => rfl) hTransY hMoveY
  have hOffset := powerTypeI_offset_tests fixed (localEpsilon fixed) N Y X rho c scale m posLabel
    (fun _ _ j₁ j₂ h => hinj h) grid A A_nat L U Z (badRow ∪ badRoot)
    weight hweightNn datum tau zeta gain_taylor epsilon_in eta tau_arc rhoUpper v r_an
    hYpos hY1 (by omega) (by omega) hLpos rfl hNeq hAdef hXeqRho hrhoGe1 hrhoLe hmPos hmReal
    hnormMult hSRange.2 hposX (by linarith) h2zeta1Z hTargPos hTargLeEta hQref4 hQrefHi hOutHi
    hLle2Y hFixedOff hInRange
    (fun n hn hnot => hweightMeanLe n hn (fun hb => hnot (Finset.mem_union_left _ hb)))
    (fun _ _ _ => rfl) harcZ hTayY hArcY
  have hHyp := powerTypeI_piece_localHypotheses fixed grid hFixedMass hYpos hN1 hm hLle2Y
    A hAdef sample rfl badRow badRoot badRootZ rfl weight hweightNn hweightMeanLe
    datum rootDatum rfl slope omega (fun g => congrArg slope (Fin.ext (by
      have hg : g.val < 1 := g.isLt
      change g.val = 0
      omega))) posLabel hposN2
    (fun _ _ => rfl) (fun _ => rfl)
    (fun n _ z _ hz hmem => by
      have h1z : 1 ≤ z := by exact_mod_cast (show (1 : ℝ) ≤ (z : ℝ) by linarith [(hsampleIcc z hmem).1])
      rw [hz] at h1z
      simp [rootDatum, datum, ptiLocalDatum, hz, h1z])
    (fun n u => by change ((1 + u.val : ℕ) : ℤ) = _; push_cast; rfl)
    (fun _ _ _ => rfl)
    (fun n u => by
      change rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val) = _
      dsimp only [rowData, rowRadius, rowValue, rowTarget, originalPowerRowWeight, modulus]; rfl)
    hSlopeAll hAffAll hOffset
  let cfg : WindowConfiguration template X params.scalePower 1 m m twist :=
    { groups_eq := rfl
      scale := N
      scale_ge_two := hNge2
      scale_lower := hN_scale
      grid := grid
      count := Fintype.card (Fin L × Fin U)
      data := originalPairData (originalIntervalMass Y (badRow ∪ badRoot))
        (originalIntervalMass_nonneg hYpos.le (badRow ∪ badRoot))
        (fun n : Fin L => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum
      tests := hHyp
      center := fun idx => A + ((originalPairEnumeration L U idx).1.val : ℤ)
      center_pos := fun idx => by
        have hlo := (hsampleIcc (A + ((originalPairEnumeration L U idx).1.val : ℤ))
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
        exact_mod_cast (by linarith : (0 : ℝ) < ((A + ((originalPairEnumeration L U idx).1.val : ℤ) : ℤ) : ℝ))
      multiplier := fun _ => m
      multiplier_pos := fun _ => hm
      multiplier_eq := fun _ => by simp
      model_eq := fun idx label z => by
        dsimp only [originalPairData, datum, ptiLocalDatum, template, powerTypeITemplate, windowOriginalModel]
        rw [powerTypeIPolynomial_eval]
        simp only [posLabel]
        rfl
      twist_eq := fun idx z => by
        dsimp only [originalPairData, datum, ptiLocalDatum]
        exact powerShiftedTwist_eval shape twist (fun _ => (m : ℝ)) _ z }
  have hfloorCfg : Automata.originalAutomaticFloorBounds cfg :=
    powerTypeI_piece_floorBounds hscale hc hnonint template cfg hAdef rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      hYpos (by linarith) hXpos hX1 hmPos hmReal hYeq hNeq hXeqRho hrhoLe hnormMult
      hSRange.2 hFixedWin hUpH h3tauLeZ rfl hshiftLe hscZ htayHalf hlow1 hwinRoom
      hepsLe1 (fun label => hposCap label.2.2) hposX hInRange hTayY
  obtain ⟨subBase, hsubEq⟩ := hSubAtN X params.scalePower 1 m m twist cfg rfl hfloorCfg
  let sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
      params.termCap params.constant params.retainedPower params.constant :=
    widenWindowSubstitution subBase htCapLe hsubCLe hretLe hsubCLe hsubCPos.le
  let machineEquiv := comparisonTypeILabelEquiv q hq s hs twistDegree htwist s_deg hs1
  have hsubPt : ∀ idx x t, sub.translated idx x t =
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => machineEquiv label)
        (fun label => comparisonRowKindAt sel (machineEquiv label))
        (fun _ => 0) (cfg.data.datum idx) x.val t.val :=
    fun idx x t => congrFun (congrFun (congrFun hsubEq idx) x) t
  let G : ℤ → ℂ := typeIComparisonPiece frames hq (.power scale c hscale hc hnonint)
    position output sel m twist
  have hGnorm : ∀ z : ℤ, ‖G z‖ ≤ 1 :=
    norm_typeIComparisonPiece_le_one frames hq (.power scale c hscale hc hnonint)
      position output houtput sel m twist
  let floorBad : ℤ → ℝ := fun z =>
    if ∃ label : LocalLabel shape,
      circleNorm (scale * ((m : ℝ) * (z : ℝ) + (position label.2.2 : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
    then 1 else 0
  have hfloorBds : ∀ z : ℤ, 0 ≤ floorBad z ∧ floorBad z ≤ 1 := fun z => by
    dsimp only [floorBad]; split_ifs <;> norm_num
  have hmatch := powerTypeI_piece_match frames hq hscale hc hnonint position output houtput
    template cfg sub machineEquiv (fun _ => rfl) sel hsubPt hfloorCfg
    hAdef rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    hYpos hmReal hXeqRho hrhoLe hnormMult hSRange.2 hshiftLe hposX hInRange hTayY
  have hG_trans := hTransApply G hGnorm
  have hE_trans := hTransApply (fun z => (floorBad z : ℂ)) (fun z => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hfloorBds z).1]; exact (hfloorBds z).2)
  have hfloorSum : Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ)) ≤
      C_floor * Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) := by
    have hlab : ∀ label : LocalLabel shape,
        (((Finset.Ico A (A + (L : ℤ))).filter (fun z : ℤ =>
          circleNorm (scale * ((m : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤
            Y ^ (-gain_taylor))).card : ℝ) / Y ≤
          originalShiftedPowerCountConstant c r_an * Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) :=
      fun label => hNearY X rho (m : ℝ) (posLabel label : ℝ) sample gain_taylor
        hXeqRho hrhoGe1 hrhoLe hmPos (by linarith [hnormMult]) (by linarith [hnormMult])
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label)
        hsampleOrd hsampleRange hgainTaylorPos (by linarith [hgainTaylorPos, hgainTaylorKappa]) le_rfl
    rw [hCfloorDef]
    simpa only [floorBad, posLabel, Int.cast_add, Int.cast_natCast] using
      pti_floorBad_average_le (shape := shape) (L := L) (Y := Y)
        (Ccount := originalShiftedPowerCountConstant c r_an)
        (decay := gain_taylor / (4 * (r_an : ℝ))) hYpos A c scale gain_taylor m posLabel hlab
  have : Nonempty (Fin (localOuterLength cfg.scale)) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hOut1⟩⟩
  have : Nonempty (Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hIn1⟩⟩
  have herrBridge := power_intervalSum_sub_windowSubstitutionMean_le cfg sub hYpos A badRow badRoot
    weight hweightNn G hGnorm floorBad hfloorBds shift rfl
    (fun idx => rfl) (weightG r_wt B) (badRowConst := 1) (matchConst := 2) (by norm_num)
    hweightHi hbadRowCard hweightMeanLe hG_trans hE_trans
    (fun idx x t _ => hmatch idx x t)
  have hG9 : (9 : ℝ) ≤ 9 * (weightG r_wt B : ℝ) := by
    have hGpos : 0 < weightG r_wt B := (weight_parameters_pos hrWt1 hBge).2.1
    have : (1 : ℝ) ≤ (weightG r_wt B : ℝ) := by exact_mod_cast hGpos
    linarith
  have hE9' : 1 * N ^ (-(9 * (weightG r_wt B : ℝ))) ≤ Y ^ (-errExp * rhoUpper) := by
    linarith [(Real.rpow_le_rpow_of_exponent_le hN1 (by linarith) :
      N ^ (-(9 * (weightG r_wt B : ℝ))) ≤ N ^ (-(9 : ℝ))).trans hE9Z]
  have hRoot' : 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y ≤ 2 * Y ^ (-errExp * rhoUpper) := by
    have hdiv : ((Finset.range L ∩ badRoot).card : ℝ) / Y ≤ (badRoot.card : ℝ) / Y :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hYpos.le
    calc 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y
        = 2 * (((Finset.range L ∩ badRoot).card : ℝ) / Y) := by ring
      _ ≤ 2 * Y ^ (-errExp * rhoUpper) := mul_le_mul_of_nonneg_left (hdiv.trans hbadRootCard) (by norm_num)
  have hFloor' : 2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ))) ≤
      2 * C_floor * Y ^ (-errExp * rhoUpper) := by
    have := mul_le_mul_of_nonneg_left
      (hfloorSum.trans (mul_le_mul_of_nonneg_left hEFZ hCfloorNn)) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  refine ⟨cfg, sub, herrBridge.trans ?_⟩
  rw [hCpieceDef]
  linarith [hE1Z, hE9', hRoot', hFloor']

/-! ### Type-I preparation theorem for nonintegral powers -/

/-- Auxiliary lemma assembling the final `WindowTranslation` across all `s`
Type-I pieces for nonintegral-power inputs. -/
private theorem powerTypeI_assemble_translation
    {q s : ℕ} (hq : 2 ≤ q)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ) (twistDegree : ℕ)
    (templatesI : Fin s → WindowTemplate q (.power scale c hscale hc hnonint)
      (Finset.univ.image position) twistDegree)
    (params : WindowTransferParameters)
    {X Y errExp rhoUpper C_piece : ℝ}
    (interval : Arithmetic.SummationInterval X) (m A_nat L : ℕ) (A : ℤ) (twist : ℝ[X])
    (hYeq : Y = X / (m : ℝ)) (hAdef : A = (A_nat : ℤ))
    (hmPos : 0 < (m : ℝ)) (hYpos : 0 < Y)
    (hcapLe : s ≤ params.configurationCap)
    (hsumConst : (s : ℝ) * C_piece ≤ params.constant)
    (hYerrToX : Y ^ (-errExp * rhoUpper) ≤ X ^ (-params.errorPower))
    (hcanonical :
      Arithmetic.typeISum
        (windowTwistedSequence X (fun _ n =>
          Automata.automaticComparisonSequence frames hq
            (.power scale c hscale hc hnonint) position output n) twist)
        interval m =
      ∑ n ∈ Finset.Ico A_nat (A_nat + L),
        windowTwistedSequence X (fun _ k =>
          Automata.automaticComparisonSequence frames hq
            (.power scale c hscale hc hnonint) position output k) twist (m * n) ∧
      ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (cfgSel : ∀ sel : Fin s, WindowConfiguration (templatesI sel) X params.scalePower 1 m m twist)
    (subSel : ∀ sel : Fin s, WindowSubstitution (cfgSel sel) (Automata.comparisonCellFamily frames hq)
      params.termCap params.constant params.retainedPower params.constant)
    (herrSel : ∀ sel : Fin s,
      ‖(Y : ℂ)⁻¹ * intervalSum A L
          (typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output sel m twist) -
        windowSubstitutionMean (subSel sel)‖ ≤
        C_piece * Y ^ (-errExp * rhoUpper)) :
    Nonempty (WindowTranslation templatesI (Automata.comparisonCellFamily frames hq)
      params X 1 m m twist
      (((m : ℂ) / X) * Arithmetic.typeISum
        (windowTwistedSequence X (fun _ n =>
          Automata.automaticComparisonSequence frames hq
            (.power scale c hscale hc hnonint) position output n) twist)
        interval m)) := by
  refine ⟨{
    pieceCount := s
    pieceCount_le := hcapLe
    templateIndex := id
    configuration := cfgSel
    substitution := subSel
    translation_error := ?_ }⟩
  have htypeI_sum :
      ((m : ℂ) / X) * Arithmetic.typeISum
        (windowTwistedSequence X (fun _ n =>
          Automata.automaticComparisonSequence frames hq
            (.power scale c hscale hc hnonint) position output n) twist)
        interval m =
      ∑ piece : Fin s,
        (Y : ℂ)⁻¹ * intervalSum A L
          (typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output piece m twist) := by
    rw [hcanonical.1, ← Finset.mul_sum]
    dsimp only [intervalSum]
    have hpieces :
        (∑ piece : Fin s,
          ∑ k ∈ Finset.range L,
            typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output piece m twist
              (A + (k : ℤ))) =
        ∑ k ∈ Finset.range L,
          windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output n)
            twist (m * (A_nat + k)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      have hkIco : A_nat + k ∈ Finset.Ico A_nat (A_nat + L) :=
        Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by linarith [Finset.mem_range.mp hk]⟩
      have hkBounds := hcanonical.2 (A_nat + k) hkIco
      rw [hYeq] at hkBounds
      have hXlo : X ≤ ((m * (A_nat + k) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        calc X = (m : ℝ) * (X / (m : ℝ)) := (mul_div_cancel₀ X hmPos.ne').symm
          _ ≤ (m : ℝ) * ((A_nat + k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hkBounds.1 hmPos.le
      have hXhi : ((m * (A_nat + k) : ℕ) : ℝ) < 2 * X := by
        rw [Nat.cast_mul]
        calc (m : ℝ) * ((A_nat + k : ℕ) : ℝ) < (m : ℝ) * (2 * (X / (m : ℝ))) :=
              mul_lt_mul_of_pos_left hkBounds.2 hmPos
          _ = 2 * X := by field_simp [hmPos.ne']
      have hsumPiece := sum_typeIComparisonPiece_eq frames hq (.power scale c hscale hc hnonint)
        position output X m twist (A_nat + k) hXlo hXhi
      have hAk : A + (k : ℤ) = ((A_nat + k : ℕ) : ℤ) := by rw [hAdef]; push_cast; rfl
      rw [hAk]
      exact hsumPiece
    have hico_eq :
        (∑ n ∈ Finset.Ico A_nat (A_nat + L),
          windowTwistedSequence X (fun _ k =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output k)
            twist (m * n)) =
        ∑ k ∈ Finset.range L,
          windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output n)
            twist (m * (A_nat + k)) := by
      rw [show Finset.Ico A_nat (A_nat + L) = Finset.Ico (0 + A_nat) (L + A_nat) by
            rw [zero_add, Nat.add_comm],
        ← Finset.sum_Ico_add, Nat.Ico_zero_eq_range]
    rw [hico_eq, ← hpieces]
    have hscalar : ((m : ℂ) / X) = (Y : ℂ)⁻¹ := by
      rw [hYeq]; push_cast; rw [inv_div]
    rw [hscalar]
  rw [htypeI_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ piece : Fin s,
          ((Y : ℂ)⁻¹ * intervalSum A L
              (typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output piece m twist) -
            windowSubstitutionMean (subSel piece))‖
      ≤ ∑ piece : Fin s,
          ‖(Y : ℂ)⁻¹ * intervalSum A L
              (typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output piece m twist) -
            windowSubstitutionMean (subSel piece)‖ := norm_sum_le _ _
    _ ≤ ∑ _piece : Fin s, C_piece * Y ^ (-errExp * rhoUpper) :=
        Finset.sum_le_sum (fun piece _ => herrSel piece)
    _ = ((s : ℝ) * C_piece) * Y ^ (-errExp * rhoUpper) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ params.constant * Real.rpow X (-params.errorPower) :=
        mul_le_mul hsumConst hYerrToX (Real.rpow_nonneg hYpos.le _)
          (zero_le_one.trans params.constant_ge_one)

/-- Opaque-parameter assembly of `exists_powerComparison_typeI_preparation`, keeping
all numeric parameters abstract so `whnf` never unfolds `cap`, `zeta`, `weightF`, or `weightG`. -/
private theorem powerTypeI_preparation_of_params
    {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree)
    (s_deg r_an r_wt B : ℕ)
    (v tau zeta b rhoUpper gain_taylor epsilon_in eta tau_arc windowLen cap : ℝ)
    (hs1 : 1 ≤ s_deg) (hs2LeR : s_deg + 2 ≤ r_an)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B) (hrAnWt : r_an ≤ r_wt)
    (hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg)) ≤ B)
    (hvPos : 0 < v) (htauPos : 0 < tau) (htau100 : tau ≤ 1 / (100 * (r_wt : ℝ)))
    (htauKappa : tau ≤ largeDerivativeKappa r_an / 200)
    (htauV : tau ≤ v / (12 * ((r_an + 1 : ℕ) : ℝ)))
    (htauSixth : tau ≤ 1 / 6)
    (hFPos : (0 : ℝ) < (weightF r_wt B : ℝ))
    (hzetaPos : 0 < zeta) (hzetaV100 : zeta ≤ v / 100) (hzetaTau100 : zeta ≤ tau / 100)
    (hzetaMov : 3 * ((r_an + 1 : ℕ) : ℝ) * tau + ((10 * r_an + 3 : ℕ) : ℝ) * zeta < v)
    (hzetaWT : zeta ≤ tau / (1000 * (B : ℝ) * (weightF r_wt B : ℝ)))
    (hzetaRow : zeta * ((s_deg : ℝ) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) <
      tau / (4 * (r_an : ℝ)))
    (hzetaMod : zeta * ((11 * (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 1 hs1 (Or.inl rfl)).baseCount + 1 : ℕ) : ℝ) ≤ v / 2)
    (hzetaFreq : zeta * (weightF r_wt B : ℝ) ≤ v / 2)
    (hbPos : 0 < b) (hbSmall : b ≤ 1 / 100) (h1m2bPos : 0 < 1 - 2 * b)
    (hbDegBudget : 2 * b * (s_deg : ℝ) / (1 - 2 * b) ≤ zeta / 1000)
    (hrhoUpperDef : rhoUpper = (1 - 2 * b)⁻¹) (hrhoUpperGe1 : 1 ≤ rhoUpper)
    (hbRange : ∀ rho : ℝ, 1 ≤ rho → rho ≤ rhoUpper →
      (s_deg : ℝ) + v ≤ c * rho ∧ c * rho ≤ (s_deg : ℝ) + 1 - v)
    (hcRhoUpperLtR : c * rhoUpper < (r_an : ℝ) - 1)
    (hfloorC : ⌊c⌋₊ = s_deg)
    (hgainTaylorPos : 0 < gain_taylor) (hgainTaylorV4 : gain_taylor ≤ v / 4)
    (hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200)
    (hepsInPos : 0 < epsilon_in) (hepsInLt1 : epsilon_in < 1)
    (hepsInRho : epsilon_in * rhoUpper ≤ 3 * tau)
    (hepsInCeil : c - ((⌊c⌋₊ + 1 : ℕ) : ℝ) + epsilon_in * ((⌊c⌋₊ + 1 : ℕ) : ℝ) + gain_taylor < 0)
    (hArcRho : (c - 1 + epsilon_in) * rhoUpper < (r_an : ℝ) - 1)
    (hetaPos : 0 < eta) (hetaLt : eta < c - 1) (hetaLe : eta ≤ (c - 1) / 2)
    (htauArcPos : 0 < tau_arc)
    (htauArcUpper : tau_arc ≤ min gain_taylor (min (largeDerivativeKappa r_an)
      (min (1 / 16 : ℝ) ((c - 1 - eta) / 16))))
    (hwin11 : 11 < windowLen) (hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen)
    (hcapPos : 0 < cap) (hcapD : cap ≤ 1 / (1000000 * 120 : ℝ))
    (hcapEta : zeta * ((120 : ℝ) * cap) ≤ eta)
    (hcapArc : 3 * zeta * cap ≤ min gain_taylor tau_arc / 2) :
    ∃ (templatesI : Fin s → WindowTemplate q (.power scale c hscale hc hnonint)
          (Finset.univ.image position) twistDegree)
      (cutoffPower scalePower errorPower retainedPower constant : ℝ) (termCap : ℕ),
      0 < cutoffPower ∧ cutoffPower ≤ 1 / 100 ∧
      0 < scalePower ∧ 0 < errorPower ∧ 0 < retainedPower ∧ 1 ≤ constant ∧
      ∀ (params : WindowTransferParameters),
        params.cutoffPower = cutoffPower →
        params.scalePower ≤ scalePower →
        params.errorPower ≤ errorPower →
        params.retainedPower ≤ retainedPower →
        termCap ≤ params.termCap →
        constant ≤ params.constant →
        s ≤ params.configurationCap →
        ∀ᶠ X : ℝ in atTop, ∀ (twist : ℝ[X]), twist.natDegree ≤ twistDegree →
          ∀ (interval : Arithmetic.SummationInterval X) (m : ℕ), 1 ≤ m →
            (m : ℝ) ≤ (X ^ params.cutoffPower) ^ (2 : ℕ) →
            Nonempty (WindowTranslation templatesI (Automata.comparisonCellFamily frames hq)
              params X 1 m m twist
              (((m : ℂ) / X) * Arithmetic.typeISum
                (windowTwistedSequence X (fun _ n =>
                  Automata.automaticComparisonSequence frames hq
                    (.power scale c hscale hc hnonint) position output n) twist)
                interval m)) := by
  let data := comparisonGlobalData q hq s hs twistDegree htwist
  let shape : LocalShape := globalLocalShape data s_deg 1 hs1 (Or.inl rfl)
  let star : Fin shape.baseCount := ⟨0, by change 0 < 1; omega⟩
  have hr2 : 2 ≤ r_an := by omega
  let fixed (sel : Fin s) : LocalFixed shape :=
    powerLocalFixedCapped shape star sel windowLen cap hwin11 hcapPos
  let epsilon_loc (sel : Fin s) : ℝ := localEpsilon (fixed sel)
  have hepsLocPos (sel : Fin s) : 0 < epsilon_loc sel := localEpsilon_pos (fixed sel)
  have hepsLocCap (sel : Fin s) : epsilon_loc sel ≤ cap :=
    powerLocalFixedCapped_localEpsilon_le shape star sel windowLen cap hwin11 hcapPos
  have hepsLoc1M (sel : Fin s) : epsilon_loc sel ≤ 1 / 1000000 :=
    (hepsLocCap sel).trans (hcapD.trans (by norm_num))
  have hepsLocEta (sel : Fin s) : zeta * ((120 : ℝ) * epsilon_loc sel) ≤ eta := by
    nlinarith only [hzetaPos, hepsLocCap sel, hcapEta]
  let templatesI (sel : Fin s) :
      WindowTemplate q (.power scale c hscale hc hnonint) (Finset.univ.image position) twistDegree :=
    powerTypeITemplate hq hs hscale hc hnonint position hinj twistDegree htwist s_deg hs1 (fixed sel)
  -- Uniform automatic substitution witnesses for all `s` pieces
  have hsubAll : ∀ sel : Fin s, ∃ (saving subC : ℝ) (tCap : ℕ), 0 < saving ∧ 0 < subC ∧
      ∀ᶠ N : ℝ in atTop, ∀ (X scalePower : ℝ) (groups first second : ℕ) (twist : ℝ[X])
        (configuration : WindowConfiguration (templatesI sel) X scalePower groups first second twist),
        configuration.scale = N → Automata.originalAutomaticFloorBounds configuration →
        ∃ substitution : WindowSubstitution configuration (Automata.comparisonCellFamily frames hq)
            tCap subC saving subC,
          substitution.translated = fun index x t =>
            Automata.automaticLocalProduct frames hq
              (uniformOutputMap output) (uniformOutputTest output)
              (fun label => label.2.2) (fun label => comparisonRowKindAt sel label.2.2)
              (fun _ => 0) (configuration.data.datum index) x.val t.val :=
    fun sel => Automata.exists_eventual_automaticWindowSubstitution frames hq
      (uniformOutputMap output) (uniformOutputTest output)
      (norm_uniformOutputTest_le_one output houtput)
      (uniformOutputMap_zero_invariant hq output hzero)
      (templatesI sel)
      (fun label => label.2.2)
      (fun label => comparisonRowKindAt sel label.2.2)
      (fun _ => 0)
      (by
        change comparisonRowKindAt sel (fixed sel).reference.2.2 = .balanced
        exact comparisonRowKindAt_self sel)
  choose savingSel subCSel tCapSel hsavingSel hsubCSel hEvSubSel using hsubAll
  have hneS : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  let retainedPower : ℝ := Finset.univ.inf' hneS savingSel
  let subConst : ℝ := Finset.univ.sup' hneS subCSel
  let termCap : ℕ := Finset.univ.sup' hneS tCapSel
  have hretPos : 0 < retainedPower :=
    (Finset.lt_inf'_iff hneS).mpr (fun sel _ => hsavingSel sel)
  let epsilon : ℝ := min epsilon_in (2 * zeta / rhoUpper)
  have hepsPos : 0 < epsilon := by dsimp only [epsilon]; positivity
  have hepsLe1 : epsilon ≤ 1 := (min_le_left _ _).trans hepsInLt1.le
  have hepsPosN2 : epsilon * rhoUpper ≤ 2 * zeta := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  let rootExp (sel : Fin s) : ℝ := if s_deg = 1 then 15 * zeta * epsilon_loc sel else zeta / 4
  have hrootExpPos (sel : Fin s) : 0 < rootExp sel := by
    have h1 := hepsLocPos sel; dsimp only [rootExp]; split_ifs <;> positivity
  have hrootExpLeZeta (sel : Fin s) : rootExp sel ≤ zeta / 4 := by
    dsimp only [rootExp]; split_ifs
    · nlinarith only [hzetaPos, hepsLoc1M sel]
    · exact le_rfl
  let rootExpMin : ℝ := Finset.univ.inf' hneS rootExp
  have hrootExpMinPos : 0 < rootExpMin :=
    (Finset.lt_inf'_iff hneS).mpr (fun sel _ => hrootExpPos sel)
  have hrootExpMinLe (sel : Fin s) : rootExpMin ≤ rootExp sel :=
    Finset.inf'_le rootExp (Finset.mem_univ sel)
  have hrootExpMinLeZeta : rootExpMin ≤ zeta / 4 :=
    (hrootExpMinLe ⟨0, hs⟩).trans (hrootExpLeZeta ⟨0, hs⟩)
  let scalePower : ℝ := (1 - 2 * b) * zeta
  have hscalePowerPos : 0 < scalePower := mul_pos h1m2bPos hzetaPos
  let errExp : ℝ := min (zeta / rhoUpper) (min (rootExpMin / rhoUpper) (gain_taylor / (4 * (r_an : ℝ) * rhoUpper)))
  have herrExpPos : 0 < errExp := by dsimp only [errExp]; positivity
  let C_floor : ℝ := (Fintype.card (LocalLabel shape) : ℝ) * originalShiftedPowerCountConstant c r_an
  have hCfloorNn : 0 ≤ C_floor :=
    mul_nonneg (Nat.cast_nonneg _) (originalShiftedPowerCountConstant_pos c r_an).le
  let C_piece : ℝ := 6 + 2 * C_floor
  let constant : ℝ := max 1 (max subConst ((s : ℝ) * C_piece))
  refine ⟨templatesI, b, scalePower, errExp, retainedPower, constant, termCap,
    hbPos, hbSmall, hscalePowerPos, herrExpPos, hretPos, le_max_left _ _, ?_⟩
  -- Gather all eventual-in-`Y` hypotheses across all `s` pieces
  have htend : Tendsto (fun Y : ℝ => Y ^ zeta) atTop atTop := tendsto_rpow_atTop hzetaPos
  have hEvGridAll (sel : Fin s) := htend.eventually
    (eventually_exists_power_grid_and_slopes_capped (fixed sel) (hepsLocPos sel)
      (fun a ha => False.elim (ha (Fin.ext (by
        have haLt : a.val < 1 := a.isLt
        change a.val = 0
        omega))))
      (fun _ h1 h2 => powerLocalFixedCapped_mem_retained h1 h2)
      (powerLocalFixedCapped_target_budget rfl star sel hwin11 hcapPos hcapD))
  have hEvModAll (sel : Fin s) := htend.eventually
    (eventually_originalPowerModulus_bounds_capped (fixed sel) (hepsLocPos sel) (hepsLoc1M sel)
      (powerLocalFixedCapped_heightScale_le_ten shape star sel windowLen cap hwin11 hcapPos)
      (targetExp := 120 * epsilon_loc sel)
      (by
        rw [powerTargetHeight_one_base rfl (fixed sel).reference.2.1]
        push_cast; exact le_rfl))
  have hEvAffAll (sel : Fin s) := htend.eventually
    (pti_eventually_localAffineForm (fixed sel) (c := c) (scale := scale) (hepsLocPos sel) (hepsLoc1M sel))
  have hEvRootAll (sel : Fin s) :=
    eventually_powerRootTests_bad_count_capped rfl star sel windowLen cap hwin11 hcapPos hcapD
      (targetExp := 120 * epsilon_loc sel)
      hc hcNonint hscale hvPos hzetaPos hzetaV100 (mul_pos (by norm_num) (hepsLocPos sel)) rfl
      ((hepsLocEta sel).trans hetaLe)
  have hEvSubAllN (sel : Fin s) := htend.eventually (hEvSubSel sel)
  have hEvRow := eventually_typeIPowerRows_nonresonance (c := c) (scale := scale) (v := v)
    hcNonint hscale.ne' hvPos s_deg r_an hs1 (by omega)
  have hEvFreq := eventually_original_frequency_box_budget s_deg
    (finitePowerCountConstant_pos c s_deg r_an).le hFPos.le hzetaPos.le hzetaRow
  have hEvWeight := eventually_paper_weight_means
    (ι := OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg))
    (κ := OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s_deg))
    hrWt1 hBge hCardCoord htauPos hzetaPos hzetaWT
  have hEvTrans := eventually_common_weight_translation
    (ι := OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg))
    (κ := OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s_deg))
    (ν := Unit) hrWt1 hBge hCardCoord htauPos htau100 hzetaPos hzetaWT
    (badConstant := 1) (moveConstant := 1) (by norm_num) (by norm_num)
  have hEvMove := eventually_originalPowerRow_coordinate_movement
    (Group := Fin 1) (d := 0) (r := r_an) (fun _ : Fin 1 => s_deg)
    (fun _ => by omega) (by omega) hc hscale hvPos htauPos hzetaPos hzetaMov
  have hEvTaylor := eventually_powerTypeI_original_error c scale s_deg (gap := v) (gain := gain_taylor)
    hepsInPos.le htauPos.le (by linarith) hepsInRho
    (by
      have h1 : 3 * tau * ((s_deg + 1 : ℕ) : ℝ) ≤ 3 * ((r_an + 1 : ℕ) : ℝ) * tau := by
        have : ((s_deg + 1 : ℕ) : ℝ) ≤ ((r_an + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s_deg + 1 ≤ r_an + 1)
        nlinarith only [this, htauPos]
      have h2 : 12 * (((r_an + 1 : ℕ) : ℝ) * tau) ≤ v := by
        have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * ((r_an + 1 : ℕ) : ℝ))).mp htauV
        linarith [show 12 * (((r_an + 1 : ℕ) : ℝ) * tau) = tau * (12 * ((r_an + 1 : ℕ) : ℝ)) by ring]
      have h3 : 3 * ((r_an + 1 : ℕ) : ℝ) * tau ≤ v / 4 := by
        linarith [show 3 * ((r_an + 1 : ℕ) : ℝ) * tau = 3 * (((r_an + 1 : ℕ) : ℝ) * tau) by ring]
      linarith [hvPos, hgainTaylorV4])
  have hEvNear := eventually_original_shifted_power_near_integer_count
    hc hcNonint hscale hepsInLt1 hgainTaylorPos r_an hr2 (by rw [hfloorC]; omega) hcRhoUpperLtR hepsInCeil
  have hEvArc := eventually_originalRetainedPower_arc_count
    hc hcNonint hscale hepsInPos.le hepsInLt1 hetaLt hgainTaylorPos r_an hr2 (by rw [hfloorC]; omega)
    hArcRho hepsInCeil htauArcPos htauArcUpper
  have hEvMisc := powerTypeI_eventual_Y_misc (scale := scale) (c := c) (rhoUpper := rhoUpper)
    (tau := tau) (zeta := zeta) (gain_taylor := gain_taylor) (tau_arc := tau_arc)
    (epsilon_loc_max := cap) (errExp := errExp) (rootExp := rootExpMin) (windowLen := windowLen)
    (r_an := r_an)
    hscale hc (zero_lt_one.trans_le hrhoUpperGe1) (by omega) htauPos htauSixth hzetaPos hzetaTau100 hcapArc
    hgainTaylorPos htauArcPos hwinZeta (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    hrootExpMinLeZeta
  have hEvY :=
    (eventually_all.mpr hEvGridAll).and
      ((eventually_all.mpr hEvModAll).and
        ((eventually_all.mpr hEvAffAll).and
          ((eventually_all.mpr hEvRootAll).and
            ((eventually_all.mpr hEvSubAllN).and
              (hEvRow.and (hEvFreq.and (hEvWeight.and (hEvTrans.and (hEvMove.and (hEvTaylor.and
                (hEvNear.and (hEvArc.and hEvMisc))))))))))))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hEvY
  -- Instantiate for any compatible `WindowTransferParameters`
  intro params hcutoffEq hscaleLe herrorLe hretLe htermLe hconstLe hcapLe
  have hposAll : ∀ j : Fin s, ∀ᶠ X : ℝ in atTop, (position j : ℝ) ≤ X ^ epsilon :=
    fun j => (tendsto_rpow_atTop hepsPos).eventually (eventually_ge_atTop (position j : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop h1m2bPos).eventually (eventually_ge_atTop (max Y₀ 2)),
    eventually_all.mpr hposAll] with X hX1 hXlarge hposCap
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  intro twist htwistDeg interval m hm hmUpper
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmPower : (m : ℝ) ≤ X ^ (2 * b) := by
    have hpow : (X ^ b) ^ (2 : ℕ) = X ^ (2 * b) := by
      rw [Parameters.rpow_nat_power hXpos.le]; congr 1; push_cast; ring
    exact hmUpper.trans_eq (by rw [hcutoffEq]; exact hpow)
  let Y : ℝ := X / (m : ℝ)
  have hYlo : X ^ (1 - 2 * b) ≤ Y := by
    rw [le_div_iff₀ hmPos]
    calc X ^ (1 - 2 * b) * (m : ℝ)
        ≤ X ^ (1 - 2 * b) * X ^ (2 * b) :=
          mul_le_mul_of_nonneg_left hmPower (Real.rpow_nonneg hXpos.le _)
      _ = X ^ (1 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
      _ = X := Real.rpow_one X
  have hY_Y0 : Y₀ ≤ Y := ((le_max_left Y₀ 2).trans hXlarge).trans hYlo
  have hYge2 : 2 ≤ Y := ((le_max_right Y₀ 2).trans hXlarge).trans hYlo
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  let N : ℝ := Y ^ zeta
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hzetaPos.le
  have hN_scale : X ^ params.scalePower ≤ N := by
    calc X ^ params.scalePower
        ≤ X ^ scalePower := Real.rpow_le_rpow_of_exponent_le hX1 hscaleLe
      _ = (X ^ (1 - 2 * b)) ^ zeta := by dsimp only [scalePower]; rw [Real.rpow_mul hXpos.le]
      _ ≤ Y ^ zeta := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hYlo hzetaPos.le
  let innerInt := typeIProductInterval interval m hm
  let A_nat : ℕ := naturalIntervalStart innerInt.indices
  let L : ℕ := innerInt.indices.card
  let A : ℤ := (A_nat : ℤ)
  have hcanonical := typeISum_eq_canonical_Ico
    (windowTwistedSequence X (fun _ n =>
      Automata.automaticComparisonSequence frames hq
        (.power scale c hscale hc hnonint) position output n) twist)
    interval m hm
  -- Empty inner interval needs zero pieces
  by_cases hL0 : L = 0
  · refine ⟨{
      pieceCount := 0
      pieceCount_le := Nat.zero_le _
      templateIndex := Fin.elim0
      configuration := fun piece => Fin.elim0 piece
      substitution := fun piece => Fin.elim0 piece
      translation_error := ?_ }⟩
    have hzeroI : Arithmetic.typeISum
        (windowTwistedSequence X (fun _ n =>
          Automata.automaticComparisonSequence frames hq
            (.power scale c hscale hc hnonint) position output n) twist)
        interval m = 0 := by
      rw [hcanonical.1, show Finset.Ico A_nat (A_nat + L) = ∅ by simp [hL0], Finset.sum_empty]
    simp only [hzeroI, mul_zero, Fin.sum_univ_zero, sub_zero, norm_zero]
    exact mul_nonneg (zero_le_one.trans params.constant_ge_one) (Real.rpow_nonneg hXpos.le _)
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  have hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y :=
    fun n hn => hcanonical.2 n hn
  obtain ⟨hGridAll, hModAll, hAffAll, hRootAll, hSubAllN,
    hRowY, hFreqY, hWtY, hTransY, hMoveY, hTayY, hNearY, hArcY, hMiscY⟩ := hY₀ Y hY_Y0
  obtain ⟨h4Z, h2tauZ, hsumTauZ, h3tauLeZ, h2zeta1Z, hscZ, htayHalf, hlow1, hwinRoom,
    harcCapZ, hE1Z, hE9Z, hER1Z, hEFZ⟩ := hMiscY
  have hNge2 : 2 ≤ N := by linarith [h4Z]
  have hYerrToX : Y ^ (-errExp * rhoUpper) ≤ X ^ (-params.errorPower) := by
    let rho := Real.log X / Real.log Y
    have hlogYpos : 0 < Real.log Y := Real.log_pos (by linarith)
    have hXeqRho : X = Y ^ rho := by
      rw [Real.rpow_def_of_pos hYpos, show Real.log Y * rho = Real.log X by
        dsimp only [rho]; field_simp [hlogYpos.ne']]
      exact (Real.exp_log hXpos).symm
    have hrhoLe : rho ≤ rhoUpper := by
      dsimp only [rho]; rw [div_le_iff₀ hlogYpos]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hYlo
      rw [Real.log_rpow hXpos] at hlog
      have h1 := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1m2bPos.le)
      rw [← mul_assoc, inv_mul_cancel₀ h1m2bPos.ne', one_mul] at h1
      rw [hrhoUpperDef]
      exact h1
    have h1 : Y ^ (-errExp * rhoUpper) ≤ X ^ (-errExp) := by
      rw [hXeqRho, ← Real.rpow_mul hYpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith only [herrExpPos, hrhoLe])
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  -- Build configuration, substitution, and error bound for each selected position `sel : Fin s`
  have hpiece (sel : Fin s) :
      ∃ (cfg : WindowConfiguration (templatesI sel) X params.scalePower 1 m m twist)
        (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
          params.termCap params.constant params.retainedPower params.constant),
        ‖(Y : ℂ)⁻¹ * intervalSum A L
            (typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output sel m twist) -
          windowSubstitutionMean sub‖ ≤
          C_piece * Y ^ (-errExp * rhoUpper) :=
    powerTypeI_single_piece hq hs frames hscale hc hnonint hcNonint position hinj output houtput
      twistDegree htwist hs1 (by omega : s_deg ≤ r_an) hrWt1 hBge hrAnWt hrWt1
      hCardCoord (fixed sel) rfl rfl rfl sel
      hvPos htauPos hzetaPos hzetaTau100 hzetaMod hzetaFreq
      hbPos h1m2bPos hrhoUpperDef hbDegBudget hbRange htauKappa hgainTaylorPos hgainTaylorKappa
      hetaPos (hepsLocEta sel) hepsPos hepsLe1 (min_le_left _ _) hepsPosN2 rfl
      (((min_le_right _ _).trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_right (hrootExpMinLe sel) (by linarith)))
      rfl hCfloorNn rfl params (hsubCSel sel)
      ((Finset.le_sup' tCapSel (Finset.mem_univ sel)).trans htermLe)
      ((Finset.le_sup' subCSel (Finset.mem_univ sel)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hconstLe)))
      (hretLe.trans (Finset.inf'_le savingSel (Finset.mem_univ sel)))
      rfl rfl rfl hX1 hm hmPower hYge2 hNge2 hN_scale htwistDeg hLpos hInRange hposCap
      (hGridAll sel) (hModAll sel) (hAffAll sel) (hRootAll sel) (hSubAllN sel)
      hRowY hFreqY hWtY hTransY hMoveY hTayY hNearY hArcY
      h4Z h2tauZ hsumTauZ h3tauLeZ h2zeta1Z hscZ htayHalf hlow1 hwinRoom
      (harcCapZ.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith only [hzetaPos, hepsLocCap sel]))
        (by norm_num)))
      hE1Z hE9Z hER1Z hEFZ
  choose cfgSel subSel herrSel using hpiece
  exact powerTypeI_assemble_translation hq frames hscale hc hnonint position output twistDegree
    templatesI params interval m A_nat L A twist rfl rfl hmPos hYpos hcapLe
    ((le_max_right subConst _).trans ((le_max_right 1 _).trans hconstLe))
    hYerrToX hcanonical cfgSel subSel herrSel

/-- Paper: `b:aut-comparison`, `b:sp-powerscales`, `b:sp-root`, `b:sp-I`, `b:sp-pbox`,
`window:substitution`. Constructs the unconditional Type-I `WindowTemplate` family and eventual
`WindowTranslation` across all `s` telescoping pieces for any nonintegral real power input
`x ↦ scale * x ^ c` (`0 < scale`, `1 < c`, `c ∉ ℤ`), base `q ≥ 2`, finite family of `ResetFrame`
automata at injective integer shifts `position`, bounded zero-invariant outputs, and twist degree
`1 ≤ twistDegree`. -/
theorem exists_powerComparison_typeI_preparation
    {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) :
    ∃ (templatesI : Fin s → WindowTemplate q (.power scale c hscale hc hnonint)
          (Finset.univ.image position) twistDegree)
      (cutoffPower scalePower errorPower retainedPower constant : ℝ) (termCap : ℕ),
      0 < cutoffPower ∧ cutoffPower ≤ 1 / 100 ∧
      0 < scalePower ∧ 0 < errorPower ∧ 0 < retainedPower ∧ 1 ≤ constant ∧
      ∀ (params : WindowTransferParameters),
        params.cutoffPower = cutoffPower →
        params.scalePower ≤ scalePower →
        params.errorPower ≤ errorPower →
        params.retainedPower ≤ retainedPower →
        termCap ≤ params.termCap →
        constant ≤ params.constant →
        s ≤ params.configurationCap →
        ∀ᶠ X : ℝ in atTop, ∀ (twist : ℝ[X]), twist.natDegree ≤ twistDegree →
          ∀ (interval : Arithmetic.SummationInterval X) (m : ℕ), 1 ≤ m →
            (m : ℝ) ≤ (X ^ params.cutoffPower) ^ (2 : ℕ) →
            Nonempty (WindowTranslation templatesI (Automata.comparisonCellFamily frames hq)
              params X 1 m m twist
              (((m : ℂ) / X) * Arithmetic.typeISum
                (windowTwistedSequence X (fun _ n =>
                  Automata.automaticComparisonSequence frames hq
                    (.power scale c hscale hc hnonint) position output n) twist)
                interval m)) := by
  have hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, hz⟩; exact hnonint z hz.symm
  let data := comparisonGlobalData q hq s hs twistDegree htwist
  let s_deg : ℕ := typeIPowerDegree c
  obtain ⟨hs1, hsLtC, hcLtS1⟩ := typeIPowerDegree_bounds hc hcNonint
  let r_an : ℕ := s_deg + 2
  let r_wt : ℕ := max r_an data.bases.count
  let B : ℕ := max (r_wt + 10) (s_deg ^ 2)
  have hrWt1 : 1 ≤ r_wt := le_trans (by omega : 1 ≤ r_an) (le_max_left _ _)
  have hBge : r_wt + 10 ≤ B := le_max_left _ _
  have hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s_deg)) ≤ B := by
    have h1 := originalPowerRowCoordinate_card_le (Fin 1) (d := 0) (s := s_deg) (fun _ => s_deg) (fun _ => by simp)
    simp only [Fintype.card_fin, one_mul, Nat.zero_add] at h1
    exact h1.trans (le_max_right _ _)
  let v : ℝ := typeIPowerScaleGap c
  have hvPos : 0 < v := typeIPowerScaleGap_pos hc hcNonint
  have hkappaPos : 0 < largeDerivativeKappa r_an := by unfold largeDerivativeKappa; positivity
  let tau : ℝ := min (1 / (100 * (r_wt : ℝ)))
    (min (largeDerivativeKappa r_an / 200) (min (v / (12 * ((r_an + 1 : ℕ) : ℝ))) (1 / 6)))
  have htauPos : 0 < tau := by dsimp only [tau]; positivity
  have htau100 : tau ≤ 1 / (100 * (r_wt : ℝ)) := min_le_left _ _
  have htauKappa : tau ≤ largeDerivativeKappa r_an / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have htauV : tau ≤ v / (12 * ((r_an + 1 : ℕ) : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htauSixth : tau ≤ 1 / 6 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hFPos : (0 : ℝ) < (weightF r_wt B : ℝ) := by
    exact_mod_cast (weight_parameters_pos hrWt1 hBge).2.2.2.1
  let denom_zeta : ℝ :=
    max 100 (max (2 * ((10 * r_an + 3 : ℕ) : ℝ)) (max (1000 * (B : ℝ) * (weightF r_wt B : ℝ))
      (max (8 * (r_an : ℝ) * ((s_deg : ℝ) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)))
        (max (2 * ((11 * data.bases.count + 1 : ℕ) : ℝ)) (max (2 * (weightF r_wt B : ℝ)) 6)))))
  have hdenomGe100 : 100 ≤ denom_zeta := le_max_left _ _
  have hdenomPos : 0 < denom_zeta := by linarith
  let zeta : ℝ := min (min v tau) ((c - 1) / 2) / denom_zeta
  have hzetaPos : 0 < zeta := div_pos (lt_min (lt_min hvPos htauPos) (by linarith)) hdenomPos
  have hzetaLeV : zeta * denom_zeta ≤ v := by
    dsimp only [zeta]; rw [div_mul_cancel₀ _ hdenomPos.ne']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hzetaLeTau : zeta * denom_zeta ≤ tau := by
    dsimp only [zeta]; rw [div_mul_cancel₀ _ hdenomPos.ne']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hzetaV100 : zeta ≤ v / 100 := by nlinarith only [hzetaPos, hdenomGe100, hzetaLeV]
  have hzetaTau100 : zeta ≤ tau / 100 := by nlinarith only [hzetaPos, hdenomGe100, hzetaLeTau]
  have hzetaMov : 3 * ((r_an + 1 : ℕ) : ℝ) * tau + ((10 * r_an + 3 : ℕ) : ℝ) * zeta < v := by
    have hd1 : 2 * ((10 * r_an + 3 : ℕ) : ℝ) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_left _ _).trans (le_max_right _ _)
    have ht1 : 3 * ((r_an + 1 : ℕ) : ℝ) * tau ≤ v / 4 := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 12 * ((r_an + 1 : ℕ) : ℝ))).mp htauV]
    nlinarith only [hzetaPos, hd1, hzetaLeV, ht1, hvPos]
  have hzetaWT : zeta ≤ tau / (1000 * (B : ℝ) * (weightF r_wt B : ℝ)) := by
    have hd1 : 1000 * (B : ℝ) * (weightF r_wt B : ℝ) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * (B : ℝ) * (weightF r_wt B : ℝ))]
    nlinarith only [hzetaPos, hd1, hzetaLeTau]
  have hzetaRow : zeta * ((s_deg : ℝ) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) <
      tau / (4 * (r_an : ℝ)) := by
    have hd1 : 8 * (r_an : ℝ) * ((s_deg : ℝ) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r_an : ℝ))]
    nlinarith only [hzetaPos, hd1, hzetaLeTau, htauPos]
  have hzetaMod : zeta * ((11 * (globalLocalShape data s_deg 1 hs1 (Or.inl rfl)).baseCount + 1 : ℕ) : ℝ) ≤ v / 2 := by
    have hd1 : 2 * ((11 * data.bases.count + 1 : ℕ) : ℝ) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    change zeta * ((11 * data.bases.count + 1 : ℕ) : ℝ) ≤ v / 2
    nlinarith only [hzetaPos, hd1, hzetaLeV]
  have hzetaFreq : zeta * (weightF r_wt B : ℝ) ≤ v / 2 := by
    have hd1 : 2 * (weightF r_wt B : ℝ) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    nlinarith only [hzetaPos, hd1, hzetaLeV]
  let b : ℝ := typeIPowerOuterExponent c zeta
  obtain ⟨_, hbPos, hbSmall, hbDegBudget, hbRange⟩ := typeIPowerScale_choice hc hcNonint hzetaPos
  let rhoUpper : ℝ := (1 - 2 * b)⁻¹
  have h1m2bPos : 0 < 1 - 2 * b := by linarith
  have hrhoUpperGe1 : 1 ≤ rhoUpper := by rw [one_le_inv₀ h1m2bPos]; linarith
  have hcRhoUpper : c * rhoUpper ≤ (s_deg : ℝ) + 1 - v := (hbRange rhoUpper hrhoUpperGe1 le_rfl).2
  have hcRhoUpperLtR : c * rhoUpper < (r_an : ℝ) - 1 := by
    have : (s_deg : ℝ) + 2 ≤ (r_an : ℝ) := by exact_mod_cast (by omega : s_deg + 2 ≤ r_an)
    linarith
  have hfloorC : ⌊c⌋₊ = s_deg := by rw [Nat.floor_eq_iff (by linarith)]; exact ⟨hsLtC.le, hcLtS1⟩
  let gap_ceil : ℝ := (s_deg : ℝ) + 1 - c
  have hgapCeilPos : 0 < gap_ceil := by linarith
  let gain_taylor : ℝ := min (v / 4) (min (gap_ceil / 4) (largeDerivativeKappa r_an / 200))
  have hgainTaylorPos : 0 < gain_taylor := by dsimp only [gain_taylor]; positivity
  have hgainTaylorV4 : gain_taylor ≤ v / 4 := min_le_left _ _
  have hgainTaylorCeil : gain_taylor ≤ gap_ceil / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200 := (min_le_right _ _).trans (min_le_right _ _)
  let epsilon_in : ℝ := min (1 / 2) (min (3 * tau / rhoUpper) (gap_ceil / (4 * ((s_deg + 1 : ℕ) : ℝ))))
  have hepsInPos : 0 < epsilon_in := by dsimp only [epsilon_in]; positivity
  have hepsInLt1 : epsilon_in < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hepsInRho : epsilon_in * rhoUpper ≤ 3 * tau :=
    (le_div_iff₀ (by linarith)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hepsInCeil : c - ((⌊c⌋₊ + 1 : ℕ) : ℝ) + epsilon_in * ((⌊c⌋₊ + 1 : ℕ) : ℝ) + gain_taylor < 0 := by
    rw [hfloorC]
    have hmin : epsilon_in ≤ gap_ceil / (4 * ((s_deg + 1 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((s_deg + 1 : ℕ) : ℝ))).mp hmin
    have hcast : ((s_deg + 1 : ℕ) : ℝ) = (s_deg : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1 ⊢; dsimp only [gap_ceil] at hgainTaylorCeil; linarith
  have hArcRho : (c - 1 + epsilon_in) * rhoUpper < (r_an : ℝ) - 1 := by linarith [hepsInRho]
  let eta : ℝ := (c - 1) / 2
  have hetaPos : 0 < eta := by dsimp only [eta]; linarith
  have hetaLt : eta < c - 1 := by dsimp only [eta]; linarith
  let tau_arc : ℝ := min gain_taylor (min (largeDerivativeKappa r_an) (min (1 / 16) ((c - 1 - eta) / 16)))
  have htauArcPos : 0 < tau_arc := by dsimp only [tau_arc]; positivity
  let windowLen : ℝ := max 12 ((c * rhoUpper + 3) / zeta)
  have hwin11 : 11 < windowLen := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen := by
    linarith [(div_le_iff₀ hzetaPos).mp (le_max_right 12 ((c * rhoUpper + 3) / zeta))]
  let cap : ℝ := min (1 / (1000000 * (120 : ℝ))) (min (eta / (zeta * (120 : ℝ))) (min gain_taylor tau_arc / (6 * zeta)))
  have hcapPos : 0 < cap := by dsimp only [cap]; positivity
  have hcapD : cap ≤ 1 / (1000000 * 120 : ℝ) := min_le_left _ _
  have hcapEta : zeta * ((120 : ℝ) * cap) ≤ eta := by
    have hmin : cap ≤ eta / (zeta * 120) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < zeta * 120)).mp hmin
    linarith
  have hcapArc : 3 * zeta * cap ≤ min gain_taylor tau_arc / 2 := by
    have hmin : cap ≤ min gain_taylor tau_arc / (6 * zeta) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * zeta)).mp hmin
    linarith
  exact powerTypeI_preparation_of_params hq hs frames hscale hc hnonint hcNonint
    position hinj output houtput hzero twistDegree htwist
    s_deg r_an r_wt B v tau zeta b rhoUpper gain_taylor epsilon_in eta tau_arc windowLen cap
    hs1 le_rfl hrWt1 hBge (le_max_left _ _) hCardCoord
    hvPos htauPos htau100 htauKappa htauV htauSixth hFPos
    hzetaPos hzetaV100 hzetaTau100 hzetaMov hzetaWT hzetaRow hzetaMod hzetaFreq
    hbPos hbSmall h1m2bPos hbDegBudget rfl hrhoUpperGe1 hbRange hcRhoUpperLtR hfloorC
    hgainTaylorPos hgainTaylorV4 hgainTaylorKappa
    hepsInPos hepsInLt1 hepsInRho hepsInCeil hArcRho
    hetaPos hetaLt le_rfl htauArcPos le_rfl
    hwin11 hwinZeta hcapPos hcapD hcapEta hcapArc

end
end GelfondSarnak.AutomataComparison
