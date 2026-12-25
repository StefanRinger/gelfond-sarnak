import GelfondSarnak.AutomataComparison.PowerSupport
import GelfondSarnak.AutomataComparison.TypeIPreparation
import GelfondSarnak.Automata.UniformAutomaticSubstitution
import GelfondSarnak.Power.TypeIIGapRecursion
import GelfondSarnak.Power.LocalDegreeSelection
import GelfondSarnak.Power.OriginalTaylorTypeIIUniform
import GelfondSarnak.Power.OriginalPairBudget
import GelfondSarnak.Power.TypeIIOriginalRowNonresonance
import GelfondSarnak.Power.OriginalShiftedPowerCounting
import GelfondSarnak.Power.PolynomialModels
import GelfondSarnak.Transfer.BilinearExceptions
import GelfondSarnak.Transfer.PolynomialGlobalScale
import GelfondSarnak.Transfer.PolynomialArithmeticIntervals

/-! # Type-II `WindowTranslation` preparation for nonintegral-power inputs

Constructs the unconditional Type-II branch of `Targets.WindowPreparation` for
every nonintegral real power input `x ↦ scale * x ^ c` (`0 < scale`, `1 < c`,
`c ∉ ℤ`), base `q ≥ 2`, finite family of `ResetFrame` automata at injective
integer shifts `position`, bounded zero-invariant outputs, twist degree
`1 ≤ twistDegree`, and any outer cutoff exponent `0 < b ≤ 1 / 100`.

Uses `powerLocalFixedCapped` (from `PowerSupport.lean`) to discharge the condition
`localEpsilon fixed ≤ cap` for the `Targets.WindowTemplate` / `Targets.WindowConfiguration` records,
the finite decreasing gap recursion from `TypeIIGapRecursion` / `LocalDegreeSelection`,
`Automata.exists_eventual_automaticWindowSubstitution`, and the shared
`power_intervalSum_sub_windowSubstitutionMean_le` error bridge.

All numeric branch parameters are passed opaquely into
`ptii_single_branch_of_params` so Lean never unfolds `cap`, `zeta`,
`denom_zeta`, `ptiiVSeq`, `weightF`, or `weightG` during unification. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate
open Polynomial Parameters Targets Filter Transfer TestGeometry Arithmetic Local PowerTransfer

/-! ### Generic `WindowTranslation` embedding along a template index map -/

/-- Re-indexes a verified `WindowTranslation` along any map `f : Fin m₁ → Fin m₂`
such that `templates₂ (f i) = templates₁ i`, preserving all parameters, piece
counts, and translation error bounds. -/
def embedWindowTranslation
    {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount m₁ m₂ : ℕ}
    {templates₁ : Fin m₁ → WindowTemplate q input positions twistDegree}
    {templates₂ : Fin m₂ → WindowTemplate q input positions twistDegree}
    (f : Fin m₁ → Fin m₂) (hcomp : ∀ i, templates₂ (f i) = templates₁ i)
    {family : WindowCellFamily familyCount}
    {params : WindowTransferParameters}
    {X : ℝ} {groups first second : ℕ} {twist : ℝ[X]} {source : ℂ}
    (tr : WindowTranslation templates₁ family params X groups first second twist source) :
    WindowTranslation templates₂ family params X groups first second twist source where
  pieceCount := tr.pieceCount
  pieceCount_le := tr.pieceCount_le
  templateIndex := fun piece => f (tr.templateIndex piece)
  configuration := fun piece =>
    transportWindowConfiguration (hcomp (tr.templateIndex piece)).symm (tr.configuration piece)
  substitution := fun piece =>
    transportWindowSubstitution (hcomp (tr.templateIndex piece)).symm (tr.substitution piece)
  translation_error := by
    have hmean :
        (∑ piece : Fin tr.pieceCount,
          windowSubstitutionMean
            (transportWindowSubstitution (hcomp (tr.templateIndex piece)).symm (tr.substitution piece))) =
        ∑ piece : Fin tr.pieceCount, windowSubstitutionMean (tr.substitution piece) :=
      Finset.sum_congr rfl fun piece _ =>
        windowSubstitutionMean_transport (hcomp (tr.templateIndex piece)).symm (tr.substitution piece)
    rw [hmean]
    exact tr.translation_error

/-! ### Part 1: Type-II local affine form, local datum, and floor-crossing average -/

/-- Paper: `b:sp-lowform`. Eventual `LocalAffineForm` for the two-group Type-II
power model directly from `powerTypeII_local_affine_single` at `grid.commonModulus`. -/
private theorem ptii_eventually_localAffineForm
    {shape : LocalShape} {c scale epsilon : ℝ} {d : ℕ}
    (fixed : LocalFixed shape) (order : ℕ → ℕ)
    (horder0 : order 0 = shape.degree)
    (horderLe : ∀ h ≤ d, order h ≤ shape.degree)
    (heps : 0 < epsilon) (heps300 : 300 * epsilon ≤ 1) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (grid : LocalGrid fixed epsilon N) {count : ℕ}
        (data : LocalData shape count)
        (slope : Fin shape.groups → ℝ)
        (center : Fin count → ℝ)
        (multiplier : Fin count → Fin shape.groups → ℝ)
        (position : LocalLabel shape → ℕ),
        (∀ label : LocalLabel shape, (position label : ℝ) ^ d ≤ N) →
        (∀ index : Fin count, 0 < data.mass index →
          originalPowerRowWeight (Group := Fin shape.groups)
            (fun h : Fin (d + 1) => order h.val) c scale N
            (grid.commonModulus : ℝ) (multiplier index) (center index) slope
            ((data.datum index).step : ℤ) ≠ 0 ∧
          ∀ label : LocalLabel shape,
            (data.datum index).polynomial label =
              powerTypeIIPolynomial c scale d order (center index)
                (multiplier index label.1) (position label : ℝ)) →
        LocalAffineForm grid data (fun _ _ label => slope label.1) := by
  let cTail : ℝ := ((d + 1 : ℕ) : ℝ) * (shape.degree : ℝ) * (4 : ℝ) ^ shape.degree
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    eventually_const_mul_rpow_le cTail (show (-(7 : ℝ)) < -(1 : ℝ) by norm_num)] with N hN3 hTail
  intro grid count data slope center multiplier position hpos hcond
  have hN1 : 1 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hM : 1 ≤ grid.commonModulus := grid.commonModulus_pos
  have hInHi : (localInnerLength fixed epsilon N : ℝ) ≤ N := by
    have hRefGe2 : 2 ≤ shape.base fixed.reference.2.1 := shape.base_ge_two _
    have hSel := (primeScale_bounds hRefGe2 hN1 heps.le).2
    have hQ : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
      simpa only [localRadix, selectedRadix, primeScaleHeight, Real.logb, Int.floor_toNat] using hSel
    change ((localRadix fixed epsilon N ^ 300 : ℕ) : ℝ) ≤ N
    rw [Nat.cast_pow]
    calc (localRadix fixed epsilon N : ℝ) ^ 300
        ≤ (N ^ epsilon) ^ 300 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
      _ = N ^ (300 * epsilon) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one N
  intro index hmass x
  refine ⟨fun label hmem => congrArg slope (fixed.retained_group_base label hmem).1, ?_⟩
  intro z hz _hmod label
  obtain ⟨hSupp, hPoly⟩ := hcond index hmass
  obtain ⟨remainder, hdeg, hcong, hremBound⟩ :=
    powerTypeII_local_affine_single (Group := Fin shape.groups) (c := c) (scale := scale)
      (N := N) (cutoff := d) (s := shape.degree) (commonModulus := grid.commonModulus)
      (step := (data.datum index).step) (position := position label)
      order shape.degree_pos horder0 horderLe hNpos hM (multiplier index) (center index)
      slope hSupp label.1 z
  refine ⟨remainder, hdeg, ?_, ?_⟩
  · intro t _ht
    rw [hPoly label]
    exact hcong t
  · intro u hu
    have hzLe : |(z : ℝ)| ≤ 2 * N ^ (2 : ℕ) := by simpa only [Real.rpow_natCast] using hz
    have h1u : |u| ≤ N ^ (2 : ℕ) := by
      have h3N : 3 * N ≤ N ^ (2 : ℕ) := by rw [pow_two]; nlinarith only [hN3, hNpos]
      exact hu.trans ((by linarith [hInHi] : 3 * (localInnerLength fixed epsilon N : ℝ) ≤ 3 * N).trans h3N)
    have hSumBase : |(z : ℝ)| + |u| ≤ 4 * N ^ (2 : ℕ) := by
      have hN2nn : 0 ≤ N ^ (2 : ℕ) := by positivity
      linarith [hzLe, h1u, hN2nn]
    have hPosH : ∀ h : Fin (d + 1), (position label : ℝ) ^ h.val ≤ N := by
      intro h
      by_cases hp0 : position label = 0
      · simp only [hp0, Nat.cast_zero]
        by_cases hh0 : h.val = 0
        · simpa only [hh0, pow_zero] using hN1
        · rw [zero_pow hh0]; exact hNpos.le
      · have hp1 : (1 : ℝ) ≤ (position label : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp0)
        calc (position label : ℝ) ^ h.val
            ≤ (position label : ℝ) ^ d := pow_le_pow_right₀ hp1 (by omega)
          _ ≤ N := hpos label
    have hInnerTerm : ∀ h : Fin (d + 1), ∀ j ∈ Finset.Icc 1 (order h.val),
        N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j ≤
          (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) := by
      intro h j hj
      have hjB := Finset.mem_Icc.mp hj
      have hjLe : j ≤ shape.degree := hjB.2.trans (horderLe h.val (by omega))
      have h4 : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ shape.degree :=
        pow_le_pow_right₀ (by norm_num) hjLe
      have h8le : -((8 * j : ℕ) : ℝ) ≤ -(8 : ℝ) := by
        have : (8 : ℝ) ≤ ((8 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 8 * j)
        linarith
      have hNpow : N ^ (-((10 * j : ℕ) : ℝ)) * (N ^ (2 : ℕ)) ^ j = N ^ (-((8 * j : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (N ^ (2 : ℕ)) j, ← Real.rpow_natCast N 2,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
        congr 1; push_cast; ring
      calc N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j
          ≤ N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ (2 : ℕ)) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSumBase j)
              (Real.rpow_nonneg hNpos.le _)
        _ = (4 : ℝ) ^ j * (N ^ (-((10 * j : ℕ) : ℝ)) * (N ^ (2 : ℕ)) ^ j) := by
            rw [mul_pow]; ring
        _ = (4 : ℝ) ^ j * N ^ (-((8 * j : ℕ) : ℝ)) := by rw [hNpow]
        _ ≤ (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) :=
            mul_le_mul h4 (Real.rpow_le_rpow_of_exponent_le hN1 h8le)
              (Real.rpow_nonneg hNpos.le _) (by positivity)
    have hInnerSum : ∀ h : Fin (d + 1),
        (position label : ℝ) ^ h.val *
          ∑ j ∈ Finset.Icc 1 (order h.val),
            N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j ≤
        (shape.degree : ℝ) * (4 : ℝ) ^ shape.degree * N ^ (-(7 : ℝ)) := by
      intro h
      have hcard : ((Finset.Icc 1 (order h.val)).card : ℝ) ≤ (shape.degree : ℝ) := by
        rw [Nat.card_Icc]
        have := horderLe h.val (by omega)
        exact_mod_cast (by omega : order h.val + 1 - 1 ≤ shape.degree)
      have hsum : ∑ j ∈ Finset.Icc 1 (order h.val),
            N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j ≤
          (shape.degree : ℝ) * (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) := by
        calc _ ≤ ∑ _j ∈ Finset.Icc 1 (order h.val), (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) :=
              Finset.sum_le_sum (hInnerTerm h)
          _ = ((Finset.Icc 1 (order h.val)).card : ℝ) *
                ((4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (shape.degree : ℝ) * ((4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
      calc (position label : ℝ) ^ h.val * _
          ≤ N * ((shape.degree : ℝ) * (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ))) :=
            mul_le_mul (hPosH h) hsum
              (Finset.sum_nonneg fun j _ => by positivity) hNpos.le
        _ = (shape.degree : ℝ) * (4 : ℝ) ^ shape.degree * (N ^ (1 : ℝ) * N ^ (-(8 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = (shape.degree : ℝ) * (4 : ℝ) ^ shape.degree * N ^ (-(7 : ℝ)) := by
            rw [← Real.rpow_add hNpos]; congr 2; norm_num
    have hBound :
        ∑ h : Fin (d + 1), (position label : ℝ) ^ h.val *
          ∑ j ∈ Finset.Icc 1 (order h.val),
            N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j ≤
        cTail * N ^ (-(7 : ℝ)) := by
      calc _ ≤ ∑ _h : Fin (d + 1),
              (shape.degree : ℝ) * (4 : ℝ) ^ shape.degree * N ^ (-(7 : ℝ)) :=
            Finset.sum_le_sum fun h _ => hInnerSum h
        _ = ((d + 1 : ℕ) : ℝ) *
              ((shape.degree : ℝ) * (4 : ℝ) ^ shape.degree * N ^ (-(7 : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
        _ = cTail * N ^ (-(7 : ℝ)) := by dsimp only [cTail]; ring
    have hRefGe2 : 2 ≤ shape.base fixed.reference.2.1 := shape.base_ge_two _
    have hSel := primeScale_bounds hRefGe2 hN1 heps.le
    have hQpos : (0 : ℝ) < (localRadix fixed epsilon N : ℝ) ^ 10 := by
      have h1 : (0 : ℝ) < N ^ epsilon / (shape.base fixed.reference.2.1 : ℝ) := by positivity
      have h2 : (0 : ℝ) < (localRadix fixed epsilon N : ℝ) :=
        h1.trans_le (by
          simpa only [localRadix, selectedRadix, primeScaleHeight, Real.logb, Int.floor_toNat] using hSel.1)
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
      rw [Real.rpow_neg hNpos.le, Real.rpow_one]
      exact inv_anti₀ hQpos hQ10LeN
    exact ((hremBound u).trans hBound).trans (hTail.trans hQinv)

private def ptiiLocalDatum (shape : LocalShape) (c scale : ℝ)
    (hnonint : c ∉ Set.range Int.cast) (hscale : 0 < scale)
    (d : ℕ) (order : ℕ → ℕ) (hzero : order 0 = shape.degree)
    (horder : ∀ h ≤ d, order h ≤ shape.degree - h)
    (positions : LocalLabel shape → ℕ) (twist : Polynomial ℝ)
    (htwist : twist.natDegree ≤ shape.twistDegree)
    (center : ℝ) (hcenter : 0 < center)
    (multiplier : Fin shape.groups → ℕ) (hmult : ∀ g, 1 ≤ multiplier g)
    (step : ℕ) (hstep : 1 ≤ step) : LocalDatum shape where
  polynomial label :=
    powerTypeIIPolynomial c scale d order center (multiplier label.1 : ℝ) (positions label : ℝ)
  exactDegree label :=
    powerTypeIIPolynomial_exactDegree hnonint hcenter hscale.ne'
      (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hmult label.1)))
      d shape.degree shape.degree_pos order hzero horder (positions label : ℝ)
  leading g :=
    scale * (multiplier g : ℝ) ^ c * powerBinomial c shape.degree * center ^ (c - (shape.degree : ℝ))
  leading_eq label := by
    rw [Polynomial.leadingCoeff,
      powerTypeIIPolynomial_exactDegree hnonint hcenter hscale.ne'
        (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hmult label.1)))
        d shape.degree shape.degree_pos order hzero horder (positions label : ℝ)]
    exact powerTypeIIPolynomial_top c scale d shape.degree shape.degree_pos order hzero horder
      center (multiplier label.1 : ℝ) (positions label : ℝ)
  step := step
  step_pos := hstep
  returnModulus := 1
  returnModulus_pos := by decide
  twist := powerShiftedTwist shape twist (fun g => (multiplier g : ℝ)) center
  twistDegree_le := powerShiftedTwist_natDegree_le shape twist (fun g => (multiplier g : ℝ)) center htwist

private theorem ptii_floorBad_average_le {shape : LocalShape} {L : ℕ} {Y Ccount decay : ℝ}
    (hY : 0 < Y) (A : ℤ) (c scale gain : ℝ) (mult : Fin shape.groups → ℕ)
    (positions : LocalLabel shape → ℕ)
    (hlabel : ∀ label : LocalLabel shape,
      ((Finset.Ico A (A + (L : ℤ))).filter (fun z : ℤ =>
        circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain))).card / Y ≤ Ccount * Y ^ (-decay)) :
    Y⁻¹ * ∑ n ∈ Finset.range L,
      (if ∃ label : LocalLabel shape,
        circleNorm (scale * ((mult label.1 : ℝ) * ((A + (n : ℤ)) : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain) then (1 : ℝ) else 0) ≤
    (Fintype.card (LocalLabel shape) : ℝ) * Ccount * Y ^ (-decay) := by
  let S : Finset ℤ := Finset.Ico A (A + (L : ℤ))
  have hsum_eq :
      ∑ n ∈ Finset.range L,
        (if ∃ label : LocalLabel shape,
          circleNorm (scale * ((mult label.1 : ℝ) * ((A + (n : ℤ)) : ℝ) + (positions label : ℝ)) ^ c) ≤
            Y ^ (-gain) then (1 : ℝ) else 0) =
      ((S.filter (fun z : ℤ => ∃ label : LocalLabel shape,
        circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain))).card : ℝ) := by
    have hbij :
        ∑ n ∈ Finset.range L,
          (if ∃ label : LocalLabel shape,
            circleNorm (scale * ((mult label.1 : ℝ) * ((A + (n : ℤ)) : ℝ) + (positions label : ℝ)) ^ c) ≤
              Y ^ (-gain) then (1 : ℝ) else 0) =
        ∑ z ∈ S,
          (if ∃ label : LocalLabel shape,
            circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
              Y ^ (-gain) then (1 : ℝ) else 0) := by
      refine Finset.sum_nbij (fun n : ℕ => A + (n : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro n₁ _ n₂ _ h; dsimp only at h; omega
      · intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_Ico.mp hz
        refine ⟨(z - A).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        change A + ((z - A).toNat : ℤ) = z; omega
      · intro n _; simp only [Int.cast_add, Int.cast_natCast]
    rw [hbij, Finset.sum_boole]
  rw [hsum_eq]
  have hsub :
      S.filter (fun z : ℤ => ∃ label : LocalLabel shape,
        circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain)) ⊆
      Finset.univ.biUnion (fun label : LocalLabel shape =>
        S.filter (fun z : ℤ =>
          circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
            Y ^ (-gain))) := by
    intro z hz
    obtain ⟨hzS, label, hlab⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨label, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzS, hlab⟩⟩
  have hcard :
      ((S.filter (fun z : ℤ => ∃ label : LocalLabel shape,
        circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
          Y ^ (-gain))).card : ℝ) ≤
      ∑ label : LocalLabel shape,
        ((S.filter (fun z : ℤ =>
          circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
            Y ^ (-gain))).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast h1
  calc Y⁻¹ * _
      ≤ Y⁻¹ * ∑ label : LocalLabel shape,
          ((S.filter (fun z : ℤ =>
            circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
              Y ^ (-gain))).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr hY.le)
    _ = ∑ label : LocalLabel shape,
          ((S.filter (fun z : ℤ =>
            circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
              Y ^ (-gain))).card : ℝ) / Y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro label _
        rw [div_eq_inv_mul]
    _ ≤ ∑ _label : LocalLabel shape, Ccount * Y ^ (-decay) :=
        Finset.sum_le_sum fun label _ => hlabel label
    _ = (Fintype.card (LocalLabel shape) : ℝ) * Ccount * Y ^ (-decay) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ### Part 2: Finite gap recursion and branch index -/

private def ptiiTauOf (b : ℝ) (d r_an r_wt : ℕ) (v : ℝ) : ℝ :=
  min (1 / (100 * (r_wt : ℝ)))
    (min (largeDerivativeKappa r_an / 200)
      (min (v / (12 * ((d + r_an + 1 : ℕ) : ℝ))) (min (1 / 6) b)))

private def ptiiZetaOf (c b : ℝ) (d r_an r_wt : ℕ) (denom_zeta v : ℝ) : ℝ :=
  min (min v (ptiiTauOf b d r_an r_wt v)) ((c - 1) / 2) / denom_zeta

private def ptiiNextGap (c b : ℝ) (d r_an r_wt : ℕ) (denom_zeta v : ℝ) : ℝ :=
  ptiiZetaOf c b d r_an r_wt denom_zeta v / 1000

private def ptiiGapSeq (c b : ℝ) (d r_an r_wt : ℕ) (denom_zeta v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | n + 1 => ptiiNextGap c b d r_an r_wt denom_zeta (ptiiGapSeq c b d r_an r_wt denom_zeta v₀ n)

private def ptiiVSeq (c b : ℝ) (d r_an r_wt : ℕ) (denom_zeta v₀ : ℝ) : Fin (d + 3) → ℝ :=
  fun k => ptiiGapSeq c b d r_an r_wt denom_zeta v₀ k.val

private theorem ptiiTauOf_pos {b : ℝ} (hb : 0 < b) {d r_an r_wt : ℕ}
    (hrAn : 1 ≤ r_an) (hrWt : 1 ≤ r_wt) {v : ℝ} (hv : 0 < v) :
    0 < ptiiTauOf b d r_an r_wt v := by
  have hkappa : 0 < largeDerivativeKappa r_an := by unfold largeDerivativeKappa; positivity
  dsimp only [ptiiTauOf]
  positivity

private theorem ptiiZetaOf_pos {c b : ℝ} (hc : 1 < c) (hb : 0 < b) {d r_an r_wt : ℕ}
    (hrAn : 1 ≤ r_an) (hrWt : 1 ≤ r_wt) {denom_zeta v : ℝ} (hd : 0 < denom_zeta) (hv : 0 < v) :
    0 < ptiiZetaOf c b d r_an r_wt denom_zeta v := by
  have htau := ptiiTauOf_pos hb hrAn hrWt hv (d := d)
  dsimp only [ptiiZetaOf]
  exact div_pos (lt_min (lt_min hv htau) (by linarith)) hd

private theorem ptiiNextGap_bounds {c b : ℝ} (hc : 1 < c) (hb : 0 < b) {d r_an r_wt : ℕ}
    (hrAn : 1 ≤ r_an) (hrWt : 1 ≤ r_wt) {denom_zeta v : ℝ}
    (hd100 : 100 ≤ denom_zeta) (hv : 0 < v) :
    0 < ptiiNextGap c b d r_an r_wt denom_zeta v ∧
      ptiiNextGap c b d r_an r_wt denom_zeta v < v := by
  have hd : 0 < denom_zeta := by linarith
  have hzPos := ptiiZetaOf_pos hc hb hrAn hrWt hd hv (d := d)
  have hzLeV : ptiiZetaOf c b d r_an r_wt denom_zeta v * denom_zeta ≤ v := by
    dsimp only [ptiiZetaOf]
    rw [div_mul_cancel₀ _ hd.ne']
    exact (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨div_pos hzPos (by norm_num), ?_⟩
  dsimp only [ptiiNextGap]
  nlinarith only [hzPos, hd100, hzLeV, hv]

private theorem ptiiVSeq_bounds_and_strictAnti {c b : ℝ} (hc : 1 < c) (hb : 0 < b) {d r_an r_wt : ℕ}
    (hrAn : 1 ≤ r_an) (hrWt : 1 ≤ r_wt) {denom_zeta v₀ : ℝ}
    (hd100 : 100 ≤ denom_zeta) (hv0 : 0 < v₀) (hv1 : v₀ ≤ 1) :
    (∀ k : Fin (d + 3), 0 < ptiiVSeq c b d r_an r_wt denom_zeta v₀ k ∧
      ptiiVSeq c b d r_an r_wt denom_zeta v₀ k ≤ 1) ∧
    StrictAnti (ptiiVSeq c b d r_an r_wt denom_zeta v₀) := by
  let seq := ptiiGapSeq c b d r_an r_wt denom_zeta v₀
  have hpos : ∀ n : ℕ, 0 < seq n := by
    intro n
    induction n with
    | zero => exact hv0
    | succ n ih => exact (ptiiNextGap_bounds hc hb hrAn hrWt hd100 ih).1
  have hstep : ∀ n : ℕ, seq (n + 1) < seq n := fun n =>
    (ptiiNextGap_bounds hc hb hrAn hrWt hd100 (hpos n)).2
  have hle1 : ∀ n : ℕ, seq n ≤ 1 := by
    intro n
    induction n with
    | zero => exact hv1
    | succ n ih => exact (hstep n).le.trans ih
  have hanti : ∀ (m n : ℕ), m < n → seq n < seq m := by
    intro m n hmn
    have hchain : ∀ t : ℕ, seq (m + t + 1) < seq m := by
      intro t
      induction t with
      | zero => simpa only [Nat.add_zero] using hstep m
      | succ t ih =>
          have := (hstep (m + t + 1)).trans ih
          simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using this
    have heq : m + (n - m - 1) + 1 = n := by omega
    simpa only [heq] using hchain (n - m - 1)
  exact ⟨fun k => ⟨hpos k.val, hle1 k.val⟩, fun i j hij => hanti i.val j.val hij⟩

private abbrev PTIIOrderTuple (d r_an : ℕ) :=
  { f : Fin (d + 1) → Fin (r_an + 1) //
    1 ≤ (f ⟨0, Nat.zero_lt_succ d⟩).val ∧
    ∀ h : Fin (d + 1), (f h).val ≤ (f ⟨0, Nat.zero_lt_succ d⟩).val - h.val }

private abbrev PTIIBranch (d r_an : ℕ) := Fin (d + 2) × PTIIOrderTuple d r_an

private def ptiiOrderNat {d r_an : ℕ} (ord : PTIIOrderTuple d r_an) : ℕ → ℕ :=
  fun h => if hh : h < d + 1 then (ord.1 ⟨h, hh⟩).val else 0

private def ptiiOrderFin {d r_an : ℕ} (ord : PTIIOrderTuple d r_an) : Fin (d + 1) → ℕ :=
  fun h => (ord.1 h).val

/-! ### Part 3: Auxiliary lemmas for Type-II power inputs -/

private theorem ptii_eventual_Y_misc
    {scale c rhoUpper tau zeta gain_taylor tau_arc epsilon_loc_max errExp rootExp windowLen : ℝ}
    {r_an : ℕ}
    (hscale : 0 < scale) (hc : 1 < c)
    (hrhoPos : 0 < rhoUpper) (hrAnPos : 0 < r_an)
    (htauPos : 0 < tau) (htauSixth : tau ≤ 1 / 6)
    (hzetaPos : 0 < zeta) (hzetaTau100 : zeta ≤ tau / 100)
    (hcapArc : 3 * zeta * epsilon_loc_max ≤ min gain_taylor tau_arc / 2)
    (hgainTaylorPos : 0 < gain_taylor) (htauArcPos : 0 < tau_arc)
    (hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen)
    (herrZeta : errExp ≤ zeta / rhoUpper)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (herrFloor : errExp ≤ gain_taylor / (4 * (r_an : ℝ) * rhoUpper))
    (herrPair : errExp ≤ (tau / 20) / rhoUpper)
    (hrootLeZeta : rootExp ≤ zeta / 4) :
    ∀ᶠ Y : ℝ in atTop,
      (4 : ℝ) ≤ Y ^ zeta ∧
      (2 : ℝ) ≤ Y ^ (2 * tau) ∧
      Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau) ∧
      Y ^ (3 * tau) ≤ Y / 2 ∧
      Y ^ (2 * zeta) + 1 ≤ Y ∧
      scale * (13 : ℝ) ^ c ≤ Y ^ (2 : ℝ) ∧
      Y ^ (-gain_taylor) ≤ 1 / 2 ∧
      1 ≤ scale * (Y / 2) ^ c ∧
      Y ^ (2 + c * rhoUpper) + 2 ≤ Y ^ (zeta * windowLen) ∧
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
        6 * Y ^ (-(3 * zeta * epsilon_loc_max)) ∧
      (Y ^ zeta) ^ (-(1 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) ∧
      (Y ^ zeta) ^ (-(9 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) ∧
      (Y ^ zeta) ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper) ∧
      Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) ≤ Y ^ (-errExp * rhoUpper) ∧
      Y ^ (-(tau / 20)) ≤ Y ^ (-errExp * rhoUpper) := by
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
  have h3tauHalf : ∀ᶠ Y : ℝ in atTop, Y ^ (3 * tau) ≤ Y / 2 := by
    filter_upwards [eventually_const_mul_rpow_le (2 : ℝ) (show 3 * tau < 1 by linarith)]
      with Y h2
    rw [Real.rpow_one] at h2; linarith
  have h2zeta1 : ∀ᶠ Y : ℝ in atTop, Y ^ (2 * zeta) + 1 ≤ Y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_const_mul_rpow_le (2 : ℝ) (show 2 * zeta < 1 by linarith)] with Y hY1 h2
    have h1 : (1 : ℝ) ≤ Y ^ (2 * zeta) := by
      have hexp : (0 : ℝ) ≤ 2 * zeta := by positivity
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hY1 hexp
    rw [Real.rpow_one] at h2; linarith
  have hsc : ∀ᶠ Y : ℝ in atTop, scale * (13 : ℝ) ^ c ≤ Y ^ (2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).eventually (eventually_ge_atTop _)
  have htayHalf : ∀ᶠ Y : ℝ in atTop, Y ^ (-gain_taylor) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop hgainTaylorPos).eventually (eventually_ge_atTop (2 : ℝ))] with Y hY1 h2
    rw [Real.rpow_neg (by linarith), inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hlow1 : ∀ᶠ Y : ℝ in atTop, 1 ≤ scale * (Y / 2) ^ c := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < c)).eventually
        (eventually_ge_atTop (2 ^ c / scale))] with Y hY0 hY
    have hmul : (2 : ℝ) ^ c ≤ scale * Y ^ c := by
      have h := mul_le_mul_of_nonneg_left hY hscale.le
      have hcancel : scale * (2 ^ c / scale) = 2 ^ c := mul_div_cancel₀ _ hscale.ne'
      linarith
    rw [Real.div_rpow hY0 (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc',
      one_le_div (Real.rpow_pos_of_pos (by norm_num) c)]
    exact hmul
  have hwinRoom : ∀ᶠ Y : ℝ in atTop, Y ^ (2 + c * rhoUpper) + 2 ≤ Y ^ (zeta * windowLen) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      eventually_const_mul_rpow_le (2 : ℝ) (show 2 + c * rhoUpper < zeta * windowLen by linarith)]
      with Y hY2 h2
    have h1 : (2 : ℝ) ≤ Y ^ (2 + c * rhoUpper) :=
      calc (2 : ℝ) ≤ Y := hY2
        _ = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ (2 + c * rhoUpper) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith only [hc, hrhoPos])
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
    nlinarith only [h1, h2, hcp, hnn]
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
  have hEP : ∀ᶠ Y : ℝ in atTop, Y ^ (-(tau / 20)) ≤ Y ^ (-errExp * rhoUpper) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have := (le_div_iff₀ hrhoPos).mp herrPair; linarith
  filter_upwards [h4, h2tau, hsumTau, h3tauHalf, h2zeta1, hsc, htayHalf, hlow1, hwinRoom,
    harc, hE1, hE9, hER1, hEF, hEP]
    with Y h1 h2 h3 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private theorem ptii_scale_and_modulus_prep
    {shape : LocalShape} (fixed : LocalFixed shape)
    {d r_wt B D baseCount0 H : ℕ} (hShapeBase : shape.baseCount = baseCount0)
    (orderFin : Fin (d + 1) → ℕ)
    {v tau zeta rhoUpper eta epsilon_in epsilon epsilon_loc Xreal Y N pairScale : ℝ}
    {A_nat L U Z T : ℕ}
    (hXpair : Xreal = pairScale * Y) (hNeq : N = Y ^ zeta)
    (hX1 : 1 ≤ Xreal) (hpairPos : 0 < pairScale)
    (hYge2 : 2 ≤ Y) (hNge2 : 2 ≤ N)
    (hzetaPos : 0 < zeta) (hzetaMod : zeta * ((11 * baseCount0 : ℕ) : ℝ) ≤ tau / 10)
    (hzetaFreq : zeta * (weightF r_wt B : ℝ) ≤ v / 2)
    (hzetaFreqTau : zeta * (weightF r_wt B : ℝ) ≤ tau / 100)
    (hetaPos : 0 < eta) (hepsLocEta : zeta * ((D : ℝ) * epsilon_loc) ≤ eta)
    (hepsIn : epsilon ≤ epsilon_in)
    (hepsPosD : epsilon * (d : ℝ) * rhoUpper ≤ zeta)
    (hYleX : Y ≤ Xreal) (hrhoGe1 : 1 ≤ Real.log Xreal / Real.log Y)
    (hrhoLe : Real.log Xreal / Real.log Y ≤ rhoUpper)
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
    let modulus := (grid.commonModulus : ℝ)
    Xreal = Y ^ rho ∧ 1 ≤ rho ∧ rho ≤ rhoUpper ∧
    (L : ℝ) ≤ 2 * Y ∧
    1 ≤ grid.targetModulus ∧ (grid.targetModulus : ℝ) ≤ Xreal ^ eta ∧
    1 ≤ modulus ∧ modulus ≤ N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) ∧
    modulus ≤ Y ^ (tau / 10) ∧
    (∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon_in) ∧
    (∀ label, (posLabel label : ℝ) ^ d ≤ N) ∧
    1 ≤ U ∧
    (∀ (u : Fin U) (xt : Fin Z × Fin T),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau)) ∧
    H = ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊ ∧
    (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ) ∧
    (H : ℝ) ≤ Y ^ (zeta * (weightF r_wt B : ℝ)) ∧
    (H : ℝ) ≤ Y ^ (v / 2) ∧
    (∀ i : OriginalPowerRowCoordinate (Fin 2) orderFin,
      originalPowerRowRadius (Fin 2) orderFin N modulus i ≤ 1 / 4) := by
  have _ := hXpair; have _ := hpairPos; have _ := hzetaFreqTau
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hXpos : 0 < Xreal := by linarith
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let rho : ℝ := Real.log Xreal / Real.log Y
  have hlogYpos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hXeqRho : Xreal = Y ^ rho := by
    rw [Real.rpow_def_of_pos hYpos, show Real.log Y * rho = Real.log Xreal by
      dsimp only [rho]; field_simp [hlogYpos.ne']]
    exact (Real.exp_log hXpos).symm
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
    have h1 : (grid.targetModulus : ℝ) ≤ N ^ ((D : ℝ) * epsilon_loc) := by
      change ((localRadix fixed epsilon_loc N ^ grid.retainedHeight : ℕ) : ℝ) ≤ _
      rw [hRetEq, Nat.cast_pow]
      calc (localRadix fixed epsilon_loc N : ℝ) ^ D
          ≤ (N ^ epsilon_loc) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hQrefHi D
        _ = N ^ ((D : ℝ) * epsilon_loc) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
    calc (grid.targetModulus : ℝ)
        ≤ N ^ ((D : ℝ) * epsilon_loc) := h1
      _ = (Y ^ zeta) ^ ((D : ℝ) * epsilon_loc) := by rw [hNeq]
      _ = Y ^ (zeta * ((D : ℝ) * epsilon_loc)) := by rw [← Real.rpow_mul hYpos.le]
      _ ≤ Y ^ eta := Real.rpow_le_rpow_of_exponent_le hY1 hepsLocEta
      _ ≤ Xreal ^ eta := Real.rpow_le_rpow hYpos.le hYleX hetaPos.le
  let modulus : ℝ := (grid.commonModulus : ℝ)
  have hmodGe1 : 1 ≤ modulus := by
    change (1 : ℝ) ≤ (grid.commonModulus : ℝ)
    exact_mod_cast grid.commonModulus_pos
  have hComBase : modulus ≤ N ^ ((11 * baseCount0 : ℕ) : ℝ) := by
    rw [hShapeBase] at hComHi; exact hComHi
  have hmodLeN11 : modulus ≤ N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) := by
    calc modulus ≤ N ^ ((11 * baseCount0 : ℕ) : ℝ) := hComBase
      _ ≤ N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  have hmodLeTau : modulus ≤ Y ^ (tau / 10) := by
    calc modulus ≤ N ^ ((11 * baseCount0 : ℕ) : ℝ) := hComBase
      _ = (Y ^ zeta) ^ ((11 * baseCount0 : ℕ) : ℝ) := by rw [hNeq]
      _ = Y ^ (zeta * ((11 * baseCount0 : ℕ) : ℝ)) := by rw [← Real.rpow_mul hYpos.le]
      _ ≤ Y ^ (tau / 10) := Real.rpow_le_rpow_of_exponent_le hY1 hzetaMod
  have hposX : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon_in := fun label =>
    (hpos label).trans (Real.rpow_le_rpow_of_exponent_le hX1 hepsIn)
  have hposD : ∀ label, (posLabel label : ℝ) ^ d ≤ N := by
    intro label
    have hepsPos_prod : rho * (epsilon * (d : ℝ)) ≤ zeta := by
      have hrho0 : 0 ≤ rho := by linarith
      have hle : epsilon * (d : ℝ) ≤ zeta / rhoUpper := by
        have hrPos : 0 < rhoUpper := by linarith
        exact (le_div_iff₀ hrPos).mpr hepsPosD
      calc rho * (epsilon * (d : ℝ))
          ≤ rho * (zeta / rhoUpper) := mul_le_mul_of_nonneg_left hle hrho0
        _ ≤ rhoUpper * (zeta / rhoUpper) :=
            mul_le_mul_of_nonneg_right hrhoLe (div_nonneg hzetaPos.le (by linarith))
        _ = zeta := by field_simp [(by linarith : rhoUpper ≠ 0)]
    calc (posLabel label : ℝ) ^ d
        ≤ (Xreal ^ epsilon) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) (hpos label) d
      _ = Xreal ^ (epsilon * (d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      _ = Y ^ (rho * (epsilon * (d : ℝ))) := by rw [hXeqRho, ← Real.rpow_mul hYpos.le]
      _ ≤ Y ^ zeta := Real.rpow_le_rpow_of_exponent_le hY1 hepsPos_prod
      _ = N := hNeq.symm
  have hUpos : 1 ≤ U := by rw [hUeq]; exact Nat.le_floor (by rw [Nat.cast_one]; linarith [h2tauZ])
  have hshiftLe : ∀ (u : Fin U) (xt : Fin Z × Fin T),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau) := by
    intro u xt
    have hnn : 0 ≤ (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ) := by positivity
    have hcast : (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) =
        (xt.1.val : ℝ) + ((1 + u.val : ℕ) : ℝ) * (xt.2.val : ℝ) := by
      have hz : (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℤ) =
          (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ) := Int.natAbs_of_nonneg hnn
      have hr : (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) =
          (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz
      rw [hr]; push_cast; ring
    rw [hcast]
    have hx : (xt.1.val : ℝ) ≤ Y ^ (2 * zeta) :=
      calc (xt.1.val : ℝ) ≤ (Z : ℝ) := by exact_mod_cast xt.1.isLt.le
        _ ≤ N ^ (2 : ℕ) := hOutHi
        _ = Y ^ (2 * zeta) := by
            rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
    have hu : ((1 + u.val : ℕ) : ℝ) ≤ Y ^ (2 * tau) :=
      (by exact_mod_cast (show 1 + u.val ≤ U by omega) : ((1 + u.val : ℕ) : ℝ) ≤ (U : ℝ)).trans
        (by rw [hUeq]; exact Nat.floor_le (by positivity))
    have ht : (xt.2.val : ℝ) ≤ Y ^ zeta :=
      (by exact_mod_cast xt.2.isLt.le : (xt.2.val : ℝ) ≤ (T : ℝ)).trans (hNeq ▸ hInHi)
    calc (xt.1.val : ℝ) + ((1 + u.val : ℕ) : ℝ) * (xt.2.val : ℝ)
        ≤ Y ^ (2 * zeta) + Y ^ (2 * tau) * Y ^ zeta :=
          add_le_add hx (mul_le_mul hu ht (Nat.cast_nonneg _) (by positivity))
      _ = Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) := by rw [← Real.rpow_add hYpos]
      _ ≤ Y ^ (3 * tau) := hsumTauZ
  have hNPowEq : N ^ (weightF r_wt B : ℕ) = Y ^ (zeta * (weightF r_wt B : ℝ)) := by
    rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
  have hHeqFreq : H = ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊ := by
    rw [hHeq, hNPowEq]
  have hHleN : (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ) := by
    rw [hHeq]; exact Nat.floor_le (by positivity)
  have hHleFreq : (H : ℝ) ≤ Y ^ (zeta * (weightF r_wt B : ℝ)) := by
    rw [← hNPowEq]; exact hHleN
  have hHleYv : (H : ℝ) ≤ Y ^ (v / 2) :=
    hHleFreq.trans (Real.rpow_le_rpow_of_exponent_le hY1 hzetaFreq)
  have hrowRadHi : ∀ i : OriginalPowerRowCoordinate (Fin 2) orderFin,
      originalPowerRowRadius (Fin 2) orderFin N modulus i ≤ 1 / 4 := by
    intro i
    unfold originalPowerRowRadius
    have hj : 1 ≤ originalPowerRowJ i.1 := (originalPowerRow_bounds i.1).2.1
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
  exact ⟨hXeqRho, hrhoGe1, hrhoLe, hLle2Y, hTargPos, hTargLeEta,
    hmodGe1, hmodLeN11, hmodLeTau, hposX, hposD, hUpos, hshiftLe,
    hHeqFreq, hHleN, hHleFreq, hHleYv, hrowRadHi⟩

private theorem ptii_row_and_root_prep
    {shape : LocalShape} (fixed : LocalFixed shape)
    {d s r_an r_wt B A_nat L U H : ℕ} (orderFin : Fin (d + 1) → ℕ)
    (hDeg : shape.degree = s) (hGrp : shape.groups = 2)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B) (hUpos : 0 < U) [NeZero U]
    {scale c vLow vHigh tau zeta epsilon_loc targetExp Xreal Y N pairScale rho rhoUpper modulus errExp rootExp b_sep : ℝ}
    {first second : Finset ℤ} {m1 m2 : ℤ}
    (hHdef : H = ⌊N ^ (weightF r_wt B : ℕ)⌋₊)
    (hHeqFreq : H = ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊)
    (hNeq : N = Y ^ zeta) (hXeqRho : Xreal = Y ^ rho) (hXpair : Xreal = pairScale * Y)
    (hYpos : 0 < Y) (hY1 : 1 ≤ Y) (hN1 : 1 ≤ N) (hNge2 : 2 ≤ N) (hpairPos : 0 < pairScale)
    (hfirstBd : ∀ n ∈ first, (n : ℝ) ∈ Set.Icc (pairScale / 4) (4 * pairScale))
    (hsecondBd : ∀ n ∈ second, (n : ℝ) ∈ Set.Icc (pairScale / 4) (4 * pairScale))
    (hm1Mem : m1 ∈ first) (hm2Mem : m2 ∈ second)
    (hpairGood : (m1, m2) ∉ originalPowerPairFamilyBad c d pairScale
      ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊ (Y ^ (-(tau / 10))) first second)
    (horderCol : ∀ h, orderFin h ≤ s - h.val)
    (horderLo : ∀ h, -vLow ≤ (c - (h.val : ℝ)) * rho - (orderFin h : ℝ))
    (horderHi0 : (c - ((0 : Fin (d + 1)).val : ℝ)) * rho - (orderFin 0 : ℝ) ≤ 1 - vHigh)
    (hcRhoR : c * rho ≤ (r_an : ℝ) - 3) (hsep : b_sep ≤ rho - 1)
    (hmultPos : ∀ g : Fin 2, 0 < originalPowerPairMultiplier m1 m2 g)
    (hnormMult : ∀ g : Fin 2,
      1 / 4 ≤ normalizedPowerMultiplier Xreal Y (originalPowerPairMultiplier m1 m2 g) ∧
      normalizedPowerMultiplier Xreal Y (originalPowerPairMultiplier m1 m2 g) ≤ 4)
    (hrhoGe1 : 1 ≤ rho) (hrhoUpperPos : 0 < rhoUpper)
    (hmodGe1 : 1 ≤ modulus) (hmodLeTau : modulus ≤ Y ^ (tau / 10))
    (hHleN : (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ))
    (hHleFreq : (H : ℝ) ≤ Y ^ (zeta * (weightF r_wt B : ℝ)))
    (hvLowLe : vLow ≤ zeta / 1000)
    (grid : LocalGrid fixed epsilon_loc N)
    (hTargMod : (grid.targetModulus : ℝ) ≤ N ^ targetExp)
    (hQrefLo : N ^ (epsilon_loc / 2) ≤ (localRadix fixed epsilon_loc N : ℝ))
    (hrootEq : rootExp = if s = 1 then 15 * zeta * epsilon_loc else zeta / 4)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (hER1Z : N ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper))
    (A : ℤ) (_hAdef : A = (A_nat : ℤ))
    (sample : Finset ℤ) (hSampleDef : sample = Finset.Ico A (A + (L : ℤ)))
    (hsampleOrd : ((sample : Set ℤ)).OrdConnected)
    (hsampleRange : ∀ n ∈ sample, (n : ℝ) / Y ∈ Set.Icc (1 : ℝ) 3)
    (hsampleIcc : ∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y)
    (rowData : RowCoordinates (OriginalPowerRowCoordinate (Fin 2) orderFin)
      (OriginalPowerRowLabel (Fin 2) orderFin))
    (rowRadius : OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ)
    (rowValue : ℤ → OriginalPowerRowLabel (Fin 2) orderFin → ℝ)
    (rowTarget : ℤ → OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ)
    (weight : ℤ → Fin U → ℝ)
    (hrowOrder : ∀ i, rowData.order i ≤ r_wt)
    (hrowMult : ∀ i, (rowData.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ)))
    (hrowRadLo : ∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rowRadius i)
    (hrowRadHi : ∀ i, rowRadius i ≤ 1 / 4)
    (hrowValDef : ∀ n row, rowValue n row =
      originalPowerTaylorRow c scale modulus
        (originalPowerPairMultiplier m1 m2 (originalPowerRowGroup row))
        (originalPowerRowH row) (originalPowerRowJ row) (n : ℝ))
    (hweightDef : ∀ n u, weight n u = rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val))
    (rootDatum : ℤ → LocalDatum shape)
    (hrootRet : ∀ n ∈ sample, (rootDatum n).returnModulus = 1)
    (hrootLead : ∀ n ∈ sample, ∀ g : Fin shape.groups, (rootDatum n).leading g =
      scale * (originalPowerPairMultiplier m1 m2 (Fin.cast hGrp g)) ^ c *
        powerBinomial c shape.degree * (n : ℝ) ^ (c - (shape.degree : ℝ)))
    (hRowY : ∀ (N0 X pScale mod0 rho0 : ℝ) (fst snd : Finset ℤ) (a1 a2 : ℤ)
      (ord : Fin (d + 1) → ℕ) (smp : Finset ℤ) (H0 : ℕ),
      N0 = Y ^ zeta → (H0 : ℝ) ≤ N0 ^ (weightF r_wt B : ℝ) →
      (H0 : ℝ) ≤ Y ^ (zeta * (weightF r_wt B : ℝ)) →
      X = Y ^ rho0 → X = pScale * Y → 0 < pScale →
      (∀ n ∈ fst, (n : ℝ) ∈ Set.Icc (pScale / 4) (4 * pScale)) →
      (∀ n ∈ snd, (n : ℝ) ∈ Set.Icc (pScale / 4) (4 * pScale)) →
      a1 ∈ fst → a2 ∈ snd →
      (a1, a2) ∉ originalPowerPairFamilyBad c d pScale
        ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊ (Y ^ (-(tau / 10))) fst snd →
      (∀ h, ord h ≤ s - h.val) →
      (∀ h, -vLow ≤ (c - (h.val : ℝ)) * rho0 - (ord h : ℝ)) →
      c * rho0 ≤ (r_an : ℝ) - 3 → b_sep ≤ rho0 - 1 →
      1 ≤ mod0 → mod0 ≤ Y ^ (tau / 10) →
      ((smp : Set ℤ)).OrdConnected →
      (∀ n ∈ smp, (n : ℝ) / Y ∈ Set.Icc (1 : ℝ) 3) →
      (((originalPowerRowBadCenters c scale mod0
          (fun row : OriginalPowerRowLabel (Fin 2) ord =>
            originalPowerPairMultiplier a1 a2 (originalPowerRowGroup row))
          originalPowerRowH originalPowerRowJ smp H0 (Y ^ (-tau))).card : ℝ) / Y ≤
        N0 ^ (-(10 * (weightG r_wt B : ℝ)))) ∧
      (∀ n ∈ smp,
        n ∉ originalPowerRowBadCenters c scale mod0
          (fun row : OriginalPowerRowLabel (Fin 2) ord =>
            originalPowerPairMultiplier a1 a2 (originalPowerRowGroup row))
          originalPowerRowH originalPowerRowJ smp H0 (Y ^ (-tau)) →
        Transfer.RowNonresonance
          (fun row : OriginalPowerRowLabel (Fin 2) ord =>
            originalPowerTaylorRow c scale mod0
              (originalPowerPairMultiplier a1 a2 (originalPowerRowGroup row))
              (originalPowerRowH row) (originalPowerRowJ row) (n : ℝ)) (H0 : ℝ) (Y ^ (-tau))))
    (hWtY : ∀ (rd : RowCoordinates (OriginalPowerRowCoordinate (Fin 2) orderFin)
        (OriginalPowerRowLabel (Fin 2) orderFin)),
      (∀ i, rd.order i ≤ r_wt) →
      (∀ i, (rd.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ))) →
      ∀ (rad : OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ),
      (∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rad i) →
      (∀ i, rad i ≤ 1 / 4) →
      ∀ (val : OriginalPowerRowLabel (Fin 2) orderFin → ℝ),
      Transfer.RowNonresonance val (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau)) →
      ∀ (tgt : OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ) (A0 : ℤ),
      ‖intervalMean A0 U (fun u => (rd.weight rad val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))) ∧
      ‖intervalMean A0 U (fun u => (rd.weight (fun i => 2 * rad i) val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))))
    (hRootCapY : ∀ (X rho0 : ℝ) (g0 : LocalGrid fixed epsilon_loc N)
      (mult : Fin shape.groups → ℝ) (dat : ℤ → LocalDatum shape) (smp : Finset ℤ),
      X = Y ^ rho0 → 1 ≤ rho0 →
      -(zeta / 1000) ≤ c * rho0 - (shape.degree : ℝ) →
      c * rho0 - (shape.degree : ℝ) ≤ 1 - vHigh →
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
          else N ^ (-(1 / 4 : ℝ))))
    (hOrd0Eq : orderFin ⟨0, Nat.zero_lt_succ d⟩ = s) :
    let badRow := (originalPowerRowBadCenters c scale modulus
      (fun row : OriginalPowerRowLabel (Fin 2) orderFin =>
        originalPowerPairMultiplier m1 m2 (originalPowerRowGroup row))
      originalPowerRowH originalPowerRowJ sample H (Y ^ (-tau))).image (fun z => (z - A).toNat)
    let badRoot := (powerRootBadCenters grid rootDatum sample).image (fun z => (z - A).toNat)
    ((Finset.range L ∩ badRow).card : ℝ) ≤ 1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) ∧
    (∀ n ∈ Finset.range L, n ∉ badRow →
      Transfer.RowNonresonance (rowValue (A + (n : ℤ))) (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau))) ∧
    (∀ n ∈ Finset.range L, n ∉ badRow → Drawing.weightMean (weight (A + (n : ℤ))) ≤ 2) ∧
    (badRoot.card : ℝ) / Y ≤ Y ^ (-errExp * rhoUpper) := by
  have _ := hHeqFreq
  have hRowRes := hRowY N Xreal pairScale modulus rho first second m1 m2 orderFin sample H
    hNeq (by rw [Real.rpow_natCast]; exact hHleN) hHleFreq hXeqRho hXpair hpairPos
    hfirstBd hsecondBd hm1Mem hm2Mem hpairGood horderCol horderLo hcRhoR hsep
    hmodGe1 hmodLeTau hsampleOrd hsampleRange
  let badRowZ := originalPowerRowBadCenters c scale modulus
    (fun row : OriginalPowerRowLabel (Fin 2) orderFin =>
      originalPowerPairMultiplier m1 m2 (originalPowerRowGroup row))
    originalPowerRowH originalPowerRowJ sample H (Y ^ (-tau))
  let badRow := badRowZ.image (fun z => (z - A).toNat)
  have hbadRowCard : ((Finset.range L ∩ badRow).card : ℝ) ≤
      1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) := by
    have hcardLe : (Finset.range L ∩ badRow).card ≤ badRowZ.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    calc ((Finset.range L ∩ badRow).card : ℝ)
        ≤ (badRowZ.card : ℝ) := by exact_mod_cast hcardLe
      _ = ((badRowZ.card : ℝ) / Y) * Y := (div_mul_cancel₀ _ hYpos.ne').symm
      _ ≤ N ^ (-(10 * (weightG r_wt B : ℝ))) * Y := mul_le_mul_of_nonneg_right hRowRes.1 hYpos.le
      _ = 1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) := by ring
  have hRowGood : ∀ n ∈ Finset.range L, n ∉ badRow →
      Transfer.RowNonresonance (rowValue (A + (n : ℤ))) (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau)) := by
    intro n hn hnbad
    have hmemS : A + (n : ℤ) ∈ sample := by
      rw [hSampleDef]; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
    have hnotZ : A + (n : ℤ) ∉ badRowZ := fun hz =>
      hnbad (Finset.mem_image.mpr ⟨A + (n : ℤ), hz, by omega⟩)
    have hnr0 := hRowRes.2 (A + (n : ℤ)) hmemS hnotZ
    have hvalEq : (fun row : OriginalPowerRowLabel (Fin 2) orderFin =>
        originalPowerTaylorRow c scale modulus
          (originalPowerPairMultiplier m1 m2 (originalPowerRowGroup row))
          (originalPowerRowH row) (originalPowerRowJ row) ((A + (n : ℤ) : ℤ) : ℝ)) =
        rowValue (A + (n : ℤ)) := funext fun row => (hrowValDef (A + (n : ℤ)) row).symm
    rw [hvalEq] at hnr0
    rw [Real.rpow_natCast]
    rw [hHdef] at hnr0
    exact rowNonresonance_of_floor (by positivity) hnr0
  have hweightMeanLe : ∀ n ∈ Finset.range L, n ∉ badRow →
      Drawing.weightMean (weight (A + (n : ℤ))) ≤ 2 := by
    intro n hn hnbad
    have hwm := (hWtY rowData hrowOrder hrowMult rowRadius hrowRadLo hrowRadHi
      (rowValue (A + (n : ℤ))) (hRowGood n hn hnbad) (rowTarget (A + (n : ℤ))) 1).1
    have hG1 : (1 / 10 : ℝ) ≤ (weightG r_wt B : ℝ) := by
      have hGpos : 0 < weightG r_wt B := (weight_parameters_pos hrWt1 hBge).2.1
      have : (1 : ℝ) ≤ (weightG r_wt B : ℝ) := by exact_mod_cast hGpos
      linarith
    have hfun : weight (A + (n : ℤ)) =
        fun u => rowData.weight rowRadius (rowValue (A + (n : ℤ))) (rowTarget (A + (n : ℤ))) (1 + u.val) :=
      funext (hweightDef (A + (n : ℤ)))
    rw [hfun]
    exact weightMean_drawWeight_le_two rowData rowRadius (rowValue (A + (n : ℤ)))
      (rowTarget (A + (n : ℤ))) hUpos hNge2 hG1 hwm
  let badRootZ := powerRootBadCenters grid rootDatum sample
  let badRoot := badRootZ.image (fun z => (z - A).toNat)
  have hbadRootCard : (badRoot.card : ℝ) / Y ≤ Y ^ (-errExp * rhoUpper) := by
    have hleZ : (badRoot.card : ℝ) ≤ (badRootZ.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have h0Lo : -(zeta / 1000) ≤ c * rho - (shape.degree : ℝ) := by
      have hlo := horderLo ⟨0, Nat.zero_lt_succ d⟩
      simp only [Fin.val_mk, Nat.cast_zero, sub_zero, hOrd0Eq] at hlo
      rw [hDeg]; linarith [hlo, hvLowLe]
    have h0Hi : c * rho - (shape.degree : ℝ) ≤ 1 - vHigh := by
      change (c - ((0 : ℕ) : ℝ)) * rho - (orderFin ⟨0, Nat.zero_lt_succ d⟩ : ℝ) ≤ 1 - vHigh at horderHi0
      simp only [Nat.cast_zero, sub_zero, hOrd0Eq] at horderHi0
      rw [hDeg]; exact horderHi0
    have hrootBound := hRootCapY Xreal rho grid
      (fun g => originalPowerPairMultiplier m1 m2 (Fin.cast hGrp g))
      rootDatum sample hXeqRho hrhoGe1 h0Lo h0Hi hTargMod
      (fun g => ⟨hmultPos _, (hnormMult _).1, (hnormMult _).2⟩)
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

private theorem ptii_translation_bound
    {d r_wt B : ℕ} {orderFin : Fin (d + 1) → ℕ}
    {scale c v tau zeta Xreal Y N rho modulus : ℝ}
    {m1 m2 : ℤ} {omega : Fin 2 → ℝ}
    {A_nat L U Z T : ℕ} {A : ℤ} (hAdef : A = (A_nat : ℤ))
    (inner : FiniteLaw (Fin Z × Fin T)) [NeZero U]
    (rowData : RowCoordinates (OriginalPowerRowCoordinate (Fin 2) orderFin)
      (OriginalPowerRowLabel (Fin 2) orderFin))
    (rowRadius : OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ)
    (rowValue : ℤ → OriginalPowerRowLabel (Fin 2) orderFin → ℝ)
    (rowTarget : ℤ → OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ)
    (weight : ℤ → Fin U → ℝ) (badRow : Finset ℕ) (shift : Fin U → Fin Z × Fin T → ℤ)
    (hNeq : N = Y ^ zeta) (hXeqRho : Xreal = Y ^ rho)
    (hYpos : 0 < Y) (hN1 : 1 ≤ N) (hmodPos : 0 < modulus)
    (hmultPos : ∀ g : Fin 2, 0 < originalPowerPairMultiplier m1 m2 g)
    (hnormMult : ∀ g : Fin 2,
      1 / 4 ≤ normalizedPowerMultiplier Xreal Y (originalPowerPairMultiplier m1 m2 g) ∧
      normalizedPowerMultiplier Xreal Y (originalPowerPairMultiplier m1 m2 g) ≤ 4)
    (hUpper : ∀ h : Fin (d + 1), (c - (h.val : ℝ)) * rho - (orderFin h : ℝ) ≤ 1 - v)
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
    (hrowDataDef : rowData = originalPowerRowCoordinates (Fin 2) orderFin)
    (hrowRadDef : rowRadius = originalPowerRowRadius (Fin 2) orderFin N modulus)
    (hrowValDef : rowValue = fun (n : ℤ) => originalPowerRowValue (Group := Fin 2) orderFin
      c scale modulus (originalPowerPairMultiplier m1 m2) (n : ℝ))
    (hrowTgtDef : rowTarget = fun _ => originalPowerRowTarget (Group := Fin 2) orderFin
      modulus omega)
    (hweightDef : ∀ n u, weight n u = rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val))
    (hTransY : ∀ (U0 : ℕ) [NeZero U0], U0 = ⌊Y ^ (2 * tau)⌋₊ →
      ∀ (aux : FiniteLaw Unit)
        (rd : RowCoordinates (OriginalPowerRowCoordinate (Fin 2) orderFin)
          (OriginalPowerRowLabel (Fin 2) orderFin)),
      (∀ i, rd.order i ≤ r_wt) →
      (∀ i, (rd.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ))) →
      ∀ (rad : OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ),
      (∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rad i) →
      (∀ i, rad i ≤ 1 / 4) →
      ∀ (val : ℤ → OriginalPowerRowLabel (Fin 2) orderFin → ℝ)
        (tgt : ℤ → OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ)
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
    (hMoveY : ∀ (X rho0 mod0 : ℝ) (mult om : Fin 2 → ℝ) (center x t u : ℤ),
      X = Y ^ rho0 → 0 < mod0 →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X Y (mult g) ∧
        normalizedPowerMultiplier X Y (mult g) ≤ 4) →
      (∀ h : Fin (d + 1), (c - (h.val : ℝ)) * rho0 - (orderFin h : ℝ) ≤ 1 - v) →
      (Y ≤ (center : ℝ) ∧ (center : ℝ) ≤ 3 * Y) →
      (Y ≤ ((center + (x + u * t) : ℤ) : ℝ) ∧ ((center + (x + u * t) : ℤ) : ℝ) ≤ 3 * Y) →
      |(x : ℝ)| ≤ N ^ (2 : ℕ) → |(t : ℝ)| ≤ N ^ (2 : ℕ) →
      |(u : ℝ)| ≤ Y ^ (2 * tau) → |((x + u * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) →
      originalPowerRowWeight orderFin c scale N mod0 mult (center : ℝ) om u ≠ 0 ∨
        originalPowerRowWeight orderFin c scale N mod0 mult ((center + (x + u * t) : ℤ) : ℝ) om u ≠ 0 →
      ∀ coord : OriginalPowerRowCoordinate (Fin 2) orderFin,
      ‖(originalPowerRowCoordinates (Fin 2) orderFin).coordinate
          (originalPowerRowValue orderFin c scale mod0 mult ((center + (x + u * t) : ℤ) : ℝ))
          (originalPowerRowTarget orderFin mod0 om) u coord -
        (originalPowerRowCoordinates (Fin 2) orderFin).coordinate
          (originalPowerRowValue orderFin c scale mod0 mult (center : ℝ))
          (originalPowerRowTarget orderFin mod0 om) u coord‖ ≤
        1 * N ^ (-3 : ℝ) *
          originalPowerRowRadius (Fin 2) orderFin N mod0 coord)
    (F : ℤ → ℂ) (hF : ∀ z : ℤ, ‖F z‖ ≤ 1) :
    ‖(Complex.ofReal Y)⁻¹ * intervalSum A L F -
      (Complex.ofReal Y)⁻¹ * intervalSum A L (fun n =>
        ((FiniteLaw.uniform (Fin U)).prod inner).complex (fun p =>
          (weight n p.1 : ℂ) * F (n + shift p.1 p.2)))‖ ≤ N ^ (-(1 : ℝ)) := by
  have _ := hNeq
  have hAcast : (A : ℝ) = (A_nat : ℝ) := by rw [hAdef]; simp
  have hw' : ∀ n u, (weight n u : ℂ) = (rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val) : ℂ) :=
    fun n u => by rw [hweightDef n u]
  simp_rw [hw']
  apply common_weight_translation_average_inner rowData rowRadius rowValue rowTarget inner Y A L shift F
  intro xt
  apply hTransY U hUeq (FiniteLaw.uniform Unit) rowData hrowOrder hrowMult
    rowRadius hrowRadLo hrowRadHi rowValue rowTarget A L hLle2Y badRow hbadRowCard hRowGood
    (fun p => shift p.1 xt) (fun p => hshiftLe p.1 xt) ?_ F hF
  intro n hn p hsupp coord
  have hnLt : n < L := Finset.mem_range.mp hn
  have hcenter0 := hInRange (A_nat + n) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  push_cast at hcenter0
  have hcenter : Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
    constructor <;> (push_cast; linarith [hcenter0.1, hcenter0.2, hAcast])
  have hshiftAbs : |((shift p.1 xt : ℤ) : ℝ)| ≤ Y ^ (3 * tau) := by
    rw [show |(shift p.1 xt : ℝ)| = ((shift p.1 xt).natAbs : ℝ) by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
    exact hshiftLe p.1 xt
  have hshifted : Y ≤ ((A + (n : ℤ) + shift p.1 xt : ℤ) : ℝ) ∧
      ((A + (n : ℤ) + shift p.1 xt : ℤ) : ℝ) ≤ 3 * Y := by
    have hlow : (0 : ℝ) ≤ (shift p.1 xt : ℝ) := by
      rw [hshiftDef p.1 xt]; positivity
    have hhi := (abs_le.mp hshiftAbs).2
    constructor
    · rw [Int.cast_add]; linarith [hcenter.1, hlow]
    · rw [Int.cast_add]; push_cast; linarith [hcenter0.2, hAcast, hhi, h3tauLeZ]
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
      have hnat : ((1 + p.1.val : ℕ) : ℝ) ≤ (U : ℝ) := by
        exact_mod_cast (show 1 + p.1.val ≤ U by have := p.1.isLt; omega)
      push_cast at hnat ⊢; exact hnat
    exact h1.trans hUle
  have hmv := hMoveY Xreal rho modulus (originalPowerPairMultiplier m1 m2) omega
    (A + (n : ℤ)) (xt.1.val : ℤ) (xt.2.val : ℤ) (1 + p.1.val : ℤ)
    hXeqRho hmodPos (fun g => ⟨hmultPos g, (hnormMult g).1, (hnormMult g).2⟩)
    hUpper hcenter
    (by rw [← hshiftDef p.1 xt]; exact hshifted)
    hxLe htLe huLe
    (by rw [show ((xt.1.val : ℤ) + (1 + (p.1.val : ℤ)) * (xt.2.val : ℤ)) = shift p.1 xt from
      (hshiftDef p.1 xt).symm]; exact hshiftAbs)
    (by
      rw [hrowDataDef, hrowRadDef, hrowValDef, hrowTgtDef] at hsupp
      simpa only [RowCoordinates.drawWeight, originalPowerRowWeight, hshiftDef, add_assoc] using hsupp)
    coord
  rw [hrowDataDef, hrowRadDef, hrowValDef, hrowTgtDef]
  simpa only [hshiftDef, add_assoc] using hmv

private theorem ptii_offset_tests
    {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon_loc N Y Xreal rho c scale : ℝ)
    (d : ℕ) (order : ℕ → ℕ) (maxOrder : ℕ)
    (mult : Fin shape.groups → ℕ) (posLabel : LocalLabel shape → ℕ)
    (hRetMult : ∀ label ∈ fixed.retained, label.1 = fixed.reference.1)
    (hRetBase : ∀ label ∈ fixed.retained, label.2.1 = fixed.reference.2.1)
    (hinj_pos : ∀ (g : Fin shape.groups) (a : Fin shape.baseCount) (j₁ j₂ : Fin (shape.positionCount a)),
      posLabel ⟨g, a, j₁⟩ = posLabel ⟨g, a, j₂⟩ → j₁ = j₂)
    (grid : LocalGrid fixed epsilon_loc N)
    (A : ℤ) (A_nat L U Z : ℕ)
    (bad : Finset ℕ) (weight : ℤ → Fin U → ℝ) (hweightNn : ∀ n u, 0 ≤ weight n u)
    (datum : Fin L → Fin U → LocalDatum shape)
    (tau zeta gain_taylor epsilon_in eta tau_arc rhoUpper gap : ℝ) (r_an : ℕ)
    (hYpos : 0 < Y) (hY1 : 1 ≤ Y) (hUpos : 0 < U) (hZpos : 0 < Z) (hLpos : 0 < L)
    (hZeq : Z = localOuterLength N) (hNeq : N = Y ^ zeta) (hAdef : A = (A_nat : ℤ))
    (hXeqRho : Xreal = Y ^ rho) (hrhoGe1 : 1 ≤ rho) (hrhoLe : rho ≤ rhoUpper)
    (hmultPos : ∀ g, 0 < (mult g : ℝ))
    (hnormMult : ∀ g, 1 / 4 ≤ normalizedPowerMultiplier Xreal Y (mult g : ℝ) ∧
      normalizedPowerMultiplier Xreal Y (mult g : ℝ) ≤ 4)
    (horderLe : ∀ h ≤ d, order h ≤ maxOrder)
    (hgap : ∀ h ≤ d, (c - (h : ℝ)) * rho - (order h : ℝ) ≤ 1 - gap)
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
      powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
        (mult label.1 : ℝ) (posLabel label : ℝ))
    (harcZ : 16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
      6 * Y ^ (-(3 * zeta * epsilon_loc)))
    (hTayY : ∀ (X rho0 mult0 center pos z : ℝ) (ord : ℕ → ℕ),
      X = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult0 →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult0 →
      normalizedPowerMultiplier X Y mult0 ≤ 4 →
      (∀ h ≤ d, ord h ≤ maxOrder) →
      (∀ h ≤ d, (c - (h : ℝ)) * rho0 - (ord h : ℝ) ≤ 1 - gap) →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult0 * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIIPolynomial c scale d ord center mult0 pos)| ≤
        Y ^ (-gain_taylor))
    (hArcY : ∀ (X rho0 mult0 : ℝ) (pos ref Q Dh : ℕ) (A0 : ℤ) (L0 : ℕ) (I : CircleArc),
      X = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult0 →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult0 →
      normalizedPowerMultiplier X Y mult0 ≤ 4 →
      (pos : ℝ) ≤ X ^ epsilon_in → (ref : ℝ) ≤ X ^ epsilon_in → pos ≠ ref →
      1 ≤ Q → (Q : ℝ) ^ Dh ≤ X ^ eta → Y ≤ (A0 : ℝ) →
      (A0 : ℝ) + (L0 : ℝ) ≤ 3 * Y →
      ((Finset.univ.filter (fun p : Fin L0 =>
        I.contains (originalRetainedPowerPhase c scale mult0 ((Q : ℝ) ^ Dh) pos ref
          ((A0 + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) / Y ≤
        (L0 : ℝ) / Y * I.length +
          powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc)) :
    LocalOffsetTests grid
      (originalPairData (originalIntervalMass Y bad)
        (originalIntervalMass_nonneg hYpos.le bad)
        (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum) := by
  let multRef : ℕ := mult fixed.reference.1
  have hmultRefPos : 0 < (multRef : ℝ) := hmultPos fixed.reference.1
  have hnormRef := hnormMult fixed.reference.1
  let retainedPhase : LocalLabel shape → ℤ → ℝ := fun label z =>
    originalRetainedPowerPhase c scale (multRef : ℝ) (grid.targetModulus : ℝ)
      (posLabel label) (posLabel fixed.reference) (z : ℝ)
  have hTargPosR : (1 : ℝ) ≤ (grid.targetModulus : ℝ) := by exact_mod_cast hTargPos
  have hTargCast : (localRadix fixed epsilon_loc N : ℝ) ^ grid.retainedHeight =
      (grid.targetModulus : ℝ) := by
    change (localRadix fixed epsilon_loc N : ℝ) ^ grid.retainedHeight =
      ((localRadix fixed epsilon_loc N ^ grid.retainedHeight : ℕ) : ℝ)
    rw [Nat.cast_pow]
  have hAcast : (A : ℝ) = (A_nat : ℝ) := by rw [hAdef]; simp
  exact power_localOffsetTests_of_arc_count fixed grid hYpos hUpos
    (show 0 ≤ 2 * Y ^ (-gain_taylor) by positivity)
    bad weight hweightNn A hweightMeanLe datum retainedPhase
    (fun label hmem _ n _ u x => by
      have hg : label.1 = fixed.reference.1 := hRetMult label hmem
      have hcenter0 := hInRange (A_nat + n.val) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      push_cast at hcenter0
      have hcenter : Y ≤ ((A + (n.val : ℤ) : ℤ) : ℝ) ∧ ((A + (n.val : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
        constructor <;> (push_cast; linarith [hcenter0.1, hcenter0.2, hAcast])
      have hxLe : |(x.val : ℝ)| ≤ Y ^ (3 * tau) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        calc (x.val : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (show x.val ≤ Z by rw [hZeq]; exact x.isLt.le)
          _ ≤ N ^ (2 : ℕ) := hOutHi
          _ = Y ^ (2 * zeta) := by
              rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
          _ ≤ Y ^ (3 * tau) := Real.rpow_le_rpow_of_exponent_le hY1 h2zetaTau
      have h1 := hTayY Xreal rho (multRef : ℝ) ((A + (n.val : ℤ) : ℤ) : ℝ) (posLabel label : ℝ)
        (x.val : ℝ) order hXeqRho hrhoGe1 hrhoLe hmultRefPos hnormRef.1 hnormRef.2
        horderLe hgap hcenter.1 hcenter.2
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label) hxLe
      have h2 := hTayY Xreal rho (multRef : ℝ) ((A + (n.val : ℤ) : ℤ) : ℝ)
        (posLabel fixed.reference : ℝ) (x.val : ℝ) order hXeqRho hrhoGe1 hrhoLe hmultRefPos
        hnormRef.1 hnormRef.2 horderLe hgap hcenter.1 hcenter.2
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX fixed.reference) hxLe
      have hsumEq : ((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ) = ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [hpolyEq n u label, hpolyEq n u fixed.reference, hg]
      have hretEq : retainedPhase label (A + (x.val : ℤ) + (n.val : ℤ)) =
          (scale * ((multRef : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel label : ℝ)) ^ c -
            scale * ((multRef : ℝ) * ((A + (x.val : ℤ) + (n.val : ℤ) : ℤ) : ℝ) + (posLabel fixed.reference : ℝ)) ^ c) /
            (grid.targetModulus : ℝ) := by
        dsimp only [retainedPhase, originalRetainedPowerPhase]; ring
      rw [hretEq]
      have hmultRefEq : mult fixed.reference.1 = multRef := rfl
      rw [hmultRefEq, ← hsumEq, ← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (grid.targetModulus : ℝ))]
      have hdiffEq :
          ((powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
              (multRef : ℝ) (posLabel label : ℝ)).eval (x.val : ℝ) -
            (powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
              (multRef : ℝ) (posLabel fixed.reference : ℝ)).eval (x.val : ℝ)) -
          (scale * ((multRef : ℝ) * (((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ)) + (posLabel label : ℝ)) ^ c -
            scale * ((multRef : ℝ) * (((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ)) + (posLabel fixed.reference : ℝ)) ^ c) =
          ((powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
              (multRef : ℝ) (posLabel label : ℝ)).eval (x.val : ℝ) -
            scale * ((multRef : ℝ) * (((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ)) + (posLabel label : ℝ)) ^ c) -
          ((powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
              (multRef : ℝ) (posLabel fixed.reference : ℝ)).eval (x.val : ℝ) -
            scale * ((multRef : ℝ) * (((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ)) + (posLabel fixed.reference : ℝ)) ^ c) := by ring
      rw [hdiffEq]
      calc _ ≤ |(powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
                (multRef : ℝ) (posLabel label : ℝ)).eval (x.val : ℝ) -
              scale * ((multRef : ℝ) * (((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ)) + (posLabel label : ℝ)) ^ c -
            ((powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
                (multRef : ℝ) (posLabel fixed.reference : ℝ)).eval (x.val : ℝ) -
              scale * ((multRef : ℝ) * (((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ)) + (posLabel fixed.reference : ℝ)) ^ c)| :=
            div_le_self (abs_nonneg _) hTargPosR
        _ ≤ |(powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
                (multRef : ℝ) (posLabel label : ℝ)).eval (x.val : ℝ) -
              scale * ((multRef : ℝ) * (((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ)) + (posLabel label : ℝ)) ^ c| +
            |(powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
                (multRef : ℝ) (posLabel fixed.reference : ℝ)).eval (x.val : ℝ) -
              scale * ((multRef : ℝ) * (((A + (n.val : ℤ) : ℤ) : ℝ) + (x.val : ℝ)) + (posLabel fixed.reference : ℝ)) ^ c| :=
            abs_sub _ _
        _ ≤ Y ^ (-gain_taylor) + Y ^ (-gain_taylor) :=
            add_le_add (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        _ = 2 * Y ^ (-gain_taylor) := by ring)
    (by omega)
    (fun label hmem hne x I => by
      have hposNe : posLabel label ≠ posLabel fixed.reference := by
        intro heq; apply hne
        have hgrp := hRetMult label hmem
        have hbase := hRetBase label hmem
        rcases label with ⟨g, ⟨b0, j⟩⟩
        rcases hrf : fixed.reference with ⟨g0, ⟨b1, j0⟩⟩
        simp only [hrf] at hgrp hbase heq
        subst hgrp; subst hbase
        have hj : j = j0 := hinj_pos _ _ j j0 heq
        subst hj; rfl
      have hALo : Y ≤ ((A + (x.val : ℤ) : ℤ) : ℝ) := by
        have h1 := (hInRange A_nat (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
        have hnn : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
        push_cast; linarith [h1, hAcast, hnn]
      have hAHi : ((A + (x.val : ℤ) : ℤ) : ℝ) + (L : ℝ) ≤ 3 * Y := by
        have hlast := (hInRange (A_nat + L - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
        have hcast : ((A_nat + L - 1 : ℕ) : ℝ) = (A_nat : ℝ) + (L : ℝ) - 1 := by
          have : 1 ≤ A_nat + L := by omega
          push_cast [this]; ring
        have hxHi : (x.val : ℝ) ≤ Y ^ (2 * zeta) := by
          calc (x.val : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (show x.val ≤ Z by rw [hZeq]; exact x.isLt.le)
            _ ≤ N ^ (2 : ℕ) := hOutHi
            _ = Y ^ (2 * zeta) := by
                rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
        push_cast; linarith [hlast, hcast, hxHi, h2zeta1Z, hAcast]
      have hcnt := hArcY Xreal rho (multRef : ℝ) (posLabel label) (posLabel fixed.reference)
        (localRadix fixed epsilon_loc N) grid.retainedHeight (A + (x.val : ℤ)) L I
        hXeqRho hrhoGe1 hrhoLe hmultRefPos hnormRef.1 hnormRef.2
        (hposX label) (hposX fixed.reference) hposNe (by omega)
        (hTargCast.le.trans hTargLeEta) hALo hAHi
      rw [hTargCast] at hcnt
      have hLdiv : (L : ℝ) / Y ≤ 2 := (div_le_iff₀ hYpos).mpr hLle2Y
      calc _ ≤ (L : ℝ) / Y * I.length + powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) := hcnt
        _ ≤ 2 * I.length + powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) := by
            nlinarith only [hLdiv, I.length_nonneg])
    (by
      have h1 : (localRadix fixed epsilon_loc N : ℝ) ^ 3 ≤ Y ^ (3 * zeta * epsilon_loc) :=
        calc (localRadix fixed epsilon_loc N : ℝ) ^ 3
            ≤ (N ^ epsilon_loc) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQrefHi 3
          _ = Y ^ (3 * zeta * epsilon_loc) := by
                rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le,
                  ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
      have h2 : Y ^ (-(3 * zeta * epsilon_loc)) ≤
          ((localRadix fixed epsilon_loc N : ℝ) ^ 3)⁻¹ := by
        rw [Real.rpow_neg hYpos.le]
        exact inv_anti₀ (by exact_mod_cast Nat.pow_pos (by omega : 0 < localRadix fixed epsilon_loc N)) h1
      rw [hFixedOff]; linarith [harcZ, h2])
    (by rw [hFixedOff]; norm_num)

private theorem ptii_piece_localHypotheses
    {shape : LocalShape} (fixed : LocalFixed shape)
    {d : ℕ} (order : ℕ → ℕ) (orderFin : Fin (d + 1) → ℕ)
    (hordDef : orderFin = fun h => order h.val)
    {epsilon_loc N Y c scale : ℝ}
    (grid : LocalGrid fixed epsilon_loc N)
    (hFixedMass : fixed.massBound = 6)
    (hYpos : 0 < Y) (hN1 : 1 ≤ N)
    {A_nat L U : ℕ} (hLle2Y : (L : ℝ) ≤ 2 * Y)
    (A : ℤ) (_hAdef : A = (A_nat : ℤ))
    (sample : Finset ℤ) (hSampleDef : sample = Finset.Ico A (A + (L : ℤ)))
    (badRow badRoot : Finset ℕ) (badRootZ : Finset ℤ)
    (hbadRootDef : badRoot = badRootZ.image (fun z => (z - A).toNat))
    (weight : ℤ → Fin U → ℝ) (hweightNn : ∀ n u, 0 ≤ weight n u)
    (hweightMeanLe : ∀ n ∈ Finset.range L, n ∉ badRow →
      Drawing.weightMean (weight (A + (n : ℤ))) ≤ 2)
    (datum : Fin L → Fin U → LocalDatum shape) (rootDatum : ℤ → LocalDatum shape)
    (hbadRootZDef : badRootZ = powerRootBadCenters grid rootDatum sample)
    (slope : Fin shape.groups → ℝ)
    (mult : Fin shape.groups → ℕ) (posLabel : LocalLabel shape → ℕ)
    (hposD : ∀ label, (posLabel label : ℝ) ^ d ≤ N)
    (hdatumMod : ∀ n u, (datum n u).returnModulus = 1)
    (hrootMod : ∀ z, (rootDatum z).returnModulus = 1)
    (hleadEq : ∀ n u z g, z = A + (n.val : ℤ) → z ∈ sample →
      (rootDatum z).leading g = (datum n u).leading g)
    (hstepEq : ∀ n u, ((datum n u).step : ℤ) = (1 + u.val : ℤ))
    (hpolyEq : ∀ n u label, (datum n u).polynomial label =
      powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
        (mult label.1 : ℝ) (posLabel label : ℝ))
    (hwtEq : ∀ n u, weight n u =
      originalPowerRowWeight (Group := Fin shape.groups) orderFin c scale
        N (grid.commonModulus : ℝ) (fun g => (mult g : ℝ)) (n : ℝ) slope (1 + u.val : ℤ))
    (hSlopeAll : ∀ count (d0 : LocalData shape count), LocalSlopeTests grid d0 (fun _ _ label => slope label.1))
    (hAffAll : ∀ (g0 : LocalGrid fixed epsilon_loc N) {count : ℕ}
      (d0 : LocalData shape count) (sl : Fin shape.groups → ℝ)
      (center : Fin count → ℝ) (multiplier : Fin count → Fin shape.groups → ℝ)
      (pos : LocalLabel shape → ℕ),
      (∀ label, (pos label : ℝ) ^ d ≤ N) →
      (∀ index, 0 < d0.mass index →
        originalPowerRowWeight (Group := Fin shape.groups)
          (fun h : Fin (d + 1) => order h.val) c scale N
          (g0.commonModulus : ℝ) (multiplier index) (center index) sl
          ((d0.datum index).step : ℤ) ≠ 0 ∧
        ∀ label, (d0.datum index).polynomial label =
          powerTypeIIPolynomial c scale d order (center index)
            (multiplier index label.1) (pos label : ℝ)) →
      LocalAffineForm g0 d0 (fun _ _ label => sl label.1))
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
      ((pairData.datum index).returnModulus : ℝ) ≤ N.rpow (19 / 25) ∧
        LocalRootTests grid (pairData.datum index) := by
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
  have hAff : LocalAffineForm grid pairData (fun _ _ label => slope label.1) :=
    hAffAll grid pairData slope
      (fun index => ((A + (originalPairEnumeration L U index).1.val : ℤ) : ℝ))
      (fun _ g => (mult g : ℝ)) posLabel hposD
      (fun index hmass => by
        let p := originalPairEnumeration L U index
        have hsupp : weight (A + (p.1.val : ℤ)) p.2 ≠ 0 := by
          intro h0
          have hzero : pairData.mass index = 0 := by
            change originalIntervalMass Y (badRow ∪ badRoot) p.1 *
              weight (A + (p.1.val : ℤ)) p.2 / (U : ℝ) = 0
            rw [h0, mul_zero, zero_div]
          linarith
        refine ⟨?_, fun label => hpolyEq p.1 p.2 label⟩
        change originalPowerRowWeight (Group := Fin shape.groups)
          (fun h : Fin (d + 1) => order h.val) c scale N
          (grid.commonModulus : ℝ) (fun g => (mult g : ℝ)) ((A + (p.1.val : ℤ) : ℤ) : ℝ) slope
          ((datum p.1 p.2).step : ℤ) ≠ 0
        rw [← hordDef, hstepEq p.1 p.2, ← hwtEq (A + (p.1.val : ℤ)) p.2]
        exact hsupp)
  exact ⟨hMass, hRoots, ⟨fun _ _ label => slope label.1, hAff, hSlopeAll _ pairData⟩, hOffset⟩

/-- Auxiliary lemma proving `Automata.originalAutomaticFloorBounds` for Type-II power
inputs. -/
private theorem ptii_piece_floorBounds
    {q : ℕ} {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q (.power scale c hscale hc hnonint) positions twistDegree)
    {X scalePower : ℝ} {first second : ℕ} {twist : ℝ[X]}
    (cfg : WindowConfiguration template X scalePower 2 first second twist)
    {d maxOrder : ℕ} (order : ℕ → ℕ)
    {Y rho rhoUpper tau zeta gain_taylor epsilon_in epsilon windowLen vHigh : ℝ}
    {A_nat L U : ℕ} {A : ℤ} (hAdef : A = (A_nat : ℤ))
    (hcount : cfg.count = Fintype.card (Fin L × Fin U))
    (hcenterEq : ∀ idx, cfg.center idx = A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ))
    (hstepEq : ∀ idx, ((cfg.data.datum idx).step : ℤ) = (1 + (originalPairEnumeration L U (Fin.cast hcount idx)).2.val : ℤ))
    (hpolyEq : ∀ idx label, (cfg.data.datum idx).polynomial label =
      powerTypeIIPolynomial c scale d order (cfg.center idx : ℝ)
        (cfg.multiplier label.1 : ℝ) (template.position label.2.1 label.2.2 : ℝ))
    (hFixedWin : template.fixed.windowLength = windowLen)
    (hX1 : 1 ≤ X) (hYpos : 0 < Y) (hY1 : 1 ≤ Y)
    (hXeqRho : X = Y ^ rho) (hrhoGe1 : 1 ≤ rho) (hrhoLe : rho ≤ rhoUpper)
    (hNeq : cfg.scale = Y ^ zeta)
    (hmultPos : ∀ g, 0 < (cfg.multiplier g : ℝ))
    (hnormMult : ∀ g, 1 / 4 ≤ normalizedPowerMultiplier X Y (cfg.multiplier g : ℝ) ∧
      normalizedPowerMultiplier X Y (cfg.multiplier g : ℝ) ≤ 4)
    (horderLe : ∀ h ≤ d, order h ≤ maxOrder)
    (hgap : ∀ h ≤ d, (c - (h : ℝ)) * rho - (order h : ℝ) ≤ 1 - vHigh)
    (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hshiftLe : ∀ (u : Fin U) (xt : Fin (localOuterLength cfg.scale) ×
        Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau))
    (h3tauHalf : Y ^ (3 * tau) ≤ Y / 2)
    (hposX : ∀ label : LocalLabel template.shape, (template.position label.2.1 label.2.2 : ℝ) ≤ X ^ epsilon_in)
    (hepsInLe1 : epsilon_in ≤ 1) (hepsLe1 : epsilon ≤ 1)
    (hscZ : scale * (13 : ℝ) ^ c ≤ Y ^ (2 : ℝ))
    (htayHalf : Y ^ (-gain_taylor) ≤ 1 / 2)
    (hlow1 : 1 ≤ scale * (Y / 2) ^ c)
    (hwinRoom : Y ^ (2 + c * rhoUpper) + 2 ≤ Y ^ (zeta * windowLen))
    (hUpH : ∀ a, cfg.scale ^ template.fixed.windowLength ≤
      (localBaseRadix template.fixed (localEpsilon template.fixed) cfg.scale a : ℝ) ^
        localUpperHeight template.fixed (localEpsilon template.fixed) cfg.scale a)
    (hTayY : ∀ (X0 rho0 mult0 center pos z : ℝ) (ord : ℕ → ℕ),
      X0 = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult0 →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult0 →
      normalizedPowerMultiplier X0 Y mult0 ≤ 4 →
      (∀ h ≤ d, ord h ≤ maxOrder) →
      (∀ h ≤ d, (c - (h : ℝ)) * rho0 - (ord h : ℝ) ≤ 1 - vHigh) →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X0 ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult0 * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIIPolynomial c scale d ord center mult0 pos)| ≤
        Y ^ (-gain_taylor)) :
    Automata.originalAutomaticFloorBounds cfg := by
  have _ := hepsLe1
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  intro idx x t label
  let p := originalPairEnumeration L U (Fin.cast hcount idx)
  let sh : ℤ := (x.val : ℤ) + (1 + p.2.val : ℤ) * (t.val : ℤ)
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
    have hst : ((cfg.data.datum idx).step : ℝ) = (1 + (p.2.val : ℝ)) := by
      have := congrArg (Int.cast : ℤ → ℝ) (hstepEq idx)
      push_cast at this; exact this
    rw [hst]; dsimp only [sh]; push_cast; ring
  have hargLo : Y / 2 ≤ (cfg.center idx : ℝ) + (sh : ℝ) := by
    linarith [(abs_le.mp hzAbs).1, h3tauHalf, hcenter.1]
  have hargHi : (cfg.center idx : ℝ) + (sh : ℝ) ≤ 3 * Y := by
    linarith [(abs_le.mp hzAbs).2, h3tauHalf, hcenter.2, hcenter0.2,
      (by rw [hcenterEq idx, hAdef]; push_cast; ring :
        (cfg.center idx : ℝ) = (A_nat : ℝ) + (p.1.val : ℝ)), hYpos]
  let multR : ℝ := (cfg.multiplier label.1 : ℝ)
  have hmultGe1 : 1 ≤ multR := by dsimp only [multR]; exact_mod_cast cfg.multiplier_pos label.1
  have hmYhi : multR * Y ≤ 4 * X := by
    have hle := (hnormMult label.1).2
    unfold normalizedPowerMultiplier at hle
    have h := mul_le_mul_of_nonneg_right hle hXpos.le
    rw [div_mul_cancel₀ _ hXpos.ne'] at h
    exact h
  have hposLeX : (template.position label.2.1 label.2.2 : ℝ) ≤ X :=
    (hposX label).trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hepsInLe1)
  let actual : ℝ := scale * (multR * ((cfg.center idx : ℝ) + (sh : ℝ)) +
    (template.position label.2.1 label.2.2 : ℝ)) ^ c
  let model : ℝ := ((cfg.data.datum idx).polynomial label).eval (sh : ℝ)
  have happrox : |actual - model| ≤ 1 / 2 := by
    have h1 := hTayY X rho multR (cfg.center idx : ℝ) (template.position label.2.1 label.2.2 : ℝ)
      (sh : ℝ) order hXeqRho hrhoGe1 hrhoLe (hmultPos label.1)
      (hnormMult label.1).1 (hnormMult label.1).2 horderLe hgap hcenter.1 hcenter.2
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label) hzAbs
    have h2 : model = Polynomial.eval (sh : ℝ)
        (powerTypeIIPolynomial c scale d order (cfg.center idx : ℝ) multR
          (template.position label.2.1 label.2.2 : ℝ)) := by
      dsimp only [model]; rw [hpolyEq idx label]
    rw [h2]
    exact h1.trans htayHalf
  have hactLo : 1 ≤ actual := by
    have hbase : Y / 2 ≤ multR * ((cfg.center idx : ℝ) + (sh : ℝ)) +
        (template.position label.2.1 label.2.2 : ℝ) := by
      have hp0 : (0 : ℝ) ≤ (template.position label.2.1 label.2.2 : ℝ) := Nat.cast_nonneg _
      nlinarith only [hmultGe1, hargLo, hp0, hYpos]
    exact hlow1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hbase (by linarith)) hscale.le)
  have hactHi : actual ≤ Y ^ (2 + c * rhoUpper) := by
    have hbase : multR * ((cfg.center idx : ℝ) + (sh : ℝ)) +
        (template.position label.2.1 label.2.2 : ℝ) ≤ 13 * X := by
      nlinarith only [hmultGe1, hargHi, hmYhi, hposLeX, hXpos]
    have hbaseNn : 0 ≤ multR * ((cfg.center idx : ℝ) + (sh : ℝ)) +
        (template.position label.2.1 label.2.2 : ℝ) := by
      have hp0 : (0 : ℝ) ≤ (template.position label.2.1 label.2.2 : ℝ) := Nat.cast_nonneg _
      nlinarith only [hmultGe1, hargLo, hp0, hYpos]
    have hXc : X ^ c ≤ Y ^ (c * rhoUpper) := by
      rw [hXeqRho, ← Real.rpow_mul hYpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith only [hc, hrhoLe])
    calc actual
        ≤ scale * (13 * X) ^ c :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbaseNn hbase (by linarith)) hscale.le
      _ = (scale * (13 : ℝ) ^ c) * X ^ c := by
          rw [Real.mul_rpow (by norm_num) hXpos.le]; ring
      _ ≤ Y ^ (2 : ℝ) * Y ^ (c * rhoUpper) :=
          mul_le_mul hscZ hXc (Real.rpow_nonneg hXpos.le _) (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (2 + c * rhoUpper) := by rw [← Real.rpow_add hYpos]
  have hMge : Y ^ (zeta * windowLen) ≤
      ((localBaseRadix template.fixed (localEpsilon template.fixed) cfg.scale label.2.1 ^
        localUpperHeight template.fixed (localEpsilon template.fixed) cfg.scale label.2.1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    calc Y ^ (zeta * windowLen)
        = cfg.scale ^ template.fixed.windowLength := by
            rw [hNeq, hFixedWin, ← Real.rpow_mul hYpos.le]
      _ ≤ (localBaseRadix template.fixed (localEpsilon template.fixed) cfg.scale label.2.1 : ℝ) ^
            localUpperHeight template.fixed (localEpsilon template.fixed) cfg.scale label.2.1 :=
            hUpH label.2.1
  rw [hzEq]
  exact power_model_floor_bounds_of_approx happrox hactLo (by linarith [hactHi, hwinRoom, hMge])

/-- Auxiliary lemma proving the pointwise matching bound between
`typeIIComparisonPiece` and `sub.translated` for Type-II power inputs. -/
private theorem ptii_piece_match
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q (.power scale c hscale hc hnonint) positions twistDegree)
    {X scalePower : ℝ} {first second : ℕ} {twist : ℝ[X]}
    (cfg : WindowConfiguration template X scalePower 2 first second twist)
    {termCap : ℕ} {coeffBound retPow retConst : ℝ}
    (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
      termCap coeffBound retPow retConst)
    (machineEquiv : LocalLabel template.shape ≃ Fin 2 × Fin s)
    (hgroup : ∀ label, (machineEquiv label).1.val = label.1.val)
    (hpos : ∀ label, template.position label.2.1 label.2.2 = position (machineEquiv label).2)
    (sel₁ sel₂ : Fin s)
    (hsubEq : ∀ idx x t, sub.translated idx x t =
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => (machineEquiv label).2)
        (fun label => if (machineEquiv label).1.val = 0
          then comparisonRowKindAt sel₁ (machineEquiv label).2
          else comparisonRowKindAt sel₂ (machineEquiv label).2)
        (fun label => label.1.val)
        (cfg.data.datum idx) x.val t.val)
    (hfloorCfg : Automata.originalAutomaticFloorBounds cfg)
    {d maxOrder : ℕ} (order : ℕ → ℕ)
    {Y rho rhoUpper tau gain_taylor epsilon_in vHigh : ℝ}
    {A_nat L U : ℕ} {A : ℤ} (hAdef : A = (A_nat : ℤ))
    (hcount : cfg.count = Fintype.card (Fin L × Fin U))
    (hcenterEq : ∀ idx, cfg.center idx = A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ))
    (hstepEq : ∀ idx, ((cfg.data.datum idx).step : ℤ) = (1 + (originalPairEnumeration L U (Fin.cast hcount idx)).2.val : ℤ))
    (hpolyEq : ∀ idx label, (cfg.data.datum idx).polynomial label =
      powerTypeIIPolynomial c scale d order (cfg.center idx : ℝ)
        (cfg.multiplier label.1 : ℝ) (position (machineEquiv label).2 : ℝ))
    (hYpos : 0 < Y) (hXeqRho : X = Y ^ rho) (hrhoGe1 : 1 ≤ rho) (hrhoLe : rho ≤ rhoUpper)
    (hmultPos : ∀ g, 0 < (cfg.multiplier g : ℝ))
    (hnormMult : ∀ g, 1 / 4 ≤ normalizedPowerMultiplier X Y (cfg.multiplier g : ℝ) ∧
      normalizedPowerMultiplier X Y (cfg.multiplier g : ℝ) ≤ 4)
    (horderLe : ∀ h ≤ d, order h ≤ maxOrder)
    (hgap : ∀ h ≤ d, (c - (h : ℝ)) * rho - (order h : ℝ) ≤ 1 - vHigh)
    (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hshiftLe : ∀ (u : Fin U) (xt : Fin (localOuterLength cfg.scale) ×
        Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau))
    (hposX : ∀ label, (position (machineEquiv label).2 : ℝ) ≤ X ^ epsilon_in)
    (hTayY : ∀ (X0 rho0 mult0 center pos z : ℝ) (ord : ℕ → ℕ),
      X0 = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult0 →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult0 →
      normalizedPowerMultiplier X0 Y mult0 ≤ 4 →
      (∀ h ≤ d, ord h ≤ maxOrder) →
      (∀ h ≤ d, (c - (h : ℝ)) * rho0 - (ord h : ℝ) ≤ 1 - vHigh) →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X0 ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult0 * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIIPolynomial c scale d ord center mult0 pos)| ≤
        Y ^ (-gain_taylor))
    (idx : Fin cfg.count)
    (x : Fin (localOuterLength cfg.scale))
    (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)) :
    let p := originalPairEnumeration L U (Fin.cast hcount idx)
    let sh : ℤ := (x.val : ℤ) + (1 + p.2.val : ℤ) * (t.val : ℤ)
    let floorBad : ℤ → ℝ := fun z =>
      if ∃ label : LocalLabel template.shape,
        circleNorm (scale * ((cfg.multiplier label.1 : ℝ) * (z : ℝ) +
          (position (machineEquiv label).2 : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
      then 1 else 0
    ‖typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output sel₁ sel₂ first second
        twist (A + (p.1.val : ℤ) + sh) - sub.translated idx x t‖ ≤
      2 * floorBad (A + (p.1.val : ℤ) + sh) := by
  intro p sh floorBad
  let zAll : ℤ := A + (p.1.val : ℤ) + sh
  have hzCenter : cfg.center idx + (x.val : ℤ) + ((cfg.data.datum idx).step : ℤ) * (t.val : ℤ) = zAll := by
    rw [hcenterEq idx, hstepEq idx]; dsimp only [zAll, sh, p]; ring
  by_cases hfb : ∃ label : LocalLabel template.shape,
      circleNorm (scale * ((cfg.multiplier label.1 : ℝ) * (zAll : ℝ) +
        (position (machineEquiv label).2 : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
  · have h1 : floorBad zAll = 1 := by dsimp only [floorBad]; exact ite_eq_left hfb
    rw [h1, mul_one]
    have hpc := norm_typeIIComparisonPiece_le_one frames hq (.power scale c hscale hc hnonint)
      position output houtput sel₁ sel₂ first second twist zAll
    have hpr : ‖sub.translated idx x t‖ ≤ 1 := by
      rw [hsubEq idx x t]
      exact norm_automaticLocalProduct_le_one frames hq output houtput _ _ _ _ _ _
    calc ‖typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output sel₁ sel₂
            first second twist zAll - sub.translated idx x t‖
        ≤ ‖typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output sel₁ sel₂
            first second twist zAll‖ + ‖sub.translated idx x t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hpc hpr
      _ = 2 := by norm_num
  · have h0 : floorBad zAll = 0 := by dsimp only [floorBad]; exact ite_eq_right hfb
    rw [h0, mul_zero]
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
      have hst : ((cfg.data.datum idx).step : ℝ) = (1 + (p.2.val : ℝ)) := by
        have := congrArg (Int.cast : ℤ → ℝ) (hstepEq idx)
        push_cast at this; exact this
      rw [hst]; dsimp only [sh]; push_cast; ring
    have hargEq : (cfg.center idx : ℝ) + (sh : ℝ) = (zAll : ℝ) := by
      rw [hcenterEq idx]; dsimp only [zAll, sh, p]; push_cast; ring
    have hmultEq (label : LocalLabel template.shape) :
        (cfg.multiplier label.1 : ℝ) =
          (((if (machineEquiv label).1.val = 0 then first else second : ℕ) : ℝ)) := by
      have h0 := cfg.multiplier_eq label.1
      rw [← hgroup label] at h0
      exact_mod_cast h0
    have hfloorEq : ∀ label : LocalLabel template.shape,
        Int.floor (((cfg.data.datum idx).polynomial label).eval
          ((x.val : ℝ) + ((cfg.data.datum idx).step : ℝ) * (t.val : ℝ))) =
        Int.floor (scale * (((if (machineEquiv label).1.val = 0 then first else second : ℕ) : ℝ) *
          (zAll : ℝ) + (position (machineEquiv label).2 : ℝ)) ^ c) := by
      intro label
      rw [hzEq, hpolyEq idx label]
      have happrox := hTayY X rho (cfg.multiplier label.1 : ℝ) (cfg.center idx : ℝ)
        (position (machineEquiv label).2 : ℝ) (sh : ℝ) order
        hXeqRho hrhoGe1 hrhoLe (hmultPos label.1)
        (hnormMult label.1).1 (hnormMult label.1).2 horderLe hgap hcenter.1 hcenter.2
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label) hzAbs
      rw [hargEq] at happrox
      have hfl := (int_floor_eq_of_approx_of_circleNorm_gt (by positivity) happrox (hfb label)).symm
      conv_rhs => rw [← hmultEq label]
      exact hfl
    have hprod := powerTypeIIComparisonPiece_eq_automaticLocalProduct_of_floor_eq frames hq
      hscale hc hnonint position output template cfg machineEquiv hgroup hpos sel₁ sel₂ idx x t
      (fun label => by rw [hzCenter]; exact hfloorEq label)
      (fun label => (hfloorCfg idx x t label).1)
    rw [hzCenter] at hprod
    rw [hsubEq idx x t, ← hprod, sub_self, norm_zero]

private def powerTypeIITemplate {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree)
    (d s_deg : ℕ) (hs1 : 1 ≤ s_deg) (hfloorC : ⌊c⌋₊ = d)
    (order : ℕ → ℕ) (hOrd0 : order 0 = s_deg)
    (hOrdCol : ∀ h ≤ d, order h ≤ s_deg - h)
    (fixed : LocalFixed (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 2 hs1 (Or.inr rfl))) :
    WindowTemplate q (.power scale c hscale hc hnonint) (Finset.univ.image position) twistDegree where
  shape := globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 2 hs1 (Or.inr rfl)
  one_base := rfl
  base_eq := fun _ => rfl
  twistDegree_eq := rfl
  fixed := fixed
  position := fun _ j => position j
  position_injective := fun _ => hinj
  position_image := fun _ => rfl
  powerOrder := order
  input_order := ⟨hOrd0, fun h hh => hOrdCol h (hfloorC ▸ hh)⟩

/-! ### Part 4: Single-piece construction, translation assembly, and the theorem for one branch -/

/-- Type-II construction for one pair `(sel₁, sel₂)` for nonintegral-power inputs. -/
private theorem ptii_single_piece
    {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree)
    {d s_deg r_an r_wt B : ℕ} (hs1 : 1 ≤ s_deg) (hsLeR : s_deg ≤ r_an)
    (hr2 : 2 ≤ r_an) (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B)
    (hrAnWt : r_an ≤ r_wt) (hbaseWt : 1 ≤ r_wt) (hfloorC : ⌊c⌋₊ = d)
    (order : ℕ → ℕ) (orderFin : Fin (d + 1) → ℕ)
    (hordDef : orderFin = fun h => order h.val)
    (hOrd0 : order 0 = s_deg) (hOrdCol : ∀ h ≤ d, order h ≤ s_deg - h)
    (hOrdMax : ∀ h ≤ d, order h ≤ s_deg)
    (hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 2) orderFin) ≤ B)
    (fixed : LocalFixed (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 2 hs1 (Or.inr rfl)))
    (hFixedWin : ∀ windowLen : ℝ, fixed.windowLength = windowLen → fixed.windowLength = windowLen)
    {windowLen : ℝ} (hWinEq : fixed.windowLength = windowLen)
    (hFixedOff : fixed.offsetBound = 6) (hFixedMass : fixed.massBound = 6)
    (hFixedRetMult : ∀ label ∈ fixed.retained, label.1 = fixed.reference.1)
    (hFixedRetBase : ∀ label ∈ fixed.retained, label.2.1 = fixed.reference.2.1)
    (sel₁ sel₂ : Fin s)
    {vHigh vLow tau zeta b rhoUpper gain_taylor epsilon_in eta tau_arc epsilon rootExp errExp C_floor C_piece : ℝ}
    (hvHighPos : 0 < vHigh) (htauPos : 0 < tau) (hzetaPos : 0 < zeta) (hzetaTau100 : zeta ≤ tau / 100)
    (hzetaMod : zeta * ((11 * (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 2 hs1 (Or.inr rfl)).baseCount : ℕ) : ℝ) ≤ tau / 10)
    (hzetaFreqV : zeta * (weightF r_wt B : ℝ) ≤ vHigh / 2)
    (hzetaFreqTau : zeta * (weightF r_wt B : ℝ) ≤ tau / 100)
    (hvLowLe : vLow ≤ zeta / 1000)
    (hbPos : 0 < b) (hrhoUpperPos : 0 < rhoUpper)
    (htauKappa : tau ≤ largeDerivativeKappa r_an / 200)
    (hgainTaylorPos : 0 < gain_taylor) (hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200)
    (hetaPos : 0 < eta) (hepsLocEta : zeta * ((120 : ℝ) * localEpsilon fixed) ≤ eta)
    (hepsPos : 0 < epsilon) (hepsLe1 : epsilon ≤ 1) (hepsIn : epsilon ≤ epsilon_in)
    (hepsInLe1 : epsilon_in ≤ 1) (hepsPosD : epsilon * (d : ℝ) * rhoUpper ≤ zeta)
    (hrootEq : rootExp = if s_deg = 1 then 15 * zeta * localEpsilon fixed else zeta / 4)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (hCfloorDef : C_floor = (Fintype.card (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 2 hs1 (Or.inr rfl))) : ℝ) *
      originalShiftedPowerCountConstant c r_an)
    (hCfloorNn : 0 ≤ C_floor)
    (hCpieceDef : C_piece = 6 + 2 * C_floor)
    (params : WindowTransferParameters)
    {saving subC : ℝ} {tCap : ℕ} (hsubCPos : 0 < subC)
    (htCapLe : tCap ≤ params.termCap) (hsubCLe : subC ≤ params.constant)
    (hretLe : params.retainedPower ≤ saving)
    {X pairScale Y N : ℝ} {twist : ℝ[X]} {M_box first second A_nat L : ℕ} {A : ℤ}
    (hXpair : X = pairScale * Y) (hpairPos : 0 < pairScale)
    (hNeq : N = Y ^ zeta) (hAdef : A = (A_nat : ℤ))
    (hX1 : 1 ≤ X) (hYge2 : 2 ≤ Y) (hYleX : Y ≤ X) (hNge2 : 2 ≤ N)
    (hN_scale : X ^ params.scalePower ≤ N)
    (hM1 : 1 ≤ M_box) (hfirst : first ∈ Finset.Ico M_box (2 * M_box))
    (hsecond : second ∈ Finset.Ico M_box (2 * M_box))
    (hfirstBd : ∀ n ∈ Finset.Ico (M_box : ℤ) (2 * (M_box : ℤ)), (n : ℝ) ∈ Set.Icc (pairScale / 4) (4 * pairScale))
    (hsecondBd : ∀ n ∈ Finset.Ico (M_box : ℤ) (2 * (M_box : ℤ)), (n : ℝ) ∈ Set.Icc (pairScale / 4) (4 * pairScale))
    (hpairGood : ((first : ℤ), (second : ℤ)) ∉ originalPowerPairFamilyBad c d pairScale
      ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊ (Y ^ (-(tau / 10)))
      (Finset.Ico (M_box : ℤ) (2 * (M_box : ℤ))) (Finset.Ico (M_box : ℤ) (2 * (M_box : ℤ))))
    (hrhoLo : 1 + b / 2 ≤ Real.log X / Real.log Y)
    (hrhoHi : Real.log X / Real.log Y ≤ rhoUpper)
    (hcRhoR : c * (Real.log X / Real.log Y) ≤ (r_an : ℝ) - 3)
    (hOrdLo : ∀ h : Fin (d + 1), -vLow ≤ (c - (h.val : ℝ)) * (Real.log X / Real.log Y) - (orderFin h : ℝ))
    (hOrdHi : ∀ h : Fin (d + 1), (c - (h.val : ℝ)) * (Real.log X / Real.log Y) - (orderFin h : ℝ) ≤ 1 - vHigh)
    (hnormNat : ∀ g : Fin 2,
      1 / 4 ≤ normalizedPowerMultiplier X Y (originalPowerPairMultiplier (first : ℤ) (second : ℤ) g) ∧
      normalizedPowerMultiplier X Y (originalPowerPairMultiplier (first : ℤ) (second : ℤ) g) ≤ 4)
    (htwistDeg : twist.natDegree ≤ twistDegree)
    (hLpos : 0 < L) (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hposCap : ∀ j : Fin s, (position j : ℝ) ≤ X ^ epsilon)
    (hGridEx : ∃ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (slope : Fin (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
          s_deg 2 hs1 (Or.inr rfl)).groups → ℝ),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed (localEpsilon fixed) N a) N (fixed.heightScale a)) ∧
      grid.retainedHeight = powerTargetHeight (powerBaseSeparation
        (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
          s_deg 2 hs1 (Or.inr rfl)).base fixed.reference.2.1) ∧
      grid.commonModulus = originalPowerModulus fixed (localEpsilon fixed) N ∧
      (∀ group, slope group ∈ Set.Ico 0 (grid.commonModulus : ℝ)) ∧
      (∀ label ∈ fixed.retained, slope label.1 = slope fixed.reference.1) ∧
      ∀ (count : ℕ) (data : LocalData (globalLocalShape
          (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 2 hs1 (Or.inr rfl)) count),
        LocalSlopeTests grid data (fun _ _ label => slope label.1))
    (hModAll : ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed (localEpsilon fixed) N a) N (fixed.heightScale a)) →
      grid.retainedHeight = powerTargetHeight (powerBaseSeparation
        (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
          s_deg 2 hs1 (Or.inr rfl)).base fixed.reference.2.1) →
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
        (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 2 hs1 (Or.inr rfl)).baseCount : ℕ) : ℝ) ∧
      (grid.targetModulus : ℝ) ≤ N ^ (120 * localEpsilon fixed) ∧
      ∀ a, N ^ fixed.windowLength ≤
        (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) ^
          localUpperHeight fixed (localEpsilon fixed) N a)
    (hAffAll : ∀ (g0 : LocalGrid fixed (localEpsilon fixed) N) {count : ℕ}
      (d0 : LocalData (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 2 hs1 (Or.inr rfl)) count)
      (sl : Fin (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 2 hs1 (Or.inr rfl)).groups → ℝ)
      (center : Fin count → ℝ)
      (multiplier : Fin count → Fin (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 2 hs1 (Or.inr rfl)).groups → ℝ)
      (pos : LocalLabel (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 2 hs1 (Or.inr rfl)) → ℕ),
      (∀ label, (pos label : ℝ) ^ d ≤ N) →
      (∀ index, 0 < d0.mass index →
        originalPowerRowWeight (Group := Fin (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
          s_deg 2 hs1 (Or.inr rfl)).groups)
          (fun h : Fin (d + 1) => order h.val) c scale N
          (g0.commonModulus : ℝ) (multiplier index) (center index) sl
          ((d0.datum index).step : ℤ) ≠ 0 ∧
        ∀ label, (d0.datum index).polynomial label =
          powerTypeIIPolynomial c scale d order (center index)
            (multiplier index label.1) (pos label : ℝ)) →
      LocalAffineForm g0 d0 (fun _ _ label => sl label.1))
    (hRootCapY : ∀ (X0 rho0 : ℝ) (g0 : LocalGrid fixed (localEpsilon fixed) N)
      (mult : Fin (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 2 hs1 (Or.inr rfl)).groups → ℝ)
      (dat : ℤ → LocalDatum (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
        s_deg 2 hs1 (Or.inr rfl))) (smp : Finset ℤ),
      X0 = Y ^ rho0 → 1 ≤ rho0 →
      -(zeta / 1000) ≤ c * rho0 - (s_deg : ℝ) →
      c * rho0 - (s_deg : ℝ) ≤ 1 - vHigh →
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
    (hSubAtN : ∀ (X0 scalePower0 : ℝ) (first0 second0 : ℕ) (twist0 : ℝ[X])
      (configuration : WindowConfiguration
        (powerTypeIITemplate hq hs hscale hc hnonint position hinj twistDegree htwist
          d s_deg hs1 hfloorC order hOrd0 hOrdCol fixed)
        X0 scalePower0 2 first0 second0 twist0),
      configuration.scale = N → Automata.originalAutomaticFloorBounds configuration →
      ∃ substitution : WindowSubstitution configuration (Automata.comparisonCellFamily frames hq)
          tCap subC saving subC,
        substitution.translated = fun index x t =>
          Automata.automaticLocalProduct frames hq
            (uniformOutputMap output) (uniformOutputTest output)
            (fun label => label.2.2)
            (fun label => if label.1.val = 0
              then comparisonRowKindAt sel₁ label.2.2
              else comparisonRowKindAt sel₂ label.2.2)
            (fun label => label.1.val)
            (configuration.data.datum index) x.val t.val)
    (hRowY : ∀ (N0 X0 pScale mod0 rho0 : ℝ) (fst snd : Finset ℤ) (a1 a2 : ℤ)
      (ord : Fin (d + 1) → ℕ) (smp : Finset ℤ) (H0 : ℕ),
      N0 = Y ^ zeta → (H0 : ℝ) ≤ N0 ^ (weightF r_wt B : ℝ) →
      (H0 : ℝ) ≤ Y ^ (zeta * (weightF r_wt B : ℝ)) →
      X0 = Y ^ rho0 → X0 = pScale * Y → 0 < pScale →
      (∀ n ∈ fst, (n : ℝ) ∈ Set.Icc (pScale / 4) (4 * pScale)) →
      (∀ n ∈ snd, (n : ℝ) ∈ Set.Icc (pScale / 4) (4 * pScale)) →
      a1 ∈ fst → a2 ∈ snd →
      (a1, a2) ∉ originalPowerPairFamilyBad c d pScale
        ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊ (Y ^ (-(tau / 10))) fst snd →
      (∀ h, ord h ≤ s_deg - h.val) →
      (∀ h, -vLow ≤ (c - (h.val : ℝ)) * rho0 - (ord h : ℝ)) →
      c * rho0 ≤ (r_an : ℝ) - 3 → b / 2 ≤ rho0 - 1 →
      1 ≤ mod0 → mod0 ≤ Y ^ (tau / 10) →
      ((smp : Set ℤ)).OrdConnected →
      (∀ n ∈ smp, (n : ℝ) / Y ∈ Set.Icc (1 : ℝ) 3) →
      (((originalPowerRowBadCenters c scale mod0
          (fun row : OriginalPowerRowLabel (Fin 2) ord =>
            originalPowerPairMultiplier a1 a2 (originalPowerRowGroup row))
          originalPowerRowH originalPowerRowJ smp H0 (Y ^ (-tau))).card : ℝ) / Y ≤
        N0 ^ (-(10 * (weightG r_wt B : ℝ)))) ∧
      (∀ n ∈ smp,
        n ∉ originalPowerRowBadCenters c scale mod0
          (fun row : OriginalPowerRowLabel (Fin 2) ord =>
            originalPowerPairMultiplier a1 a2 (originalPowerRowGroup row))
          originalPowerRowH originalPowerRowJ smp H0 (Y ^ (-tau)) →
        Transfer.RowNonresonance
          (fun row : OriginalPowerRowLabel (Fin 2) ord =>
            originalPowerTaylorRow c scale mod0
              (originalPowerPairMultiplier a1 a2 (originalPowerRowGroup row))
              (originalPowerRowH row) (originalPowerRowJ row) (n : ℝ)) (H0 : ℝ) (Y ^ (-tau))))
    (hWtY : ∀ (rd : RowCoordinates (OriginalPowerRowCoordinate (Fin 2) orderFin)
        (OriginalPowerRowLabel (Fin 2) orderFin)),
      (∀ i, rd.order i ≤ r_wt) →
      (∀ i, (rd.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ))) →
      ∀ (rad : OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ),
      (∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rad i) →
      (∀ i, rad i ≤ 1 / 4) →
      ∀ (val : OriginalPowerRowLabel (Fin 2) orderFin → ℝ),
      Transfer.RowNonresonance val (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau)) →
      ∀ (tgt : OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ) (A0 : ℤ),
      ‖intervalMean A0 ⌊Y ^ (2 * tau)⌋₊ (fun u => (rd.weight rad val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))) ∧
      ‖intervalMean A0 ⌊Y ^ (2 * tau)⌋₊ (fun u => (rd.weight (fun i => 2 * rad i) val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))))
    (hTransY : ∀ (U0 : ℕ) [NeZero U0], U0 = ⌊Y ^ (2 * tau)⌋₊ →
      ∀ (aux : FiniteLaw Unit)
        (rd : RowCoordinates (OriginalPowerRowCoordinate (Fin 2) orderFin)
          (OriginalPowerRowLabel (Fin 2) orderFin)),
      (∀ i, rd.order i ≤ r_wt) →
      (∀ i, (rd.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ))) →
      ∀ (rad : OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ),
      (∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rad i) →
      (∀ i, rad i ≤ 1 / 4) →
      ∀ (val : ℤ → OriginalPowerRowLabel (Fin 2) orderFin → ℝ)
        (tgt : ℤ → OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ)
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
    (hMoveY : ∀ (X0 rho0 mod0 : ℝ) (mult om : Fin 2 → ℝ) (center x t u : ℤ),
      X0 = Y ^ rho0 → 0 < mod0 →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X0 Y (mult g) ∧
        normalizedPowerMultiplier X0 Y (mult g) ≤ 4) →
      (∀ h : Fin (d + 1), (c - (h.val : ℝ)) * rho0 - (orderFin h : ℝ) ≤ 1 - vHigh) →
      (Y ≤ (center : ℝ) ∧ (center : ℝ) ≤ 3 * Y) →
      (Y ≤ ((center + (x + u * t) : ℤ) : ℝ) ∧ ((center + (x + u * t) : ℤ) : ℝ) ≤ 3 * Y) →
      |(x : ℝ)| ≤ N ^ (2 : ℕ) → |(t : ℝ)| ≤ N ^ (2 : ℕ) →
      |(u : ℝ)| ≤ Y ^ (2 * tau) → |((x + u * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) →
      originalPowerRowWeight orderFin c scale N mod0 mult (center : ℝ) om u ≠ 0 ∨
        originalPowerRowWeight orderFin c scale N mod0 mult ((center + (x + u * t) : ℤ) : ℝ) om u ≠ 0 →
      ∀ coord : OriginalPowerRowCoordinate (Fin 2) orderFin,
      ‖(originalPowerRowCoordinates (Fin 2) orderFin).coordinate
          (originalPowerRowValue orderFin c scale mod0 mult ((center + (x + u * t) : ℤ) : ℝ))
          (originalPowerRowTarget orderFin mod0 om) u coord -
        (originalPowerRowCoordinates (Fin 2) orderFin).coordinate
          (originalPowerRowValue orderFin c scale mod0 mult (center : ℝ))
          (originalPowerRowTarget orderFin mod0 om) u coord‖ ≤
        1 * N ^ (-3 : ℝ) *
          originalPowerRowRadius (Fin 2) orderFin N mod0 coord)
    (hTayY : ∀ (X0 rho0 mult0 center pos z : ℝ) (ord : ℕ → ℕ),
      X0 = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult0 →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult0 →
      normalizedPowerMultiplier X0 Y mult0 ≤ 4 →
      (∀ h ≤ d, ord h ≤ r_an) →
      (∀ h ≤ d, (c - (h : ℝ)) * rho0 - (ord h : ℝ) ≤ 1 - vHigh) →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X0 ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult0 * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIIPolynomial c scale d ord center mult0 pos)| ≤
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
    (hArcY : ∀ (X0 rho0 mult0 : ℝ) (pos ref Q Dh : ℕ) (A0 : ℤ) (L0 : ℕ) (I : CircleArc),
      X0 = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult0 →
      1 / 4 ≤ normalizedPowerMultiplier X0 Y mult0 →
      normalizedPowerMultiplier X0 Y mult0 ≤ 4 →
      (pos : ℝ) ≤ X0 ^ epsilon_in → (ref : ℝ) ≤ X0 ^ epsilon_in → pos ≠ ref →
      1 ≤ Q → (Q : ℝ) ^ Dh ≤ X0 ^ eta → Y ≤ (A0 : ℝ) →
      (A0 : ℝ) + (L0 : ℝ) ≤ 3 * Y →
      ((Finset.univ.filter (fun p : Fin L0 =>
        I.contains (originalRetainedPowerPhase c scale mult0 ((Q : ℝ) ^ Dh) pos ref
          ((A0 + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) / Y ≤
        (L0 : ℝ) / Y * I.length +
          powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc))
    (h4Z : (4 : ℝ) ≤ N) (h2tauZ : (2 : ℝ) ≤ Y ^ (2 * tau))
    (hsumTauZ : Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau))
    (h3tauHalf : Y ^ (3 * tau) ≤ Y / 2) (h2zeta1Z : Y ^ (2 * zeta) + 1 ≤ Y)
    (hscZ : scale * (13 : ℝ) ^ c ≤ Y ^ (2 : ℝ))
    (htayHalf : Y ^ (-gain_taylor) ≤ 1 / 2)
    (hlow1 : 1 ≤ scale * (Y / 2) ^ c)
    (hwinRoom : Y ^ (2 + c * rhoUpper) + 2 ≤ Y ^ (zeta * windowLen))
    (harcZ : 16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
      6 * Y ^ (-(3 * zeta * localEpsilon fixed)))
    (hE1Z : N ^ (-(1 : ℝ)) ≤ Y ^ (-errExp * rhoUpper))
    (hE9Z : N ^ (-(9 : ℝ)) ≤ Y ^ (-errExp * rhoUpper))
    (hER1Z : N ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper))
    (hEFZ : Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) ≤ Y ^ (-errExp * rhoUpper)) :
    ∃ (cfg : WindowConfiguration
          (powerTypeIITemplate hq hs hscale hc hnonint position hinj twistDegree htwist
            d s_deg hs1 hfloorC order hOrd0 hOrdCol fixed)
          X params.scalePower 2 first second twist)
      (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
        params.termCap params.constant params.retainedPower params.constant),
      ‖(Y : ℂ)⁻¹ * intervalSum A L
          (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
            sel₁ sel₂ first second twist) -
        windowSubstitutionMean sub‖ ≤
        C_piece * Y ^ (-errExp * rhoUpper) := by
  have _ := hFixedWin
  let shape := globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist) s_deg 2 hs1 (Or.inr rfl)
  let template := powerTypeIITemplate hq hs hscale hc hnonint position hinj twistDegree htwist
    d s_deg hs1 hfloorC order hOrd0 hOrdCol fixed
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hN1 : 1 ≤ N := by linarith
  have h3tauLeZ : Y ^ (3 * tau) ≤ Y := by linarith
  have hfirstPos : 1 ≤ first := hM1.trans (Finset.mem_Ico.mp hfirst).1
  have hsecondPos : 1 ≤ second := hM1.trans (Finset.mem_Ico.mp hsecond).1
  have hm1Mem : (first : ℤ) ∈ Finset.Ico (M_box : ℤ) (2 * (M_box : ℤ)) := by
    have hb := Finset.mem_Ico.mp hfirst; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hm2Mem : (second : ℤ) ∈ Finset.Ico (M_box : ℤ) (2 * (M_box : ℤ)) := by
    have hb := Finset.mem_Ico.mp hsecond; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨grid, slope, hLowEq, hRetEq, hComEq, _, _, hSlopeAll⟩ := hGridEx
  obtain ⟨_, _hQa, hQref4, hQrefLo, hQrefHi, hOut1, hOutHi, hIn1, hInHi,
    _, hComHi, hTargMod, hUpH⟩ := hModAll grid hLowEq hRetEq hComEq
  let posLabel : LocalLabel shape → ℕ := fun label => position label.2.2
  let Z : ℕ := localOuterLength N
  let T : ℕ := localInnerLength fixed (localEpsilon fixed) N
  let U : ℕ := ⌊Y ^ (2 * tau)⌋₊
  let H : ℕ := ⌊N ^ (weightF r_wt B : ℕ)⌋₊
  let rho : ℝ := Real.log X / Real.log Y
  let modulus : ℝ := (grid.commonModulus : ℝ)
  let multNat : Fin 2 → ℕ := fun g => if g = 0 then first else second
  have hmultNatPos : ∀ g : Fin 2, 0 < (multNat g : ℝ) := by
    intro g; dsimp only [multNat]; split_ifs <;> exact_mod_cast (by omega)
  have hmultGe1 : ∀ g : Fin 2, 1 ≤ multNat g := by
    intro g; dsimp only [multNat]; split_ifs <;> omega
  have hmultPairEq : ∀ g : Fin 2, originalPowerPairMultiplier (first : ℤ) (second : ℤ) g = (multNat g : ℝ) := by
    intro g; dsimp only [originalPowerPairMultiplier, multNat]; split_ifs <;> simp
  have hmultPosPair : ∀ g : Fin 2, 0 < originalPowerPairMultiplier (first : ℤ) (second : ℤ) g := fun g => by
    rw [hmultPairEq]; exact hmultNatPos g
  have hRet120 : grid.retainedHeight = 120 := hRetEq.trans (powerTargetHeight_one_base rfl fixed.reference.2.1)
  obtain ⟨hXeqRho, hrhoGe1, hrhoLe, hLle2Y, hTargPos, hTargLeEta,
    hmodGe1, hmodLeN11, hmodLeTau, hposX, hposD, hUpos, hshiftLe,
    hHeqFreq, hHleN, hHleFreq, _, hrowRadHi⟩ :=
    ptii_scale_and_modulus_prep fixed (d := d) (r_wt := r_wt) (B := B) (D := 120)
      (baseCount0 := shape.baseCount) (H := H) rfl orderFin
      (v := vHigh) (tau := tau) (zeta := zeta) (rhoUpper := rhoUpper) (eta := eta)
      (epsilon_in := epsilon_in) (epsilon := epsilon) (epsilon_loc := localEpsilon fixed)
      (Xreal := X) (Y := Y) (N := N) (pairScale := pairScale)
      (A_nat := A_nat) (L := L) (U := U) (Z := Z) (T := T)
      hXpair hNeq hX1 hpairPos hYge2 hNge2
      hzetaPos hzetaMod hzetaFreqV hzetaFreqTau hetaPos hepsLocEta
      hepsIn hepsPosD hYleX (by linarith) hrhoHi
      grid hRet120 hQref4 hQrefHi hComHi hOutHi hInHi h4Z h2tauZ hsumTauZ hLpos hInRange
      posLabel (fun label => hposCap label.2.2) rfl rfl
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
  let rowData := originalPowerRowCoordinates (Fin 2) orderFin
  let rowRadius := originalPowerRowRadius (Fin 2) orderFin N modulus
  let rowValue : ℤ → OriginalPowerRowLabel (Fin 2) orderFin → ℝ :=
    fun (n : ℤ) => originalPowerRowValue (Group := Fin 2) orderFin
      c scale modulus (originalPowerPairMultiplier (first : ℤ) (second : ℤ)) (n : ℝ)
  let rowTarget : ℤ → OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ :=
    fun _ => originalPowerRowTarget (Group := Fin 2) orderFin modulus slope
  let weight : ℤ → Fin U → ℝ := fun n u =>
    rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val)
  have hordFinCol : ∀ h : Fin (d + 1), orderFin h ≤ s_deg - h.val := by
    rw [hordDef]; exact fun h => hOrdCol h.val (by omega)
  have hrowOrder : ∀ i, rowData.order i ≤ r_wt := fun i =>
    (originalPowerRowCoordinates_order_le orderFin hordFinCol i).trans (hsLeR.trans hrAnWt)
  have hrowMult : ∀ i, (rowData.multiplier i : ℝ) ≤ N ^ (((weightC r_wt : ℝ) + 3) * (r_wt : ℝ)) := by
    intro i
    have hm1' : (rowData.multiplier i : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
    rw [hm1']; exact Real.one_le_rpow hN1 (by positivity)
  have hrowRadLo : ∀ i, N ^ (-(weightH r_wt * r_wt : ℕ) : ℝ) ≤ rowRadius i := fun i =>
    power_weightH_radius_lower hN1 (by linarith) hrWt1 (hsLeR.trans hrAnWt) hbaseWt
      (by
        have hrb := originalPowerRow_bounds i.1
        have hcol := hordFinCol i.1.2.1
        omega)
      hmodLeN11
  have hweightBds : ∀ (n : ℤ) (u : Fin U),
      0 ≤ weight n u ∧ weight n u ≤ N ^ (weightG r_wt B : ℝ) := fun n u =>
    rowData.drawWeight_bounds (ν := Unit) hrWt1 hBge hCardCoord hN1
      rowRadius hrowRadLo rowValue rowTarget n (u, ())
  have hweightNn : ∀ (n : ℤ) (u : Fin U), 0 ≤ weight n u := fun n u => (hweightBds n u).1
  have hweightHi : ∀ (n : ℤ) (u : Fin U), weight n u ≤ N ^ (weightG r_wt B : ℝ) :=
    fun n u => (hweightBds n u).2
  let datum : Fin L → Fin U → LocalDatum shape :=
    fun n u => ptiiLocalDatum shape c scale hcNonint hscale d order hOrd0 hOrdCol posLabel twist htwistDeg
      ((A + (n.val : ℤ) : ℤ) : ℝ)
      (by linarith [(hsampleIcc (A + (n.val : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1])
      multNat hmultGe1 (1 + u.val) (by omega)
  let rootDatum : ℤ → LocalDatum shape := fun z =>
    ptiiLocalDatum shape c scale hcNonint hscale d order hOrd0 hOrdCol posLabel twist htwistDeg
      (if 1 ≤ z then (z : ℝ) else 1)
      (by split_ifs with hz1; exact_mod_cast (by omega : 0 < z); norm_num)
      multNat hmultGe1 1 le_rfl
  let badRow := (originalPowerRowBadCenters c scale modulus
    (fun row : OriginalPowerRowLabel (Fin 2) orderFin =>
      originalPowerPairMultiplier (first : ℤ) (second : ℤ) (originalPowerRowGroup row))
    originalPowerRowH originalPowerRowJ sample H (Y ^ (-tau))).image (fun z => (z - A).toNat)
  let badRootZ := powerRootBadCenters grid rootDatum sample
  let badRoot := badRootZ.image (fun z => (z - A).toNat)
  have hOrd0Eq : orderFin ⟨0, Nat.zero_lt_succ d⟩ = s_deg := by rw [hordDef]; exact hOrd0
  obtain ⟨hbadRowCard, hRowGood, hweightMeanLe, hbadRootCard⟩ :=
    ptii_row_and_root_prep fixed orderFin rfl rfl hrWt1 hBge hUpos rfl hHeqFreq hNeq hXeqRho hXpair
      hYpos hY1 hN1 hNge2 hpairPos hfirstBd hsecondBd hm1Mem hm2Mem hpairGood
      hordFinCol hOrdLo (hOrdHi ⟨0, Nat.zero_lt_succ d⟩) hcRhoR (by linarith)
      hmultPosPair hnormNat hrhoGe1 hrhoUpperPos hmodGe1 hmodLeTau hHleN hHleFreq hvLowLe
      grid hTargMod hQrefLo hrootEq herrRoot hER1Z A hAdef sample rfl hsampleOrd hsampleRange hsampleIcc
      rowData rowRadius rowValue rowTarget weight hrowOrder hrowMult hrowRadLo hrowRadHi
      (fun _ _ => rfl) (fun _ _ => rfl)
      rootDatum (fun _ _ => rfl)
      (fun n hn g => by
        have h1z : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith [(hsampleIcc n hn).1])
        dsimp only [rootDatum, ptiiLocalDatum]
        rw [ite_eq_left h1z, hmultPairEq]
        rfl)
      hRowY hWtY hRootCapY hOrd0Eq
  have hTransApply := ptii_translation_bound hAdef inner rowData rowRadius rowValue rowTarget weight
    badRow shift hNeq hXeqRho hYpos hN1 (by linarith) hmultPosPair hnormNat hOrdHi
    hLle2Y hOutHi hInHi rfl h3tauLeZ hInRange (fun _ _ => rfl) hshiftLe
    hrowOrder hrowMult hrowRadLo hrowRadHi hbadRowCard hRowGood
    rfl rfl rfl rfl (fun _ _ => rfl) hTransY hMoveY
  have hOffset := ptii_offset_tests fixed (localEpsilon fixed) N Y X rho c scale d order r_an
    multNat posLabel hFixedRetMult hFixedRetBase (fun _ _ j₁ j₂ h => hinj h)
    grid A A_nat L U Z (badRow ∪ badRoot) weight hweightNn datum
    tau zeta gain_taylor epsilon_in eta tau_arc rhoUpper vHigh r_an
    hYpos hY1 (by omega) (by omega) hLpos rfl hNeq hAdef hXeqRho hrhoGe1 hrhoLe
    hmultNatPos (fun g => by rw [← hmultPairEq]; exact hnormNat g)
    (fun h hh => (hOrdMax h hh).trans hsLeR)
    (fun h hh => by have h0 := hOrdHi ⟨h, by omega⟩; rw [hordDef] at h0; exact h0)
    hposX (by linarith) h2zeta1Z hTargPos hTargLeEta hQref4 hQrefHi hOutHi
    hLle2Y hFixedOff hInRange
    (fun n hn hnot => hweightMeanLe n hn (fun hb => hnot (Finset.mem_union_left _ hb)))
    (fun _ _ _ => rfl) harcZ hTayY hArcY
  have hHyp := ptii_piece_localHypotheses fixed order orderFin hordDef grid hFixedMass
    hYpos hN1 hLle2Y A hAdef sample rfl badRow badRoot badRootZ rfl weight hweightNn hweightMeanLe
    datum rootDatum rfl slope multNat posLabel hposD
    (fun _ _ => rfl) (fun _ => rfl)
    (fun n _ z _ hz hmem => by
      have h1z : 1 ≤ z := by exact_mod_cast (show (1 : ℝ) ≤ (z : ℝ) by linarith [(hsampleIcc z hmem).1])
      rw [hz] at h1z
      simp [rootDatum, datum, ptiiLocalDatum, hz, h1z])
    (fun n u => by change ((1 + u.val : ℕ) : ℤ) = _; push_cast; rfl)
    (fun _ _ _ => rfl)
    (fun n u => by
      change rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val) = _
      dsimp only [rowData, rowRadius, rowValue, rowTarget, originalPowerRowWeight, modulus]
      have hf : originalPowerPairMultiplier (first : ℤ) (second : ℤ) = fun g => (multNat g : ℝ) :=
        funext hmultPairEq
      rw [hf]; push_cast; rfl)
    hSlopeAll hAffAll hOffset
  let cfg : WindowConfiguration template X params.scalePower 2 first second twist :=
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
      multiplier := multNat
      multiplier_pos := hmultGe1
      multiplier_eq := fun g => by
        dsimp only [multNat]
        by_cases hg : g.val = 0
        · rw [ite_eq_left (Fin.ext hg : g = (0 : Fin 2)), ite_eq_left hg]
        · rw [ite_eq_right (fun h : g = (0 : Fin 2) => hg (congrArg Fin.val h)), ite_eq_right hg]
      model_eq := fun idx label z => by
        change (powerTypeIIPolynomial c scale d order
          ((A + ((originalPairEnumeration L U idx).1.val : ℤ) : ℤ) : ℝ)
          (multNat label.1 : ℝ) (position label.2.2 : ℝ)).eval z =
          windowOriginalModel template (multNat label.1)
            (A + ((originalPairEnumeration L U idx).1.val : ℤ)) (position label.2.2) z
        rw [powerTypeIIPolynomial_eval]
        change _ = ∑ h ∈ Finset.range (⌊c⌋₊ + 1), _
        rw [hfloorC]
        rfl
      twist_eq := fun idx z =>
        powerShiftedTwist_eval shape twist (fun g => (multNat g : ℝ)) _ z }
  have hfloorCfg : Automata.originalAutomaticFloorBounds cfg :=
    ptii_piece_floorBounds hscale hc hnonint template cfg order hAdef rfl
      (fun _ => rfl)
      (fun _ => by change ((1 + _ : ℕ) : ℤ) = _; push_cast; rfl)
      (fun _ _ => rfl)
      hWinEq hX1 hYpos hY1 hXeqRho hrhoGe1 hrhoLe hNeq hmultNatPos
      (fun g => by rw [← hmultPairEq]; exact hnormNat g)
      (fun h hh => (hOrdMax h hh).trans hsLeR) (fun h hh => by have h0 := hOrdHi ⟨h, by omega⟩; rw [hordDef] at h0; exact h0)
      hInRange hshiftLe h3tauHalf hposX hepsInLe1 hepsLe1 hscZ htayHalf hlow1 hwinRoom hUpH hTayY
  obtain ⟨subBase, hsubEq⟩ := hSubAtN X params.scalePower first second twist cfg rfl hfloorCfg
  let sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
      params.termCap params.constant params.retainedPower params.constant :=
    widenWindowSubstitution subBase htCapLe hsubCLe hretLe hsubCLe hsubCPos.le
  let G : ℤ → ℂ := typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint)
    position output sel₁ sel₂ first second twist
  have hGnorm : ∀ z : ℤ, ‖G z‖ ≤ 1 :=
    norm_typeIIComparisonPiece_le_one frames hq (.power scale c hscale hc hnonint)
      position output houtput sel₁ sel₂ first second twist
  let floorBad : ℤ → ℝ := fun z =>
    if ∃ label : LocalLabel shape,
      circleNorm (scale * ((multNat label.1 : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤
        Y ^ (-gain_taylor)
    then 1 else 0
  have hfloorBds : ∀ z : ℤ, 0 ≤ floorBad z ∧ floorBad z ≤ 1 := fun z => by
    dsimp only [floorBad]; split_ifs <;> norm_num
  have hfloorSum : Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ)) ≤
      C_floor * Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) := by
    have hlab : ∀ label : LocalLabel shape,
        (((Finset.Ico A (A + (L : ℤ))).filter (fun z : ℤ =>
          circleNorm (scale * ((multNat label.1 : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤
            Y ^ (-gain_taylor))).card : ℝ) / Y ≤
          originalShiftedPowerCountConstant c r_an * Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) :=
      fun label => hNearY X rho (multNat label.1 : ℝ) (posLabel label : ℝ) sample gain_taylor
        hXeqRho hrhoGe1 hrhoLe (hmultNatPos label.1)
        (by rw [← hmultPairEq]; exact (hnormNat label.1).1)
        (by rw [← hmultPairEq]; exact (hnormNat label.1).2)
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label)
        hsampleOrd hsampleRange hgainTaylorPos (by linarith [hgainTaylorPos, hgainTaylorKappa]) le_rfl
    rw [hCfloorDef]
    simpa only [floorBad, posLabel, Int.cast_add, Int.cast_natCast] using
      ptii_floorBad_average_le (shape := shape) (L := L) (Y := Y)
        (Ccount := originalShiftedPowerCountConstant c r_an)
        (decay := gain_taylor / (4 * (r_an : ℝ))) hYpos A c scale gain_taylor multNat posLabel hlab
  let machEq : LocalLabel template.shape ≃ Fin 2 × Fin s :=
    comparisonTypeIILabelEquiv q hq s hs twistDegree htwist s_deg hs1
  have hsubPt : ∀ idx x t, sub.translated idx x t =
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => (machEq label).2)
        (fun label => if (machEq label).1.val = 0
          then comparisonRowKindAt sel₁ (machEq label).2
          else comparisonRowKindAt sel₂ (machEq label).2)
        (fun label => label.1.val)
        (cfg.data.datum idx) x.val t.val := fun idx x t => by
    change subBase.translated idx x t = _
    rw [congrFun (congrFun (congrFun hsubEq idx) x) t]
    rfl
  have hE1 := hTransApply G hGnorm
  have hE2 := hTransApply (fun z => (floorBad z : ℂ)) (fun z => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfloorBds z).1]; exact (hfloorBds z).2)
  have : Nonempty (Fin (localOuterLength cfg.scale)) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hOut1⟩⟩
  have : Nonempty (Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hIn1⟩⟩
  have herrBridge := power_intervalSum_sub_windowSubstitutionMean_le cfg sub hYpos A badRow badRoot
    weight hweightNn G hGnorm floorBad hfloorBds shift rfl
    (fun _ => rfl) (weightG r_wt B) (by norm_num : (0 : ℝ) ≤ 2) hweightHi hbadRowCard hweightMeanLe
    hE1 hE2
    (fun idx x t _ => ptii_piece_match frames hq hscale hc hnonint position output houtput
      template cfg sub machEq (fun _ => rfl) (fun _ => rfl) sel₁ sel₂ hsubPt hfloorCfg
      order hAdef rfl (fun _ => rfl)
      (fun _ => by change ((1 + _ : ℕ) : ℤ) = _; push_cast; rfl)
      (fun _ _ => rfl)
      hYpos hXeqRho hrhoGe1 hrhoLe hmultNatPos
      (fun g => by rw [← hmultPairEq]; exact hnormNat g)
      (fun h hh => (hOrdMax h hh).trans hsLeR) (fun h hh => by have h0 := hOrdHi ⟨h, by omega⟩; rw [hordDef] at h0; exact h0)
      hInRange hshiftLe hposX hTayY idx x t)
  have hGge1 : (1 : ℝ) ≤ (weightG r_wt B : ℝ) := by
    exact_mod_cast (weight_parameters_pos hrWt1 hBge).2.1
  have hE9' : N ^ (-(9 * (weightG r_wt B : ℝ))) ≤ Y ^ (-errExp * rhoUpper) :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hE9Z
  have hroot' : 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y ≤ 2 * Y ^ (-errExp * rhoUpper) := by
    have hle : ((Finset.range L ∩ badRoot).card : ℝ) ≤ (badRoot.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    calc 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y
        ≤ 2 * ((badRoot.card : ℝ) / Y) := by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hYpos.le) (by norm_num)
      _ ≤ 2 * Y ^ (-errExp * rhoUpper) := mul_le_mul_of_nonneg_left hbadRootCard (by norm_num)
  have hfloor' : 2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ))) ≤
      2 * C_floor * Y ^ (-errExp * rhoUpper) := by
    calc 2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ)))
        ≤ 2 * (C_floor * Y ^ (-(gain_taylor / (4 * (r_an : ℝ))))) :=
          mul_le_mul_of_nonneg_left hfloorSum (by norm_num)
      _ ≤ 2 * (C_floor * Y ^ (-errExp * rhoUpper)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEFZ hCfloorNn) (by norm_num)
      _ = 2 * C_floor * Y ^ (-errExp * rhoUpper) := by ring
  refine ⟨cfg, sub, herrBridge.trans ?_⟩
  rw [hCpieceDef]
  linarith [hE1Z, hE9', hroot', hfloor']

/-- Auxiliary lemma assembling the Type-II `WindowTranslation` across all `s * s` pieces for
a surviving pair `(first, second)`. -/
private theorem ptii_assemble_translation
    {q s : ℕ} (hq : 2 ≤ q)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ) (twistDegree : ℕ)
    (templatesBr : Fin s → WindowTemplate q (.power scale c hscale hc hnonint)
      (Finset.univ.image position) twistDegree)
    (params : WindowTransferParameters)
    {X Y errExp rhoUpper C_piece : ℝ}
    (interval : Arithmetic.SummationInterval X) (M_box Y_nat first second A_nat L : ℕ) (A : ℤ) (twist : ℝ[X])
    (hYeq : Y = (Y_nat : ℝ)) (hAdef : A = (A_nat : ℤ))
    (hYpos : 0 < Y)
    (hcapLe : s * s ≤ params.configurationCap)
    (hsumConst : (s : ℝ) * (s : ℝ) * C_piece ≤ params.constant)
    (hYerrToX : Y ^ (-errExp * rhoUpper) ≤ X ^ (-params.errorPower))
    (hcanonical :
      Arithmetic.rowCorrelation (Finset.Ico Y_nat (2 * Y_nat))
        (Arithmetic.productCutoffKernel
          (windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output n) twist)
          (interval.indices : Set ℕ)) first second =
      ∑ n ∈ Finset.Ico A_nat (A_nat + L),
        windowTwistedSequence X (fun _ k =>
          Automata.automaticComparisonSequence frames hq
            (.power scale c hscale hc hnonint) position output k) twist (first * n) *
        conj (windowTwistedSequence X (fun _ k =>
          Automata.automaticComparisonSequence frames hq
            (.power scale c hscale hc hnonint) position output k) twist (second * n)) ∧
      ∀ n ∈ Finset.Ico A_nat (A_nat + L), (Y_nat : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) < 2 * (Y_nat : ℝ))
    (hinnerIco : (pairCutoffInterval interval Y_nat first second).indices = Finset.Ico A_nat (A_nat + L))
    (cfgPair : ∀ sel₁ sel₂ : Fin s,
      WindowConfiguration (templatesBr sel₂) X params.scalePower 2 first second twist)
    (subPair : ∀ sel₁ sel₂ : Fin s,
      WindowSubstitution (cfgPair sel₁ sel₂) (Automata.comparisonCellFamily frames hq)
        params.termCap params.constant params.retainedPower params.constant)
    (herrPair : ∀ sel₁ sel₂ : Fin s,
      ‖(Y : ℂ)⁻¹ * intervalSum A L
          (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
            sel₁ sel₂ first second twist) -
        windowSubstitutionMean (subPair sel₁ sel₂)‖ ≤
        C_piece * Y ^ (-errExp * rhoUpper)) :
    Nonempty (WindowTranslation templatesBr (Automata.comparisonCellFamily frames hq)
      params X 2 first second twist
      ((Y_nat : ℂ)⁻¹ * Arithmetic.rowCorrelation (Finset.Ico Y_nat (2 * Y_nat))
        (Arithmetic.productCutoffKernel
          (windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output n) twist)
          (interval.indices : Set ℕ)) first second)) := by
  refine ⟨{
    pieceCount := s * s
    pieceCount_le := hcapLe
    templateIndex := fun k => (finProdFinEquiv.symm k).2
    configuration := fun k => cfgPair (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    substitution := fun k => subPair (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    translation_error := ?_ }⟩
  have htypeII_sum :
      (Y_nat : ℂ)⁻¹ * Arithmetic.rowCorrelation (Finset.Ico Y_nat (2 * Y_nat))
        (Arithmetic.productCutoffKernel
          (windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output n) twist)
          (interval.indices : Set ℕ)) first second =
      ∑ k : Fin (s * s),
        (Y : ℂ)⁻¹ * intervalSum A L
          (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 first second twist) := by
    rw [hcanonical.1, ← Finset.mul_sum, hYeq]
    have hprodSum :
        (∑ k : Fin (s * s),
          intervalSum A L
            (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
              (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 first second twist)) =
        ∑ sel₁ : Fin s, ∑ sel₂ : Fin s,
          intervalSum A L
            (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
              sel₁ sel₂ first second twist) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm _
        (fun p : Fin s × Fin s => intervalSum A L
          (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
            p.1 p.2 first second twist))
        (fun _ => rfl), Fintype.sum_prod_type]
    rw [hprodSum]
    dsimp only [intervalSum]
    have hpieces :
        (∑ sel₁ : Fin s, ∑ sel₂ : Fin s,
          ∑ k ∈ Finset.range L,
            typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
              sel₁ sel₂ first second twist (A + (k : ℤ))) =
        ∑ k ∈ Finset.range L,
          windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output n)
            twist (first * (A_nat + k)) *
          conj (windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output n)
            twist (second * (A_nat + k))) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s))) (t := Finset.range L)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkIco : A_nat + k ∈ Finset.Ico A_nat (A_nat + L) :=
        Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by linarith [Finset.mem_range.mp hk]⟩
      have hkInner : A_nat + k ∈ (pairCutoffInterval interval Y_nat first second).indices :=
        hinnerIco.symm ▸ hkIco
      have hkFilter : first * (A_nat + k) ∈ interval.indices ∧ second * (A_nat + k) ∈ interval.indices := by
        have hmem : A_nat + k ∈ (Finset.Ico Y_nat (2 * Y_nat)).filter
            (fun n => first * n ∈ interval.indices ∧ second * n ∈ interval.indices) := by
          simpa only [pairCutoffInterval] using hkInner
        exact (Finset.mem_filter.mp hmem).2
      have hsumPiece := sum_typeIIComparisonPiece_eq frames hq (.power scale c hscale hc hnonint)
        position output X first second twist (A_nat + k)
        (interval.lower _ hkFilter.1) (interval.upper _ hkFilter.1)
        (interval.lower _ hkFilter.2) (interval.upper _ hkFilter.2)
      have hAk : A + (k : ℤ) = ((A_nat + k : ℕ) : ℤ) := by rw [hAdef]; push_cast; rfl
      rw [hAk]
      exact hsumPiece
    have hico_eq :
        (∑ n ∈ Finset.Ico A_nat (A_nat + L),
          windowTwistedSequence X (fun _ m =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output m) twist (first * n) *
          conj (windowTwistedSequence X (fun _ m =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output m) twist (second * n))) =
        ∑ k ∈ Finset.range L,
          windowTwistedSequence X (fun _ m =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output m) twist (first * (A_nat + k)) *
          conj (windowTwistedSequence X (fun _ m =>
            Automata.automaticComparisonSequence frames hq
              (.power scale c hscale hc hnonint) position output m) twist (second * (A_nat + k))) := by
      rw [show Finset.Ico A_nat (A_nat + L) = Finset.Ico (0 + A_nat) (L + A_nat) by
            rw [zero_add, Nat.add_comm],
        ← Finset.sum_Ico_add, Nat.Ico_zero_eq_range]
    rw [hico_eq, ← hpieces]
    push_cast; rfl
  rw [htypeII_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin (s * s),
          ((Y : ℂ)⁻¹ * intervalSum A L
              (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
                (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 first second twist) -
            windowSubstitutionMean (subPair (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))‖
      ≤ ∑ k : Fin (s * s),
          ‖(Y : ℂ)⁻¹ * intervalSum A L
              (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
                (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 first second twist) -
            windowSubstitutionMean (subPair (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin (s * s), C_piece * Y ^ (-errExp * rhoUpper) :=
        Finset.sum_le_sum fun k _ => herrPair (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    _ = ((s : ℝ) * (s : ℝ) * C_piece) * Y ^ (-errExp * rhoUpper) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
    _ ≤ params.constant * Real.rpow X (-params.errorPower) :=
        mul_le_mul hsumConst hYerrToX (Real.rpow_nonneg hYpos.le _)
          (zero_le_one.trans params.constant_ge_one)

/-- Type-II preparation of a single branch for nonintegral-power inputs. Keeping all numeric
branch parameters abstract prevents `whnf` from unfolding `cap`, `zeta`, `denom_zeta`,
`ptiiVSeq`, `weightF`, or `weightG`. -/
private theorem ptii_single_branch_of_params
    {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c b : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree)
    (d s_deg r_an r_wt B : ℕ) (order : ℕ → ℕ) (orderFin : Fin (d + 1) → ℕ)
    (vHigh vLow tau zeta rhoUpper gain_taylor epsilon_in eta tau_arc windowLen cap : ℝ)
    (hfloorC : ⌊c⌋₊ = d) (hs1 : 1 ≤ s_deg) (hsLeR : s_deg ≤ r_an) (hdLeR : d + 2 ≤ r_an)
    (hr2 : 2 ≤ r_an) (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B) (hrAnWt : r_an ≤ r_wt)
    (hordDef : orderFin = fun h => order h.val)
    (hOrd0 : order 0 = s_deg) (hOrdCol : ∀ h ≤ d, order h ≤ s_deg - h)
    (hOrdMax : ∀ h ≤ d, order h ≤ s_deg)
    (hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 2) orderFin) ≤ B)
    (hbPos : 0 < b) (hbSmall : b ≤ 1 / 100)
    (hvHighPos : 0 < vHigh) (hvLowEq : vLow = zeta / 1000)
    (htauPos : 0 < tau) (htau100 : tau ≤ 1 / (100 * (r_wt : ℝ)))
    (htauKappa : tau ≤ largeDerivativeKappa r_an / 200)
    (htauD : tau ≤ vHigh / (12 * ((d + r_an + 1 : ℕ) : ℝ)))
    (htauSixth : tau ≤ 1 / 6) (htauB : tau ≤ b)
    (hFPos : (0 : ℝ) < (weightF r_wt B : ℝ))
    (hzetaPos : 0 < zeta) (hzetaV100 : zeta ≤ vHigh / 100) (hzetaTau100 : zeta ≤ tau / 100)
    (hzetaMov : 3 * ((r_an + 1 : ℕ) : ℝ) * tau + ((10 * r_an + 3 : ℕ) : ℝ) * zeta < vHigh)
    (hzetaWT : zeta ≤ tau / (1000 * (B : ℝ) * (weightF r_wt B : ℝ)))
    (hzetaRow : zeta * ((((2 * (d + 1) * s_deg : ℕ) : ℝ)) * (weightF r_wt B : ℝ) +
      10 * (weightG r_wt B : ℝ)) < tau / (4 * (r_an : ℝ)))
    (hzetaMod : zeta * ((11 * (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 2 hs1 (Or.inr rfl)).baseCount : ℕ) : ℝ) ≤ tau / 10)
    (hzetaFreqV : zeta * (weightF r_wt B : ℝ) ≤ vHigh / 2)
    (hzetaFreqTau : zeta * (weightF r_wt B : ℝ) ≤ tau / 100)
    (hfreqMargin : 2 * zeta * (weightF r_wt B : ℝ) < tau / 100)
    (hrhoUpperPos : 0 < rhoUpper) (hcRhoUpperLtR : c * rhoUpper < (r_an : ℝ) - 3)
    (hgainTaylorPos : 0 < gain_taylor) (hgainTaylorV4 : gain_taylor ≤ vHigh / 4)
    (hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200)
    (hepsInPos : 0 < epsilon_in) (hepsInLt1 : epsilon_in < 1)
    (hepsInRho : epsilon_in * rhoUpper ≤ 3 * tau)
    (hepsInCeil : c - ((d + 1 : ℕ) : ℝ) + epsilon_in * ((d + 1 : ℕ) : ℝ) + gain_taylor < 0)
    (hArcRho : (c - 1 + epsilon_in) * rhoUpper < (r_an : ℝ) - 1)
    (hetaPos : 0 < eta) (hetaLt : eta < c - 1) (hetaLe : eta ≤ (c - 1) / 2)
    (htauArcPos : 0 < tau_arc)
    (htauArcUpper : tau_arc ≤ min gain_taylor (min (largeDerivativeKappa r_an)
      (min (1 / 16 : ℝ) ((c - 1 - eta) / 16))))
    (hwin11 : 11 < windowLen) (hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen)
    (hcapPos : 0 < cap) (hcapD : cap ≤ 1 / (1000000 * 120 : ℝ))
    (hcapEta : zeta * ((120 : ℝ) * cap) ≤ eta)
    (hcapArc : 3 * zeta * cap ≤ min gain_taylor tau_arc / 2) :
    ∃ (templatesBr : Fin s → WindowTemplate q (.power scale c hscale hc hnonint)
          (Finset.univ.image position) twistDegree)
      (epsBr scalePowerBr errExpBr retainedPowerBr constantBr : ℝ) (termCapBr : ℕ),
      0 < epsBr ∧ epsBr ≤ 1 ∧ 0 < scalePowerBr ∧ 0 < errExpBr ∧
      0 < retainedPowerBr ∧ 1 ≤ constantBr ∧
      ∀ᶠ Y : ℝ in atTop,
        ∀ (params : WindowTransferParameters),
          params.scalePower ≤ scalePowerBr →
          params.errorPower ≤ errExpBr →
          params.retainedPower ≤ retainedPowerBr →
          termCapBr ≤ params.termCap →
          constantBr ≤ params.constant →
          s * s ≤ params.configurationCap →
          ∀ (X pairScale : ℝ) (interval : Arithmetic.SummationInterval X) (M_box Y_nat : ℕ),
            1 ≤ X → Y = (Y_nat : ℝ) → 2 ≤ Y → 1 ≤ M_box →
            X = pairScale * Y → 0 < pairScale →
            Y ^ (b / 2) ≤ pairScale → Y ≤ X →
            X ^ (b / 2) ≤ Y →
            X / 4 < (M_box : ℝ) * Y → (M_box : ℝ) * Y < 2 * X →
            1 + b / 2 ≤ Real.log X / Real.log Y →
            Real.log X / Real.log Y ≤ rhoUpper →
            (∀ h : Fin (d + 1),
              -vLow ≤ (c - (h.val : ℝ)) * (Real.log X / Real.log Y) - (orderFin h : ℝ) ∧
              (c - (h.val : ℝ)) * (Real.log X / Real.log Y) - (orderFin h : ℝ) ≤ 1 - vHigh) →
            (∀ j : Fin s, (position j : ℝ) ≤ X ^ epsBr) →
            ∃ bad : Finset (ℕ × ℕ),
              bad ⊆ (Finset.Ico M_box (2 * M_box)).product (Finset.Ico M_box (2 * M_box)) ∧
              (bad.card : ℝ) ≤ params.constant * (M_box : ℝ) ^ 2 * Real.rpow X (-params.errorPower) ∧
              ∀ (twist : ℝ[X]), twist.natDegree ≤ twistDegree →
              ∀ first ∈ Finset.Ico M_box (2 * M_box), ∀ second ∈ Finset.Ico M_box (2 * M_box),
                (first, second) ∉ bad →
                Nonempty (WindowTranslation templatesBr (Automata.comparisonCellFamily frames hq)
                  params X 2 first second twist
                  ((Y_nat : ℂ)⁻¹ * Arithmetic.rowCorrelation (Finset.Ico Y_nat (2 * Y_nat))
                    (Arithmetic.productCutoffKernel
                      (windowTwistedSequence X (fun _ n =>
                        Automata.automaticComparisonSequence frames hq
                          (.power scale c hscale hc hnonint) position output n) twist)
                      (interval.indices : Set ℕ)) first second)) := by
  let data := comparisonGlobalData q hq s hs twistDegree htwist
  let shape : LocalShape := globalLocalShape data s_deg 2 hs1 (Or.inr rfl)
  let star : Fin shape.baseCount := ⟨0, by change 0 < 1; omega⟩
  let fixed (sel₂ : Fin s) : LocalFixed shape :=
    powerLocalFixedCapped shape star sel₂ windowLen cap hwin11 hcapPos
  let epsilon_loc (sel₂ : Fin s) : ℝ := localEpsilon (fixed sel₂)
  have hepsLocPos (sel₂ : Fin s) : 0 < epsilon_loc sel₂ := localEpsilon_pos (fixed sel₂)
  have hepsLocCap (sel₂ : Fin s) : epsilon_loc sel₂ ≤ cap :=
    powerLocalFixedCapped_localEpsilon_le shape star sel₂ windowLen cap hwin11 hcapPos
  have hepsLoc1M (sel₂ : Fin s) : epsilon_loc sel₂ ≤ 1 / 1000000 :=
    (hepsLocCap sel₂).trans (hcapD.trans (by norm_num))
  have hepsLocEta (sel₂ : Fin s) : zeta * ((120 : ℝ) * epsilon_loc sel₂) ≤ eta := by
    nlinarith only [hzetaPos, hepsLocCap sel₂, hcapEta]
  let templatesBr (sel₂ : Fin s) :
      WindowTemplate q (.power scale c hscale hc hnonint) (Finset.univ.image position) twistDegree :=
    powerTypeIITemplate hq hs hscale hc hnonint position hinj twistDegree htwist
      d s_deg hs1 hfloorC order hOrd0 hOrdCol (fixed sel₂)
  -- Uniform automatic substitution witnesses for all `(sel₁, sel₂)` pairs
  have hsubAll : ∀ p : Fin s × Fin s, ∃ (saving subC : ℝ) (tCap : ℕ), 0 < saving ∧ 0 < subC ∧
      ∀ᶠ N : ℝ in atTop, ∀ (X scalePower : ℝ) (groups first second : ℕ) (twist : ℝ[X])
        (configuration : WindowConfiguration (templatesBr p.2) X scalePower groups first second twist),
        configuration.scale = N → Automata.originalAutomaticFloorBounds configuration →
        ∃ substitution : WindowSubstitution configuration (Automata.comparisonCellFamily frames hq)
            tCap subC saving subC,
          substitution.translated = fun index x t =>
            Automata.automaticLocalProduct frames hq
              (uniformOutputMap output) (uniformOutputTest output)
              (fun label => label.2.2)
              (fun label => if label.1.val = 0
                then comparisonRowKindAt p.1 label.2.2
                else comparisonRowKindAt p.2 label.2.2)
              (fun label => label.1.val)
              (configuration.data.datum index) x.val t.val :=
    fun p => Automata.exists_eventual_automaticWindowSubstitution frames hq
      (uniformOutputMap output) (uniformOutputTest output)
      (norm_uniformOutputTest_le_one output houtput)
      (uniformOutputMap_zero_invariant hq output hzero)
      (templatesBr p.2)
      (fun label => label.2.2)
      (fun label => if label.1.val = 0
        then comparisonRowKindAt p.1 label.2.2
        else comparisonRowKindAt p.2 label.2.2)
      (fun label => label.1.val)
      (by
        change (if (⟨2 - 1, by decide⟩ : Fin 2).val = 0
          then comparisonRowKindAt p.1 (fixed p.2).reference.2.2
          else comparisonRowKindAt p.2 (fixed p.2).reference.2.2) = .balanced
        exact comparisonRowKindAt_self p.2)
  choose savingP subCP tCapP hsavingP hsubCP hEvSubP using hsubAll
  have hneP : (Finset.univ : Finset (Fin s × Fin s)).Nonempty :=
    ⟨(⟨0, hs⟩, ⟨0, hs⟩), Finset.mem_univ _⟩
  have hneS : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  let retainedPowerBr : ℝ := Finset.univ.inf' hneP savingP
  let subConstBr : ℝ := Finset.univ.sup' hneP subCP
  let termCapBr : ℕ := Finset.univ.sup' hneP tCapP
  have hretPos : 0 < retainedPowerBr :=
    (Finset.lt_inf'_iff hneP).mpr (fun p _ => hsavingP p)
  have hdPosR : (0 : ℝ) < (d : ℝ) := by
    have hd1 : 1 ≤ d := by
      rw [← hfloorC]; exact Nat.floor_pos.mpr hc.le
    exact_mod_cast (by omega : 0 < d)
  let epsBr : ℝ := min epsilon_in (zeta / ((d : ℝ) * rhoUpper))
  have hepsPos : 0 < epsBr := by dsimp only [epsBr]; positivity
  have hepsLe1 : epsBr ≤ 1 := (min_le_left _ _).trans hepsInLt1.le
  have hepsPosD : epsBr * (d : ℝ) * rhoUpper ≤ zeta := by
    have h := (le_div_iff₀ (mul_pos hdPosR hrhoUpperPos)).mp
      (min_le_right epsilon_in (zeta / ((d : ℝ) * rhoUpper)))
    linarith
  let rootExp (sel₂ : Fin s) : ℝ := if s_deg = 1 then 15 * zeta * epsilon_loc sel₂ else zeta / 4
  have hrootExpPos (sel₂ : Fin s) : 0 < rootExp sel₂ := by
    have h1 := hepsLocPos sel₂; dsimp only [rootExp]; split_ifs <;> positivity
  have hrootExpLeZeta (sel₂ : Fin s) : rootExp sel₂ ≤ zeta / 4 := by
    dsimp only [rootExp]; split_ifs
    · nlinarith only [hzetaPos, hepsLoc1M sel₂]
    · exact le_rfl
  let rootExpMin : ℝ := Finset.univ.inf' hneS rootExp
  have hrootExpMinPos : 0 < rootExpMin :=
    (Finset.lt_inf'_iff hneS).mpr (fun sel₂ _ => hrootExpPos sel₂)
  have hrootExpMinLe (sel₂ : Fin s) : rootExpMin ≤ rootExp sel₂ :=
    Finset.inf'_le rootExp (Finset.mem_univ sel₂)
  have hrootExpMinLeZeta : rootExpMin ≤ zeta / 4 :=
    (hrootExpMinLe ⟨0, hs⟩).trans (hrootExpLeZeta ⟨0, hs⟩)
  let scalePowerBr : ℝ := (b / 2) * zeta
  have hscalePowerPos : 0 < scalePowerBr := by dsimp only [scalePowerBr]; positivity
  let errExpBr : ℝ := min (zeta / rhoUpper)
    (min (rootExpMin / rhoUpper) (min (gain_taylor / (4 * (r_an : ℝ) * rhoUpper)) ((tau / 20) / rhoUpper)))
  have herrExpPos : 0 < errExpBr := by dsimp only [errExpBr]; positivity
  let C_floor : ℝ := (Fintype.card (LocalLabel shape) : ℝ) * originalShiftedPowerCountConstant c r_an
  have hCfloorNn : 0 ≤ C_floor :=
    mul_nonneg (Nat.cast_nonneg _) (originalShiftedPowerCountConstant_pos c r_an).le
  let C_piece : ℝ := 6 + 2 * C_floor
  let constantBr : ℝ := max 16 (max subConstBr ((s : ℝ) * (s : ℝ) * C_piece))
  refine ⟨templatesBr, epsBr, scalePowerBr, errExpBr, retainedPowerBr, constantBr, termCapBr,
    hepsPos, hepsLe1, hscalePowerPos, herrExpPos, hretPos,
    (by norm_num : (1 : ℝ) ≤ 16).trans (le_max_left _ _), ?_⟩
  -- Gather all eventual-in-`Y` hypotheses across all `(sel₁, sel₂)` pieces
  have htend : Tendsto (fun Y : ℝ => Y ^ zeta) atTop atTop := tendsto_rpow_atTop hzetaPos
  have hEvGridAll (sel₂ : Fin s) := htend.eventually
    (eventually_exists_power_grid_and_slopes_capped (fixed sel₂) (hepsLocPos sel₂)
      (fun a ha => False.elim (ha (Fin.ext (by
        have haLt : a.val < 1 := a.isLt
        change a.val = 0
        omega))))
      (fun _ h1 h2 => powerLocalFixedCapped_mem_retained h1 h2)
      (powerLocalFixedCapped_target_budget rfl star sel₂ hwin11 hcapPos hcapD))
  have hEvModAll (sel₂ : Fin s) := htend.eventually
    (eventually_originalPowerModulus_bounds_capped (fixed sel₂) (hepsLocPos sel₂) (hepsLoc1M sel₂)
      (powerLocalFixedCapped_heightScale_le_ten shape star sel₂ windowLen cap hwin11 hcapPos)
      (targetExp := 120 * epsilon_loc sel₂)
      (by
        rw [powerTargetHeight_one_base rfl (fixed sel₂).reference.2.1]
        push_cast; exact le_rfl))
  have hEvAffAll (sel₂ : Fin s) := htend.eventually
    (ptii_eventually_localAffineForm (c := c) (scale := scale) (d := d) (fixed sel₂) order hOrd0 hOrdMax
      (hepsLocPos sel₂) (by linarith [hepsLoc1M sel₂]))
  have hEvRootAll (sel₂ : Fin s) :=
    eventually_powerRootTests_bad_count_capped rfl star sel₂ windowLen cap hwin11 hcapPos hcapD
      (targetExp := 120 * epsilon_loc sel₂)
      hc hcNonint hscale hvHighPos hzetaPos hzetaV100 (mul_pos (by norm_num) (hepsLocPos sel₂)) rfl
      ((hepsLocEta sel₂).trans hetaLe)
  have hEvSubAllN (p : Fin s × Fin s) := htend.eventually (hEvSubP p)
  have hEvBad := eventually_originalPowerPairFamily_bad_density c d
    (by
      have hle : (d : ℝ) ≤ c := by rw [← hfloorC]; exact Nat.floor_le (by linarith)
      exact lt_of_le_of_ne hle (fun heq => hcNonint ⟨(d : ℤ), by push_cast; exact heq⟩))
    (Cbox := 2) (b := b) (zeta := zeta) (F := (weightF r_wt B : ℝ)) (tau := tau)
    (by norm_num) hzetaPos.le hFPos.le htauPos (by linarith [htauB]) hfreqMargin
  have hEvRow := eventually_typeIIPowerRows_budgeted_nonresonance
    (c := c) (scale := scale) (tau := tau) (separation := b / 2)
    (lowerGap := vLow) (modPower := tau / 10) (frequencyPower := zeta * (weightF r_wt B : ℝ))
    hcNonint hscale htauPos (by positivity) (by linarith [htauB, hzetaFreqTau])
    (by nlinarith only [hvLowEq, hzetaPos, hzetaTau100, htauPos])
    (by linarith [htauSixth, hzetaFreqTau])
    d s_deg r_an hs1 hsLeR hr2 hFPos.le hzetaPos.le (by linarith [htauKappa]) hzetaRow
  have hEvWeight := eventually_paper_weight_means
    (ι := OriginalPowerRowCoordinate (Fin 2) orderFin)
    (κ := OriginalPowerRowLabel (Fin 2) orderFin)
    hrWt1 hBge hCardCoord htauPos hzetaPos hzetaWT
  have hEvTrans := eventually_common_weight_translation
    (ι := OriginalPowerRowCoordinate (Fin 2) orderFin)
    (κ := OriginalPowerRowLabel (Fin 2) orderFin)
    (ν := Unit) hrWt1 hBge hCardCoord htauPos (by linarith [htau100]) hzetaPos hzetaWT
    (badConstant := 1) (moveConstant := 1) (by norm_num) (by norm_num)
  have hEvMove := eventually_originalPowerRow_coordinate_movement
    (Group := Fin 2) (d := d) (r := r_an) orderFin
    (fun h => by rw [hordDef]; exact (hOrdMax h.val (by omega)).trans hsLeR)
    (by omega) hc hscale hvHighPos htauPos hzetaPos hzetaMov
  have hEvTaylor := eventually_powerTypeII_original_error c scale d r_an
    (epsilon := epsilon_in) (tau := tau) (rhoUpper := rhoUpper) (gap := vHigh) (gain := gain_taylor)
    hepsInPos.le htauPos.le hgainTaylorPos (by linarith [htauSixth]) hepsInRho
    hepsInCeil
    (by
      have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * ((d + r_an + 1 : ℕ) : ℝ))).mp htauD
      have h1 : 3 * tau * ((d + r_an + 1 : ℕ) : ℝ) ≤ vHigh / 4 := by
        linarith [show 12 * (((d + r_an + 1 : ℕ) : ℝ) * tau) = tau * (12 * ((d + r_an + 1 : ℕ) : ℝ)) by ring,
          show 3 * tau * ((d + r_an + 1 : ℕ) : ℝ) = 3 * (((d + r_an + 1 : ℕ) : ℝ) * tau) by ring]
      linarith [hvHighPos, hgainTaylorV4])
  have hEvNear := eventually_original_shifted_power_near_integer_count
    (rhoUpper := rhoUpper) (gain := gain_taylor)
    hc hcNonint hscale hepsInLt1 hgainTaylorPos r_an hr2 (by rw [hfloorC]; omega)
    (by linarith [hcRhoUpperLtR]) (by rw [hfloorC]; exact hepsInCeil)
  have hEvArc := eventually_originalRetainedPower_arc_count
    (rhoUpper := rhoUpper) (gain := gain_taylor) (tau := tau_arc)
    hc hcNonint hscale hepsInPos.le hepsInLt1 hetaLt hgainTaylorPos r_an hr2 (by rw [hfloorC]; omega)
    hArcRho (by rw [hfloorC]; exact hepsInCeil) htauArcPos htauArcUpper
  have hEvMisc := ptii_eventual_Y_misc (scale := scale) (c := c) (rhoUpper := rhoUpper)
    (tau := tau) (zeta := zeta) (gain_taylor := gain_taylor) (tau_arc := tau_arc)
    (epsilon_loc_max := cap) (errExp := errExpBr) (rootExp := rootExpMin) (windowLen := windowLen)
    (r_an := r_an)
    hscale hc hrhoUpperPos (by omega) htauPos htauSixth hzetaPos hzetaTau100 hcapArc
    hgainTaylorPos htauArcPos hwinZeta (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hrootExpMinLeZeta
  filter_upwards [eventually_all.mpr hEvGridAll, eventually_all.mpr hEvModAll,
    eventually_all.mpr hEvAffAll, eventually_all.mpr hEvRootAll, eventually_all.mpr hEvSubAllN,
    hEvBad, hEvRow, hEvWeight, hEvTrans, hEvMove, hEvTaylor, hEvNear, hEvArc, hEvMisc]
    with Y hGridAll hModAll hAffAll hRootAll hSubAllN hBad hRowY hWtY hTransY hMoveY hTayY hNearY hArcY hMiscY
  obtain ⟨h4Z, h2tauZ, hsumTauZ, h3tauHalf, h2zeta1Z, hscZ, htayHalf, hlow1, hwinRoom,
    harcCapZ, hE1Z, hE9Z, hER1Z, hEFZ, hEPZ⟩ := hMiscY
  intro params hscaleLe herrorLe hretLe htermLe hconstLe hcapLe
  intro X pairScale interval M_box Y_nat hX1 hYeq hYge2 hM1 hXpair hpairPos hMscale hYleX
    hXbLeY hXYlo hXYhi hrhoLo hrhoHi hOrdBds hposCap
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  let N : ℝ := Y ^ zeta
  have hNge2 : 2 ≤ N := by linarith [h4Z]
  have hN_scale : X ^ params.scalePower ≤ N := by
    calc X ^ params.scalePower
        ≤ X ^ scalePowerBr := Real.rpow_le_rpow_of_exponent_le hX1 hscaleLe
      _ = (X ^ (b / 2)) ^ zeta := by dsimp only [scalePowerBr]; rw [Real.rpow_mul hXpos.le]
      _ ≤ Y ^ zeta := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hXbLeY hzetaPos.le
  have hYerrToX : Y ^ (-errExpBr * rhoUpper) ≤ X ^ (-params.errorPower) := by
    let rho := Real.log X / Real.log Y
    have hlogYpos : 0 < Real.log Y := Real.log_pos (by linarith)
    have hXeqRho : X = Y ^ rho := by
      rw [Real.rpow_def_of_pos hYpos, show Real.log Y * rho = Real.log X by
        dsimp only [rho]; field_simp [hlogYpos.ne']]
      exact (Real.exp_log hXpos).symm
    have h1 : Y ^ (-errExpBr * rhoUpper) ≤ X ^ (-errExpBr) := by
      rw [hXeqRho, ← Real.rpow_mul hYpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith only [herrExpPos, hrhoHi])
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  let firstZ : Finset ℤ := Finset.Ico (M_box : ℤ) (2 * (M_box : ℤ))
  have hfirstCard : (firstZ.card : ℝ) ≤ 2 * pairScale := by
    have hcard : firstZ.card = M_box := by simp [firstZ]; omega
    have hMle : (M_box : ℝ) ≤ 2 * pairScale := by
      have h1 : (M_box : ℝ) * Y < 2 * (pairScale * Y) := by rwa [← hXpair]
      nlinarith only [h1, hYpos]
    rw [hcard]; exact hMle
  have hfirstBd : ∀ n ∈ firstZ, (n : ℝ) ∈ Set.Icc (pairScale / 4) (4 * pairScale) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    have h1r : (M_box : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have h2r : (n : ℝ) < 2 * (M_box : ℝ) := by exact_mod_cast h2
    have hMlo : pairScale / 4 ≤ (M_box : ℝ) := by
      have hlo : pairScale * Y / 4 < (M_box : ℝ) * Y := by rwa [← hXpair]
      nlinarith only [hlo, hYpos]
    have hMhi : 2 * (M_box : ℝ) ≤ 4 * pairScale := by
      have hhi : (M_box : ℝ) * Y < 2 * (pairScale * Y) := by rwa [← hXpair]
      nlinarith only [hhi, hYpos]
    exact ⟨hMlo.trans h1r, h2r.le.trans hMhi⟩
  let H : ℕ := ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊
  have hHleFreq : (H : ℝ) ≤ (Y ^ zeta) ^ (weightF r_wt B : ℝ) := by
    rw [← Real.rpow_mul hYpos.le]; exact Nat.floor_le (by positivity)
  let badZ := originalPowerPairFamilyBad c d pairScale H (Y ^ (-(tau / 10))) firstZ firstZ
  let badNat : Finset (ℕ × ℕ) := badZ.image (fun p => (p.1.toNat, p.2.toNat))
  refine ⟨badNat, ?_, ?_, ?_⟩
  · intro pair hp
    obtain ⟨pz, hpz, rfl⟩ := Finset.mem_image.mp hp
    have hsub := originalPowerPairFamilyBad_subset c d pairScale H (Y ^ (-(tau / 10))) firstZ firstZ hpz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hsub
    obtain ⟨h1a, h1b⟩ := Finset.mem_Ico.mp h1
    obtain ⟨h2a, h2b⟩ := Finset.mem_Ico.mp h2
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  · have hbadDens := hBad pairScale H firstZ firstZ hMscale hHleFreq hfirstCard hfirstCard hfirstBd hfirstBd
    have hpairSq : pairScale ^ 2 ≤ 16 * (M_box : ℝ) ^ 2 := by
      have hMlo : pairScale ≤ 4 * (M_box : ℝ) := by
        have hlo : pairScale * Y / 4 < (M_box : ℝ) * Y := by rwa [← hXpair]
        nlinarith only [hlo, hYpos]
      nlinarith only [hMlo, hpairPos]
    have hbadCard : (badNat.card : ℝ) ≤ 16 * (M_box : ℝ) ^ 2 * Y ^ (-(tau / 20)) := by
      have h1 : (badNat.card : ℝ) ≤ (badZ.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have h2 : (badZ.card : ℝ) ≤ pairScale ^ 2 * Y ^ (-(tau / 20)) := by
        rw [mul_comm]; exact (div_le_iff₀ (pow_pos hpairPos 2)).mp hbadDens
      calc (badNat.card : ℝ) ≤ pairScale ^ 2 * Y ^ (-(tau / 20)) := h1.trans h2
        _ ≤ (16 * (M_box : ℝ) ^ 2) * Y ^ (-(tau / 20)) :=
            mul_le_mul_of_nonneg_right hpairSq (Real.rpow_nonneg hYpos.le _)
    have h16Le : (16 : ℝ) ≤ params.constant := (le_max_left _ _).trans hconstLe
    calc (badNat.card : ℝ)
        ≤ 16 * (M_box : ℝ) ^ 2 * Y ^ (-(tau / 20)) := hbadCard
      _ ≤ 16 * (M_box : ℝ) ^ 2 * X ^ (-params.errorPower) :=
          mul_le_mul_of_nonneg_left (hEPZ.trans hYerrToX) (by positivity)
      _ ≤ params.constant * (M_box : ℝ) ^ 2 * Real.rpow X (-params.errorPower) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16Le (sq_nonneg _))
            (Real.rpow_nonneg hXpos.le _)
  · intro twist htwistDeg first hfirst second hsecond hnotBad
    let innerInt := pairCutoffInterval interval Y_nat first second
    let A_nat : ℕ := naturalIntervalStart innerInt.indices
    let L : ℕ := innerInt.indices.card
    let A : ℤ := (A_nat : ℤ)
    have hcanonical := productCutoff_correlation_canonical_Ico
      (windowTwistedSequence X (fun _ n =>
        Automata.automaticComparisonSequence frames hq
          (.power scale c hscale hc hnonint) position output n) twist)
      interval Y_nat first second
    have hinnerEq := summationInterval_canonical_Ico innerInt
    -- Empty inner interval needs zero pieces
    by_cases hL0 : L = 0
    · refine ⟨{
        pieceCount := 0
        pieceCount_le := Nat.zero_le _
        templateIndex := Fin.elim0
        configuration := fun piece => Fin.elim0 piece
        substitution := fun piece => Fin.elim0 piece
        translation_error := ?_ }⟩
      have hzeroII : Arithmetic.rowCorrelation (Finset.Ico Y_nat (2 * Y_nat))
          (Arithmetic.productCutoffKernel
            (windowTwistedSequence X (fun _ n =>
              Automata.automaticComparisonSequence frames hq
                (.power scale c hscale hc hnonint) position output n) twist)
            (interval.indices : Set ℕ)) first second = 0 := by
        rw [hcanonical.1, show Finset.Ico A_nat (A_nat + L) = ∅ by simp [hL0], Finset.sum_empty]
      simp only [hzeroII, mul_zero, Fin.sum_univ_zero, sub_zero, norm_zero]
      exact mul_nonneg (zero_le_one.trans params.constant_ge_one) (Real.rpow_nonneg hXpos.le _)
    have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    have hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y := by
      intro n hn; rw [hYeq]; exact hcanonical.2 n hn
    have hnotBadZ : ((first : ℤ), (second : ℤ)) ∉ badZ := fun hz =>
      hnotBad (Finset.mem_image.mpr ⟨((first : ℤ), (second : ℤ)), hz, by simp⟩)
    have hnormNat : ∀ g : Fin 2,
        1 / 4 ≤ normalizedPowerMultiplier X Y (originalPowerPairMultiplier (first : ℤ) (second : ℤ) g) ∧
        normalizedPowerMultiplier X Y (originalPowerPairMultiplier (first : ℤ) (second : ℤ) g) ≤ 4 := by
      intro g
      rw [normalizedPowerMultiplier_eq_original_ratio _ hYpos hpairPos hXpair]
      have hm1B := Finset.mem_Ico.mp hfirst
      have hm2B := Finset.mem_Ico.mp hsecond
      have hm1Z : (first : ℤ) ∈ firstZ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hm2Z : (second : ℤ) ∈ firstZ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hmem : originalPowerPairMultiplier (first : ℤ) (second : ℤ) g ∈ Set.Icc (pairScale / 4) (4 * pairScale) := by
        dsimp only [originalPowerPairMultiplier]
        split_ifs
        · exact hfirstBd (first : ℤ) hm1Z
        · exact hfirstBd (second : ℤ) hm2Z
      exact ⟨(le_div_iff₀ hpairPos).mpr (by linarith [hmem.1]),
        (div_le_iff₀ hpairPos).mpr (by linarith [hmem.2])⟩
    have hcRhoR : c * (Real.log X / Real.log Y) ≤ (r_an : ℝ) - 3 :=
      (mul_le_mul_of_nonneg_left hrhoHi (by linarith)).trans hcRhoUpperLtR.le
    have hpiece (sel₁ sel₂ : Fin s) :
        ∃ (cfg : WindowConfiguration (templatesBr sel₂) X params.scalePower 2 first second twist)
          (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
            params.termCap params.constant params.retainedPower params.constant),
          ‖(Y : ℂ)⁻¹ * intervalSum A L
              (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
                sel₁ sel₂ first second twist) -
            windowSubstitutionMean sub‖ ≤
            C_piece * Y ^ (-errExpBr * rhoUpper) :=
      ptii_single_piece hq hs frames hscale hc hnonint hcNonint position hinj output houtput
        twistDegree htwist hs1 hsLeR hr2 hrWt1 hBge hrAnWt hrWt1 hfloorC
        order orderFin hordDef hOrd0 hOrdCol hOrdMax hCardCoord
        (fixed sel₂) (fun _ h => h) rfl rfl rfl
        (fun _ hmem => (Finset.mem_filter.mp hmem).2.1)
        (fun _ hmem => (Finset.mem_filter.mp hmem).2.2)
        sel₁ sel₂ hvHighPos htauPos hzetaPos hzetaTau100 hzetaMod hzetaFreqV hzetaFreqTau
        hvLowEq.le hbPos hrhoUpperPos htauKappa hgainTaylorPos hgainTaylorKappa
        hetaPos (hepsLocEta sel₂) hepsPos hepsLe1 (min_le_left _ _) hepsInLt1.le hepsPosD rfl
        (((min_le_right _ _).trans (min_le_left _ _)).trans
          (div_le_div_of_nonneg_right (hrootExpMinLe sel₂) hrhoUpperPos.le))
        rfl hCfloorNn rfl params (hsubCP (sel₁, sel₂))
        ((Finset.le_sup' tCapP (Finset.mem_univ (sel₁, sel₂))).trans htermLe)
        ((Finset.le_sup' subCP (Finset.mem_univ (sel₁, sel₂))).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans hconstLe)))
        (hretLe.trans (Finset.inf'_le savingP (Finset.mem_univ (sel₁, sel₂))))
        hXpair hpairPos rfl rfl hX1 hYge2 hYleX hNge2 hN_scale hM1 hfirst hsecond hfirstBd hfirstBd
        hnotBadZ hrhoLo hrhoHi hcRhoR (fun h => (hOrdBds h).1) (fun h => (hOrdBds h).2)
        hnormNat htwistDeg hLpos hInRange hposCap
        (hGridAll sel₂) (hModAll sel₂) (hAffAll sel₂) (hRootAll sel₂)
        (fun X0 scalePower0 first0 second0 twist0 cfg hsc hfl =>
          hSubAllN (sel₁, sel₂) X0 scalePower0 2 first0 second0 twist0 cfg hsc hfl)
        hRowY hWtY hTransY hMoveY hTayY hNearY hArcY
        h4Z h2tauZ hsumTauZ h3tauHalf h2zeta1Z hscZ htayHalf hlow1 hwinRoom
        (harcCapZ.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith only [hzetaPos, hepsLocCap sel₂]))
          (by norm_num)))
        hE1Z hE9Z hER1Z hEFZ
    have hpieceChoose : ∀ sel₁ sel₂ : Fin s,
        ∃ (cfg : WindowConfiguration (templatesBr sel₂) X params.scalePower 2 first second twist),
        ∃ (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
          params.termCap params.constant params.retainedPower params.constant),
          ‖(Y : ℂ)⁻¹ * intervalSum A L
              (typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output
                sel₁ sel₂ first second twist) -
            windowSubstitutionMean sub‖ ≤
            C_piece * Y ^ (-errExpBr * rhoUpper) := hpiece
    let cfgPair (sel₁ sel₂ : Fin s) := Classical.choose (hpieceChoose sel₁ sel₂)
    let subPair (sel₁ sel₂ : Fin s) := Classical.choose (Classical.choose_spec (hpieceChoose sel₁ sel₂))
    have herrPair (sel₁ sel₂ : Fin s) := Classical.choose_spec (Classical.choose_spec (hpieceChoose sel₁ sel₂))
    exact ptii_assemble_translation hq frames hscale hc hnonint position output twistDegree
      templatesBr params interval M_box Y_nat first second A_nat L A twist hYeq rfl hYpos hcapLe
      ((le_max_right subConstBr _).trans ((le_max_right 16 _).trans hconstLe))
      hYerrToX hcanonical hinnerEq.1 cfgPair subPair herrPair

/-- Computes scalar parameters for one Type-II branch `(k, orderTuple)` and
delegates immediately to `ptii_single_branch_of_params`. -/
private theorem ptii_single_branch
    {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c b : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree)
    (hb : 0 < b) (hbSmall : b ≤ 1 / 100)
    {d r_an r_wt B : ℕ} (hdEq : d = typeIPowerDegree c) (hrAnEq : r_an = typeIIPowerAnalyticOrder c b)
    (hrWtEq : r_wt = max r_an 1) (hBEq : B = max (r_wt + 10) (2 * (d + 1) * r_an ^ 2))
    {denom_zeta v₀ : ℝ}
    (hdenomEq : denom_zeta =
      max 100 (max (2 * ((10 * r_an + 3 : ℕ) : ℝ))
        (max (1000 * (B : ℝ) * (weightF r_wt B : ℝ))
          (max (8 * (r_an : ℝ) * (((2 * (d + 1) * r_an : ℕ) : ℝ) * (weightF r_wt B : ℝ) +
                10 * (weightG r_wt B : ℝ)))
            (max (200 * (weightF r_wt B : ℝ) + 1) (10 * ((11 * 1 : ℕ) : ℝ) + 1))))))
    (hv0Pos : 0 < v₀) (hv0Le1 : v₀ ≤ 1)
    (br : PTIIBranch d r_an) :
    let vSeq := ptiiVSeq c b d r_an r_wt denom_zeta v₀
    let vHigh := vSeq br.1.castSucc
    let vLow := vSeq br.1.succ
    let orderFin := ptiiOrderFin br.2
    ∃ (templatesBr : Fin s → WindowTemplate q (.power scale c hscale hc hnonint)
          (Finset.univ.image position) twistDegree)
      (epsBr scalePowerBr errExpBr retainedPowerBr constantBr : ℝ) (termCapBr : ℕ),
      0 < epsBr ∧ epsBr ≤ 1 ∧ 0 < scalePowerBr ∧ 0 < errExpBr ∧
      0 < retainedPowerBr ∧ 1 ≤ constantBr ∧
      ∀ᶠ Y : ℝ in atTop,
        ∀ (params : WindowTransferParameters),
          params.scalePower ≤ scalePowerBr →
          params.errorPower ≤ errExpBr →
          params.retainedPower ≤ retainedPowerBr →
          termCapBr ≤ params.termCap →
          constantBr ≤ params.constant →
          s * s ≤ params.configurationCap →
          ∀ (X pairScale : ℝ) (interval : Arithmetic.SummationInterval X) (M_box Y_nat : ℕ),
            1 ≤ X → Y = (Y_nat : ℝ) → 2 ≤ Y → 1 ≤ M_box →
            X = pairScale * Y → 0 < pairScale →
            Y ^ (b / 2) ≤ pairScale → Y ≤ X →
            X ^ (b / 2) ≤ Y →
            X / 4 < (M_box : ℝ) * Y → (M_box : ℝ) * Y < 2 * X →
            1 + b / 2 ≤ Real.log X / Real.log Y →
            Real.log X / Real.log Y ≤ 2 / b →
            (∀ h : Fin (d + 1),
              -vLow ≤ (c - (h.val : ℝ)) * (Real.log X / Real.log Y) - (orderFin h : ℝ) ∧
              (c - (h.val : ℝ)) * (Real.log X / Real.log Y) - (orderFin h : ℝ) ≤ 1 - vHigh) →
            (∀ j : Fin s, (position j : ℝ) ≤ X ^ epsBr) →
            ∃ bad : Finset (ℕ × ℕ),
              bad ⊆ (Finset.Ico M_box (2 * M_box)).product (Finset.Ico M_box (2 * M_box)) ∧
              (bad.card : ℝ) ≤ params.constant * (M_box : ℝ) ^ 2 * Real.rpow X (-params.errorPower) ∧
              ∀ (twist : ℝ[X]), twist.natDegree ≤ twistDegree →
              ∀ first ∈ Finset.Ico M_box (2 * M_box), ∀ second ∈ Finset.Ico M_box (2 * M_box),
                (first, second) ∉ bad →
                Nonempty (WindowTranslation templatesBr (Automata.comparisonCellFamily frames hq)
                  params X 2 first second twist
                  ((Y_nat : ℂ)⁻¹ * Arithmetic.rowCorrelation (Finset.Ico Y_nat (2 * Y_nat))
                    (Arithmetic.productCutoffKernel
                      (windowTwistedSequence X (fun _ n =>
                        Automata.automaticComparisonSequence frames hq
                          (.power scale c hscale hc hnonint) position output n) twist)
                      (interval.indices : Set ℕ)) first second)) := by
  dsimp only
  let vSeq := ptiiVSeq c b d r_an r_wt denom_zeta v₀
  let vHigh := vSeq br.1.castSucc
  let vLow := vSeq br.1.succ
  let order := ptiiOrderNat br.2
  let orderFin := ptiiOrderFin br.2
  let s_deg := orderFin ⟨0, Nat.zero_lt_succ d⟩
  obtain ⟨hd1, hdLtC, hcLtD1⟩ := typeIPowerDegree_bounds hc hcNonint
  have hfloorC : ⌊c⌋₊ = d := by rw [hdEq, Nat.floor_eq_iff (by linarith)]; exact ⟨hdLtC.le, hcLtD1⟩
  have hrAn4 : 4 ≤ r_an := by rw [hrAnEq]; exact typeIIPowerAnalyticOrder_ge_four c b
  have hrAn2 : 2 ≤ r_an := by omega
  have hrWt1 : 1 ≤ r_wt := by rw [hrWtEq]; omega
  have hBge : r_wt + 10 ≤ B := by rw [hBEq]; exact le_max_left _ _
  have hdenom100 : 100 ≤ denom_zeta := by rw [hdenomEq]; exact le_max_left _ _
  have hdenomPos : 0 < denom_zeta := by linarith
  obtain ⟨hvBounds, _⟩ := ptiiVSeq_bounds_and_strictAnti hc hb (r_an := r_an) (by omega) hrWt1
    hdenom100 hv0Pos hv0Le1 (d := d)
  have hvHighPos : 0 < vHigh := (hvBounds br.1.castSucc).1
  have hs1 : 1 ≤ s_deg := br.2.property.1
  have hsLeR : s_deg ≤ r_an := by
    have := (br.2.1 ⟨0, Nat.zero_lt_succ d⟩).isLt
    dsimp only [s_deg, orderFin, ptiiOrderFin]; omega
  have hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 2) orderFin) ≤ B := by
    have h1 := originalPowerRowCoordinate_card_le (Fin 2) orderFin (fun h => br.2.property.2 h)
    have h2 : s_deg ^ 2 ≤ r_an ^ 2 := Nat.pow_le_pow_left hsLeR 2
    simp only [Fintype.card_fin] at h1
    calc Fintype.card (OriginalPowerRowCoordinate (Fin 2) orderFin)
        ≤ 2 * (d + 1) * s_deg ^ 2 := h1
      _ ≤ 2 * (d + 1) * r_an ^ 2 := Nat.mul_le_mul_left _ h2
      _ ≤ B := by rw [hBEq]; exact le_max_right _ _
  let rhoUpper : ℝ := 2 / b
  have hrhoUpperPos : 0 < rhoUpper := by dsimp only [rhoUpper]; positivity
  have hcRhoUpperLtR : c * rhoUpper < (r_an : ℝ) - 3 := by
    have hceil := Nat.le_ceil (2 * (c + 2) / b)
    have h1 : c * rhoUpper = 2 * c / b := by dsimp only [rhoUpper]; ring
    have h2 : 2 * c / b ≤ 2 * (c + 2) / b := div_le_div_of_nonneg_right (by linarith) hb.le
    have h3 : (r_an : ℝ) = (⌈2 * (c + 2) / b⌉₊ : ℝ) + 4 := by
      rw [hrAnEq, typeIIPowerAnalyticOrder]; push_cast; rfl
    linarith [h1, h2, hceil, h3]
  let tau : ℝ := ptiiTauOf b d r_an r_wt vHigh
  have htauPos : 0 < tau := ptiiTauOf_pos hb (by omega) hrWt1 hvHighPos
  have htau100 : tau ≤ 1 / (100 * (r_wt : ℝ)) := min_le_left _ _
  have htauKappa : tau ≤ largeDerivativeKappa r_an / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have htauD : tau ≤ vHigh / (12 * ((d + r_an + 1 : ℕ) : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htauSixth : tau ≤ 1 / 6 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htauB : tau ≤ b :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hFPos : (0 : ℝ) < (weightF r_wt B : ℝ) := by
    exact_mod_cast (weight_parameters_pos hrWt1 hBge).2.2.2.1
  let zeta : ℝ := ptiiZetaOf c b d r_an r_wt denom_zeta vHigh
  have hzetaPos : 0 < zeta := ptiiZetaOf_pos hc hb (by omega) hrWt1 hdenomPos hvHighPos
  have hvLowEq : vLow = zeta / 1000 := rfl
  have hzetaLeV : zeta * denom_zeta ≤ vHigh := by
    dsimp only [zeta, ptiiZetaOf]; rw [div_mul_cancel₀ _ hdenomPos.ne']
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hzetaLeTau : zeta * denom_zeta ≤ tau := by
    dsimp only [zeta, ptiiZetaOf]; rw [div_mul_cancel₀ _ hdenomPos.ne']
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hzetaV100 : zeta ≤ vHigh / 100 := by nlinarith only [hzetaPos, hdenom100, hzetaLeV]
  have hzetaTau100 : zeta ≤ tau / 100 := by nlinarith only [hzetaPos, hdenom100, hzetaLeTau]
  have hzetaMov : 3 * ((r_an + 1 : ℕ) : ℝ) * tau + ((10 * r_an + 3 : ℕ) : ℝ) * zeta < vHigh := by
    have hd1' : 2 * ((10 * r_an + 3 : ℕ) : ℝ) ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_left _ _).trans (le_max_right _ _)
    have ht1 : 3 * ((r_an + 1 : ℕ) : ℝ) * tau ≤ vHigh / 4 := by
      have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * ((d + r_an + 1 : ℕ) : ℝ))).mp htauD
      have hle : ((r_an + 1 : ℕ) : ℝ) ≤ ((d + r_an + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r_an + 1 ≤ d + r_an + 1)
      nlinarith only [h0, hle, htauPos]
    nlinarith only [hzetaPos, hd1', hzetaLeV, ht1, hvHighPos]
  have hzetaWT : zeta ≤ tau / (1000 * (B : ℝ) * (weightF r_wt B : ℝ)) := by
    have hd1' : 1000 * (B : ℝ) * (weightF r_wt B : ℝ) ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hBPos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hBPos) hFPos)]
    nlinarith only [hzetaPos, hd1', hzetaLeTau]
  have hzetaRow : zeta * ((((2 * (d + 1) * s_deg : ℕ) : ℝ)) * (weightF r_wt B : ℝ) +
      10 * (weightG r_wt B : ℝ)) < tau / (4 * (r_an : ℝ)) := by
    have hd1' : 8 * (r_an : ℝ) * ((((2 * (d + 1) * r_an : ℕ) : ℝ)) * (weightF r_wt B : ℝ) +
        10 * (weightG r_wt B : ℝ)) ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hsr : ((2 * (d + 1) * s_deg : ℕ) : ℝ) ≤ ((2 * (d + 1) * r_an : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left _ hsLeR)
    have hstep1 : zeta * ((((2 * (d + 1) * s_deg : ℕ) : ℝ)) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) ≤
        zeta * ((((2 * (d + 1) * r_an : ℕ) : ℝ)) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hsr hFPos.le) le_rfl) hzetaPos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r_an : ℝ))]
    nlinarith only [hstep1, hzetaPos, hd1', hzetaLeTau, htauPos]
  have hzetaFreqTau : zeta * (weightF r_wt B : ℝ) ≤ tau / 200 := by
    have hd1' : 200 * (weightF r_wt B : ℝ) + 1 ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    nlinarith only [hzetaPos, hd1', hzetaLeTau]
  have hzetaMod : zeta * ((11 * (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      s_deg 2 hs1 (Or.inr rfl)).baseCount : ℕ) : ℝ) ≤ tau / 10 := by
    have hd1' : 10 * ((11 * 1 : ℕ) : ℝ) + 1 ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    change zeta * ((11 * 1 : ℕ) : ℝ) ≤ tau / 10
    norm_num at hd1' ⊢
    nlinarith only [hzetaPos, hd1', hzetaLeTau]
  have hzetaFreqV : zeta * (weightF r_wt B : ℝ) ≤ vHigh / 2 := by
    have htv : tau ≤ vHigh / 12 := by
      have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * ((d + r_an + 1 : ℕ) : ℝ))).mp htauD
      have h1 : (1 : ℝ) ≤ ((d + r_an + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + r_an + 1)
      nlinarith only [h0, h1, htauPos]
    linarith [hzetaFreqTau, htv]
  have hfreqMargin : 2 * zeta * (weightF r_wt B : ℝ) < tau / 100 := by
    have hd1' : 200 * (weightF r_wt B : ℝ) + 1 ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    nlinarith only [hzetaPos, hd1', hzetaLeTau]
  let gap_ceil : ℝ := (d : ℝ) + 1 - c
  have hgapCeilPos : 0 < gap_ceil := by dsimp only [gap_ceil]; rw [hdEq]; linarith [hcLtD1]
  let gain_taylor : ℝ := min (vHigh / 4) (min (gap_ceil / 4) (largeDerivativeKappa r_an / 200))
  have hkappaPos : 0 < largeDerivativeKappa r_an := by unfold largeDerivativeKappa; positivity
  have hgainTaylorPos : 0 < gain_taylor := by dsimp only [gain_taylor]; positivity
  have hgainTaylorV4 : gain_taylor ≤ vHigh / 4 := min_le_left _ _
  have hgainTaylorCeil : gain_taylor ≤ gap_ceil / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200 :=
    (min_le_right _ _).trans (min_le_right _ _)
  let epsilon_in : ℝ := min (1 / 2) (min (3 * tau / rhoUpper) (gap_ceil / (4 * ((d + 1 : ℕ) : ℝ))))
  have hepsInPos : 0 < epsilon_in := by dsimp only [epsilon_in]; positivity
  have hepsInLt1 : epsilon_in < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hepsInRho : epsilon_in * rhoUpper ≤ 3 * tau :=
    (le_div_iff₀ hrhoUpperPos).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hepsInCeil : c - ((d + 1 : ℕ) : ℝ) + epsilon_in * ((d + 1 : ℕ) : ℝ) + gain_taylor < 0 := by
    have hmin : epsilon_in ≤ gap_ceil / (4 * ((d + 1 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((d + 1 : ℕ) : ℝ))).mp hmin
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1 ⊢; dsimp only [gap_ceil] at hgainTaylorCeil; linarith
  have hArcRho : (c - 1 + epsilon_in) * rhoUpper < (r_an : ℝ) - 1 := by
    have : (c - 1 + epsilon_in) * rhoUpper ≤ c * rhoUpper :=
      mul_le_mul_of_nonneg_right (by linarith [hepsInLt1]) hrhoUpperPos.le
    linarith [this, hcRhoUpperLtR]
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
  have hdLeR : d + 2 ≤ r_an := by
    have h1 : 200 * (c + 2) ≤ 2 * (c + 2) / b := by
      rw [le_div_iff₀ hb]
      nlinarith only [hbSmall, hc]
    have h2 : (d : ℝ) + 2 < 200 * (c + 2) := by
      have hdlt : (d : ℝ) < c := by rw [hdEq]; exact hdLtC
      linarith [hdlt, hc]
    have h3 : d + 2 ≤ ⌈2 * (c + 2) / b⌉₊ := by
      exact_mod_cast (show ((d + 2 : ℕ) : ℝ) ≤ (⌈2 * (c + 2) / b⌉₊ : ℝ) by
        push_cast; linarith [Nat.le_ceil (2 * (c + 2) / b), h1, h2])
    rw [hrAnEq, typeIIPowerAnalyticOrder]; omega
  exact ptii_single_branch_of_params hq hs frames hscale hc hnonint hcNonint
    position hinj output houtput hzero twistDegree htwist
    d s_deg r_an r_wt B order orderFin
    vHigh vLow tau zeta rhoUpper gain_taylor epsilon_in eta tau_arc windowLen cap
    hfloorC hs1 hsLeR hdLeR hrAn2 hrWt1 hBge (by rw [hrWtEq]; exact le_max_left _ _)
    (by funext h; simp [order, orderFin, ptiiOrderNat, ptiiOrderFin, h.isLt])
    (by dsimp only [order, ptiiOrderNat]; simp [s_deg, orderFin, ptiiOrderFin])
    (fun h hh => by
      dsimp only [order, ptiiOrderNat]; split_ifs with hlt
      · exact br.2.property.2 ⟨h, hlt⟩
      · omega)
    (fun h hh => by
      dsimp only [order, ptiiOrderNat]; split_ifs with hlt
      · have hcol := br.2.property.2 ⟨h, hlt⟩
        change (br.2.1 ⟨h, hlt⟩).val ≤ s_deg - h at hcol
        omega
      · omega)
    hCardCoord hb hbSmall hvHighPos hvLowEq
    htauPos htau100 htauKappa htauD htauSixth htauB hFPos
    hzetaPos hzetaV100 hzetaTau100 hzetaMov hzetaWT hzetaRow hzetaMod
    hzetaFreqV (by linarith [hzetaFreqTau, htauPos]) hfreqMargin
    hrhoUpperPos hcRhoUpperLtR hgainTaylorPos hgainTaylorV4 hgainTaylorKappa
    hepsInPos hepsInLt1 hepsInRho hepsInCeil hArcRho
    hetaPos hetaLt le_rfl htauArcPos le_rfl
    hwin11 hwinZeta hcapPos hcapD hcapEta hcapArc

/-! ### Type-II preparation theorem for nonintegral powers -/

/-- Paper: `b:aut-comparison`, `b:sp-sep`, `b:sp-powerscales`,
`b:sp-root`, `b:sp-II`, `b:sp-bil`, `b:sp-trans`, `window:substitution`.
Constructs the unconditional Type-II `WindowTemplate` family (indexed over all
finite gap-recursion branches and target positions) and eventual exceptional pair
set plus `WindowTranslation` across all `s * s` pieces for any nonintegral real
power input `x ↦ scale * x ^ c` (`0 < scale`, `1 < c`, `c ∉ ℤ`), base `q ≥ 2`,
finite family of `ResetFrame` automata at injective integer shifts `position`,
bounded zero-invariant outputs, twist degree `1 ≤ twistDegree`, and outer cutoff
exponent `0 < b ≤ 1 / 100`. -/
theorem exists_powerComparison_typeII_preparation
    {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree)
    {b : ℝ} (hb : 0 < b) (hbSmall : b ≤ 1 / 100) :
    ∃ (templateCountII : ℕ)
      (templatesII : Fin templateCountII → WindowTemplate q (.power scale c hscale hc hnonint)
          (Finset.univ.image position) twistDegree)
      (scalePower errorPower retainedPower constant : ℝ) (termCap : ℕ),
      0 < scalePower ∧ 0 < errorPower ∧ 0 < retainedPower ∧ 1 ≤ constant ∧
      ∀ (params : WindowTransferParameters),
        params.cutoffPower = b →
        params.scalePower ≤ scalePower →
        params.errorPower ≤ errorPower →
        params.retainedPower ≤ retainedPower →
        termCap ≤ params.termCap →
        constant ≤ params.constant →
        s * s ≤ params.configurationCap →
        ∀ᶠ X : ℝ in atTop,
          ∀ (interval : Arithmetic.SummationInterval X) (M Y : ℕ), 1 ≤ M → 1 ≤ Y →
            Real.rpow X params.cutoffPower / 2 < (M : ℝ) →
            Real.rpow X params.cutoffPower / 2 < (Y : ℝ) →
            X / 4 < (M : ℝ) * (Y : ℝ) → (M : ℝ) * (Y : ℝ) < 2 * X →
            ∃ bad : Finset (ℕ × ℕ),
              bad ⊆ (Finset.Ico M (2 * M)).product (Finset.Ico M (2 * M)) ∧
              (bad.card : ℝ) ≤ params.constant * (M : ℝ) ^ 2 * Real.rpow X (-params.errorPower) ∧
              ∀ (twist : ℝ[X]), twist.natDegree ≤ twistDegree →
              ∀ first ∈ Finset.Ico M (2 * M), ∀ second ∈ Finset.Ico M (2 * M),
                (first, second) ∉ bad →
                Nonempty (WindowTranslation templatesII (Automata.comparisonCellFamily frames hq)
                  params X 2 first second twist
                  ((Y : ℂ)⁻¹ * Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
                    (Arithmetic.productCutoffKernel
                      (windowTwistedSequence X (fun _ n =>
                        Automata.automaticComparisonSequence frames hq
                          (.power scale c hscale hc hnonint) position output n) twist)
                      (interval.indices : Set ℕ)) first second)) := by
  have hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, hz⟩; exact hnonint z hz.symm
  let d : ℕ := typeIPowerDegree c
  obtain ⟨_, hdLtC, _⟩ := typeIPowerDegree_bounds hc hcNonint
  let r_an : ℕ := typeIIPowerAnalyticOrder c b
  have hrAn4 : 4 ≤ r_an := typeIIPowerAnalyticOrder_ge_four c b
  let r_wt : ℕ := max r_an 1
  let B : ℕ := max (r_wt + 10) (2 * (d + 1) * r_an ^ 2)
  let denom_zeta : ℝ :=
    max 100 (max (2 * ((10 * r_an + 3 : ℕ) : ℝ))
      (max (1000 * (B : ℝ) * (weightF r_wt B : ℝ))
        (max (8 * (r_an : ℝ) * (((2 * (d + 1) * r_an : ℕ) : ℝ) * (weightF r_wt B : ℝ) +
              10 * (weightG r_wt B : ℝ)))
          (max (200 * (weightF r_wt B : ℝ) + 1) (10 * ((11 * 1 : ℕ) : ℝ) + 1)))))
  let v₀ : ℝ := typeIIPowerInitialGap c b
  obtain ⟨hv0Pos, hv0Le1⟩ := typeIIPowerInitialGap_bounds hc hcNonint hb hbSmall
  let vSeq := ptiiVSeq c b d r_an r_wt denom_zeta v₀
  have hdenom100 : 100 ≤ denom_zeta := le_max_left _ _
  obtain ⟨hvBounds, hvAnti⟩ :=
    ptiiVSeq_bounds_and_strictAnti hc hb (d := d) (r_an := r_an) (r_wt := r_wt)
      (by omega) (by omega) hdenom100 hv0Pos hv0Le1
  have hbranches := fun br : PTIIBranch d r_an =>
    ptii_single_branch hq hs frames hscale hc hnonint hcNonint position hinj output houtput hzero
      twistDegree htwist hb hbSmall rfl rfl rfl rfl rfl hv0Pos hv0Le1 br
  choose templatesBr epsBr scaleBr errBr retBr constBr tCapBr
    hepsBrPos hepsBrLe1 hscaleBrPos herrBrPos hretBrPos hconstBr1 hEvBr using hbranches
  have hNonempty : (Finset.univ : Finset (PTIIBranch d r_an)).Nonempty := by
    let ord0 : PTIIOrderTuple d r_an :=
      ⟨fun h => if h.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
        by change 1 ≤ 1; exact le_rfl,
        fun h => by by_cases hh : h.val = 0 <;> simp [hh]⟩
    exact ⟨(⟨0, by omega⟩, ord0), Finset.mem_univ _⟩
  let templateCountII : ℕ := Fintype.card (PTIIBranch d r_an × Fin s)
  let equivIdx : Fin templateCountII ≃ PTIIBranch d r_an × Fin s :=
    (Fintype.equivFin (PTIIBranch d r_an × Fin s)).symm
  let templatesII : Fin templateCountII → WindowTemplate q (.power scale c hscale hc hnonint)
      (Finset.univ.image position) twistDegree :=
    fun k => templatesBr (equivIdx k).1 (equivIdx k).2
  let epsilon : ℝ := Finset.univ.inf' hNonempty epsBr
  let scalePower : ℝ := Finset.univ.inf' hNonempty scaleBr
  let errorPower : ℝ := Finset.univ.inf' hNonempty errBr
  let retainedPower : ℝ := Finset.univ.inf' hNonempty retBr
  let constant : ℝ := Finset.univ.sup' hNonempty constBr
  let termCap : ℕ := Finset.univ.sup' hNonempty tCapBr
  have hepsPos : 0 < epsilon := (Finset.lt_inf'_iff hNonempty).mpr (fun br _ => hepsBrPos br)
  have hscalePos : 0 < scalePower := (Finset.lt_inf'_iff hNonempty).mpr (fun br _ => hscaleBrPos br)
  have herrPos : 0 < errorPower := (Finset.lt_inf'_iff hNonempty).mpr (fun br _ => herrBrPos br)
  have hretPos : 0 < retainedPower := (Finset.lt_inf'_iff hNonempty).mpr (fun br _ => hretBrPos br)
  have hconst1 : 1 ≤ constant := by
    obtain ⟨br, hbr⟩ := hNonempty
    exact (hconstBr1 br).trans (Finset.le_sup' constBr hbr)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (eventually_all.mpr hEvBr)
  refine ⟨templateCountII, templatesII, scalePower, errorPower, retainedPower, constant, termCap,
    hscalePos, herrPos, hretPos, hconst1, ?_⟩
  intro params hcutoffEq hscaleLe herrorLe hretLe htermLe hconstLe hcapLe
  have hposAll : ∀ j : Fin s, ∀ᶠ X : ℝ in atTop, (position j : ℝ) ≤ X ^ epsilon :=
    fun j => (tendsto_rpow_atTop hepsPos).eventually (eventually_ge_atTop (position j : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < b / 2 by positivity)).eventually (eventually_ge_atTop (16 : ℝ)),
    (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop (4 * max Y₀ 2)),
    eventually_all.mpr hposAll]
    with Xreal hX1 hXb2 hXb hposCap
  have hXpos : 0 < Xreal := by linarith
  intro interval M Y hM1 hY1 hMU hYU hXYlo hXYhi
  rw [hcutoffEq] at hMU hYU
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hBox := Transfer.typeII_arithmetic_box_original_bounds hXpos hMU hYU hXYhi
  have hYgeMax : max Y₀ 2 ≤ (Y : ℝ) := by linarith [hBox.2.2.1, hXb]
  have hYgeY0 : Y₀ ≤ (Y : ℝ) := (le_max_left Y₀ 2).trans hYgeMax
  have hYge2 : 2 ≤ (Y : ℝ) := (le_max_right Y₀ 2).trans hYgeMax
  have hYgt1 : 1 < (Y : ℝ) := by linarith
  let pairScale : ℝ := Xreal / (Y : ℝ)
  have hpairPos : 0 < pairScale := div_pos hXpos hYpos
  have hXpair : Xreal = pairScale * (Y : ℝ) := by dsimp only [pairScale]; field_simp [hYpos.ne']
  have hMscale : (Y : ℝ) ^ (b / 2) ≤ pairScale := by
    have h1 : (Y : ℝ) ^ (b / 2) ≤ 4 * Xreal ^ (b / 2) := by
      calc (Y : ℝ) ^ (b / 2)
          ≤ (4 * Xreal ^ (1 - b)) ^ (b / 2) :=
            Real.rpow_le_rpow hYpos.le hBox.2.2.2 (by positivity)
        _ = (4 : ℝ) ^ (b / 2) * Xreal ^ ((1 - b) * (b / 2)) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hXpos.le _),
              ← Real.rpow_mul hXpos.le]
        _ ≤ 4 * Xreal ^ (b / 2) :=
            mul_le_mul
              (by
                calc (4 : ℝ) ^ (b / 2) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hbSmall])
                  _ = 4 := Real.rpow_one 4)
              (Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith only [hb, hbSmall]))
              (Real.rpow_nonneg hXpos.le _) (by norm_num)
    have h2 : 4 * Xreal ^ (b / 2) ≤ Xreal ^ b / 4 := by
      have hsq : Xreal ^ (b / 2) * Xreal ^ (b / 2) = Xreal ^ b := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      nlinarith only [hXb2, hsq, Real.rpow_nonneg hXpos.le (b / 2)]
    have h3 : Xreal ^ b / 4 ≤ pairScale := by
      dsimp only [pairScale]
      rw [le_div_iff₀ hYpos]
      calc Xreal ^ b / 4 * (Y : ℝ)
          ≤ Xreal ^ b / 4 * (4 * Xreal ^ (1 - b)) :=
            mul_le_mul_of_nonneg_left hBox.2.2.2 (by positivity)
        _ = Xreal ^ b * Xreal ^ (1 - b) := by ring
        _ = Xreal ^ (1 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        _ = Xreal := Real.rpow_one Xreal
    exact h1.trans (h2.trans h3)
  have hXbLeY : Xreal ^ (b / 2) ≤ (Y : ℝ) := by
    have hsq : Xreal ^ (b / 2) * Xreal ^ (b / 2) = Xreal ^ b := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have : 4 * Xreal ^ (b / 2) ≤ Xreal ^ b := by nlinarith only [hXb2, hsq, Real.rpow_nonneg hXpos.le (b / 2)]
    linarith [hBox.2.2.1, this]
  let rho : ℝ := Real.log Xreal / Real.log (Y : ℝ)
  have hlogYpos : 0 < Real.log (Y : ℝ) := Real.log_pos hYgt1
  have hrhoLo : 1 + b / 2 ≤ rho := by
    dsimp only [rho]
    rw [le_div_iff₀ hlogYpos]
    have hpowLe : (Y : ℝ) ^ (1 + b / 2) ≤ Xreal := by
      calc (Y : ℝ) ^ (1 + b / 2)
          ≤ (4 * Xreal ^ (1 - b)) ^ (1 + b / 2) :=
            Real.rpow_le_rpow hYpos.le hBox.2.2.2 (by positivity)
        _ = (4 : ℝ) ^ (1 + b / 2) * Xreal ^ ((1 - b) * (1 + b / 2)) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hXpos.le _),
              ← Real.rpow_mul hXpos.le]
        _ ≤ 16 * Xreal ^ (1 - b / 2) :=
            mul_le_mul
              (by
                calc (4 : ℝ) ^ (1 + b / 2) ≤ (4 : ℝ) ^ (2 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                  _ = 16 := by norm_num)
              (Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith only [hb, hbSmall]))
              (Real.rpow_nonneg hXpos.le _) (by norm_num)
        _ ≤ Xreal ^ (b / 2) * Xreal ^ (1 - b / 2) :=
            mul_le_mul_of_nonneg_right hXb2 (Real.rpow_nonneg hXpos.le _)
        _ = Xreal ^ (1 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        _ = Xreal := Real.rpow_one Xreal
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hpowLe
    rw [Real.log_rpow hYpos] at hlog
    linarith
  have hrhoHi : rho ≤ 2 / b := by
    dsimp only [rho]
    rw [div_le_iff₀ hlogYpos]
    have hXlePow : Xreal ≤ (Y : ℝ) ^ (2 / b) := by
      calc Xreal = Xreal ^ (1 : ℝ) := (Real.rpow_one Xreal).symm
        _ = Xreal ^ ((b / 2) * (2 / b)) := by congr 1; field_simp [hb.ne']
        _ = (Xreal ^ (b / 2)) ^ (2 / b) := Real.rpow_mul hXpos.le _ _
        _ ≤ (Y : ℝ) ^ (2 / b) := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hXbLeY (by positivity)
    have hlog := Real.log_le_log hXpos hXlePow
    rw [Real.log_rpow hYpos] at hlog
    linarith
  have hrhoGe1 : 1 ≤ rho := by linarith
  have hYleX : (Y : ℝ) ≤ Xreal := by
    have h1 : (Y : ℝ) ^ (1 : ℝ) ≤ (Y : ℝ) ^ rho := Real.rpow_le_rpow_of_exponent_le hYgt1.le hrhoGe1
    have hXeq : (Y : ℝ) ^ rho = Xreal := by
      rw [Real.rpow_def_of_pos hYpos, show Real.log (Y : ℝ) * rho = Real.log Xreal by
        dsimp only [rho]; field_simp [hlogYpos.ne']]
      exact Real.exp_log hXpos
    rw [Real.rpow_one] at h1
    exact h1.trans_eq hXeq
  have hfirst : 1 < c * rho := by nlinarith only [hc, hrhoGe1]
  have hupper : c * rho ≤ (r_an : ℝ) - 1 := by
    have hceil := Nat.le_ceil (2 * (c + 2) / b)
    have h1 : c * rho ≤ 2 * c / b := by
      calc c * rho ≤ c * (2 / b) := mul_le_mul_of_nonneg_left hrhoHi (by linarith)
        _ = 2 * c / b := by ring
    have h2 : 2 * c / b ≤ 2 * (c + 2) / b := div_le_div_of_nonneg_right (by linarith) hb.le
    have h3 : (r_an : ℝ) = (⌈2 * (c + 2) / b⌉₊ : ℝ) + 4 := by
      change (typeIIPowerAnalyticOrder c b : ℝ) = _; unfold typeIIPowerAnalyticOrder; push_cast; rfl
    linarith [h1, h2, hceil, h3]
  have hDegFam := localPowerDegree_family d r_an vSeq hvAnti (fun k => (hvBounds k).1)
    (hvBounds ⟨0, by omega⟩).2 c rho hdLtC hrhoGe1 hfirst hupper
  let kSel : Fin (d + 2) := firstLocalPowerGap d vSeq hvAnti c rho
  let ordSel : PTIIOrderTuple d r_an :=
    ⟨fun h => ⟨localPowerDegree d vSeq hvAnti c rho h.val,
        by
          have h1 := (hDegFam.2.2 h.val (by omega)).2
          have h2 := hDegFam.2.1
          omega⟩,
      hDegFam.1, fun h => (hDegFam.2.2 h.val (by omega)).2⟩
  let br : PTIIBranch d r_an := (kSel, ordSel)
  have hposBr : ∀ j : Fin s, (position j : ℝ) ≤ Xreal ^ epsBr br := fun j =>
    (hposCap j).trans (Real.rpow_le_rpow_of_exponent_le hX1 (Finset.inf'_le epsBr (Finset.mem_univ br)))
  obtain ⟨bad, hbadSub, hbadCard, hgood⟩ :=
    hY₀ (Y : ℝ) hYgeY0 br params
      (hscaleLe.trans (Finset.inf'_le scaleBr (Finset.mem_univ br)))
      (herrorLe.trans (Finset.inf'_le errBr (Finset.mem_univ br)))
      (hretLe.trans (Finset.inf'_le retBr (Finset.mem_univ br)))
      ((Finset.le_sup' tCapBr (Finset.mem_univ br)).trans htermLe)
      ((Finset.le_sup' constBr (Finset.mem_univ br)).trans hconstLe)
      hcapLe Xreal pairScale interval M Y hX1 rfl hYge2 hM1 hXpair hpairPos hMscale hYleX
      hXbLeY hXYlo hXYhi hrhoLo hrhoHi
      (fun h => (hDegFam.2.2 h.val (by omega)).1) hposBr
  refine ⟨bad, hbadSub, hbadCard, ?_⟩
  intro twist htwistDeg first hfirst second hsecond hnot
  obtain ⟨tr⟩ := hgood twist htwistDeg first hfirst second hsecond hnot
  exact ⟨embedWindowTranslation
    (fun sel₂ : Fin s => equivIdx.symm (br, sel₂))
    (fun sel₂ => by dsimp only [templatesII]; rw [equivIdx.apply_symm_apply]) tr⟩

end
end GelfondSarnak.AutomataComparison
