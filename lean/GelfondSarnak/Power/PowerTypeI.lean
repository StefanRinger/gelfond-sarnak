import GelfondSarnak.Power.PowerLocalAssembly
import GelfondSarnak.Power.TypeIScaleParameters
import GelfondSarnak.Power.OriginalTaylorUniform
import GelfondSarnak.Power.OriginalRowBadBudget
import GelfondSarnak.Power.TypeIRowNonresonance
import GelfondSarnak.Power.OriginalShiftedPowerCounting
import GelfondSarnak.Power.EventualActualLowerSlopes
import GelfondSarnak.Transfer.CommonWeightTranslation
import GelfondSarnak.Transfer.PolynomialArithmeticIntervals
import GelfondSarnak.Transfer.GlobalShape
import GelfondSarnak.Transfer.OriginalPairHypotheses

/-! # Unconditional Type-I arithmetic estimate for nonintegral powers

Proves `exists_typeI_power_arithmetic_estimate` (Paper `master:B`, power case;
`b:digital-estimate`, Type I) without GRH.

The proof is modularized into opaque-parameter private lemmas (`typeI_eventual_Y_misc`,
`typeI_single_modulus_bound`) so Lean never unfolds `denom_zeta`, `weightF`, or
`weightG` during per-modulus elaboration.

Also exports five auxiliary lemmas reused by `PowerTypeII.lean`:
- `carryDefect_le_four`
- `rowNonresonance_of_floor`
- `common_weight_translation_average_inner`
- `originalPairData_mass_le_of_good`
- `eventually_powerRootTests_bad_count_any`
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

open Classical Polynomial Filter Set Targets Parameters Transfer TestGeometry Arithmetic
open scoped BigOperators ComplexConjugate

/-! ### Auxiliary lemmas reused by `PowerTypeI` and `PowerTypeII` -/

/-- Upper bound `carryDefect q w ≤ 4` for all bases and digit weights. -/
theorem carryDefect_le_four (q : ℕ) (w : ℕ → ℝ) : carryDefect q w ≤ 4 := by
  unfold carryDefect
  linarith [Real.neg_one_le_cos (Real.pi * digitDefect q w)]

/-- Upgrade `Transfer.RowNonresonance` from integer floor cutoff `⌊bound⌋₊` to `bound`. -/
theorem rowNonresonance_of_floor {κ : Type*} [Fintype κ] {value : κ → ℝ}
    {bound gap : ℝ} (_hb : 0 ≤ bound)
    (h : Transfer.RowNonresonance value (⌊bound⌋₊ : ℝ) gap) :
    Transfer.RowNonresonance value bound gap := by
  intro f hf hbd
  apply h f hf
  intro i
  have h2 : |(f i : ℝ)| = ((f i).natAbs : ℝ) := by
    have hz : (|f i| : ℤ) = ((f i).natAbs : ℤ) := (Int.natCast_natAbs (f i)).symm
    calc |(f i : ℝ)| = ((|f i| : ℤ) : ℝ) := (Int.cast_abs (a := f i)).symm
      _ = (((f i).natAbs : ℤ) : ℝ) := by rw [hz]
      _ = ((f i).natAbs : ℝ) := Int.cast_natCast _
  have h1 : ((f i).natAbs : ℝ) ≤ bound := by linarith [hbd i]
  have hnat : (f i).natAbs ≤ ⌊bound⌋₊ := Nat.le_floor h1
  rw [h2]
  exact_mod_cast hnat

/-- Average the fixed-auxiliary `CommonWeightTranslation` bound over any finite inner law `inner`.
This eliminates any dependence of the `∀ᶠ Y` threshold on the `N`-dependent inner law type. -/
theorem common_weight_translation_average_inner {ι κ ι' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι']
    (data : RowCoordinates ι κ) (radius : ι → ℝ)
    (value : ℤ → κ → ℝ) (target : ℤ → ι → ℝ)
    {U : ℕ} [NeZero U] (inner : FiniteLaw ι')
    (Y : ℝ) (A : ℤ) (L : ℕ)
    (shift : Fin U → ι' → ℤ) (G : ℤ → ℂ) {E : ℝ}
    (hpoint : ∀ x : ι',
      ‖(Y : ℂ)⁻¹ * intervalSum A L G -
        (Y : ℂ)⁻¹ * intervalSum A L (fun n =>
          ((FiniteLaw.uniform (Fin U)).prod (FiniteLaw.uniform Unit)).complex
            (fun sample =>
              (data.drawWeight radius value target n sample : ℂ) * G (n + shift sample.1 x)))‖ ≤ E) :
    ‖(Y : ℂ)⁻¹ * intervalSum A L G -
      (Y : ℂ)⁻¹ * intervalSum A L (fun n =>
        ((FiniteLaw.uniform (Fin U)).prod inner).complex
          (fun p =>
            (data.weight radius (value n) (target n) (1 + p.1.val) : ℂ) *
              G (n + shift p.1 p.2)))‖ ≤ E := by
  have : Nonempty (Fin U) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne U)⟩⟩
  have hunit_simp (n : ℤ) (x : ι') :
      ((FiniteLaw.uniform (Fin U)).prod (FiniteLaw.uniform Unit)).complex
        (fun sample =>
          (data.drawWeight radius value target n sample : ℂ) * G (n + shift sample.1 x)) =
      (FiniteLaw.uniform (Fin U)).complex (fun u =>
        (data.weight radius (value n) (target n) (1 + u.val) : ℂ) * G (n + shift u x)) := by
    rw [FiniteLaw.prod_complex]
    simp only [FiniteLaw.uniform_complex, RowCoordinates.drawWeight, Fintype.card_unit,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton]
  have hsum_eq (n : ℤ) :
      ((FiniteLaw.uniform (Fin U)).prod inner).complex
        (fun p =>
          (data.weight radius (value n) (target n) (1 + p.1.val) : ℂ) *
            G (n + shift p.1 p.2)) =
      inner.complex (fun x =>
        ((FiniteLaw.uniform (Fin U)).prod (FiniteLaw.uniform Unit)).complex
          (fun sample =>
            (data.drawWeight radius value target n sample : ℂ) * G (n + shift sample.1 x))) := by
    have hr :
        inner.complex (fun x =>
          ((FiniteLaw.uniform (Fin U)).prod (FiniteLaw.uniform Unit)).complex
            (fun sample =>
              (data.drawWeight radius value target n sample : ℂ) * G (n + shift sample.1 x))) =
        inner.complex (fun x => (FiniteLaw.uniform (Fin U)).complex (fun u =>
          (data.weight radius (value n) (target n) (1 + u.val) : ℂ) * G (n + shift u x))) :=
      congrArg inner.complex (funext (hunit_simp n))
    rw [hr, FiniteLaw.prod_complex]
    simp only [FiniteLaw.complex, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  have hinner_pull :
      (Y : ℂ)⁻¹ * intervalSum A L G -
        (Y : ℂ)⁻¹ * intervalSum A L (fun n =>
          ((FiniteLaw.uniform (Fin U)).prod inner).complex
            (fun p =>
              (data.weight radius (value n) (target n) (1 + p.1.val) : ℂ) *
                G (n + shift p.1 p.2))) =
      inner.complex (fun x =>
        (Y : ℂ)⁻¹ * intervalSum A L G -
          (Y : ℂ)⁻¹ * intervalSum A L (fun n =>
            ((FiniteLaw.uniform (Fin U)).prod (FiniteLaw.uniform Unit)).complex
              (fun sample =>
                (data.drawWeight radius value target n sample : ℂ) *
                  G (n + shift sample.1 x)))) := by
    simp_rw [hsum_eq]
    rw [show inner.complex (fun x =>
        (Y : ℂ)⁻¹ * intervalSum A L G -
          (Y : ℂ)⁻¹ * intervalSum A L (fun n =>
            ((FiniteLaw.uniform (Fin U)).prod (FiniteLaw.uniform Unit)).complex
              (fun sample =>
                (data.drawWeight radius value target n sample : ℂ) *
                  G (n + shift sample.1 x)))) =
        (∑ x : ι', (inner.weight x : ℂ) * ((Y : ℂ)⁻¹ * intervalSum A L G)) -
        (∑ x : ι', (inner.weight x : ℂ) * ((Y : ℂ)⁻¹ * intervalSum A L (fun n =>
          ((FiniteLaw.uniform (Fin U)).prod (FiniteLaw.uniform Unit)).complex
            (fun sample =>
              (data.drawWeight radius value target n sample : ℂ) *
                G (n + shift sample.1 x))))) by
      simp only [FiniteLaw.complex, mul_sub, Finset.sum_sub_distrib]]
    have h1 :
        ∑ x : ι', (inner.weight x : ℂ) * ((Y : ℂ)⁻¹ * intervalSum A L G) =
        (Y : ℂ)⁻¹ * intervalSum A L G := by
      rw [← Finset.sum_mul]
      have htot : ∑ x : ι', (inner.weight x : ℂ) = 1 := by exact_mod_cast inner.total
      rw [htot, one_mul]
    rw [h1]
    congr 1
    simp only [FiniteLaw.complex, intervalSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_left_comm, mul_comm]
  rw [hinner_pull]
  calc ‖inner.complex _‖
      ≤ inner.real (fun x => ‖_‖) := FiniteLaw.norm_complex_le inner _
    _ ≤ inner.real (fun _ => E) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (hpoint x) (inner.nonneg x)
    _ = E := FiniteLaw.real_const inner E

/-- Upper bound `∑ index, pairData.mass index ≤ 4` for `originalPairData` with mass
`originalIntervalMass Y bad`. -/
theorem originalPairData_mass_le_of_good {shape : LocalShape} {L U : ℕ}
    {Y : ℝ} (hY : 0 < Y) (hL : (L : ℝ) ≤ 2 * Y)
    (bad : Finset ℕ) (weight : Fin L → Fin U → ℝ)
    (hweight : ∀ (n : Fin L) (u : Fin U), 0 ≤ weight n u)
    (datum : Fin L → Fin U → LocalDatum shape)
    (hmean : ∀ n : Fin L, n.val ∉ bad → Drawing.weightMean (weight n) ≤ 2) :
    ∑ index, (originalPairData (originalIntervalMass Y bad)
      (fun n => originalIntervalMass_nonneg hY.le bad n) weight hweight datum).mass index ≤ 4 := by
  have houter : ∑ n : Fin L, (if n.val ∈ bad then (0 : ℝ) else Y⁻¹) ≤ 2 := by
    calc ∑ n : Fin L, (if n.val ∈ bad then (0 : ℝ) else Y⁻¹)
        ≤ ∑ _n : Fin L, Y⁻¹ := by
          apply Finset.sum_le_sum
          intro n _
          split_ifs
          · exact inv_nonneg.mpr hY.le
          · exact le_rfl
      _ = (L : ℝ) * Y⁻¹ := by simp [Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 * Y * Y⁻¹ := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hY.le)
      _ = 2 := by field_simp [hY.ne']
  have hsum :
      ∑ index, (originalPairData (originalIntervalMass Y bad)
        (fun n => originalIntervalMass_nonneg hY.le bad n) weight hweight datum).mass index =
      ∑ n : Fin L, originalIntervalMass Y bad n *
        ((Fintype.card (Fin U) : ℝ)⁻¹ * ∑ u : Fin U, weight n u) := by
    have heq := Fintype.sum_equiv (originalPairEnumeration L U)
      (fun i => (originalPairData (originalIntervalMass Y bad)
        (fun n => originalIntervalMass_nonneg hY.le bad n) weight hweight datum).mass i)
      (fun p : Fin L × Fin U => originalIntervalMass Y bad p.1 * weight p.1 p.2 / (U : ℝ))
      (fun _ => rfl)
    rw [heq, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Fintype.card_fin]
    ring
  rw [hsum]
  calc ∑ n : Fin L, originalIntervalMass Y bad n *
        ((Fintype.card (Fin U) : ℝ)⁻¹ * ∑ u : Fin U, weight n u)
      ≤ ∑ n : Fin L, (if n.val ∈ bad then (0 : ℝ) else Y⁻¹) * 2 := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hbad : n.val ∈ bad
        · simp [originalIntervalMass, hbad]
        · have hm : (Fintype.card (Fin U) : ℝ)⁻¹ * ∑ u : Fin U, weight n u ≤ 2 := by
            simpa only [Drawing.weightMean, Fintype.card_fin, div_eq_inv_mul] using hmean n hbad
          simp only [originalIntervalMass, hbad, ite_false]
          exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hY.le)
    _ = (∑ n : Fin L, (if n.val ∈ bad then (0 : ℝ) else Y⁻¹)) * 2 := by rw [← Finset.sum_mul]
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_right houter (by norm_num)
    _ = 4 := by norm_num

/-- Paper: `b:sp-root`. Unified bad-root-center count dispatching `shape.degree = 1` vs
`2 ≤ shape.degree`. Reused by both `PowerTypeI` and `PowerTypeII`. -/
theorem eventually_powerRootTests_bad_count_any {shape : LocalShape} (fixed : LocalFixed shape)
    {c scale v zeta epsilon : ℝ} (hc : 1 < c) (hnonint : c ∉ Set.range Int.cast)
    (hscale : 0 < scale) (hv : 0 < v) (hzeta : 0 < zeta) (hzetaV : zeta ≤ v / 100)
    (heps : 0 < epsilon) (heps1M : epsilon ≤ 1 / 1000000)
    (hepsDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon ≤ 1)
    (hmargin : zeta * (1 / 1000000 : ℝ) ≤ (c - 1) / 2)
    (hHeightScale : ∀ a : Fin shape.baseCount, 10 ≤ fixed.heightScale a) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (X rho : ℝ) (grid : LocalGrid fixed epsilon (Y ^ zeta))
        (multiplier : Fin shape.groups → ℝ)
        (datum : ℤ → LocalDatum shape) (sample : Finset ℤ),
        X = Y ^ rho →
        1 ≤ rho →
        -(zeta / 1000) ≤ c * rho - (shape.degree : ℝ) →
        c * rho - (shape.degree : ℝ) ≤ 1 - v →
        (grid.targetModulus : ℝ) ≤ (Y ^ zeta) ^ (1 / 1000000 : ℝ) →
        (∀ g : Fin shape.groups,
          0 < multiplier g ∧
          1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
          normalizedPowerMultiplier X Y (multiplier g) ≤ 4) →
        (∀ n ∈ sample, (datum n).returnModulus = 1) →
        (∀ n ∈ sample, ∀ g : Fin shape.groups,
          (datum n).leading g =
            scale * multiplier g ^ c * powerBinomial c shape.degree *
              (n : ℝ) ^ (c - (shape.degree : ℝ))) →
        (∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
        ((powerRootBadCenters grid datum sample).card : ℝ) ≤
          Y * (if shape.degree = 1
            then (localRadix fixed epsilon (Y ^ zeta) : ℝ) ^ (-(30 : ℝ))
            else (Y ^ zeta) ^ (-(1 / 4 : ℝ))) := by
  by_cases hdeg : shape.degree = 1
  · filter_upwards [eventually_powerRootTests_bad_count_one fixed hdeg hc hnonint hscale hv hzeta
      hzetaV heps heps1M (by norm_num : (0 : ℝ) < 1 / 1000000) le_rfl hmargin hHeightScale]
      with Y hY
    intro X rho grid multiplier datum sample hX hrho _ hhi htarg hmult hret hlead hsample
    have hhi1 : c * rho - 1 ≤ 1 - v := by simpa only [hdeg, Nat.cast_one] using hhi
    simpa only [hdeg, ite_true] using hY X rho grid multiplier datum sample hX hrho hhi1 htarg hmult hret hlead hsample
  · have hdeg2 : 2 ≤ shape.degree := by have := shape.degree_pos; omega
    filter_upwards [eventually_powerRootTests_bad_count_ge_two fixed hdeg2 hc hnonint hscale hv
      hzeta hzetaV heps hepsDeg hHeightScale]
      with Y hY
    intro X rho grid multiplier datum sample hX _ hlo hhi htarg hmult hret hlead hsample
    simpa only [hdeg, ite_false] using hY X rho grid multiplier datum sample hX hlo hhi htarg hmult hret hlead hsample

/-- Position-uniform `LocalAffineForm` for Type-I power data whenever every position is `≤ N ^ 2`.
-/
private theorem eventually_powerTypeI_localAffineForm_of_bounds {shape : LocalShape}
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

/-! ### Auxiliary lemmas for `exists_typeI_power_arithmetic_estimate` -/

private def typeIRowLabelEquiv (s : ℕ) :
    Fin s ≃ OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s) where
  toFun j := ((⟨0, by decide⟩ : Fin 1), ⟨(⟨0, by decide⟩ : Fin 1), j⟩)
  invFun row := row.2.2
  left_inv _ := rfl
  right_inv row := by
    rcases row with ⟨g, ⟨h, j⟩⟩
    have hg : g = ⟨0, by decide⟩ := Fin.ext (by omega)
    have hh : h = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hg; subst hh; rfl

private def typeILocalDatum (shape : LocalShape) (c scale : ℝ)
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

private theorem floorBad_average_le {shape : LocalShape} {L : ℕ} {Y Ccount decay : ℝ}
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
    have hbij :
        ∑ n ∈ Finset.range L,
          (if ∃ label : LocalLabel shape,
            circleNorm (scale * ((m : ℝ) * ((A + (n : ℤ)) : ℝ) + (positions label : ℝ)) ^ c) ≤
              Y ^ (-gain) then (1 : ℝ) else 0) =
        ∑ z ∈ S,
          (if ∃ label : LocalLabel shape,
            circleNorm (scale * ((m : ℝ) * (z : ℝ) + (positions label : ℝ)) ^ c) ≤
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

private theorem rpow_neg_le_defect_rpow {Xreal errExp gain defect : ℝ}
    (hX : 1 ≤ Xreal) (hdefect4 : defect ≤ 4) (hgain0 : 0 ≤ gain) (h : 4 * gain ≤ errExp) :
    Xreal ^ (-errExp) ≤ Xreal ^ (-gain * defect) := by
  apply Real.rpow_le_rpow_of_exponent_le hX
  nlinarith

/-- Opaque-parameter eventual elementary growth bounds in `Y` for the Type-I proof. -/
private theorem typeI_eventual_Y_misc
    {scale c rhoUpper tau zeta gain_taylor tau_arc epsilon_loc errExp rootExp : ℝ}
    {s r_an : ℕ}
    (hrhoPos : 0 < rhoUpper) (hrAnPos : 0 < r_an)
    (htauPos : 0 < tau) (htauSixth : tau ≤ 1 / 6)
    (hzetaPos : 0 < zeta) (hzetaTau100 : zeta ≤ tau / 100)
    (hepsLocPos : 0 < epsilon_loc) (hepsLoc1M : epsilon_loc ≤ 1 / 1000000)
    (hepsLocArc : 3 * zeta * epsilon_loc ≤ min gain_taylor tau_arc / 2)
    (hgainTaylorPos : 0 < gain_taylor) (htauArcPos : 0 < tau_arc)
    (hrootDef : rootExp = if s = 1 then 15 * zeta * epsilon_loc else zeta / 4)
    (herrZeta : errExp ≤ zeta / rhoUpper)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (herrFloor : errExp ≤ gain_taylor / (4 * (r_an : ℝ) * rhoUpper)) :
    ∀ᶠ Y : ℝ in atTop,
      (4 : ℝ) ≤ Y ^ zeta ∧
      (2 : ℝ) ≤ Y ^ (2 * tau) ∧
      Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau) ∧
      Y ^ (3 * tau) ≤ Y ∧
      Y ^ (2 * zeta) + 1 ≤ Y ∧
      scale * (5 : ℝ) ^ c ≤ Y ^ (2 : ℝ) ∧
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
        6 * Y ^ (-(3 * zeta * epsilon_loc)) ∧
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
  have harc : ∀ᶠ Y : ℝ in atTop,
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
      6 * Y ^ (-(3 * zeta * epsilon_loc)) := by
    have hminPos : 0 < min gain_taylor tau_arc := lt_min hgainTaylorPos htauArcPos
    have hlt1 : -gain_taylor < -(3 * zeta * epsilon_loc) := by
      linarith [min_le_left gain_taylor tau_arc]
    have hlt2 : -tau_arc < -(3 * zeta * epsilon_loc) := by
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
    by_cases hsEq : s = 1
    · have hr1 : rootExp = 15 * zeta * epsilon_loc := by simp only [hrootDef, hsEq, ite_true]
      have : 15 * epsilon_loc ≤ 1 / 4 := by linarith
      nlinarith
    · have hr1 : rootExp = zeta / 4 := by simp only [hrootDef, hsEq, ite_false]
      linarith
  have hEF : ∀ᶠ Y : ℝ in atTop, Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) ≤ Y ^ (-errExp * rhoUpper) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have hrPos : (0 : ℝ) < 4 * (r_an : ℝ) := by positivity
    have := (le_div_iff₀ (mul_pos hrPos hrhoPos)).mp herrFloor
    have hdiv : errExp * rhoUpper ≤ gain_taylor / (4 * (r_an : ℝ)) := by
      rw [le_div_iff₀ hrPos]; linarith
    linarith
  filter_upwards [h4, h2tau, hsumTau, h3tauLe, h2zeta1, hsc, harc, hE1, hE9, hER1, hEF]
    with Y h1 h2 h3 h4' h5 h6 h7 h8 h9 h10 h11
  exact ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11⟩

/-- Auxiliary lemma proving pointwise agreement between the original power phase and
the local window product outside floor-boundary points. -/
private theorem typeI_agree_bound
    {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon_loc N Y Xreal rho c scale : ℝ)
    (weights : LocalWeights shape) (m : ℕ) (posLabel : LocalLabel shape → ℕ)
    (twist : Polynomial ℝ) (A : ℤ) (A_nat L U Z T : ℕ)
    (shift : Fin U → Fin Z × Fin T → ℤ)
    (datum : Fin L → Fin U → LocalDatum shape)
    (value : Fin L → Fin U → Fin Z × Fin T → ℂ)
    (G : ℤ → ℂ) (floorBad : ℤ → ℝ)
    (tau zeta gain_taylor epsilon_in epsilon rhoUpper windowLen v' : ℝ)
    (hYpos : 0 < Y) (hYgt1 : 1 < Y) (hXpos : 0 < Xreal) (hX1 : 1 ≤ Xreal) (hscale : 0 < scale)
    (hc : 1 < c) (hmPos : 0 < (m : ℝ)) (hmReal : 1 ≤ (m : ℝ))
    (hYeq : Y = Xreal / (m : ℝ)) (hNeq : N = Y ^ zeta)
    (hXeqRho : Xreal = Y ^ rho) (hrhoLe : rho ≤ rhoUpper)
    (hnormMult : normalizedPowerMultiplier Xreal Y (m : ℝ) = 1)
    (hSRange2 : c * rho ≤ (shape.degree : ℝ) + 1 - (0 : ℝ))
    (hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen)
    (hFixedWin : fixed.windowLength = windowLen)
    (hQa : ∀ a, 2 ≤ localBaseRadix fixed epsilon_loc N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hUpH : ∀ a, N ^ fixed.windowLength ≤
      (localBaseRadix fixed epsilon_loc N a : ℝ) ^ localUpperHeight fixed epsilon_loc N a)
    (h3tauLeZ : Y ^ (3 * tau) ≤ Y)
    (hscZ : scale * (5 : ℝ) ^ c ≤ Y ^ (2 : ℝ))
    (hepsLe1 : epsilon ≤ 1)
    (hpos : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon)
    (hposX : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon_in)
    (hGdef : ∀ z : ℤ, G z = originalPowerPhase shape scale c weights (fun _ => (m : ℝ))
      (fun label => (posLabel label : ℝ)) twist (z : ℝ))
    (hGnorm : ∀ z : ℤ, ‖G z‖ ≤ 1)
    (hfloorDef : ∀ z : ℤ, floorBad z =
      if ∃ label, circleNorm (scale * ((m : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
      then 1 else 0)
    (hvalDef : ∀ n u xt, value n u xt =
      e (Polynomial.eval ((xt.1.val : ℝ) + ((datum n u).step : ℝ) * (xt.2.val : ℝ)) (datum n u).twist) *
        localWindowProduct fixed epsilon_loc N weights (datum n u) xt.1.val xt.2.val)
    (hstepDef : ∀ n u, (datum n u).step = 1 + u.val)
    (hshiftDef : ∀ u xt, shift u xt = (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ))
    (htwistDef : ∀ n u, (datum n u).twist =
      powerShiftedTwist shape twist (fun _ => (m : ℝ)) ((A + (n.val : ℤ) : ℤ) : ℝ))
    (hpolyEq : ∀ n u label, (datum n u).polynomial label =
      powerTypeIPolynomial c scale shape.degree ((A + (n.val : ℤ) : ℤ) : ℝ) (m : ℝ) (posLabel label : ℝ))
    (hAdef : A = (A_nat : ℤ))
    (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hshiftLe : ∀ u xt, ((shift u xt).natAbs : ℝ) ≤ Y ^ (3 * tau))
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
    (hSUp : c * rho ≤ (shape.degree : ℝ) + 1 - v') :
    ∀ (n : Fin L) (u : Fin U) (xt : Fin Z × Fin T),
      ‖G (A + (n.val : ℤ) + shift u xt) - value n u xt‖ ≤
        2 * floorBad (A + (n.val : ℤ) + shift u xt) := by
  intro n u xt
  have _ := hSRange2
  by_cases hfb : ∃ label,
      circleNorm (scale * ((m : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) +
        (posLabel label : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
  · have hfb1 : floorBad (A + (n.val : ℤ) + shift u xt) = 1 := by
      rw [hfloorDef]; simp only [hfb, ite_true]
    rw [hfb1, mul_one]
    have hv1 : ‖value n u xt‖ ≤ 1 := by
      rw [hvalDef, norm_mul, norm_e, one_mul]
      simp only [localWindowProduct, norm_prod, norm_digitWindow, Finset.prod_const_one, le_refl]
    exact (norm_sub_le _ _).trans (by linarith [hGnorm (A + (n.val : ℤ) + shift u xt)])
  · have hfb0 : floorBad (A + (n.val : ℤ) + shift u xt) = 0 := by
      rw [hfloorDef]; simp only [hfb, ite_false]
    push Not at hfb
    rw [hfb0, mul_zero]
    have hmem : A_nat + n.val ∈ Finset.Ico A_nat (A_nat + L) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hcenter0 := hInRange (A_nat + n.val) hmem
    push_cast at hcenter0
    have hcenter : Y ≤ ((A + (n.val : ℤ) : ℤ) : ℝ) ∧ ((A + (n.val : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
      rw [hAdef]; push_cast; constructor <;> linarith [hcenter0.1, hcenter0.2, hYpos]
    have hshiftAbs : |(shift u xt : ℝ)| ≤ Y ^ (3 * tau) := by
      have hz : (|shift u xt| : ℤ) = ((shift u xt).natAbs : ℤ) := (Int.natCast_natAbs _).symm
      have hcast : |(shift u xt : ℝ)| = ((shift u xt).natAbs : ℝ) := by
        calc |(shift u xt : ℝ)| = ((|shift u xt| : ℤ) : ℝ) := (Int.cast_abs).symm
          _ = (((shift u xt).natAbs : ℤ) : ℝ) := by rw [hz]
          _ = ((shift u xt).natAbs : ℝ) := Int.cast_natCast _
      linarith [hshiftLe u xt]
    have hcast : ((A + (n.val : ℤ) : ℤ) : ℝ) +
        ((xt.1.val : ℝ) + ((datum n u).step : ℝ) * (xt.2.val : ℝ)) =
        ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) := by
      rw [hstepDef, hshiftDef]; push_cast; ring
    have hEq := originalPowerPhase_eq_localWindowProduct_of_approx
      fixed epsilon_loc N scale c weights (fun _ => (m : ℝ)) (fun label => (posLabel label : ℝ))
      twist ((A + (n.val : ℤ) : ℤ) : ℝ) (datum n u) xt.1.val xt.2.val (Y ^ (-gain_taylor))
      hQa hw (htwistDef n u) (by positivity)
      (fun label => by
        rw [hpolyEq n u label, hstepDef n u]
        exact hTayY Xreal rho (m : ℝ) ((A + (n.val : ℤ) : ℤ) : ℝ) (posLabel label : ℝ)
          ((xt.1.val : ℝ) + ((1 + u.val : ℕ) : ℝ) * (xt.2.val : ℝ))
          hXeqRho hrhoLe hmReal (by linarith [hnormMult]) (by linarith [hnormMult])
          hSUp hcenter.1 hcenter.2
          (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label)
          (by rw [show (xt.1.val : ℝ) + ((1 + u.val : ℕ) : ℝ) * (xt.2.val : ℝ) = (shift u xt : ℝ) by
                rw [hshiftDef]; push_cast; ring]; exact hshiftAbs))
      (fun label => by rw [hcast]; exact hfb label)
      (fun label => Int.floor_nonneg.mpr (mul_nonneg hscale.le (Real.rpow_nonneg (by
        rw [hcast]
        have hsh0 : 0 ≤ (shift u xt : ℝ) := by rw [hshiftDef]; positivity
        have : 0 ≤ ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) := by
          rw [Int.cast_add]; linarith [hcenter.1, hsh0, hYpos]
        positivity) c)))
      (fun label => by
        rw [hcast]
        have hshLe : (shift u xt : ℝ) ≤ Y := (le_abs_self _).trans (hshiftAbs.trans h3tauLeZ)
        have hhiA : ((A + (n.val : ℤ) : ℤ) : ℝ) ≤ 2 * Y := by
          rw [hAdef]; push_cast; linarith [hcenter0.2]
        have hmY : (m : ℝ) * Y = Xreal := by rw [hYeq]; field_simp [hmPos.ne']
        have hpX : (posLabel label : ℝ) ≤ Xreal :=
          (hpos label).trans
            (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hepsLe1)
        have hargLe : (m : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) + (posLabel label : ℝ) ≤ 5 * Xreal := by
          rw [Int.cast_add]; nlinarith only [hhiA, hshLe, hmY, hmPos, hpX]
        have hnn : 0 ≤ (m : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) + (posLabel label : ℝ) := by
          have hsh0 : 0 ≤ (shift u xt : ℝ) := by rw [hshiftDef]; positivity
          have : 0 ≤ ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) := by
            rw [Int.cast_add]; linarith [hcenter.1, hsh0, hYpos]
          positivity
        have hvalLt : scale * ((m : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) + (posLabel label : ℝ)) ^ c <
            N ^ fixed.windowLength := by
          have h1 : scale * ((m : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) + (posLabel label : ℝ)) ^ c ≤
              scale * (5 : ℝ) ^ c * Xreal ^ c := by
            calc _ ≤ scale * (5 * Xreal) ^ c :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hargLe (by linarith)) hscale.le
              _ = scale * (5 : ℝ) ^ c * Xreal ^ c := by rw [Real.mul_rpow (by norm_num) hXpos.le]; ring
          have h2 : scale * (5 : ℝ) ^ c * Xreal ^ c < Y ^ (zeta * windowLen) := by
            calc _ ≤ Y ^ (2 : ℝ) * (Y ^ rho) ^ c := by
                  rw [hXeqRho]; exact mul_le_mul_of_nonneg_right hscZ (Real.rpow_nonneg (by positivity) _)
              _ = Y ^ (2 + c * rho) := by rw [← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]; congr 1; ring
              _ < Y ^ (zeta * windowLen) := Real.rpow_lt_rpow_of_exponent_lt hYgt1
                  (by nlinarith only [hc, hrhoLe, hwinZeta])
          exact lt_of_le_of_lt h1 (by rw [hFixedWin, hNeq, ← Real.rpow_mul hYpos.le]; exact h2)
        have hfl : (⌊scale * ((m : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) + (posLabel label : ℝ)) ^ c⌋ : ℝ) <
            ((localBaseRadix fixed epsilon_loc N label.2.1 ^ localUpperHeight fixed epsilon_loc N label.2.1 : ℕ) : ℝ) :=
          (Int.floor_le _).trans_lt (hvalLt.trans_le (by simpa only [Nat.cast_pow] using hUpH label.2.1))
        exact_mod_cast hfl)
    rw [hvalDef, hEq, hGdef, hcast, sub_self, norm_zero]

/-- Auxiliary lemma proving `LocalOffsetTests` for the Type-I power model. -/
private theorem typeI_offset_tests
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
            push_cast [h1]
            ring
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

/-- Auxiliary lemma combining the normalized interval bound with local and error budgets. -/
private theorem typeI_combine_final_bound
    (data : GlobalData) {scale c : ℝ} {s r_wt B : ℕ} (hs1 : 1 ≤ s)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B)
    (positions : GlobalPosition data) (twist : Polynomial ℝ) (weights : GlobalDigitWeight data)
    (m A_nat L : ℕ) (A : ℤ) (hAdef : A = (A_nat : ℤ))
    (G : ℤ → ℂ) (floorBad : ℤ → ℝ) (badRoot : Finset ℕ)
    (hGdef : ∀ z : ℤ, G z = originalPowerPhase (globalLocalShape data s 1 hs1 (Or.inl rfl)) scale c
      weights (fun _ => (m : ℝ)) (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (z : ℝ))
    {Xreal Y N Qref rho rhoUpper zeta epsilon_loc c_loc C_loc mainExp errExp gain defect C_floor : ℝ}
    (hYeq : Y = Xreal / (m : ℝ)) (_hNeq : N = Y ^ zeta) (hXeqRho : Xreal = Y ^ rho)
    (hYpos : 0 < Y) (hY1 : 1 ≤ Y) (hX1 : 1 ≤ Xreal) (hN1 : 1 ≤ N)
    (hrhoLe : rho ≤ rhoUpper) (hrhoUpperPos : 0 < rhoUpper)
    (hdefect0 : 0 ≤ defect) (hdefect4 : defect ≤ 4)
    (hcLocPos : 0 < c_loc) (hzetaPos : 0 < zeta) (hepsLocPos : 0 < epsilon_loc) (hCLocPos : 0 < C_loc) (hCfloorNn : 0 ≤ C_floor)
    (hgainPos : 0 < gain) (hgainMain : gain ≤ mainExp) (hgainErr : 4 * gain ≤ errExp)
    (hmainDef : mainExp = c_loc * zeta * epsilon_loc / (2 * rhoUpper))
    (hQrefLo : Y ^ (zeta * epsilon_loc / 2) ≤ Qref)
    (hE1Z : N ^ (-(1 : ℝ)) ≤ Y ^ (-errExp * rhoUpper))
    (hE9Z : N ^ (-(9 : ℝ)) ≤ Y ^ (-errExp * rhoUpper))
    (hbadRootCard : (badRoot.card : ℝ) / Y ≤ Y ^ (-errExp * rhoUpper))
    (hfloorSum : Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ)) ≤
      C_floor * Y ^ (-errExp * rhoUpper))
    (hIntBound : ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ ≤
      C_loc * Qref ^ (-c_loc * defect) +
      3 * N ^ (-(1 : ℝ)) + 1 * N ^ (-(9 * (weightG r_wt B : ℝ))) +
      2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y +
      2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ)))) :
    ‖∑ n ∈ Finset.Ico A_nat (A_nat + L),
      digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m * n)‖ ≤
      (C_loc + 6 + 2 * C_floor) * (Xreal / (m : ℝ)) * Xreal ^ (-gain * defect) := by
  have hMainTerm : C_loc * Qref ^ (-c_loc * defect) ≤ C_loc * Xreal ^ (-gain * defect) := by
    apply mul_le_mul_of_nonneg_left _ hCLocPos.le
    have h1 : Qref ^ (-c_loc * defect) ≤ (Y ^ (zeta * epsilon_loc / 2)) ^ (-c_loc * defect) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hYpos _) hQrefLo
        (by nlinarith only [hcLocPos, hdefect0])
    have h2 : (Y ^ (zeta * epsilon_loc / 2)) ^ (-c_loc * defect) ≤ Xreal ^ (-mainExp * defect) := by
      rw [← Real.rpow_mul hYpos.le, hXeqRho, ← Real.rpow_mul hYpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have : rho * mainExp ≤ c_loc * zeta * epsilon_loc / 2 := by
        rw [hmainDef]
        calc rho * (c_loc * zeta * epsilon_loc / (2 * rhoUpper))
            ≤ rhoUpper * (c_loc * zeta * epsilon_loc / (2 * rhoUpper)) :=
              mul_le_mul_of_nonneg_right hrhoLe (by positivity)
          _ = c_loc * zeta * epsilon_loc / 2 := by field_simp [hrhoUpperPos.ne']
      nlinarith only [this, hdefect0]
    have h3 : Xreal ^ (-mainExp * defect) ≤ Xreal ^ (-gain * defect) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith only [hgainMain, hdefect0])
    exact (h1.trans h2).trans h3
  have hYerrToX : Y ^ (-errExp * rhoUpper) ≤ Xreal ^ (-gain * defect) := by
    have h1 : Y ^ (-errExp * rhoUpper) ≤ Xreal ^ (-errExp) := by
      rw [hXeqRho, ← Real.rpow_mul hYpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have herrNn : 0 ≤ errExp := by linarith [hgainPos, hgainErr]
      nlinarith only [herrNn, hrhoLe]
    exact h1.trans (rpow_neg_le_defect_rpow hX1 hdefect4 hgainPos.le hgainErr)
  have hTotal : ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ ≤
      (C_loc + 6 + 2 * C_floor) * Xreal ^ (-gain * defect) := by
    have h1 : 3 * N ^ (-(1 : ℝ)) ≤ 3 * Xreal ^ (-gain * defect) :=
      mul_le_mul_of_nonneg_left (hE1Z.trans hYerrToX) (by norm_num)
    have h2 : 1 * N ^ (-(9 * (weightG r_wt B : ℝ))) ≤ Xreal ^ (-gain * defect) := by
      have hGpos : 0 < weightG r_wt B := (weight_parameters_pos hrWt1 hBge).2.1
      have hG1 : (9 : ℝ) ≤ 9 * (weightG r_wt B : ℝ) := by
        have : (1 : ℝ) ≤ (weightG r_wt B : ℝ) := by exact_mod_cast hGpos
        linarith
      linarith [(Real.rpow_le_rpow_of_exponent_le hN1 (by linarith) :
        N ^ (-(9 * (weightG r_wt B : ℝ))) ≤ N ^ (-(9 : ℝ))).trans (hE9Z.trans hYerrToX)]
    have h3 : 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y ≤ 2 * Xreal ^ (-gain * defect) := by
      have hdiv : ((Finset.range L ∩ badRoot).card : ℝ) / Y ≤ (badRoot.card : ℝ) / Y :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hYpos.le
      calc 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y
          = 2 * (((Finset.range L ∩ badRoot).card : ℝ) / Y) := by ring
        _ ≤ 2 * Y ^ (-errExp * rhoUpper) := mul_le_mul_of_nonneg_left (hdiv.trans hbadRootCard) (by norm_num)
        _ ≤ 2 * Xreal ^ (-gain * defect) := mul_le_mul_of_nonneg_left hYerrToX (by norm_num)
    have h4 : 2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ))) ≤
        2 * C_floor * Xreal ^ (-gain * defect) := by
      have := mul_le_mul_of_nonneg_left (hfloorSum.trans (mul_le_mul_of_nonneg_left hYerrToX hCfloorNn))
        (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith
  have hSumEq : ∑ n ∈ Finset.Ico A_nat (A_nat + L),
      digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m * n) =
      intervalSum A L G := by
    unfold intervalSum
    refine Finset.sum_nbij (fun n : ℕ => n - A_nat) ?_ ?_ ?_ ?_
    · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn; exact Finset.mem_range.mpr (by omega)
    · intro n₁ hn₁ n₂ hn₂ h
      obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn₁; obtain ⟨h2, _⟩ := Finset.mem_Ico.mp hn₂
      dsimp only at h
      omega
    · intro k hk; exact ⟨A_nat + k, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by dsimp only; omega⟩
    · intro n hn; obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn
      have hcast : ((A + ((n - A_nat : ℕ) : ℤ) : ℤ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (show A + ((n - A_nat : ℕ) : ℤ) = (n : ℤ) by rw [hAdef]; omega)
      rw [hGdef, hcast]
      exact (originalPowerPhase_eq_digitWeightGlobalPhase_typeI data s hs1 scale c positions weights twist m n).symm
  rw [hSumEq]
  have hNormMul : ‖intervalSum A L G‖ = Y * ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos,
      ← mul_assoc, mul_inv_cancel₀ hYpos.ne', one_mul]
  rw [hNormMul]
  calc Y * ‖(Y : ℂ)⁻¹ * intervalSum A L G‖
      ≤ Y * ((C_loc + 6 + 2 * C_floor) * Xreal ^ (-gain * defect)) :=
        mul_le_mul_of_nonneg_left hTotal hYpos.le
    _ = (C_loc + 6 + 2 * C_floor) * (Xreal / (m : ℝ)) * Xreal ^ (-gain * defect) := by
        rw [hYeq]; ring

/-- Auxiliary lemma applying `common_weight_translation_average_inner` with coordinate movement. -/
private theorem typeI_translation_bound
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
        1 * N ^ (-3 : ℝ) * originalPowerRowRadius (Fin 1) (fun _ : Fin 1 => s) N mod0 coord)
    (F : ℤ → ℂ) (hF : ∀ z : ℤ, ‖F z‖ ≤ 1) :
    ‖(Complex.ofReal Y)⁻¹ * intervalSum A L F -
      (Complex.ofReal Y)⁻¹ * intervalSum A L (fun n =>
        ((FiniteLaw.uniform (Fin U)).prod inner).complex (fun p =>
          (weight n p.1 : ℂ) * F (n + shift p.1 p.2)))‖ ≤ N ^ (-(1 : ℝ)) := by
  have _ := hNeq
  simp_rw [hweightDef]
  apply common_weight_translation_average_inner rowData rowRadius rowValue rowTarget inner Y A L shift F
  intro xt
  refine hTransY U hUeq (FiniteLaw.uniform Unit) rowData hrowOrder hrowMult
    rowRadius hrowRadLo hrowRadHi rowValue rowTarget A L hLle2Y badRow hbadRowCard hRowGood
    (fun p => shift p.1 xt) (fun p => hshiftLe p.1 xt) ?_ F hF
  intro n hn p hsupp coord
  have hmem : A_nat + n ∈ Finset.Ico A_nat (A_nat + L) :=
    Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
  have hcenter0 := hInRange (A_nat + n) hmem
  push_cast at hcenter0
  have hcenter : Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
    rw [hAdef]; push_cast; constructor <;> linarith [hcenter0.1, hcenter0.2, hYpos]
  have hshiftAbs : |(shift p.1 xt : ℝ)| ≤ Y ^ (3 * tau) := by
    have hz : (|shift p.1 xt| : ℤ) = ((shift p.1 xt).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    have hcast : |(shift p.1 xt : ℝ)| = ((shift p.1 xt).natAbs : ℝ) := by
      calc |(shift p.1 xt : ℝ)| = ((|shift p.1 xt| : ℤ) : ℝ) := (Int.cast_abs).symm
        _ = (((shift p.1 xt).natAbs : ℤ) : ℝ) := by rw [hz]
        _ = ((shift p.1 xt).natAbs : ℝ) := Int.cast_natCast _
    linarith [hshiftLe p.1 xt]
  have hshifted : Y ≤ ((A + (n : ℤ) + shift p.1 xt : ℤ) : ℝ) ∧
      ((A + (n : ℤ) + shift p.1 xt : ℤ) : ℝ) ≤ 3 * Y := by
    have hsh0 : 0 ≤ (shift p.1 xt : ℝ) := by rw [hshiftDef]; positivity
    have hhiA : ((A + (n : ℤ) : ℤ) : ℝ) < 2 * Y := by
      rw [hAdef]; push_cast; linarith [hcenter0.2]
    have hleY : (shift p.1 xt : ℝ) ≤ Y := (le_abs_self _).trans (hshiftAbs.trans h3tauLeZ)
    rw [Int.cast_add]; exact ⟨by linarith [hcenter.1], by linarith⟩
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

/-- Auxiliary lemma proving all scale, modulus, shift, frequency cutoff, and radius bounds. -/
private theorem typeI_scale_and_modulus_prep
    {shape : LocalShape} (fixed : LocalFixed shape)
    {s r_wt B D baseCount0 H : ℕ} (hShapeBase : shape.baseCount = baseCount0)
    {v tau zeta b rhoUpper eta epsilon_in epsilon epsilon_loc Xreal Y N : ℝ}
    {m A_nat L U Z T : ℕ}
    (hYeq : Y = Xreal / (m : ℝ)) (hNeq : N = Y ^ zeta)
    (hX1 : 1 ≤ Xreal) (hm : 1 ≤ m) (hmUpper : (m : ℝ) ≤ Xreal ^ (2 * b))
    (hYge2 : 2 ≤ Y) (hNge2 : 2 ≤ N)
    (h1m2bPos : 0 < 1 - 2 * b) (hrhoUpperDef : rhoUpper = (1 - 2 * b)⁻¹)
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
  have hbNn : 0 ≤ b := by
    have h1 : (1 : ℝ) ≤ Xreal ^ (2 * b) := hmReal.trans hmUpper
    by_contra hneg; push Not at hneg
    by_cases hXeq1 : Xreal = 1
    · linarith [hYlo, show (1 : ℝ) / (m : ℝ) ≤ 1 from div_le_self (by norm_num) hmReal, hYge2,
        show Xreal ^ (1 - 2 * b) = 1 by rw [hXeq1, Real.one_rpow]]
    · have hXgt1 : 1 < Xreal := lt_of_le_of_ne hX1 (Ne.symm hXeq1)
      have hlt : Xreal ^ (2 * b) < 1 := by
        have := Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by linarith : 2 * b < 0)
        rwa [Real.rpow_zero] at this
      linarith
  have hmsLeN : (m : ℝ) ^ s ≤ N := by
    have h1 : (m : ℝ) ^ s ≤ Xreal ^ (2 * b * (s : ℝ)) := by
      calc (m : ℝ) ^ s
          ≤ (Xreal ^ (2 * b)) ^ s := pow_le_pow_left₀ hmPos.le hmUpper s
        _ = Xreal ^ (2 * b * (s : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    have h2 : Xreal ^ (2 * b * (s : ℝ)) ≤ Y ^ (2 * b * (s : ℝ) / (1 - 2 * b)) := by
      rw [hXeqRho, ← Real.rpow_mul hYpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hY1
      calc rho * (2 * b * (s : ℝ))
          ≤ (1 - 2 * b)⁻¹ * (2 * b * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right (by rwa [← hrhoUpperDef])
              (mul_nonneg (mul_nonneg (by norm_num) hbNn) (Nat.cast_nonneg _))
        _ = 2 * b * (s : ℝ) / (1 - 2 * b) := by rw [div_eq_inv_mul]
    rw [hNeq]
    exact (h1.trans h2).trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [hbDegBudget]))
  let modulus : ℝ := ((m ^ s * grid.commonModulus : ℕ) : ℝ)
  have hmodGe1 : 1 ≤ modulus := by
    have h1 : 1 ≤ m ^ s * grid.commonModulus :=
      Nat.mul_pos (Nat.pow_pos (by omega : 0 < m)) grid.commonModulus_pos
    change (1 : ℝ) ≤ ((m ^ s * grid.commonModulus : ℕ) : ℝ)
    exact_mod_cast h1
  have hmodLeN11 : modulus ≤ N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) := by
    have hcast : modulus = (m : ℝ) ^ s * (grid.commonModulus : ℝ) := by
      dsimp only [modulus]; push_cast; ring
    rw [hcast]
    rw [hShapeBase] at hComHi
    calc (m : ℝ) ^ s * (grid.commonModulus : ℝ)
        ≤ N * N ^ ((11 * baseCount0 : ℕ) : ℝ) :=
          mul_le_mul hmsLeN hComHi (Nat.cast_nonneg _) hNpos.le
      _ = N ^ (1 : ℝ) * N ^ ((11 * baseCount0 : ℕ) : ℝ) := by rw [Real.rpow_one]
      _ = N ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hmodLeYv : modulus ≤ Y ^ (v / 2) := by
    rw [hShapeBase] at hzetaMod
    calc modulus ≤ (Y ^ zeta) ^ ((11 * baseCount0 + 1 : ℕ) : ℝ) := hNeq ▸ hmodLeN11
      _ = Y ^ (zeta * ((11 * baseCount0 + 1 : ℕ) : ℝ)) := by rw [← Real.rpow_mul hYpos.le]
      _ ≤ Y ^ (v / 2) := Real.rpow_le_rpow_of_exponent_le hY1 hzetaMod
  have hposX : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon_in := fun label =>
    (hpos label).trans (Real.rpow_le_rpow_of_exponent_le hX1 hepsIn)
  have hposN2 : ∀ label, (posLabel label : ℝ) ≤ N ^ (2 : ℕ) := by
    intro label
    have h1 : (posLabel label : ℝ) ≤ Xreal ^ epsilon := hpos label
    calc (posLabel label : ℝ)
        ≤ Y ^ (rho * epsilon) := by rw [hXeqRho, ← Real.rpow_mul hYpos.le] at h1; exact h1
      _ ≤ Y ^ (epsilon * rhoUpper) := Real.rpow_le_rpow_of_exponent_le hY1 (by
          rw [mul_comm epsilon rhoUpper]; exact mul_le_mul_of_nonneg_right hrhoLe hepsNn)
      _ ≤ Y ^ (2 * zeta) := Real.rpow_le_rpow_of_exponent_le hY1 hepsPosN2
      _ = N ^ (2 : ℕ) := by
          rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
  have hUpos : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr (by
    have hfl : (2 : ℕ) ≤ U := by rw [hUeq]; exact Nat.le_floor h2tauZ
    omega)
  have hshiftLe : ∀ (u : Fin U) (xt : Fin Z × Fin T),
      (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) ≤ Y ^ (3 * tau) := by
    intro u xt
    have hnn : 0 ≤ (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ) := by positivity
    have hz : (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℤ) =
        (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ) := Int.natAbs_of_nonneg hnn
    have hcast : (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) =
        (xt.1.val : ℝ) + (1 + (u.val : ℝ)) * (xt.2.val : ℝ) := by
      have hr : (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℝ) =
          (((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ) : ℤ) : ℝ) := by
        calc _ = ((((xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ)).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
          _ = _ := by rw [hz]
      rw [hr]; push_cast; ring
    rw [hcast]
    have hxLe : (xt.1.val : ℝ) ≤ Y ^ (2 * zeta) := by
      calc (xt.1.val : ℝ) ≤ (Z : ℝ) := by exact_mod_cast xt.1.isLt.le
        _ ≤ N ^ (2 : ℕ) := hOutHi
        _ = Y ^ (2 * zeta) := by
            rw [hNeq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; push_cast; ring
    have htLe : (xt.2.val : ℝ) ≤ Y ^ zeta :=
      (by exact_mod_cast xt.2.isLt.le : (xt.2.val : ℝ) ≤ (T : ℝ)).trans (hNeq ▸ hInHi)
    have hUle : (U : ℝ) ≤ Y ^ (2 * tau) := by rw [hUeq]; exact Nat.floor_le (by positivity)
    have huLe : 1 + (u.val : ℝ) ≤ Y ^ (2 * tau) := by
      have h2 : ((1 + u.val : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 + u.val ≤ U by omega)
      push_cast at h2; linarith
    calc _ ≤ Y ^ (2 * zeta) + Y ^ (2 * tau) * Y ^ zeta :=
          add_le_add hxLe (mul_le_mul huLe htLe (Nat.cast_nonneg _) (by positivity))
      _ = Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) := by rw [← Real.rpow_add hYpos]
      _ ≤ Y ^ (3 * tau) := hsumTauZ
  have hHleN : (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ) := by rw [hHeq]; exact Nat.floor_le (by positivity)
  have hHleYv : (H : ℝ) ≤ Y ^ (v / 2) := by
    calc (H : ℝ) ≤ (Y ^ zeta) ^ (weightF r_wt B : ℝ) := by
            rw [← hNeq, Real.rpow_natCast]; exact hHleN
      _ = Y ^ (zeta * (weightF r_wt B : ℝ)) := by rw [← Real.rpow_mul hYpos.le]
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

/-- Auxiliary lemma deriving bad-row density, row nonresonance, weight-mean bounds,
and bad-root center density for the Type-I power model. -/
private theorem typeI_row_and_root_prep
    {shape : LocalShape} (fixed : LocalFixed shape)
    {s r_an r_wt B m A_nat L U H : ℕ} (hDeg : shape.degree = s)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B) (hUpos : 0 < U) [NeZero U]
    {scale c v tau zeta epsilon_loc Xreal Y N rho rhoUpper modulus errExp rootExp : ℝ}
    (hHdef : H = ⌊N ^ (weightF r_wt B : ℕ)⌋₊)
    (hNeq : N = Y ^ zeta) (hXeqRho : Xreal = Y ^ rho)
    (hYpos : 0 < Y) (hY1 : 1 ≤ Y) (hN1 : 1 ≤ N) (hNge2 : 2 ≤ N)
    (hmPos : 0 < (m : ℝ)) (hnormMult : normalizedPowerMultiplier Xreal Y (m : ℝ) = 1)
    (hrhoGe1 : 1 ≤ rho) (hrhoUpperPos : 0 < rhoUpper)
    (hSRange : (s : ℝ) + v ≤ c * rho ∧ c * rho ≤ (s : ℝ) + 1 - v)
    (hvPos : 0 < v) (hzetaPos : 0 < zeta) (htauPos : 0 < tau)
    (htauKappa : tau ≤ largeDerivativeKappa r_an / 200)
    (hmodGe1 : 1 ≤ modulus) (hmodLeYv : modulus ≤ Y ^ (v / 2))
    (hHleN : (H : ℝ) ≤ N ^ (weightF r_wt B : ℕ)) (hHleYv : (H : ℝ) ≤ Y ^ (v / 2))
    (grid : LocalGrid fixed epsilon_loc N)
    (hTargMod : (grid.targetModulus : ℝ) ≤ N ^ (1 / 1000000 : ℝ))
    (hQrefLo : N ^ (epsilon_loc / 2) ≤ (localRadix fixed epsilon_loc N : ℝ))
    (hrootEq : rootExp = if s = 1 then 15 * zeta * epsilon_loc else zeta / 4)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (hER1Z : N ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper))
    (A : ℤ) (_hAdef : A = (A_nat : ℤ))
    (sample : Finset ℤ) (hSampleDef : sample = Finset.Ico A (A + (L : ℤ)))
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
    (hRootAnyY : ∀ (X rho0 : ℝ) (g0 : LocalGrid fixed epsilon_loc N)
      (mult : Fin shape.groups → ℝ) (dat : ℤ → LocalDatum shape) (smp : Finset ℤ),
      X = Y ^ rho0 → 1 ≤ rho0 →
      -(zeta / 1000) ≤ c * rho0 - (shape.degree : ℝ) →
      c * rho0 - (shape.degree : ℝ) ≤ 1 - v →
      (g0.targetModulus : ℝ) ≤ N ^ (1 / 1000000 : ℝ) →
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
    have hnr1 := rowNonresonance_equiv (typeIRowLabelEquiv s) (value₂ := rowValue (A + (n : ℤ)))
      (fun j => (hrowValDef (A + (n : ℤ)) (typeIRowLabelEquiv s j)).symm)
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
    have hrootBound := hRootAnyY Xreal rho grid (fun _ => (m : ℝ)) rootDatum sample hXeqRho hrhoGe1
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

/-- Auxiliary lemma assembling `LocalHypotheses` and applying `hLocal`. -/
private theorem typeI_local_hyp_and_bound
    {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon_loc c_loc C_loc N Y c scale : ℝ}
    (grid : LocalGrid fixed epsilon_loc N)
    (weights : LocalWeights shape) (hw : ∀ a j, weights a j 0 = 0)
    (hFixedMass : fixed.massBound = 6)
    (hYpos : 0 < Y) (hN1 : 1 ≤ N)
    {m A_nat L U : ℕ} (hm : 1 ≤ m) (hLle2Y : (L : ℝ) ≤ 2 * Y)
    (A : ℤ) (_hAdef : A = (A_nat : ℤ))
    (sample : Finset ℤ) (hSampleDef : sample = Finset.Ico A (A + (L : ℤ)))
    (_hsampleIcc : ∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y)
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
        (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum))
    (hLocal : Local.LocalEstimateAt fixed epsilon_loc c_loc C_loc N) :
    localContractionQuantity fixed epsilon_loc N weights
      (originalPairData (originalIntervalMass Y (badRow ∪ badRoot))
        (originalIntervalMass_nonneg hYpos.le (badRow ∪ badRoot))
        (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum)
      (fun _ => 1) ≤
      C_loc * (localRadix fixed epsilon_loc N : ℝ) ^
        (-c_loc * carryDefect (shape.base fixed.reference.2.1)
          (weights fixed.reference.2.1 fixed.reference.2.2)) := by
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
  have hHyp : LocalHypotheses grid pairData :=
    ⟨hMass, hRoots, ⟨fun _ _ _ => omega, hAff, hSlopeOm⟩, hOffset⟩
  exact hLocal grid weights hw _ pairData hHyp (fun _ => 1) (fun _ => by simp)

/-- Opaque-parameter per-modulus Type-I bound for nonintegral powers. -/
private theorem typeI_single_modulus_bound
    (data : GlobalData) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : c ∉ Set.range Int.cast)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hinj_base : ∀ a : Fin data.bases.count,
      a ≠ star → ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {s r_an r_wt B D : ℕ} (hs1 : 1 ≤ s) (hsLeR : s ≤ r_an) (hr2 : 2 ≤ r_an)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B)
    (hrAnWt : r_an ≤ r_wt) (hbaseWt : data.bases.count ≤ r_wt)
    (hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s)) ≤ B)
    (shape : LocalShape) (hShapeDeg : shape.degree = s) (hShapeGrp : shape.groups = 1)
    (hShapeBase : shape.baseCount = data.bases.count)
    (hShapeTwist : shape.twistDegree = data.twistDegree)
    (hShapeBaseEq : ∀ a, shape.base a = data.bases.base (Fin.cast hShapeBase a))
    (hShapeDef : shape = globalLocalShape data s 1 hs1 (Or.inl rfl))
    {v tau zeta b rhoUpper gain_taylor epsilon_in eta tau_arc windowLen
      epsilon_loc c_loc C_loc epsilon errExp mainExp gain C_floor : ℝ}
    (fixed : LocalFixed shape)
    (hFixedOff : fixed.offsetBound = 6) (hFixedMass : fixed.massBound = 6)
    (hFixedWin : fixed.windowLength = windowLen)
    (hFixedRefBase : shape.base fixed.reference.2.1 = data.bases.base star)
    (hFixedRefPos : ∀ (w : GlobalDigitWeight data),
      w star referencePosition =
        (fun a j => w (Fin.cast hShapeBase a) (Fin.cast (by subst hShapeDef; rfl) j))
          fixed.reference.2.1 fixed.reference.2.2)
    (hFixedH : ∀ a, fixed.heightScale a = 10)
    (hvPos : 0 < v) (htauPos : 0 < tau) (hzetaPos : 0 < zeta) (hzetaTau100 : zeta ≤ tau / 100)
    (hzetaMod : zeta * ((11 * shape.baseCount + 1 : ℕ) : ℝ) ≤ v / 2)
    (hzetaFreq : zeta * (weightF r_wt B : ℝ) ≤ v / 2)
    (h1m2bPos : 0 < 1 - 2 * b) (hrhoUpperDef : rhoUpper = (1 - 2 * b)⁻¹)
    (hrhoUpperGe1 : 1 ≤ rhoUpper)
    (hbDegBudget : 2 * b * (s : ℝ) / (1 - 2 * b) ≤ zeta / 1000)
    (hbRange : ∀ rho : ℝ, 1 ≤ rho → rho ≤ rhoUpper →
      (s : ℝ) + v ≤ c * rho ∧ c * rho ≤ (s : ℝ) + 1 - v)
    (htauKappa : tau ≤ largeDerivativeKappa r_an / 200)
    (hgainTaylorPos : 0 < gain_taylor)
    (hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200)
    (hetaPos : 0 < eta)
    (hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen)
    (hepsLocPos : 0 < epsilon_loc) (hepsLoc1M : epsilon_loc ≤ 1 / 1000000)
    (hepsLocEta : zeta * ((D : ℝ) * epsilon_loc) ≤ eta)
    (hcLocPos : 0 < c_loc) (hCLocPos : 0 < C_loc)
    (hepsNn : 0 ≤ epsilon) (hepsLe1 : epsilon ≤ 1) (hepsIn : epsilon ≤ epsilon_in)
    (hepsPosN2 : epsilon * rhoUpper ≤ 2 * zeta)
    {rootExp : ℝ} (hrootEq : rootExp = if s = 1 then 15 * zeta * epsilon_loc else zeta / 4)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (hgainPos : 0 < gain) (hgainMain : gain ≤ mainExp) (hgainErr : 4 * gain ≤ errExp)
    (hmainDef : mainExp = c_loc * zeta * epsilon_loc / (2 * rhoUpper))
    (hCfloorDef : C_floor = (Fintype.card (LocalLabel shape) : ℝ) * originalShiftedPowerCountConstant c r_an)
    (hCfloorNn : 0 ≤ C_floor)
    {Xreal : ℝ} (hX1 : 1 ≤ Xreal) {m : ℕ} (hm : 1 ≤ m) (hmUpper : (m : ℝ) ≤ Xreal ^ (2 * b))
    (Y N : ℝ) (hYeq : Y = Xreal / (m : ℝ)) (hNeq : N = Y ^ zeta)
    (hYge2 : 2 ≤ Y)
    (positions : GlobalPosition data)
    (hinj : ∀ a : Fin data.bases.count, Function.Injective (positions a))
    (hpos : ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
      (positions a j : ℝ) ≤ Xreal ^ epsilon)
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ data.twistDegree)
    (weights : GlobalDigitWeight data)
    (hw : ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)), weights a j 0 = 0)
    (interval : SummationInterval Xreal)
    (hLocal : Local.LocalEstimateAt fixed epsilon_loc c_loc C_loc N)
    (hGridEx : ∃ (grid : LocalGrid fixed epsilon_loc N)
        (slope : Fin shape.groups → ℝ),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon_loc N a)
          N (fixed.heightScale a)) ∧
      grid.retainedHeight = D ∧
      grid.commonModulus = originalPowerModulus fixed epsilon_loc N ∧
      (∀ g, slope g ∈ Set.Ico 0 (grid.commonModulus : ℝ)) ∧
      (∀ label ∈ fixed.retained, slope label.1 = slope fixed.reference.1) ∧
      ∀ count (d : LocalData shape count), LocalSlopeTests grid d (fun _ _ label => slope label.1))
    (hModAll : ∀ (grid : LocalGrid fixed epsilon_loc N),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon_loc N a)
          N (fixed.heightScale a)) →
      grid.retainedHeight = D →
      grid.commonModulus = originalPowerModulus fixed epsilon_loc N →
      1 < N ∧
      (∀ a, 2 ≤ localBaseRadix fixed epsilon_loc N a) ∧
      4 ≤ localRadix fixed epsilon_loc N ∧
      N ^ (epsilon_loc / 2) ≤ (localRadix fixed epsilon_loc N : ℝ) ∧
      (localRadix fixed epsilon_loc N : ℝ) ≤ N ^ epsilon_loc ∧
      1 ≤ localOuterLength N ∧
      (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) ∧
      1 ≤ localInnerLength fixed epsilon_loc N ∧
      (localInnerLength fixed epsilon_loc N : ℝ) ≤ N ∧
      1 ≤ grid.commonModulus ∧
      (grid.commonModulus : ℝ) ≤ N ^ ((11 * shape.baseCount : ℕ) : ℝ) ∧
      (grid.targetModulus : ℝ) ≤ N ^ (1 / 1000000 : ℝ) ∧
      ∀ a, N ^ fixed.windowLength ≤
        (localBaseRadix fixed epsilon_loc N a : ℝ) ^
          localUpperHeight fixed epsilon_loc N a)
    (hAffAll : ∀ (grid : LocalGrid fixed epsilon_loc N) {count : ℕ}
      (d : LocalData shape count) (omega : ℝ) (center : Fin count → ℝ) (multiplier : Fin count → ℕ)
      (pos : LocalLabel shape → ℕ),
      (∀ label, (pos label : ℝ) ≤ N ^ (2 : ℕ)) →
      (∀ index, 0 < d.mass index →
        1 ≤ multiplier index ∧
        originalPowerRowWeight (Group := Fin 1) (fun _ : Fin 1 => shape.degree) c scale
          N (((multiplier index ^ shape.degree * grid.commonModulus : ℕ) : ℝ))
          (fun _ => (multiplier index : ℝ)) (center index) (fun _ => omega)
          ((d.datum index).step : ℤ) ≠ 0 ∧
        ∀ label, (d.datum index).polynomial label =
          powerTypeIPolynomial c scale shape.degree (center index)
            (multiplier index : ℝ) (pos label : ℝ)) →
      LocalAffineForm grid d (fun _ _ _ => omega))
    (hRowY : ∀ (X multiplier modulus rho : ℝ) (sample : Finset ℤ) (H : ℕ) (t : ℝ),
      X = Y ^ rho → 0 < multiplier →
      1 / 4 ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (s : ℝ) + v ≤ c * rho → c * rho ≤ (s : ℝ) + 1 - v →
      1 ≤ modulus → modulus ≤ Y ^ (v / 2) →
      (H : ℝ) ≤ Y ^ (v / 2) → (sample : Set ℤ).OrdConnected →
      0 < t → t < largeDerivativeKappa r_an / 100 →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Set.Icc 1 3) →
      ((originalPowerRowBadCenters c scale modulus (fun _ : Fin s => multiplier) (fun _ => 0)
        (fun row => row.val + 1) sample H (Y ^ (-t))).card : ℝ) / Y ≤
        (((2 * H + 1) ^ s : ℕ) : ℝ) * finitePowerCountConstant c s r_an *
          Y ^ (-(t / (4 * (r_an : ℝ)))) ∧
      ∀ n ∈ sample, n ∉ originalPowerRowBadCenters c scale modulus (fun _ : Fin s => multiplier)
        (fun _ => 0) (fun row => row.val + 1) sample H (Y ^ (-t)) →
        Transfer.RowNonresonance (fun row : Fin s =>
          originalPowerTaylorRow c scale modulus multiplier 0 (row.val + 1) (n : ℝ))
          (H : ℝ) (Y ^ (-t)))
    (hFreqY : ∀ (N0 : ℝ) (H : ℕ), N0 = N → (H : ℝ) ≤ N0 ^ (weightF r_wt B : ℝ) →
      (((2 * H + 1) ^ s : ℕ) : ℝ) * finitePowerCountConstant c s r_an *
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
      ∀ (tgt : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ) (A : ℤ),
      ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊ (fun u => (rd.weight rad val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))) ∧
      ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊ (fun u => (rd.weight (fun i => 2 * rad i) val tgt u : ℂ)) - 1‖ ≤
        2 * N ^ (-(10 * (weightG r_wt B : ℝ))))
    (hTransY : ∀ (U : ℕ) [NeZero U], U = ⌊Y ^ (2 * tau)⌋₊ →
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
        (A : ℤ) (L : ℕ), (L : ℝ) ≤ 2 * Y →
      ∀ (bad : Finset ℕ),
      ((Finset.range L ∩ bad).card : ℝ) ≤
        1 * Y * N ^ (-(10 * (weightG r_wt B : ℝ))) →
      (∀ n ∈ Finset.range L, n ∉ bad →
        Transfer.RowNonresonance (val (A + (n : ℤ)))
          (N ^ (weightF r_wt B : ℝ)) (Y ^ (-tau))) →
      ∀ (sh : Fin U × Unit → ℤ),
      (∀ p, ((sh p).natAbs : ℝ) ≤ Y ^ (3 * tau)) →
      (∀ n ∈ Finset.range L, ∀ p,
        rd.drawWeight rad val tgt (A + (n : ℤ)) p ≠ 0 ∨
          rd.drawWeight rad val tgt (A + (n : ℤ) + sh p) p ≠ 0 →
        ∀ i, ‖rd.coordinate (val (A + (n : ℤ) + sh p)) (tgt (A + (n : ℤ) + sh p)) (1 + (p.1.val : ℤ)) i -
              rd.coordinate (val (A + (n : ℤ))) (tgt (A + (n : ℤ))) (1 + (p.1.val : ℤ)) i‖ ≤
          1 * N ^ (-3 : ℝ) * rad i) →
      ∀ (F : ℤ → ℂ), (∀ z : ℤ, ‖F z‖ ≤ 1) →
      ‖(Complex.ofReal Y)⁻¹ * intervalSum A L F -
        (Complex.ofReal Y)⁻¹ * intervalSum A L (fun n =>
          ((FiniteLaw.uniform (Fin U)).prod aux).complex (fun p =>
            (rd.drawWeight rad val tgt n p : ℂ) * F (n + sh p)))‖ ≤
        N ^ (-(1 : ℝ)))
    (hMoveY : ∀ (X rho modulus : ℝ) (mult omega : Fin 1 → ℝ) (center x t u : ℤ),
      X = Y ^ rho → 0 < modulus →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X Y (mult g) ∧
        normalizedPowerMultiplier X Y (mult g) ≤ 4) →
      (∀ h : Fin 1, (c - (h.val : ℝ)) * rho - (s : ℝ) ≤ 1 - v) →
      Y ≤ (center : ℝ) ∧ (center : ℝ) ≤ 3 * Y →
      Y ≤ ((center + (x + u * t) : ℤ) : ℝ) ∧
        ((center + (x + u * t) : ℤ) : ℝ) ≤ 3 * Y →
      |(x : ℝ)| ≤ N ^ (2 : ℕ) →
      |(t : ℝ)| ≤ N ^ (2 : ℕ) →
      |(u : ℝ)| ≤ Y ^ (2 * tau) →
      |((x + u * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) →
      originalPowerRowWeight (fun _ : Fin 1 => s) c scale N modulus mult (center : ℝ) omega u ≠ 0 ∨
        originalPowerRowWeight (fun _ : Fin 1 => s) c scale N modulus mult ((center + (x + u * t) : ℤ) : ℝ) omega u ≠ 0 →
      ∀ coord : OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s),
      ‖(originalPowerRowCoordinates (Fin 1) (fun _ : Fin 1 => s)).coordinate
          (originalPowerRowValue (fun _ : Fin 1 => s) c scale modulus mult ((center + (x + u * t) : ℤ) : ℝ))
          (originalPowerRowTarget (fun _ : Fin 1 => s) modulus omega) u coord -
        (originalPowerRowCoordinates (Fin 1) (fun _ : Fin 1 => s)).coordinate
          (originalPowerRowValue (fun _ : Fin 1 => s) c scale modulus mult (center : ℝ))
          (originalPowerRowTarget (fun _ : Fin 1 => s) modulus omega) u coord‖ ≤
        1 * N ^ (-3 : ℝ) *
          originalPowerRowRadius (Fin 1) (fun _ : Fin 1 => s) N modulus coord)
    (hTayY : ∀ (X rho mult center pos z : ℝ),
      X = Y ^ rho → rho ≤ rhoUpper → 1 ≤ mult →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult →
      normalizedPowerMultiplier X Y mult ≤ 4 →
      c * rho ≤ (s : ℝ) + 1 - v → Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIPolynomial c scale s center mult pos)| ≤
        Y ^ (-gain_taylor))
    (hNearY : ∀ (X rho mult pos : ℝ) (sample : Finset ℤ) (t : ℝ),
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < mult →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult →
      normalizedPowerMultiplier X Y mult ≤ 4 →
      |pos| ≤ X ^ epsilon_in → (sample : Set ℤ).OrdConnected →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Set.Icc 1 3) →
      0 < t → t < largeDerivativeKappa r_an / 100 → t ≤ gain_taylor →
      ((sample.filter (fun n : ℤ => circleNorm (scale * (mult * (n : ℝ) + pos) ^ c) ≤
        Y ^ (-t))).card : ℝ) / Y ≤
        originalShiftedPowerCountConstant c r_an * Y ^ (-(t / (4 * (r_an : ℝ)))))
    (hArcY : ∀ (X rho mult : ℝ) (pos ref Q Dh : ℕ) (A : ℤ) (L : ℕ) (I : CircleArc),
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < mult →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult →
      normalizedPowerMultiplier X Y mult ≤ 4 →
      (pos : ℝ) ≤ X ^ epsilon_in → (ref : ℝ) ≤ X ^ epsilon_in → pos ≠ ref →
      1 ≤ Q → (Q : ℝ) ^ Dh ≤ X ^ eta → Y ≤ (A : ℝ) →
      (A : ℝ) + (L : ℝ) ≤ 3 * Y →
      ((Finset.univ.filter (fun p : Fin L =>
        I.contains (originalRetainedPowerPhase c scale mult ((Q : ℝ) ^ Dh) pos ref ((A + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) /
        Y ≤
        (L : ℝ) / Y * I.length +
          powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc))
    (hRootAnyY : ∀ (X rho : ℝ) (grid : LocalGrid fixed epsilon_loc N)
      (mult : Fin shape.groups → ℝ) (dat : ℤ → LocalDatum shape) (sample : Finset ℤ),
      X = Y ^ rho → 1 ≤ rho →
      -(zeta / 1000) ≤ c * rho - (shape.degree : ℝ) →
      c * rho - (shape.degree : ℝ) ≤ 1 - v →
      (grid.targetModulus : ℝ) ≤ N ^ (1 / 1000000 : ℝ) →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X Y (mult g) ∧
        normalizedPowerMultiplier X Y (mult g) ≤ 4) →
      (∀ n ∈ sample, (dat n).returnModulus = 1) →
      (∀ n ∈ sample, ∀ g, (dat n).leading g =
        scale * mult g ^ c * powerBinomial c shape.degree * (n : ℝ) ^ (c - (shape.degree : ℝ))) →
      (∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
      ((powerRootBadCenters grid dat sample).card : ℝ) ≤
        Y * (if shape.degree = 1
          then (localRadix fixed epsilon_loc N : ℝ) ^ (-(30 : ℝ))
          else N ^ (-(1 / 4 : ℝ))))
    (hMiscY :
      (4 : ℝ) ≤ N ∧
      (2 : ℝ) ≤ Y ^ (2 * tau) ∧
      Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau) ∧
      Y ^ (3 * tau) ≤ Y ∧
      Y ^ (2 * zeta) + 1 ≤ Y ∧
      scale * (5 : ℝ) ^ c ≤ Y ^ (2 : ℝ) ∧
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
        6 * Y ^ (-(3 * zeta * epsilon_loc)) ∧
      N ^ (-(1 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) ∧
      N ^ (-(9 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) ∧
      N ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper) ∧
      Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) ≤ Y ^ (-errExp * rhoUpper)) :
    ‖typeISum (digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist) interval m‖ ≤
      (C_loc + 6 + 2 * C_floor) * Y *
        Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition)) := by
  subst hShapeDef
  have hNge2 : 2 ≤ N := by linarith [hMiscY.1]
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hXpos : 0 < Xreal := by linarith
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  obtain ⟨h4Z, h2tauZ, hsumTauZ, h3tauLeZ, h2zeta1Z, hscZ, harcZ, hE1Z, hE9Z, hER1Z, hEFZ⟩ := hMiscY
  let innerInt := typeIProductInterval interval m hm
  let A_nat : ℕ := naturalIntervalStart innerInt.indices
  let L : ℕ := innerInt.indices.card
  let A : ℤ := (A_nat : ℤ)
  let defect : ℝ := carryDefect (data.bases.base star) (weights star referencePosition)
  have hdefect0 : 0 ≤ defect := carryDefect_nonneg _ _
  have hdefect4 : defect ≤ 4 := carryDefect_le_four _ _
  have hTypeIeq := typeISum_eq_canonical_Ico
    (digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist)
    interval m hm
  rw [hTypeIeq.1]
  by_cases hL0 : L = 0
  · have : Finset.Ico A_nat (A_nat + L) = ∅ := by simp [hL0]
    change ‖∑ n ∈ Finset.Ico A_nat (A_nat + L), _‖ ≤ _
    rw [this, Finset.sum_empty, norm_zero]; positivity
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  have hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y :=
    fun n hn => by rw [hYeq]; exact hTypeIeq.2 n hn
  obtain ⟨grid, slope, hLowEq, hRetEq, hComEq, _, _, hSlopeAll⟩ := hGridEx
  obtain ⟨_, hQa, hQref4, hQrefLo, hQrefHi, hOut1, hOutHi, hIn1, hInHi,
    _, hComHi, hTargMod, hUpH⟩ := hModAll grid hLowEq hRetEq hComEq
  let posLabel : LocalLabel (globalLocalShape data s 1 hs1 (Or.inl rfl)) → ℕ :=
    fun label => positions label.2.1 label.2.2
  let Z : ℕ := localOuterLength N
  let T : ℕ := localInnerLength fixed epsilon_loc N
  let U : ℕ := ⌊Y ^ (2 * tau)⌋₊
  let H : ℕ := ⌊N ^ (weightF r_wt B : ℕ)⌋₊
  let rho : ℝ := Real.log Xreal / Real.log Y
  let modulus : ℝ := ((m ^ s * grid.commonModulus : ℕ) : ℝ)
  obtain ⟨hXeqRho, hrhoGe1, hrhoLe, hnormMult, hLle2Y, hTargPos, hTargLeEta,
    hmodGe1, hmodLeN11, hmodLeYv, hposX, hposN2, hUpos, hshiftLe, hHleN, hHleYv, hrowRadHi⟩ :=
    typeI_scale_and_modulus_prep fixed (s := s) (r_wt := r_wt) (B := B) (D := D)
      (baseCount0 := data.bases.count) (H := H) (v := v) (tau := tau)
      (zeta := zeta) (b := b) (rhoUpper := rhoUpper) (eta := eta)
      (epsilon_in := epsilon_in) (epsilon := epsilon) (epsilon_loc := epsilon_loc)
      (Xreal := Xreal) (Y := Y) (N := N) (m := m) (A_nat := A_nat) (L := L) (U := U) (Z := Z) (T := T)
      rfl hYeq hNeq hX1 hm hmUpper hYge2 hNge2 h1m2bPos hrhoUpperDef hbDegBudget
      hzetaPos hzetaMod hzetaFreq hetaPos hepsLocEta hepsNn hepsIn hepsPosN2
      grid hRetEq hQref4 hQrefHi hComHi hOutHi hInHi h4Z h2tauZ hsumTauZ hLpos hInRange
      posLabel (fun label => hpos label.2.1 label.2.2) rfl rfl
  have hSRange := hbRange rho hrhoGe1 hrhoLe
  have : Nonempty (Fin Z) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hOut1⟩⟩
  have : Nonempty (Fin T) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hIn1⟩⟩
  have : Nonempty (Fin U) := ⟨⟨0, by omega⟩⟩
  have : NeZero U := ⟨by omega⟩
  let inner := innerUniformLaw Z T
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
  let omega : ℝ := slope ⟨0, by omega⟩
  let rowData := originalPowerRowCoordinates (Fin 1) (d := 0) (fun _ : Fin 1 => s)
  let rowRadius := originalPowerRowRadius (Fin 1) (d := 0) (fun _ : Fin 1 => s) N modulus
  let rowValue : ℤ → OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s) → ℝ :=
    fun (n : ℤ) => originalPowerRowValue (Group := Fin 1) (d := 0) (fun _ : Fin 1 => s)
      c scale modulus (fun _ => (m : ℝ)) (n : ℝ)
  let rowTarget : ℤ → OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s) → ℝ :=
    fun _ => originalPowerRowTarget (Group := Fin 1) (d := 0) (fun _ : Fin 1 => s)
      modulus (fun _ => omega)
  let weight : ℤ → Fin U → ℝ := fun n u =>
    rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val)
  have hrowOrder : ∀ i, rowData.order i ≤ r_wt := fun i =>
    (originalPowerRowCoordinates_order_le (fun _ : Fin 1 => s) (fun _ => by simp) i).trans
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
  let datum : Fin L → Fin U → LocalDatum (globalLocalShape data s 1 hs1 (Or.inl rfl)) :=
    fun n u => typeILocalDatum _ c scale hnonint hscale posLabel twist htwist
      ((A + (n.val : ℤ) : ℤ) : ℝ)
      (by linarith [(hsampleIcc (A + (n.val : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1])
      m hm (1 + u.val) (by omega)
  let rootDatum : ℤ → LocalDatum (globalLocalShape data s 1 hs1 (Or.inl rfl)) := fun z =>
    typeILocalDatum _ c scale hnonint hscale posLabel twist htwist
      (if 1 ≤ z then (z : ℝ) else 1)
      (by split_ifs with hz1; exact_mod_cast (by omega : 0 < z); norm_num)
      m hm 1 le_rfl
  let badRow := (originalPowerRowBadCenters c scale modulus (fun _ : Fin s => (m : ℝ)) (fun _ => 0)
    (fun row => row.val + 1) sample H (Y ^ (-tau))).image (fun z => (z - A).toNat)
  let badRootZ := powerRootBadCenters grid rootDatum sample
  let badRoot := badRootZ.image (fun z => (z - A).toNat)
  obtain ⟨hbadRowCard, hRowGood, hweightMeanLe, hbadRootCard⟩ :=
    typeI_row_and_root_prep fixed rfl hrWt1 hBge hUpos rfl hNeq hXeqRho hYpos hY1 hN1 hNge2
      hmPos hnormMult hrhoGe1 (by linarith) hSRange hvPos hzetaPos htauPos htauKappa
      hmodGe1 hmodLeYv hHleN hHleYv grid hTargMod hQrefLo hrootEq herrRoot hER1Z
      A rfl sample rfl hsampleOrd hsampleRange hsampleIcc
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
        simp [rootDatum, typeILocalDatum, h1z])
      hRowY hFreqY hWtY hRootAnyY
  have hTransApply := typeI_translation_bound rfl inner rowData rowRadius rowValue rowTarget weight
    badRow shift hNeq hXeqRho hYpos hN1 (by linarith) hmPos hnormMult hSRange.2 hLle2Y hOutHi hInHi
    rfl h3tauLeZ hInRange (fun _ _ => rfl) hshiftLe hrowOrder hrowMult hrowRadLo hrowRadHi
    hbadRowCard hRowGood rfl rfl rfl rfl (fun _ _ => rfl) hTransY hMoveY
  let G : ℤ → ℂ := fun z =>
    originalPowerPhase (globalLocalShape data s 1 hs1 (Or.inl rfl)) scale c weights
      (fun _ => (m : ℝ)) (fun label => (posLabel label : ℝ)) twist (z : ℝ)
  have hGnorm : ∀ z : ℤ, ‖G z‖ ≤ 1 := fun z =>
    norm_originalPowerPhase_le_one (globalLocalShape data s 1 hs1 (Or.inl rfl)) scale c weights
      (fun _ => (m : ℝ)) (fun label => (posLabel label : ℝ)) twist (z : ℝ)
  let floorBad : ℤ → ℝ := fun z =>
    if ∃ label, circleNorm (scale * ((m : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
    then 1 else 0
  have hfloorBds : ∀ z : ℤ, 0 ≤ floorBad z ∧ floorBad z ≤ 1 := fun z => by
    dsimp only [floorBad]; split_ifs <;> norm_num
  have hfloorSum : Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ)) ≤
      C_floor * Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) := by
    have hlab : ∀ label : LocalLabel (globalLocalShape data s 1 hs1 (Or.inl rfl)),
        (((Finset.Ico A (A + (L : ℤ))).filter (fun z : ℤ =>
          circleNorm (scale * ((m : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤
            Y ^ (-gain_taylor))).card : ℝ) / Y ≤
          originalShiftedPowerCountConstant c r_an * Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) :=
      fun label => hNearY Xreal rho (m : ℝ) (posLabel label : ℝ) sample gain_taylor
        hXeqRho hrhoGe1 hrhoLe hmPos (by linarith [hnormMult]) (by linarith [hnormMult])
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label)
        hsampleOrd hsampleRange hgainTaylorPos (by linarith [hgainTaylorKappa]) (by linarith [hgainTaylorKappa])
    have hfl := floorBad_average_le (shape := globalLocalShape data s 1 hs1 (Or.inl rfl))
      (L := L) (Y := Y) (Ccount := originalShiftedPowerCountConstant c r_an)
      (decay := gain_taylor / (4 * (r_an : ℝ))) hYpos A c scale gain_taylor m posLabel hlab
    rw [hCfloorDef]
    simpa only [floorBad, Int.cast_add, Int.cast_natCast] using hfl
  let value : Fin L → Fin U → Fin Z × Fin T → ℂ := fun n u xt =>
    e (Polynomial.eval ((xt.1.val : ℝ) + ((datum n u).step : ℝ) * (xt.2.val : ℝ)) (datum n u).twist) *
      localWindowProduct fixed epsilon_loc N weights (datum n u) xt.1.val xt.2.val
  have hagree : ∀ (n : Fin L), n.val ∉ badRow ∪ badRoot →
      ∀ (u : Fin U) (xt : Fin Z × Fin T),
        ‖G (A + (n.val : ℤ) + shift u xt) - value n u xt‖ ≤
          2 * floorBad (A + (n.val : ℤ) + shift u xt) := fun n _ =>
    typeI_agree_bound fixed epsilon_loc N Y Xreal rho c scale weights m posLabel twist
      A A_nat L U Z T shift datum value G floorBad
      tau zeta gain_taylor epsilon_in epsilon rhoUpper windowLen v
      hYpos (by linarith : 1 < Y) hXpos hX1 hscale hc hmPos hmReal hYeq hNeq hXeqRho hrhoLe hnormMult
      (by change c * rho ≤ (s : ℝ) + 1 - 0; linarith [hSRange.2, hvPos]) hwinZeta hFixedWin hQa hw hUpH h3tauLeZ hscZ
      hepsLe1 (fun label => hpos label.2.1 label.2.2) hposX
      (fun _ => rfl) hGnorm (fun _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      rfl hInRange hshiftLe hTayY hSRange.2 n
  have hOffset := typeI_offset_tests fixed epsilon_loc N Y Xreal rho c scale m posLabel
    (fun _ a j₁ j₂ h => hinj a h) grid A A_nat L U Z (badRow ∪ badRoot)
    weight hweightNn datum tau zeta gain_taylor epsilon_in eta tau_arc rhoUpper v r_an
    hYpos hY1 (by omega) (by omega) hLpos rfl hNeq rfl hXeqRho hrhoGe1 hrhoLe hmPos hmReal
    hnormMult hSRange.2 hposX (by linarith) h2zeta1Z hTargPos hTargLeEta hQref4 hQrefHi hOutHi
    hLle2Y hFixedOff hInRange
    (fun n hn hnot => hweightMeanLe n hn (fun hb => hnot (Finset.mem_union_left _ hb)))
    (fun _ _ _ => rfl) harcZ hTayY hArcY
  have hLocBound : localContractionQuantity fixed epsilon_loc N weights
      (originalPairData (originalIntervalMass Y (badRow ∪ badRoot))
        (originalIntervalMass_nonneg hYpos.le (badRow ∪ badRoot))
        (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum)
      (fun _ => 1) ≤
      C_loc * (localRadix fixed epsilon_loc N : ℝ) ^ (-c_loc * defect) := by
    have h0 := typeI_local_hyp_and_bound fixed grid weights hw hFixedMass hYpos hN1 hm hLle2Y
      A rfl sample rfl hsampleIcc badRow badRoot badRootZ rfl weight hweightNn hweightMeanLe
      datum rootDatum rfl slope omega (fun g => congrArg slope (Fin.ext (by omega))) posLabel hposN2
      (fun _ _ => rfl) (fun _ => rfl)
      (fun n _ z _ hz hmem => by
        have h1z : 1 ≤ z := by exact_mod_cast (show (1 : ℝ) ≤ (z : ℝ) by linarith [(hsampleIcc z hmem).1])
        rw [hz] at h1z
        simp [rootDatum, datum, typeILocalDatum, hz, h1z])
      (fun n u => by change ((1 + u.val : ℕ) : ℤ) = _; push_cast; rfl)
      (fun _ _ _ => rfl)
      (fun n u => by
        change rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val) = _
        dsimp only [rowData, rowRadius, rowValue, rowTarget, originalPowerRowWeight, modulus]; rfl)
      hSlopeAll hAffAll hOffset hLocal
    have hRefW : weights star referencePosition = weights fixed.reference.2.1 fixed.reference.2.2 := by
      have h := hFixedRefPos weights
      dsimp only [Fin.cast] at h
      exact h
    simpa only [defect, hFixedRefBase, hRefW] using h0
  have hIntBound := original_interval_bound_from_power_translation fixed epsilon_loc N weights
    inner hYpos hN1 A badRow badRoot weight hweightNn G hGnorm floorBad hfloorBds
    shift datum value
    (fun n u => innerUniformLaw_complex_eq_localInnerMean fixed epsilon_loc N weights (datum n u))
    (weightG r_wt B) hweightHi hbadRowCard hweightMeanLe
    (hTransApply G hGnorm) (hTransApply (fun z => (floorBad z : ℂ)) (fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfloorBds z).1]; exact (hfloorBds z).2))
    hagree hLocBound
  rw [hYeq]
  exact typeI_combine_final_bound data hs1 hrWt1 hBge positions twist weights m A_nat L A rfl
    G floorBad badRoot (fun _ => rfl) hYeq hNeq hXeqRho hYpos hY1 hX1 hN1 hrhoLe (by linarith)
    hdefect0 hdefect4 hcLocPos hzetaPos hepsLocPos hCLocPos hCfloorNn hgainPos hgainMain hgainErr hmainDef
    (calc Y ^ (zeta * epsilon_loc / 2)
        = (Y ^ zeta) ^ (epsilon_loc / 2) := by rw [← Real.rpow_mul hYpos.le]; congr 1; ring
      _ = N ^ (epsilon_loc / 2) := by rw [← hNeq]
      _ ≤ (localRadix fixed epsilon_loc N : ℝ) := hQrefLo)
    hE1Z hE9Z hbadRootCard
    (hfloorSum.trans (mul_le_mul_of_nonneg_left hEFZ hCfloorNn))
    hIntBound

/-! ### Main unconditional Type-I theorem for nonintegral powers -/

/-- Paper: `master:B` (power case, Type-I branch), `b:digital-estimate`.
Unconditional Type-I arithmetic estimate for nonintegral powers `scale * x ^ c` (`c > 1`). -/
theorem exists_typeI_power_arithmetic_estimate (data : GlobalData)
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : c ∉ Set.range Int.cast)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindependent : ∀ a : Fin data.bases.count,
      a ≠ star → ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star)) :
    ∃ b epsilon gain C : ℝ,
      0 < b ∧ b ≤ 1 / 100 ∧ 0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ 0 < C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ (positions : GlobalPosition data),
          (∀ a : Fin data.bases.count, Function.Injective (positions a)) →
          (∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
            (positions a j : ℝ) ≤ Xreal ^ epsilon) →
          ∀ (twist : Polynomial ℝ), twist.natDegree ≤ data.twistDegree →
          ∀ (weights : GlobalDigitWeight data),
            (∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)), weights a j 0 = 0) →
            Arithmetic.TypeIEstimate Xreal (Xreal ^ b)
              (Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition)))
              C
              (digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist) := by
  let s : ℕ := typeIPowerDegree c
  obtain ⟨hs1, hsLtC, hcLtS1⟩ := typeIPowerDegree_bounds hc hnonint
  let r_an : ℕ := typeIPowerAnalyticOrder c + 1
  obtain ⟨hs1LeR0, _, _⟩ := typeIPowerAnalyticOrder_bounds hc hnonint
  have hs1LeR : s + 1 ≤ r_an := by omega
  have hr2 : 2 ≤ r_an := by omega
  have hfloorC : ⌊c⌋₊ = s := by rw [Nat.floor_eq_iff (by linarith)]; exact ⟨hsLtC.le, hcLtS1⟩
  let shape : LocalShape := globalLocalShape data s 1 hs1 (Or.inl rfl)
  let r_wt : ℕ := max r_an data.bases.count
  let B : ℕ := max (r_wt + 10) (s ^ 2)
  have hrWt1 : 1 ≤ r_wt := le_trans (by omega : 1 ≤ r_an) (le_max_left _ _)
  have hBge : r_wt + 10 ≤ B := le_max_left _ _
  have hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s)) ≤ B := by
    have h1 := originalPowerRowCoordinate_card_le (Fin 1) (d := 0) (s := s) (fun _ => s) (fun _ => by simp)
    simp only [Fintype.card_fin, one_mul, Nat.zero_add] at h1
    exact h1.trans (le_max_right _ _)
  let v : ℝ := typeIPowerScaleGap c
  have hvPos : 0 < v := typeIPowerScaleGap_pos hc hnonint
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
      (max (8 * (r_an : ℝ) * ((s : ℝ) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)))
        (max (2 * ((11 * data.bases.count + 1 : ℕ) : ℝ)) (max (2 * (weightF r_wt B : ℝ)) 6)))))
  have hdenomGe100 : 100 ≤ denom_zeta := le_max_left _ _
  have hdenomPos : 0 < denom_zeta := by linarith
  let zeta : ℝ := min (min v tau) ((c - 1) / 2) / denom_zeta
  have hzetaPos : 0 < zeta := div_pos (lt_min (lt_min hvPos htauPos) (by linarith)) hdenomPos
  have hzetaLeV : zeta * denom_zeta ≤ v := by
    dsimp only [zeta]; rw [div_mul_cancel₀ _ hdenomPos.ne']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hzetaLeTau : zeta * denom_zeta ≤ tau := by
    dsimp only [zeta]; rw [div_mul_cancel₀ _ hdenomPos.ne']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hzetaLeC1 : zeta * denom_zeta ≤ (c - 1) / 2 := by
    dsimp only [zeta]; rw [div_mul_cancel₀ _ hdenomPos.ne']; exact min_le_right _ _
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
  have hzetaRow : zeta * ((s : ℝ) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) <
      tau / (4 * (r_an : ℝ)) := by
    have hd1 : 8 * (r_an : ℝ) * ((s : ℝ) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r_an : ℝ))]
    nlinarith only [hzetaPos, hd1, hzetaLeTau, htauPos]
  have hzetaMod : zeta * ((11 * shape.baseCount + 1 : ℕ) : ℝ) ≤ v / 2 := by
    have hd1 : 2 * ((11 * data.bases.count + 1 : ℕ) : ℝ) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    change zeta * ((11 * data.bases.count + 1 : ℕ) : ℝ) ≤ v / 2
    nlinarith only [hzetaPos, hd1, hzetaLeV]
  have hzetaFreq : zeta * (weightF r_wt B : ℝ) ≤ v / 2 := by
    have hd1 : 2 * (weightF r_wt B : ℝ) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    nlinarith only [hzetaPos, hd1, hzetaLeV]
  have hzetaSix : 6 * zeta ≤ v := by
    have hd1 : (6 : ℝ) ≤ denom_zeta := by
      dsimp only [denom_zeta]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    nlinarith only [hzetaPos, hd1, hzetaLeV]
  let b : ℝ := typeIPowerOuterExponent c zeta
  obtain ⟨_, hbPos, hbSmall, hbDegBudget, hbRange⟩ := typeIPowerScale_choice hc hnonint hzetaPos
  let rhoUpper : ℝ := (1 - 2 * b)⁻¹
  have h1m2bPos : 0 < 1 - 2 * b := by linarith
  have hrhoUpperGe1 : 1 ≤ rhoUpper := by rw [one_le_inv₀ h1m2bPos]; linarith
  have hrhoUpperLt2 : rhoUpper < 2 := by
    dsimp only [rhoUpper]; rw [inv_lt_comm₀ h1m2bPos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hcRhoUpper : c * rhoUpper ≤ (s : ℝ) + 1 - v := (hbRange rhoUpper hrhoUpperGe1 le_rfl).2
  have hcRhoUpperLtR : c * rhoUpper < (r_an : ℝ) - 1 := by
    have : (s : ℝ) + 2 ≤ (r_an : ℝ) := by exact_mod_cast (by omega : s + 2 ≤ r_an)
    linarith
  let gap_ceil : ℝ := (s : ℝ) + 1 - c
  have hgapCeilPos : 0 < gap_ceil := by linarith
  let gain_taylor : ℝ := min (v / 4) (min (gap_ceil / 4) (largeDerivativeKappa r_an / 200))
  have hgainTaylorPos : 0 < gain_taylor := by dsimp only [gain_taylor]; positivity
  have hgainTaylorCeil : gain_taylor ≤ gap_ceil / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200 := (min_le_right _ _).trans (min_le_right _ _)
  let epsilon_in : ℝ := min (1 / 2) (min (3 * tau / rhoUpper) (gap_ceil / (4 * ((s + 1 : ℕ) : ℝ))))
  have hepsInPos : 0 < epsilon_in := by dsimp only [epsilon_in]; positivity
  have hepsInLt1 : epsilon_in < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hepsInRho : epsilon_in * rhoUpper ≤ 3 * tau :=
    (le_div_iff₀ (by linarith)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hepsInCeil : c - ((⌊c⌋₊ + 1 : ℕ) : ℝ) + epsilon_in * ((⌊c⌋₊ + 1 : ℕ) : ℝ) + gain_taylor < 0 := by
    rw [hfloorC]
    have hmin : epsilon_in ≤ gap_ceil / (4 * ((s + 1 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((s + 1 : ℕ) : ℝ))).mp hmin
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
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
  let fixed : LocalFixed shape := powerLocalFixed shape star referencePosition windowLen hwin11
  let D : ℕ := powerTargetHeight (powerBaseSeparation shape.base star)
  have hD20 : 20 ≤ D := by dsimp only [D, powerTargetHeight]; omega
  have hDPos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  let cap : ℝ := min (1 / (1000000 * (D : ℝ))) (min (1 / ((s + 5 : ℕ) : ℝ))
    (min (eta / (zeta * (D : ℝ))) (min gain_taylor tau_arc / (6 * zeta))))
  have hcapPos : 0 < cap := by dsimp only [cap]; positivity
  obtain ⟨epsilon_loc, hepsLocPos, hepsLocCap, c_loc, C_loc, N₀, _, hcLocPos, hCLocPos, hN₀2, hLocal⟩ :=
    Local.exists_local_epsilon_le_cap fixed hcapPos
  have hepsLocD : epsilon_loc ≤ 1 / (1000000 * (D : ℝ)) := hepsLocCap.trans (min_le_left _ _)
  have hepsLoc1M : epsilon_loc ≤ 1 / 1000000 :=
    hepsLocD.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      linarith))
  have hepsLocDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon_loc ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < ((s + 5 : ℕ) : ℝ))).mp
      (hepsLocCap.trans ((min_le_right _ _).trans (min_le_left _ _)))
    change ((s + 5 : ℕ) : ℝ) * epsilon_loc ≤ 1; linarith
  have hepsLocEta : zeta * ((D : ℝ) * epsilon_loc) ≤ eta := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < zeta * (D : ℝ))).mp
      (hepsLocCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have hepsLocArc : 3 * zeta * epsilon_loc ≤ min gain_taylor tau_arc / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * zeta)).mp
      (hepsLocCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith
  let epsilon : ℝ := min epsilon_in (2 * zeta / rhoUpper)
  have hepsPos : 0 < epsilon := by dsimp only [epsilon]; positivity
  have hepsLe1 : epsilon ≤ 1 := (min_le_left _ _).trans hepsInLt1.le
  have hepsPosN2 : epsilon * rhoUpper ≤ 2 * zeta := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  let rootExp : ℝ := if s = 1 then 15 * zeta * epsilon_loc else zeta / 4
  have hrootExpPos : 0 < rootExp := by dsimp only [rootExp]; split_ifs <;> positivity
  let errExp : ℝ := min (zeta / rhoUpper) (min (rootExp / rhoUpper) (gain_taylor / (4 * (r_an : ℝ) * rhoUpper)))
  have herrExpPos : 0 < errExp := by dsimp only [errExp]; positivity
  let mainExp : ℝ := c_loc * zeta * epsilon_loc / (2 * rhoUpper)
  have hmainExpPos : 0 < mainExp := by dsimp only [mainExp]; positivity
  let gain : ℝ := min mainExp (errExp / 4)
  have hgainPos : 0 < gain := by dsimp only [gain]; positivity
  let C_floor : ℝ := (Fintype.card (LocalLabel shape) : ℝ) * originalShiftedPowerCountConstant c r_an
  have hCfloorNn : 0 ≤ C_floor :=
    mul_nonneg (Nat.cast_nonneg _) (originalShiftedPowerCountConstant_pos c r_an).le
  refine ⟨b, epsilon, gain, C_loc + 6 + 2 * C_floor, hbPos, hbSmall, hepsPos, hepsLe1, hgainPos, by linarith, ?_⟩
  -- Gather eventual `Y` hypotheses
  have htend : Tendsto (fun Y : ℝ => Y ^ zeta) atTop atTop := tendsto_rpow_atTop hzetaPos
  have hEvGridN := eventually_exists_original_power_grid_and_slopes fixed hepsLocPos
    (powerLocalFixed_heightScale shape star referencePosition windowLen hwin11)
    hindependent (fun label h1 h2 => powerLocalFixed_mem_retained label h1 h2) hepsLocD
  have hEvModN := eventually_originalPowerModulus_bounds fixed hepsLocPos hepsLoc1M
    (powerLocalFixed_heightScale shape star referencePosition windowLen hwin11)
    (targetExp := 1 / 1000000)
    (by
      change (D : ℝ) * epsilon_loc ≤ 1 / 1000000
      have h1 : 1000000 * ((D : ℝ) * epsilon_loc) ≤ 1 := by
        have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000000 * (D : ℝ))).mp hepsLocD
        linarith [show 1000000 * ((D : ℝ) * epsilon_loc) = epsilon_loc * (1000000 * (D : ℝ)) by ring]
      linarith)
  have hEvAffN := eventually_powerTypeI_localAffineForm_of_bounds (c := c) (scale := scale)
    fixed hepsLocPos hepsLoc1M
  have hEvRow := eventually_typeIPowerRows_nonresonance (c := c) (scale := scale) (v := v)
    hnonint hscale.ne' hvPos s r_an hs1 hs1LeR
  have hEvFreq := eventually_original_frequency_box_budget s
    (finitePowerCountConstant_pos c s r_an).le hFPos.le hzetaPos.le hzetaRow
  have hEvWeight := eventually_paper_weight_means
    (ι := OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s))
    (κ := OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s))
    hrWt1 hBge hCardCoord htauPos hzetaPos hzetaWT
  have hEvTrans := eventually_common_weight_translation
    (ι := OriginalPowerRowCoordinate (Fin 1) (fun _ : Fin 1 => s))
    (κ := OriginalPowerRowLabel (Fin 1) (fun _ : Fin 1 => s))
    (ν := Unit) hrWt1 hBge hCardCoord htauPos htau100 hzetaPos hzetaWT
    (badConstant := 1) (moveConstant := 1) (by norm_num) (by norm_num)
  have hEvMove := eventually_originalPowerRow_coordinate_movement
    (Group := Fin 1) (d := 0) (r := r_an) (fun _ : Fin 1 => s)
    (fun _ => by omega) (by omega) hc hscale hvPos htauPos hzetaPos hzetaMov
  have hEvTaylor := eventually_powerTypeI_original_error c scale s (gap := v) (gain := gain_taylor)
    hepsInPos.le htauPos.le (by linarith) hepsInRho
    (by
      have h1 : 3 * tau * ((s + 1 : ℕ) : ℝ) ≤ 3 * ((r_an + 1 : ℕ) : ℝ) * tau := by
        have : ((s + 1 : ℕ) : ℝ) ≤ ((r_an + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ r_an + 1)
        nlinarith only [this, htauPos]
      have h2 : 12 * (((r_an + 1 : ℕ) : ℝ) * tau) ≤ v := by
        have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * ((r_an + 1 : ℕ) : ℝ))).mp htauV
        linarith [show 12 * (((r_an + 1 : ℕ) : ℝ) * tau) = tau * (12 * ((r_an + 1 : ℕ) : ℝ)) by ring]
      have h3 : 3 * ((r_an + 1 : ℕ) : ℝ) * tau ≤ v / 4 := by
        linarith [show 3 * ((r_an + 1 : ℕ) : ℝ) * tau = 3 * (((r_an + 1 : ℕ) : ℝ) * tau) by ring]
      have hgt : gain_taylor ≤ v / 4 := min_le_left _ _
      linarith [hvPos])
  have hEvNear := eventually_original_shifted_power_near_integer_count
    hc hnonint hscale hepsInLt1 hgainTaylorPos r_an hr2 (by rw [hfloorC]; omega) hcRhoUpperLtR hepsInCeil
  have hEvArc := eventually_originalRetainedPower_arc_count
    hc hnonint hscale hepsInPos.le hepsInLt1 hetaLt hgainTaylorPos r_an hr2 (by rw [hfloorC]; omega)
    hArcRho hepsInCeil htauArcPos le_rfl
  have hEvRootAny := eventually_powerRootTests_bad_count_any fixed hc hnonint hscale
    hvPos hzetaPos hzetaV100 hepsLocPos hepsLoc1M hepsLocDeg (by nlinarith only [hzetaPos, hdenomGe100, hzetaLeC1])
    (fun a => by rw [powerLocalFixed_heightScale])
  have hEvMisc := typeI_eventual_Y_misc (scale := scale) (c := c) (rhoUpper := rhoUpper)
    (tau := tau) (zeta := zeta) (gain_taylor := gain_taylor) (tau_arc := tau_arc)
    (epsilon_loc := epsilon_loc) (errExp := errExp) (rootExp := rootExp) (s := s) (r_an := r_an)
    (by linarith) (by omega) htauPos htauSixth hzetaPos hzetaTau100 hepsLocPos hepsLoc1M
    hepsLocArc hgainTaylorPos htauArcPos rfl (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have hEvY := (htend.eventually (eventually_ge_atTop (N₀ : ℝ))).and
    ((htend.eventually hEvGridN).and ((htend.eventually hEvModN).and ((htend.eventually hEvAffN).and
      (hEvRow.and (hEvFreq.and (hEvWeight.and (hEvTrans.and (hEvMove.and (hEvTaylor.and
        (hEvNear.and (hEvArc.and (hEvRootAny.and hEvMisc))))))))))))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hEvY
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop h1m2bPos).eventually (eventually_ge_atTop (max Y₀ 2))] with Xreal hX1 hXlarge
  intro positions hinj hpos twist htwist weights hw interval m hm hmUpper
  have hmPower : (m : ℝ) ≤ Xreal ^ (2 * b) := by
    have hpower : (Xreal ^ b) ^ (2 : ℕ) = Xreal ^ (2 * b) := by
      rw [Parameters.rpow_nat_power (by linarith)]
      congr 1; push_cast; ring
    exact hmUpper.trans_eq hpower
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hYlo : Xreal ^ (1 - 2 * b) ≤ Xreal / (m : ℝ) := by
    rw [le_div_iff₀ hmPos]
    calc Xreal ^ (1 - 2 * b) * (m : ℝ)
        ≤ Xreal ^ (1 - 2 * b) * Xreal ^ (2 * b) :=
          mul_le_mul_of_nonneg_left hmPower (Real.rpow_nonneg (by linarith) _)
      _ = Xreal ^ (1 : ℝ) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
      _ = Xreal := Real.rpow_one Xreal
  obtain ⟨hN0, hG, hM, hA, hRow, hFreq, hWt, hTr, hMv, hTy, hNr, hAr, hRt, hMc⟩ :=
    hY₀ (Xreal / (m : ℝ)) (((le_max_left Y₀ 2).trans hXlarge).trans hYlo)
  exact typeI_single_modulus_bound data hscale hc hnonint star referencePosition hindependent
    hs1 (by omega) hr2 hrWt1 hBge (le_max_left _ _) (le_max_right _ _) hCardCoord
    shape rfl rfl rfl rfl (fun _ => rfl) rfl fixed rfl rfl rfl rfl (fun _ => rfl)
    (powerLocalFixed_heightScale shape star referencePosition windowLen hwin11)
    hvPos htauPos hzetaPos hzetaTau100 hzetaMod hzetaFreq h1m2bPos rfl hrhoUpperGe1
    hbDegBudget hbRange htauKappa hgainTaylorPos hgainTaylorKappa hetaPos hwinZeta
    hepsLocPos hepsLoc1M hepsLocEta hcLocPos hCLocPos hepsPos.le hepsLe1 (min_le_left _ _) hepsPosN2
    rfl ((min_le_right _ _).trans (min_le_left _ _))
    hgainPos (min_le_left _ _) (by linarith [min_le_right mainExp (errExp / 4)]) rfl rfl hCfloorNn
    hX1 hm hmPower (Xreal / (m : ℝ)) ((Xreal / (m : ℝ)) ^ zeta) rfl rfl
    (((le_max_right Y₀ 2).trans hXlarge).trans hYlo)
    positions hinj hpos twist htwist weights hw interval
    (hLocal _ hN0).2
    hG hM hA hRow hFreq hWt hTr hMv hTy hNr hAr hRt hMc

end GelfondSarnak.PowerTransfer
