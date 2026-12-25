import GelfondSarnak.AutomataComparison.ComparisonExpansion
import GelfondSarnak.AutomataComparison.PolynomialTemplates
import GelfondSarnak.Power.PowerLocalAssembly
import GelfondSarnak.Power.PowerTypeI
import GelfondSarnak.Power.PowerTypeII
import GelfondSarnak.Transfer.PolynomialRows.LocalEpsilonControl

/-! # Shared capped local-parameter and comparison support for power inputs

Closes the condition `localEpsilon fixed ≤ cap` for the `Targets.LocalFixed` and
`Targets.WindowConfiguration` records for single-base automatic comparisons (`shape.baseCount = 1`,
where `powerBaseSeparation = 1` and `powerTargetHeight = 120`):

- When `2 ≤ shape.degree`, lowering `fixed.testPower` suffices via
  `PolynomialRows.localEpsilon_le_testPower`, keeping `fixed.heightScale = 10`.
- When `shape.degree = 1`, lowering `fixed.heightScale` to
  `min 10 (100 * (shape.degree + 10) * cap)` suffices via
  `Parameters.localEpsilon_height_budget`, while keeping `120 * localEpsilon ≤ heightScale`
  and `30 * localEpsilon + 120 * localEpsilon < heightScale / 2`.

Also provides the capped grid/slope/modulus/root-test theorems, the nonintegral-power
versions of `typeIComparisonPiece_eq_automaticLocalProduct` and
`typeIIComparisonPiece_eq_automaticLocalProduct` under floor agreement, the
generic `power_windowSubstitutionMean_sub_pieceMean_le` error bridge, and the
elementary lemma `power_model_floor_bounds_of_approx`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate
open Polynomial Parameters Targets Filter Transfer PowerTransfer TestGeometry Local

/-! ### Part 1: Single-base separation and capped `LocalFixed` -/

/-- Paper: `b:mb-powerseparation`. For a single-base local shape, the
base-separation distance is identically `1`. -/
theorem powerBaseSeparation_one_base {shape : LocalShape} (hbase : shape.baseCount = 1)
    (star : Fin shape.baseCount) :
    powerBaseSeparation shape.base star = 1 := by
  have huniq : ∀ i : Fin shape.baseCount, i = star := fun i => Fin.ext (by omega)
  letI : Nonempty (Fin shape.baseCount) := ⟨star⟩
  unfold powerBaseSeparation
  trans (⨅ _ : Fin shape.baseCount, (1 : ℝ))
  · exact iInf_congr fun i => by simp [huniq i]
  · exact ciInf_const

/-- Paper: `b:mb-powerseparation`. For a single-base local shape, the
prescribed target height is literally `120`. -/
theorem powerTargetHeight_one_base {shape : LocalShape} (hbase : shape.baseCount = 1)
    (star : Fin shape.baseCount) :
    powerTargetHeight (powerBaseSeparation shape.base star) = 120 := by
  rw [powerBaseSeparation_one_base hbase star, powerTargetHeight]
  norm_num

/-- The `LocalFixed` record for power inputs whose `localEpsilon` satisfies
`localEpsilon fixed ≤ cap`. -/
def powerLocalFixedCapped (shape : LocalShape) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen cap : ℝ)
    (hwin : 11 < windowLen) (hcap : 0 < cap) : LocalFixed shape where
  heightScale := fun _ =>
    if shape.degree = 1 then min 10 (100 * ((shape.degree : ℝ) + 10) * cap) else 10
  heightScale_pos := fun _ => by
    split_ifs
    · have : (0 : ℝ) < (shape.degree : ℝ) + 10 := by positivity
      exact lt_min (by norm_num) (by positivity)
    · norm_num
  windowLength := windowLen
  windowLength_large := fun _ => by
    split_ifs
    · linarith [min_le_left (10 : ℝ) (100 * ((shape.degree : ℝ) + 10) * cap)]
    · linarith
  testPower := if shape.degree = 1 then 1 / 10 else min (1 / 10) cap
  testPower_pos := by
    split_ifs
    · norm_num
    · exact lt_min (by norm_num) hcap
  testPower_le := by
    split_ifs
    · norm_num
    · exact min_le_left _ _
  reference := (⟨shape.groups - 1, by
    have := shape.groups_one_or_two; omega⟩, ⟨star, pos⟩)
  reference_last_group := by
    have := shape.groups_one_or_two; dsimp only; omega
  retained := Finset.univ.filter (fun label : LocalLabel shape =>
    label.1 = ⟨shape.groups - 1, by have := shape.groups_one_or_two; omega⟩ ∧
    label.2.1 = star)
  reference_mem := by simp
  retained_group_base := fun _ hlabel => (Finset.mem_filter.mp hlabel).2
  massBound := 6
  massBound_pos := by norm_num
  badBound := 1
  badBound_pos := by norm_num
  offsetBound := 6
  offsetBound_pos := by norm_num

@[simp] theorem powerLocalFixedCapped_reference (shape : LocalShape) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen cap : ℝ)
    (hwin : 11 < windowLen) (hcap : 0 < cap) :
    (powerLocalFixedCapped shape star pos windowLen cap hwin hcap).reference =
      (⟨shape.groups - 1, by have := shape.groups_one_or_two; omega⟩, ⟨star, pos⟩) := rfl

theorem powerLocalFixedCapped_mem_retained {shape : LocalShape} {star : Fin shape.baseCount}
    {pos : Fin (shape.positionCount star)} {windowLen cap : ℝ}
    {hwin : 11 < windowLen} {hcap : 0 < cap}
    {label : LocalLabel shape}
    (hg : label.1 = (powerLocalFixedCapped shape star pos windowLen cap hwin hcap).reference.1)
    (hb : label.2.1 = star) :
    label ∈ (powerLocalFixedCapped shape star pos windowLen cap hwin hcap).retained :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, hb⟩

theorem powerLocalFixedCapped_heightScale_le_ten (shape : LocalShape) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen cap : ℝ)
    (hwin : 11 < windowLen) (hcap : 0 < cap) (a : Fin shape.baseCount) :
    (powerLocalFixedCapped shape star pos windowLen cap hwin hcap).heightScale a ≤ 10 := by
  dsimp only [powerLocalFixedCapped]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem powerLocalFixedCapped_heightScale_eq_ten_of_ge_two {shape : LocalShape}
    (hdeg : 2 ≤ shape.degree) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen cap : ℝ)
    (hwin : 11 < windowLen) (hcap : 0 < cap) (a : Fin shape.baseCount) :
    (powerLocalFixedCapped shape star pos windowLen cap hwin hcap).heightScale a = 10 := by
  dsimp only [powerLocalFixedCapped]
  rw [ite_eq_right (by omega : shape.degree ≠ 1)]

/-- Paper: `b:sp-powerscales`, the cap on `localEpsilon`. `powerLocalFixedCapped` satisfies
`localEpsilon fixed ≤ cap` in both degree regimes. -/
theorem powerLocalFixedCapped_localEpsilon_le (shape : LocalShape) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen cap : ℝ)
    (hwin : 11 < windowLen) (hcap : 0 < cap) :
    localEpsilon (powerLocalFixedCapped shape star pos windowLen cap hwin hcap) ≤ cap := by
  let fixed := powerLocalFixedCapped shape star pos windowLen cap hwin hcap
  by_cases h1 : shape.degree = 1
  · have hb := localEpsilon_height_budget fixed star
    have hhs : fixed.heightScale star ≤ 100 * ((shape.degree : ℝ) + 10) * cap := by
      dsimp only [fixed, powerLocalFixedCapped]
      rw [ite_eq_left h1]
      exact min_le_right _ _
    have hden : (0 : ℝ) < 100 * ((shape.degree : ℝ) + 10) := by positivity
    exact hb.trans ((div_le_iff₀ hden).mpr (by linarith))
  · have h2 : 2 ≤ shape.degree := by have := shape.degree_pos; omega
    have hb := PolynomialRows.localEpsilon_le_testPower fixed h2
    have htp : fixed.testPower ≤ cap := by
      dsimp only [fixed, powerLocalFixedCapped]
      rw [ite_eq_right h1]
      exact min_le_right _ _
    exact hb.trans htp

/-- Paper: `b:sp-powerscales`. For a single-base capped configuration with
`cap ≤ 1 / (1000000 * 120)`, the target height budget holds for every base. -/
theorem powerLocalFixedCapped_target_budget {shape : LocalShape} (hbase : shape.baseCount = 1)
    (star : Fin shape.baseCount) (pos : Fin (shape.positionCount star))
    {windowLen cap : ℝ} (hwin : 11 < windowLen) (hcap : 0 < cap)
    (hcapD : cap ≤ 1 / (1000000 * 120 : ℝ)) :
    let fixed := powerLocalFixedCapped shape star pos windowLen cap hwin hcap
    (powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) : ℝ) *
      localEpsilon fixed ≤ fixed.heightScale fixed.reference.2.1 := by
  intro fixed
  have hD : powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) = 120 :=
    powerTargetHeight_one_base hbase fixed.reference.2.1
  rw [hD]
  push_cast
  have hb := localEpsilon_height_budget fixed fixed.reference.2.1
  have hhsPos : 0 < fixed.heightScale fixed.reference.2.1 := fixed.heightScale_pos _
  have hd1 : (1 : ℝ) ≤ (shape.degree : ℝ) := by exact_mod_cast shape.degree_pos
  have hden : (120 : ℝ) ≤ 100 * ((shape.degree : ℝ) + 10) := by linarith
  have hstep := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 120)
  have hcancel : (120 : ℝ) * (fixed.heightScale fixed.reference.2.1 / (100 * ((shape.degree : ℝ) + 10))) ≤
      fixed.heightScale fixed.reference.2.1 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 100 * ((shape.degree : ℝ) + 10))]
    nlinarith [hden, hhsPos]
  exact hstep.trans hcancel

/-! ### Part 2: Capped grid, slope, and modulus bounds -/

/-- Paper: `b:sp-powerscales`, `b:sp-marg`, `b:sp-mix`. Generalizes
`eventually_exists_original_power_grid_and_slopes` to any `LocalFixed` satisfying
the target-height budget `(powerTargetHeight ...) * epsilon ≤ heightScale star`. -/
theorem eventually_exists_power_grid_and_slopes_capped {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hindependent : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    (hretained : ∀ label : LocalLabel shape, label.1 = fixed.reference.1 →
      label.2.1 = fixed.reference.2.1 → label ∈ fixed.retained)
    (hbudget : (powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) : ℝ) *
      epsilon ≤ fixed.heightScale fixed.reference.2.1) :
    ∀ᶠ N : ℝ in atTop, ∃ (grid : LocalGrid fixed epsilon N) (slope : Fin shape.groups → ℝ),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) ∧
      grid.retainedHeight = powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) ∧
      grid.commonModulus = originalPowerModulus fixed epsilon N ∧
      (∀ group, slope group ∈ Set.Ico 0 (grid.commonModulus : ℝ)) ∧
      (∀ label ∈ fixed.retained, slope label.1 = slope fixed.reference.1) ∧
      ∀ (count : ℕ) (data : LocalData shape count),
        LocalSlopeTests grid data (fun _ _ label => slope label.1) := by
  let D := powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1)
  have hD : 1 ≤ D := by dsimp only [D, powerTargetHeight]; omega
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon,
    eventually_actual_power_local_slopes fixed hepsilon hindependent hretained]
    with N hN hradix hslopes
  have hQ (a) : 2 ≤ localBaseRadix fixed epsilon N a := by
    rw [localBaseRadix_eq_repeated]
    have := (hradix a).2.2.1
    omega
  have hselected : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
    have h := (hradix fixed.reference.2.1).2.1
    rwa [repeatedRadix_selected (shape.base_ge_two _), ← localRadix_eq_selected] at h
  have hQstar : 2 ≤ localRadix fixed epsilon N := by
    simpa only [Drawing.localBaseRadix_reference] using hQ fixed.reference.2.1
  have htargetBound : D ≤ ceilingHeight (localBaseRadix fixed epsilon N fixed.reference.2.1)
      N (fixed.heightScale fixed.reference.2.1) := by
    rw [Drawing.localBaseRadix_reference]
    have hlogN : 0 < Real.log N := Real.log_pos hN
    have hlogQ : 0 < Real.log (localRadix fixed epsilon N : ℝ) :=
      Real.log_pos (by exact_mod_cast hQstar)
    have hlog := Real.log_le_log
      (by exact_mod_cast (show 0 < localRadix fixed epsilon N by omega)) hselected
    rw [Real.log_rpow (by linarith : 0 < N)] at hlog
    have hscale : (D : ℝ) ≤
        fixed.heightScale fixed.reference.2.1 * Real.logb (localRadix fixed epsilon N : ℝ) N := by
      rw [Real.logb, ← mul_div_assoc, le_div_iff₀ hlogQ]
      have hfirst := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
      have hsecond := mul_le_mul_of_nonneg_right hbudget hlogN.le
      nlinarith
    exact_mod_cast hscale.trans
      (Nat.le_ceil (fixed.heightScale fixed.reference.2.1 * Real.logb (localRadix fixed epsilon N : ℝ) N))
  let grid := originalPowerGrid fixed epsilon N D hN hQ hD htargetBound
  obtain ⟨slope, hbox, hequal, htests⟩ := hslopes grid (fun _ => rfl) rfl
  exact ⟨grid, slope, (fun _ => rfl), rfl, rfl, hbox, hequal, htests⟩

/-- Paper: `b:sp-powerscales`. Generalizes `eventually_originalPowerModulus_bounds`
from `heightScale = 10` to `heightScale ≤ 10`. -/
theorem eventually_originalPowerModulus_bounds_capped {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon targetExp : ℝ}
    (hepsilon : 0 < epsilon) (hepsCap : epsilon ≤ 1 / 1000000)
    (hheightLe : ∀ a, fixed.heightScale a ≤ 10)
    (htarg : (powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) : ℝ) *
      epsilon ≤ targetExp) :
    ∀ᶠ N : ℝ in atTop,
      ∀ grid : LocalGrid fixed epsilon N,
        (∀ a, grid.lowerHeight a =
          ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
        grid.retainedHeight =
          powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) →
        grid.commonModulus = originalPowerModulus fixed epsilon N →
        1 < N ∧
        (∀ a, 2 ≤ localBaseRadix fixed epsilon N a) ∧
        4 ≤ localRadix fixed epsilon N ∧
        N ^ (epsilon / 2) ≤ (localRadix fixed epsilon N : ℝ) ∧
        (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon ∧
        1 ≤ localOuterLength N ∧ (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) ∧
        1 ≤ localInnerLength fixed epsilon N ∧
        (localInnerLength fixed epsilon N : ℝ) ≤ N ∧
        1 ≤ grid.commonModulus ∧
        (grid.commonModulus : ℝ) ≤ N ^ ((11 * shape.baseCount : ℕ) : ℝ) ∧
        (grid.targetModulus : ℝ) ≤ N ^ targetExp ∧
        ∀ a, N ^ fixed.windowLength ≤
          (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
  let D := powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon]
    with N hN1 hrad
  intro grid _hlower hret hcom
  have hNpos : 0 < N := zero_lt_one.trans hN1
  have hN0 : 0 ≤ N := hNpos.le
  have hQa (a) : 2 ≤ localBaseRadix fixed epsilon N a := by
    rw [localBaseRadix_eq_repeated]
    have := (hrad a).2.2.1
    omega
  have hQaLe (a) : (localBaseRadix fixed epsilon N a : ℝ) ≤ N ^ epsilon := by
    rw [localBaseRadix_eq_repeated]
    exact (hrad a).2.1
  have hQref4 : 4 ≤ localRadix fixed epsilon N := by
    rw [localRadix_eq_selected, ← repeatedRadix_selected (shape.base_ge_two _)]
    exact (hrad fixed.reference.2.1).2.2.1
  have hQrefLo : N ^ (epsilon / 2) ≤ (localRadix fixed epsilon N : ℝ) := by
    rw [localRadix_eq_selected, ← repeatedRadix_selected (shape.base_ge_two _)]
    exact (hrad fixed.reference.2.1).1
  have hQrefHi : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
    rw [localRadix_eq_selected, ← repeatedRadix_selected (shape.base_ge_two _)]
    exact (hrad fixed.reference.2.1).2.1
  have hOuter1 : 1 ≤ localOuterLength N := by
    unfold localOuterLength
    have hN2 : 1 ≤ N ^ 2 := by nlinarith
    have hfl : 1 ≤ ⌊N ^ 2⌋ := Int.le_floor.mpr (by simpa using hN2)
    omega
  have hOuterHi : (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) := by
    unfold localOuterLength
    have hnonneg : 0 ≤ ⌊N ^ 2⌋ := Int.floor_nonneg.mpr (by positivity)
    change ((⌊N ^ 2⌋.toNat : ℕ) : ℝ) ≤ N ^ (2 : ℕ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    exact Int.floor_le _
  have hInner1 : 1 ≤ localInnerLength fixed epsilon N := by
    change 1 ≤ localRadix fixed epsilon N ^ 300
    exact Nat.pow_pos (by omega)
  have hInnerHi : (localInnerLength fixed epsilon N : ℝ) ≤ N := by
    change ((localRadix fixed epsilon N ^ 300 : ℕ) : ℝ) ≤ N
    rw [Nat.cast_pow]
    calc (localRadix fixed epsilon N : ℝ) ^ 300
        ≤ (N ^ epsilon) ^ 300 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQrefHi _
      _ = N ^ (300 * epsilon) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
          congr 1; push_cast; ring
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ = N := Real.rpow_one N
  have hCom1 : 1 ≤ grid.commonModulus := grid.commonModulus_pos
  have hComHi : (grid.commonModulus : ℝ) ≤ N ^ ((11 * shape.baseCount : ℕ) : ℝ) := by
    rw [hcom]
    unfold originalPowerModulus
    rw [Nat.cast_prod]
    have hfactor (a : Fin shape.baseCount) :
        ((localBaseRadix fixed epsilon N a ^
          ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a) : ℕ) : ℝ) ≤
          N ^ (11 : ℝ) := by
      have hcb := (ceilingHeight_bounds (hQa a) hN1.le (fixed.heightScale_pos a).le).2
      have hQpos : (1 : ℝ) < (localBaseRadix fixed epsilon N a : ℝ) := by
        exact_mod_cast (by have := hQa a; omega : 1 < localBaseRadix fixed epsilon N a)
      have hQ0 : 0 < (localBaseRadix fixed epsilon N a : ℝ) := zero_lt_one.trans hQpos
      have hlogQ0 : Real.log (localBaseRadix fixed epsilon N a : ℝ) ≠ 0 :=
        (Real.log_pos hQpos).ne'
      have hpowH :
          (localBaseRadix fixed epsilon N a : ℝ) ^
            (fixed.heightScale a * Real.logb (localBaseRadix fixed epsilon N a : ℝ) N) =
            N ^ fixed.heightScale a := by
        rw [Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hNpos, Real.logb]
        congr 1
        field_simp [hlogQ0]
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      calc (localBaseRadix fixed epsilon N a : ℝ) ^
            ((ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a) : ℕ) : ℝ)
          ≤ (localBaseRadix fixed epsilon N a : ℝ) ^
              (fixed.heightScale a * Real.logb (localBaseRadix fixed epsilon N a : ℝ) N + 1) :=
            Real.rpow_le_rpow_of_exponent_le hQpos.le hcb.le
        _ = (localBaseRadix fixed epsilon N a : ℝ) ^
              (fixed.heightScale a * Real.logb (localBaseRadix fixed epsilon N a : ℝ) N) *
              (localBaseRadix fixed epsilon N a : ℝ) ^ (1 : ℝ) := Real.rpow_add hQ0 _ _
        _ = N ^ fixed.heightScale a * (localBaseRadix fixed epsilon N a : ℝ) := by
            rw [hpowH, Real.rpow_one]
        _ ≤ N ^ (10 : ℝ) * N ^ epsilon :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1.le (hheightLe a))
              (hQaLe a) hQ0.le (Real.rpow_nonneg hN0 _)
        _ ≤ N ^ (10 : ℝ) * N ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith))
              (Real.rpow_nonneg hN0 _)
        _ = N ^ (11 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    calc ∏ a : Fin shape.baseCount,
          ((localBaseRadix fixed epsilon N a ^
            ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a) : ℕ) : ℝ)
        ≤ ∏ _a : Fin shape.baseCount, N ^ (11 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ => hfactor a)
      _ = (N ^ (11 : ℝ)) ^ shape.baseCount := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = N ^ ((11 * shape.baseCount : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
          congr 1; push_cast; ring
  have hTarg : (grid.targetModulus : ℝ) ≤ N ^ targetExp := by
    change ((localRadix fixed epsilon N ^ grid.retainedHeight : ℕ) : ℝ) ≤ N ^ targetExp
    rw [hret, Nat.cast_pow]
    calc (localRadix fixed epsilon N : ℝ) ^ D
        ≤ (N ^ epsilon) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hQrefHi _
      _ = N ^ ((D : ℝ) * epsilon) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0, mul_comm epsilon (D : ℝ)]
      _ ≤ N ^ targetExp := Real.rpow_le_rpow_of_exponent_le hN1.le htarg
  have hUp (a : Fin shape.baseCount) :
      N ^ fixed.windowLength ≤
        (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
    have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a :=
      by exact_mod_cast (by have := hQa a; omega : 0 < localBaseRadix fixed epsilon N a)
    have hQa1 : (1 : ℝ) < localBaseRadix fixed epsilon N a :=
      by exact_mod_cast (by have := hQa a; omega : 1 < localBaseRadix fixed epsilon N a)
    have hlogQ : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) := Real.log_pos hQa1
    have hwinPos : 0 ≤ fixed.windowLength :=
      by linarith [fixed.heightScale_pos a, fixed.windowLength_large a]
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1.le
    have hup : fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) ≤
        (localUpperHeight fixed epsilon N a : ℝ) := by
      unfold localUpperHeight
      have hnonneg : 0 ≤ fixed.windowLength *
          (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) := by positivity
      exact (Int.le_ceil _).trans (by
        exact_mod_cast (Int.toNat_of_nonneg (Int.ceil_nonneg hnonneg)).ge)
    have hlogEq : fixed.windowLength * Real.log N ≤
        (localUpperHeight fixed epsilon N a : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hup hlogQ.le
      calc fixed.windowLength * Real.log N
          = fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) *
              Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
            field_simp [hlogQ.ne']
        _ ≤ _ := hm
    rw [Real.rpow_def_of_pos hNpos, ← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hlogEq)
  exact ⟨hN1, hQa, hQref4, hQrefLo, hQrefHi, hOuter1, hOuterHi, hInner1, hInnerHi,
    hCom1, hComHi, hTarg, hUp⟩

/-! ### Part 3: Generalized degree-1 root test and unified capped root test -/

private theorem capped_eventually_radix_scales {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon : ℝ} (heps : 0 < epsilon) :
    ∀ᶠ N : ℝ in atTop,
      1 < N ∧
      2 ≤ localRadix fixed epsilon N ∧
      (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon ∧
      N ^ (epsilon / 2) / (shape.base fixed.reference.2.fst : ℝ) ≤ (localRadix fixed epsilon N : ℝ) ∧
      ∀ a : Fin shape.baseCount,
        2 ≤ localBaseRadix fixed epsilon N a ∧
        N ^ (epsilon / 2) ≤ (localBaseRadix fixed epsilon N a : ℝ) ∧
        (localBaseRadix fixed epsilon N a : ℝ) ≤ N ^ epsilon ∧
        localUpperHeight fixed epsilon N a ≤ ⌈2 * fixed.windowLength / epsilon⌉₊ := by
  let maxBase : ℕ := (Finset.univ.image shape.base).max' ⟨shape.base fixed.reference.2.fst,
    Finset.mem_image.mpr ⟨fixed.reference.2.fst, Finset.mem_univ _, rfl⟩⟩
  have hBaseLe : ∀ a : Fin shape.baseCount, shape.base a ≤ maxBase := fun a =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  let cFactor : ℝ := 2 * (shape.base fixed.reference.2.fst : ℝ) * (maxBase : ℝ)
  have hEv1 : ∀ᶠ N : ℝ in atTop, cFactor * N ^ (epsilon / 2) ≤ N ^ epsilon :=
    eventually_const_mul_rpow_le cFactor (by linarith : epsilon / 2 < epsilon)
  have hEv2 : ∀ᶠ N : ℝ in atTop, (2 : ℝ) * (shape.base fixed.reference.2.fst : ℝ) ≤ N ^ (epsilon / 2) := by
    filter_upwards [eventually_const_mul_rpow_le (2 * (shape.base fixed.reference.2.fst : ℝ))
      (by linarith : (0 : ℝ) < epsilon / 2)] with N hN
    simpa only [Real.rpow_zero, mul_one] using hN
  filter_upwards [eventually_gt_atTop (1 : ℝ), hEv1, hEv2] with N hN1 hC1 hC2
  have hN0 : 1 ≤ N := hN1.le
  have hNpos : 0 < N := zero_lt_one.trans hN1
  have hRefGe2 : 2 ≤ shape.base fixed.reference.2.fst := shape.base_ge_two _
  have hRefPos : (0 : ℝ) < shape.base fixed.reference.2.fst := by
    exact_mod_cast (by omega : 0 < shape.base fixed.reference.2.fst)
  have hSel := primeScale_bounds hRefGe2 hN0 heps.le
  change N ^ epsilon / (shape.base fixed.reference.2.fst : ℝ) ≤ (localRadix fixed epsilon N : ℝ) ∧
    (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon at hSel
  have hHalfLeN : N ^ (epsilon / 2) ≤ N ^ epsilon :=
    Real.rpow_le_rpow_of_exponent_le hN0 (by linarith)
  have hQlow : N ^ (epsilon / 2) / (shape.base fixed.reference.2.fst : ℝ) ≤
      (localRadix fixed epsilon N : ℝ) :=
    (div_le_div_of_nonneg_right hHalfLeN hRefPos.le).trans hSel.1
  have hQge2 : 2 ≤ localRadix fixed epsilon N := by
    exact_mod_cast ((le_div_iff₀ hRefPos).mpr (hC2.trans hHalfLeN)).trans hSel.1
  refine ⟨hN1, hQge2, hSel.2, hQlow, ?_⟩
  intro a
  have hAGe2 : 2 ≤ shape.base a := shape.base_ge_two a
  have hRep := repeatedRadix_bounds hAGe2 hRefGe2 hN0 heps.le
  rw [← localBaseRadix_eq_repeated] at hRep
  have hAPos : (0 : ℝ) < shape.base a := by exact_mod_cast (by omega : 0 < shape.base a)
  have hDenomPos : (0 : ℝ) < (shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ) := by
    positivity
  have hDenomLe : 2 * (shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ) ≤ cFactor := by
    have h1 : (shape.base a : ℝ) ≤ maxBase := by exact_mod_cast hBaseLe a
    dsimp only [cFactor]; nlinarith [hRefPos]
  have hProd : 2 * ((shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ)) * N ^ (epsilon / 2) ≤
      N ^ epsilon := by
    calc 2 * ((shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ)) * N ^ (epsilon / 2)
        = (2 * (shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ)) * N ^ (epsilon / 2) := by ring
      _ ≤ cFactor * N ^ (epsilon / 2) := mul_le_mul_of_nonneg_right hDenomLe (Real.rpow_nonneg hNpos.le _)
      _ ≤ N ^ epsilon := hC1
  have h2LePow : (2 : ℝ) ≤ N ^ (epsilon / 2) := by
    have hRef1 : (1 : ℝ) ≤ shape.base fixed.reference.2.fst := by
      exact_mod_cast (by omega : 1 ≤ shape.base fixed.reference.2.fst)
    linarith [hC2]
  have hQalow : N ^ (epsilon / 2) ≤ (localBaseRadix fixed epsilon N a : ℝ) := by
    have h1 : N ^ (epsilon / 2) ≤ 2 * N ^ (epsilon / 2) := by
      have := Real.rpow_nonneg hNpos.le (epsilon / 2); linarith
    exact (h1.trans ((le_div_iff₀ hDenomPos).mpr (by linarith))).trans hRep.1
  have hQage2 : 2 ≤ localBaseRadix fixed epsilon N a := by exact_mod_cast (h2LePow.trans hQalow)
  have hWinNonneg : 0 ≤ fixed.windowLength := by
    linarith [fixed.heightScale_pos a, fixed.windowLength_large a]
  have hCeil := ceilingHeight_uniform_bound hQage2 hN1 heps hWinNonneg hQalow
  have hUpperEq : localUpperHeight fixed epsilon N a =
      ceilingHeight (localBaseRadix fixed epsilon N a) N fixed.windowLength := by
    rw [localUpperHeight_eq_rounded]; rfl
  exact ⟨hQage2, hQalow, hRep.2, hUpperEq ▸ hCeil⟩

private theorem capped_baseRadix_pow_height_lower {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N hmin : ℝ} (grid : LocalGrid fixed epsilon N) (a : Fin shape.baseCount)
    (height : ℕ) (hN : 1 < N) (hQa : 2 ≤ localBaseRadix fixed epsilon N a)
    (hQaUpper : (localBaseRadix fixed epsilon N a : ℝ) ≤ N ^ epsilon)
    (hHeightScale : hmin ≤ fixed.heightScale a)
    (hEpsDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon ≤ hmin / 2)
    (hHeight : grid.lowerHeight a < height) :
    N ^ (hmin / 2) ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ height := by
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hQaReal : (2 : ℝ) ≤ localBaseRadix fixed epsilon N a := by exact_mod_cast hQa
  have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a := by linarith
  have hLogQaPos : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) := Real.log_pos (by linarith)
  have hNear := (abs_le.mp (grid.lowerHeight_near a)).1
  have hHeightGe : (grid.lowerHeight a : ℝ) ≤ (height : ℝ) := by exact_mod_cast hHeight.le
  have hLogUpper : Real.log (localBaseRadix fixed epsilon N a : ℝ) ≤ epsilon * Real.log N := by
    have h := Real.log_le_log hQaPos hQaUpper
    rwa [Real.log_rpow hNpos] at h
  have hStep1 : fixed.heightScale a * Real.log N -
        ((shape.degree + 5 : ℕ) : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) ≤
      (height : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
    have hmul : fixed.heightScale a * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) -
        ((shape.degree + 5 : ℕ) : ℝ) ≤ (height : ℝ) := by
      have hcast : ((shape.degree + 5 : ℕ) : ℝ) = (shape.degree : ℝ) + 5 := by push_cast; ring
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hmul hLogQaPos.le
    calc fixed.heightScale a * Real.log N -
          ((shape.degree + 5 : ℕ) : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ)
        = (fixed.heightScale a * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) -
            ((shape.degree + 5 : ℕ) : ℝ)) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
          field_simp [hLogQaPos.ne']
      _ ≤ (height : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := hmul2
  have hLogNnonneg : 0 ≤ Real.log N := Real.log_nonneg hN.le
  have hDegMul : ((shape.degree + 5 : ℕ) : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) ≤
      (hmin / 2) * Real.log N := by
    calc ((shape.degree + 5 : ℕ) : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ)
        ≤ ((shape.degree + 5 : ℕ) : ℝ) * (epsilon * Real.log N) :=
          mul_le_mul_of_nonneg_left hLogUpper (Nat.cast_nonneg _)
      _ = (((shape.degree + 5 : ℕ) : ℝ) * epsilon) * Real.log N := by ring
      _ ≤ (hmin / 2) * Real.log N := mul_le_mul_of_nonneg_right hEpsDeg hLogNnonneg
  have hExpGe : (hmin / 2) * Real.log N ≤ (height : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
    nlinarith
  have hExpEq : (hmin / 2) * Real.log N = Real.log (N ^ (hmin / 2)) := (Real.log_rpow hNpos _).symm
  have hPowEq : (height : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) =
      Real.log ((localBaseRadix fixed epsilon N a : ℝ) ^ height) := by rw [← Real.log_pow]
  rw [hExpEq, hPowEq] at hExpGe
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hNpos _) (pow_pos hQaPos height)).mp hExpGe

private theorem capped_domination_of_prod_le {c kabs B Tstar : ℝ}
    (hB : 0 < B) (hT : 0 < Tstar)
    (hprod : 2 * kabs * (16 : ℝ) ^ c * Tstar ≤ B) :
    kabs * (4 : ℝ) ^ c / B ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) := by
  have hsq : (1 / 4 : ℝ) ^ c * (16 : ℝ) ^ c = (4 : ℝ) ^ c := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [div_le_iff₀ hB]
  calc kabs * (4 : ℝ) ^ c
      = ((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar)) * (2 * kabs * (16 : ℝ) ^ c * Tstar) := by
        rw [← hsq]; field_simp [hT.ne']
    _ ≤ ((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar)) * B :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

private theorem capped_integer_box_card_le {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2 * R + 1 := by
  have hf0 : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  rw [Int.card_Icc]
  have hnonneg : (0 : ℤ) ≤ ⌊R⌋ + 1 - (-⌊R⌋) := by omega
  have hcast : (((⌊R⌋ + 1 - (-⌊R⌋)).toNat : ℕ) : ℝ) = ((⌊R⌋ + 1 - (-⌊R⌋) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hcast]
  have hfloor : (⌊R⌋ : ℝ) ≤ R := Int.floor_le R
  push_cast; linarith

private theorem capped_mem_integer_box {k : ℤ} {R : ℝ} (hk : |(k : ℝ)| ≤ R) :
    k ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hk
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr h2⟩
  have hk2 : (-k : ℤ) ≤ ⌊R⌋ := Int.le_floor.mpr (by push_cast; linarith)
  omega

private theorem capped_abs_le_of_mem_box {k : ℤ} {R : ℝ} (_hR : 0 ≤ R)
    (hk : k ∈ Finset.Icc (-⌊R⌋) ⌊R⌋) : |(k : ℝ)| ≤ R := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  have hfl : (⌊R⌋ : ℝ) ≤ R := Int.floor_le R
  apply abs_le.mpr
  constructor
  · have : (-(⌊R⌋ : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  · have : (k : ℝ) ≤ (⌊R⌋ : ℝ) := by exact_mod_cast h2
    linarith

private theorem capped_card_biUnion_le_mul {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (bound : ℝ)
    (hbound : ∀ x ∈ s, ((f x).card : ℝ) ≤ bound) :
    ((s.biUnion f).card : ℝ) ≤ (s.card : ℝ) * bound := by
  have h1 : (s.biUnion f).card ≤ ∑ x ∈ s, (f x).card := Finset.card_biUnion_le
  have h2 : ((s.biUnion f).card : ℝ) ≤ ∑ x ∈ s, ((f x).card : ℝ) := by exact_mod_cast h1
  calc ((s.biUnion f).card : ℝ)
      ≤ ∑ x ∈ s, ((f x).card : ℝ) := h2
    _ ≤ ∑ _x ∈ s, bound := Finset.sum_le_sum hbound
    _ = (s.card : ℝ) * bound := by simp only [Finset.sum_const, nsmul_eq_mul]

private theorem capped_rootExpression_rewrite {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {c scale y : ℝ} (multiplier : Fin shape.groups → ℝ)
    (datum : LocalDatum shape) (hRet : datum.returnModulus = 1)
    (hLead : ∀ g, datum.leading g =
      scale * (multiplier g) ^ c * powerBinomial c shape.degree * y ^ (c - (shape.degree : ℝ)))
    (g : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ) (k l : ℤ) :
    localRootExpression grid datum g a height k l =
      (scale * powerBinomial c shape.degree *
        ((k : ℝ) * (multiplier g) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height +
         (l : ℝ) * (multiplier fixed.reference.1) ^ c / (grid.targetModulus : ℝ))) *
        y ^ (c - (shape.degree : ℝ)) := by
  unfold localRootExpression
  rw [hRet, Nat.cast_one, one_pow, one_mul, hLead g, hLead fixed.reference.1]
  ring

private theorem capped_rootAmplitude_W_bounds {c scale X Y : ℝ} {s : ℕ} {B Tstar : ℝ}
    (hcPos : 0 < c) (hscale : 0 < scale) (hX : 0 < X) (hY : 0 < Y)
    (hB : 0 < B) (hT : 0 < Tstar) (binCoeff : ℝ)
    {mGrp mRef : ℝ} (hmGrpPos : 0 < mGrp) (hmRefPos : 0 < mRef)
    (_hmGrpLo : 1 / 4 ≤ normalizedPowerMultiplier X Y mGrp)
    (hmGrpHi : normalizedPowerMultiplier X Y mGrp ≤ 4)
    (hmRefLo : 1 / 4 ≤ normalizedPowerMultiplier X Y mRef)
    (hmRefHi : normalizedPowerMultiplier X Y mRef ≤ 4)
    (k l : ℤ) (hl : 1 ≤ |(l : ℝ)|)
    (hDom : |(k : ℝ)| * (4 : ℝ) ^ c / B ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar)) :
    ((1 / 2 : ℝ) * scale * |binCoeff| * (1 / 4 : ℝ) ^ c) * |(l : ℝ)| * (X ^ c * Y ^ (-(s : ℝ))) / Tstar ≤
      |scale * binCoeff * ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar)| * Y ^ (c - (s : ℝ)) ∧
    |scale * binCoeff * ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar)| * Y ^ (c - (s : ℝ)) ≤
      ((3 / 2 : ℝ) * scale * |binCoeff| * (4 : ℝ) ^ c) * |(l : ℝ)| * (X ^ c * Y ^ (-(s : ℝ))) / Tstar := by
  let ellG := normalizedPowerMultiplier X Y mGrp
  let ellR := normalizedPowerMultiplier X Y mRef
  have hellGPos : 0 < ellG := normalizedPowerMultiplier_pos hX hY hmGrpPos
  have hellRPos : 0 < ellR := normalizedPowerMultiplier_pos hX hY hmRefPos
  have hYsplit : Y ^ (c - (s : ℝ)) = Y ^ c * Y ^ (-(s : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hY]
  have hm_eq (m : ℝ) (hm : 0 < m) :
      m ^ c * Y ^ (c - (s : ℝ)) = (normalizedPowerMultiplier X Y m) ^ c * (X ^ c * Y ^ (-(s : ℝ))) := by
    have hellPos : 0 < normalizedPowerMultiplier X Y m := normalizedPowerMultiplier_pos hX hY hm
    have hmul : normalizedPowerMultiplier X Y m * X = m * Y :=
      normalizedPowerMultiplier_mul_scale hX.ne'
    calc m ^ c * Y ^ (c - (s : ℝ))
        = (m ^ c * Y ^ c) * Y ^ (-(s : ℝ)) := by rw [hYsplit]; ring
      _ = (m * Y) ^ c * Y ^ (-(s : ℝ)) := by rw [← Real.mul_rpow hm.le hY.le]
      _ = (normalizedPowerMultiplier X Y m * X) ^ c * Y ^ (-(s : ℝ)) := by rw [hmul]
      _ = (normalizedPowerMultiplier X Y m) ^ c * (X ^ c * Y ^ (-(s : ℝ))) := by
          rw [Real.mul_rpow hellPos.le hX.le]; ring
  have hPull :
      |scale * binCoeff * ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar)| * Y ^ (c - (s : ℝ)) =
        scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
          |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| := by
    have hYnonneg : 0 ≤ Y ^ (c - (s : ℝ)) := (Real.rpow_pos_of_pos hY _).le
    have hXnonneg : 0 ≤ X ^ c * Y ^ (-(s : ℝ)) := by positivity
    calc |scale * binCoeff * ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar)| * Y ^ (c - (s : ℝ))
        = scale * |binCoeff| * |((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar) * Y ^ (c - (s : ℝ))| := by
          rw [abs_mul, abs_mul, abs_of_pos hscale, abs_mul, abs_of_nonneg hYnonneg]; ring
      _ = scale * |binCoeff| * |((k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar) * (X ^ c * Y ^ (-(s : ℝ)))| := by
          congr 2; dsimp only [ellG, ellR]
          calc ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar) * Y ^ (c - (s : ℝ))
              = (k : ℝ) * (mGrp ^ c * Y ^ (c - (s : ℝ))) / B +
                (l : ℝ) * (mRef ^ c * Y ^ (c - (s : ℝ))) / Tstar := by ring
            _ = (k : ℝ) * (normalizedPowerMultiplier X Y mGrp ^ c * (X ^ c * Y ^ (-(s : ℝ)))) / B +
                (l : ℝ) * (normalizedPowerMultiplier X Y mRef ^ c * (X ^ c * Y ^ (-(s : ℝ)))) / Tstar := by
                rw [hm_eq mGrp hmGrpPos, hm_eq mRef hmRefPos]
            _ = _ := by ring
      _ = scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
            |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| := by
          rw [abs_mul, abs_of_nonneg hXnonneg]; ring
  have hG_hi : ellG ^ c ≤ (4 : ℝ) ^ c := Real.rpow_le_rpow hellGPos.le hmGrpHi hcPos.le
  have hR_lo : (1 / 4 : ℝ) ^ c ≤ ellR ^ c := Real.rpow_le_rpow (by norm_num) hmRefLo hcPos.le
  have hR_hi : ellR ^ c ≤ (4 : ℝ) ^ c := Real.rpow_le_rpow hellRPos.le hmRefHi hcPos.le
  have hQuarterLeFour : (1 / 4 : ℝ) ^ c ≤ (4 : ℝ) ^ c := Real.rpow_le_rpow (by norm_num) (by norm_num) hcPos.le
  have hTerm1 : |(k : ℝ) * ellG ^ c / B| ≤ (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) := by
    rw [abs_div, abs_mul, abs_of_pos hB, abs_of_nonneg (Real.rpow_nonneg hellGPos.le _)]
    have h1 : |(k : ℝ)| * ellG ^ c / B ≤ |(k : ℝ)| * (4 : ℝ) ^ c / B :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG_hi (abs_nonneg _)) hB.le
    have h2 : (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) ≤ (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) := by
      have hp : 0 ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) := by positivity
      calc (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar)
          = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) * 1 := (mul_one _).symm
        _ ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) * |(l : ℝ)| := mul_le_mul_of_nonneg_left hl hp
        _ = (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) := by ring
    exact (h1.trans hDom).trans h2
  have hTerm2Lo : |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) ≤ |(l : ℝ) * ellR ^ c / Tstar| := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_of_nonneg (Real.rpow_nonneg hellRPos.le _)]
    rw [mul_div_assoc]; gcongr
  have hTerm2Hi : |(l : ℝ) * ellR ^ c / Tstar| ≤ |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar) := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_of_nonneg (Real.rpow_nonneg hellRPos.le _)]
    rw [mul_div_assoc]; gcongr
  have hSumLo : (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) ≤
      |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| := by
    have htri := abs_sub_abs_le_abs_sub ((l : ℝ) * ellR ^ c / Tstar) (-((k : ℝ) * ellG ^ c / B))
    simp only [sub_neg_eq_add, abs_neg] at htri
    rw [add_comm] at htri
    linarith [htri, hTerm1, hTerm2Lo]
  have hSumHi : |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| ≤
      (3 / 2 : ℝ) * |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar) := by
    have htri := abs_add_le ((k : ℝ) * ellG ^ c / B) ((l : ℝ) * ellR ^ c / Tstar)
    have h1 : (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) ≤
        (1 / 2 : ℝ) * |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar) := by gcongr
    linarith [htri, hTerm1, h1, hTerm2Hi]
  have hCoeffPos : 0 ≤ scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) := by positivity
  rw [hPull]
  constructor
  · calc ((1 / 2 : ℝ) * scale * |binCoeff| * (1 / 4 : ℝ) ^ c) * |(l : ℝ)| *
          (X ^ c * Y ^ (-(s : ℝ))) / Tstar
        = scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
            ((1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSumLo hCoeffPos
  · calc _ ≤ scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
            ((3 / 2 : ℝ) * |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar)) :=
          mul_le_mul_of_nonneg_left hSumHi hCoeffPos
      _ = ((3 / 2 : ℝ) * scale * |binCoeff| * (4 : ℝ) ^ c) * |(l : ℝ)| *
            (X ^ c * Y ^ (-(s : ℝ))) / Tstar := by ring

private theorem nonintegral_sub_nat_cast {alpha : ℝ}
    (halpha : alpha ∉ Set.range (Int.cast : ℤ → ℝ)) (n : ℕ) :
    alpha - (n : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  exact halpha ⟨z + (n : ℤ), by push_cast; linarith⟩

private theorem capped_powerRootBadCenters_card_le {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {c scale X Y V radius maxK maxL : ℝ} {maxHeight : ℕ}
    (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hcPos : 0 < c) (hscale : 0 < scale)
    (hXpos : 0 < X) (hYpos : 0 < Y) (hVeq : X ^ c * Y ^ (-(shape.degree : ℝ)) = V)
    (hr0 : 0 ≤ radius) (hr1 : radius ≤ 1)
    (hmaxK : 0 ≤ maxK) (hmaxL : 1 ≤ maxL)
    (hQaPos : ∀ a, 0 < (localBaseRadix fixed epsilon N a : ℝ))
    (hTpos : 0 < (grid.targetModulus : ℝ))
    (hUpperLe : ∀ a : Fin shape.baseCount, localUpperHeight fixed epsilon N a ≤ maxHeight)
    (hDom : ∀ a height (k : ℤ), grid.lowerHeight a < height → height ≤ maxHeight →
      |(k : ℝ)| ≤ maxK →
      |(k : ℝ)| * (4 : ℝ) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height ≤
        (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / (grid.targetModulus : ℝ)))
    (multiplier : Fin shape.groups → ℝ)
    (hm : ∀ g, 0 < multiplier g ∧
      1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
      normalizedPowerMultiplier X Y (multiplier g) ≤ 4)
    (datum : ℤ → LocalDatum shape) (sample : Finset ℤ)
    (hSample : ∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y)
    (hRet : ∀ n ∈ sample, (datum n).returnModulus = 1)
    (hLead : ∀ n ∈ sample, ∀ g, (datum n).leading g =
      scale * (multiplier g) ^ c * powerBinomial c shape.degree *
        (n : ℝ) ^ (c - (shape.degree : ℝ)))
    (hBadMem : ∀ n ∈ powerRootBadCenters grid datum sample,
      ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ),
        grid.lowerHeight a < height ∧ height ≤ localUpperHeight fixed epsilon N a ∧
        ∃ k l : ℤ, |(k : ℝ)| ≤ maxK ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ maxL ∧
          circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius) :
    ((powerRootBadCenters grid datum sample).card : ℝ) ≤
      (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
        (2 * maxK + 1) * (2 * maxL + 1) * Y *
        ((4 * powerDerivativeUpper (c - (shape.degree : ℝ)) 1 /
            powerDerivativeLower (c - (shape.degree : ℝ)) 1) * radius +
         (2 * powerDerivativeUpper (c - (shape.degree : ℝ)) 1) *
            (((3 / 2 : ℝ) * scale * |powerBinomial c shape.degree| * (4 : ℝ) ^ c) *
              maxL * V / ((grid.targetModulus : ℝ) * Y)) +
         (6 / powerDerivativeLower (c - (shape.degree : ℝ)) 1) *
            (radius * (grid.targetModulus : ℝ) /
              (((1 / 2 : ℝ) * scale * |powerBinomial c shape.degree| * (1 / 4 : ℝ) ^ c) * V)) +
         3 / Y) := by
  let alpha : ℝ := c - (shape.degree : ℝ)
  have hAlphaNonint : alpha ∉ Set.range (Int.cast : ℤ → ℝ) := nonintegral_sub_nat_cast hcNonint _
  let cLo : ℝ := powerDerivativeLower alpha 1
  let cHi : ℝ := powerDerivativeUpper alpha 1
  let bin : ℝ := |powerBinomial c shape.degree|
  have hBinPos : 0 < bin := abs_pos.mpr (powerBinomial_ne_zero hcNonint shape.degree)
  let c1 : ℝ := (1 / 2 : ℝ) * scale * bin * (1 / 4 : ℝ) ^ c
  let c2 : ℝ := (3 / 2 : ℝ) * scale * bin * (4 : ℝ) ^ c
  have hc1Pos : 0 < c1 := by positivity
  let singleBound : ℝ := Y * ((4 * cHi / cLo) * radius +
    (2 * cHi) * (c2 * maxL * V / ((grid.targetModulus : ℝ) * Y)) +
    (6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y)
  let boxK : Finset ℤ := Finset.Icc (-⌊maxK⌋) ⌊maxK⌋
  let boxL : Finset ℤ := (Finset.Icc (-⌊maxL⌋) ⌊maxL⌋).filter (fun l : ℤ => 1 ≤ |(l : ℝ)|)
  let cover : Finset ℤ :=
    (Finset.univ : Finset (Fin shape.groups)).biUnion (fun g =>
      (Finset.univ : Finset (Fin shape.baseCount)).biUnion (fun a =>
        (Finset.Ioc (grid.lowerHeight a) maxHeight).biUnion (fun height =>
          boxK.biUnion (fun k =>
            boxL.biUnion (fun l =>
              sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius))))))
  have hSub : powerRootBadCenters grid datum sample ⊆ cover := by
    intro n hn
    obtain ⟨g, a, height, hlo, hhi, k, l, hk, hl1, hlmax, hcirc⟩ := hBadMem n hn
    have hnsamp : n ∈ sample := (Finset.mem_filter.mp hn).1
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨height, Finset.mem_Ioc.mpr ⟨hlo, hhi.trans (hUpperLe a)⟩,
        Finset.mem_biUnion.mpr ⟨k, capped_mem_integer_box hk,
          Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨capped_mem_integer_box hlmax, hl1⟩,
            Finset.mem_filter.mpr ⟨hnsamp, hcirc⟩⟩⟩⟩⟩⟩
  have hVpos : 0 < V := by rw [← hVeq]; positivity
  have hcLoPos : 0 < cLo := powerDerivativeLower_pos hAlphaNonint 1
  have hcHiNonneg : 0 ≤ cHi := powerDerivativeUpper_nonneg alpha 1
  have hNonnegSingle : 0 ≤ singleBound := by dsimp only [singleBound]; positivity
  have hSliceBound : ∀ g a height, grid.lowerHeight a < height → height ≤ maxHeight →
      ∀ k ∈ boxK, ∀ l ∈ boxL,
      ((sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius)).card : ℝ) ≤
        singleBound := by
    intro g a height hlo hhi k hk l hl
    have hkAbs : |(k : ℝ)| ≤ maxK := capped_abs_le_of_mem_box hmaxK hk
    obtain ⟨hlBox, hl1⟩ := Finset.mem_filter.mp hl
    have hlAbs : |(l : ℝ)| ≤ maxL := capped_abs_le_of_mem_box (by linarith) hlBox
    have hBpos : 0 < (localBaseRadix fixed epsilon N a : ℝ) ^ height := pow_pos (hQaPos a) height
    let amp : ℝ := scale * powerBinomial c shape.degree *
      ((k : ℝ) * (multiplier g) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height +
       (l : ℝ) * (multiplier fixed.reference.1) ^ c / (grid.targetModulus : ℝ))
    have hWbounds := capped_rootAmplitude_W_bounds (s := shape.degree) hcPos hscale hXpos hYpos hBpos hTpos
      (powerBinomial c shape.degree) (hm g).1 (hm fixed.reference.1).1
      (hm g).2.1 (hm g).2.2 (hm fixed.reference.1).2.1 (hm fixed.reference.1).2.2
      k l hl1 (hDom a height k hlo hhi hkAbs)
    rw [hVeq] at hWbounds
    let W : ℝ := |amp| * Y ^ alpha
    have hW_lo : c1 * V / (grid.targetModulus : ℝ) ≤ W := by
      have h2 : c1 * V / (grid.targetModulus : ℝ) ≤ c1 * |(l : ℝ)| * V / (grid.targetModulus : ℝ) := by
        have hp : 0 ≤ c1 * V / (grid.targetModulus : ℝ) := by positivity
        calc c1 * V / (grid.targetModulus : ℝ)
            = (c1 * V / (grid.targetModulus : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (c1 * V / (grid.targetModulus : ℝ)) * |(l : ℝ)| := mul_le_mul_of_nonneg_left hl1 hp
          _ = c1 * |(l : ℝ)| * V / (grid.targetModulus : ℝ) := by ring
      exact h2.trans hWbounds.1
    have hW_hi : W ≤ c2 * maxL * V / (grid.targetModulus : ℝ) :=
      hWbounds.2.trans (by gcongr)
    have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hW_lo
    have hAmpPos : 0 < |amp| := by
      by_contra hle
      have hzero : |amp| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      simp only [W, hzero, zero_mul] at hWpos
      exact lt_irrefl 0 hWpos
    have hSingle := single_power_near_integer_count hAlphaNonint (abs_pos.mp hAmpPos) hYpos hr0 hr1
      sample hSample
    have hFilterEq :
        sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius) =
          sample.filter (fun n : ℤ => circleNorm (amp * (n : ℝ) ^ alpha) ≤ radius) := by
      ext n; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hnS, hcn⟩
        exact ⟨hnS, by rwa [← capped_rootExpression_rewrite grid multiplier (datum n) (hRet n hnS) (hLead n hnS) g a height k l]⟩
      · rintro ⟨hnS, hcn⟩
        exact ⟨hnS, by rwa [capped_rootExpression_rewrite grid multiplier (datum n) (hRet n hnS) (hLead n hnS) g a height k l]⟩
    rw [hFilterEq]
    have hTerm2 : W / Y ≤ c2 * maxL * V / ((grid.targetModulus : ℝ) * Y) :=
      (div_le_div_of_nonneg_right hW_hi hYpos.le).trans_eq (div_div _ _ _)
    have hTerm3 : radius / W ≤ radius * (grid.targetModulus : ℝ) / (c1 * V) :=
      (div_le_div_of_nonneg_left hr0 (by positivity) hW_lo).trans_eq (div_div_eq_mul_div _ _ _)
    refine hSingle.trans ?_
    dsimp only [singleBound]
    exact mul_le_mul_of_nonneg_left (by gcongr) hYpos.le
  have hCardL : (boxL.card : ℝ) ≤ 2 * maxL + 1 :=
    (show (boxL.card : ℝ) ≤ ((Finset.Icc (-⌊maxL⌋) ⌊maxL⌋).card : ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)).trans
      (capped_integer_box_card_le (by linarith))
  have hCardK : (boxK.card : ℝ) ≤ 2 * maxK + 1 := capped_integer_box_card_le hmaxK
  have hUnion : (cover.card : ℝ) ≤
      (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
        (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
    have hG : ∀ g ∈ (Finset.univ : Finset (Fin shape.groups)),
        (((Finset.univ : Finset (Fin shape.baseCount)).biUnion (fun a =>
          (Finset.Ioc (grid.lowerHeight a) maxHeight).biUnion (fun height =>
            boxK.biUnion (fun k =>
              boxL.biUnion (fun l =>
                sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius)))))).card : ℝ) ≤
          (shape.baseCount : ℝ) * (maxHeight : ℝ) * (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
      intro g _
      have hA : ∀ a ∈ (Finset.univ : Finset (Fin shape.baseCount)),
          (((Finset.Ioc (grid.lowerHeight a) maxHeight).biUnion (fun height =>
            boxK.biUnion (fun k =>
              boxL.biUnion (fun l =>
                sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius))))).card : ℝ) ≤
            (maxHeight : ℝ) * (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
        intro a _
        have hH : ∀ height ∈ Finset.Ioc (grid.lowerHeight a) maxHeight,
            ((boxK.biUnion (fun k =>
              boxL.biUnion (fun l =>
                sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius)))).card : ℝ) ≤
              (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
          intro height hheight
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hheight
          have hK : ∀ k ∈ boxK,
              ((boxL.biUnion (fun l =>
                sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius))).card : ℝ) ≤
                (2 * maxL + 1) * singleBound := fun k hk =>
            (capped_card_biUnion_le_mul boxL _ singleBound (fun l hl => hSliceBound g a height hlo hhi k hk l hl)).trans
              (mul_le_mul_of_nonneg_right hCardL hNonnegSingle)
          exact ((capped_card_biUnion_le_mul boxK _ _ hK).trans
            (mul_le_mul_of_nonneg_right hCardK (by positivity))).trans_eq (by ring)
        have hCardH : ((Finset.Ioc (grid.lowerHeight a) maxHeight).card : ℝ) ≤ maxHeight := by
          rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le maxHeight (grid.lowerHeight a)
        exact ((capped_card_biUnion_le_mul _ _ _ hH).trans
          (mul_le_mul_of_nonneg_right hCardH (by positivity))).trans_eq (by ring)
      exact (capped_card_biUnion_le_mul _ _ _ hA).trans_eq
        (by simp only [Finset.card_univ, Fintype.card_fin]; ring)
    exact (capped_card_biUnion_le_mul _ _ _ hG).trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fin]; ring)
  have hCardSub : ((powerRootBadCenters grid datum sample).card : ℝ) ≤ (cover.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSub
  exact (hCardSub.trans hUnion).trans_eq (by dsimp only [singleBound, c1, c2, cLo, cHi, bin, alpha]; ring)

/-- Paper: `b:sp-root`. Generalized degree-1 root-test bad-center count
allowing a fixed lower height scale `hmin > 0` below `10` (used for the
capped affine `LocalFixed` in power inputs). -/
theorem eventually_powerRootTests_bad_count_one_general {shape : LocalShape} (fixed : LocalFixed shape)
    (hdegree : shape.degree = 1) {c scale v zeta epsilon targetExp hmin : ℝ}
    (hc : 1 < c) (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (hscale : 0 < scale) (hv : 0 < v) (hzeta : 0 < zeta) (hzetaV : zeta ≤ v / 100)
    (heps : 0 < epsilon) (hepsCap : epsilon ≤ 1 / 1000000)
    (htargPos : 0 < targetExp)
    (htargMargin : zeta * targetExp ≤ (c - 1) / 2)
    (hHeightScale : ∀ a, hmin ≤ fixed.heightScale a)
    (hepsDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon ≤ hmin / 2)
    (hdomExp : 30 * epsilon + targetExp < hmin / 2) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho : ℝ) (grid : LocalGrid fixed epsilon (Y ^ zeta))
      (multiplier : Fin shape.groups → ℝ) (datum : ℤ → LocalDatum shape) (sample : Finset ℤ),
      X = Y ^ rho → 1 ≤ rho → c * rho - 1 ≤ 1 - v →
      (grid.targetModulus : ℝ) ≤ (Y ^ zeta) ^ targetExp →
      (∀ g, 0 < multiplier g ∧
        1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
        normalizedPowerMultiplier X Y (multiplier g) ≤ 4) →
      (∀ n ∈ sample, (datum n).returnModulus = 1) →
      (∀ n ∈ sample, ∀ g, (datum n).leading g =
        scale * (multiplier g) ^ c * powerBinomial c shape.degree *
          (n : ℝ) ^ (c - (shape.degree : ℝ))) →
      (∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
      ((powerRootBadCenters grid datum sample).card : ℝ) ≤
        Y * (localRadix fixed epsilon (Y ^ zeta) : ℝ) ^ (-(30 : ℝ)) := by
  by_cases hvRange : v < 1
  · have hzetaCap : zeta < 1 / 100 := by linarith
    have hcPos : 0 < c := zero_lt_one.trans hc
    let alpha : ℝ := c - (shape.degree : ℝ)
    have hAlphaNonint : alpha ∉ Set.range (Int.cast : ℤ → ℝ) := nonintegral_sub_nat_cast hcNonint _
    let cLo : ℝ := powerDerivativeLower alpha 1
    let cHi : ℝ := powerDerivativeUpper alpha 1
    let bin : ℝ := |powerBinomial c shape.degree|
    let c1 : ℝ := (1 / 2 : ℝ) * scale * bin * (1 / 4 : ℝ) ^ c
    let c2 : ℝ := (3 / 2 : ℝ) * scale * bin * (4 : ℝ) ^ c
    let maxHeight : ℕ := ⌈2 * fixed.windowLength / epsilon⌉₊
    let cGrid : ℝ := 9 * (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ)
    have hEvRadix := (tendsto_rpow_atTop hzeta).eventually (capped_eventually_radix_scales fixed heps)
    have hDomEv : ∀ᶠ Y : ℝ in atTop,
        (2 : ℝ) * (16 : ℝ) ^ c * (Y ^ zeta) ^ (30 * epsilon + targetExp) ≤ (Y ^ zeta) ^ (hmin / 2) :=
      (tendsto_rpow_atTop hzeta).eventually (eventually_const_mul_rpow_le _ hdomExp)
    let k1 : ℝ := cGrid * (4 * cHi / cLo)
    let k2 : ℝ := cGrid * (2 * cHi * c2)
    let k3 : ℝ := cGrid * (6 / (cLo * c1))
    let k4 : ℝ := cGrid * 3
    let refBase : ℝ := (shape.base fixed.reference.2.fst : ℝ)
    have hQlarge : ∀ᶠ Y : ℝ in atTop,
        4 * max k1 k3 ≤ (localRadix fixed epsilon (Y ^ zeta) : ℝ) := by
      have hN := eventually_const_mul_rpow_le (4 * refBase * max k1 k3)
        (by linarith : (0 : ℝ) < epsilon / 2)
      filter_upwards [(tendsto_rpow_atTop hzeta).eventually hN, hEvRadix] with Y hN hRad
      have hRefPos : 0 < refBase := by
        dsimp only [refBase]
        exact_mod_cast (by have := shape.base_ge_two fixed.reference.2.fst; omega :
          0 < shape.base fixed.reference.2.fst)
      have hN' : 4 * max k1 k3 * refBase ≤ (Y ^ zeta) ^ (epsilon / 2) := by
        have h0 : 4 * refBase * max k1 k3 ≤ (Y ^ zeta) ^ (epsilon / 2) := by
          simpa only [Real.rpow_zero, mul_one] using hN
        rw [show 4 * max k1 k3 * refBase = 4 * refBase * max k1 k3 by ring]
        exact h0
      exact ((le_div_iff₀ hRefPos).mpr hN').trans hRad.2.2.2.1
    have hk2 : ∀ᶠ Y : ℝ in atTop,
        k2 * Y ^ (90 * epsilon * zeta - v) ≤ (1 / 4 : ℝ) * Y ^ (-(30 * epsilon * zeta)) := by
      have hexp : 90 * epsilon * zeta - v < -(30 * epsilon * zeta) := by nlinarith
      filter_upwards [eventually_const_mul_rpow_le (4 * k2) hexp] with Y hY
      linarith
    have hk4 : ∀ᶠ Y : ℝ in atTop,
        k4 * Y ^ (60 * epsilon * zeta - 1) ≤ (1 / 4 : ℝ) * Y ^ (-(30 * epsilon * zeta)) := by
      have hexp : 60 * epsilon * zeta - 1 < -(30 * epsilon * zeta) := by nlinarith
      filter_upwards [eventually_const_mul_rpow_le (4 * k4) hexp] with Y hY
      linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ), hEvRadix, hDomEv, hQlarge, hk2, hk4] with
      Y hY1 hRad hDomY hQbig hT2 hT4
    intro X rho grid multiplier datum sample hX hRho hExpHi hTarget hm hRet hLead hSample
    have hYpos : 0 < Y := zero_lt_one.trans hY1
    have hXpos : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos hYpos rho
    let N : ℝ := Y ^ zeta
    obtain ⟨hN1, hQge2, hQle, _, hBases⟩ := hRad
    have hNpos : 0 < N := zero_lt_one.trans hN1
    let Q : ℝ := (localRadix fixed epsilon N : ℝ)
    have hQge2Real : (2 : ℝ) ≤ Q := by dsimp only [Q, N]; exact_mod_cast hQge2
    have hQge1 : 1 ≤ Q := by linarith
    have hQpos : 0 < Q := zero_lt_one.trans_le hQge1
    let maxK : ℝ := Q ^ (30 : ℕ)
    have hMaxK_ge1 : 1 ≤ maxK := one_le_pow₀ hQge1
    have hMaxK_leN : maxK ≤ N ^ (30 * epsilon) := by
      dsimp only [maxK]
      calc Q ^ (30 : ℕ) ≤ (N ^ epsilon) ^ (30 : ℕ) := pow_le_pow_left₀ hQpos.le hQle 30
        _ = N ^ (30 * epsilon) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]; norm_num
    let radius : ℝ := (Q ^ (100 : ℕ))⁻¹
    have hRadiusEq : radius = Q ^ (-(100 : ℝ)) := by
      dsimp only [radius]
      rw [Real.rpow_neg hQpos.le, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hRadius0 : 0 ≤ radius := by dsimp only [radius]; positivity
    have hRadius1 : radius ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hQge1)
    have hTge1 : (1 : ℝ) ≤ (grid.targetModulus : ℝ) := by
      exact_mod_cast (show 1 ≤ grid.targetModulus by rw [LocalGrid.targetModulus]; exact one_le_pow₀ (by omega))
    have hTpos : 0 < (grid.targetModulus : ℝ) := zero_lt_one.trans_le hTge1
    have hVeq : X ^ c * Y ^ (-(shape.degree : ℝ)) = Y ^ (c * rho - (shape.degree : ℝ)) := by
      rw [hX, ← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]; congr 2; ring
    have hQaPosAll : ∀ a, 0 < (localBaseRadix fixed epsilon N a : ℝ) := fun a => by
      have hQa2 := (hBases a).1; dsimp only [N] at hQa2 ⊢
      exact_mod_cast (by omega : 0 < localBaseRadix fixed epsilon (Y ^ zeta) a)
    have hDomCond : ∀ a height (k : ℤ), grid.lowerHeight a < height → height ≤ maxHeight →
        |(k : ℝ)| ≤ maxK →
        |(k : ℝ)| * (4 : ℝ) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height ≤
          (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / (grid.targetModulus : ℝ)) := by
      intro a height k hlo _ hk
      obtain ⟨hQaGe2, _, hQaLe, _⟩ := hBases a
      have hBge : N ^ (hmin / 2) ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ height :=
        capped_baseRadix_pow_height_lower grid a height hN1 hQaGe2 hQaLe (hHeightScale a) hepsDeg hlo
      have hQaPos : (0 : ℝ) < (localBaseRadix fixed epsilon N a : ℝ) ^ height := pow_pos (hQaPosAll a) height
      have hProd : 2 * |(k : ℝ)| * (16 : ℝ) ^ c * (grid.targetModulus : ℝ) ≤
          (localBaseRadix fixed epsilon N a : ℝ) ^ height := by
        calc 2 * |(k : ℝ)| * (16 : ℝ) ^ c * (grid.targetModulus : ℝ)
            ≤ 2 * N ^ (30 * epsilon) * (16 : ℝ) ^ c * N ^ targetExp := by
              gcongr; exact hk.trans hMaxK_leN
          _ = 2 * (16 : ℝ) ^ c * (N ^ (30 * epsilon) * N ^ targetExp) := by ring
          _ = 2 * (16 : ℝ) ^ c * N ^ (30 * epsilon + targetExp) := by rw [← Real.rpow_add hNpos]
          _ ≤ N ^ (hmin / 2) := hDomY
          _ ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ height := hBge
      exact capped_domination_of_prod_le hQaPos hTpos hProd
    have hBadMem : ∀ n ∈ powerRootBadCenters grid datum sample,
        ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ),
          grid.lowerHeight a < height ∧ height ≤ localUpperHeight fixed epsilon N a ∧
          ∃ k l : ℤ, |(k : ℝ)| ≤ maxK ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ maxK ∧
            circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius := by
      intro n hn
      obtain ⟨hnS, hNot⟩ := Finset.mem_filter.mp hn
      simp only [LocalRootTests, ite_eq_left hdegree, hRet n hnS, true_and] at hNot
      push Not at hNot
      obtain ⟨g, a, height, hlo, hhi, k, l, hk, hl1, hlmax, hlt⟩ := hNot
      exact ⟨g, a, height, hlo, hhi, k, l, hk, hl1, hlmax, hlt.le⟩
    have hRaw := capped_powerRootBadCenters_card_le grid hcNonint hcPos hscale hXpos hYpos hVeq
      hRadius0 hRadius1 (by linarith) hMaxK_ge1 hQaPosAll hTpos (fun a => (hBases a).2.2.2)
      hDomCond multiplier hm datum sample hSample hRet hLead hBadMem
    have hBoxProd : (2 * maxK + 1) * (2 * maxK + 1) ≤ 9 * Q ^ (60 : ℝ) := by
      have h3 : 2 * maxK + 1 ≤ 3 * maxK := by linarith
      calc (2 * maxK + 1) * (2 * maxK + 1) ≤ (3 * maxK) * (3 * maxK) := by gcongr
        _ = 9 * ((Q ^ (30 : ℝ)) * (Q ^ (30 : ℝ))) := by
            dsimp only [maxK]; rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = 9 * Q ^ (60 : ℝ) := by rw [← Real.rpow_add hQpos]; norm_num
    have hQpowLower : Y ^ (-(30 * epsilon * zeta)) ≤ Q ^ (-(30 : ℝ)) := by
      have hQleY : Q ≤ Y ^ (epsilon * zeta) :=
        hQle.trans_eq (by rw [← Real.rpow_mul hYpos.le]; ring_nf)
      have h1 := Real.rpow_le_rpow_of_nonpos hQpos hQleY (by norm_num : (-(30 : ℝ)) ≤ 0)
      have h2 : Y ^ (-(30 * epsilon * zeta)) = (Y ^ (epsilon * zeta)) ^ (-(30 : ℝ)) := by
        rw [← Real.rpow_mul hYpos.le]; congr 1; ring
      linarith
    have hQneg40 : ∀ {K : ℝ}, 0 ≤ K → 4 * K ≤ Q →
        K * Q ^ (-(40 : ℝ)) ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      intro K _ hKQ
      have h1 : Q ≤ Q ^ (10 : ℝ) := by
        calc Q = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
          _ ≤ Q ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQge1 (by norm_num)
      calc K * Q ^ (-(40 : ℝ)) ≤ ((1 / 4 : ℝ) * Q ^ (10 : ℝ)) * Q ^ (-(40 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hQpos.le _)
        _ = (1 / 4 : ℝ) * (Q ^ (10 : ℝ) * Q ^ (-(40 : ℝ))) := by ring
        _ = (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by rw [← Real.rpow_add hQpos]; norm_num
    have hcGridPos : 0 ≤ cGrid := by dsimp only [cGrid]; positivity
    have hcLoPos : 0 < cLo := powerDerivativeLower_pos hAlphaNonint 1
    have hcHiNonneg : 0 ≤ cHi := powerDerivativeUpper_nonneg alpha 1
    have hBinPos : 0 < bin := abs_pos.mpr (powerBinomial_ne_zero hcNonint shape.degree)
    have hc1Pos : 0 < c1 := by positivity
    let V : ℝ := Y ^ (c * rho - (shape.degree : ℝ))
    have hVpos : 0 < V := by dsimp only [V]; exact Real.rpow_pos_of_pos hYpos _
    have hTdivV : (grid.targetModulus : ℝ) / V ≤ 1 := by
      have hExpGe : zeta * targetExp ≤ c * rho - (shape.degree : ℝ) := by
        rw [hdegree]; push_cast; nlinarith [htargMargin]
      have hVgeT : (grid.targetModulus : ℝ) ≤ V :=
        (hTarget.trans_eq (by rw [← Real.rpow_mul hYpos.le])).trans
          (Real.rpow_le_rpow_of_exponent_le hY1.le hExpGe)
      exact (div_le_one hVpos).mpr hVgeT
    have hVle : V ≤ Y ^ (1 - v) :=
      Real.rpow_le_rpow_of_exponent_le hY1.le (by rw [hdegree]; push_cast; exact hExpHi)
    have hk1Nonneg : 0 ≤ k1 := by dsimp only [k1]; positivity
    have hk3Nonneg : 0 ≤ k3 := by dsimp only [k3]; positivity
    have hTerm1 : cGrid * Q ^ (60 : ℝ) * ((4 * cHi / cLo) * radius) ≤
        (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      rw [hRadiusEq]
      calc cGrid * Q ^ (60 : ℝ) * ((4 * cHi / cLo) * Q ^ (-(100 : ℝ)))
          = k1 * (Q ^ (60 : ℝ) * Q ^ (-(100 : ℝ))) := by dsimp only [k1]; ring
        _ = k1 * Q ^ (-(40 : ℝ)) := by rw [← Real.rpow_add hQpos]; norm_num
        _ ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := hQneg40 hk1Nonneg (by linarith [le_max_left k1 k3])
    have hTerm2 : cGrid * Q ^ (60 : ℝ) *
        ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y))) ≤
        (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      have hQ90 : Q ^ (60 : ℝ) * maxK ≤ Y ^ (90 * epsilon * zeta) := by
        have hQ90eq : Q ^ (60 : ℝ) * maxK = Q ^ (90 : ℝ) := by
          dsimp only [maxK]; rw [← Real.rpow_natCast Q 30, ← Real.rpow_add hQpos]; norm_num
        rw [hQ90eq]
        have hQleY : Q ≤ Y ^ (epsilon * zeta) :=
          hQle.trans_eq (by rw [← Real.rpow_mul hYpos.le]; ring_nf)
        exact (Real.rpow_le_rpow hQpos.le hQleY (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul hYpos.le]; congr 1; ring)
      have hVdivY : V / ((grid.targetModulus : ℝ) * Y) ≤ Y ^ (-v) := by
        calc V / ((grid.targetModulus : ℝ) * Y) ≤ Y ^ (1 - v) / (1 * Y) := by gcongr
          _ = Y ^ (1 - v) / Y := by ring
          _ = Y ^ (-v) := by
              rw [sub_eq_add_neg, Real.rpow_add hYpos, Real.rpow_one, mul_comm, mul_div_cancel_right₀ _ hYpos.ne']
      calc cGrid * Q ^ (60 : ℝ) * ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)))
          = k2 * ((Q ^ (60 : ℝ) * maxK) * (V / ((grid.targetModulus : ℝ) * Y))) := by dsimp only [k2]; ring
        _ ≤ k2 * (Y ^ (90 * epsilon * zeta) * Y ^ (-v)) := by
            have hk2Nonneg : 0 ≤ k2 := by dsimp only [k2]; positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul hQ90 hVdivY (by positivity) (by positivity)) hk2Nonneg
        _ = k2 * Y ^ (90 * epsilon * zeta - v) := by rw [← Real.rpow_add hYpos, sub_eq_add_neg]
        _ ≤ (1 / 4 : ℝ) * Y ^ (-(30 * epsilon * zeta)) := hT2
        _ ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := mul_le_mul_of_nonneg_left hQpowLower (by norm_num)
    have hTerm3 : cGrid * Q ^ (60 : ℝ) *
        ((6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V))) ≤
        (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      rw [hRadiusEq]
      calc cGrid * Q ^ (60 : ℝ) *
            ((6 / cLo) * (Q ^ (-(100 : ℝ)) * (grid.targetModulus : ℝ) / (c1 * V)))
          = k3 * (Q ^ (60 : ℝ) * Q ^ (-(100 : ℝ))) * ((grid.targetModulus : ℝ) / V) := by dsimp only [k3]; ring
        _ ≤ k3 * (Q ^ (60 : ℝ) * Q ^ (-(100 : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left hTdivV (by positivity)
        _ = k3 * Q ^ (-(40 : ℝ)) := by rw [mul_one, ← Real.rpow_add hQpos]; norm_num
        _ ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := hQneg40 hk3Nonneg (by linarith [le_max_right k1 k3])
    have hTerm4 : cGrid * Q ^ (60 : ℝ) * (3 / Y) ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      have hQ60 : Q ^ (60 : ℝ) ≤ Y ^ (60 * epsilon * zeta) := by
        have hQleY : Q ≤ Y ^ (epsilon * zeta) :=
          hQle.trans_eq (by rw [← Real.rpow_mul hYpos.le]; ring_nf)
        exact (Real.rpow_le_rpow hQpos.le hQleY (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul hYpos.le]; congr 1; ring)
      calc cGrid * Q ^ (60 : ℝ) * (3 / Y)
          = k4 * (Q ^ (60 : ℝ) / Y) := by dsimp only [k4]; ring
        _ ≤ k4 * (Y ^ (60 * epsilon * zeta) / Y) := by
            have hk4Nonneg : 0 ≤ k4 := by dsimp only [k4]; positivity
            gcongr
        _ = k4 * Y ^ (60 * epsilon * zeta - 1) := by
            rw [sub_eq_add_neg, Real.rpow_add hYpos, Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ (1 / 4 : ℝ) * Y ^ (-(30 * epsilon * zeta)) := hT4
        _ ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := mul_le_mul_of_nonneg_left hQpowLower (by norm_num)
    have hInnerNonneg : 0 ≤ (4 * cHi / cLo) * radius +
        (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
        (6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y := by positivity
    calc ((powerRootBadCenters grid datum sample).card : ℝ)
        ≤ (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
            ((2 * maxK + 1) * (2 * maxK + 1)) * Y *
            ((4 * cHi / cLo) * radius +
             (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
             (6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y) := by
          convert hRaw using 1; ring
      _ ≤ (cGrid * Q ^ (60 : ℝ)) * Y *
            ((4 * cHi / cLo) * radius +
             (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
             (6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y) := by
          have hPref : (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
              ((2 * maxK + 1) * (2 * maxK + 1)) ≤ cGrid * Q ^ (60 : ℝ) := by
            calc (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
                  ((2 * maxK + 1) * (2 * maxK + 1))
                ≤ (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) * (9 * Q ^ (60 : ℝ)) := by
                  gcongr
              _ = cGrid * Q ^ (60 : ℝ) := by dsimp only [cGrid]; ring
          gcongr
      _ = Y * (cGrid * Q ^ (60 : ℝ) * ((4 * cHi / cLo) * radius) +
            cGrid * Q ^ (60 : ℝ) * ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y))) +
            cGrid * Q ^ (60 : ℝ) * ((6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V))) +
            cGrid * Q ^ (60 : ℝ) * (3 / Y)) := by ring
      _ ≤ Y * ((1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) + (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) +
            (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) + (1 / 4 : ℝ) * Q ^ (-(30 : ℝ))) := by gcongr
      _ = Y * (localRadix fixed epsilon (Y ^ zeta) : ℝ) ^ (-(30 : ℝ)) := by
          dsimp only [Q, N]; ring
  · filter_upwards with Y
    intro X rho grid multiplier datum sample _ hRho hExpHi _ _ _ _ _
    exfalso; nlinarith

/-- Paper: `b:sp-root`. Unified bad-root-center count for `powerLocalFixedCapped`
at its literal `localEpsilon fixed` in both degree regimes. -/
theorem eventually_powerRootTests_bad_count_capped {shape : LocalShape}
    (hbase : shape.baseCount = 1) (star : Fin shape.baseCount)
    (pos : Fin (shape.positionCount star)) (windowLen cap : ℝ)
    (hwin : 11 < windowLen) (hcap : 0 < cap) (hcapD : cap ≤ 1 / (1000000 * 120 : ℝ))
    {c scale v zeta targetExp : ℝ}
    (hc : 1 < c) (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (hscale : 0 < scale) (hv : 0 < v) (hzeta : 0 < zeta) (hzetaV : zeta ≤ v / 100)
    (htargPos : 0 < targetExp)
    (htargEq : targetExp = (120 : ℝ) * localEpsilon (powerLocalFixedCapped shape star pos windowLen cap hwin hcap))
    (htargMargin : zeta * targetExp ≤ (c - 1) / 2) :
    let fixed := powerLocalFixedCapped shape star pos windowLen cap hwin hcap
    let epsilon := localEpsilon fixed
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho : ℝ) (grid : LocalGrid fixed epsilon (Y ^ zeta))
      (multiplier : Fin shape.groups → ℝ) (datum : ℤ → LocalDatum shape) (sample : Finset ℤ),
      X = Y ^ rho → 1 ≤ rho → -(zeta / 1000) ≤ c * rho - (shape.degree : ℝ) → c * rho - (shape.degree : ℝ) ≤ 1 - v →
      (grid.targetModulus : ℝ) ≤ (Y ^ zeta) ^ targetExp →
      (∀ g, 0 < multiplier g ∧
        1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
        normalizedPowerMultiplier X Y (multiplier g) ≤ 4) →
      (∀ n ∈ sample, (datum n).returnModulus = 1) →
      (∀ n ∈ sample, ∀ g, (datum n).leading g =
        scale * (multiplier g) ^ c * powerBinomial c shape.degree *
          (n : ℝ) ^ (c - (shape.degree : ℝ))) →
      (∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
      ((powerRootBadCenters grid datum sample).card : ℝ) ≤
        Y * (if shape.degree = 1 then (localRadix fixed epsilon (Y ^ zeta) : ℝ) ^ (-(30 : ℝ))
             else (Y ^ zeta) ^ (-(1 / 4 : ℝ))) := by
  intro fixed epsilon
  have hepsPos : 0 < epsilon := localEpsilon_pos fixed
  have hepsLeCap : epsilon ≤ cap := powerLocalFixedCapped_localEpsilon_le shape star pos windowLen cap hwin hcap
  have hepsCap : epsilon ≤ 1 / 1000000 := hepsLeCap.trans (hcapD.trans (by norm_num))
  by_cases hdeg1 : shape.degree = 1
  · let hmin : ℝ := fixed.heightScale star
    have hhsConst : ∀ a, hmin ≤ fixed.heightScale a := fun a => by
      have ha : a = star := Fin.ext (by omega)
      rw [ha]
    have hb := localEpsilon_height_budget fixed star
    have hdeg1R : (shape.degree : ℝ) = 1 := by exact_mod_cast hdeg1
    have hEps1100 : 1100 * epsilon ≤ hmin := by
      have h1 : epsilon ≤ hmin / 1100 := by
        simpa only [hdeg1R, show (100 : ℝ) * (1 + 10) = 1100 by norm_num] using hb
      linarith
    have hepsDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon ≤ hmin / 2 := by
      rw [hdeg1]; norm_num; linarith [hEps1100]
    have hdomExp : 30 * epsilon + targetExp < hmin / 2 := by
      rw [htargEq]; linarith [hEps1100, hepsPos]
    filter_upwards [eventually_powerRootTests_bad_count_one_general fixed hdeg1 hc hcNonint
      hscale hv hzeta hzetaV hepsPos hepsCap htargPos htargMargin hhsConst hepsDeg hdomExp] with Y hY
    intro X rho grid multiplier datum sample hX hRho _ hExpHi hTarget hm hRet hLead hSample
    simpa only [ite_eq_left hdeg1] using
      hY X rho grid multiplier datum sample hX hRho (by rw [hdeg1R] at hExpHi; exact hExpHi)
        hTarget hm hRet hLead hSample
  · have hdeg2 : 2 ≤ shape.degree := by have := shape.degree_pos; omega
    have hb := localEpsilon_height_budget fixed star
    rw [powerLocalFixedCapped_heightScale_eq_ten_of_ge_two hdeg2 star pos windowLen cap hwin hcap star] at hb
    have hden : (0 : ℝ) < 100 * ((shape.degree : ℝ) + 10) := by positivity
    have hmul : 100 * ((shape.degree : ℝ) + 10) * epsilon ≤ 10 := by
      have := (le_div_iff₀ hden).mp hb
      linarith
    have hepsDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon ≤ 1 := by
      push_cast
      nlinarith [hepsPos, hmul]
    have htargTp : targetExp ≤ 1 / 1000000 := by
      rw [htargEq]; linarith [hepsLeCap, hcapD]
    have hHeight10 : ∀ a, 10 ≤ fixed.heightScale a := fun a =>
      (powerLocalFixedCapped_heightScale_eq_ten_of_ge_two hdeg2 star pos windowLen cap hwin hcap a).ge
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_powerRootTests_bad_count_ge_two fixed hdeg2 hc hcNonint hscale
        hv hzeta hzetaV hepsPos hepsDeg hHeight10] with Y hY1 hY
    intro X rho grid multiplier datum sample hX _ hExpLo hExpHi hTarget hm hRet hLead hSample
    have hTarget' : (grid.targetModulus : ℝ) ≤ (Y ^ zeta) ^ (1 / 1000000 : ℝ) :=
      hTarget.trans (Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hY1 hzeta.le) htargTp)
    have hQ := hY X rho grid multiplier datum sample hX hExpLo hExpHi hTarget' hm hRet hLead hSample
    simpa only [ite_eq_right hdeg1] using hQ

/-! ### Part 4: Nonintegral-power comparison piece identities and floor bounds -/

/-- Paper: `b:aut-comparison`, `window:substitution`. A nonintegral-power
Type-I `WindowConfiguration` datum reproduces `typeIComparisonPiece` as a literal
`automaticLocalProduct` at every local sample where the model floors agree with
the actual power floors and are nonnegative. -/
theorem powerTypeIComparisonPiece_eq_automaticLocalProduct_of_floor_eq
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q (.power scale c hscale hc hnonint) positions twistDegree)
    {X scalePower : ℝ} {first second : ℕ} {twist : Polynomial ℝ}
    (configuration : WindowConfiguration template X scalePower 1 first second twist)
    (machineEquiv : LocalLabel template.shape ≃ Fin s)
    (_hpos : ∀ label, template.position label.2.1 label.2.2 = position (machineEquiv label))
    (selected : Fin s) (index : Fin configuration.count)
    (x : Fin (localOuterLength configuration.scale))
    (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale))
    (hfloorEq : ∀ label : LocalLabel template.shape,
      Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) =
      Int.floor (scale * ((first : ℝ) *
        ((configuration.center index + (x.val : ℤ) +
          ((configuration.data.datum index).step : ℤ) * (t.val : ℤ) : ℤ) : ℝ) +
        (position (machineEquiv label) : ℝ)) ^ c))
    (hfloorNonneg : ∀ label : LocalLabel template.shape,
      0 ≤ Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)))) :
    typeIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output selected first twist
        (configuration.center index + (x.val : ℤ) +
          ((configuration.data.datum index).step : ℤ) * (t.val : ℤ)) =
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => machineEquiv label)
        (fun label => comparisonRowKindAt selected (machineEquiv label))
        (fun _ => 0)
        (configuration.data.datum index) x.val t.val := by
  have hgroups : template.shape.groups = 1 := configuration.groups_eq
  have hgroup0 (g : Fin template.shape.groups) : g.val = 0 := by omega
  let step : ℕ := (configuration.data.datum index).step
  let n : ℤ := configuration.center index + (x.val : ℤ) + (step : ℤ) * (t.val : ℤ)
  have hdef : ∀ j : Fin s,
      0 ≤ Int.floor (AdmissibleInput.eval (.power scale c hscale hc hnonint)
        ((first : ℝ) * (n : ℝ) + (position j : ℝ))) := by
    intro j
    let label := machineEquiv.symm j
    have hj := hfloorNonneg label
    rw [hfloorEq label, machineEquiv.apply_symm_apply] at hj
    exact hj
  have htwist :
      ((configuration.data.datum index).twist.eval ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) =
        twist.eval ((first : ℝ) * (n : ℝ)) := by
    rw [configuration.twist_eq index]
    have huniq : Finset.univ = ({⟨0, by omega⟩} : Finset (Fin template.shape.groups)) := by
      ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (hgroup0 g)
    rw [huniq, Finset.sum_singleton, configuration.multiplier_eq ⟨0, by omega⟩]
    dsimp only [n]; simp only [↓reduceIte]; push_cast; ring_nf
  dsimp only [typeIComparisonPiece, Automata.automaticLocalProduct, step]
  dsimp only [n, step, AdmissibleInput.eval] at hdef htwist
  simp only [AdmissibleInput.eval, eq_true hdef, ↓reduceIte, htwist]
  congr 1
  rw [Fintype.prod_equiv machineEquiv
    (fun label => conjugatePow 0 ((M (machineEquiv label)).tracked.lsdOutput hq
      ((frames (machineEquiv label)).comparisonOutputRow hq ⟨0, by omega⟩
        (uniformOutputMap output (machineEquiv label))
        (uniformOutputTest output (machineEquiv label))
        (comparisonRowKindAt selected (machineEquiv label)))
      (Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)))).toNat))
    (fun j => Automata.comparisonFactor
      (fun k => (M k).lsdOutput hq (output k)
        (Int.floor (scale * ((first : ℝ) * (n : ℝ) + (position j : ℝ)) ^ c)).toNat)
      (fun k => ((frames k).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S k => state)
        (Automata.lsdDigits hq
          (Int.floor (scale * ((first : ℝ) * (n : ℝ) + (position j : ℝ)) ^ c)).toNat)).expectation
          (output k))
      selected j)
    ?_]
  · exact Automata.comparisonTerm_eq_prod_factors _ _ selected
  · intro label
    dsimp only [conjugatePow]
    rw [hfloorEq label]
    exact tracked_comparisonOutputRow_eq_factor frames hq output selected (machineEquiv label) _

/-- Paper: `b:aut-comparison`, `window:substitution`. A nonintegral-power
Type-II `WindowConfiguration` datum reproduces `typeIIComparisonPiece` as a literal
`automaticLocalProduct` at every local sample where the model floors agree with
the actual power floors and are nonnegative. -/
theorem powerTypeIIComparisonPiece_eq_automaticLocalProduct_of_floor_eq
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q (.power scale c hscale hc hnonint) positions twistDegree)
    {X scalePower : ℝ} {first second : ℕ} {twist : Polynomial ℝ}
    (configuration : WindowConfiguration template X scalePower 2 first second twist)
    (machineEquiv : LocalLabel template.shape ≃ Fin 2 × Fin s)
    (hgroup : ∀ label, (machineEquiv label).1.val = label.1.val)
    (hpos : ∀ label, template.position label.2.1 label.2.2 = position (machineEquiv label).2)
    (sel₁ sel₂ : Fin s) (index : Fin configuration.count)
    (x : Fin (localOuterLength configuration.scale))
    (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale))
    (hfloorEq : ∀ label : LocalLabel template.shape,
      Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) =
      Int.floor (scale * (((if (machineEquiv label).1.val = 0 then first else second : ℕ) : ℝ) *
        ((configuration.center index + (x.val : ℤ) +
          ((configuration.data.datum index).step : ℤ) * (t.val : ℤ) : ℤ) : ℝ) +
        (position (machineEquiv label).2 : ℝ)) ^ c))
    (hfloorNonneg : ∀ label : LocalLabel template.shape,
      0 ≤ Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)))) :
    typeIIComparisonPiece frames hq (.power scale c hscale hc hnonint) position output sel₁ sel₂ first second
        twist (configuration.center index + (x.val : ℤ) +
          ((configuration.data.datum index).step : ℤ) * (t.val : ℤ)) =
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => (machineEquiv label).2)
        (fun label => if (machineEquiv label).1.val = 0
          then comparisonRowKindAt sel₁ (machineEquiv label).2
          else comparisonRowKindAt sel₂ (machineEquiv label).2)
        (fun label => label.1.val)
        (configuration.data.datum index) x.val t.val := by
  have hgroups : template.shape.groups = 2 := configuration.groups_eq
  let step : ℕ := (configuration.data.datum index).step
  let n : ℤ := configuration.center index + (x.val : ℤ) + (step : ℤ) * (t.val : ℤ)
  have hdef₁ : ∀ j : Fin s,
      0 ≤ Int.floor (AdmissibleInput.eval (.power scale c hscale hc hnonint)
        ((first : ℝ) * (n : ℝ) + (position j : ℝ))) := by
    intro j
    let label := machineEquiv.symm (0, j)
    have hj := hfloorNonneg label
    rw [hfloorEq label, machineEquiv.apply_symm_apply] at hj
    dsimp only [AdmissibleInput.eval] at hj ⊢
    simp only [Fin.val_zero, ↓reduceIte] at hj
    exact hj
  have hdef₂ : ∀ j : Fin s,
      0 ≤ Int.floor (AdmissibleInput.eval (.power scale c hscale hc hnonint)
        ((second : ℝ) * (n : ℝ) + (position j : ℝ))) := by
    intro j
    let label := machineEquiv.symm (1, j)
    have hj := hfloorNonneg label
    rw [hfloorEq label, machineEquiv.apply_symm_apply] at hj
    dsimp only [AdmissibleInput.eval] at hj ⊢
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hj
    exact hj
  have htwist :
      ((configuration.data.datum index).twist.eval ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) =
        twist.eval ((first : ℝ) * (n : ℝ)) - twist.eval ((second : ℝ) * (n : ℝ)) := by
    rw [configuration.twist_eq index]
    let e2 : Fin template.shape.groups ≃ Fin 2 := (Fin.castOrderIso hgroups).toEquiv
    rw [Fintype.sum_equiv e2 _ (fun g : Fin 2 =>
      (-1 : ℝ) ^ g.val * twist.eval
        (((if g.val = 0 then first else second : ℕ) : ℝ) *
          ((configuration.center index : ℝ) + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ)))))
      (fun g => by rw [configuration.multiplier_eq g]; rfl)]
    rw [Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, ↓reduceIte, one_ne_zero, n]
    push_cast; ring_nf
  dsimp only [typeIIComparisonPiece, Automata.automaticLocalProduct, step]
  dsimp only [n, step, AdmissibleInput.eval] at hdef₁ hdef₂ htwist
  simp only [AdmissibleInput.eval, eq_true hdef₁, eq_true hdef₂, and_self, ↓reduceIte, htwist]
  congr 1
  rw [Fintype.prod_equiv machineEquiv
    (fun label => conjugatePow label.1.val ((M (machineEquiv label).2).tracked.lsdOutput hq
      ((frames (machineEquiv label).2).comparisonOutputRow hq ⟨0, by omega⟩
        (uniformOutputMap output (machineEquiv label).2)
        (uniformOutputTest output (machineEquiv label).2)
        (if (machineEquiv label).1.val = 0
          then comparisonRowKindAt sel₁ (machineEquiv label).2
          else comparisonRowKindAt sel₂ (machineEquiv label).2))
      (Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)))).toNat))
    (fun p : Fin 2 × Fin s => if p.1.val = 0 then
      Automata.comparisonFactor
        (fun k => (M k).lsdOutput hq (output k)
          (Int.floor (scale * Real.rpow ((first : ℝ) * (n : ℝ) + (position p.2 : ℝ)) c)).toNat)
        (fun k => ((frames k).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S k => state)
          (Automata.lsdDigits hq
            (Int.floor (scale * Real.rpow ((first : ℝ) * (n : ℝ) + (position p.2 : ℝ)) c)).toNat)).expectation
            (output k))
        sel₁ p.2
      else
      conj (Automata.comparisonFactor
        (fun k => (M k).lsdOutput hq (output k)
          (Int.floor (scale * Real.rpow ((second : ℝ) * (n : ℝ) + (position p.2 : ℝ)) c)).toNat)
        (fun k => ((frames k).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S k => state)
          (Automata.lsdDigits hq
            (Int.floor (scale * Real.rpow ((second : ℝ) * (n : ℝ) + (position p.2 : ℝ)) c)).toNat)).expectation
            (output k))
        sel₂ p.2))
    ?_]
  · dsimp only [n, step]
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Automata.comparisonPairTerm,
      Automata.comparisonTerm_eq_prod_factors, map_prod, Automata.comparisonFactor]
  · intro label
    rw [← hgroup label, hfloorEq label]
    cases (machineEquiv label).1 using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, ↓reduceIte, conjugatePow]
      exact tracked_comparisonOutputRow_eq_factor frames hq output sel₁ (machineEquiv label).2 _
    | succ k =>
      obtain rfl : k = 0 := Subsingleton.elim k 0
      simp only [Fin.val_succ, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte, conjugatePow]
      exact congrArg star (tracked_comparisonOutputRow_eq_factor frames hq output sel₂ (machineEquiv label).2 _)

/-- Paper: `b:aut-comparison`. Uniform unit bound `‖automaticLocalProduct‖ ≤ 1`
for any machine/kind/parity assignment with unit-bounded outputs. -/
theorem norm_automaticLocalProduct_le_one
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    {shape : LocalShape} (machine : LocalLabel shape → Fin s)
    (kind : LocalLabel shape → Automata.ComparisonRowKind)
    (parity : LocalLabel shape → ℕ) (datum : LocalDatum shape) (x t : ℕ) :
    ‖Automata.automaticLocalProduct frames hq (uniformOutputMap output) (uniformOutputTest output)
      machine kind parity datum x t‖ ≤ 1 := by
  unfold Automata.automaticLocalProduct
  rw [norm_mul, norm_e, one_mul, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun label _ => ?_)
  rw [norm_conjugatePow]
  exact (frames (machine label)).norm_comparisonOutputRow_le_one hq ⟨0, by omega⟩
    (uniformOutputMap output (machine label)) (uniformOutputTest output (machine label))
    (norm_uniformOutputTest_le_one output houtput (machine label)) (kind label) _

/-- Paper: `b:sp-pbox`, `window:substitution`. Bounds the difference
between the true comparison-piece average and `windowSubstitutionMean` by
`(1 + subBound)` times the weighted floor-disagreement probability. -/
theorem power_windowSubstitutionMean_sub_pieceMean_le
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    (cfg : WindowConfiguration template X scalePower groups first second twist)
    {family : WindowCellFamily familyCount} {termCap : ℕ}
    {coeffBound retPow retConst : ℝ}
    (sub : WindowSubstitution cfg family termCap coeffBound retPow retConst)
    (piece : ℤ → ℂ) (hpiece : ∀ z, ‖piece z‖ ≤ 1)
    {subBound : ℝ} (hsubBound : ∀ i x t, ‖sub.translated i x t‖ ≤ subBound)
    (bad : Fin cfg.count → Fin (localOuterLength cfg.scale) →
      Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale) → Prop)
    (hagree : ∀ i x t, ¬ bad i x t →
      piece (cfg.center i + (x.val : ℤ) + ((cfg.data.datum i).step : ℤ) * (t.val : ℤ)) =
        sub.translated i x t) :
    ‖(∑ i : Fin cfg.count, (cfg.data.mass i : ℂ) *
        ((∑ x : Fin (localOuterLength cfg.scale),
          ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale),
            piece (cfg.center i + (x.val : ℤ) + ((cfg.data.datum i).step : ℤ) * (t.val : ℤ))) /
          ((localOuterLength cfg.scale : ℂ) *
            (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale : ℂ)))) -
      windowSubstitutionMean sub‖ ≤
      (1 + subBound) *
        ∑ i : Fin cfg.count, cfg.data.mass i *
          ((∑ x : Fin (localOuterLength cfg.scale),
            ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale),
              if bad i x t then (1 : ℝ) else 0) /
            ((localOuterLength cfg.scale : ℝ) *
              (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale : ℝ))) := by
  unfold windowSubstitutionMean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cfg.data.mass_nonneg i),
    ← sub_div, norm_div]
  have hden : ‖((localOuterLength cfg.scale : ℂ) *
      (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale : ℂ))‖ =
      ((localOuterLength cfg.scale : ℝ) *
        (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale : ℝ)) := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [hden]
  have hnum : ‖(∑ x : Fin (localOuterLength cfg.scale),
        ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale),
          piece (cfg.center i + (x.val : ℤ) + ((cfg.data.datum i).step : ℤ) * (t.val : ℤ))) -
      (∑ x : Fin (localOuterLength cfg.scale),
        ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale),
          sub.translated i x t)‖ ≤
      (1 + subBound) * ∑ x : Fin (localOuterLength cfg.scale),
        ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale),
          if bad i x t then (1 : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    by_cases hb : bad i x t
    · rw [ite_eq_left hb, mul_one]
      exact (norm_sub_le _ _).trans (add_le_add (hpiece _) (hsubBound i x t))
    · rw [ite_eq_right hb, mul_zero, hagree i x t hb, sub_self, norm_zero]
  have hscaled := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤
    (localOuterLength cfg.scale : ℝ) *
      (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale : ℝ))
  calc cfg.data.mass i * _
      ≤ cfg.data.mass i * (((1 + subBound) * _) / _) :=
        mul_le_mul_of_nonneg_left hscaled (cfg.data.mass_nonneg i)
    _ = _ := by ring

/-- Paper: `b:sp-pbox`, `window:substitution`. Elementary floor and top-modulus
bounds for a real model approximating an actual value within `1 / 2`. -/
theorem power_model_floor_bounds_of_approx {actual model : ℝ} {M : ℕ}
    (happrox : |actual - model| ≤ 1 / 2)
    (hlo : 1 ≤ actual) (hhi : actual ≤ (M : ℝ) - 2) :
    0 ≤ Int.floor model ∧ Int.floor model < (M : ℤ) := by
  have h := abs_le.mp happrox
  constructor
  · exact Int.floor_nonneg.mpr (by linarith)
  · exact (Int.floor_lt.mpr (by push_cast; linarith))

/-- Paper: `b:sp-pbox`, `window:substitution`. Translates a weighted-translation
bound for a bounded comparison piece `G` directly into an error bound against
`windowSubstitutionMean sub`, deleting `badRow` via `weight ≤ N^height`, deleting
`badRoot \ badRow` via `weightMean ≤ 2`, and absorbing floor-crossing mismatches
via `matchConst * floorBad` and weighted translation `htransE`. -/
theorem power_intervalSum_sub_windowSubstitutionMean_le
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    (cfg : WindowConfiguration template X scalePower groups first second twist)
    {family : WindowCellFamily familyCount} {termCap : ℕ}
    {coeffBound retPow retConst : ℝ}
    (sub : WindowSubstitution cfg family termCap coeffBound retPow retConst)
    {L U : ℕ} [Nonempty (Fin U)]
    [Nonempty (Fin (localOuterLength cfg.scale))]
    [Nonempty (Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale))]
    {Y : ℝ} (hY : 0 < Y) (A : ℤ) (badRow badRoot : Finset ℕ)
    (weight : ℤ → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (G : ℤ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (floorBad : ℤ → ℝ) (hfloorBad : ∀ n, 0 ≤ floorBad n ∧ floorBad n ≤ 1)
    (shift : Fin U → Fin (localOuterLength cfg.scale) ×
      Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale) → ℤ)
    (hcount : cfg.count = Fintype.card (Fin L × Fin U))
    (hmass : ∀ idx : Fin cfg.count,
      cfg.data.mass idx =
        originalIntervalMass Y (badRow ∪ badRoot)
          (originalPairEnumeration L U (Fin.cast hcount idx)).1 *
          weight (A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ))
            (originalPairEnumeration L U (Fin.cast hcount idx)).2 / (U : ℝ))
    (height : ℕ) {badRowConst matchConst : ℝ} (hmatchNn : 0 ≤ matchConst)
    (hheight : ∀ n u, weight n u ≤ cfg.scale ^ (height : ℝ))
    (hbadRow : ((Finset.range L ∩ badRow).card : ℝ) ≤
      badRowConst * Y * cfg.scale ^ (-(10 * (height : ℝ))))
    (hmeanGood : ∀ n ∈ Finset.range L, n ∉ badRow →
      Drawing.weightMean (fun u : Fin U => weight (A + n) u) ≤ 2)
    (htransG : ‖(Y : ℂ)⁻¹ * intervalSum A L G -
      (Y : ℂ)⁻¹ * intervalSum A L
        (fun n => ((FiniteLaw.uniform (Fin U)).prod
          (FiniteLaw.uniform (Fin (localOuterLength cfg.scale) ×
            Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)))).complex
          (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))‖ ≤ cfg.scale ^ (-1 : ℝ))
    (htransE : ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ)) -
      (Y : ℂ)⁻¹ * intervalSum A L
        (fun n => ((FiniteLaw.uniform (Fin U)).prod
          (FiniteLaw.uniform (Fin (localOuterLength cfg.scale) ×
            Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)))).complex
          (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ)))‖ ≤
      cfg.scale ^ (-1 : ℝ))
    (hmatch : ∀ (idx : Fin cfg.count)
      (x : Fin (localOuterLength cfg.scale))
      (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale)),
      (originalPairEnumeration L U (Fin.cast hcount idx)).1.val ∉ badRow ∪ badRoot →
      ‖G (A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ) +
          shift (originalPairEnumeration L U (Fin.cast hcount idx)).2 (x, t)) -
        sub.translated idx x t‖ ≤
      matchConst * floorBad (A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ) +
        shift (originalPairEnumeration L U (Fin.cast hcount idx)).2 (x, t))) :
    ‖(Y : ℂ)⁻¹ * intervalSum A L G - windowSubstitutionMean sub‖ ≤
      (1 + matchConst) * cfg.scale ^ (-1 : ℝ) +
        badRowConst * cfg.scale ^ (-(9 * (height : ℝ))) +
        2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y +
        matchConst * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n)) := by
  let N := cfg.scale
  have hNpos : 0 < N := by linarith [cfg.scale_ge_two]
  let Xlen := localOuterLength cfg.scale
  let Tlen := localInnerLength template.fixed (localEpsilon template.fixed) cfg.scale
  let bad := badRow ∪ badRoot
  let inner : FiniteLaw (Fin Xlen × Fin Tlen) := FiniteLaw.uniform (Fin Xlen × Fin Tlen)
  let joint := (FiniteLaw.uniform (Fin U)).prod inner
  let value : Fin L → Fin U → Fin Xlen × Fin Tlen → ℂ := fun n u xt =>
    sub.translated (Fin.cast hcount.symm ((originalPairEnumeration L U).symm (n, u))) xt.1 xt.2
  have hmatch' : ∀ n : Fin L, n.val ∉ bad → ∀ u xt,
      ‖G (A + (n.val : ℤ) + shift u xt) - value n u xt‖ ≤
        matchConst * floorBad (A + (n.val : ℤ) + shift u xt) := by
    intro n hn u xt
    let idx : Fin cfg.count := Fin.cast hcount.symm ((originalPairEnumeration L U).symm (n, u))
    have hp : originalPairEnumeration L U (Fin.cast hcount idx) = (n, u) := by
      dsimp only [idx]
      simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]
    have h := hmatch idx xt.1 xt.2 (by simpa only [hp] using hn)
    simpa only [hp, value, idx] using h
  let translatedG := (Y : ℂ)⁻¹ * intervalSum A L
    (fun n => joint.complex (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))
  let afterRowG := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, if n ∈ badRow then 0 else
    joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
  let afterBadG := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, if n ∈ bad then 0 else
    joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
  let modelSum : ℂ := ∑ n : Fin L,
    (originalIntervalMass Y bad n : ℂ) *
      joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) * value n p.1 p.2)
  have hmodelEq : modelSum = windowSubstitutionMean sub := by
    unfold windowSubstitutionMean
    dsimp only [modelSum]
    symm
    calc ∑ idx : Fin cfg.count, (cfg.data.mass idx : ℂ) *
            ((∑ x : Fin Xlen, ∑ t : Fin Tlen, sub.translated idx x t) / ((Xlen : ℂ) * (Tlen : ℂ)))
        = ∑ j : Fin (Fintype.card (Fin L × Fin U)),
            ((originalIntervalMass Y bad (originalPairEnumeration L U j).1 *
              weight (A + ((originalPairEnumeration L U j).1.val : ℤ))
                (originalPairEnumeration L U j).2 / (U : ℝ) : ℝ) : ℂ) *
            ((∑ x : Fin Xlen, ∑ t : Fin Tlen,
              sub.translated (Fin.cast hcount.symm j) x t) / ((Xlen : ℂ) * (Tlen : ℂ))) := by
          refine Fintype.sum_equiv (Fin.castOrderIso hcount).toEquiv _ _ (fun idx => ?_)
          have hcast : Fin.cast hcount.symm (Fin.cast hcount idx) = idx := Fin.ext rfl
          change (cfg.data.mass idx : ℂ) * _ = _
          rw [hmass idx]
          change ((originalIntervalMass Y bad (originalPairEnumeration L U (Fin.cast hcount idx)).1 *
              weight (A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ))
                (originalPairEnumeration L U (Fin.cast hcount idx)).2 / (U : ℝ) : ℝ) : ℂ) *
            ((∑ x : Fin Xlen, ∑ t : Fin Tlen, sub.translated idx x t) / ((Xlen : ℂ) * (Tlen : ℂ))) =
            ((originalIntervalMass Y bad (originalPairEnumeration L U (Fin.cast hcount idx)).1 *
              weight (A + ((originalPairEnumeration L U (Fin.cast hcount idx)).1.val : ℤ))
                (originalPairEnumeration L U (Fin.cast hcount idx)).2 / (U : ℝ) : ℝ) : ℂ) *
            ((∑ x : Fin Xlen, ∑ t : Fin Tlen,
              sub.translated (Fin.cast hcount.symm (Fin.cast hcount idx)) x t) / ((Xlen : ℂ) * (Tlen : ℂ)))
          rw [hcast]
      _ = ∑ p : Fin L × Fin U,
            ((originalIntervalMass Y bad p.1 * weight (A + (p.1.val : ℤ)) p.2 / (U : ℝ) : ℝ) : ℂ) *
            ((∑ x : Fin Xlen, ∑ t : Fin Tlen,
              value p.1 p.2 (x, t)) / ((Xlen : ℂ) * (Tlen : ℂ))) := by
          refine Fintype.sum_equiv (originalPairEnumeration L U) _ _ (fun j => ?_)
          dsimp only [value]
          rw [Prod.mk.eta, Equiv.symm_apply_apply]
      _ = ∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
            joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) * value n p.1 p.2) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro n _
          dsimp only [joint, inner]
          rw [FiniteLaw.prod_complex, FiniteLaw.uniform_complex, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          rw [FiniteLaw.uniform_complex, Fintype.sum_prod_type]
          simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul,
            Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, ← Finset.mul_sum]
          ring
  have hdeleteRow : ‖translatedG - afterRowG‖ ≤ badRowConst * N ^ (-(9 * (height : ℝ))) :=
    normalized_original_exception_deletion joint A L
      (fun n p => weight n p.1) (fun n p => G (n + shift p.1 p.2))
      badRow hY hNpos height (fun n p => hweight n p.1) (fun n p => hheight n p.1)
      (fun _ _ => hG _) hbadRow
  have hdeleteRoot : ‖afterRowG - afterBadG‖ ≤ 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y := by
    have hdiff : afterRowG - afterBadG =
        (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L,
          if n ∉ badRow ∧ n ∈ badRoot then
            joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
          else 0 := by
      simp only [afterRowG, afterBadG, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      by_cases hrow : n ∈ badRow <;> by_cases hroot : n ∈ badRoot <;> simp [bad, hrow, hroot]
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
    have hterm (n : ℕ) (hn : n ∈ Finset.range L) :
        ‖if n ∉ badRow ∧ n ∈ badRoot then
          joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
          else 0‖ ≤ if n ∈ badRoot then (2 : ℝ) else 0 := by
      by_cases hcond : n ∉ badRow ∧ n ∈ badRoot
      · simp only [hcond, ite_true]
        calc ‖joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))‖
            ≤ joint.real (fun p => ‖(weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2)‖) :=
              joint.norm_complex_le _
          _ ≤ joint.real (fun p => weight (A + n) p.1) := by
              apply joint.real_mono; intro p
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight _ _)]
              exact mul_le_of_le_one_right (hweight _ _) (hG _)
          _ = Drawing.weightMean (fun u : Fin U => weight (A + n) u) := by
              dsimp only [joint]
              rw [FiniteLaw.prod_real]
              simp only [FiniteLaw.real_const, FiniteLaw.uniform_real, Fintype.card_fin,
                Drawing.weightMean]
          _ ≤ 2 := hmeanGood n hn hcond.1
      · simp only [hcond, ite_false, norm_zero]
        split_ifs <;> norm_num
    have hsum : ‖∑ n ∈ Finset.range L,
        if n ∉ badRow ∧ n ∈ badRoot then
          joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
        else 0‖ ≤ 2 * ((Finset.range L ∩ badRoot).card : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.range L,
          ‖if n ∉ badRow ∧ n ∈ badRoot then
            joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2))
          else 0‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range L, (if n ∈ badRoot then (2 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = 2 * ((Finset.range L ∩ badRoot).card : ℝ) := by
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter]
            ring
    calc Y⁻¹ * ‖∑ n ∈ Finset.range L, _‖
        ≤ Y⁻¹ * (2 * ((Finset.range L ∩ badRoot).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hY).le
      _ = _ := by ring
  have hafterBadEq : afterBadG =
      ∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
        joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
          G (A + (n.val : ℤ) + shift p.1 p.2)) := by
    symm
    have h := originalIntervalMass_complex_sum (L := L) Y bad
      (fun n => joint.complex (fun p => (weight (A + n) p.1 : ℂ) * G (A + n + shift p.1 p.2)))
    simpa only [Fin.val_cast] using h
  have hdiffModel : ‖afterBadG - modelSum‖ ≤
      matchConst * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n)) + matchConst * N ^ (-1 : ℝ) := by
    rw [hafterBadEq]
    have hsub :
        (∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
            joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
              G (A + (n.val : ℤ) + shift p.1 p.2)) -
          ∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
            joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) * value n p.1 p.2)) =
        ∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
          joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
            (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [← mul_sub, ← FiniteLaw.complex_sub]
      congr 1; apply congrArg joint.complex; funext p; ring
    rw [hsub]
    have hterm : ∀ n : Fin L,
        ‖(originalIntervalMass Y bad n : ℂ) *
          joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
            (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖ ≤
        matchConst * (Y⁻¹ * (if n.val ∈ bad then 0 else
          joint.real (fun p => weight (A + n.val) p.1 *
            floorBad (A + (n.val : ℤ) + shift p.1 p.2)))) := by
      intro n
      by_cases hn : n.val ∈ bad
      · have hm0 : originalIntervalMass Y bad n = 0 := by simp [originalIntervalMass, hn]
        simp [hm0, hn]
      · have hm1 : originalIntervalMass Y bad n = Y⁻¹ := by simp [originalIntervalMass, hn]
        rw [hm1]
        simp only [hn, ite_false, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_pos.mpr hY).le]
        have hjn : ‖joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
            (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖ ≤
            matchConst * joint.real (fun p => weight (A + n.val) p.1 *
              floorBad (A + (n.val : ℤ) + shift p.1 p.2)) := by
          calc _ ≤ joint.real (fun p => ‖(weight (A + n.val) p.1 : ℂ) *
              (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2)‖) :=
              joint.norm_complex_le _
            _ ≤ joint.real (fun p => matchConst * (weight (A + n.val) p.1 *
                floorBad (A + (n.val : ℤ) + shift p.1 p.2))) := by
              apply joint.real_mono; intro p
              have hw0 : 0 ≤ weight (A + (n.val : ℤ)) p.1 := hweight _ _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
              have hm := mul_le_mul_of_nonneg_left (hmatch' n hn p.1 p.2) hw0
              linarith
            _ = matchConst * joint.real (fun p => weight (A + n.val) p.1 *
                floorBad (A + (n.val : ℤ) + shift p.1 p.2)) := joint.real_const_mul _ _
        calc Y⁻¹ * ‖joint.complex _‖ ≤ Y⁻¹ * (matchConst * joint.real _) :=
              mul_le_mul_of_nonneg_left hjn (inv_pos.mpr hY).le
          _ = _ := by ring
    have hsum1 :
        ‖∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) *
          joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
            (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖ ≤
        matchConst * (Y⁻¹ * ∑ n : Fin L, joint.real (fun p => weight (A + n.val) p.1 *
          floorBad (A + (n.val : ℤ) + shift p.1 p.2))) := by
      calc _ ≤ ∑ n : Fin L, ‖(originalIntervalMass Y bad n : ℂ) *
              joint.complex (fun p => (weight (A + n.val) p.1 : ℂ) *
                (G (A + (n.val : ℤ) + shift p.1 p.2) - value n p.1 p.2))‖ := norm_sum_le _ _
        _ ≤ ∑ n : Fin L, matchConst * (Y⁻¹ * (if n.val ∈ bad then 0 else
            joint.real (fun p => weight (A + n.val) p.1 *
              floorBad (A + (n.val : ℤ) + shift p.1 p.2)))) :=
            Finset.sum_le_sum (fun n _ => hterm n)
        _ ≤ ∑ n : Fin L, matchConst * (Y⁻¹ *
            joint.real (fun p => weight (A + n.val) p.1 *
              floorBad (A + (n.val : ℤ) + shift p.1 p.2))) := by
            apply Finset.sum_le_sum; intro n _
            by_cases hn : n.val ∈ bad
            · simp only [hn, ite_true, mul_zero]
              have hrnn : 0 ≤ joint.real (fun p => weight (A + n.val) p.1 *
                  floorBad (A + (n.val : ℤ) + shift p.1 p.2)) :=
                joint.real_nonneg (fun p => mul_nonneg (hweight _ _) (hfloorBad _).1)
              exact mul_nonneg hmatchNn (mul_nonneg (inv_pos.mpr hY).le hrnn)
            · simp only [hn, ite_false, le_rfl]
        _ = _ := by simp only [← Finset.mul_sum]
    have hfin : ∑ n : Fin L, joint.real (fun p => weight (A + n.val) p.1 *
          floorBad (A + (n.val : ℤ) + shift p.1 p.2)) =
        ∑ n ∈ Finset.range L, joint.real (fun p => weight (A + (n : ℤ)) p.1 *
          floorBad (A + (n : ℤ) + shift p.1 p.2)) :=
      Fin.sum_univ_eq_sum_range (fun n : ℕ => joint.real (fun p => weight (A + (n : ℤ)) p.1 *
        floorBad (A + (n : ℤ) + shift p.1 p.2))) L
    have hfloorPos : 0 ≤ Y⁻¹ * ∑ n ∈ Finset.range L,
        joint.real (fun p => weight (A + n) p.1 * floorBad (A + n + shift p.1 p.2)) :=
      mul_nonneg (inv_pos.mpr hY).le (Finset.sum_nonneg (fun _ _ =>
        joint.real_nonneg (fun _ => mul_nonneg (hweight _ _) (hfloorBad _).1)))
    have hnormEq1 :
        Y⁻¹ * ∑ n ∈ Finset.range L, joint.real (fun p => weight (A + n) p.1 *
          floorBad (A + n + shift p.1 p.2)) =
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
          (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ)))‖ := by
      have hC : (Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
          (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ))) =
          ((Y⁻¹ * ∑ n ∈ Finset.range L, joint.real (fun p => weight (A + n) p.1 *
            floorBad (A + n + shift p.1 p.2)) : ℝ) : ℂ) := by
        simp only [intervalSum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
        congr 1; apply Finset.sum_congr rfl; intro n _
        simp only [FiniteLaw.complex, FiniteLaw.real, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfloorPos]
    have hnormEq2 :
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))‖ =
          Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) := by
      have hs0 : 0 ≤ Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) :=
        mul_nonneg (inv_pos.mpr hY).le (Finset.sum_nonneg (fun _ _ => (hfloorBad _).1))
      have hC : (Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ)) =
          ((Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) : ℝ) : ℂ) := by
        simp [intervalSum]
      rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    have htransBound :
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
            (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ)))‖ ≤
          Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) + N ^ (-1 : ℝ) := by
      rw [← hnormEq2]
      calc ‖_‖ = ‖((Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex _) -
            (Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))) +
            (Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))‖ := by congr 1; ring
        _ ≤ ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ)) -
            (Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex _)‖ +
            ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))‖ := by
              rw [norm_sub_rev]; exact norm_add_le _ _
        _ ≤ N ^ (-1 : ℝ) + ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => (floorBad n : ℂ))‖ :=
            add_le_add htransE le_rfl
        _ = _ := by ring
    rw [hfin, hnormEq1] at hsum1
    calc _ ≤ matchConst * ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
          (fun p => (weight n p.1 : ℂ) * (floorBad (n + shift p.1 p.2) : ℂ)))‖ := hsum1
      _ ≤ matchConst * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + n) + N ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left htransBound hmatchNn
      _ = _ := by ring
  rw [← hmodelEq]
  have hsplit : (Y : ℂ)⁻¹ * intervalSum A L G - modelSum =
      ((Y : ℂ)⁻¹ * intervalSum A L G - translatedG) +
        (translatedG - afterRowG) + (afterRowG - afterBadG) + (afterBadG - modelSum) := by ring
  rw [hsplit]
  have h1 := norm_add_le (((Y : ℂ)⁻¹ * intervalSum A L G - translatedG) +
    (translatedG - afterRowG) + (afterRowG - afterBadG)) (afterBadG - modelSum)
  have h2 := norm_add_le (((Y : ℂ)⁻¹ * intervalSum A L G - translatedG) +
    (translatedG - afterRowG)) (afterRowG - afterBadG)
  have h3 := norm_add_le ((Y : ℂ)⁻¹ * intervalSum A L G - translatedG) (translatedG - afterRowG)
  linarith [htransG, hdeleteRow, hdeleteRoot, hdiffModel]

end
end GelfondSarnak.AutomataComparison
