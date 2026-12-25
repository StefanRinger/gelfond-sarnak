import GelfondSarnak.Power.PowerTypeI
import GelfondSarnak.Power.TypeIIGapRecursion
import GelfondSarnak.Power.LocalDegreeSelection
import GelfondSarnak.Power.OriginalTaylorTypeIIUniform
import GelfondSarnak.Power.OriginalPairBudget
import GelfondSarnak.Power.TypeIIOriginalRowNonresonance
import GelfondSarnak.Transfer.BilinearExceptions
import GelfondSarnak.Transfer.PolynomialGlobalScale

/-! # Unconditional Type-II arithmetic estimate for nonintegral powers

Proves `exists_typeII_power_arithmetic_estimate` (Paper `master:B`, power case;
`b:digital-estimate`, Type II) without GRH.

The proof uses the finite decreasing gap recursion (`TypeIIGapRecursion` / `LocalDegreeSelection`)
and the exact structure of auxiliary lemmas from `PowerTypeI.lean`:
- Each lemma `typeII_*` has only the hypotheses it needs, with
  explicit `Y` and `N` parameters (`hNeq : N = Y ^ zeta`), zero bare `nlinarith`,
  zero `convert` on `LocalAffineForm` / `LocalSlopeTests`, and explicit `shape`
  in `originalPowerPhase`.
- `typeII_offset_tests` tracks the reference group `⟨1, _⟩` (multiplier `m₂`).
- `typeII_single_branch_estimate` handles one `(k, orderTuple)` branch.
- `exists_typeII_power_arithmetic_estimate` takes a finite min/max over all
  branches and invokes `Transfer.typeIIEstimate_of_original_pair_bounds`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

open Classical Polynomial Filter Set Targets Parameters Transfer TestGeometry Arithmetic
open scoped BigOperators ComplexConjugate

/-! ### Part 1: Type-II local affine form, local datum, and floor-crossing average -/

/-- Paper: `b:sp-lowform`. Eventual `LocalAffineForm` for the two-group Type-II
power model directly from `powerTypeII_local_affine_single` at `grid.commonModulus`. -/
private theorem eventually_powerTypeII_localAffineForm_of_bounds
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

private def typeIILocalDatum (shape : LocalShape) (c scale : ℝ)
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

private theorem typeII_floorBad_average_le {shape : LocalShape} {L : ℕ} {Y Ccount decay : ℝ}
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

/-! ### Part 2: Self-contained Type-II gap recursion and finite branch index -/

private def typeIITauOf (b : ℝ) (d r_an r_wt : ℕ) (v : ℝ) : ℝ :=
  min (1 / (100 * (r_wt : ℝ)))
    (min (largeDerivativeKappa r_an / 200)
      (min (v / (12 * ((d + r_an + 1 : ℕ) : ℝ))) (min (1 / 6) b)))

private def typeIIZetaOf (c b : ℝ) (d r_an r_wt : ℕ) (denom_zeta v : ℝ) : ℝ :=
  min (min v (typeIITauOf b d r_an r_wt v)) ((c - 1) / 2) / denom_zeta

private def typeIINextGap (c b : ℝ) (d r_an r_wt : ℕ) (denom_zeta v : ℝ) : ℝ :=
  typeIIZetaOf c b d r_an r_wt denom_zeta v / 1000

private def typeIIGapSeq (c b : ℝ) (d r_an r_wt : ℕ) (denom_zeta v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | n + 1 => typeIINextGap c b d r_an r_wt denom_zeta (typeIIGapSeq c b d r_an r_wt denom_zeta v₀ n)

private def typeIIVSeq (c b : ℝ) (d r_an r_wt : ℕ) (denom_zeta v₀ : ℝ) : Fin (d + 3) → ℝ :=
  fun k => typeIIGapSeq c b d r_an r_wt denom_zeta v₀ k.val

private theorem typeIITauOf_pos {b : ℝ} (hb : 0 < b) {d r_an r_wt : ℕ}
    (hrAn : 1 ≤ r_an) (hrWt : 1 ≤ r_wt) {v : ℝ} (hv : 0 < v) :
    0 < typeIITauOf b d r_an r_wt v := by
  have hkappa : 0 < largeDerivativeKappa r_an := by unfold largeDerivativeKappa; positivity
  dsimp only [typeIITauOf]
  positivity

private theorem typeIIZetaOf_pos {c b : ℝ} (hc : 1 < c) (hb : 0 < b) {d r_an r_wt : ℕ}
    (hrAn : 1 ≤ r_an) (hrWt : 1 ≤ r_wt) {denom_zeta v : ℝ} (hd : 0 < denom_zeta) (hv : 0 < v) :
    0 < typeIIZetaOf c b d r_an r_wt denom_zeta v := by
  have htau := typeIITauOf_pos hb hrAn hrWt hv (d := d)
  dsimp only [typeIIZetaOf]
  exact div_pos (lt_min (lt_min hv htau) (by linarith)) hd

private theorem typeIINextGap_bounds {c b : ℝ} (hc : 1 < c) (hb : 0 < b) {d r_an r_wt : ℕ}
    (hrAn : 1 ≤ r_an) (hrWt : 1 ≤ r_wt) {denom_zeta v : ℝ}
    (hd100 : 100 ≤ denom_zeta) (hv : 0 < v) :
    0 < typeIINextGap c b d r_an r_wt denom_zeta v ∧
      typeIINextGap c b d r_an r_wt denom_zeta v < v := by
  have hd : 0 < denom_zeta := by linarith
  have hzPos := typeIIZetaOf_pos hc hb hrAn hrWt hd hv (d := d)
  have hzLeV : typeIIZetaOf c b d r_an r_wt denom_zeta v * denom_zeta ≤ v := by
    dsimp only [typeIIZetaOf]
    rw [div_mul_cancel₀ _ hd.ne']
    exact (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨div_pos hzPos (by norm_num), ?_⟩
  dsimp only [typeIINextGap]
  nlinarith only [hzPos, hd100, hzLeV, hv]

private theorem typeIIVSeq_bounds_and_strictAnti {c b : ℝ} (hc : 1 < c) (hb : 0 < b) {d r_an r_wt : ℕ}
    (hrAn : 1 ≤ r_an) (hrWt : 1 ≤ r_wt) {denom_zeta v₀ : ℝ}
    (hd100 : 100 ≤ denom_zeta) (hv0 : 0 < v₀) (hv1 : v₀ ≤ 1) :
    (∀ k : Fin (d + 3), 0 < typeIIVSeq c b d r_an r_wt denom_zeta v₀ k ∧
      typeIIVSeq c b d r_an r_wt denom_zeta v₀ k ≤ 1) ∧
    StrictAnti (typeIIVSeq c b d r_an r_wt denom_zeta v₀) := by
  let seq := typeIIGapSeq c b d r_an r_wt denom_zeta v₀
  have hpos : ∀ n : ℕ, 0 < seq n := by
    intro n
    induction n with
    | zero => exact hv0
    | succ n ih => exact (typeIINextGap_bounds hc hb hrAn hrWt hd100 ih).1
  have hstep : ∀ n : ℕ, seq (n + 1) < seq n := fun n =>
    (typeIINextGap_bounds hc hb hrAn hrWt hd100 (hpos n)).2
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

private abbrev TypeIIOrderTuple (d r_an : ℕ) :=
  { f : Fin (d + 1) → Fin (r_an + 1) //
    1 ≤ (f ⟨0, Nat.zero_lt_succ d⟩).val ∧
    ∀ h : Fin (d + 1), (f h).val ≤ (f ⟨0, Nat.zero_lt_succ d⟩).val - h.val }

private abbrev TypeIIBranch (d r_an : ℕ) := Fin (d + 2) × TypeIIOrderTuple d r_an

private def typeIIOrderNat {d r_an : ℕ} (ord : TypeIIOrderTuple d r_an) : ℕ → ℕ :=
  fun h => if hh : h < d + 1 then (ord.1 ⟨h, hh⟩).val else 0

private def typeIIOrderFin {d r_an : ℕ} (ord : TypeIIOrderTuple d r_an) : Fin (d + 1) → ℕ :=
  fun h => (ord.1 h).val

/-! ### Part 3: Eventual elementary growth bounds and auxiliary lemmas -/

private theorem typeII_eventual_Y_misc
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
    (herrFloor : errExp ≤ gain_taylor / (4 * (r_an : ℝ) * rhoUpper))
    (herrPair : errExp ≤ (tau / 20) / rhoUpper) :
    ∀ᶠ Y : ℝ in atTop,
      (4 : ℝ) ≤ Y ^ zeta ∧
      (2 : ℝ) ≤ Y ^ (2 * tau) ∧
      Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau) ∧
      Y ^ (3 * tau) ≤ Y ∧
      Y ^ (2 * zeta) + 1 ≤ Y ∧
      scale * (13 : ℝ) ^ c ≤ Y ^ (2 : ℝ) ∧
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
        6 * Y ^ (-(3 * zeta * epsilon_loc)) ∧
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
  have hsc : ∀ᶠ Y : ℝ in atTop, scale * (13 : ℝ) ^ c ≤ Y ^ (2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).eventually (eventually_ge_atTop _)
  have harc : ∀ᶠ Y : ℝ in atTop,
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
      6 * Y ^ (-(3 * zeta * epsilon_loc)) := by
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
    by_cases hsEq : s = 1
    · have hr1 : rootExp = 15 * zeta * epsilon_loc := by simp only [hrootDef, hsEq, ite_true]
      have : 15 * epsilon_loc ≤ 1 / 4 := by linarith
      nlinarith only [this, hzetaPos, hr1, hre']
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
  have hEP : ∀ᶠ Y : ℝ in atTop, Y ^ (-(tau / 20)) ≤ Y ^ (-errExp * rhoUpper) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have := (le_div_iff₀ hrhoPos).mp herrPair; linarith
  filter_upwards [h4, h2tau, hsumTau, h3tauLe, h2zeta1, hsc, harc, hE1, hE9, hER1, hEF, hEP]
    with Y h1 h2 h3 h4' h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Auxiliary lemma proving pointwise agreement between the two-group original power phase
and the local window product outside floor-boundary points. -/
private theorem typeII_agree_bound
    {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon_loc N Y Xreal rho c scale : ℝ)
    (d : ℕ) (order : ℕ → ℕ) (maxOrder : ℕ)
    (weights : LocalWeights shape) (mult : Fin shape.groups → ℕ) (posLabel : LocalLabel shape → ℕ)
    (twist : Polynomial ℝ) (A : ℤ) (A_nat L U Z T : ℕ)
    (shift : Fin U → Fin Z × Fin T → ℤ)
    (datum : Fin L → Fin U → LocalDatum shape)
    (value : Fin L → Fin U → Fin Z × Fin T → ℂ)
    (G : ℤ → ℂ) (floorBad : ℤ → ℝ)
    (tau zeta gain_taylor epsilon_in epsilon rhoUpper windowLen gap : ℝ)
    (hYpos : 0 < Y) (hYgt1 : 1 < Y) (hXpos : 0 < Xreal) (hX1 : 1 ≤ Xreal) (hscale : 0 < scale)
    (hc : 1 < c)
    (hmultPos : ∀ g, 0 < (mult g : ℝ))
    (hnormMult : ∀ g, 1 / 4 ≤ normalizedPowerMultiplier Xreal Y (mult g : ℝ) ∧
      normalizedPowerMultiplier Xreal Y (mult g : ℝ) ≤ 4)
    (hNeq : N = Y ^ zeta) (hXeqRho : Xreal = Y ^ rho) (hrhoGe1 : 1 ≤ rho) (hrhoLe : rho ≤ rhoUpper)
    (horderLe : ∀ h ≤ d, order h ≤ maxOrder)
    (hgap : ∀ h ≤ d, (c - (h : ℝ)) * rho - (order h : ℝ) ≤ 1 - gap)
    (hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen)
    (hFixedWin : fixed.windowLength = windowLen)
    (hQa : ∀ a, 2 ≤ localBaseRadix fixed epsilon_loc N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hUpH : ∀ a, N ^ fixed.windowLength ≤
      (localBaseRadix fixed epsilon_loc N a : ℝ) ^ localUpperHeight fixed epsilon_loc N a)
    (h3tauLeZ : Y ^ (3 * tau) ≤ Y)
    (hscZ : scale * (13 : ℝ) ^ c ≤ Y ^ (2 : ℝ))
    (hepsLe1 : epsilon ≤ 1)
    (hpos : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon)
    (hposX : ∀ label, (posLabel label : ℝ) ≤ Xreal ^ epsilon_in)
    (hGdef : ∀ z : ℤ, G z = originalPowerPhase shape scale c weights
      (fun g => (mult g : ℝ)) (fun label => (posLabel label : ℝ)) twist (z : ℝ))
    (hGnorm : ∀ z : ℤ, ‖G z‖ ≤ 1)
    (hfloorDef : ∀ z : ℤ, floorBad z =
      if ∃ label, circleNorm (scale * ((mult label.1 : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤
        Y ^ (-gain_taylor) then 1 else 0)
    (hvalDef : ∀ n u xt, value n u xt =
      e (Polynomial.eval ((xt.1.val : ℝ) + ((datum n u).step : ℝ) * (xt.2.val : ℝ)) (datum n u).twist) *
        localWindowProduct fixed epsilon_loc N weights (datum n u) xt.1.val xt.2.val)
    (htwistEq : ∀ n u, (datum n u).twist =
      powerShiftedTwist shape twist (fun g => (mult g : ℝ)) ((A + (n.val : ℤ) : ℤ) : ℝ))
    (hstepEq : ∀ n u, ((datum n u).step : ℝ) = (1 + u.val : ℝ))
    (hpolyEq : ∀ n u label, (datum n u).polynomial label =
      powerTypeIIPolynomial c scale d order ((A + (n.val : ℤ) : ℤ) : ℝ)
        (mult label.1 : ℝ) (posLabel label : ℝ))
    (hshiftDef : ∀ u xt, shift u xt = (xt.1.val : ℤ) + (1 + u.val : ℤ) * (xt.2.val : ℤ))
    (hAdef : A = (A_nat : ℤ))
    (hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y)
    (hshiftLe : ∀ u xt, ((shift u xt).natAbs : ℝ) ≤ Y ^ (3 * tau))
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
    (n : Fin L) (u : Fin U) (xt : Fin Z × Fin T) :
    ‖G (A + (n.val : ℤ) + shift u xt) - value n u xt‖ ≤
      2 * floorBad (A + (n.val : ℤ) + shift u xt) := by
  by_cases hfl : ∃ label : LocalLabel shape,
      circleNorm (scale * ((mult label.1 : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) +
        (posLabel label : ℝ)) ^ c) ≤ Y ^ (-gain_taylor)
  · have hfb1 : floorBad (A + (n.val : ℤ) + shift u xt) = 1 := by
      rw [hfloorDef]; simp only [hfl, ite_true]
    rw [hfb1, mul_one]
    have hvn : ‖value n u xt‖ ≤ 1 := by
      rw [hvalDef, norm_mul, norm_e, one_mul]
      simp only [localWindowProduct, norm_prod, norm_digitWindow, Finset.prod_const_one, le_refl]
    calc ‖G (A + (n.val : ℤ) + shift u xt) - value n u xt‖
        ≤ ‖G (A + (n.val : ℤ) + shift u xt)‖ + ‖value n u xt‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hGnorm _) hvn
      _ = 2 := by norm_num
  · have hfb0 : floorBad (A + (n.val : ℤ) + shift u xt) = 0 := by
      rw [hfloorDef]; simp only [hfl, ite_false]
    rw [hfb0, mul_zero]
    push Not at hfl
    have hcenter0 := hInRange (A_nat + n.val) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    push_cast at hcenter0
    have hAcast : (A : ℝ) = (A_nat : ℝ) := by rw [hAdef]; simp
    have hcenter : Y ≤ ((A + (n.val : ℤ) : ℤ) : ℝ) ∧ ((A + (n.val : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
      constructor
      · push_cast; linarith [hcenter0.1, hAcast]
      · push_cast; linarith [hcenter0.2, hAcast]
    have harg : (xt.1.val : ℝ) + ((datum n u).step : ℝ) * (xt.2.val : ℝ) = (shift u xt : ℝ) := by
      rw [hstepEq n u, hshiftDef u xt]; push_cast; ring
    have hcast : ((A + (n.val : ℤ) : ℤ) : ℝ) + ((xt.1.val : ℝ) + ((datum n u).step : ℝ) * (xt.2.val : ℝ)) =
        ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) := by rw [harg]; push_cast; rfl
    have hEq := originalPowerPhase_eq_localWindowProduct_of_approx fixed epsilon_loc N scale c weights
      (fun g => (mult g : ℝ)) (fun label => (posLabel label : ℝ)) twist
      ((A + (n.val : ℤ) : ℤ) : ℝ) (datum n u) xt.1.val xt.2.val (Y ^ (-gain_taylor))
      hQa hw (htwistEq n u) (Real.rpow_nonneg hYpos.le _)
      (fun label => by
        rw [hpolyEq n u label, harg]
        exact hTayY Xreal rho (mult label.1 : ℝ) ((A + (n.val : ℤ) : ℤ) : ℝ) (posLabel label : ℝ)
          (shift u xt : ℝ) order hXeqRho hrhoGe1 hrhoLe (hmultPos label.1)
          (hnormMult label.1).1 (hnormMult label.1).2 horderLe hgap hcenter.1 hcenter.2
          (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label)
          (by rw [show |(shift u xt : ℝ)| = ((shift u xt).natAbs : ℝ) by
                rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
              exact hshiftLe u xt))
      (fun label => by
        rw [hcast]
        exact hfl label)
      (fun label => by
        rw [hcast]
        have hsum_nn : 0 ≤ (mult label.1 : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) +
            (posLabel label : ℝ) := by
          have hsAbs : |(shift u xt : ℝ)| ≤ Y := by
            rw [show |(shift u xt : ℝ)| = ((shift u xt).natAbs : ℝ) by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
            exact (hshiftLe u xt).trans h3tauLeZ
          have h1 : 0 ≤ ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) := by
            rw [Int.cast_add, ← harg]
            rw [harg]
            linarith [(abs_le.mp hsAbs).1, hcenter.1]
          positivity
        exact Int.floor_nonneg.mpr (mul_nonneg hscale.le (Real.rpow_nonneg hsum_nn c)))
      (fun label => by
        rw [hcast]
        have hvalLt : scale * ((mult label.1 : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) +
            (posLabel label : ℝ)) ^ c < N ^ fixed.windowLength := by
          have hmY : (mult label.1 : ℝ) * Y ≤ 4 * Xreal := by
            have hle := (hnormMult label.1).2
            unfold normalizedPowerMultiplier at hle
            have h := mul_le_mul_of_nonneg_right hle hXpos.le
            have hcancel : (mult label.1 : ℝ) * Y / Xreal * Xreal = (mult label.1 : ℝ) * Y :=
              div_mul_cancel₀ _ hXpos.ne'
            linarith
          have hsAbs : |(shift u xt : ℝ)| ≤ Y := by
            rw [show |(shift u xt : ℝ)| = ((shift u xt).natAbs : ℝ) by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
            exact (hshiftLe u xt).trans h3tauLeZ
          have hargHi13 : (mult label.1 : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) +
              (posLabel label : ℝ) ≤ 13 * Xreal := by
            have hcs : ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) ≤ 3 * Y := by
              rw [Int.cast_add]; push_cast; linarith [(abs_le.mp hsAbs).2, hcenter0.2, hAcast]
            have hp : (posLabel label : ℝ) ≤ Xreal :=
              (hpos label).trans (by
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hepsLe1)
            have hmul : (mult label.1 : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) ≤ 12 * Xreal := by
              linarith [mul_le_mul_of_nonneg_left hcs (hmultPos label.1).le, hmY]
            linarith [hp, hmul]
          have hargNn : 0 ≤ (mult label.1 : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) +
              (posLabel label : ℝ) := by
            have h1 : 0 ≤ ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) := by
              rw [Int.cast_add]; linarith [(abs_le.mp hsAbs).1, hcenter.1]
            positivity
          have h1 : scale * ((mult label.1 : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) +
              (posLabel label : ℝ)) ^ c ≤ Y ^ (2 : ℝ) * Xreal ^ c := by
            calc scale * _ ^ c
                ≤ scale * (13 * Xreal) ^ c :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow hargNn hargHi13 (by linarith)) hscale.le
              _ = (scale * (13 : ℝ) ^ c) * Xreal ^ c := by
                  rw [Real.mul_rpow (by norm_num) hXpos.le]; ring
              _ ≤ Y ^ (2 : ℝ) * Xreal ^ c :=
                  mul_le_mul_of_nonneg_right hscZ (Real.rpow_nonneg hXpos.le c)
          have h2 : Y ^ (2 : ℝ) * Xreal ^ c < Y ^ (zeta * windowLen) := by
            rw [hXeqRho, ← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
            exact Real.rpow_lt_rpow_of_exponent_lt hYgt1
              (by nlinarith only [hc, hrhoLe, hwinZeta])
          exact lt_of_le_of_lt h1 (by rw [hFixedWin, hNeq, ← Real.rpow_mul hYpos.le]; exact h2)
        have hfl' : (⌊scale * ((mult label.1 : ℝ) * ((A + (n.val : ℤ) + shift u xt : ℤ) : ℝ) +
              (posLabel label : ℝ)) ^ c⌋ : ℝ) <
            ((localBaseRadix fixed epsilon_loc N label.2.1 ^ localUpperHeight fixed epsilon_loc N label.2.1 : ℕ) : ℝ) :=
          (Int.floor_le _).trans_lt (hvalLt.trans_le (by simpa only [Nat.cast_pow] using hUpH label.2.1))
        exact_mod_cast hfl')
    rw [hvalDef, hEq, hGdef, hcast, sub_self, norm_zero]

/-- Auxiliary lemma proving `LocalOffsetTests` for the two-group Type-II power model.
With `shape.groups = 2`, `fixed.reference.1 = ⟨1, _⟩`, so retained labels use
`mult fixed.reference.1` (`m₂`). -/
private theorem typeII_offset_tests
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

/-- Auxiliary lemma combining the normalized pair interval bound with local and error budgets.
Uses `2 * gain ≤ mainExp` and `8 * gain ≤ errExp` to produce `Cgood * Y * E ^ 2`. -/
private theorem typeII_combine_pair_bound
    (data : GlobalData) {scale c : ℝ} {s r_wt B : ℕ} (hs1 : 1 ≤ s)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B)
    (positions : GlobalPosition data) (twist : Polynomial ℝ) (weights : GlobalDigitWeight data)
    (m1 m2 A_nat L : ℕ) (A : ℤ) (hAdef : A = (A_nat : ℤ))
    (G : ℤ → ℂ) (floorBad : ℤ → ℝ) (badRoot : Finset ℕ)
    (hGdef : ∀ z : ℤ, G z = originalPowerPhase (globalLocalShape data s 2 hs1 (Or.inr rfl)) scale c
      weights (fun g : Fin 2 => ((if g = 0 then m1 else m2 : ℕ) : ℝ))
      (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (z : ℝ))
    {Xreal Y N Qref rho rhoUpper zeta epsilon_loc c_loc C_loc mainExp errExp gain defect C_floor : ℝ}
    (_hNeq : N = Y ^ zeta) (hXeqRho : Xreal = Y ^ rho)
    (hYpos : 0 < Y) (hY1 : 1 ≤ Y) (hX1 : 1 ≤ Xreal) (hN1 : 1 ≤ N)
    (hrhoLe : rho ≤ rhoUpper) (hrhoUpperPos : 0 < rhoUpper)
    (hdefect0 : 0 ≤ defect) (hdefect4 : defect ≤ 4)
    (hcLocPos : 0 < c_loc) (hzetaPos : 0 < zeta) (hepsLocPos : 0 < epsilon_loc)
    (hCLocPos : 0 < C_loc) (hCfloorNn : 0 ≤ C_floor)
    (hgainPos : 0 < gain) (hgainMain : 2 * gain ≤ mainExp) (hgainErr : 8 * gain ≤ errExp)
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
      digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m1 * n) *
        conj (digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m2 * n))‖ ≤
      (C_loc + 6 + 2 * C_floor) * Y * (Xreal ^ (-gain * defect)) ^ 2 := by
  have hEsq : (Xreal ^ (-gain * defect)) ^ 2 = Xreal ^ (-(2 * gain) * defect) := by
    rw [Parameters.rpow_nat_power (by linarith)]
    congr 1; push_cast; ring
  rw [hEsq]
  have hMainTerm : C_loc * Qref ^ (-c_loc * defect) ≤ C_loc * Xreal ^ (-(2 * gain) * defect) := by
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
    have h3 : Xreal ^ (-mainExp * defect) ≤ Xreal ^ (-(2 * gain) * defect) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith only [hgainMain, hdefect0])
    exact (h1.trans h2).trans h3
  have hYerrToX : Y ^ (-errExp * rhoUpper) ≤ Xreal ^ (-(2 * gain) * defect) := by
    have h1 : Y ^ (-errExp * rhoUpper) ≤ Xreal ^ (-errExp) := by
      rw [hXeqRho, ← Real.rpow_mul hYpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have herrNn : 0 ≤ errExp := by linarith [hgainPos, hgainErr]
      nlinarith only [herrNn, hrhoLe]
    have h2 : Xreal ^ (-errExp) ≤ Xreal ^ (-(2 * gain) * defect) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith only [hgainErr, hdefect4, hgainPos])
    exact h1.trans h2
  have hE9G : N ^ (-(9 * (weightG r_wt B : ℝ))) ≤ N ^ (-(9 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hGpos : 0 < weightG r_wt B := (weight_parameters_pos hrWt1 hBge).2.1
    have : (1 : ℝ) ≤ (weightG r_wt B : ℝ) := by exact_mod_cast hGpos
    linarith
  have hbadRootLe : ((Finset.range L ∩ badRoot).card : ℝ) / Y ≤ Y ^ (-errExp * rhoUpper) :=
    (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hYpos.le).trans hbadRootCard
  have hNorm : ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ ≤
      (C_loc + 6 + 2 * C_floor) * Xreal ^ (-(2 * gain) * defect) := by
    have h1 : 3 * N ^ (-(1 : ℝ)) ≤ 3 * Xreal ^ (-(2 * gain) * defect) := by
      linarith [hE1Z.trans hYerrToX]
    have h2 : 1 * N ^ (-(9 * (weightG r_wt B : ℝ))) ≤ 1 * Xreal ^ (-(2 * gain) * defect) := by
      linarith [hE9G.trans (hE9Z.trans hYerrToX)]
    have h3 : 2 * ((Finset.range L ∩ badRoot).card : ℝ) / Y ≤ 2 * Xreal ^ (-(2 * gain) * defect) := by
      rw [mul_div_assoc]; linarith [hbadRootLe.trans hYerrToX]
    have h4 : 2 * (Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ))) ≤
        2 * C_floor * Xreal ^ (-(2 * gain) * defect) := by
      linarith [hfloorSum.trans (mul_le_mul_of_nonneg_left hYerrToX hCfloorNn)]
    linarith [hIntBound, hMainTerm, h1, h2, h3, h4]
  have hSumEq :
      ∑ n ∈ Finset.Ico A_nat (A_nat + L),
        digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m1 * n) *
          conj (digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m2 * n)) =
      intervalSum A L G := by
    unfold intervalSum
    refine Finset.sum_nbij (fun n : ℕ => n - A_nat) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      exact Finset.mem_range.mpr (by omega)
    · intro n₁ hn₁ n₂ hn₂ h
      obtain ⟨h1a, _⟩ := Finset.mem_Ico.mp hn₁
      obtain ⟨h2a, _⟩ := Finset.mem_Ico.mp hn₂
      dsimp only at h; omega
    · intro k hk
      have := Finset.mem_range.mp hk
      refine ⟨A_nat + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only; omega
    · intro n hn
      obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn
      have hidx : A + ((n - A_nat : ℕ) : ℤ) = (n : ℤ) := by rw [hAdef]; omega
      rw [hidx, hGdef (n : ℤ), Int.cast_natCast]
      have hph := originalPowerPhase_eq_digitWeightGlobalPhase_typeII
        data s hs1 scale c positions weights twist (fun g : Fin 2 => if g = 0 then m1 else m2) n
      exact hph.symm.trans (by congr 1)
  rw [hSumEq]
  have hpull : ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ = Y⁻¹ * ‖intervalSum A L G‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
  rw [hpull] at hNorm
  have hfinal := mul_le_mul_of_nonneg_left hNorm hYpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hYpos.ne', one_mul] at hfinal
  linarith [hfinal]

/-- Auxiliary lemma deriving the averaged weighted-translation bound for both `G` and `floorBad`. -/
private theorem typeII_translation_bound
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
  have hUpos : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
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

/-- Auxiliary lemma proving all scale, modulus, shift, frequency cutoff, and radius bounds
for the Type-II power model. -/
private theorem typeII_scale_and_modulus_prep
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

/-- Auxiliary lemma deriving bad-row density, row nonresonance, weight-mean bounds,
and bad-root center density for the Type-II power model. -/
private theorem typeII_row_and_root_prep
    {shape : LocalShape} (fixed : LocalFixed shape)
    {d s r_an r_wt B A_nat L U H : ℕ} (orderFin : Fin (d + 1) → ℕ)
    (hDeg : shape.degree = s) (hGrp : shape.groups = 2)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B) (hUpos : 0 < U) [NeZero U]
    {scale c vLow vHigh tau zeta epsilon_loc Xreal Y N pairScale rho rhoUpper modulus errExp rootExp b_sep : ℝ}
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
    (hRootAnyY : ∀ (X rho0 : ℝ) (g0 : LocalGrid fixed epsilon_loc N)
      (mult : Fin shape.groups → ℝ) (dat : ℤ → LocalDatum shape) (smp : Finset ℤ),
      X = Y ^ rho0 → 1 ≤ rho0 →
      -(zeta / 1000) ≤ c * rho0 - (shape.degree : ℝ) →
      c * rho0 - (shape.degree : ℝ) ≤ 1 - vHigh →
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
    have hrootBound := hRootAnyY Xreal rho grid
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

/-- Auxiliary lemma assembling `LocalHypotheses` and applying `hLocal` for the Type-II model. -/
private theorem typeII_local_hyp_and_bound
    {shape : LocalShape} (fixed : LocalFixed shape)
    {d : ℕ} (order : ℕ → ℕ) (orderFin : Fin (d + 1) → ℕ)
    (hordDef : orderFin = fun h => order h.val)
    {epsilon_loc c_loc C_loc N Y c scale : ℝ}
    (grid : LocalGrid fixed epsilon_loc N)
    (weights : LocalWeights shape) (hw : ∀ a j, weights a j 0 = 0)
    (hFixedMass : fixed.massBound = 6)
    (hYpos : 0 < Y) (hN1 : 1 ≤ N)
    {A_nat L U : ℕ} (hLle2Y : (L : ℝ) ≤ 2 * Y)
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
  have hHyp : LocalHypotheses grid pairData :=
    ⟨hMass, hRoots, ⟨fun _ _ label => slope label.1, hAff, hSlopeAll _ pairData⟩, hOffset⟩
  exact hLocal grid weights hw _ pairData hHyp (fun _ => 1) (fun _ => by simp)

/-! ### Part 4: Single-pair bound, single-branch estimate, and main Type-II theorem -/

/-- Opaque-parameter single-pair Type-II correlation bound for nonintegral powers. -/
private theorem typeII_single_pair_bound
    (data : GlobalData) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : c ∉ Set.range Int.cast)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    {d s r_an r_wt B D : ℕ} (hs1 : 1 ≤ s) (hsLeR : s ≤ r_an) (hr2 : 2 ≤ r_an)
    (hrWt1 : 1 ≤ r_wt) (hBge : r_wt + 10 ≤ B)
    (hrAnWt : r_an ≤ r_wt) (hbaseWt : data.bases.count ≤ r_wt)
    (order : ℕ → ℕ) (orderFin : Fin (d + 1) → ℕ)
    (hordDef : orderFin = fun h => order h.val)
    (hOrd0 : order 0 = s) (hOrdCol : ∀ h ≤ d, order h ≤ s - h)
    (hOrdMax : ∀ h ≤ d, order h ≤ r_an)
    (hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 2) orderFin) ≤ B)
    (shape : LocalShape) (hShapeDeg : shape.degree = s) (hShapeGrp : shape.groups = 2)
    (hShapeBase : shape.baseCount = data.bases.count)
    (hShapeDef : shape = globalLocalShape data s 2 hs1 (Or.inr rfl))
    {vLow vHigh tau zeta rhoUpper gain_taylor epsilon_in eta tau_arc windowLen
      epsilon_loc c_loc C_loc epsilon errExp mainExp gain C_floor b_sep : ℝ}
    (fixed : LocalFixed shape)
    (hFixedOff : fixed.offsetBound = 6) (hFixedMass : fixed.massBound = 6)
    (hFixedWin : fixed.windowLength = windowLen)
    (hFixedRefBase : shape.base fixed.reference.2.1 = data.bases.base star)
    (hFixedRefPos : ∀ (w : GlobalDigitWeight data),
      w star referencePosition =
        (fun a j => w (Fin.cast hShapeBase a) (Fin.cast (by subst hShapeDef; rfl) j))
          fixed.reference.2.1 fixed.reference.2.2)
    (hFixedRetMult : ∀ label ∈ fixed.retained, label.1 = fixed.reference.1)
    (hFixedRetBase : ∀ label ∈ fixed.retained, label.2.1 = fixed.reference.2.1)
    (hvHighPos : 0 < vHigh) (htauPos : 0 < tau) (hzetaPos : 0 < zeta)
    (hzetaTau100 : zeta ≤ tau / 100)
    (hzetaMod : zeta * ((11 * data.bases.count : ℕ) : ℝ) ≤ tau / 10)
    (hzetaFreq : zeta * (weightF r_wt B : ℝ) ≤ vHigh / 2)
    (hzetaFreqTau : zeta * (weightF r_wt B : ℝ) ≤ tau / 100)
    (hvLowLe : vLow ≤ zeta / 1000)
    (hrhoUpperPos : 0 < rhoUpper)
    (hetaPos : 0 < eta)
    (hwinZeta : c * rhoUpper + 3 ≤ zeta * windowLen)
    (hepsLocPos : 0 < epsilon_loc)
    (hepsLocEta : zeta * ((D : ℝ) * epsilon_loc) ≤ eta)
    (hcLocPos : 0 < c_loc) (hCLocPos : 0 < C_loc)
    (hepsLe1 : epsilon ≤ 1) (hepsIn : epsilon ≤ epsilon_in)
    (hepsPosD : epsilon * (d : ℝ) * rhoUpper ≤ zeta)
    {rootExp : ℝ} (hrootEq : rootExp = if s = 1 then 15 * zeta * epsilon_loc else zeta / 4)
    (herrRoot : errExp ≤ rootExp / rhoUpper)
    (hgainPos : 0 < gain) (hgainMain : 2 * gain ≤ mainExp) (hgainErr : 8 * gain ≤ errExp)
    (hmainDef : mainExp = c_loc * zeta * epsilon_loc / (2 * rhoUpper))
    (hCfloorDef : C_floor = (Fintype.card (LocalLabel shape) : ℝ) * originalShiftedPowerCountConstant c r_an)
    (hCfloorNn : 0 ≤ C_floor)
    {Xreal Y N pairScale : ℝ} (hX1 : 1 ≤ Xreal) (hYge2 : 2 ≤ Y)
    (hXpair : Xreal = pairScale * Y) (hpairPos : 0 < pairScale)
    (hYleX : Y ≤ Xreal) (hNeq : N = Y ^ zeta)
    (hrhoGe1 : 1 ≤ Real.log Xreal / Real.log Y)
    (hrhoLe : Real.log Xreal / Real.log Y ≤ rhoUpper)
    (hcRhoR : c * (Real.log Xreal / Real.log Y) ≤ (r_an : ℝ) - 3)
    (hsep : b_sep ≤ Real.log Xreal / Real.log Y - 1)
    (hOrdLo : ∀ h : Fin (d + 1),
      -vLow ≤ (c - (h.val : ℝ)) * (Real.log Xreal / Real.log Y) - (orderFin h : ℝ))
    (hOrdHi : ∀ h : Fin (d + 1),
      (c - (h.val : ℝ)) * (Real.log Xreal / Real.log Y) - (orderFin h : ℝ) ≤ 1 - vHigh)
    (first second : Finset ℤ) {m1 m2 : ℕ} (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hfirstBd : ∀ n ∈ first, (n : ℝ) ∈ Set.Icc (pairScale / 4) (4 * pairScale))
    (hsecondBd : ∀ n ∈ second, (n : ℝ) ∈ Set.Icc (pairScale / 4) (4 * pairScale))
    (hm1Mem : (m1 : ℤ) ∈ first) (hm2Mem : (m2 : ℤ) ∈ second)
    (hpairGood : ((m1 : ℤ), (m2 : ℤ)) ∉ originalPowerPairFamilyBad c d pairScale
      ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊ (Y ^ (-(tau / 10))) first second)
    (hnormNat : ∀ g : Fin 2,
      1 / 4 ≤ normalizedPowerMultiplier Xreal Y (originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) g) ∧
      normalizedPowerMultiplier Xreal Y (originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) g) ≤ 4)
    (positions : GlobalPosition data)
    (hinj : ∀ a : Fin data.bases.count, Function.Injective (positions a))
    (hpos : ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
      (positions a j : ℝ) ≤ Xreal ^ epsilon)
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ data.twistDegree)
    (weights : GlobalDigitWeight data)
    (hw : ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)), weights a j 0 = 0)
    (innerInt : SummationInterval Y)
    (hLocal : Local.LocalEstimateAt fixed epsilon_loc c_loc C_loc N)
    (hGridEx : ∃ (grid : LocalGrid fixed epsilon_loc N) (slope : Fin shape.groups → ℝ),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon_loc N a) N (fixed.heightScale a)) ∧
      grid.retainedHeight = D ∧
      grid.commonModulus = originalPowerModulus fixed epsilon_loc N ∧
      (∀ g, slope g ∈ Set.Ico 0 (grid.commonModulus : ℝ)) ∧
      (∀ label ∈ fixed.retained, slope label.1 = slope fixed.reference.1) ∧
      ∀ count (d0 : LocalData shape count), LocalSlopeTests grid d0 (fun _ _ label => slope label.1))
    (hModAll : ∀ (grid : LocalGrid fixed epsilon_loc N),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon_loc N a) N (fixed.heightScale a)) →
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
        (localBaseRadix fixed epsilon_loc N a : ℝ) ^ localUpperHeight fixed epsilon_loc N a)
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
    (hMoveY : ∀ (X rho0 mod0 : ℝ) (mult om : Fin 2 → ℝ) (center x t u : ℤ),
      X = Y ^ rho0 → 0 < mod0 →
      (∀ g, 0 < mult g ∧ 1 / 4 ≤ normalizedPowerMultiplier X Y (mult g) ∧
        normalizedPowerMultiplier X Y (mult g) ≤ 4) →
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
    (hTayY : ∀ (X rho0 mult0 center pos z : ℝ) (ord : ℕ → ℕ),
      X = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult0 →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult0 →
      normalizedPowerMultiplier X Y mult0 ≤ 4 →
      (∀ h ≤ d, ord h ≤ r_an) →
      (∀ h ≤ d, (c - (h : ℝ)) * rho0 - (ord h : ℝ) ≤ 1 - vHigh) →
      Y ≤ center → center ≤ 3 * Y →
      |pos| ≤ X ^ epsilon_in → |z| ≤ Y ^ (3 * tau) →
      |scale * (mult0 * (center + z) + pos) ^ c -
        Polynomial.eval z (powerTypeIIPolynomial c scale d ord center mult0 pos)| ≤
        Y ^ (-gain_taylor))
    (hNearY : ∀ (X rho0 mult0 pos : ℝ) (smp : Finset ℤ) (t : ℝ),
      X = Y ^ rho0 → 1 ≤ rho0 → rho0 ≤ rhoUpper → 0 < mult0 →
      1 / 4 ≤ normalizedPowerMultiplier X Y mult0 →
      normalizedPowerMultiplier X Y mult0 ≤ 4 →
      |pos| ≤ X ^ epsilon_in → (smp : Set ℤ).OrdConnected →
      (∀ n ∈ smp, (n : ℝ) / Y ∈ Set.Icc 1 3) →
      0 < t → t < largeDerivativeKappa r_an / 100 → t ≤ gain_taylor →
      ((smp.filter (fun n : ℤ => circleNorm (scale * (mult0 * (n : ℝ) + pos) ^ c) ≤
        Y ^ (-t))).card : ℝ) / Y ≤
        originalShiftedPowerCountConstant c r_an * Y ^ (-(t / (4 * (r_an : ℝ)))))
    (hgainTaylorPos : 0 < gain_taylor)
    (hgainTaylorKappa : gain_taylor ≤ largeDerivativeKappa r_an / 200)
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
          powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc))
    (hRootAnyY : ∀ (X rho0 : ℝ) (g0 : LocalGrid fixed epsilon_loc N)
      (mult : Fin shape.groups → ℝ) (dat : ℤ → LocalDatum shape) (smp : Finset ℤ),
      X = Y ^ rho0 → 1 ≤ rho0 →
      -(zeta / 1000) ≤ c * rho0 - (shape.degree : ℝ) →
      c * rho0 - (shape.degree : ℝ) ≤ 1 - vHigh →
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
          else N ^ (-(1 / 4 : ℝ))))
    (hMiscY :
      (4 : ℝ) ≤ N ∧
      (2 : ℝ) ≤ Y ^ (2 * tau) ∧
      Y ^ (2 * zeta) + Y ^ (2 * tau + zeta) ≤ Y ^ (3 * tau) ∧
      Y ^ (3 * tau) ≤ Y ∧
      Y ^ (2 * zeta) + 1 ≤ Y ∧
      scale * (13 : ℝ) ^ c ≤ Y ^ (2 : ℝ) ∧
      16 * Y ^ (-gain_taylor) + 2 * powerRetainedArcConstant c scale r_an * Y ^ (-tau_arc) ≤
        6 * Y ^ (-(3 * zeta * epsilon_loc)) ∧
      N ^ (-(1 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) ∧
      N ^ (-(9 : ℝ)) ≤ Y ^ (-errExp * rhoUpper) ∧
      N ^ (-(1 : ℝ) / 4) ≤ Y ^ (-errExp * rhoUpper) ∧
      Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) ≤ Y ^ (-errExp * rhoUpper) ∧
      Y ^ (-(tau / 20)) ≤ Y ^ (-errExp * rhoUpper)) :
    ‖∑ n ∈ innerInt.indices,
      digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m1 * n) *
        conj (digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m2 * n))‖ ≤
      (C_loc + 6 + 2 * C_floor) * Y *
        (Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition))) ^ 2 := by
  have _ := hvHighPos; have _ := hShapeDeg; have _ := hShapeGrp; have _ := hOrdMax; have _ := hOrdHi
  subst hShapeDef
  have hNge2 : 2 ≤ N := by linarith [hMiscY.1]
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hXpos : 0 < Xreal := by linarith
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  obtain ⟨h4Z, h2tauZ, hsumTauZ, h3tauLeZ, h2zeta1Z, hscZ, harcZ, hE1Z, hE9Z, hER1Z, hEFZ, _⟩ := hMiscY
  let A_nat : ℕ := naturalIntervalStart innerInt.indices
  let L : ℕ := innerInt.indices.card
  let A : ℤ := (A_nat : ℤ)
  let defect : ℝ := carryDefect (data.bases.base star) (weights star referencePosition)
  have hdefect0 : 0 ≤ defect := carryDefect_nonneg _ _
  have hdefect4 : defect ≤ 4 := carryDefect_le_four _ _
  have hCan := Transfer.summationInterval_canonical_Ico innerInt
  rw [hCan.1]
  by_cases hL0 : L = 0
  · have : Finset.Ico A_nat (A_nat + L) = ∅ := by simp [hL0]
    change ‖∑ n ∈ Finset.Ico A_nat (A_nat + L), _‖ ≤ _
    rw [this, Finset.sum_empty, norm_zero]; positivity
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  have hInRange : ∀ n ∈ Finset.Ico A_nat (A_nat + L), Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y := hCan.2
  obtain ⟨grid, slope, hLowEq, hRetEq, hComEq, _, _, hSlopeAll⟩ := hGridEx
  obtain ⟨_, hQa, hQref4, hQrefLo, hQrefHi, hOut1, hOutHi, hIn1, hInHi,
    _, hComHi, hTargMod, hUpH⟩ := hModAll grid hLowEq hRetEq hComEq
  let posLabel : LocalLabel (globalLocalShape data s 2 hs1 (Or.inr rfl)) → ℕ :=
    fun label => positions label.2.1 label.2.2
  let Z : ℕ := localOuterLength N
  let T : ℕ := localInnerLength fixed epsilon_loc N
  let U : ℕ := ⌊Y ^ (2 * tau)⌋₊
  let H : ℕ := ⌊N ^ (weightF r_wt B : ℕ)⌋₊
  let rho : ℝ := Real.log Xreal / Real.log Y
  let modulus : ℝ := (grid.commonModulus : ℝ)
  let multNat : Fin 2 → ℕ := fun g => if g = 0 then m1 else m2
  have hmultNatPos : ∀ g : Fin 2, 0 < (multNat g : ℝ) := by
    intro g; dsimp only [multNat]; split_ifs <;> exact_mod_cast (by omega)
  have hmultPairEq : ∀ g : Fin 2, originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) g = (multNat g : ℝ) := by
    intro g; dsimp only [originalPowerPairMultiplier, multNat]; split_ifs <;> simp
  have hmultPosPair : ∀ g : Fin 2, 0 < originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) g := fun g => by
    rw [hmultPairEq]; exact hmultNatPos g
  have hmultGe1 : ∀ g : Fin 2, 1 ≤ multNat g := by
    intro g; dsimp only [multNat]; split_ifs <;> omega
  obtain ⟨hXeqRho, hrhoGe1, hrhoLe, hLle2Y, hTargPos, hTargLeEta,
    hmodGe1, hmodLeN11, hmodLeTau, hposX, hposD, hUpos, hshiftLe,
    hHeqFreq, hHleN, hHleFreq, _, hrowRadHi⟩ :=
    typeII_scale_and_modulus_prep fixed (d := d) (r_wt := r_wt) (B := B) (D := D)
      (baseCount0 := data.bases.count) (H := H) rfl orderFin
      (v := vHigh) (tau := tau) (zeta := zeta) (rhoUpper := rhoUpper) (eta := eta)
      (epsilon_in := epsilon_in) (epsilon := epsilon) (epsilon_loc := epsilon_loc)
      (Xreal := Xreal) (Y := Y) (N := N) (pairScale := pairScale)
      (A_nat := A_nat) (L := L) (U := U) (Z := Z) (T := T)
      hXpair hNeq hX1 hpairPos hYge2 hNge2
      hzetaPos hzetaMod hzetaFreq hzetaFreqTau hetaPos hepsLocEta
      hepsIn hepsPosD hYleX hrhoGe1 hrhoLe
      grid hRetEq hQref4 hQrefHi hComHi hOutHi hInHi h4Z h2tauZ hsumTauZ hLpos hInRange
      posLabel (fun label => hpos label.2.1 label.2.2) rfl rfl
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
  let rowData := originalPowerRowCoordinates (Fin 2) orderFin
  let rowRadius := originalPowerRowRadius (Fin 2) orderFin N modulus
  let rowValue : ℤ → OriginalPowerRowLabel (Fin 2) orderFin → ℝ :=
    fun (n : ℤ) => originalPowerRowValue (Group := Fin 2) orderFin
      c scale modulus (originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ)) (n : ℝ)
  let rowTarget : ℤ → OriginalPowerRowCoordinate (Fin 2) orderFin → ℝ :=
    fun _ => originalPowerRowTarget (Group := Fin 2) orderFin modulus slope
  let weight : ℤ → Fin U → ℝ := fun n u =>
    rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val)
  have hordFinCol : ∀ h : Fin (d + 1), orderFin h ≤ s - h.val := by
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
  let datum : Fin L → Fin U → LocalDatum (globalLocalShape data s 2 hs1 (Or.inr rfl)) :=
    fun n u => typeIILocalDatum _ c scale hnonint hscale d order hOrd0 hOrdCol posLabel twist htwist
      ((A + (n.val : ℤ) : ℤ) : ℝ)
      (by linarith [(hsampleIcc (A + (n.val : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1])
      multNat hmultGe1 (1 + u.val) (by omega)
  let rootDatum : ℤ → LocalDatum (globalLocalShape data s 2 hs1 (Or.inr rfl)) := fun z =>
    typeIILocalDatum _ c scale hnonint hscale d order hOrd0 hOrdCol posLabel twist htwist
      (if 1 ≤ z then (z : ℝ) else 1)
      (by split_ifs with hz1; exact_mod_cast (by omega : 0 < z); norm_num)
      multNat hmultGe1 1 le_rfl
  let badRow := (originalPowerRowBadCenters c scale modulus
    (fun row : OriginalPowerRowLabel (Fin 2) orderFin =>
      originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) (originalPowerRowGroup row))
    originalPowerRowH originalPowerRowJ sample H (Y ^ (-tau))).image (fun z => (z - A).toNat)
  let badRootZ := powerRootBadCenters grid rootDatum sample
  let badRoot := badRootZ.image (fun z => (z - A).toNat)
  have hOrd0Eq : orderFin ⟨0, Nat.zero_lt_succ d⟩ = s := by rw [hordDef]; exact hOrd0
  obtain ⟨hbadRowCard, hRowGood, hweightMeanLe, hbadRootCard⟩ :=
    typeII_row_and_root_prep fixed orderFin rfl rfl hrWt1 hBge hUpos rfl hHeqFreq hNeq hXeqRho hXpair
      hYpos hY1 hN1 hNge2 hpairPos hfirstBd hsecondBd hm1Mem hm2Mem hpairGood
      hordFinCol hOrdLo (hOrdHi ⟨0, Nat.zero_lt_succ d⟩) hcRhoR hsep
      hmultPosPair hnormNat hrhoGe1 hrhoUpperPos hmodGe1 hmodLeTau hHleN hHleFreq hvLowLe
      grid hTargMod hQrefLo hrootEq herrRoot hER1Z A rfl sample rfl hsampleOrd hsampleRange hsampleIcc
      rowData rowRadius rowValue rowTarget weight hrowOrder hrowMult hrowRadLo hrowRadHi
      (fun _ _ => rfl) (fun _ _ => rfl)
      rootDatum (fun _ _ => rfl)
      (fun n hn g => by
        have h1z : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith [(hsampleIcc n hn).1])
        simp only [rootDatum, typeIILocalDatum, h1z, ite_true, hmultPairEq]
        rfl)
      hRowY hWtY hRootAnyY hOrd0Eq
  have hUpperAll : ∀ h : Fin (d + 1), (c - (h.val : ℝ)) * rho - (orderFin h : ℝ) ≤ 1 - vHigh :=
    fun h => hOrdHi h
  have hTransApply := typeII_translation_bound rfl inner rowData rowRadius rowValue rowTarget weight
    badRow shift hNeq hXeqRho hYpos hN1 (by linarith) hmultPosPair hnormNat hUpperAll
    hLle2Y hOutHi hInHi rfl h3tauLeZ hInRange (fun _ _ => rfl) hshiftLe
    hrowOrder hrowMult hrowRadLo hrowRadHi hbadRowCard hRowGood
    rfl rfl rfl rfl (fun _ _ => rfl) hTransY hMoveY
  let G : ℤ → ℂ := fun z =>
    originalPowerPhase (globalLocalShape data s 2 hs1 (Or.inr rfl)) scale c weights
      (fun g => (multNat g : ℝ)) (fun label => (posLabel label : ℝ)) twist (z : ℝ)
  have hGnorm : ∀ z : ℤ, ‖G z‖ ≤ 1 := fun z =>
    norm_originalPowerPhase_le_one (globalLocalShape data s 2 hs1 (Or.inr rfl)) scale c weights
      (fun g => (multNat g : ℝ)) (fun label => (posLabel label : ℝ)) twist (z : ℝ)
  let floorBad : ℤ → ℝ := fun z =>
    if ∃ label : LocalLabel (globalLocalShape data s 2 hs1 (Or.inr rfl)),
      circleNorm (scale * ((multNat label.1 : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤
        Y ^ (-gain_taylor)
    then 1 else 0
  have hfloorBds : ∀ z : ℤ, 0 ≤ floorBad z ∧ floorBad z ≤ 1 := fun z => by
    dsimp only [floorBad]; split_ifs <;> norm_num
  have hfloorSum : Y⁻¹ * ∑ n ∈ Finset.range L, floorBad (A + (n : ℤ)) ≤
      C_floor * Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) := by
    have hlab : ∀ label : LocalLabel (globalLocalShape data s 2 hs1 (Or.inr rfl)),
        (((Finset.Ico A (A + (L : ℤ))).filter (fun z : ℤ =>
          circleNorm (scale * ((multNat label.1 : ℝ) * (z : ℝ) + (posLabel label : ℝ)) ^ c) ≤
            Y ^ (-gain_taylor))).card : ℝ) / Y ≤
          originalShiftedPowerCountConstant c r_an * Y ^ (-(gain_taylor / (4 * (r_an : ℝ)))) :=
      fun label => hNearY Xreal rho (multNat label.1 : ℝ) (posLabel label : ℝ) sample gain_taylor
        hXeqRho hrhoGe1 hrhoLe (hmultNatPos label.1)
        (by rw [← hmultPairEq]; exact (hnormNat label.1).1)
        (by rw [← hmultPairEq]; exact (hnormNat label.1).2)
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposX label)
        hsampleOrd hsampleRange hgainTaylorPos (by linarith [hgainTaylorKappa]) (by linarith [hgainTaylorKappa])
    have hfl := typeII_floorBad_average_le (shape := globalLocalShape data s 2 hs1 (Or.inr rfl))
      (L := L) (Y := Y) (Ccount := originalShiftedPowerCountConstant c r_an)
      (decay := gain_taylor / (4 * (r_an : ℝ))) hYpos A c scale gain_taylor multNat posLabel hlab
    rw [hCfloorDef]
    simpa only [floorBad, Int.cast_add, Int.cast_natCast] using hfl
  let value : Fin L → Fin U → Fin Z × Fin T → ℂ := fun n u xt =>
    e (Polynomial.eval ((xt.1.val : ℝ) + ((datum n u).step : ℝ) * (xt.2.val : ℝ)) (datum n u).twist) *
      localWindowProduct fixed epsilon_loc N weights (datum n u) xt.1.val xt.2.val
  have hagree : ∀ (n : Fin L), n.val ∉ badRow ∪ badRoot →
      ∀ (u : Fin U) (xt : Fin Z × Fin T),
        ‖G (A + (n.val : ℤ) + shift u xt) - value n u xt‖ ≤
          2 * floorBad (A + (n.val : ℤ) + shift u xt) := fun n _ =>
    typeII_agree_bound fixed epsilon_loc N Y Xreal rho c scale d order r_an weights multNat posLabel twist
      A A_nat L U Z T shift datum value G floorBad
      tau zeta gain_taylor epsilon_in epsilon rhoUpper windowLen vHigh
      hYpos (by linarith : 1 < Y) hXpos hX1 hscale hc hmultNatPos
      (fun g => by rw [← hmultPairEq]; exact hnormNat g)
      hNeq hXeqRho hrhoGe1 hrhoLe hOrdMax
      (fun h hh => by have h0 := hOrdHi ⟨h, by omega⟩; rw [hordDef] at h0; exact h0)
      hwinZeta hFixedWin hQa hw hUpH h3tauLeZ hscZ hepsLe1
      (fun label => hpos label.2.1 label.2.2) hposX
      (fun _ => rfl) hGnorm (fun _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ u => by change ((1 + u.val : ℕ) : ℝ) = _; push_cast; rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) rfl hInRange hshiftLe hTayY n
  have hOffset := typeII_offset_tests fixed epsilon_loc N Y Xreal rho c scale d order r_an
    multNat posLabel hFixedRetMult hFixedRetBase (fun _ a j₁ j₂ h => hinj a h)
    grid A A_nat L U Z (badRow ∪ badRoot) weight hweightNn datum
    tau zeta gain_taylor epsilon_in eta tau_arc rhoUpper vHigh r_an
    hYpos hY1 (by omega) (by omega) hLpos rfl hNeq rfl hXeqRho hrhoGe1 hrhoLe
    hmultNatPos (fun g => by rw [← hmultPairEq]; exact hnormNat g)
    hOrdMax (fun h hh => by have h0 := hOrdHi ⟨h, by omega⟩; rw [hordDef] at h0; exact h0)
    hposX (by linarith) h2zeta1Z hTargPos hTargLeEta hQref4 hQrefHi hOutHi
    hLle2Y hFixedOff hInRange
    (fun n hn hnot => hweightMeanLe n hn (fun hb => hnot (Finset.mem_union_left _ hb)))
    (fun _ _ _ => rfl) harcZ hTayY hArcY
  have hLocBound : localContractionQuantity fixed epsilon_loc N weights
      (originalPairData (originalIntervalMass Y (badRow ∪ badRoot))
        (originalIntervalMass_nonneg hYpos.le (badRow ∪ badRoot))
        (fun n => weight (A + (n.val : ℤ))) (fun _ u => hweightNn _ u) datum)
      (fun _ => 1) ≤
      C_loc * (localRadix fixed epsilon_loc N : ℝ) ^ (-c_loc * defect) := by
    have h0 := typeII_local_hyp_and_bound fixed order orderFin hordDef grid weights hw hFixedMass
      hYpos hN1 hLle2Y A rfl sample rfl hsampleIcc badRow badRoot badRootZ rfl
      weight hweightNn hweightMeanLe datum rootDatum rfl slope multNat posLabel hposD
      (fun _ _ => rfl) (fun _ => rfl)
      (fun n _ z _ hz hmem => by
        have h1z : 1 ≤ z := by exact_mod_cast (show (1 : ℝ) ≤ (z : ℝ) by linarith [(hsampleIcc z hmem).1])
        rw [hz] at h1z
        simp [rootDatum, datum, typeIILocalDatum, hz, h1z])
      (fun n u => by change ((1 + u.val : ℕ) : ℤ) = _; push_cast; rfl)
      (fun _ _ _ => rfl)
      (fun n u => by
        change rowData.weight rowRadius (rowValue n) (rowTarget n) (1 + u.val) = _
        dsimp only [rowData, rowRadius, rowValue, rowTarget, originalPowerRowWeight, modulus]
        have hf : originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) = fun g => (multNat g : ℝ) :=
          funext hmultPairEq
        rw [hf]; push_cast; rfl)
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
  exact typeII_combine_pair_bound data hs1 hrWt1 hBge positions twist weights m1 m2 A_nat L A rfl
    G floorBad badRoot (fun _ => rfl) hNeq hXeqRho hYpos hY1 hX1 hN1 hrhoLe hrhoUpperPos
    hdefect0 hdefect4 hcLocPos hzetaPos hepsLocPos hCLocPos hCfloorNn hgainPos hgainMain hgainErr hmainDef
    (calc Y ^ (zeta * epsilon_loc / 2)
        = (Y ^ zeta) ^ (epsilon_loc / 2) := by rw [← Real.rpow_mul hYpos.le]; congr 1; ring
      _ = N ^ (epsilon_loc / 2) := by rw [← hNeq]
      _ ≤ (localRadix fixed epsilon_loc N : ℝ) := hQrefLo)
    hE1Z hE9Z hbadRootCard
    (hfloorSum.trans (mul_le_mul_of_nonneg_left hEFZ hCfloorNn))
    hIntBound

/-- Per-branch unconditional Type-II estimate for a single `(k, orderTuple)` branch. -/
private theorem typeII_single_branch_estimate (data : GlobalData)
    {scale c b : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : c ∉ Set.range Int.cast)
    (hb : 0 < b) (hbSmall : b ≤ 1 / 100)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindependent : ∀ a : Fin data.bases.count,
      a ≠ star → ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {d r_an r_wt B : ℕ} (hdEq : d = typeIPowerDegree c) (hrAnEq : r_an = typeIIPowerAnalyticOrder c b)
    (hrWtEq : r_wt = max r_an data.bases.count) (hBEq : B = max (r_wt + 10) (2 * (d + 1) * r_an ^ 2))
    {denom_zeta v₀ : ℝ}
    (hdenomEq : denom_zeta =
      max 100 (max (2 * ((10 * r_an + 3 : ℕ) : ℝ))
        (max (1000 * (B : ℝ) * (weightF r_wt B : ℝ))
          (max (8 * (r_an : ℝ) * (((2 * (d + 1) * r_an : ℕ) : ℝ) * (weightF r_wt B : ℝ) +
                10 * (weightG r_wt B : ℝ)))
            (max (200 * (weightF r_wt B : ℝ) + 1) (10 * ((11 * data.bases.count : ℕ) : ℝ) + 1))))))
    (hv0Pos : 0 < v₀) (hv0Le1 : v₀ ≤ 1)
    (br : TypeIIBranch d r_an) :
    let vSeq := typeIIVSeq c b d r_an r_wt denom_zeta v₀
    let vHigh := vSeq br.1.castSucc
    let vLow := vSeq br.1.succ
    let order := typeIIOrderNat br.2
    let orderFin := typeIIOrderFin br.2
    let s := orderFin ⟨0, Nat.zero_lt_succ d⟩
    ∃ epsilon_br gain_br Cgood_br : ℝ,
      0 < epsilon_br ∧ epsilon_br ≤ 1 ∧ 0 < gain_br ∧ 0 < Cgood_br ∧
      ∀ᶠ Y : ℝ in atTop,
        ∀ (Xreal pairScale : ℝ) (M : ℕ)
          (positions : GlobalPosition data) (twist : Polynomial ℝ) (weights : GlobalDigitWeight data),
          1 ≤ Xreal → 2 ≤ Y → 1 ≤ M →
          Xreal = pairScale * Y → 0 < pairScale →
          Y ^ (b / 2) ≤ pairScale →
          Xreal / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * Xreal →
          1 + b / 2 ≤ Real.log Xreal / Real.log Y →
          Real.log Xreal / Real.log Y ≤ 2 / b →
          (∀ h : Fin (d + 1),
            -vLow ≤ (c - (h.val : ℝ)) * (Real.log Xreal / Real.log Y) - (orderFin h : ℝ) ∧
            (c - (h.val : ℝ)) * (Real.log Xreal / Real.log Y) - (orderFin h : ℝ) ≤ 1 - vHigh) →
          (∀ a, Function.Injective (positions a)) →
          (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon_br) →
          twist.natDegree ≤ data.twistDegree →
          (∀ a j, weights a j 0 = 0) →
          ∃ bad : Finset (ℕ × ℕ),
            (bad.card : ℝ) ≤ (M : ℝ) ^ 2 *
              (16 * (Xreal ^ (-gain_br * carryDefect (data.bases.base star) (weights star referencePosition))) ^ 2) ∧
            ∀ m1 ∈ Finset.Ico M (2 * M), ∀ m2 ∈ Finset.Ico M (2 * M),
              (m1, m2) ∉ bad → ∀ innerInt : SummationInterval Y,
              ‖∑ n ∈ innerInt.indices,
                digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m1 * n) *
                  conj (digitWeightGlobalPhase data (fun x => scale * x.rpow c) positions weights twist (m2 * n))‖ ≤
                Cgood_br * Y *
                  (Xreal ^ (-gain_br * carryDefect (data.bases.base star) (weights star referencePosition))) ^ 2 := by
  dsimp only
  let vSeq := typeIIVSeq c b d r_an r_wt denom_zeta v₀
  let vHigh := vSeq br.1.castSucc
  let vLow := vSeq br.1.succ
  let order := typeIIOrderNat br.2
  let orderFin := typeIIOrderFin br.2
  let s := orderFin ⟨0, Nat.zero_lt_succ d⟩
  obtain ⟨hd1, hdLtC, hcLtD1⟩ := typeIPowerDegree_bounds hc hnonint
  have hfloorC : ⌊c⌋₊ = d := by rw [hdEq, Nat.floor_eq_iff (by linarith)]; exact ⟨hdLtC.le, hcLtD1⟩
  have hrAn4 : 4 ≤ r_an := by rw [hrAnEq]; exact typeIIPowerAnalyticOrder_ge_four c b
  have hrAn2 : 2 ≤ r_an := by omega
  have hrWt1 : 1 ≤ r_wt := by rw [hrWtEq]; omega
  have hBge : r_wt + 10 ≤ B := by rw [hBEq]; exact le_max_left _ _
  have hdenom100 : 100 ≤ denom_zeta := by rw [hdenomEq]; exact le_max_left _ _
  have hdenomPos : 0 < denom_zeta := by linarith
  obtain ⟨hvBounds, _⟩ := typeIIVSeq_bounds_and_strictAnti hc hb (r_an := r_an) (by omega) hrWt1 hdenom100 hv0Pos hv0Le1 (d := d)
  have hvHighPos : 0 < vHigh := (hvBounds br.1.castSucc).1
  have hvHighLe1 : vHigh ≤ 1 := (hvBounds br.1.castSucc).2
  have hs1 : 1 ≤ s := br.2.property.1
  have hsLeR : s ≤ r_an := by
    have := (br.2.1 ⟨0, Nat.zero_lt_succ d⟩).isLt
    dsimp only [s, orderFin, typeIIOrderFin]
    omega
  have hdLeR : d + 2 ≤ r_an := by
    have h1 : 2 * (c + 2) / b ≥ 200 * (c + 2) := by
      rw [ge_iff_le, le_div_iff₀ hb]
      nlinarith only [hbSmall, hc]
    rw [← hdEq] at hdLtC
    have h2 : (d : ℝ) + 2 < 200 * (c + 2) := by linarith [hdLtC, hc]
    have h3 : d + 2 ≤ ⌈2 * (c + 2) / b⌉₊ := by
      exact_mod_cast (show ((d + 2 : ℕ) : ℝ) ≤ (⌈2 * (c + 2) / b⌉₊ : ℝ) by
        push_cast; linarith [Nat.le_ceil (2 * (c + 2) / b), h1, h2])
    rw [hrAnEq, typeIIPowerAnalyticOrder]; omega
  have hCardCoord : Fintype.card (OriginalPowerRowCoordinate (Fin 2) orderFin) ≤ B := by
    have h1 := originalPowerRowCoordinate_card_le (Fin 2) orderFin (fun h => br.2.property.2 h)
    have h2 : s ^ 2 ≤ r_an ^ 2 := Nat.pow_le_pow_left hsLeR 2
    simp only [Fintype.card_fin] at h1
    calc Fintype.card (OriginalPowerRowCoordinate (Fin 2) orderFin)
        ≤ 2 * (d + 1) * s ^ 2 := h1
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
  let tau : ℝ := typeIITauOf b d r_an r_wt vHigh
  have htauPos : 0 < tau := typeIITauOf_pos hb (by omega) hrWt1 hvHighPos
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
  let zeta : ℝ := typeIIZetaOf c b d r_an r_wt denom_zeta vHigh
  have hzetaPos : 0 < zeta := typeIIZetaOf_pos hc hb (by omega) hrWt1 hdenomPos hvHighPos
  have hvLowEq : vLow = zeta / 1000 := rfl
  have hzetaLeV : zeta * denom_zeta ≤ vHigh := by
    dsimp only [zeta, typeIIZetaOf]; rw [div_mul_cancel₀ _ hdenomPos.ne']
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hzetaLeTau : zeta * denom_zeta ≤ tau := by
    dsimp only [zeta, typeIIZetaOf]; rw [div_mul_cancel₀ _ hdenomPos.ne']
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hzetaLeC1 : zeta * denom_zeta ≤ (c - 1) / 2 := by
    dsimp only [zeta, typeIIZetaOf]; rw [div_mul_cancel₀ _ hdenomPos.ne']
    exact min_le_right _ _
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
  have hzetaRow : zeta * ((((2 * (d + 1) * s : ℕ) : ℝ)) * (weightF r_wt B : ℝ) +
      10 * (weightG r_wt B : ℝ)) < tau / (4 * (r_an : ℝ)) := by
    have hd1' : 8 * (r_an : ℝ) * ((((2 * (d + 1) * r_an : ℕ) : ℝ)) * (weightF r_wt B : ℝ) +
        10 * (weightG r_wt B : ℝ)) ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hsr : ((2 * (d + 1) * s : ℕ) : ℝ) ≤ ((2 * (d + 1) * r_an : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left _ hsLeR)
    have hstep1 : zeta * ((((2 * (d + 1) * s : ℕ) : ℝ)) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) ≤
        zeta * ((((2 * (d + 1) * r_an : ℕ) : ℝ)) * (weightF r_wt B : ℝ) + 10 * (weightG r_wt B : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hsr hFPos.le) le_rfl) hzetaPos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r_an : ℝ))]
    nlinarith only [hstep1, hzetaPos, hd1', hzetaLeTau, htauPos]
  have hzetaFreqTau : zeta * (weightF r_wt B : ℝ) ≤ tau / 200 := by
    have hd1' : 200 * (weightF r_wt B : ℝ) + 1 ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    nlinarith only [hzetaPos, hd1', hzetaLeTau]
  have hzetaMod : zeta * ((11 * data.bases.count : ℕ) : ℝ) ≤ tau / 10 := by
    have hd1' : 10 * ((11 * data.bases.count : ℕ) : ℝ) + 1 ≤ denom_zeta := by
      rw [hdenomEq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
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
  let shape : LocalShape := globalLocalShape data s 2 hs1 (Or.inr rfl)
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
  obtain ⟨epsilon_loc, hepsLocPos, hepsLocCap, c_loc, C_loc, N₀, _, hcLocPos, hCLocPos, _, hLocal⟩ :=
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
  let epsilon_br : ℝ := min epsilon_in (zeta / ((d : ℝ) * rhoUpper))
  have hdPosR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hepsBrPos : 0 < epsilon_br := by dsimp only [epsilon_br]; positivity
  have hepsBrLe1 : epsilon_br ≤ 1 := (min_le_left _ _).trans hepsInLt1.le
  have hepsBrD : epsilon_br * (d : ℝ) * rhoUpper ≤ zeta := by
    have h := (le_div_iff₀ (mul_pos hdPosR hrhoUpperPos)).mp (min_le_right epsilon_in (zeta / ((d : ℝ) * rhoUpper)))
    linarith
  let rootExp : ℝ := if s = 1 then 15 * zeta * epsilon_loc else zeta / 4
  have hrootExpPos : 0 < rootExp := by dsimp only [rootExp]; split_ifs <;> positivity
  let errExp : ℝ := min (zeta / rhoUpper)
    (min (rootExp / rhoUpper) (min (gain_taylor / (4 * (r_an : ℝ) * rhoUpper)) ((tau / 20) / rhoUpper)))
  have herrExpPos : 0 < errExp := by dsimp only [errExp]; positivity
  let mainExp : ℝ := c_loc * zeta * epsilon_loc / (2 * rhoUpper)
  have hmainExpPos : 0 < mainExp := by dsimp only [mainExp]; positivity
  let gain_br : ℝ := min (mainExp / 2) (errExp / 8)
  have hgainBrPos : 0 < gain_br := by dsimp only [gain_br]; positivity
  let C_floor : ℝ := (Fintype.card (LocalLabel shape) : ℝ) * originalShiftedPowerCountConstant c r_an
  have hCfloorNn : 0 ≤ C_floor :=
    mul_nonneg (Nat.cast_nonneg _) (originalShiftedPowerCountConstant_pos c r_an).le
  refine ⟨epsilon_br, gain_br, C_loc + 6 + 2 * C_floor, hepsBrPos, hepsBrLe1, hgainBrPos, by linarith, ?_⟩
  -- Gather all eventual `Y` hypotheses for this fixed branch
  have htend : Tendsto (fun Y : ℝ => Y ^ zeta) atTop atTop := tendsto_rpow_atTop hzetaPos
  have hEvGridN := eventually_exists_original_power_grid_and_slopes fixed hepsLocPos
    (powerLocalFixed_heightScale shape star referencePosition windowLen hwin11)
    hindependent (fun label h1 h2 => powerLocalFixed_mem_retained label h1 h2) hepsLocD
  have hEvModN := eventually_originalPowerModulus_bounds fixed hepsLocPos hepsLoc1M
    (powerLocalFixed_heightScale shape star referencePosition windowLen hwin11)
    (targetExp := 1 / 1000000)
    (by
      change (D : ℝ) * epsilon_loc ≤ 1 / 1000000
      have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000000 * (D : ℝ))).mp hepsLocD
      linarith [show 1000000 * ((D : ℝ) * epsilon_loc) = epsilon_loc * (1000000 * (D : ℝ)) by ring])
  have hEvAffN := eventually_powerTypeII_localAffineForm_of_bounds (c := c) (scale := scale)
    (d := d) fixed order
    (by dsimp only [order, typeIIOrderNat]; rw [dif_pos (Nat.zero_lt_succ d)]; rfl)
    (fun h hh => by
      dsimp only [order, typeIIOrderNat]; rw [dif_pos (by omega)]
      have h0 := br.2.property.2 ⟨h, by omega⟩
      change (br.2.1 ⟨h, by omega⟩).val ≤ s - h at h0
      change (br.2.1 ⟨h, by omega⟩).val ≤ s
      omega)
    hepsLocPos (by linarith)
  have hEvBad := eventually_originalPowerPairFamily_bad_density c d (by rw [hdEq]; exact hdLtC)
    (Cbox := 2) (b := b) (zeta := zeta) (F := (weightF r_wt B : ℝ)) (tau := tau)
    (by norm_num) hzetaPos.le hFPos.le htauPos (by linarith [htauB]) hfreqMargin
  have hEvRow := eventually_typeIIPowerRows_budgeted_nonresonance
    (c := c) (scale := scale) (tau := tau) (separation := b / 2)
    (lowerGap := vLow) (modPower := tau / 10) (frequencyPower := zeta * (weightF r_wt B : ℝ))
    hnonint hscale htauPos (by positivity) (by linarith [htauB, hzetaFreqTau])
    (by nlinarith only [hvLowEq, hzetaPos, hdenom100, hzetaLeTau, htauPos])
    (by linarith [htauSixth, hzetaFreqTau])
    d s r_an hs1 hsLeR hrAn2 hFPos.le hzetaPos.le (by linarith [htauKappa]) hzetaRow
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
    (fun h => by have := br.2.property.2 h; dsimp only [orderFin, typeIIOrderFin] at *; omega)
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
      have hgt : gain_taylor ≤ vHigh / 4 := min_le_left _ _
      linarith [hvHighPos])
  have hEvNear := eventually_original_shifted_power_near_integer_count
    (rhoUpper := rhoUpper) (gain := gain_taylor)
    hc hnonint hscale hepsInLt1 hgainTaylorPos r_an hrAn2 (by rw [hfloorC]; omega)
    (by linarith [hcRhoUpperLtR]) (by rw [hfloorC]; exact hepsInCeil)
  have hEvArc := eventually_originalRetainedPower_arc_count
    (rhoUpper := rhoUpper) (gain := gain_taylor) (tau := tau_arc)
    hc hnonint hscale hepsInPos.le hepsInLt1 hetaLt hgainTaylorPos r_an hrAn2 (by rw [hfloorC]; omega)
    hArcRho (by rw [hfloorC]; exact hepsInCeil) htauArcPos le_rfl
  have hEvRootAny := eventually_powerRootTests_bad_count_any fixed hc hnonint hscale
    hvHighPos hzetaPos hzetaV100 hepsLocPos hepsLoc1M hepsLocDeg
    (by nlinarith only [hzetaPos, hdenom100, hzetaLeC1])
    (fun a => by rw [powerLocalFixed_heightScale])
  have hEvMisc := typeII_eventual_Y_misc (scale := scale) (c := c) (rhoUpper := rhoUpper)
    (tau := tau) (zeta := zeta) (gain_taylor := gain_taylor) (tau_arc := tau_arc)
    (epsilon_loc := epsilon_loc) (errExp := errExp) (rootExp := rootExp) (s := s) (r_an := r_an)
    hrhoUpperPos (by omega) htauPos htauSixth hzetaPos hzetaTau100 hepsLocPos hepsLoc1M
    hepsLocArc hgainTaylorPos htauArcPos rfl (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  filter_upwards [htend.eventually (eventually_ge_atTop (N₀ : ℝ)),
    htend.eventually hEvGridN, htend.eventually hEvModN, htend.eventually hEvAffN,
    hEvBad, hEvRow, hEvWeight, hEvTrans, hEvMove, hEvTaylor, hEvNear, hEvArc, hEvRootAny, hEvMisc]
    with Y hN0 hG hM hA hBad hRow hWt hTr hMv hTy hNr hAr hRt hMc
  intro Xreal pairScale M positions twist weights hX1 hYge2 hM1 hXpair hpairPos hMscale
    hXYlo hXYhi hrhoLo hrhoHi hOrdBds hinj hpos htwist hw
  have hYpos : 0 < Y := by linarith
  let firstZ : Finset ℤ := Finset.Ico (M : ℤ) (2 * (M : ℤ))
  have hfirstCard : (firstZ.card : ℝ) ≤ 2 * pairScale := by
    have hcard : firstZ.card = M := by simp [firstZ]; omega
    have hMle : (M : ℝ) ≤ 2 * pairScale := by
      have h1 : (M : ℝ) * Y < 2 * (pairScale * Y) := by rwa [← hXpair]
      nlinarith only [h1, hYpos]
    rw [hcard]; exact hMle
  have hfirstBd : ∀ n ∈ firstZ, (n : ℝ) ∈ Set.Icc (pairScale / 4) (4 * pairScale) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    have h1r : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have h2r : (n : ℝ) < 2 * (M : ℝ) := by exact_mod_cast h2
    have hMlo : pairScale / 4 ≤ (M : ℝ) := by
      have hlo : pairScale * Y / 4 < (M : ℝ) * Y := by rwa [← hXpair]
      nlinarith only [hlo, hYpos]
    have hMhi : 2 * (M : ℝ) ≤ 4 * pairScale := by
      have hhi : (M : ℝ) * Y < 2 * (pairScale * Y) := by rwa [← hXpair]
      nlinarith only [hhi, hYpos]
    exact ⟨hMlo.trans h1r, h2r.le.trans hMhi⟩
  let H : ℕ := ⌊Y ^ (zeta * (weightF r_wt B : ℝ))⌋₊
  have hHleFreq : (H : ℝ) ≤ (Y ^ zeta) ^ (weightF r_wt B : ℝ) := by
    rw [← Real.rpow_mul hYpos.le]; exact Nat.floor_le (by positivity)
  let badZ := originalPowerPairFamilyBad c d pairScale H (Y ^ (-(tau / 10))) firstZ firstZ
  let badNat : Finset (ℕ × ℕ) := badZ.image (fun p => (p.1.toNat, p.2.toNat))
  refine ⟨badNat, ?_, ?_⟩
  · have hbadDens := hBad pairScale H firstZ firstZ hMscale hHleFreq hfirstCard hfirstCard hfirstBd hfirstBd
    have hpairSq : pairScale ^ 2 ≤ 16 * (M : ℝ) ^ 2 := by
      have hMlo : pairScale ≤ 4 * (M : ℝ) := by
        have hlo : pairScale * Y / 4 < (M : ℝ) * Y := by rwa [← hXpair]
        nlinarith only [hlo, hYpos]
      nlinarith only [hMlo, hpairPos]
    have hbadCard : (badNat.card : ℝ) ≤ 16 * (M : ℝ) ^ 2 * Y ^ (-(tau / 20)) := by
      have h1 : (badNat.card : ℝ) ≤ (badZ.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have h2 : (badZ.card : ℝ) ≤ pairScale ^ 2 * Y ^ (-(tau / 20)) := by
        rw [mul_comm]
        exact (div_le_iff₀ (pow_pos hpairPos 2)).mp hbadDens
      calc (badNat.card : ℝ) ≤ pairScale ^ 2 * Y ^ (-(tau / 20)) := h1.trans h2
        _ ≤ (16 * (M : ℝ) ^ 2) * Y ^ (-(tau / 20)) :=
            mul_le_mul_of_nonneg_right hpairSq (Real.rpow_nonneg hYpos.le _)
    have hdefect0 : 0 ≤ carryDefect (data.bases.base star) (weights star referencePosition) :=
      carryDefect_nonneg _ _
    have hdefect4 : carryDefect (data.bases.base star) (weights star referencePosition) ≤ 4 :=
      carryDefect_le_four _ _
    have hYtoE2 : Y ^ (-(tau / 20)) ≤
        (Xreal ^ (-gain_br * carryDefect (data.bases.base star) (weights star referencePosition))) ^ 2 := by
      have hEsq : (Xreal ^ (-gain_br * carryDefect (data.bases.base star) (weights star referencePosition))) ^ 2 =
          Xreal ^ (-(2 * gain_br) * carryDefect (data.bases.base star) (weights star referencePosition)) := by
        rw [Parameters.rpow_nat_power (by linarith)]; congr 1; push_cast; ring
      rw [hEsq]
      have hXeqRho : Xreal = Y ^ (Real.log Xreal / Real.log Y) := by
        rw [Real.rpow_def_of_pos hYpos, show Real.log Y * (Real.log Xreal / Real.log Y) = Real.log Xreal by
          field_simp [(Real.log_pos (by linarith : 1 < Y)).ne']]
        exact (Real.exp_log (by linarith)).symm
      have h1 : Y ^ (-errExp * rhoUpper) ≤ Xreal ^ (-errExp) := by
        rw [hXeqRho, ← Real.rpow_mul hYpos.le]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        nlinarith only [herrExpPos, hrhoHi]
      have h2 : Xreal ^ (-errExp) ≤
          Xreal ^ (-(2 * gain_br) * carryDefect (data.bases.base star) (weights star referencePosition)) :=
        Real.rpow_le_rpow_of_exponent_le hX1
          (by nlinarith only [min_le_right (mainExp / 2) (errExp / 8), hdefect4, hgainBrPos])
      exact (hMc.2.2.2.2.2.2.2.2.2.2.2.trans h1).trans h2
    calc (badNat.card : ℝ)
        ≤ 16 * (M : ℝ) ^ 2 * Y ^ (-(tau / 20)) := hbadCard
      _ ≤ 16 * (M : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_left hYtoE2 (by positivity)
      _ = (M : ℝ) ^ 2 * (16 * _) := by ring
  · intro m1 hm1 m2 hm2 hnotBad innerInt
    have hm1B := Finset.mem_Ico.mp hm1
    have hm2B := Finset.mem_Ico.mp hm2
    have hm1Z : (m1 : ℤ) ∈ firstZ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hm2Z : (m2 : ℤ) ∈ firstZ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hnotBadZ : ((m1 : ℤ), (m2 : ℤ)) ∉ badZ := fun hz =>
      hnotBad (Finset.mem_image.mpr ⟨((m1 : ℤ), (m2 : ℤ)), hz, by simp⟩)
    have hnormNat : ∀ g : Fin 2,
        1 / 4 ≤ normalizedPowerMultiplier Xreal Y (originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) g) ∧
        normalizedPowerMultiplier Xreal Y (originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) g) ≤ 4 := by
      intro g
      rw [normalizedPowerMultiplier_eq_original_ratio _ hYpos hpairPos hXpair]
      have hmem : originalPowerPairMultiplier (m1 : ℤ) (m2 : ℤ) g ∈ Set.Icc (pairScale / 4) (4 * pairScale) := by
        dsimp only [originalPowerPairMultiplier]
        split_ifs
        · exact hfirstBd (m1 : ℤ) hm1Z
        · exact hfirstBd (m2 : ℤ) hm2Z
      exact ⟨(le_div_iff₀ hpairPos).mpr (by linarith [hmem.1]),
        (div_le_iff₀ hpairPos).mpr (by linarith [hmem.2])⟩
    have hYleX : Y ≤ Xreal := by
      have h1 : Y ^ (1 : ℝ) ≤ Y ^ (1 + b / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : Y ^ (1 + b / 2) ≤ Y ^ (Real.log Xreal / Real.log Y) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hrhoLo
      have hXeq : Y ^ (Real.log Xreal / Real.log Y) = Xreal := by
        rw [Real.rpow_def_of_pos hYpos, show Real.log Y * (Real.log Xreal / Real.log Y) = Real.log Xreal by
          field_simp [(Real.log_pos (by linarith : 1 < Y)).ne']]
        exact Real.exp_log (by linarith)
      rw [Real.rpow_one] at h1
      exact h1.trans (h2.trans_eq hXeq)
    have hcRhoR : c * (Real.log Xreal / Real.log Y) ≤ (r_an : ℝ) - 3 :=
      (mul_le_mul_of_nonneg_left hrhoHi (by linarith)).trans hcRhoUpperLtR.le
    exact typeII_single_pair_bound data hscale hc hnonint star referencePosition
      hs1 hsLeR hrAn2 hrWt1 hBge (by rw [hrWtEq]; exact le_max_left _ _) (by rw [hrWtEq]; exact le_max_right _ _)
      order orderFin (by funext h; simp [order, orderFin, typeIIOrderNat, typeIIOrderFin, h.isLt])
      (by dsimp only [order, typeIIOrderNat]; simp [s, orderFin, typeIIOrderFin])
      (fun h hh => by
        dsimp only [order, typeIIOrderNat]; split_ifs with hlt
        · exact br.2.property.2 ⟨h, hlt⟩
        · omega)
      (fun h hh => by
        dsimp only [order, typeIIOrderNat]; split_ifs with hlt
        · have := (br.2.1 ⟨h, hlt⟩).isLt; omega
        · omega)
      hCardCoord shape rfl rfl rfl rfl fixed rfl rfl rfl rfl (fun _ => rfl)
      (fun _ hmem => (Finset.mem_filter.mp hmem).2.1)
      (fun _ hmem => (Finset.mem_filter.mp hmem).2.2)
      hvHighPos htauPos hzetaPos hzetaTau100 hzetaMod hzetaFreqV
      (by linarith [hzetaFreqTau, htauPos])
      le_rfl hrhoUpperPos hetaPos hwinZeta hepsLocPos hepsLocEta
      hcLocPos hCLocPos hepsBrLe1 (min_le_left _ _) hepsBrD rfl
      ((min_le_right _ _).trans (min_le_left _ _))
      hgainBrPos (by linarith [min_le_left (mainExp / 2) (errExp / 8)])
      (by linarith [min_le_right (mainExp / 2) (errExp / 8)])
      rfl rfl hCfloorNn hX1 hYge2 hXpair hpairPos hYleX rfl
      (by linarith) hrhoHi hcRhoR (by linarith)
      (fun h => (hOrdBds h).1) (fun h => (hOrdBds h).2)
      firstZ firstZ (by omega) (by omega) hfirstBd hfirstBd hm1Z hm2Z hnotBadZ hnormNat
      positions hinj hpos twist htwist weights hw innerInt (hLocal _ hN0).2
      hG hM hA hRow hWt hTr hMv hTy hNr hgainTaylorPos hgainTaylorKappa hAr hRt hMc

/-! ### Main unconditional Type-II theorem for nonintegral powers -/

/-- Paper: `master:B` (power case, Type-II branch), `b:digital-estimate`.
Unconditional Type-II arithmetic estimate for nonintegral powers `scale * x ^ c` (`c > 1`). -/
theorem exists_typeII_power_arithmetic_estimate (data : GlobalData)
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c) (hnonint : c ∉ Set.range Int.cast)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindependent : ∀ a : Fin data.bases.count,
      a ≠ star → ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {b : ℝ} (hb : 0 < b) (hbSmall : b ≤ 1 / 100) :
    ∃ epsilon gain C : ℝ,
      0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ 0 < C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ (positions : GlobalPosition data),
          (∀ a, Function.Injective (positions a)) →
          (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
          ∀ (twist : Polynomial ℝ), twist.natDegree ≤ data.twistDegree →
          ∀ (weights : GlobalDigitWeight data), (∀ a j, weights a j 0 = 0) →
          Arithmetic.TypeIIEstimate Xreal (Xreal ^ b)
            (Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition)))
            C (digitWeightGlobalPhase data (fun x => scale * Real.rpow x c) positions weights twist) := by
  let d : ℕ := typeIPowerDegree c
  obtain ⟨_, hdLtC, hcLtD1⟩ := typeIPowerDegree_bounds hc hnonint
  let r_an : ℕ := typeIIPowerAnalyticOrder c b
  have hrAn4 : 4 ≤ r_an := typeIIPowerAnalyticOrder_ge_four c b
  let r_wt : ℕ := max r_an data.bases.count
  let B : ℕ := max (r_wt + 10) (2 * (d + 1) * r_an ^ 2)
  let denom_zeta : ℝ :=
    max 100 (max (2 * ((10 * r_an + 3 : ℕ) : ℝ))
      (max (1000 * (B : ℝ) * (weightF r_wt B : ℝ))
        (max (8 * (r_an : ℝ) * (((2 * (d + 1) * r_an : ℕ) : ℝ) * (weightF r_wt B : ℝ) +
              10 * (weightG r_wt B : ℝ)))
          (max (200 * (weightF r_wt B : ℝ) + 1) (10 * ((11 * data.bases.count : ℕ) : ℝ) + 1)))))
  let v₀ : ℝ := typeIIPowerInitialGap c b
  obtain ⟨hv0Pos, hv0Le1⟩ := typeIIPowerInitialGap_bounds hc hnonint hb hbSmall
  let vSeq := typeIIVSeq c b d r_an r_wt denom_zeta v₀
  have hdenom100 : 100 ≤ denom_zeta := le_max_left _ _
  obtain ⟨hvBounds, hvAnti⟩ :=
    typeIIVSeq_bounds_and_strictAnti hc hb (d := d) (r_an := r_an) (r_wt := r_wt)
      (by omega) (by omega) hdenom100 hv0Pos hv0Le1
  have hbranches := fun br : TypeIIBranch d r_an =>
    typeII_single_branch_estimate data hscale hc hnonint hb hbSmall star referencePosition hindependent
      rfl rfl rfl rfl rfl hv0Pos hv0Le1 br
  choose epsBr gainBr CgoodBr hepsBrPos hepsBrLe1 hgainBrPos hCgoodBrPos hEvBr using hbranches
  have hNonempty : (Finset.univ : Finset (TypeIIBranch d r_an)).Nonempty := by
    let ord0 : TypeIIOrderTuple d r_an :=
      ⟨fun h => if h.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
        by change 1 ≤ 1; exact le_rfl,
        fun h => by by_cases hh : h.val = 0 <;> simp [hh]⟩
    exact ⟨(⟨0, by omega⟩, ord0), Finset.mem_univ _⟩
  let epsilon : ℝ := (Finset.univ.image epsBr).min' (hNonempty.image epsBr)
  let gain : ℝ := (Finset.univ.image gainBr).min' (hNonempty.image gainBr)
  let Cgood : ℝ := (Finset.univ.image CgoodBr).max' (hNonempty.image CgoodBr)
  have hepsPos : 0 < epsilon := by
    obtain ⟨br, _, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hNonempty.image epsBr))
    dsimp only [epsilon]; rw [← hEq]; exact hepsBrPos br
  have hepsLe1 : epsilon ≤ 1 := by
    obtain ⟨br, _⟩ := hNonempty
    exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨br, Finset.mem_univ br, rfl⟩)).trans (hepsBrLe1 br)
  have hgainPos : 0 < gain := by
    obtain ⟨br, _, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hNonempty.image gainBr))
    dsimp only [gain]; rw [← hEq]; exact hgainBrPos br
  have hCgoodPos : 0 < Cgood := by
    obtain ⟨br, _⟩ := hNonempty
    exact (hCgoodBrPos br).trans_le (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨br, Finset.mem_univ br, rfl⟩))
  have hepsLeBr : ∀ br, epsilon ≤ epsBr br := fun br =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨br, Finset.mem_univ br, rfl⟩)
  have hgainLeBr : ∀ br, gain ≤ gainBr br := fun br =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨br, Finset.mem_univ br, rfl⟩)
  have hCgoodLeBr : ∀ br, CgoodBr br ≤ Cgood := fun br =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨br, Finset.mem_univ br, rfl⟩)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (eventually_all.mpr hEvBr)
  refine ⟨epsilon, gain, Cgood + 16, hepsPos, hepsLe1, hgainPos, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < b / 2 by positivity)).eventually (eventually_ge_atTop (16 : ℝ)),
    (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop (4 * max Y₀ 2))]
    with Xreal hX1 hXb2 hXb
  intro positions hinj hpos twist htwist weights hw
  have hXpos : 0 < Xreal := by linarith
  let E : ℝ := Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition))
  apply Transfer.typeIIEstimate_of_original_pair_bounds
    (digitWeightGlobalPhase data (fun x => scale * Real.rpow x c) positions weights twist)
    (Real.rpow_nonneg hXpos.le _) hCgoodPos.le (by norm_num : (0 : ℝ) ≤ 16)
    (norm_digitWeightGlobalPhase_le_one data _ positions weights twist)
  intro interval M Y hM1 hY1 hMU hYU hXYlo hXYhi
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
    have hXbLeY : Xreal ^ (b / 2) ≤ (Y : ℝ) := by
      have hsq : Xreal ^ (b / 2) * Xreal ^ (b / 2) = Xreal ^ b := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      have : 4 * Xreal ^ (b / 2) ≤ Xreal ^ b := by nlinarith only [hXb2, hsq, Real.rpow_nonneg hXpos.le (b / 2)]
      linarith [hBox.2.2.1, this]
    have hXlePow : Xreal ≤ (Y : ℝ) ^ (2 / b) := by
      calc Xreal = Xreal ^ (1 : ℝ) := (Real.rpow_one Xreal).symm
        _ = Xreal ^ ((b / 2) * (2 / b)) := by congr 1; field_simp [hb.ne']
        _ = (Xreal ^ (b / 2)) ^ (2 / b) := Real.rpow_mul hXpos.le _ _
        _ ≤ (Y : ℝ) ^ (2 / b) := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hXbLeY (by positivity)
    have hlog := Real.log_le_log hXpos hXlePow
    rw [Real.log_rpow hYpos] at hlog
    linarith
  have hrhoGe1 : 1 ≤ rho := by linarith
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
  let ordSel : TypeIIOrderTuple d r_an :=
    ⟨fun h => ⟨localPowerDegree d vSeq hvAnti c rho h.val,
        by
          have h1 := (hDegFam.2.2 h.val (by omega)).2
          have h2 := hDegFam.2.1
          omega⟩,
      hDegFam.1, fun h => (hDegFam.2.2 h.val (by omega)).2⟩
  let br : TypeIIBranch d r_an := (kSel, ordSel)
  have hposBr : ∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsBr br := fun a j =>
    (hpos a j).trans (Real.rpow_le_rpow_of_exponent_le hX1 (hepsLeBr br))
  obtain ⟨bad, hbadCard, hgood⟩ :=
    hY₀ (Y : ℝ) hYgeY0 br Xreal pairScale M positions twist weights
      hX1 hYge2 hM1 hXpair hpairPos hMscale hXYlo hXYhi hrhoLo hrhoHi
      (fun h => (hDegFam.2.2 h.val (by omega)).1)
      hinj hposBr htwist hw
  have hEmono : Xreal ^ (-gainBr br * carryDefect (data.bases.base star) (weights star referencePosition)) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by
      have hd0 : 0 ≤ carryDefect (data.bases.base star) (weights star referencePosition) :=
        carryDefect_nonneg _ _
      nlinarith only [hgainLeBr br, hd0])
  have hEsqMono :
      (Xreal ^ (-gainBr br * carryDefect (data.bases.base star) (weights star referencePosition))) ^ 2 ≤ E ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hXpos.le _) hEmono 2
  refine ⟨bad, hbadCard.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEsqMono (by norm_num)) (by positivity)), ?_⟩
  intro m1 hm1 m2 hm2 hnot innerInt
  exact (hgood m1 hm1 m2 hm2 hnot innerInt).trans (by
    have h1 : CgoodBr br * (Y : ℝ) ≤ Cgood * (Y : ℝ) :=
      mul_le_mul_of_nonneg_right (hCgoodLeBr br) hYpos.le
    exact mul_le_mul h1 hEsqMono (sq_nonneg _) (by positivity))

end GelfondSarnak.PowerTransfer
