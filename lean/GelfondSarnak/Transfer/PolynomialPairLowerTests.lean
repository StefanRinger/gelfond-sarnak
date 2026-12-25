module

public import GelfondSarnak.Transfer.PolynomialPairData
public import GelfondSarnak.Transfer.PolynomialRows.Slopes.ActualLowerTests
public import GelfondSarnak.Transfer.OriginalIntervalMass

@[expose] public section

/-! # The genuine constraint law supplies the original polynomial pair tests

The same row values, constraint weight, positive drawing coordinate and
derivative slope are used throughout. The auxiliary row degree is independent
of the exact polynomial degree. The original outer mass is never conditioned
on the success of a lower test.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters Filter Drawing

/-- Paper: b:sp-avoid, b:sp-marg, b:sp-mix, b:sp-trans. The actual constraint-weight law gives the
unchanged local slope tests on the original center/draw measure. The only phase hypothesis is linear
avoidance for the explicitly selected original polynomial coefficients. Zero-mass centers require no
row tests or artificial normalization. -/
theorem eventually_polynomial_pair_slope_tests {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {κ : Type*} [Fintype κ] (order : κ → ℕ) (cutoff B : ℕ)
    (hcutoff : shape.degree ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (horderPos : ∀ a, 1 ≤ order a) (horder : ∀ a, order a ≤ cutoff)
    (hcount : ∑ a, order a ≤ B) {tau zeta : ℝ}
    (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (denominator D M R : ℕ) (hdenominator : 1 ≤ denominator)
        (hD : 1 ≤ D) (hM : 1 ≤ M) (hR : 1 ≤ R) (hMD : M ∣ D ^ 2),
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega cutoff ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) →
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta)) (H : ℕ),
      2 ≤ localRadix fixed (localEpsilon fixed) (Y ^ zeta) →
      (localRadix fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤
        (Y ^ zeta) ^ (rowOmega cutoff ^ 4) →
      (∀ a, grid.lowerHeight a ≤ H) →
      576 * (Fintype.card (LocalLabel shape) : ℝ) * H ≤ fixed.badBound →
      ∀ (K : ℕ) (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n),
      (∑ n, outer n) ≤ 2 →
      ∀ (P : ℝ[X]) (hP : P.natDegree = shape.degree)
        (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
        (position : LocalLabel shape → ℝ) (center : Fin K → ℤ)
        (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree)
        (value : Fin K → κ → ℝ),
      (∀ n, 0 < outer n → RowNonresonance (value n)
        ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau))) →
      let U := ⌊Y ^ (2 * tau)⌋₊
      let b := constraintDenominator cutoff denominator
      let coordinates := constraintCoordinates order cutoff denominator D M
        hdenominator hD hM horder hMD
      let radius := constraintRadius order cutoff (Y ^ zeta)
      ∀ (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u),
      (∀ n u, 0 < outer n → weight n u =
        coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)) →
      (∀ n, 0 < outer n →
        ∀ i : lowerTestFamily H (localRadix fixed (localEpsilon fixed) (Y ^ zeta))
          (fun label : LocalLabel shape => grid.lowerHeight label.2.1) (LocalNear grid),
        ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega cutoff) →
          LinearRowAvoidance (value n)
            (fun a => linearConstraintMultiplier cutoff denominator (order a))
            ((Y ^ zeta) ^ (40 * (weightG cutoff B : ℝ)))
            ((z : ℝ) * selectedSlopeBeta shape.degree (P.coeff shape.degree)
              (fun label : LocalLabel shape => multiplier label.1) position b D
              (fun label height => (localBaseRadix fixed (localEpsilon fixed)
                (Y ^ zeta) label.2.1 : ℝ) ^ height)
              fixed.reference grid.targetModulus i.val)
            (Y ^ (-(3 * tau / 2)))) →
      LocalSlopeTests grid
        (originalPairData outer houter weight hweight
          (polynomialPairDatum shape P hP multiplier hmultiplier position center b D R
            (Nat.one_le_pow _ _ hdenominator) hD hR twist htwist))
        (originalPairSlopes (Y ^ zeta)
          (polynomialPairSlope shape P multiplier position center b D (Y ^ zeta))) := by
  have hr : 1 ≤ cutoff := by omega
  have hG : (0 : ℝ) < weightG cutoff B := by
    exact_mod_cast (show 0 < weightG cutoff B from lt_of_lt_of_le Nat.zero_lt_one (weight_parameters_pos hr hB).2.1)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_floor_rpow_bounds (show 0 < 2 * tau by positivity),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_const_mul_rpow_le 4 (show -(10 * (weightG cutoff B : ℝ)) < 0 by linarith)),
    eventually_actual_polynomial_lower_tests order shape.degree cutoff B hs hcutoff hB
      horderPos horder hcount htau hzeta hsmall,
    eventually_paper_constraint_means order cutoff B hr hB horderPos horder hcount htau hzeta hsmall]
    with Y hY hU herror htests hmeans
  intro denominator D M R hdenominator hD hM hR hMD hdenomHeight hDheight
    grid H hQ hQheight hheight hconstant K outer houter houterMass P hP
    multiplier hmultiplier position center twist htwist value hvalue
  dsimp only
  intro weight hweight hweightEq havoid
  let U := ⌊Y ^ (2 * tau)⌋₊
  let N := Y ^ zeta
  let b := constraintDenominator cutoff denominator
  let coordinates := constraintCoordinates order cutoff denominator D M
    hdenominator hD hM horder hMD
  let radius := constraintRadius order cutoff N
  let modulus := fun (label : LocalLabel shape) (height : ℕ) =>
    (localBaseRadix fixed (localEpsilon fixed) N label.2.1 : ℝ) ^ height
  let slope := fun (n : Fin K) (u : Fin U) =>
    originalSlopePolynomial P (fun label : LocalLabel shape => multiplier label.1)
      position (center n : ℝ) b D (((1 : ℤ) + u.val : ℤ) : ℝ)
  let badSet := fun n : Fin K =>
    lowerSlopeBadSet H (localRadix fixed (localEpsilon fixed) N)
      (localOuterLength N) (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
      (LocalNear grid) (slope n) modulus fixed.reference grid.targetModulus 0
  let event := fun (n : Fin K) (u : Fin U) (x : Fin (localOuterLength N)) =>
    (u, x) ∈ badSet n
  have hN : 1 ≤ N := Real.one_le_rpow hY hzeta.le
  have hZ : 0 < localOuterLength N := by
    simpa only [localOuterLength, Int.floor_toNat] using Nat.floor_pos.mpr (one_le_pow₀ hN (n := 2))
  letI : Nonempty (Fin U) := ⟨⟨0,hU.1⟩⟩
  letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hZ⟩⟩
  have hmean (n : Fin K) (hn : 0 < outer n) :
      ‖intervalMean 1 U
        (fun u => (coordinates.weight radius (value n) (fun _ => 0) u : ℂ)) - 1‖ ≤ 1 / 2 := by
    have hm := (hmeans denominator D M hdenominator hD hM hMD hdenomHeight hDheight
      (value n) (hvalue n hn) (fun _ => 0) 1).1
    apply hm.trans
    have he := herror
    simp only [Real.rpow_zero] at he
    calc
      2 * (Y ^ zeta) ^ (-(10 * (weightG cutoff B : ℝ))) =
          (4 * (Y ^ zeta) ^ (-(10 * (weightG cutoff B : ℝ)))) / 2 := by ring
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right he (by norm_num)
  have hweightFun (n : Fin K) (hn : 0 < outer n) :
      weight n = intervalWeight 1 U (coordinates.weight radius (value n) (fun _ => 0)) := by
    funext u
    exact hweightEq n u hn
  have hsum (n : Fin K) (hn : 0 < outer n) : 0 < ∑ u, weight n u := by
    rw [hweightFun n hn]
    exact intervalWeight_mass_pos 1 hU.1 _ (hmean n hn)
  have hmeanUpper (n : Fin K) (hn : 0 < outer n) : weightMean (weight n) ≤ 2 := by
    rw [hweightFun n hn]
    exact (intervalWeight_mean_le_one_add 1 U _ (hmean n hn)).trans (by norm_num)
  have hex (n : Fin K) : ∃ law : FiniteLaw (Fin U), 0 < outer n →
      (∀ u, law.weight u = weight n u / ∑ j, weight n j) ∧
      (law.prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
        (fun p => if event n p.1 p.2 then 1 else 0) ≤
          144 * (Fintype.card (LocalLabel shape) : ℝ) * H /
            (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
      ∀ u x, ¬ event n u x →
        OriginalLowerTests (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
          (LocalNear grid) (localRadix fixed (localEpsilon fixed) N)
          (polynomialPairSlope shape P multiplier position center b D N n u x)
          modulus fixed.reference grid.targetModulus := by
    by_cases hn : 0 < outer n
    · obtain ⟨law, hlaw, htests⟩ := htests denominator D M hdenominator hD hM hMD
        hdenomHeight hDheight (value n) (hvalue n hn) (fun _ => 0) 1
      have hZ' : 0 < ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊ := by
        simpa only [Real.rpow_two, localOuterLength, N, Int.floor_toNat] using hZ
      have hresult := htests (LocalLabel shape) H (localRadix fixed (localEpsilon fixed) N)
        hQ hQheight (fun label => grid.lowerHeight label.2.1) (LocalNear grid)
        (fun label => hheight label.2.1) P hP.le
        (fun label => multiplier label.1) position (center n : ℝ) b
        modulus fixed.reference grid.targetModulus (havoid n hn) hZ' 0
      let resultAtLength (Z : ℕ) : Prop :=
        ∀ hpositive : 0 < Z,
          letI : Nonempty (Fin Z) := ⟨⟨0, hpositive⟩⟩
          (law.prod (FiniteLaw.uniform (Fin Z))).real
            (fun p => if p ∈ lowerSlopeBadSet H (localRadix fixed (localEpsilon fixed) N)
              Z (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
              (LocalNear grid) (slope n) modulus fixed.reference grid.targetModulus 0 then 1 else 0) ≤
                144 * (Fintype.card (LocalLabel shape) : ℝ) * H /
                  (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
          ∀ p : Fin U × Fin Z,
            p ∉ lowerSlopeBadSet H (localRadix fixed (localEpsilon fixed) N)
              Z (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
              (LocalNear grid) (slope n) modulus fixed.reference grid.targetModulus 0 →
            OriginalLowerTests (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
              (LocalNear grid) (localRadix fixed (localEpsilon fixed) N)
              (fun label => (slope n p.1 label).eval (((0 : ℤ) + p.2.val : ℤ) : ℝ))
              modulus fixed.reference grid.targetModulus
      have hresultAll : resultAtLength ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊ := by
        intro hpositive
        exact hresult
      have hlength : ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊ = localOuterLength N := by
        simp only [localOuterLength, N, Real.rpow_two, Int.floor_toNat]
      have hresultLocal : resultAtLength (localOuterLength N) :=
        hlength ▸ hresultAll
      have hnormalized :
          (law.prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
            (fun p => if p ∈ badSet n then 1 else 0) ≤
              144 * (Fintype.card (LocalLabel shape) : ℝ) * H /
                (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
          ∀ p : Fin U × Fin (localOuterLength N), p ∉ badSet n →
            OriginalLowerTests (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
              (LocalNear grid) (localRadix fixed (localEpsilon fixed) N)
              (fun label => (slope n p.1 label).eval (((0 : ℤ) + p.2.val : ℤ) : ℝ))
              modulus fixed.reference grid.targetModulus := by
        exact hresultLocal hZ
      refine ⟨law, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro u
        rw [hlaw]
        congr 1
        · exact (hweightEq n u hn).symm
        · apply Finset.sum_congr rfl
          intro j _
          exact (hweightEq n j hn).symm
      · apply le_trans ?_ hnormalized.1
        apply le_of_eq
        apply congrArg (law.prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
        funext p
        rcases p with ⟨u, x⟩
        by_cases hp : (u, x) ∈ badSet n <;> simp only [event, hp, ite_true, ite_false]
      · intro u x hx
        have hg := hnormalized.2 (u, x) hx
        convert hg using 1
        funext label
        exact (polynomialPairSlope_original_eval shape P multiplier position center b D N n u x label).symm
    · exact ⟨FiniteLaw.uniform (Fin U), fun h => (hn h).elim⟩
  choose law hlaw using hex
  apply originalPairData_slope_tests_on_support grid outer houter weight hweight
    (polynomialPairDatum shape P hP multiplier hmultiplier position center b D R
      (Nat.one_le_pow _ _ hdenominator) hD hR twist htwist)
    (polynomialPairSlope shape P multiplier position center b D N)
    hU.1 hZ hsum hmeanUpper law (fun n hn => (hlaw n hn).1) event
    (errorConstant := 144 * (Fintype.card (LocalLabel shape) : ℝ) * H)
    (budget := 2) (by positivity) houterMass
  · convert hconstant using 1 <;> ring
  · intro n hn
    apply le_trans ?_ (hlaw n hn).2.1
    apply le_of_eq
    apply congrArg ((law n).prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
    funext p
    by_cases hp : event n p.1 p.2 <;> simp only [hp, ite_true, ite_false]
  · intro n u hn _ x hx
    exact (hlaw n hn).2.2 u x hx

end GelfondSarnak.Transfer
