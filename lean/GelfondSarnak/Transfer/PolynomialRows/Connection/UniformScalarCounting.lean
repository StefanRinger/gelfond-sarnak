module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.UniformScalarCoefficient
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarGoodSet

@[expose] public section

/-! # The uniform original scalar event

The rational coefficient union, the concrete finite family and the original two-term phase are
separate steps of the proof. The final statement then inserts the actual static numerators. This
preserves the original event, its law and the threshold order while keeping dependent finite-index
normalization local to each layer.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
universe u v

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Filter Parameters TestGeometry

set_option maxHeartbeats 600000 in
/-- The uniform rational coefficient range is inserted into the unchanged scalar union. -/
private theorem eventually_uniform_original_rational_scalar_union_aux {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation leadingLower : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega degree lambda separation ^ 4 / 100) →
      ∀ (ι : Type u) [Fintype ι] (κ : Type v) [Fintype κ],
      ∀ (L : ℕ) (hL : 0 < L) (A : ℤ),
      N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      ∀ (outer : FiniteLaw ι) (order : κ → ℕ) (numerator : κ → ι → ℤ)
        (constant : κ → ι → ℝ) (clearing : κ → ℕ) (R : ℕ) (countConstant : ℝ),
      1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      (∀ j, 1 ≤ order j ∧ order j ≤ degree) →
      (∀ j, 1 ≤ clearing j ∧ (clearing j : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 3)) →
      (∀ j i, |(numerator j i : ℝ) / R| ≤ 2 * N ^ (-(5 * testAlpha degree lambda / 2))) →
      (Fintype.card κ : ℝ) ≤ countConstant * N ^ (20 * testOmega degree lambda separation) →
      letI : NeZero L := ⟨hL.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin L))).real
        (fun p => if ∃ j, numerator j p.1 ≠ 0 ∧
          circleNorm (((numerator j p.1 : ℝ) / R * clearing j * leading) *
            (((A + p.2.val : ℤ) : ℝ)) ^ order j + constant j p.1) < N ^ (-2 : ℝ)
            then 1 else 0) ≤
          7 * countConstant * N ^ (-(30 * testOmega degree lambda separation)) := by
  filter_upwards [eventually_multibase_scalar_union hdegree baseCount hlambda hlambda1 hsep,
    eventually_uniform_multibase_rational_scalar_coefficient hdegree hlambda hlambda1 hsep hleadingLower]
    with N hunion hcoefficient
  intro leading hleadingLow hleadingHigh ι _ κ _ L hL A hLheight outer order numerator constant clearing R countConstant
    hR hRheight horder hclearing hnumerator hcard
  letI : NeZero L := ⟨hL.ne'⟩
  have result := hunion ι κ L hL A hLheight outer order (fun j i => numerator j i ≠ 0)
    (fun j i => (numerator j i : ℝ) / R * clearing j * leading) constant countConstant
    horder (fun j i hn => hcoefficient leading hleadingLow hleadingHigh (numerator j i) R (clearing j) hn hR hRheight
      (hclearing j).1 (hclearing j).2 (hnumerator j i)) hcard
  convert result using 1
  congr 1
  funext p
  split_ifs <;> rfl

set_option maxHeartbeats 600000 in
/-- The actual clearing and signed-frequency population has its original cardinality bound. -/
private theorem eventually_uniform_actual_lower_scalar_family_aux {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation leadingLower : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega degree lambda separation ^ 4 / 100) →
      ∀ (ι : Type u) [Fintype ι] (Label : Type v) [Fintype Label],
      ∀ (H Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4) →
      ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop),
      let family := lowerTestFamily H Q lowerHeight near
      let Index := ScalarExpandedIndex ↥family
        ⌊N ^ (testOmega degree lambda separation ^ 3)⌋₊
        ⌊N ^ (10 * testOmega degree lambda separation)⌋₊
      ∀ (L : ℕ) (hL : 0 < L) (A : ℤ),
        N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      ∀ (outer : FiniteLaw ι) (order : ↥family → ℕ)
        (numerator : Index → ι → ℤ) (constant : Index → ι → ℝ) (R : ℕ),
      1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      (∀ j, 1 ≤ order j ∧ order j ≤ degree) →
      (∀ j i, |(numerator j i : ℝ) / R| ≤ 2 * N ^ (-(5 * testAlpha degree lambda / 2))) →
      letI : NeZero L := ⟨hL.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin L))).real
        (fun p => if ∃ j : Index, numerator j p.1 ≠ 0 ∧
          circleNorm (((numerator j p.1 : ℝ) / R * (j.2.1.val + 1 : ℕ) * leading) *
            (((A + p.2.val : ℤ) : ℝ)) ^ order j.1 + constant j p.1) < N ^ (-2 : ℝ)
            then 1 else 0) ≤
          252 * (Fintype.card Label : ℝ) * H * N ^ (-(30 * testOmega degree lambda separation)) := by
  have ho := testOmega_bounds hdegree hlambda hlambda1 hsep
  have ha := (testAlpha_bounds hdegree hlambda hlambda1).2
  have hr := testRho_small hdegree hlambda hlambda1
  have hn := (testNu_bounds hdegree hlambda hsep).2.1
  have homegaSmall : testOmega degree lambda separation ≤ 1 / 100 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_uniform_original_rational_scalar_union_aux hdegree baseCount hlambda hlambda1 hsep hleadingLower]
    with N hN htests
  intro leading hleadingLow hleadingHigh ι _ Label _ H Q hQ hQheight lowerHeight near family Index L hL A hLheight outer
    order numerator constant R hR hRheight horder hnumerator
  letI : NeZero L := ⟨hL.ne'⟩
  have hcard := actual_scalar_test_family_card hN ho.1 homegaSmall H Q hQ hQheight lowerHeight near
  have result := htests leading hleadingLow hleadingHigh ι Index L hL A hLheight outer (fun j => order j.1)
    numerator constant (fun j => j.2.1.val + 1) R (36 * (Fintype.card Label : ℝ) * H)
    hR hRheight (fun j => horder j.1)
    (fun j => scalarExpandedIndex_clearing_bound (zero_le_one.trans hN) j) hnumerator hcard
  convert result using 1 <;> ring

set_option maxHeartbeats 600000 in
/-- The two original scalar contributions retain the same first marginal and second multiplier. -/
private theorem eventually_uniform_actual_twoTerm_scalar_family_aux {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation leadingLower : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega degree lambda separation ^ 4 / 100) →
      ∀ (ι : Type u) [Fintype ι] (Label : Type v) [Fintype Label],
      ∀ (H Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4) →
      ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop),
      let family := lowerTestFamily H Q lowerHeight near
      let Index := ScalarExpandedIndex ↥family
        ⌊N ^ (testOmega degree lambda separation ^ 3)⌋₊
        ⌊N ^ (10 * testOmega degree lambda separation)⌋₊
      ∀ (L : ℕ) (hL : 0 < L) (A : ℤ),
        N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      ∀ (outer : FiniteLaw ι) (order : ↥family → ℕ) (sameGroup : ↥family → Bool)
        (leftNumerator rightNumerator : Index → ι → ℤ) (firstMultiplier : ι → ℝ) (R : ℕ),
      1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      (∀ j, 1 ≤ order j ∧ order j ≤ degree) →
      (∀ j i, |(leftNumerator j i : ℝ) / R| ≤ N ^ (-(5 * testAlpha degree lambda / 2))) →
      (∀ j i, |(rightNumerator j i : ℝ) / R| ≤ N ^ (-(5 * testAlpha degree lambda / 2))) →
      letI : NeZero L := ⟨hL.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin L))).real
        (fun p => if ∃ j : Index,
          referenceScalarNumerator (sameGroup j.1) (leftNumerator j p.1) (rightNumerator j p.1) ≠ 0 ∧
          circleNorm (twoTermScalar (sameGroup j.1) (leftNumerator j p.1) (rightNumerator j p.1)
            R (j.2.1.val + 1) leading (firstMultiplier p.1) (((A + p.2.val : ℤ) : ℝ)) (order j.1)) < N ^ (-2 : ℝ)
            then 1 else 0) ≤
          252 * (Fintype.card Label : ℝ) * H * N ^ (-(30 * testOmega degree lambda separation)) := by
  filter_upwards [eventually_uniform_actual_lower_scalar_family_aux hdegree baseCount hlambda hlambda1 hsep hleadingLower]
    with N htests
  intro leading hleadingLow hleadingHigh ι _ Label _ H Q hQ hQheight lowerHeight near family Index L hL A hLheight outer
    order sameGroup leftNumerator rightNumerator firstMultiplier R hR hRheight horder hleft hright
  letI : NeZero L := ⟨hL.ne'⟩
  have hnum (j : Index) (i : ι) :
      |(referenceScalarNumerator (sameGroup j.1) (leftNumerator j i) (rightNumerator j i) : ℝ) / R| ≤
        2 * N ^ (-(5 * testAlpha degree lambda / 2)) := by
    exact (referenceScalarNumerator_mass (sameGroup j.1) (leftNumerator j i) (rightNumerator j i) R).trans
      ((add_le_add (hleft j i) (hright j i)).trans_eq (two_mul _).symm)
  have result := htests leading hleadingLow hleadingHigh ι Label H Q hQ hQheight lowerHeight near L hL A hLheight outer order
    (fun j i => referenceScalarNumerator (sameGroup j.1) (leftNumerator j i) (rightNumerator j i))
    (fun j i => referenceScalarConstant (sameGroup j.1) (leftNumerator j i) R (j.2.1.val + 1)
      leading (firstMultiplier i) (order j.1)) R hR hRheight horder hnum
  simpa only [twoTermScalar_eq] using result

set_option maxHeartbeats 1000000 in
/-- Paper: b:glob-coefficient-uniformity, b:sp-scalar. The original
three-branch scalar event has its original power-density bound uniformly
in the subsequently chosen leading coefficient. All finite spaces,
original multiplier readers and row-independent numerator data remain
after the same scale threshold. -/
theorem eventually_uniform_staticScalar_bad_bound {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation leadingLower : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega degree lambda separation ^ 4 / 100) →
      ∀ (ι : Type u) [Fintype ι] (Label : Type v) [Fintype Label],
      ∀ (H Q R Deltastar : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4) →
      1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
        (sameGroup : Label → Bool) (position : Label → ℤ) (reference : Label)
        (modulus : Label → ℕ → ℝ) (target rho : ℝ) (Delta : Label → ℕ → ℕ),
      |(Deltastar : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda)) →
      (∀ i : lowerTestFamily H Q lowerHeight near,
        |((position i.val.label - position reference : ℤ) : ℝ)| ≤ N ^ (testOmega degree lambda separation ^ 4) ∧
        ((Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2) →
          |(Delta i.val.label i.val.height : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda))) ∧
        (¬ (Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2) →
          |((R / Nat.gcd R (Delta i.val.label i.val.height) : ℕ) : ℝ) * Deltastar / R| ≤
            Q * N ^ (-(3 * testAlpha degree lambda)))) →
      ∀ (L : ℕ) (hL : 0 < L) (A : ℤ), N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      ∀ (outer : FiniteLaw ι) (firstMultiplier : ι → ℝ),
      letI : NeZero L := ⟨hL.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin L))).real
        (fun pair => if staticScalarBad degree H Q N (testOmega degree lambda separation) rho
          lowerHeight near sameGroup position reference modulus target R Deltastar Delta leading
          (firstMultiplier pair.1) (((A + pair.2.val : ℤ) : ℝ)) then 1 else 0) ≤
        252 * (Fintype.card Label : ℝ) * H * N ^ (-(30 * testOmega degree lambda separation)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_uniform_actual_twoTerm_scalar_family_aux hdegree baseCount hlambda hlambda1 hsep hleadingLower,
    eventually_staticScalar_bounds hdegree hlambda hlambda1 hsep] with N hN hcount hsize
  intro leading hleadingLow hleadingHigh ι _ Label _ H Q R Deltastar hQ hQheight hR hRheight lowerHeight near sameGroup position
    reference modulus target rho Delta hstar hgeometry L hL A hLheight outer firstMultiplier
  letI : NeZero L := ⟨hL.ne'⟩
  let family := lowerTestFamily H Q lowerHeight near
  let Index := ScalarExpandedIndex ↥family ⌊N ^ (testOmega degree lambda separation ^ 3)⌋₊
    ⌊N ^ (10 * testOmega degree lambda separation)⌋₊
  have hb (j : Index) := hsize Label H Q R Deltastar hQ hQheight lowerHeight near
    sameGroup position reference modulus target rho Delta hstar j.1 (scalarIndexFrequency j.2.2)
    (scalarIndexFrequency_real_bound hN j.2.2) (hgeometry j.1).1
    (hgeometry j.1).2.1 (hgeometry j.1).2.2
  have result := hcount leading hleadingLow hleadingHigh ι Label H Q hQ hQheight lowerHeight near L hL A hLheight outer
    (fun i : ↥family => staticScalarOrder degree sameGroup modulus target i.val)
    (fun i : ↥family => staticScalarSameGroup sameGroup modulus target N rho Delta i.val)
    (fun (j : Index) (_ : ι) => staticScalarLeft degree sameGroup position reference modulus target N rho R Deltastar Delta
      j.1.val (scalarIndexFrequency j.2.2))
    (fun (j : Index) (_ : ι) => staticScalarRight degree sameGroup modulus target N rho Deltastar Delta
      j.1.val (scalarIndexFrequency j.2.2)) firstMultiplier R hR hRheight
    (fun i => staticScalarOrder_bounds hdegree sameGroup modulus target i.val)
    (fun j _ => (hb j).1) (fun j _ => (hb j).2)
  convert result using 1
  congr 1
  funext p
  unfold staticScalarBad
  split_ifs <;> rfl

end
end GelfondSarnak.Transfer.PolynomialRows.Connection
