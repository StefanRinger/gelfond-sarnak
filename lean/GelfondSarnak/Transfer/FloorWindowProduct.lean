module

public import GelfondSarnak.Transfer.InactiveChannels

@[expose] public section

/-!
# Real floors remain inside the original local window product

The exact finite window expansion applies to every weight, including inactive
ones. Thus no fractional-part correction is moved to the outer data amplitude.
The nonnegativity and upper truncation hypotheses are stated explicitly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexConjugate

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Polynomial Targets

/-- Paper: def:window-product, b:sp-pol. The original nonnegative floor is unchanged by a
sufficiently long truncation. -/
theorem integerRemainder_eq_toNat_of_bounds (Q m : ℕ) (z : ℤ)
    (hz : 0 ≤ z) (hupper : z < (Q : ℤ) ^ m) :
    integerRemainder Q m z = z.toNat := by
  simp only [integerRemainder, Int.emod_eq_of_lt hz hupper]

/-- Paper: def:window-product, b:sp-pol. Finite original windows recover the genuine real-floor
character on its full nonnegative domain. -/
theorem digitWindow_product_of_floor_bounds {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (w : ℕ → ℝ) (hw : w 0 = 0) (m : ℕ) (y : ℝ)
    (hnonneg : 0 ≤ Int.floor y) (hupper : Int.floor y < ((q ^ b : ℕ) : ℤ) ^ m) :
    (∏ h ∈ Finset.range m, digitWindow q (q ^ b) w
      (y / ((q ^ b : ℕ) : ℝ) ^ (h + 1))) =
      digitCharacter q w (Int.floor y).toNat := by
  rw [digitWindow_product hq hb w hw,
    integerRemainder_eq_toNat_of_bounds _ _ _ hnonneg hupper]

/-- Paper: def:window-product, b:sp-pol. The positive height convention in the local window theorem is the same
exact floor expansion. -/
theorem digitWindow_product_Icc_of_floor_bounds {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (w : ℕ → ℝ) (hw : w 0 = 0) (m : ℕ) (y : ℝ)
    (hnonneg : 0 ≤ Int.floor y) (hupper : Int.floor y < ((q ^ b : ℕ) : ℤ) ^ m) :
    (∏ h ∈ Finset.Icc 1 m, digitWindow q (q ^ b) w
      (y / ((q ^ b : ℕ) : ℝ) ^ h)) =
      digitCharacter q w (Int.floor y).toNat := by
  have hinterval : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hinterval, Finset.prod_Ico_eq_prod_range]
  simpa only [Nat.add_sub_cancel, Nat.add_comm 1] using
    digitWindow_product_of_floor_bounds hq hb w hw m y hnonneg hupper

/-- Paper: b:sp-trans, b:sp-pol. Every original group sign is preserved by the exact floor-to-window
expansion. -/
theorem signed_digitWindow_product_Icc_of_floor_bounds {q b : ℕ}
    (hq : 2 ≤ q) (hb : 1 ≤ b) (w : ℕ → ℝ) (hw : w 0 = 0)
    (parity m : ℕ) (y : ℝ)
    (hnonneg : 0 ≤ Int.floor y) (hupper : Int.floor y < ((q ^ b : ℕ) : ℤ) ^ m) :
    (∏ h ∈ Finset.Icc 1 m, digitWindow q (q ^ b)
      (Local.signedDigitWeight parity w) (y / ((q ^ b : ℕ) : ℝ) ^ h)) =
      conjugatePow parity (digitCharacter q w (Int.floor y).toNat) := by
  rw [digitWindow_product_Icc_of_floor_bounds hq hb _
    (Local.signedDigitWeight_at_zero parity w hw) m y hnonneg hupper,
    conjugatePow_digitCharacter]

/-- Paper: b:sp-trans, b:sp-pol. The literal target window product is the full signed digital
product, including all inactive channels. -/
theorem localWindowProduct_eq_floorCharacters {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (x t : ℕ)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hnonneg : ∀ label : LocalLabel shape,
      0 ≤ Int.floor ((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))))
    (hupper : ∀ label : LocalLabel shape,
      Int.floor ((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) <
        (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^
          localUpperHeight fixed epsilon N label.2.1) :
    localWindowProduct fixed epsilon N weights datum x t =
      ∏ label : LocalLabel shape, conjugatePow label.1.val
        (digitCharacter (shape.base label.2.1) (weights label.2.1 label.2.2)
          (Int.floor ((datum.polynomial label).eval
            ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)))).toNat) := by
  unfold localWindowProduct
  apply Finset.prod_congr rfl
  intro label _
  let b := (Int.floor (Real.log (localRadix fixed epsilon N : ℝ) /
    Real.log (shape.base label.2.1 : ℝ))).toNat
  have hb : 1 ≤ b := by
    have hh := hQ label.2.1
    by_contra h
    have hbzero : b = 0 := by omega
    change 2 ≤ shape.base label.2.1 ^ b at hh
    rw [hbzero, pow_zero] at hh
    omega
  exact signed_digitWindow_product_Icc_of_floor_bounds (shape.base_ge_two label.2.1) hb
    (weights label.2.1 label.2.2) (hw label.2.1 label.2.2) label.1.val _ _
    (hnonneg label) (hupper label)

/-- Paper: b:sp-trans, b:sp-pol. The common nonnegativity filter remains inside the actual local
summand. -/
theorem guarded_localWindowProduct_eq_floorCharacters {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (x t : ℕ)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hupper : ∀ label : LocalLabel shape,
      Int.floor ((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) <
        (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^
          localUpperHeight fixed epsilon N label.2.1) :
    (if ∀ label : LocalLabel shape,
        0 ≤ Int.floor ((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)))
      then localWindowProduct fixed epsilon N weights datum x t else 0) =
    (if ∀ label : LocalLabel shape,
        0 ≤ Int.floor ((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)))
      then ∏ label : LocalLabel shape, conjugatePow label.1.val
        (digitCharacter (shape.base label.2.1) (weights label.2.1 label.2.2)
          (Int.floor ((datum.polynomial label).eval
            ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)))).toNat)
      else 0) := by
  split_ifs with h
  · exact localWindowProduct_eq_floorCharacters fixed epsilon N weights datum x t hQ hw h hupper
  · rfl

/-- Paper: b:sp-trans, b:sp-pol. The entire original two-variable local mean equals the original
floor-character mean when the truncation covers its domain. -/
theorem localInnerMean_eq_floorCharacters {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (weights : LocalWeights shape)
    (datum : LocalDatum shape)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hnonneg : ∀ (x : Fin (localOuterLength N)) (t : Fin (localInnerLength fixed epsilon N))
      (label : LocalLabel shape),
      0 ≤ Int.floor ((datum.polynomial label).eval ((x.val : ℝ) + (datum.step : ℝ) * (t.val : ℝ))))
    (hupper : ∀ (x : Fin (localOuterLength N)) (t : Fin (localInnerLength fixed epsilon N))
      (label : LocalLabel shape),
      Int.floor ((datum.polynomial label).eval ((x.val : ℝ) + (datum.step : ℝ) * (t.val : ℝ))) <
        (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^
          localUpperHeight fixed epsilon N label.2.1) :
    localInnerMean fixed epsilon N weights datum =
      (∑ x : Fin (localOuterLength N), ∑ t : Fin (localInnerLength fixed epsilon N),
        e (datum.twist.eval ((x.val : ℝ) + (datum.step : ℝ) * (t.val : ℝ))) *
          ∏ label : LocalLabel shape, conjugatePow label.1.val
            (digitCharacter (shape.base label.2.1) (weights label.2.1 label.2.2)
              (Int.floor ((datum.polynomial label).eval
                ((x.val : ℝ) + (datum.step : ℝ) * (t.val : ℝ)))).toNat)) /
        ((localOuterLength N : ℂ) * (localInnerLength fixed epsilon N : ℂ)) := by
  unfold localInnerMean
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  rw [localWindowProduct_eq_floorCharacters fixed epsilon N weights datum x.val t.val
    hQ hw (hnonneg x t) (hupper x t)]

/-- Paper: b:sp-trans. Exact integer returns make the retained floor correction independent of the
inner variable. -/
theorem inactiveFloorCorrection_add_integer {ι : Type*} (I : Finset ι)
    (slope input : ι → ℝ) (shift : ι → ℤ) :
    inactiveFloorCorrection I slope (fun i => input i + (shift i : ℝ)) =
      inactiveFloorCorrection I slope input := by
  simp only [inactiveFloorCorrection, Int.fract_add_intCast]

/-- Paper: b:sp-trans. An integral polynomial plus a fixed real constant gives a genuine outer-data
floor amplitude. -/
theorem inactiveFloorCorrection_integerPolynomial {ι : Type*} (I : Finset ι)
    (slope constant : ι → ℝ) (J : ι → ℤ[X]) (n : ℤ) :
    inactiveFloorCorrection I slope
      (fun i => constant i + ((J i).map (Int.castRingHom ℝ)).eval (n : ℝ)) =
      inactiveFloorCorrection I slope constant := by
  simp only [real_eval_integerPolynomial]
  exact inactiveFloorCorrection_add_integer I slope constant (fun i => (J i).eval n)

end GelfondSarnak.Transfer
