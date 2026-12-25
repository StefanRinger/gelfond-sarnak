import GelfondSarnak.Power.OriginalRowCombination
import GelfondSarnak.Transfer.PolynomialRows.ConstraintSupport

/-! # Actual power-row tent coordinates and their literal box support

Only the original positive Taylor rows are present: an order-zero column
contributes no row. Each row contains exactly its coordinates k=1,...,j.
The actual coefficient, original common modulus, target and integer draw
are used in the row tent weight. Its support gives the literal
unscaled box inequalities, with no replacement row or value assumption.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The actual group, position order and positive Taylor-column labels. -/
abbrev OriginalPowerRowLabel (Group : Type*) {d : ℕ} (order : Fin (d + 1) → ℕ) :=
  Group × Σ h : Fin (d + 1), Fin (order h)

/-- The original multiplier group of an actual Taylor row. -/
def originalPowerRowGroup {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (row : OriginalPowerRowLabel Group order) : Group := row.1

/-- The actual original position order h. -/
def originalPowerRowH {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (row : OriginalPowerRowLabel Group order) : ℕ := row.2.1.val

/-- The actual positive Taylor order j; no dummy zero row is present. -/
def originalPowerRowJ {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (row : OriginalPowerRowLabel Group order) : ℕ := row.2.2.val + 1

/-- Exactly the original orders k=1,...,j belonging to each genuine row. -/
abbrev OriginalPowerRowCoordinate (Group : Type*) {d : ℕ}
    (order : Fin (d + 1) → ℕ) :=
  Σ row : OriginalPowerRowLabel Group order, Fin (originalPowerRowJ row)

/-- The actual positive power of the original integer draw. -/
def originalPowerCoordinateK {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (coordinate : OriginalPowerRowCoordinate Group order) : ℕ := coordinate.2.val + 1

/-- Paper: b:sp-pbox, b:sp-powerscales. Every actual Taylor row
has positive j and retains its original h in the prescribed position range. -/
theorem originalPowerRow_bounds {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (row : OriginalPowerRowLabel Group order) :
    originalPowerRowH row ≤ d ∧ 1 ≤ originalPowerRowJ row ∧
      originalPowerRowJ row ≤ order row.2.1 := by
  have hh := row.2.1.isLt
  have hj := row.2.2.isLt
  dsimp [originalPowerRowH, originalPowerRowJ]
  omega

/-- Paper: b:sp-pbox, b:sp-powerscales. The actual column
constraint implies h+j<=s, including families with empty lower columns. -/
theorem originalPowerRow_column_bound {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (horder : ∀ h, order h ≤ s - h.val)
    (row : OriginalPowerRowLabel Group order) :
    originalPowerRowH row + originalPowerRowJ row ≤ s := by
  have hj := row.2.2.isLt
  have hbound := horder row.2.1
  dsimp [originalPowerRowH, originalPowerRowJ]
  omega

/-- Paper: b:sp-pbox. Every actual draw-coordinate order lies
between one and its original row order. -/
theorem originalPowerCoordinateK_bounds {Group : Type*} {d : ℕ}
    {order : Fin (d + 1) → ℕ} (coordinate : OriginalPowerRowCoordinate Group order) :
    1 ≤ originalPowerCoordinateK coordinate ∧
      originalPowerCoordinateK coordinate ≤ originalPowerRowJ coordinate.1 := by
  have hk := coordinate.2.isLt
  dsimp [originalPowerCoordinateK]
  omega

/-- The row coordinate structure on the actual power-row family. All multipliers are exactly
one; distinctness is actual row/order uniqueness. -/
def originalPowerRowCoordinates (Group : Type*) {d : ℕ} (order : Fin (d + 1) → ℕ) :
    Transfer.RowCoordinates (OriginalPowerRowCoordinate Group order)
      (OriginalPowerRowLabel Group order) where
  row := fun coordinate => coordinate.1
  order := originalPowerCoordinateK
  order_pos := fun coordinate => (originalPowerCoordinateK_bounds coordinate).1
  distinct := by
    rintro ⟨row, k⟩ ⟨other, l⟩ heq
    have hrow : row = other := congrArg Prod.fst heq
    subst other
    have hkl := congrArg Prod.snd heq
    have hk : k = l := Fin.ext (by
      simpa only [originalPowerCoordinateK, Nat.add_right_cancel_iff] using hkl)
    subst l
    rfl
  multiplier := fun _ => 1
  multiplier_pos := fun _ => le_rfl

/-- Paper: b:sp-pbox. Every actual tent-coordinate order obeys
the original common local Taylor degree bound. -/
theorem originalPowerRowCoordinates_order_le {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (horder : ∀ h, order h ≤ s - h.val)
    (coordinate : OriginalPowerRowCoordinate Group order) :
    (originalPowerRowCoordinates Group order).order coordinate ≤ s := by
  have hrow := originalPowerRow_column_bound order horder coordinate.1
  have hcoordinate := (originalPowerCoordinateK_bounds coordinate).2
  change originalPowerCoordinateK coordinate ≤ s
  omega

/-- Paper: b:sp-pbox. The actual row count is the sum of the
assigned positive columns, multiplied by the original group count. -/
theorem originalPowerRowLabel_card (Group : Type*) [Fintype Group] {d : ℕ}
    (order : Fin (d + 1) → ℕ) :
    Fintype.card (OriginalPowerRowLabel Group order) =
      Fintype.card Group * ∑ h : Fin (d + 1), order h := by
  simp only [OriginalPowerRowLabel, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]

/-- Paper: b:sp-pbox. The actual coordinate count is exactly
the sum of the original j orders, with no padded coordinates. -/
theorem originalPowerRowCoordinate_card (Group : Type*) [Fintype Group] {d : ℕ}
    (order : Fin (d + 1) → ℕ) :
    Fintype.card (OriginalPowerRowCoordinate Group order) =
      ∑ row : OriginalPowerRowLabel Group order, originalPowerRowJ row := by
  simp only [OriginalPowerRowCoordinate, Fintype.card_sigma, Fintype.card_fin]

/-- Paper: b:sp-pbox. The actual row population has the original
finite degree bound, even when some assigned order is zero. -/
theorem originalPowerRowLabel_card_le (Group : Type*) [Fintype Group] {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (horder : ∀ h, order h ≤ s - h.val) :
    Fintype.card (OriginalPowerRowLabel Group order) ≤ Fintype.card Group * (d + 1) * s := by
  rw [originalPowerRowLabel_card]
  calc
    _ ≤ Fintype.card Group * ∑ _h : Fin (d + 1), s :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum
        (fun h _ => (horder h).trans (Nat.sub_le s h.val)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Paper: b:sp-pbox. The real tent-coordinate population is
bounded by card(Group)*(d+1)*s^2, without creating any dummy row. -/
theorem originalPowerRowCoordinate_card_le (Group : Type*) [Fintype Group] {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (horder : ∀ h, order h ≤ s - h.val) :
    Fintype.card (OriginalPowerRowCoordinate Group order) ≤
      Fintype.card Group * (d + 1) * s ^ 2 := by
  rw [originalPowerRowCoordinate_card]
  calc
    _ ≤ ∑ _row : OriginalPowerRowLabel Group order, s := by
      apply Finset.sum_le_sum
      intro row _
      have hrow := originalPowerRow_column_bound order horder row
      omega
    _ = Fintype.card (OriginalPowerRowLabel Group order) * s := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (Fintype.card Group * (d + 1) * s) * s :=
      Nat.mul_le_mul_right s (originalPowerRowLabel_card_le Group order horder)
    _ = _ := by ring

/-- The original Taylor coefficient C_(g,h,j)(center), before division by M. -/
def originalPowerRowCoefficient {Group : Type*} {d : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale : ℝ) (multiplier : Group → ℝ)
    (center : ℝ) (row : OriginalPowerRowLabel Group order) : ℝ :=
  originalPowerTaylorRow c scale 1 (multiplier (originalPowerRowGroup row))
    (originalPowerRowH row) (originalPowerRowJ row) center

/-- The actual row value C_(g,h,j)(center)/M, using the original row definition. -/
def originalPowerRowValue {Group : Type*} {d : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale modulus : ℝ) (multiplier : Group → ℝ)
    (center : ℝ) (row : OriginalPowerRowLabel Group order) : ℝ :=
  originalPowerTaylorRow c scale modulus (multiplier (originalPowerRowGroup row))
    (originalPowerRowH row) (originalPowerRowJ row) center

/-- Paper: b:sp-pbox, b:sp-powerscales. The original row value is precisely its actual
coefficient divided by the same modulus. -/
theorem originalPowerRowValue_eq_coefficient_div {Group : Type*} {d : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale modulus : ℝ) (multiplier : Group → ℝ)
    (center : ℝ) (row : OriginalPowerRowLabel Group order) :
    originalPowerRowValue order c scale modulus multiplier center row =
      originalPowerRowCoefficient order c scale multiplier center row / modulus := by
  simp only [originalPowerRowValue, originalPowerRowCoefficient, originalPowerTaylorRow, div_one]

/-- The actual radius N^(-10*j)/M for every coordinate belonging to row j. -/
def originalPowerRowRadius (Group : Type*) {d : ℕ} (order : Fin (d + 1) → ℕ)
    (N modulus : ℝ) (coordinate : OriginalPowerRowCoordinate Group order) : ℝ :=
  N ^ (-((10 * originalPowerRowJ coordinate.1 : ℕ) : ℝ)) / modulus

/-- The literal target: only (h,j,k)=(0,1,1) carries the group slope. -/
def originalPowerRowTarget {Group : Type*} {d : ℕ} (order : Fin (d + 1) → ℕ)
    (modulus : ℝ) (omega : Group → ℝ) (coordinate : OriginalPowerRowCoordinate Group order) : ℝ :=
  (if originalPowerRowH coordinate.1 = 0 ∧ originalPowerRowJ coordinate.1 = 1 ∧
      originalPowerCoordinateK coordinate = 1 then omega (originalPowerRowGroup coordinate.1) else 0) /
    modulus

/-- Paper: b:sp-pbox. Positive original scales give positive
actual coordinate radii, before any tent-support assertion. -/
theorem originalPowerRowRadius_pos {Group : Type*} {d : ℕ}
    (order : Fin (d + 1) → ℕ) {N modulus : ℝ} (hN : 0 < N) (hmodulus : 0 < modulus)
    (coordinate : OriginalPowerRowCoordinate Group order) :
    0 < originalPowerRowRadius Group order N modulus coordinate :=
  div_pos (Real.rpow_pos_of_pos hN _) hmodulus

/-- Paper: b:sp-pbox. Every actual row circle coordinate is the
literal original numerator divided by the unchanged common modulus. -/
theorem originalPowerRowCoordinates_coordinate {Group : Type*} {d : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale modulus : ℝ) (multiplier : Group → ℝ)
    (center : ℝ) (omega : Group → ℝ) (u : ℤ)
    (coordinate : OriginalPowerRowCoordinate Group order) :
    (originalPowerRowCoordinates Group order).coordinate
      (originalPowerRowValue order c scale modulus multiplier center)
      (originalPowerRowTarget order modulus omega) u coordinate =
      (((originalPowerRowCoefficient order c scale multiplier center coordinate.1 *
          (u : ℝ) ^ originalPowerCoordinateK coordinate -
        (if originalPowerRowH coordinate.1 = 0 ∧ originalPowerRowJ coordinate.1 = 1 ∧
            originalPowerCoordinateK coordinate = 1 then
          omega (originalPowerRowGroup coordinate.1) else 0)) / modulus : ℝ) : UnitAddCircle) := by
  simp only [Transfer.RowCoordinates.coordinate, originalPowerRowCoordinates,
    Nat.cast_one, one_mul, originalPowerRowValue_eq_coefficient_div, originalPowerRowTarget]
  congr 1
  ring

/-- The product tent weight with the original power-row data. -/
def originalPowerRowWeight {Group : Type*} [Fintype Group] {d : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale N modulus : ℝ) (multiplier : Group → ℝ)
    (center : ℝ) (omega : Group → ℝ) (u : ℤ) : ℝ :=
  (originalPowerRowCoordinates Group order).weight
    (originalPowerRowRadius Group order N modulus)
    (originalPowerRowValue order c scale modulus multiplier center)
    (originalPowerRowTarget order modulus omega) u

/-- Paper: b:sp-pbox. Nonzero support of the actual original tent
weight implies every literal unscaled box inequality. The integer draw,
common modulus, coefficient and selected group slope are unchanged.
Only positivity of N and M is required; no row/value approximation or
nonresonance estimate is an input to this support statement. -/
theorem originalPowerRowWeight_support {Group : Type*} [Fintype Group] {d : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale : ℝ) {N modulus : ℝ}
    (hN : 0 < N) (hmodulus : 0 < modulus) (multiplier : Group → ℝ)
    (center : ℝ) (omega : Group → ℝ) (u : ℤ)
    (hsupport : originalPowerRowWeight order c scale N modulus multiplier center omega u ≠ 0)
    (coordinate : OriginalPowerRowCoordinate Group order) :
    ∃ z : ℤ,
      |originalPowerRowCoefficient order c scale multiplier center coordinate.1 *
          (u : ℝ) ^ originalPowerCoordinateK coordinate -
        (if originalPowerRowH coordinate.1 = 0 ∧ originalPowerRowJ coordinate.1 = 1 ∧
            originalPowerCoordinateK coordinate = 1 then
          omega (originalPowerRowGroup coordinate.1) else 0) - modulus * (z : ℝ)| ≤
        N ^ (-((10 * originalPowerRowJ coordinate.1 : ℕ) : ℝ)) := by
  have hnorm := Transfer.PolynomialRows.row_weight_support
    (originalPowerRowCoordinates Group order) (originalPowerRowRadius Group order N modulus)
    (originalPowerRowRadius_pos order hN hmodulus)
    (originalPowerRowValue order c scale modulus multiplier center)
    (originalPowerRowTarget order modulus omega) u hsupport coordinate
  rw [originalPowerRowCoordinates_coordinate] at hnorm
  let numerator := originalPowerRowCoefficient order c scale multiplier center coordinate.1 *
      (u : ℝ) ^ originalPowerCoordinateK coordinate -
    (if originalPowerRowH coordinate.1 = 0 ∧ originalPowerRowJ coordinate.1 = 1 ∧
        originalPowerCoordinateK coordinate = 1 then
      omega (originalPowerRowGroup coordinate.1) else 0)
  change circleNorm (numerator / modulus) ≤
    N ^ (-((10 * originalPowerRowJ coordinate.1 : ℕ) : ℝ)) / modulus at hnorm
  rw [circleNorm_eq_abs_sub_round] at hnorm
  refine ⟨round (numerator / modulus), ?_⟩
  change |numerator - modulus * (round (numerator / modulus) : ℝ)| ≤ _
  have hscaled := mul_le_mul_of_nonneg_right hnorm hmodulus.le
  have hidentity : |numerator / modulus - (round (numerator / modulus) : ℝ)| * modulus =
      |numerator - modulus * (round (numerator / modulus) : ℝ)| := by
    calc
      _ = |(numerator / modulus - (round (numerator / modulus) : ℝ)) * modulus| := by
        rw [abs_mul, abs_of_pos hmodulus]
      _ = _ := by
        congr 1
        field_simp [hmodulus.ne']
  rw [hidentity, div_mul_cancel₀ _ hmodulus.ne'] at hscaled
  exact hscaled

end GelfondSarnak.PowerTransfer
