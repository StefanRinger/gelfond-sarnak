import GelfondSarnak.PisotNumeration.CSampWeight

/-!
# The finite polynomial rows

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "Independence of the finite
polynomial rows", and Table `c:row-parameter-table`: the vector rows
`ℬ_1 = {α y^ρ : 0 ≤ ρ < s}` (Type I) and
`ℬ_2 = {α m_i^l y^ρ : i = 1, 2, 1 ≤ l ≤ s, 0 ≤ ρ < l}` (Type II), of orders `s − ρ` and
`l − ρ`; each scalar component `α_c m_i^l y^ρ` is a separate row. The degree-`(s−1)` row of
each group (`l = s`, `ρ = s − 1`, order one) is reserved; all other rows are constrained.

Both families are instances of one monomial family: groups `Fin g` with multipliers
`mm : Fin g → ℤ`, coordinates `Fin r` of `α`, an allowed set `lset` of powers `l`, and
`ρ < l`; the value of `(i, c, l, ρ)` at `y` is `α_c mm_i^l y^ρ`. Type I is `g = 1`,
`mm = 1`, `lset = {s}`; Type II is `g = 2`, `mm = (m_1, m_2)`, `lset = [1, s]`.

* `CSampRowIdx g r s lset`, `csampRowValue`, `csampRowOrder`, `CSampReservedRow`;
* `csampRowLower R m`: the row `(i, c, l, m)` for `m ≤ ρ` (same group, coordinate, power);
* `csamp_row_value_add`: `R(y + w) − R(y) = ∑_{m < ρ} C(ρ, m) w^{ρ−m} R_m(y)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-- The monomial rows `(i, c, l, ρ)` with `l ∈ lset`, `ρ < l` (and `l, ρ ≤ s`). -/
abbrev CSampRowIdx (g r s : ℕ) (lset : Finset ℕ) : Type :=
  {R : Fin g × Fin r × Fin (s + 1) × Fin (s + 1) //
    ((R.2.2.1 : ℕ) ∈ lset) ∧ ((R.2.2.2 : ℕ) < R.2.2.1)}

variable {g r s : ℕ} {lset : Finset ℕ}

/-- The group `i` of a row. -/
def CSampRowIdx.grp (R : CSampRowIdx g r s lset) : Fin g := R.1.1
/-- The coordinate `c` of `α` of a row. -/
def CSampRowIdx.coord (R : CSampRowIdx g r s lset) : Fin r := R.1.2.1
/-- The multiplier power `l` of a row. -/
def CSampRowIdx.pw (R : CSampRowIdx g r s lset) : ℕ := R.1.2.2.1
/-- The `y`-degree `ρ` of a row. -/
def CSampRowIdx.deg (R : CSampRowIdx g r s lset) : ℕ := R.1.2.2.2

theorem CSampRowIdx.deg_lt_pw (R : CSampRowIdx g r s lset) : R.deg < R.pw := R.2.2
theorem CSampRowIdx.pw_mem (R : CSampRowIdx g r s lset) : R.pw ∈ lset := R.2.1
theorem CSampRowIdx.pw_le (R : CSampRowIdx g r s lset) : R.pw ≤ s := Nat.lt_succ_iff.mp R.1.2.2.1.2

/-- The value `α_c mm_i^l y^ρ` of a row at `y`. -/
def csampRowValue (α : Fin r → ℝ) (mm : Fin g → ℤ) (R : CSampRowIdx g r s lset) (y : ℝ) : ℝ :=
  α R.coord * (mm R.grp : ℝ) ^ R.pw * y ^ R.deg

/-- The order `l − ρ ≥ 1` of a row. -/
def csampRowOrder (R : CSampRowIdx g r s lset) : ℕ := R.pw - R.deg

/-- The reserved rows: `l = s`, `ρ = s − 1` (the degree `s − 1` row of each group). -/
def CSampReservedRow (R : CSampRowIdx g r s lset) : Prop := R.pw = s ∧ R.deg + 1 = s

instance (R : CSampRowIdx g r s lset) : Decidable (CSampReservedRow R) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem csampRowOrder_pos (R : CSampRowIdx g r s lset) : 1 ≤ csampRowOrder R := by
  have := R.deg_lt_pw; unfold csampRowOrder; omega

theorem csampRowOrder_le (R : CSampRowIdx g r s lset) : csampRowOrder R ≤ s := by
  have := R.pw_le; unfold csampRowOrder; omega

/-- A row of order at least two is constrained. -/
theorem csamp_not_reserved_of_order {R : CSampRowIdx g r s lset} (h : 2 ≤ csampRowOrder R) :
    ¬ CSampReservedRow R := by
  rintro ⟨h1, h2⟩
  unfold csampRowOrder at h
  omega

/-- The lower row `(i, c, l, m)`, `m ≤ ρ`. -/
def csampRowLower (R : CSampRowIdx g r s lset) (m : ℕ) (hm : m ≤ R.deg) :
    CSampRowIdx g r s lset :=
  ⟨(R.1.1, R.1.2.1, R.1.2.2.1, ⟨m, by have := R.1.2.2.2.2; unfold CSampRowIdx.deg at hm; omega⟩),
    R.2.1, by have := R.2.2; unfold CSampRowIdx.deg at hm; simp only; omega⟩

@[simp] theorem csampRowLower_deg (R : CSampRowIdx g r s lset) (m : ℕ) (hm : m ≤ R.deg) :
    (csampRowLower R m hm).deg = m := rfl

@[simp] theorem csampRowLower_pw (R : CSampRowIdx g r s lset) (m : ℕ) (hm : m ≤ R.deg) :
    (csampRowLower R m hm).pw = R.pw := rfl

@[simp] theorem csampRowLower_grp (R : CSampRowIdx g r s lset) (m : ℕ) (hm : m ≤ R.deg) :
    (csampRowLower R m hm).grp = R.grp := rfl

@[simp] theorem csampRowLower_coord (R : CSampRowIdx g r s lset) (m : ℕ) (hm : m ≤ R.deg) :
    (csampRowLower R m hm).coord = R.coord := rfl

theorem csampRowLower_order (R : CSampRowIdx g r s lset) (m : ℕ) (hm : m ≤ R.deg) :
    csampRowOrder (csampRowLower R m hm) = csampRowOrder R + (R.deg - m) := by
  unfold csampRowOrder
  simp only [csampRowLower_pw, csampRowLower_deg]
  have := R.deg_lt_pw
  omega

/-- Paper: c:weighted-translation (the divided derivatives): the binomial expansion
`R(y + w) − R(y) = ∑_{m < ρ} C(ρ, m) w^{ρ − m} R_m(y)`. -/
theorem csamp_row_value_add (α : Fin r → ℝ) (mm : Fin g → ℤ) (R : CSampRowIdx g r s lset)
    (y w : ℝ) :
    csampRowValue α mm R (y + w) - csampRowValue α mm R y =
      ∑ m : Fin R.deg, (R.deg.choose m : ℝ) * w ^ (R.deg - m) *
        csampRowValue α mm (csampRowLower R m m.2.le) y := by
  unfold csampRowValue
  simp only [csampRowLower_grp, csampRowLower_coord, csampRowLower_pw, csampRowLower_deg]
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, mul_one, mul_add, add_sub_cancel_right, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end GelfondSarnak.PisotNumeration
