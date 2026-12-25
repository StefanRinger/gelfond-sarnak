import GelfondSarnak.PisotNumeration.CSampCount
import GelfondSarnak.Transfer.RowCancellation

/-!
# `c:row-independence` in Type I

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "Independence of the finite
polynomial rows", Type I: the rows `ℬ_1 = {α y^ρ : 0 ≤ ρ < s}` (`CSampRowIdx 1 r s {s}` with
multiplier one). "In Type I the same bound follows directly from the norm. The interval length
`Y ≥ N^{K_0^{11}}` gives means `O(N^{−4K_0^3})` and discrepancy `O(N^{−K_0^3/2})`. A union over
`(3N^{K_0^2})^{2(d−1)(s+1)^2}` arrays proves `c:row-independence`."

For a vector `α ∈ ℝ^r` with the Liouville bound `‖k·α‖ ≥ c_L |k|^{−r}` (for the Pisot row
`α = (β, …, β^{d−1})` this is `calg_liouville`), all but `L N^{−10K}` of the
integers `y` of any interval of length `L ≥ N^{K^{11}}` satisfy `c:row-independence`
(`CSampRowIndep`), for `N ≥ N₀`.

This file: the Type I rows as `RowCoordinates` on the nonconstant rows (`csampTI_data`) and
the character-mean bound for one nonzero array (`csampTI_mode`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer

variable {r s : ℕ}

/-- The Type I rows. -/
abbrev CSampTI (r s : ℕ) : Type := CSampRowIdx 1 r s {s}

theorem csampTI_value (α : Fin r → ℝ) (R : CSampTI r s) (y : ℝ) :
    csampRowValue α (fun _ => (1 : ℤ)) R y = α R.coord * y ^ R.deg := by
  simp [csampRowValue]

/-- A Type I row is determined by its coordinate and its degree. -/
theorem csampTI_ext {R R' : CSampTI r s} (hc : R.coord = R'.coord) (hd : R.deg = R'.deg) :
    R = R' := by
  obtain ⟨⟨i, c, l, ρ⟩, hl, hρ⟩ := R
  obtain ⟨⟨i', c', l', ρ'⟩, hl', hρ'⟩ := R'
  simp only [CSampRowIdx.coord, CSampRowIdx.deg] at hc hd
  simp only [Finset.mem_singleton] at hl hl'
  have hi : i = i' := Subsingleton.elim _ _
  have hll : l = l' := Fin.ext (by rw [hl, hl'])
  have hρρ : ρ = ρ' := Fin.ext hd
  subst hi hll hρρ hc
  rfl

/-- The nonconstant Type I rows. -/
abbrev CSampTIn (r s : ℕ) : Type := {R : CSampTI r s // 1 ≤ R.deg}

/-- The nonconstant Type I rows as row coordinates on `Fin r` (row `c`, order `ρ`). -/
def csampTI_data : RowCoordinates (CSampTIn r s) (Fin r) where
  row := fun R => R.1.coord
  order := fun R => R.1.deg
  order_pos := fun R => R.2
  distinct := fun R R' h => by
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (csampTI_ext h.1 h.2)
  multiplier := fun _ => 1
  multiplier_pos := fun _ => le_rfl

/-- The value of an array on the Type I rows, `P_f(y) = ∑_R f_R α_{c(R)} y^{ρ(R)}`. -/
def csampTI_poly (α : Fin r → ℝ) (f : CSampTI r s → ℤ) (y : ℝ) : ℝ :=
  ∑ R, (f R : ℝ) * csampRowValue α (fun _ => (1 : ℤ)) R y

/-- The constant part `∑_{ρ(R) = 0} f_R α_{c(R)}`. -/
def csampTI_const (α : Fin r → ℝ) (f : CSampTI r s → ℤ) : ℝ :=
  ∑ R : {R : CSampTI r s // ¬ 1 ≤ R.deg}, (f R.1 : ℝ) * α R.1.coord

theorem csampTI_poly_split (α : Fin r → ℝ) (f : CSampTI r s → ℤ) (k : ℤ) (y : ℝ) :
    (k : ℝ) * csampTI_poly α f y =
      (csampTI_data.phasePolynomial (fun R => k * f R.1) α (fun _ => 0) 0).eval y +
        (k : ℝ) * csampTI_const α f := by
  rw [RowCoordinates.phasePolynomial_eval]
  unfold csampTI_poly csampTI_const
  rw [← Fintype.sum_subtype_add_sum_subtype (fun R : CSampTI r s => 1 ≤ R.deg)]
  simp only [csampTI_value, mul_add, Finset.mul_sum, zero_mul, add_zero, sub_zero,
    csampTI_data, Nat.cast_one, one_mul]
  congr 1
  · refine Finset.sum_congr rfl fun R _ => ?_
    push_cast; ring
  · refine Finset.sum_congr rfl fun R _ => ?_
    have : R.1.deg = 0 := by have := R.2; omega
    rw [this, pow_zero, mul_one]

theorem csamp_intervalMean_const_mul (A : ℤ) (L : ℕ) (c : ℂ) (V : ℤ → ℂ) :
    intervalMean A L (fun n => c * V n) = c * intervalMean A L V := by
  unfold intervalMean intervalSum
  rw [← Finset.mul_sum]; ring

/-- Paper: c:row-independence, Type I (means in `y`): for an array `f` with a nonzero
nonconstant part, the character means of `k P_f` are bounded by the Weyl/geometric budget. -/
theorem csampTI_mode (α : Fin r → ℝ) (f : CSampTI r s → ℤ)
    (hf : (fun R : CSampTIn r s => f R.1) ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {B L : ℕ} (hB : 0 < B) (hL : 0 < L) (A₀ : ℤ) {Hf F gap err : ℝ} (hHf : 0 ≤ Hf)
    (hgap : 0 < gap)
    (hfreq : ∀ R : CSampTIn r s, |((k * f R.1 : ℤ) : ℝ)| ≤ Hf)
    (tests : RowNonresonance α F gap) (budget : RowFourierBudget s B L Hf 1 F gap err)
    (hlin : 1 / (2 * L * gap) ≤ err) :
    ‖intervalMean A₀ L (fun n => e ((k : ℝ) * csampTI_poly α f n))‖ ≤ err := by
  have hfreq0 : (fun R : CSampTIn r s => k * f R.1) ≠ 0 := by
    intro h0
    apply hf
    funext R
    have := congrFun h0 R
    simpa [hk] using this
  have hord : ∀ R : CSampTIn r s, csampTI_data.order R ≤ s := fun R => by
    have := R.1.deg_lt_pw; have := R.1.pw_le
    change R.1.deg ≤ s; omega
  have h := csampTI_data.phasePolynomial_cancel (fun R => k * f R.1) hfreq0 α (fun _ => 0) hB hL
    A₀ hord hHf zero_le_one hgap hfreq (fun _ => by simp [csampTI_data]) tests budget hlin
  have heq : (fun n : ℤ => e ((k : ℝ) * csampTI_poly α f n)) = fun n : ℤ =>
      e ((k : ℝ) * csampTI_const α f) *
        e ((csampTI_data.phasePolynomial (fun R => k * f R.1) α (fun _ => 0) 0).eval (n : ℝ)) := by
    funext n
    rw [csampTI_poly_split, e_add, mul_comm]
  rw [heq, csamp_intervalMean_const_mul, norm_mul, norm_e, one_mul]
  exact h

/-- Paper: c:row-independence, Type I. One array: the number of `y` in an interval with
`‖P_f(y)‖ < ρ/2` (for an array with nonzero nonconstant part). -/
theorem csampTI_count_one (α : Fin r → ℝ) (f : CSampTI r s → ℤ)
    (hf : (fun R : CSampTIn r s => f R.1) ≠ 0) {L : ℕ} (hL : 0 < L) (A₀ : ℤ) {ρt : ℝ}
    (hρ : 0 < ρt) (hρ2 : ρt ≤ 1 / 2) (Hn : ℕ) (hH : 1 ≤ Hn) {Fb : ℝ} (hFb0 : 0 ≤ Fb)
    (hFb : ∀ R, |(f R : ℝ)| ≤ Fb) {B : ℕ} (hB : 0 < B) {F gap err : ℝ} (hgap : 0 < gap)
    (tests : RowNonresonance α F gap) (budget : RowFourierBudget s B L (Hn * Fb) 1 F gap err)
    (hlin : 1 / (2 * L * gap) ≤ err) :
    (((Finset.range L).filter (fun n : ℕ =>
        circleNorm (csampTI_poly α f ((A₀ + n : ℤ) : ℝ)) < ρt / 2)).card : ℝ) ≤
      2 * L * (ρt + err + 2 / (ρt * Hn)) := by
  refine csamp_count_small hL A₀ (fun n : ℤ => csampTI_poly α f (n : ℝ)) hρ hρ2 Hn hH
    budget.error_nonneg fun k hk hkH => ?_
  refine csampTI_mode α f hf hk hB hL A₀ (by positivity) hgap (fun R => ?_) tests budget hlin
  rw [Int.cast_mul, abs_mul]
  have hk' : |(k : ℝ)| ≤ Hn := by exact_mod_cast hkH
  exact mul_le_mul hk' (hFb R.1) (abs_nonneg _) (Nat.cast_nonneg _)

/-- The constant Type I row of coordinate `c` (`l = s`, `ρ = 0`). -/
def csampTI_row0 (hs : 1 ≤ s) (c : Fin r) : CSampTI r s :=
  ⟨(0, c, ⟨s, by omega⟩, ⟨0, by omega⟩), by simp, by simp; omega⟩

theorem csampTI_row0_of_deg (hs : 1 ≤ s) (R : CSampTI r s) (hR : ¬ 1 ≤ R.deg) :
    csampTI_row0 hs R.coord = R :=
  csampTI_ext rfl (by change 0 = R.deg; omega)

/-- The constant part is `∑_c f(c, 0) α_c`. -/
theorem csampTI_const_eq (hs : 1 ≤ s) (α : Fin r → ℝ) (f : CSampTI r s → ℤ) :
    csampTI_const α f = ∑ c, (f (csampTI_row0 hs c) : ℝ) * α c := by
  unfold csampTI_const
  let eqv : {R : CSampTI r s // ¬ 1 ≤ R.deg} ≃ Fin r :=
    { toFun := fun R => R.1.coord
      invFun := fun c => ⟨csampTI_row0 hs c, by simp [csampTI_row0, CSampRowIdx.deg]⟩
      left_inv := fun R => Subtype.ext (csampTI_row0_of_deg hs R.1 R.2)
      right_inv := fun c => rfl }
  refine Fintype.sum_equiv eqv _ _ fun R => ?_
  change (f R.1 : ℝ) * α R.1.coord = (f (csampTI_row0 hs R.1.coord) : ℝ) * α R.1.coord
  rw [csampTI_row0_of_deg hs R.1 R.2]

/-- With vanishing nonconstant part the row polynomial is its constant part. -/
theorem csampTI_poly_of_nonconst_zero (α : Fin r → ℝ) (f : CSampTI r s → ℤ)
    (hz : (fun R : CSampTIn r s => f R.1) = 0) (y : ℝ) :
    csampTI_poly α f y = csampTI_const α f := by
  unfold csampTI_poly csampTI_const
  rw [← Fintype.sum_subtype_add_sum_subtype (fun R : CSampTI r s => 1 ≤ R.deg)]
  have h0 : ∀ R : CSampTIn r s, f R.1 = 0 := fun R => congrFun hz R
  simp only [h0, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, csampTI_value]
  refine Finset.sum_congr rfl fun R _ => ?_
  have : R.1.deg = 0 := by have := R.2; omega
  rw [this, pow_zero, mul_one]

/-- A nonzero array with vanishing nonconstant part has a nonzero constant vector. -/
theorem csampTI_const_ne_zero (hs : 1 ≤ s) (f : CSampTI r s → ℤ) (hf : f ≠ 0)
    (hz : (fun R : CSampTIn r s => f R.1) = 0) :
    (fun c => f (csampTI_row0 hs c)) ≠ 0 := by
  intro h0
  apply hf
  funext R
  by_cases hR : 1 ≤ R.deg
  · exact congrFun hz ⟨R, hR⟩
  · have := congrFun h0 R.coord
    rw [csampTI_row0_of_deg hs R hR] at this
    exact this

end GelfondSarnak.PisotNumeration
