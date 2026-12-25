import GelfondSarnak.Transfer.RowMeans
import GelfondSarnak.Transfer.TentProductMove
import GelfondSarnak.Parameters.PowerBudgets

/-!
# The positive weight of the common row calculation

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "A positive weight which
preserves the reserved rows", in the abstract form of Table `c:row-parameter-table`:
for constrained scalar rows `R` of order `j_R`, with values `R(y)`,
`𝒲(y,u) = ∏_{R constrained} ∏_{k=1}^{j_R} ρ_R^{-1} (1 − ‖R(y) u^k‖/ρ_R)_+`,
`ρ_R = N^{−A j_R}`; `𝒲₂` uses the doubled radii, also in its normalization.

The rows are an arbitrary finite type `κ` with an order function; the weight is
`RowCoordinates.weight` of the tent coordinates `(R, k)`, `1 ≤ k ≤ j_R`, with multiplier one
and target zero.

* `CSampTent order`: the tent coordinates `(R, k)`;
* `csampRows order`: the corresponding `RowCoordinates`;
* `csampRadius N A order`: `ρ_R = N^{−A j_R}` at every tent of `R`;
* `csampWeight cw N A order value u`: `𝒲` for `cw = 1`, `𝒲₂` for `cw = 2`;
* basic bounds: nonnegativity and the supremum bound `𝒲 ≤ N^{A s · #tents}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer

/-- The tent coordinates `(R, k)`, `k = 1, …, j_R` (stored as `k − 1 : Fin j_R`). -/
abbrev CSampTent {κ : Type} (order : κ → ℕ) : Type := Σ a : κ, Fin (order a)

/-- The row coordinates of the weight: row `R`, order `k`, multiplier one. -/
def csampRows {κ : Type} (order : κ → ℕ) : RowCoordinates (CSampTent order) κ where
  row := fun i => i.1
  order := fun i => i.2.val + 1
  order_pos := fun _ => Nat.le_add_left 1 _
  distinct := by
    rintro ⟨a, k⟩ ⟨b, l⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : k = l := Fin.ext (by omega)
    subst this
    rfl
  multiplier := fun _ => 1
  multiplier_pos := fun _ => le_rfl

/-- The radius `ρ_R = N^{−A j_R}` at the tents of the row `R`. -/
def csampRadius {κ : Type} (N : ℝ) (A : ℕ) (order : κ → ℕ) (i : CSampTent order) : ℝ :=
  N ^ (-((A : ℝ) * (order i.1 : ℝ)))

/-- Paper: c:arithmetic-sampling (the weight). `𝒲(u)` at the row values `R(y)` for
`cw = 1`, and the doubled weight `𝒲₂(u)` for `cw = 2`. -/
def csampWeight {κ : Type} [Fintype κ] (cw N : ℝ) (A : ℕ) (order : κ → ℕ) (value : κ → ℝ)
    (u : ℤ) : ℝ :=
  (csampRows order).weight (fun i => cw * csampRadius N A order i) value (fun _ => 0) u

theorem csampRadius_pos {κ : Type} {N : ℝ} (hN : 0 < N) (A : ℕ) (order : κ → ℕ)
    (i : CSampTent order) : 0 < csampRadius N A order i :=
  Real.rpow_pos_of_pos hN _

theorem csampWeight_nonneg {κ : Type} [Fintype κ] {cw N : ℝ} (hcw : 0 < cw) (hN : 0 < N)
    (A : ℕ) (order : κ → ℕ) (value : κ → ℝ) (u : ℤ) :
    0 ≤ csampWeight cw N A order value u := by
  unfold csampWeight RowCoordinates.weight productTentWeight
  exact Finset.prod_nonneg fun i _ =>
    normalizedTent_nonneg (mul_pos hcw (csampRadius_pos hN A order i)) _

/-- The weight is the explicit product of tents `ρ^{-1}(1 − ‖R(y)u^k‖/ρ)_+`. -/
theorem csampWeight_eq {κ : Type} [Fintype κ] (cw N : ℝ) (A : ℕ) (order : κ → ℕ)
    (value : κ → ℝ) (u : ℤ) :
    csampWeight cw N A order value u =
      ∏ i : CSampTent order, normalizedTent (cw * csampRadius N A order i)
        ((value i.1 * (u : ℝ) ^ (i.2.val + 1) : ℝ) : UnitAddCircle) := by
  unfold csampWeight RowCoordinates.weight productTentWeight RowCoordinates.coordinate
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [csampRows]

/-- The inverse radius product is at most `N^{A s · #tents}` when every order is at most
`s`, `cw ≥ 1` and `N ≥ 1`. -/
theorem csamp_inverseRadiusProduct_le {κ : Type} [Fintype κ] {cw N : ℝ} (hcw : 1 ≤ cw)
    (hN : 1 ≤ N) (A s : ℕ) (order : κ → ℕ) (hord : ∀ a, order a ≤ s) :
    inverseRadiusProduct (fun i : CSampTent order => cw * csampRadius N A order i) ≤
      N ^ ((A : ℝ) * s * (Fintype.card (CSampTent order) : ℝ)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  unfold inverseRadiusProduct
  have hbound : ∀ i : CSampTent order, (cw * csampRadius N A order i)⁻¹ ≤ N ^ ((A : ℝ) * s) := by
    intro i
    have hr := csampRadius_pos hN0 A order i
    rw [mul_inv]
    have h1 : cw⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcw
    have h2 : (csampRadius N A order i)⁻¹ ≤ N ^ ((A : ℝ) * s) := by
      unfold csampRadius
      rw [← Real.rpow_neg hN0.le, neg_neg]
      apply Real.rpow_le_rpow_of_exponent_le hN
      have := hord i.1
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (Nat.cast_nonneg _)
    calc cw⁻¹ * (csampRadius N A order i)⁻¹ ≤ 1 * N ^ ((A : ℝ) * s) :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = _ := one_mul _
  calc ∏ i, (cw * csampRadius N A order i)⁻¹ ≤ ∏ _i : CSampTent order, N ^ ((A : ℝ) * s) :=
        Finset.prod_le_prod₀ (fun i _ => by
          have := csampRadius_pos hN0 A order i
          have : 0 < cw := zero_lt_one.trans_le hcw
          positivity) fun i _ => hbound i
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]

/-- Paper: c:arithmetic-sampling ("Both weights have supremum at most `N^{K_0}`"): the
weight is at most the inverse radius product. -/
theorem csampWeight_le {κ : Type} [Fintype κ] {cw N : ℝ} (hcw : 1 ≤ cw) (hN : 1 ≤ N)
    (A s : ℕ) (order : κ → ℕ) (hord : ∀ a, order a ≤ s) (value : κ → ℝ) (u : ℤ) :
    csampWeight cw N A order value u ≤
      N ^ ((A : ℝ) * s * (Fintype.card (CSampTent order) : ℝ)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  refine le_trans ?_ (csamp_inverseRadiusProduct_le hcw hN A s order hord)
  rw [csampWeight_eq]
  unfold inverseRadiusProduct
  exact Finset.prod_le_prod₀ (fun i _ => normalizedTent_nonneg
      (mul_pos (zero_lt_one.trans_le hcw) (csampRadius_pos hN0 A order i)) _)
    fun i _ => normalizedTent_le_inv
      (mul_pos (zero_lt_one.trans_le hcw) (csampRadius_pos hN0 A order i)) _

/-- The number of tents is `∑_R j_R ≤ s · #rows`. -/
theorem csamp_card_tent_le {κ : Type} [Fintype κ] (s : ℕ) (order : κ → ℕ)
    (hord : ∀ a, order a ≤ s) : Fintype.card (CSampTent order) ≤ s * Fintype.card κ := by
  rw [Fintype.card_sigma]
  calc ∑ a, Fintype.card (Fin (order a)) = ∑ a, order a := by simp
    _ ≤ ∑ _a : κ, s := Finset.sum_le_sum fun a _ => hord a
    _ = s * Fintype.card κ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end GelfondSarnak.PisotNumeration
