import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Functions of the top digits and of a residue class

For `cor:adm-densities`. The structured output `ν_y(α)` of an automaton depends, for all but few
`y < q ^ W`, only on the length class of `W`, on the top `B` digits of `y` and on `y` modulo a
fixed number `M` (`b:adm-cells`). `DigitCellApproximable` records this property.

`cell_sum_approx` is the resulting comparison: the sum of such a function against a nonnegative
weight `μ` is determined, up to an explicit error, by the masses that `μ` gives to the
progressions modulo `M` in the initial segments `[0, b)`. This is the comparison of weights
on the cells in the proof of `b:adm-transfer`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Finset
open scoped BigOperators

/-- A function `V` on the natural numbers is approximated by functions of the top digits, the
length class and a residue class: for every `ε > 0` there are `B`, `M` and an exceptional set `E`
of at most `ε q ^ B M` cells `(β, ρ)` such that, for `y < q ^ W` whose top digits
`β = ⌊y / q ^ (W - B)⌋` and residue `ρ = y mod M` form a cell outside `E`, the value `V y` is a
number `φ W β ρ` in `[0, 1]` that has period `D` in `W`. -/
def DigitCellApproximable (q D : ℕ) (V : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B M W₀ : ℕ) (φ : ℕ → ℕ → ℕ → ℝ) (E : Finset (ℕ × ℕ)),
    0 < M ∧ B ≤ W₀ ∧ 1 ≤ B ∧ 1 ≤ ε * (q : ℝ) ^ B ∧
    E ⊆ range (q ^ B) ×ˢ range M ∧ (E.card : ℝ) ≤ ε * ((q : ℝ) ^ B * M) ∧
    (∀ W β ρ, 0 ≤ φ W β ρ ∧ φ W β ρ ≤ 1) ∧ (∀ W β ρ, φ (W + D) β ρ = φ W β ρ) ∧
    ∀ W : ℕ, W₀ ≤ W → ∀ y : ℕ, y < q ^ W → (y / q ^ (W - B), y % M) ∉ E →
      V y = φ W (y / q ^ (W - B)) (y % M)

/-- The cell sum attached to a function `φ` of cells and an increasing function `H`: the average
over the residue classes, weighted with the increments of `H` over the cylinders of length
`h`. -/
def cellSum (n M h : ℕ) (E : Finset (ℕ × ℕ)) (φ : ℕ → ℕ → ℝ) (H : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range n ×ˢ range M,
    (if x ∈ E then 0 else φ x.1 x.2) * ((H ((x.1 + 1) * h) - H (x.1 * h)) / M)

/-- The part of the increments of `H` on the exceptional cells. -/
def badSum (M h : ℕ) (E : Finset (ℕ × ℕ)) (H : ℕ → ℝ) : ℝ :=
  ∑ x ∈ E, (H ((x.1 + 1) * h) - H (x.1 * h)) / M

theorem mem_cylinder_iff {h β y : ℕ} (hh : 0 < h) :
    y / h = β ↔ β * h ≤ y ∧ y < (β + 1) * h := by
  rw [Nat.div_eq_iff hh, Nat.add_mul, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- The comparison on cells in the proof of `b:adm-transfer`.
Let `V` take values in `[0, 1]` and be given
on `[0, n h)` by a function `φ` of the cylinder index `⌊y / h⌋ < n` and of `y mod M`, outside a set
`E` of cells. If the weight `μ ≥ 0` gives every progression modulo `M` in every initial segment
`[0, b)`, `b ≤ n h`, the mass `H b / M` up to `δ`, then `∑ μ(y) V(y)` is the cell sum up to
`4 n M δ` and the mass of the exceptional cells. -/
theorem cell_sum_approx {n M h : ℕ} (hM : 0 < M) (hh : 0 < h) (φ : ℕ → ℕ → ℝ)
    (E : Finset (ℕ × ℕ)) (hE : E ⊆ range n ×ˢ range M) (V : ℕ → ℝ)
    (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1) (hφ : ∀ β ρ, 0 ≤ φ β ρ ∧ φ β ρ ≤ 1)
    (hcell : ∀ y, y < n * h → (y / h, y % M) ∉ E → V y = φ (y / h) (y % M))
    (μ : ℕ → ℝ) (hμ : ∀ y, 0 ≤ μ y) (H : ℕ → ℝ) (δ : ℝ)
    (hH : ∀ ρ < M, ∀ b ≤ n * h, |∑ y ∈ range b with y % M = ρ, μ y - H b / M| ≤ δ) :
    |∑ y ∈ range (n * h), μ y * V y - cellSum n M h E φ H| ≤
      4 * (n * M) * δ + badSum M h E H := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hH 0 hM 0 (Nat.zero_le _))
  -- the mass of one cell
  set cell : ℕ × ℕ → Finset ℕ :=
    fun x => (range (n * h)).filter fun y => (y / h, y % M) = x with hcelldef
  have hmass : ∀ x ∈ range n ×ˢ range M,
      |∑ y ∈ cell x, μ y - (H ((x.1 + 1) * h) - H (x.1 * h)) / M| ≤ 2 * δ := by
    rintro ⟨β, ρ⟩ hx
    obtain ⟨hβ, hρ⟩ := mem_product.mp hx
    rw [mem_range] at hβ hρ
    have hle : (β + 1) * h ≤ n * h := Nat.mul_le_mul_right h hβ
    have hle' : β * h ≤ (β + 1) * h := Nat.mul_le_mul_right h (Nat.le_succ β)
    have hsplit : ∑ y ∈ cell (β, ρ), μ y =
        ∑ y ∈ range ((β + 1) * h) with y % M = ρ, μ y -
          ∑ y ∈ range (β * h) with y % M = ρ, μ y := by
      rw [eq_sub_iff_add_eq, add_comm, ← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext y
        simp only [hcelldef, mem_union, mem_filter, mem_range, Prod.mk.injEq,
          mem_cylinder_iff hh]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, ⟨h2, h3⟩, h4⟩)
          · exact ⟨by omega, h2⟩
          · exact ⟨h3, h4⟩
        · rintro ⟨h1, h2⟩
          by_cases h3 : y < β * h
          · exact Or.inl ⟨h3, h2⟩
          · exact Or.inr ⟨by omega, ⟨by omega, h1⟩, h2⟩
      · rw [disjoint_left]
        intro y h1 h2
        simp only [hcelldef, mem_filter, mem_range, Prod.mk.injEq, mem_cylinder_iff hh] at h1 h2
        omega
    have h1 := hH ρ hρ _ hle
    have h2 := hH ρ hρ _ (hle'.trans hle)
    rw [hsplit]
    rw [abs_le] at h1 h2 ⊢
    rw [sub_div]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmaps : ∀ y ∈ range (n * h), (y / h, y % M) ∈ range n ×ˢ range M := by
    intro y hy
    rw [mem_range] at hy
    exact mem_product.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hy)),
      mem_range.mpr (Nat.mod_lt _ hM)⟩
  have hfib : ∑ y ∈ range (n * h), μ y * V y =
      ∑ x ∈ range n ×ˢ range M, ∑ y ∈ cell x, μ y * V y :=
    (sum_fiberwise_of_maps_to hmaps _).symm
  have hterm : ∀ x ∈ range n ×ˢ range M,
      |∑ y ∈ cell x, μ y * V y - (if x ∈ E then 0 else φ x.1 x.2) *
          ((H ((x.1 + 1) * h) - H (x.1 * h)) / M)| ≤
        2 * δ + if x ∈ E then (H ((x.1 + 1) * h) - H (x.1 * h)) / M + 2 * δ else 0 := by
    intro x hx
    have hm := hmass x hx
    have hm0 : 0 ≤ ∑ y ∈ cell x, μ y := sum_nonneg fun y _ => hμ y
    by_cases hxE : x ∈ E
    · simp only [hxE, ite_true, zero_mul, sub_zero]
      have h1 : 0 ≤ ∑ y ∈ cell x, μ y * V y :=
        sum_nonneg fun y _ => mul_nonneg (hμ y) (hV y).1
      have h2 : ∑ y ∈ cell x, μ y * V y ≤ ∑ y ∈ cell x, μ y :=
        sum_le_sum fun y _ => mul_le_of_le_one_right (hμ y) (hV y).2
      rw [abs_of_nonneg h1]
      linarith [(abs_le.mp hm).2]
    · simp only [hxE, ite_false, add_zero]
      have h1 : ∑ y ∈ cell x, μ y * V y = φ x.1 x.2 * ∑ y ∈ cell x, μ y := by
        rw [mul_sum]
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
        have h3 := hcell y (mem_range.mp hy1) (by rw [hy2]; exact hxE)
        rw [h3, show y / h = x.1 from congrArg Prod.fst hy2,
          show y % M = x.2 from congrArg Prod.snd hy2, mul_comm]
      rw [h1, ← mul_sub, abs_mul, abs_of_nonneg (hφ x.1 x.2).1]
      calc _ ≤ 1 * (2 * δ) := mul_le_mul (hφ x.1 x.2).2 hm (abs_nonneg _) zero_le_one
        _ = 2 * δ := one_mul _
  rw [hfib, cellSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, sum_const, card_product, card_range, card_range, nsmul_eq_mul,
    ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE, sum_add_distrib, sum_const,
    nsmul_eq_mul, badSum]
  have hcard : (E.card : ℝ) ≤ (n : ℝ) * M := by
    have := card_le_card hE
    rw [card_product, card_range, card_range] at this
    exact_mod_cast this
  push_cast
  nlinarith

end GelfondSarnak.AutomaticOrbits.Densities
