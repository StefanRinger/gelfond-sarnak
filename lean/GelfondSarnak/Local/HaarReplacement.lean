module

public import GelfondSarnak.Local.WindowPartition

@[expose] public section

/-! # Haar replacement of the actual finite product of shifted windows -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- A finite product in its original shifted digit grids. -/
def shiftedWindowProduct {ι : Type*} (s : Finset ι) (q Q : ι → ℕ)
    (w : ι → ℕ → ℝ) (offset : ι → ℝ) (x : UnitAddCircle) : ℂ :=
  ∏ i ∈ s, circleWindow (q i) (Q i) (w i) (x + (offset i : UnitAddCircle))

@[simp] theorem norm_shiftedWindowProduct {ι : Type*} (s : Finset ι) (q Q : ι → ℕ)
    (w : ι → ℕ → ℝ) (offset : ι → ℝ) (x : UnitAddCircle) :
    ‖shiftedWindowProduct s q Q w offset x‖ = 1 := by
  simp only [shiftedWindowProduct, norm_prod, norm_circleWindow, Finset.prod_const_one]

/-- The actual product is constant on each of its common partition cells. -/
theorem shiftedWindowProduct_cell_constant {ι : Type*} (s : Finset ι) (q Q : ι → ℕ)
    (hQ : ∀ i ∈ s, 0 < Q i) (w : ι → ℕ → ℝ) (offset : ι → ℝ)
    (a : (windowPartition s Q offset).points) (x : ℝ) (hax : a.val ≤ x)
    (hxnext : x < (windowPartition s Q offset).next a.val) :
    shiftedWindowProduct s q Q w offset (x : UnitAddCircle) =
      shiftedWindowProduct s q Q w offset (a.val : UnitAddCircle) := by
  unfold shiftedWindowProduct
  apply Finset.prod_congr rfl
  intro i hi
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, circleWindow_coe, circleWindow_coe]
  unfold digitWindow
  rw [windowReadout_cell_constant s Q offset hi (hQ i hi) a x hax hxnext]

/-- Paper: lower elimination in b:local-window.
The actual window product has a finite arc representation of linear size. -/
theorem shiftedWindowProduct_expansion {ι : Type*} (s : Finset ι) (q Q : ι → ℕ)
    (hQ : ∀ i ∈ s, 0 < Q i) (w : ι → ℕ → ℝ) (offset : ι → ℝ) (x : UnitAddCircle) :
    shiftedWindowProduct s q Q w offset x =
      ∑ a : (windowPartition s Q offset).points,
        arcStep ((windowPartition s Q offset).cell a)
          (shiftedWindowProduct s q Q w offset (a.val : UnitAddCircle)) x :=
  (windowPartition s Q offset).expansion _
    (shiftedWindowProduct_cell_constant s q Q hQ w offset) x

/-- Paper: lower elimination in b:local-window.
Haar replacement has the required linear jump count for the actual product,
uniformly in all shifts and digit weights. Negative weights include conjugated
cube factors, and all sample atoms and half-open endpoints are retained. -/
theorem shiftedWindowProduct_haar_error {ι κ : Type*} [Fintype κ]
    (p : FiniteLaw κ) (u : κ → UnitAddCircle) (s : Finset ι) (q Q : ι → ℕ)
    (hQ : ∀ i ∈ s, 0 < Q i) (w : ι → ℕ → ℝ) (offset : ι → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdiscrepancy : ∀ A : ArcSet,
      |p.real (fun k => if u k ∈ A.carrier then 1 else 0) - A.length| ≤ ε) :
    ‖p.complex (fun k => shiftedWindowProduct s q Q w offset (u k)) -
      ∫ x, shiftedWindowProduct s q Q w offset x‖ ≤
        (2 + ∑ i ∈ s, (Q i : ℝ)) * ε := by
  let P := windowPartition s Q offset
  have h := represented_window_discrepancy p u (shiftedWindowProduct s q Q w offset)
    P.cell (fun a => shiftedWindowProduct s q Q w offset (a.val : UnitAddCircle))
    (shiftedWindowProduct_expansion s q Q hQ w offset)
    (by intro a; exact (norm_shiftedWindowProduct s q Q w offset _).le) hε hdiscrepancy
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hε
  have hc := windowPartition_card_le s Q offset
  simpa only [Fintype.card_coe, P, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum] using
    (show ((windowPartition s Q offset).points.card : ℝ) ≤
      ((2 + ∑ i ∈ s, Q i : ℕ) : ℝ) by exact_mod_cast hc)

end GelfondSarnak.Local
