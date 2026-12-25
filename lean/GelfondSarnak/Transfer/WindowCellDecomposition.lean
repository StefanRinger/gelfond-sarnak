import GelfondSarnak.Targets.WindowTransfer
import GelfondSarnak.Automata.UnitModulus

/-! # Unit-modulus expansion on the actual finite window cells

Only ordinary factors are indexed by the expansion. Retained values remain
an arbitrary unchanged multiplier. Values outside each actual cell range
are extended by one and never enter a window readout.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:thm-window-transfer.
The unit-modulus table decomposition uses only the actual finite cells.
No bound on any unused entry of the original table is required. -/
theorem exists_unitModulus_actualCell_tables {ι : Type*}
    (Q : ι → ℕ) (cell : ι → ℕ → ℂ)
    (hbound : ∀ i v, v < Q i → ‖cell i v‖ ≤ 1) :
    ∃ first second : ι → ℕ → ℂ,
      (∀ i v, ‖first i v‖ = 1) ∧ (∀ i v, ‖second i v‖ = 1) ∧
        ∀ i v, v < Q i → cell i v = (first i v + second i v) / 2 := by
  have htables (i : ι) :
      ∃ first second : Fin (Q i) → ℂ,
        (∀ v, ‖first v‖ = 1) ∧ (∀ v, ‖second v‖ = 1) ∧
          ∀ v, cell i v.val = (first v + second v) / 2 :=
    Automata.exists_unitModulus_tables (fun v : Fin (Q i) => cell i v.val)
      (fun v => hbound i v.val v.isLt)
  choose left right hleft hright hmean using htables
  let first : ι → ℕ → ℂ := fun i v => if hv : v < Q i then left i ⟨v, hv⟩ else 1
  let second : ι → ℕ → ℂ := fun i v => if hv : v < Q i then right i ⟨v, hv⟩ else 1
  refine ⟨first, second, ?_, ?_, ?_⟩
  · intro i v
    dsimp only [first]
    split_ifs with hv
    · exact hleft i ⟨v, hv⟩
    · simp
  · intro i v
    dsimp only [second]
    split_ifs with hv
    · exact hright i ⟨v, hv⟩
    · simp
  · intro i v hv
    simpa only [first, second, dif_pos hv] using hmean i ⟨v, hv⟩

/-- Paper: b:thm-window-transfer.
A finite family of ordinary windows from the supplied bounded cell family
is an exact finite mixture of unit-modulus products. All coefficients are
constant in the inner variables and have total absolute mass one. An
arbitrary retained value is left unchanged in every branch, and every
branch keeps exactly one cell factor at each original ordinary index. -/
theorem exists_unitModulus_windowCell_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {familyCount : ℕ} (family : WindowCellFamily familyCount)
    (hfamily : family.Bounded) (Q : ι → ℕ) (hQ : ∀ i, 0 < Q i)
    (assignment : ι → Fin familyCount) :
    ∃ first second : ι → ℕ → ℂ,
      (∀ i v, ‖first i v‖ = 1) ∧ (∀ i v, ‖second i v‖ = 1) ∧
      (∀ i x, windowCellValue (Q i) (family (Q i) (assignment i)) x =
        (windowCellValue (Q i) (first i) x + windowCellValue (Q i) (second i) x) / 2) ∧
      (∀ (retained : ℂ) (x : ι → ℝ),
        retained * (∏ i, windowCellValue (Q i) (family (Q i) (assignment i)) (x i)) =
          ∑ choice : ι → Bool, ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
            (retained * ∏ i, windowCellValue (Q i)
              (fun v => if choice i then first i v else second i v) (x i))) ∧
      (∀ (choice : ι → Bool) (x : ι → ℝ),
        ‖∏ i, windowCellValue (Q i)
          (fun v => if choice i then first i v else second i v) (x i)‖ = 1) ∧
      (∑ _choice : ι → Bool, ‖((2 : ℂ) ^ Fintype.card ι)⁻¹‖) = 1 := by
  obtain ⟨first, second, hfirst, hsecond, hmean⟩ :=
    exists_unitModulus_actualCell_tables Q (fun i => family (Q i) (assignment i))
      (fun i v hv => hfamily (Q i) (assignment i) v hv)
  have hreadout (i : ι) (x : ℝ) :
      windowCellValue (Q i) (family (Q i) (assignment i)) x =
        (windowCellValue (Q i) (first i) x + windowCellValue (Q i) (second i) x) / 2 :=
    hmean i (windowReadout (Q i) x) (windowReadout_lt (hQ i) x)
  refine ⟨first, second, hfirst, hsecond, hreadout, ?_, ?_, ?_⟩
  · intro retained x
    have hproduct :
        (∏ i, windowCellValue (Q i) (family (Q i) (assignment i)) (x i)) =
          ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
            ∑ choice : ι → Bool, ∏ i, windowCellValue (Q i)
              (fun v => if choice i then first i v else second i v) (x i) := by
      calc
        _ = ∏ i, (windowCellValue (Q i) (first i) (x i) +
            windowCellValue (Q i) (second i) (x i)) / 2 :=
          Finset.prod_congr rfl (fun i _ => hreadout i (x i))
        _ = _ := by
          simpa only [windowCellValue] using Automata.prod_unitModulus_average
            (fun i => windowCellValue (Q i) (first i) (x i))
            (fun i => windowCellValue (Q i) (second i) (x i))
    rw [hproduct, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro choice _
    ring
  · intro choice x
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro i _
    dsimp only [windowCellValue]
    split_ifs
    · exact hfirst i _
    · exact hsecond i _
  · exact Automata.unitModulus_expansion_mass (ι := ι)

end GelfondSarnak.Transfer
