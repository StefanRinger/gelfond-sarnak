import GelfondSarnak.Automata.GridFourierComparison
import GelfondSarnak.Automata.WindowContractionTheorem
import GelfondSarnak.Automata.ReachableBoundaryExpansion

/-!
# Fourier decay of a single actual centered automaton window

The constructed window theorem is specialized to one automaton and one
cube direction. There are no foreign offsets and hence no marginal
hypotheses. The resulting constants are uniform in the original input
and output image-state pairs and in the digit length.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators

/-- Paper: b:aut-progressions. Reading the original cell of a
finite-grid point recovers its actual canonical residue. -/
theorem windowReadout_grid_point {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    windowReadout Q (circleRepresentative (ZMod.toAddCircle x)) = x.val := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hfrac : Int.fract ((x.val : ℝ) / Q) = (x.val : ℝ) / Q := by
    apply Int.fract_eq_self.mpr
    exact ⟨by positivity, (div_lt_one hQ).mpr (by exact_mod_cast x.val_lt)⟩
  rw [ZMod.toAddCircle_apply, circleRepresentative_coe, hfrac,
    Local.windowReadout_eq_floor_emod (NeZero.pos Q)]
  have hmul : (Q : ℝ) * ((x.val : ℝ) / Q) = x.val := by field_simp
  rw [hmul, Int.floor_natCast, Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast x.val_lt), Int.toNat_natCast]

/-- Paper: b:aut-progressions. A single table with zero offset
on the actual finite grid is exactly its original residue function. -/
theorem haarCellProduct_single_grid {Q : ℕ} [NeZero Q] (table : ℕ → ℂ)
    (x : ZMod Q) :
    haarCellProduct ZMod.toAddCircle Q (fun _ : Fin 1 => table) (fun _ => 0) x =
      table x.val := by
  simp only [haarCellProduct, cellWindowProduct, add_zero,
    Fintype.prod_unique, windowReadout_grid_point]

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- The actual centered window, as a function on its original finite grid. -/
def centeredGridTable (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (length : ℕ)
    (x : ZMod (q ^ length)) : ℂ :=
  F.windowEntryTable hq true 0 incoming outgoing length x.val

/-- Paper: b:aut-progressions. Every actual centered grid table
has pointwise norm at most one. -/
theorem norm_centeredGridTable_le_one (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (length : ℕ)
    (x : ZMod (q ^ length)) : ‖F.centeredGridTable hq incoming outgoing length x‖ ≤ 1 :=
  F.norm_windowEntryTable_le_one hq true 0 incoming outgoing length x.val

/-- Paper: b:aut-progressions. The actual centered one-window
two-point correlation has a power saving, with constants chosen before
all digit lengths and all original tracked entry and exit states. -/
theorem exists_centeredGrid_correlation_bound (hq : 2 ≤ q) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (length : ℕ) [NeZero (q ^ length)]
        (incoming outgoing : Automaton.ImageState (S := S)),
        M.HasImageHistory incoming →
        functionWindowCorrelation (gridHaarMeasure (q ^ length))
          (F.centeredGridTable hq incoming outgoing length) 1 ≤
            constant * ((q : ℝ) ^ length) ^ (-saving) := by
  obtain ⟨data⟩ := exists_windowContractionData
    (S := fun _ : Fin 1 => S) (M := fun _ => M) (fun _ => F) hq (0 : Fin 1) 1
  refine ⟨data.saving, data.constant, data.saving_pos, data.constant_pos, ?_⟩
  intro length hlength incoming outgoing history
  have h := data.integral_grid_bound (Measure.dirac (PUnit.unit : PUnit.{1})) Set.univ
    (fun _ => true) rfl (fun _ => 0) (fun _ => incoming) (fun _ => outgoing)
    (fun _ => history) length (fun _ _ => 0) (fun _ => rfl)
    (by intro j hj; exact False.elim (hj (Subsingleton.elim _ _))) 1
    (by intro j hj; exact False.elim (hj (Subsingleton.elim _ _)))
  have htable : haarCellProduct ZMod.toAddCircle (q ^ length)
      (fun _ : Fin 1 => F.windowEntryTable hq true 0 incoming outgoing length)
      (fun _ => 0) = F.centeredGridTable hq incoming outgoing length := by
    funext x
    exact haarCellProduct_single_grid _ x
  simpa [htable] using h

/-- Paper: b:aut-progressions. All normalized Fourier
coefficients of every actual centered entry have a uniform power saving.
The theorem uses only the constructed window contraction and finite
Fourier algebra; it has no GRH or analytic input hypothesis. -/
theorem exists_centeredGrid_fourier_bound (hq : 2 ≤ q) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (length : ℕ) [NeZero (q ^ length)]
        (incoming outgoing : Automaton.ImageState (S := S)),
        M.HasImageHistory incoming → ∀ frequency : ZMod (q ^ length),
          ‖normalizedGridFourier (F.centeredGridTable hq incoming outgoing length) frequency‖ ≤
            constant * ((q : ℝ) ^ length) ^ (-saving) := by
  obtain ⟨saving, constant, hsaving, hconstant, hcorrelation⟩ :=
    F.exists_centeredGrid_correlation_bound hq
  refine ⟨saving / 2, Real.sqrt constant, by positivity, Real.sqrt_pos.mpr hconstant, ?_⟩
  intro length hlength incoming outgoing history frequency
  have hsq := (normalizedGridFourier_norm_sq_le
    (F.centeredGridTable hq incoming outgoing length)
    (F.norm_centeredGridTable_le_one hq incoming outgoing length) frequency).trans
      (hcorrelation length incoming outgoing history)
  have hroot := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hconstant.le,
    Real.sqrt_eq_rpow (((q : ℝ) ^ length) ^ (-saving)),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ length)] at hroot
  rw [show -saving * (1 / (2 : ℝ)) = -(saving / 2) by ring] at hroot
  exact hroot

end ResetFrame
end
end GelfondSarnak.Automata
