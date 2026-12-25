import GelfondSarnak.Automata.RetainedWindowEntries
import GelfondSarnak.Automata.UniformWindowFamilies

/-!
# One retained-window exponent before every original configuration

The original copied populations have fixed structural size bounds. The
finite automaton list and those bounds determine one saving and constant
before grids, window lengths, table assignments and boundary states.
The conclusion is the retained-window predicate of `Targets/WindowTransfer.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory
open Targets Local Parameters

/-- Paper: b:thm-window-transfer. Decreasing a retained-window
saving and increasing its nonnegative constant preserve the exact
original test and all of its event and marginal quantifiers. -/
theorem windowRetainedTest_mono_constants
    {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    {saving saving' constant constant' : ℝ}
    (hsaving : saving' ≤ saving) (hconstant : constant ≤ constant')
    (hconstant0 : 0 ≤ constant) (h : WindowRetainedTest grid cell saving constant) :
    WindowRetainedTest grid cell saving' constant' := by
  intro Ω _ _ _ μ _ hmass E offset hoffset hbound
  have hQ : 1 ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) := by
    exact_mod_cast (localRadix_positive fixed (localEpsilon fixed) N)
  have hp : Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-saving) ≤
      Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-saving') :=
    Real.rpow_le_rpow_of_exponent_le hQ (neg_le_neg hsaving)
  exact (h Ω μ hmass E offset hoffset hbound).trans
    ((mul_le_mul_of_nonneg_left hp hconstant0).trans
      (mul_le_mul_of_nonneg_right hconstant
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Paper: b:aut-comparison, b:thm-window-transfer. The actual
finite automata provide one retained-window saving and constant before
every original grid of bounded copied-population size. Entries, tracked
boundary histories, static conjugations, lengths and data measures are
all chosen afterwards. The conclusion is exactly `WindowRetainedTest`,
not a replacement local-mean or Type-I/II assumption. -/
theorem exists_uniform_automata_retained_test (hq : 2 ≤ q) (sizeCap dimensionCap : ℕ) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (shape : LocalShape) (fixed : LocalFixed shape) (N : ℝ)
        (grid : LocalGrid fixed (localEpsilon fixed) N),
        Fintype.card (OriginalRetainedPopulation (WindowTerminalCopy fixed) grid) ≤ sizeCap →
        windowLowerCubeSize grid ≤ dimensionCap →
        ∀ (machine : WindowRetainedIndex grid → Index)
          (cell : LocalLabel shape → ℕ → ℕ → ℂ)
          (centered : WindowRetainedIndex grid → Bool),
          centered (windowRetainedReference grid) = true →
        ∀ (parity : WindowRetainedIndex grid → ℕ)
          (incoming outgoing : ∀ j, Automaton.ImageState (S := S (machine j))),
          (∀ j, ∃ word, (M (machine j)).image Finset.univ word = (incoming j).val.1) →
        ∀ (length : ℕ), localRadix fixed (localEpsilon fixed) N = q ^ length →
          (∀ j value, retainedCellTable grid cell j value =
            (frames (machine j)).windowEntryTable hq (centered j) (parity j)
              (incoming j) (outgoing j) length value) →
          WindowRetainedTest grid cell saving
            (max fixed.massBound (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound) *
              constant) := by
  obtain ⟨saving, constant, hsaving, hconstant, hdata⟩ :=
    exists_uniform_windowContractionData frames hq sizeCap dimensionCap
  refine ⟨saving, constant, hsaving, hconstant, ?_⟩
  intro shape fixed N grid hsize hdimension machine cell centered hcentered parity incoming outgoing
    history length hQ hcell
  obtain ⟨data, hsavingData, hconstantData⟩ := hdata _ _ hsize hdimension machine
    (windowRetainedReference grid)
  have hbudget : 0 ≤ max fixed.massBound
      (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound) :=
    fixed.massBound_pos.le.trans (le_max_left _ _)
  exact windowRetainedTest_mono_constants grid cell hsavingData
    (mul_le_mul_of_nonneg_left hconstantData hbudget)
    (mul_nonneg hbudget data.constant_pos.le)
    (windowRetainedTest_of_automataEntries grid cell hq (fun j => frames (machine j))
      data centered hcentered parity incoming outgoing history length hQ hcell)

end
end GelfondSarnak.Automata
