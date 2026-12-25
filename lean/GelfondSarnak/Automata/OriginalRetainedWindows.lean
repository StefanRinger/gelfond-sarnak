import GelfondSarnak.Automata.UniformRetainedWindows

/-!
# Uniform retained tests on the original rounded grids

The original scale-independent height cap bounds both copied populations.
It therefore supplies the finite family and cube-dimension caps needed by
the actual automaton window theorem. All constants precede the original
scale, rounded grid, cell assignment and boundary indices.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open Targets Local Parameters TestGeometry

/-- The actual digit-window length at the unchanged rounded local scale. -/
def automaticWindowLength {shape : LocalShape} (fixed : LocalFixed shape) (q : ℕ) (N : ℝ) : ℕ :=
  (Int.floor (localEpsilon fixed * (Real.log N / Real.log (q : ℝ)))).toNat

/-- Paper: b:aut-comparison, b:thm-window-transfer. With the
original single base, the selected radix is literally the corresponding
power at the unchanged rounded digit-window length. -/
theorem localRadix_automaticWindowLength {shape : LocalShape} (fixed : LocalFixed shape)
    {q : ℕ} (hbase : ∀ a, shape.base a = q) (N : ℝ) :
    localRadix fixed (localEpsilon fixed) N = q ^ automaticWindowLength fixed q N := by
  simp only [localRadix, hbase, automaticWindowLength]

/-- Paper: b:aut-comparison, b:thm-window-transfer. All original
label radices in the single-base preparation equal the selected radix;
the second floor introduces no different automaton window length. -/
theorem localBaseRadix_eq_automatic_radix {shape : LocalShape} (fixed : LocalFixed shape)
    {q : ℕ} (hq : 2 ≤ q) (hbase : ∀ a, shape.base a = q) (N : ℝ)
    (a : Fin shape.baseCount) :
    localBaseRadix fixed (localEpsilon fixed) N a = localRadix fixed (localEpsilon fixed) N := by
  rw [localBaseRadix_eq_repeated, localRadix_eq_selected]
  simp only [hbase]
  exact repeatedRadix_selected hq N (localEpsilon fixed)

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Paper: b:aut-comparison, b:thm-window-transfer. The actual
original rounded grids admit one positive automaton retained-window
exponent and constant before every sufficiently large scale. Their
population caps are proved from the original fixed height bound, not
assumed as a new analytic estimate. All actual boundary histories,
table choices and static conjugations remain uniform. -/
theorem exists_eventual_original_automata_retained_test
    (hq : 2 ≤ q) {shape : LocalShape} (fixed : LocalFixed shape)
    (hbase : ∀ a, shape.base a = q) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
        ∀ (machine : WindowRetainedIndex grid → Index)
          (cell : LocalLabel shape → ℕ → ℕ → ℂ)
          (centered : WindowRetainedIndex grid → Bool),
          centered (windowRetainedReference grid) = true →
        ∀ (parity : WindowRetainedIndex grid → ℕ)
          (incoming outgoing : ∀ j, Automaton.ImageState (S := S (machine j))),
          (∀ j, ∃ word, (M (machine j)).image Finset.univ word = (incoming j).val.1) →
          (∀ j value, retainedCellTable grid cell j value =
            (frames (machine j)).windowEntryTable hq (centered j) (parity j)
              (incoming j) (outgoing j) (automaticWindowLength fixed q N) value) →
          WindowRetainedTest grid cell saving constant := by
  let cap := Fintype.card (WindowTerminalCopy fixed) * localWindowCap fixed
  obtain ⟨saving, constant, hsaving, hconstant, huniform⟩ :=
    exists_uniform_automata_retained_test frames hq cap (cap + 1)
  let budget := max fixed.massBound (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)
  have hbudget : 0 < budget := fixed.massBound_pos.trans_le (le_max_left _ _)
  refine ⟨saving, budget * constant, hsaving, mul_pos hbudget hconstant, ?_⟩
  filter_upwards [eventually_local_height_cap fixed] with N hheight
  intro grid machine cell centered hcentered parity incoming outgoing history hcell
  have hcaps := original_lower_population_cards_le (κ := WindowTerminalCopy fixed) grid
    (fun a => (hheight grid a).1)
  have hdimension : windowLowerCubeSize grid ≤ cap + 1 := Nat.add_le_add_right hcaps.2 1
  exact huniform shape fixed N grid hcaps.1 hdimension machine cell centered hcentered parity
    incoming outgoing history (automaticWindowLength fixed q N)
    (localRadix_automaticWindowLength fixed hbase N) hcell

end
end GelfondSarnak.Automata
