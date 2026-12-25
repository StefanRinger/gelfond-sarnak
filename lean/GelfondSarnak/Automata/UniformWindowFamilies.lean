import GelfondSarnak.Automata.WindowFiniteMeasure

/-!
# Uniform constants for all bounded copied automaton families

A fixed finite list of automata has only finitely many ordered copied
families of bounded size, distinguished indices and cube dimensions.
Taking a positive finite minimum and finite maximum therefore fixes one
saving and one constant before any original configuration or scale.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Paper: b:aut-comparison. Finitely many positive savings
and positive constants admit one common positive lower and upper bound,
including when the indexing family is empty. -/
theorem exists_finite_positive_uniform_bounds {Index : Type*} [Fintype Index]
    (saving constant : Index → ℝ) (hsaving : ∀ j, 0 < saving j)
    (hconstant : ∀ j, 0 < constant j) :
    ∃ commonSaving commonConstant : ℝ, 0 < commonSaving ∧ 0 < commonConstant ∧
      ∀ j, commonSaving ≤ saving j ∧ constant j ≤ commonConstant := by
  by_cases hnonempty : Nonempty Index
  · letI : Nonempty Index := hnonempty
    have hset : (Finset.univ : Finset Index).Nonempty := Finset.univ_nonempty
    refine ⟨Finset.univ.inf' hset saving, Finset.univ.sup' hset constant,
      (Finset.lt_inf'_iff hset).mpr (fun j _ => hsaving j), ?_, ?_⟩
    · obtain ⟨j⟩ := hnonempty
      exact (hconstant j).trans_le (Finset.le_sup' constant (Finset.mem_univ j))
    · intro j
      exact ⟨Finset.inf'_le saving (Finset.mem_univ j),
        Finset.le_sup' constant (Finset.mem_univ j)⟩
  · exact ⟨1, 1, by norm_num, by norm_num, fun j => False.elim (hnonempty ⟨j⟩)⟩

/-- A bounded ordered family of original machines, its distinguished
member and its bounded lower-cube dimension. -/
abbrev WindowFamilyChoice (Index : Type*) (sizeCap dimensionCap : ℕ) :=
  (count : Fin (sizeCap + 1)) ×
    (Fin count.val → Index) × Fin count.val × Fin (dimensionCap + 1)

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Paper: b:aut-comparison. One positive saving and one
constant work for every copied family from the original fixed finite
list, every distinguished machine and every bounded cube dimension.
All actual window data are constructed, rather than postulated. -/
theorem exists_uniform_windowContractionData (hq : 2 ≤ q) (sizeCap dimensionCap : ℕ) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (s n : ℕ), s ≤ sizeCap → n ≤ dimensionCap →
      ∀ (machine : Fin s → Index) (selected : Fin s),
        ∃ data : WindowContractionData (fun j => frames (machine j)) hq selected n,
          saving ≤ data.saving ∧ data.constant ≤ constant := by
  let Choice := WindowFamilyChoice Index sizeCap dimensionCap
  let data (choice : Choice) := Classical.choice
    (exists_windowContractionData (fun j => frames (choice.2.1 j)) hq
      choice.2.2.1 choice.2.2.2.val)
  obtain ⟨saving, constant, hsaving, hconstant, hbounds⟩ :=
    exists_finite_positive_uniform_bounds (fun choice : Choice => (data choice).saving)
      (fun choice : Choice => (data choice).constant)
      (fun choice => (data choice).saving_pos) (fun choice => (data choice).constant_pos)
  refine ⟨saving, constant, hsaving, hconstant, ?_⟩
  intro s n hs hn machine selected
  let choice : Choice := ⟨⟨s, by omega⟩, machine, selected, ⟨n, by omega⟩⟩
  exact ⟨data choice, hbounds choice⟩

end
end GelfondSarnak.Automata
