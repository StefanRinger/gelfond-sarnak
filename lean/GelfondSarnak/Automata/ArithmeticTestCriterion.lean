import GelfondSarnak.Automata.ArithmeticTestMeans

/-!
# The exact finite unrestricted arithmetic test criterion

The only word-dependent data are the actual reachable minimal image
and its actual reached state. The two quotient exponents are reduced
to their proved finite orders. The resulting finite predicate is
equivalent to all original nonempty-low-word tests.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped Topology

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Uniform original letter frequencies on every fixed infinite progression. -/
def UniformProgressionLetters (M : Automaton q S) (hq : 2 ≤ q) (output : S → A) : Prop :=
  ∀ modulus : ℕ, 0 < modulus → ∀ residue : ZMod modulus, ∀ letter : A,
    Tendsto (progressionMean (fun n => if M.lsdOutput hq output n = letter then (1 : ℂ) else 0)
      modulus residue) atTop (nhds ((Fintype.card A : ℂ)⁻¹))

/-- The genuine finite set of reachable minimal image/state pairs,
with the original nonempty low-word condition retained. -/
abbrev ReachableMinimalEntry (M : Automaton q S) :=
  {entry : Automaton.ImageState (S := S) //
    M.MinimalImage entry.val.1 ∧ ∃ word : List (Fin q),
      word ≠ [] ∧ M.tracked.run word M.tracked.initial = entry}

namespace ResetFrame

variable {M : Automaton q S} (F : ResetFrame M)

/-- The actual finite entry of an original nonempty minimal low word. -/
def minimalWordEntry (word : List (Fin q)) (hnonempty : word ≠ [])
    (hminimal : M.MinimalImage (M.image Finset.univ word)) : ReachableMinimalEntry M :=
  ⟨⟨(M.image Finset.univ word, M.run word M.initial),
      M.run_mem_image word (Finset.mem_univ _)⟩,
    hminimal, word, hnonempty, by
      apply Subtype.ext
      exact M.tracked_run word M.tracked.initial⟩

/-- The exact finite test law at one genuinely reachable minimal entry. -/
def finiteArithmeticTestLaw (hq : 2 ≤ q) (output : S → A)
    (entry : ReachableMinimalEntry M) (target : Image (M := M))
    (lengthClass : Fin (F.zeroOrder hq)) (valueClass : Fin (F.incrementOrder hq)) : OutputLaw A :=
  F.basePointLaw hq target output
    ((F.zeroElement hq ^ lengthClass.val * F.increment hq ^ valueClass.val) •
      ((F.frame ⟨entry.val.val.1, entry.property.1⟩).symm
        ⟨entry.val.val.2, entry.val.property⟩))

/-- The original unrestricted nonempty-low-word tests. -/
def UniformArithmeticTests (hq : 2 ≤ q) (output : S → A) : Prop :=
  ∀ low : List (Fin q), low ≠ [] →
    ∀ hlow : M.MinimalImage (M.image Finset.univ low),
    ∀ target : Image (M := M), ∀ lengthClass valueClass : ℕ, ∀ letter : A,
      (F.arithmeticTestLaw hq output low hlow target lengthClass valueClass).mass letter =
        (Fintype.card A : ℝ)⁻¹

/-- The actual finite predicate: reachable minimal entries, both finite
quotient classes, target minimal image and output letter. -/
def UniformFiniteArithmeticTests (hq : 2 ≤ q) (output : S → A) : Prop :=
  ∀ entry : ReachableMinimalEntry M, ∀ target : Image (M := M),
    ∀ lengthClass : Fin (F.zeroOrder hq), ∀ valueClass : Fin (F.incrementOrder hq), ∀ letter : A,
      (F.finiteArithmeticTestLaw hq output entry target lengthClass valueClass).mass letter =
        (Fintype.card A : ℝ)⁻¹

/-- Paper: b:aut-test, b:automatic-normality. Reducing the two
quotient exponents leaves the entire actual test law unchanged. -/
theorem basePointLaw_mod_orders (hq : 2 ≤ q) (output : S → A)
    (target : Image (M := M)) (point : F.base) (lengthClass valueClass : ℕ) :
    F.basePointLaw hq target output
      ((F.zeroElement hq ^ lengthClass * F.increment hq ^ valueClass) • point) =
    F.basePointLaw hq target output
      ((F.zeroElement hq ^ (lengthClass % F.zeroOrder hq) *
        F.increment hq ^ (valueClass % F.incrementOrder hq)) • point) := by
  apply F.basePointLaw_eq_of_quotient
  simp only [map_mul, map_pow, zeroOrder, incrementOrder, pow_mod_orderOf]

/-- Paper: b:aut-test, b:automatic-normality. Every original
nonempty-low-word test is one of the displayed genuine finite tests. -/
theorem arithmeticTestLaw_eq_finiteArithmeticTestLaw (hq : 2 ≤ q) (output : S → A)
    (low : List (Fin q)) (hnonempty : low ≠ [])
    (hlow : M.MinimalImage (M.image Finset.univ low))
    (target : Image (M := M)) (lengthClass valueClass : ℕ) :
    F.arithmeticTestLaw hq output low hlow target lengthClass valueClass =
      F.finiteArithmeticTestLaw hq output (minimalWordEntry low hnonempty hlow) target
        ⟨lengthClass % F.zeroOrder hq, Nat.mod_lt _ (F.zeroOrder_pos hq)⟩
        ⟨valueClass % F.incrementOrder hq, Nat.mod_lt _ (F.incrementOrder_pos hq)⟩ := by
  exact F.basePointLaw_mod_orders hq output target _ lengthClass valueClass

/-- Paper: b:automatic-normality. The unrestricted test condition
is exactly finite, using actual reachable minimal pairs and the two
proved quotient orders, rather than all formal image/state pairs. -/
theorem uniformArithmeticTests_iff_finite (hq : 2 ≤ q) (output : S → A) :
    F.UniformArithmeticTests hq output ↔ F.UniformFiniteArithmeticTests hq output := by
  constructor
  · intro h entry target lengthClass valueClass letter
    obtain ⟨word, hnonempty, hword⟩ := entry.property.2
    have himage : M.image Finset.univ word = entry.val.val.1 := by
      have h := congrArg (fun state : Automaton.ImageState (S := S) => state.val.1) hword
      rw [M.tracked_run] at h
      exact h
    have hminimal : M.MinimalImage (M.image Finset.univ word) := himage ▸ entry.property.1
    have hentry : minimalWordEntry word hnonempty hminimal = entry := by
      apply Subtype.ext
      have hcanonical : (minimalWordEntry word hnonempty hminimal).val =
          M.tracked.run word M.tracked.initial := by
        apply Subtype.ext
        exact (M.tracked_run word M.tracked.initial).symm
      exact hcanonical.trans hword
    rw [← hentry]
    exact h word hnonempty hminimal target lengthClass.val valueClass.val letter
  · intro h low hnonempty hlow target lengthClass valueClass letter
    rw [F.arithmeticTestLaw_eq_finiteArithmeticTestLaw hq output low hnonempty hlow]
    exact h _ target _ _ letter

/-- Paper: b:automatic-normality. Uniform letter frequencies on
all original fixed progressions force every actual unrestricted test
law to be uniform. The positive-cylinder realization is proved in
ArithmeticTestMeans. -/
theorem uniformArithmeticTests_of_uniformProgressionLetters (hq : 2 ≤ q)
    (output : S → A) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (hprogressions : UniformProgressionLetters M hq output) :
    F.UniformArithmeticTests hq output := by
  intro low hnonempty hlow target lengthClass valueClass letter
  let test : A → ℂ := fun value => if value = letter then 1 else 0
  have htest : ∀ value : A, ‖test value‖ ≤ 1 := by
    intro value
    unfold test
    split_ifs <;> norm_num
  have hmodulus : 0 < F.incrementOrder hq * q ^ low.length :=
    mul_pos (F.incrementOrder_pos hq) (pow_pos (by omega) _)
  have hmean := F.arithmeticTestLaw_expectation_eq_progressionMean hq output test htest hzero
    low hlow target lengthClass valueClass ((Fintype.card A : ℂ)⁻¹)
    (hprogressions _ hmodulus _ letter)
  apply Complex.ofReal_injective
  rw [OutputLaw.mass_eq_indicator_expectation]
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hmean

/-- Paper: b:automatic-normality. The original progression-letter
condition implies the exact finite unrestricted test predicate. -/
theorem uniformFiniteArithmeticTests_of_uniformProgressionLetters (hq : 2 ≤ q)
    (output : S → A) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (hprogressions : UniformProgressionLetters M hq output) :
    F.UniformFiniteArithmeticTests hq output :=
  (F.uniformArithmeticTests_iff_finite hq output).mp
    (F.uniformArithmeticTests_of_uniformProgressionLetters hq output hzero hprogressions)

end ResetFrame
end
end GelfondSarnak.Automata

