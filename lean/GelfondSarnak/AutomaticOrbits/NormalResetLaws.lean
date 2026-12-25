import GelfondSarnak.AutomaticOrbits.NormalStatements
import GelfondSarnak.Automata.ResetOccurrence
import GelfondSarnak.Automata.ResetPowerSaving
import GelfondSarnak.Automata.ArithmeticTestCylinders

/-!
# Structured laws after a reset occurrence

Paper: proof of `b:automatic-normality` ("If they pass, all `y < q^W` whose digits contain `z`
have uniform `ν_y`"; "On every remaining input the actual test is required and its law is
uniform").

* `normal_minimal_of_reset_factor`: a word containing the reset word `z = F.word` as a factor has
  minimal image.
* `normal_paddedLaw_eq_test_of_minimal`: after a minimal low word the structured law is the test
  law with the literal length and value classes of the tail.
* `normal_law_uniform_of_reset_unrestricted`: if all unrestricted tests pass, `ν_y` is uniform
  whenever the digit block at positions `[a, a+B)` of `y < q^W` contains `z`.
* `normal_law_uniform_of_reset_required`: the same for `y = ⌊F(n)⌋` under the required tests
  only (the test of the actual low word and value class is required, witnessed by `n`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.Targets

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: `b:automatic-structure` ("a smaller image would contradict minimality"). A word
containing the reset word as a factor has minimal image. -/
theorem normal_minimal_of_reset_factor (u v : List (Fin q)) :
    M.MinimalImage (M.image Finset.univ (u ++ (F.word ++ v))) := by
  simpa only [M.image_nil] using F.minimal_image_of_reset_occurrence [] u v

/-- Paper: `b:aut-test-data`. After a minimal low word the whole structured law is the test
law with the literal final image, tail length and tail value. -/
theorem normal_paddedLaw_eq_test_of_minimal (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (low tail : List (Fin q)) (hlow : M.MinimalImage (M.image Finset.univ low)) :
    F.paddedWordLaw hq ⟨0, by omega⟩ output (low ++ tail) =
      F.arithmeticTestLaw hq output low hlow (F.act ⟨M.image Finset.univ low, hlow⟩ tail)
        tail.length (lsdWordValue tail) :=
  F.paddedWordLaw_eq_arithmeticTestLaw hq _ output hzero low hlow tail _ _ _ rfl
    (Nat.ModEq.refl _) (Nat.ModEq.refl _)

/-- The fixed window word of `y < q^W` split at `a + B`, with the low part split at `a`. -/
theorem normal_fixedWord_split (hq : 2 ≤ q) (W a B y : ℕ) (haB : a + B ≤ W) :
    fixedLSDWord (q := q) (by omega) W y =
      (fixedLSDWord (q := q) (by omega) a y ++ fixedLSDWord (q := q) (by omega) B (y / q ^ a)) ++
        fixedLSDWord (q := q) (by omega) (W - (a + B)) (y / q ^ (a + B)) := by
  have h1 := fixedLSDWord_split hq (a + B) (W - (a + B)) y
  rw [Nat.add_sub_of_le haB] at h1
  rw [h1, fixedLSDWord_split hq a B y]

/-- Paper: proof of `b:automatic-normality`, "If they pass, all `y < q^W` whose digits contain
`z` have uniform `ν_y`". -/
theorem normal_law_uniform_of_reset_unrestricted (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (htests : F.UniformArithmeticTests hq output)
    (W a B y : ℕ) (hy : y < q ^ W) (haB : a + B ≤ W) (u v : List (Fin q))
    (hblock : fixedLSDWord (q := q) (by omega) B (y / q ^ a) = u ++ (F.word ++ v))
    (letter : A) :
    (F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq y)).mass letter =
      (Fintype.card A : ℝ)⁻¹ := by
  set low := fixedLSDWord (q := q) (by omega) a y ++ u
  have hlow : M.MinimalImage (M.image Finset.univ (low ++ (F.word ++ v))) :=
    normal_minimal_of_reset_factor F low v
  have hsplit := normal_fixedWord_split hq W a B y haB
  rw [hblock] at hsplit
  have hword : fixedLSDWord (q := q) (by omega) W y =
      (low ++ (F.word ++ v)) ++
        fixedLSDWord (q := q) (by omega) (W - (a + B)) (y / q ^ (a + B)) := by
    rw [hsplit]; simp only [low, List.append_assoc]
  rw [← F.paddedWordLaw_fixedLSDWord hq output hzero W y hy, hword,
    normal_paddedLaw_eq_test_of_minimal F hq output hzero _ _ hlow]
  have hne : low ++ (F.word ++ v) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_nil] at this
    have := List.length_pos_of_ne_nil F.word_nonempty
    omega
  exact htests _ hne hlow _ _ _ letter

/-- Paper: proof of `b:automatic-normality`, "On every remaining input the actual test is
required and its law is uniform": for `y = ⌊F(n)⌋ ≥ 0`, `y < q^W`, whose digit block at positions
`[a, a+B)` contains `z`, the required tests give a uniform `ν_y`. -/
theorem normal_law_uniform_of_reset_required (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (input : AdmissibleInput) (htests : RequiredTestsUniform F hq input output)
    (n : ℕ) (hnonneg : 0 ≤ ⌊input.eval (n : ℝ)⌋)
    (W a B : ℕ) (hy : ⌊input.eval (n : ℝ)⌋.toNat < q ^ W) (haB : a + B ≤ W)
    (u v : List (Fin q))
    (hblock : fixedLSDWord (q := q) (by omega) B (⌊input.eval (n : ℝ)⌋.toNat / q ^ a) =
      u ++ (F.word ++ v))
    (letter : A) :
    (F.paddedWordLaw hq ⟨0, by omega⟩ output
        (lsdDigits hq ⌊input.eval (n : ℝ)⌋.toNat)).mass letter = (Fintype.card A : ℝ)⁻¹ := by
  set y := ⌊input.eval (n : ℝ)⌋.toNat with hydef
  have hqpos : 0 < q := by omega
  set low := fixedLSDWord (q := q) (by omega) a y ++ u
  set tail := fixedLSDWord (q := q) (by omega) (W - (a + B)) (y / q ^ (a + B))
  have hlow : M.MinimalImage (M.image Finset.univ (low ++ (F.word ++ v))) :=
    normal_minimal_of_reset_factor F low v
  have hsplit := normal_fixedWord_split hq W a B y haB
  have hlowEq : fixedLSDWord (q := q) (by omega) (a + B) y = low ++ (F.word ++ v) := by
    rw [fixedLSDWord_split hq a B y, hblock]; simp only [low, List.append_assoc]
  rw [hblock] at hsplit
  have hword : fixedLSDWord (q := q) (by omega) W y = (low ++ (F.word ++ v)) ++ tail := by
    rw [hsplit]; simp only [low, tail, List.append_assoc]
  rw [← F.paddedWordLaw_fixedLSDWord hq output hzero W y hy, hword,
    normal_paddedLaw_eq_test_of_minimal F hq output hzero _ _ hlow]
  have hne : low ++ (F.word ++ v) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_nil] at this
    have := List.length_pos_of_ne_nil F.word_nonempty
    omega
  refine htests _ hne hlow _ _ _ ?_ letter
  -- the test is required: `n` itself is a witness
  have hlen : (low ++ (F.word ++ v)).length = a + B := by
    rw [← hlowEq, fixedLSDWord_length]
  have hval : lsdWordValue (low ++ (F.word ++ v)) +
      q ^ (low ++ (F.word ++ v)).length * lsdWordValue tail = y := by
    rw [hlen, ← hlowEq, fixedLSDWord_value]
    have htail : lsdWordValue tail = y / q ^ (a + B) := by
      apply fixedLSDWord_value_of_lt
      exact fixed_upper_quotient_lt hqpos W (a + B) y haB hy
    rw [htail]
    exact Nat.mod_add_div y (q ^ (a + B))
  cases input with
  | polynomial P _ _ =>
      intro _
      refine ⟨(n : ℤ), ?_⟩
      rw [hval]
      have hyz : ((y : ℕ) : ℤ) = ⌊P.eval (n : ℝ)⌋ := by
        rw [hydef]; exact Int.toNat_of_nonneg hnonneg
      simp only [Int.cast_natCast]
      rw [hyz]
  | power _ _ _ _ _ => trivial

end GelfondSarnak.AutomaticOrbits
