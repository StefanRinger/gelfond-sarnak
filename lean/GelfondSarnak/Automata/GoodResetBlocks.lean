import GelfondSarnak.Automata.SegmentFailures
import GelfondSarnak.Automata.ResetOccurrence

/-!
# Concrete original-offset good blocks

A test reads an actual translated middle segment and checks the lower
residue margin. A finite collection includes the high reset and all
family-specific middle resets. Its exceptional proportion is bounded by
separate exact one-offset counts, without conditioning or independence.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The arithmetic data of one original-offset reset and margin test. -/
structure OriginalResetTest (R q L : ℕ) where
  cut : ℕ
  cut_pos : 0 < cut
  segment_dvd : q ^ L * cut ∣ R
  shift : ℕ
  margin : ℕ

/-- The actual translated word examined by one reset test. -/
def OriginalResetTest.word {R q L : ℕ} (T : OriginalResetTest R q L)
    (hq : 0 < q) (d : Fin R) : DigitBlock q L :=
  finFunctionFinEquiv.symm (integerSegment T.cut (q ^ L) (pow_pos hq L)
    (d.val + T.shift))

/-- Both the actual reset and the original lower-margin test succeed. -/
def OriginalResetTest.Good {R q L r : ℕ} (T : OriginalResetTest R q L)
    (hq : 0 < q) (z : DigitBlock q r) (d : Fin R) : Prop :=
  ¬ AvoidsReset z (T.word hq d) ∧
    (d.val + T.shift) % T.cut + T.margin < T.cut

/-- Paper: b:finite-window. Every individual original-offset test
has the explicit reset-plus-boundary failure fraction. -/
theorem OriginalResetTest.failure_fraction {R q L r : ℕ}
    (T : OriginalResetTest R q L) (hR : 0 < R) (hq : 0 < q) (z : DigitBlock q r) :
    (((Finset.univ.filter fun d : Fin R => ¬ T.Good hq z d).card : ℝ) / (R : ℝ)) ≤
      resetProbability q r L + (T.margin : ℝ) / (T.cut : ℝ) := by
  let B₀ := Finset.univ.filter fun d : Fin R => AvoidsReset z (T.word hq d)
  let B₁ := Finset.univ.filter fun d : Fin R =>
    T.cut ≤ (d.val + T.shift) % T.cut + T.margin
  have hsub : (Finset.univ.filter fun d : Fin R => ¬ T.Good hq z d) ⊆ B₀ ∪ B₁ := by
    intro d hd
    have hb := (Finset.mem_filter.mp hd).2
    by_cases hreset : AvoidsReset z (T.word hq d)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreset⟩)
    · have hmargin : T.cut ≤ (d.val + T.shift) % T.cut + T.margin := by
        by_contra hn
        exact hb ⟨hreset, by omega⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmargin⟩)
  have h₀ : (B₀.card : ℝ) / (R : ℝ) ≤ resetProbability q r L := by
    have h := translated_segment_reset_fraction hR T.cut_pos hq L T.segment_dvd T.shift z
    convert h using 1
    congr 3
  have hcut : T.cut ∣ R := (dvd_mul_left T.cut (q ^ L)).trans T.segment_dvd
  have h₁ : (B₁.card : ℝ) / (R : ℝ) ≤ (T.margin : ℝ) / (T.cut : ℝ) := by
    simpa only [B₁] using translated_segment_margin_fraction hR T.cut_pos hcut T.shift T.margin
  calc
    _ ≤ ((B₀.card + B₁.card : ℕ) : ℝ) / (R : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B₀ B₁)
    _ = (B₀.card : ℝ) / (R : ℝ) + (B₁.card : ℝ) / (R : ℝ) := by
      rw [Nat.cast_add, add_div]
    _ ≤ _ := add_le_add h₀ h₁

/-- The complete original one-offset exceptional set for all chosen tests. -/
def originalResetBadSet {R q L r : ℕ} {J : Type*} [Fintype J]
    (tests : J → OriginalResetTest R q L) (hq : 0 < q) (z : DigitBlock q r) :
    Finset (Fin R) :=
  Finset.univ.filter fun d => ¬ ∀ j, (tests j).Good hq z d

/-- Paper: b:finite-window. All high and family-specific middle
tests have a combined original-offset error bounded by the sum of their
individual reset and boundary errors. -/
theorem originalResetBadSet_fraction {R q L r : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J] (tests : J → OriginalResetTest R q L)
    (hR : 0 < R) (hq : 0 < q) (z : DigitBlock q r) :
    ((originalResetBadSet tests hq z).card : ℝ) / (R : ℝ) ≤
      ∑ j, (resetProbability q r L + ((tests j).margin : ℝ) / ((tests j).cut : ℝ)) := by
  have heq : originalResetBadSet tests hq z =
      Finset.univ.biUnion (fun j => Finset.univ.filter fun d : Fin R => ¬ (tests j).Good hq z d) := by
    ext d
    simp only [originalResetBadSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, not_forall]
  rw [heq]
  exact finite_failure_union_fraction hR _ _ (fun j => (tests j).failure_fraction hR hq z)

/-- Paper: b:finite-window. A successful concrete test forces
minimum rank from every possible actual entering history at once. -/
theorem OriginalResetTest.minimal_on_good {R q L : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)
    (T : OriginalResetTest R q L) (hq : 0 < q) (d : Fin R)
    (hd : T.Good hq F.resetDigits d) (history : List (Fin q)) :
    M.MinimalImage (M.image (M.image Finset.univ history) (List.ofFn (T.word hq d))) :=
  F.minimal_image_of_not_avoidsReset (T.word hq d) history hd.1

/-- Paper: b:finite-window. The original good-block test also
protects every permitted lower perturbation simultaneously. -/
theorem OriginalResetTest.margin_on_good {R q L r : ℕ}
    (T : OriginalResetTest R q L) (hq : 0 < q) (z : DigitBlock q r) (d : Fin R)
    (hd : T.Good hq z d) (extra : ℕ) (hextra : extra ≤ T.margin) :
    (d.val + T.shift) % T.cut + extra < T.cut := by
  have h := hd.2
  omega

end
end GelfondSarnak.Automata
