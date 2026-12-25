import GelfondSarnak.Automata.TranslatedBlocks
import GelfondSarnak.Automata.ResetProbability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-!
# Original one-offset failure proportions for translated segments

Both the reset test and the boundary-margin test are evaluated on the original integer
offset. Uniformity is proved separately for every test.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open scoped Classical BigOperators

/-- Paper: b:finite-window. Every predicate of an actual translated
middle segment has exactly its uniform residue fraction. -/
theorem translated_segment_fraction {R cut radix : ℕ}
    (hR : 0 < R) (hcut : 0 < cut) (hradix : 0 < radix)
    (hdiv : radix * cut ∣ R) (B : ℕ) (p : Fin radix → Prop) [DecidablePred p] :
    (((Finset.univ.filter fun d : Fin R =>
      p (integerSegment cut radix hradix (d.val + B))).card : ℝ) / (R : ℝ)) =
      ((Finset.univ.filter p).card : ℝ) / (radix : ℝ) := by
  have h := uniform_translated_integerSegment hR hcut hradix hdiv B
    (fun d => if p d then (1 : ℝ) else 0)
  simpa only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- Paper: b:finite-window. An actual translated length-L segment
misses its fixed reset with at most the disjoint-trial error proportion. -/
theorem translated_segment_reset_fraction {R cut q r : ℕ}
    (hR : 0 < R) (hcut : 0 < cut) (hq : 0 < q)
    (L : ℕ) (hdiv : q ^ L * cut ∣ R) (B : ℕ) (z : DigitBlock q r) :
    (((Finset.univ.filter fun d : Fin R => AvoidsReset z
      (finFunctionFinEquiv.symm (integerSegment cut (q ^ L) (pow_pos hq L)
        (d.val + B)))).card : ℝ) / (R : ℝ)) ≤ resetProbability q r L := by
  rw [translated_segment_fraction hR hcut (pow_pos hq L) hdiv B
    (fun v => AvoidsReset z (finFunctionFinEquiv.symm v))]
  have he : Fintype.card {v : Fin (q ^ L) //
      AvoidsReset z (finFunctionFinEquiv.symm v)} =
      Fintype.card {w : DigitBlock q L // AvoidsReset z w} :=
    Fintype.card_congr (Equiv.subtypeEquivOfSubtype
      (p := fun w : DigitBlock q L => AvoidsReset z w)
      (finFunctionFinEquiv.symm : Fin (q ^ L) ≃ DigitBlock q L))
  rw [← Fintype.card_subtype, he, Nat.cast_pow]
  exact avoidsReset_fraction_le hq z L

/-- Paper: b:finite-window. The original translated lower residue
fails an integer margin of width K with probability at most K/cut. -/
theorem translated_segment_margin_fraction {R cut : ℕ}
    (hR : 0 < R) (hcut : 0 < cut) (hdiv : cut ∣ R) (B K : ℕ) :
    (((Finset.univ.filter fun d : Fin R => cut ≤ (d.val + B) % cut + K).card : ℝ) /
      (R : ℝ)) ≤ (K : ℝ) / (cut : ℝ) := by
  have hdiv' : cut * 1 ∣ R := by simpa only [Nat.mul_one] using hdiv
  have he := translated_segment_fraction hR (show 0 < (1 : ℕ) by decide) hcut
    hdiv' B (fun v => cut ≤ v.val + K)
  have he' : (((Finset.univ.filter fun d : Fin R =>
      cut ≤ (d.val + B) % cut + K).card : ℝ) / (R : ℝ)) =
      ((Finset.univ.filter fun v : Fin cut => cut ≤ v.val + K).card : ℝ) /
        (cut : ℝ) := by
    simpa only [integerSegment, Nat.div_one] using he
  rw [he']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg cut)
  exact_mod_cast card_fin_tail_le cut K

/-- Paper: b:finite-window. Separate original-offset tests combine
by an ordinary union bound, without any joint-distribution premise. -/
theorem finite_failure_union_fraction {R : ℕ} (hR : 0 < R)
    {J : Type*} [Fintype J] [DecidableEq J]
    (bad : J → Finset (Fin R)) (bound : J → ℝ)
    (hbound : ∀ j, ((bad j).card : ℝ) / (R : ℝ) ≤ bound j) :
    (((Finset.univ.biUnion bad).card : ℝ) / (R : ℝ)) ≤ ∑ j, bound j := by
  calc
    _ ≤ ((∑ j, (bad j).card : ℕ) : ℝ) / (R : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
      exact_mod_cast Finset.card_biUnion_le
    _ = ∑ j, ((bad j).card : ℝ) / (R : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun j _ => hbound j

end
end GelfondSarnak.Automata
