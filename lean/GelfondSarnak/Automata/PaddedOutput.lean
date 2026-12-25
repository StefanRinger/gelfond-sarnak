import GelfondSarnak.Automata.StructuredOutput
import GelfondSarnak.Automata.FiniteDynamics

/-!
# Padding-invariant structured automatic outputs

The definition uses exactly the number-of-states zero suffix from the
paper. Before a minimum-rank image is reached it keeps the original point
mass; on a minimum-rank image it uses the actual uniform carry-kernel law.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

namespace Automaton

variable {q : ℕ} {S : Type*} (M : Automaton q S)

theorem run_replicate_eq_iterate (d : Fin q) (n : ℕ) (s : S) :
    M.run (List.replicate n d) s = ((M.step d)^[n]) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, M.run_cons, ih, Function.iterate_succ_apply]

variable [Fintype S] [DecidableEq S]

/-- Paper: b:aut-law. After the prescribed zero suffix, every tracked
state belongs to the stable image of the zero transition. -/
theorem image_after_padding_subset (d : Fin q) (w : List (Fin q)) :
    M.image Finset.univ (w ++ List.replicate (Fintype.card S) d) ⊆
      stableImage (M.step d) := by
  intro t ht
  obtain ⟨s, _, rfl⟩ := M.mem_image_iff.mp ht
  rw [M.run_append, M.run_replicate_eq_iterate]
  exact iterate_mem_stableImage _ _

/-- Paper: b:aut-law. Further zero steps cannot decrease the image
cardinality after the number-of-states suffix. -/
theorem image_card_after_padding (d : Fin q) (w : List (Fin q)) :
    (M.image (M.image Finset.univ (w ++ List.replicate (Fintype.card S) d)) [d]).card =
      (M.image Finset.univ (w ++ List.replicate (Fintype.card S) d)).card := by
  apply Finset.card_image_iff.mpr
  intro s hs t ht heq
  exact injectiveOn_stableImage (M.step d)
    (M.image_after_padding_subset d w hs) (M.image_after_padding_subset d w ht) heq

end Automaton

namespace ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-law. The structured scalar mean at a tracked word,
with the original point mass retained at a nonminimal image. -/
def wordMean (hq : 2 ≤ q) (o : S → ℂ) (w : List (Fin q)) : ℂ :=
  if h : M.MinimalImage (M.image Finset.univ w) then
    F.framedAverage hq ⟨M.image Finset.univ w, h⟩ o
      ⟨M.run w M.initial, M.run_mem_image w (Finset.mem_univ _)⟩
  else o (M.run w M.initial)

/-- Paper: b:aut-law. The final structured mean includes the exact
number-of-states high-zero suffix. The digit argument is specialized to
zero when the definition is used for automatic natural-number outputs. -/
def paddedWordMean (hq : 2 ≤ q) (zero : Fin q) (o : S → ℂ) (w : List (Fin q)) : ℂ :=
  F.wordMean hq o (w ++ List.replicate (Fintype.card S) zero)

/-- A total extension of the structured mean to finite image/state pairs. -/
def imageStateMean (hq : 2 ≤ q) (o : S → ℂ) (U : Finset S) (s : S) : ℂ :=
  if h : M.MinimalImage U then
    if hs : s ∈ U then F.framedAverage hq ⟨U, h⟩ o ⟨s, hs⟩ else o s
  else o s

theorem wordMean_eq_imageStateMean (hq : 2 ≤ q) (o : S → ℂ) (w : List (Fin q)) :
    F.wordMean hq o w = F.imageStateMean hq o (M.image Finset.univ w) (M.run w M.initial) := by
  have hs : M.run w M.initial ∈ M.image Finset.univ w :=
    M.run_mem_image w (Finset.mem_univ _)
  simp only [wordMean, imageStateMean, dif_pos hs]

/-- Paper: b:aut-law. Only the finite tracked image/state pair enters
the structured output, not the history of the word reaching that pair. -/
theorem wordMean_eq_of_image_state (hq : 2 ≤ q) (o : S → ℂ) (u v : List (Fin q))
    (himage : M.image Finset.univ u = M.image Finset.univ v)
    (hstate : M.run u M.initial = M.run v M.initial) :
    F.wordMean hq o u = F.wordMean hq o v := by
  rw [F.wordMean_eq_imageStateMean, F.wordMean_eq_imageStateMean, himage, hstate]

/-- Paper: b:aut-law. Output-preserving transitions preserve the
structured mean once they preserve the tracked image cardinality. -/
theorem wordMean_append_of_card (hq : 2 ≤ q) (o : S → ℂ) (u w : List (Fin q))
    (hcard : (M.image (M.image Finset.univ u) w).card = (M.image Finset.univ u).card)
    (ho : ∀ s : S, o (M.run w s) = o s) :
    F.wordMean hq o (u ++ w) = F.wordMean hq o u := by
  rw [F.wordMean_eq_imageStateMean, F.wordMean_eq_imageStateMean, M.image_append, M.run_append]
  have hmem : M.run u M.initial ∈ M.image Finset.univ u :=
    M.run_mem_image u (Finset.mem_univ _)
  have hmemw := M.run_mem_image w hmem
  by_cases hu : M.MinimalImage (M.image Finset.univ u)
  · have huw := hu.image M w
    simp only [imageStateMean, dif_pos huw, dif_pos hu, dif_pos hmem, dif_pos hmemw]
    exact F.framedAverage_eq_of_output_invariant hq
      ⟨M.image Finset.univ u, hu⟩ w o ho
      ⟨M.run u M.initial, M.run_mem_image u (Finset.mem_univ _)⟩
  · have huw : ¬ M.MinimalImage (M.image (M.image Finset.univ u) w) := by
      intro h
      apply hu
      refine ⟨⟨u, rfl⟩, ?_⟩
      intro v
      rw [← hcard]
      exact h.2 v
    simp only [imageStateMean, dif_neg huw, dif_neg hu, ho]

/-- Paper: b:aut-law. One further high zero leaves the structured
mean unchanged after the prescribed padding. -/
theorem paddedWordMean_append_zero (hq : 2 ≤ q) (zero : Fin q) (o : S → ℂ)
    (ho : ∀ s : S, o (M.step zero s) = o s) (w : List (Fin q)) :
    F.paddedWordMean hq zero o (w ++ [zero]) = F.paddedWordMean hq zero o w := by
  have hcomm : [zero] ++ List.replicate (Fintype.card S) zero =
      List.replicate (Fintype.card S) zero ++ [zero] := by
    change zero :: List.replicate (Fintype.card S) zero =
      List.replicate (Fintype.card S) zero ++ [zero]
    rw [← List.replicate_succ, ← List.replicate_succ']
  unfold paddedWordMean
  rw [List.append_assoc, hcomm, ← List.append_assoc]
  exact F.wordMean_append_of_card hq o _ [zero] (M.image_card_after_padding zero w)
    (fun s => ho s)

/-- Paper: b:aut-law. Arbitrarily much additional high-zero padding
preserves the exact finite orbit mean. -/
theorem paddedWordMean_append_zeroes (hq : 2 ≤ q) (zero : Fin q) (o : S → ℂ)
    (ho : ∀ s : S, o (M.step zero s) = o s) (w : List (Fin q)) (k : ℕ) :
    F.paddedWordMean hq zero o (w ++ List.replicate k zero) =
      F.paddedWordMean hq zero o w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, F.paddedWordMean_append_zero hq zero o ho, ih]

/-- Paper: b:aut-law. The padded structured output preserves the
original bound, including the nonminimal branch. -/
theorem norm_wordMean_le (hq : 2 ≤ q) (o : S → ℂ) (B : ℝ)
    (ho : ∀ s : S, ‖o s‖ ≤ B) (w : List (Fin q)) : ‖F.wordMean hq o w‖ ≤ B := by
  unfold wordMean
  split_ifs with h
  · exact F.norm_framedAverage_le hq _ o B ho _
  · exact ho _

theorem norm_paddedWordMean_le (hq : 2 ≤ q) (zero : Fin q) (o : S → ℂ) (B : ℝ)
    (ho : ∀ s : S, ‖o s‖ ≤ B) (w : List (Fin q)) :
    ‖F.paddedWordMean hq zero o w‖ ≤ B := F.norm_wordMean_le hq o B ho _

@[simp] theorem wordMean_const (hq : 2 ≤ q) (c : ℂ) (w : List (Fin q)) :
    F.wordMean hq (fun _ => c) w = c := by
  unfold wordMean
  split_ifs <;> simp

@[simp] theorem paddedWordMean_const (hq : 2 ≤ q) (zero : Fin q) (c : ℂ)
    (w : List (Fin q)) : F.paddedWordMean hq zero (fun _ => c) w = c :=
  F.wordMean_const hq c _

end
end ResetFrame
end GelfondSarnak.Automata
