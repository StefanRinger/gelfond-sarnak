import GelfondSarnak.Automata.LSDWordEnumeration
import GelfondSarnak.Automata.ControlRealization

/-!
# Common actual outgoing data from the original high test

The protected high segment is identified with a literal suffix of each
actual word. Its successful reset gives one common minimum output image,
and the original high margin gives zero outgoing integer carry.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. Every actual word in a protected family
has the same outgoing minimum image and zero outgoing carry, using only
the original high-segment reset and margin tests. Entering minimal
images may vary independently with the choice. -/
theorem protected_choices_common_outgoing {C : Type*} (hq : 2 ≤ q)
    (words : C → List (Fin q)) (L r value : ℕ) (extra : C → ℕ)
    (hlen : ∀ c, (words c).length = L + r)
    (hvalue : ∀ c, lsdWordValue (words c) = value + extra c)
    (hbase : value < q ^ (L + r))
    (hmargin : ∀ c, value % q ^ L + extra c < q ^ L)
    (hgood : ¬ AvoidsReset F.resetDigits (finFunctionFinEquiv.symm
      (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) value))) :
    ∃ V : Image (M := M), ∀ c (U : Image (M := M)),
      F.act U (words c) = V ∧ (value + extra c) / q ^ (L + r) = 0 := by
  let high := List.ofFn (finFunctionFinEquiv.symm
    (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) value))
  have hminimal : M.MinimalImage (M.image Finset.univ high) := by
    have h := F.minimal_image_of_not_avoidsReset
      (finFunctionFinEquiv.symm (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) value))
      [] hgood
    simpa only [M.image_nil, high] using h
  let V : Image (M := M) := ⟨M.image Finset.univ high, hminimal⟩
  refine ⟨V, ?_⟩
  intro c U
  have hhigh : (words c).drop L = high := by
    have h := protected_middle_eq_decoded_segment hq (words c) L r value (extra c) 0
      (by rw [hlen]) (by simpa only [mul_zero, add_zero] using hvalue c) (hmargin c)
    rw [List.take_of_length_le (by rw [List.length_drop, hlen]; omega)] at h
    exact h
  have himage : M.image Finset.univ (words c) = V.val := by
    have heq : words c = (words c).take L ++ high := by
      rw [← hhigh, List.take_append_drop]
    rw [heq]
    exact M.image_prefix_minimal_suffix ((words c).take L) high hminimal
  refine ⟨F.act_eq_of_full_minimal_image U V (words c) himage, ?_⟩
  apply Nat.div_eq_of_lt
  apply protected_add_lt_block (q ^ L) (q ^ (L + r)) value (extra c)
    (Nat.pow_pos (by omega)) _ hbase (hmargin c)
  exact ⟨q ^ r, by rw [pow_add]⟩

end
end GelfondSarnak.Automata.ResetFrame
