import GelfondSarnak.Automata.FixedNaturalOutputs

/-!
# The actual structured law determined by two reset ends

The arithmetic transition quotient is connected to the complete finite
orbit law. A common minimal lower word fixes the starting frame point;
a common minimal upper word fixes the final image. Equal middle lengths
and equal upper word values modulo the increment order then give equal
actual laws, including the prescribed fixed terminal zero padding.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: thm:automatic-orbit, b:aut-law. Equal transition
cosets give exactly equal uniform normal-subgroup orbit averages. -/
theorem orbitAverage_eq_of_quotient {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] (K : Subgroup G) [K.Normal] (f : X → ℂ) (g h : G) (x : X)
    (heq : (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk h) :
    orbitAverage K f (g • x) = orbitAverage K f (h • x) := by
  let k : K := ⟨g / h, QuotientGroup.eq_iff_div_mem.mp heq⟩
  have hinvariant := orbitAverage_invariant K f k (h • x)
  change orbitAverage K f ((g / h) • (h • x)) = orbitAverage K f (h • x) at hinvariant
  simpa only [div_eq_mul_inv, mul_smul, inv_smul_smul] using hinvariant

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-law, b:aut-quotient. The actual coordinate of
the transitioned state is exactly the transition-group action on its
original frame coordinate. -/
theorem frameCoordinate_imageMap (U : Image (M := M)) (word : List (Fin q)) (state : U.val) :
    (F.frame (F.act U word)).symm (M.imageMap U.val word state) =
      F.groupTransition U word • ((F.frame U).symm state) := by
  apply Subtype.ext
  change M.run F.word (M.run word state) =
    M.run F.word (M.run word (F.frame U ((F.frame U).symm state)))
  rw [Equiv.apply_symm_apply]

/-- Paper: thm:automatic-orbit, b:aut-law. Equal actual
exiting images and equal arithmetic transition cosets imply equality
of every structured scalar output, without a law-equality premise. -/
theorem framedAverage_eq_of_transitionCoset (hq : 2 ≤ q) (U : Image (M := M))
    (first second : List (Fin q)) (output : S → ℂ) (state : U.val)
    (himage : F.act U first = F.act U second)
    (hquotient : F.quotientHom hq (F.groupTransition U first) =
      F.quotientHom hq (F.groupTransition U second)) :
    F.framedAverage hq (F.act U first) output (M.imageMap U.val first state) =
      F.framedAverage hq (F.act U second) output (M.imageMap U.val second state) := by
  unfold framedAverage
  rw [F.frameCoordinate_imageMap, F.frameCoordinate_imageMap, himage]
  exact orbitAverage_eq_of_quotient (F.carryKernel hq) _
    (F.groupTransition U first) (F.groupTransition U second) _ hquotient

/-- Paper: thm:automatic-orbit, b:aut-law. After the actual
minimal lower word the structured scalar output is the genuine framed
orbit average at the actual continued state. -/
theorem wordMean_after_minimal_low (hq : 2 ≤ q) (output : S → ℂ)
    (low : List (Fin q)) (hlow : M.MinimalImage (M.image Finset.univ low))
    (tail : List (Fin q)) :
    F.wordMean hq output (low ++ tail) =
      F.framedAverage hq (F.act ⟨M.image Finset.univ low, hlow⟩ tail) output
        (M.imageMap (M.image Finset.univ low) tail
          ⟨M.run low M.initial, M.run_mem_image low (Finset.mem_univ _)⟩) := by
  rw [F.wordMean_eq_imageStateMean, M.image_append, M.run_append]
  have hstate := M.run_mem_image tail (M.run_mem_image low (Finset.mem_univ M.initial))
  simp only [imageStateMean, dif_pos (hlow.image M tail), dif_pos hstate]
  rfl

/-- Paper: thm:automatic-orbit, b:aut-law. Equal final
images and actual transition cosets identify the whole finite law after
the same minimal lower word, not just one distinguished expectation. -/
theorem wordLaw_eq_of_transitionCoset {A : Type*} [Fintype A]
    (hq : 2 ≤ q) (output : S → A) (low : List (Fin q))
    (hlow : M.MinimalImage (M.image Finset.univ low)) (first second : List (Fin q))
    (himage : F.act ⟨M.image Finset.univ low, hlow⟩ first =
      F.act ⟨M.image Finset.univ low, hlow⟩ second)
    (hquotient : F.quotientHom hq (F.groupTransition ⟨M.image Finset.univ low, hlow⟩ first) =
      F.quotientHom hq (F.groupTransition ⟨M.image Finset.univ low, hlow⟩ second)) :
    F.wordLaw hq output (low ++ first) = F.wordLaw hq output (low ++ second) := by
  apply OutputLaw.ext
  intro a
  apply Complex.ofReal_injective
  rw [OutputLaw.mass_eq_indicator_expectation, OutputLaw.mass_eq_indicator_expectation,
    F.wordLaw_expectation, F.wordLaw_expectation,
    F.wordMean_after_minimal_low hq _ low hlow, F.wordMean_after_minimal_low hq _ low hlow]
  exact F.framedAverage_eq_of_transitionCoset hq _ first second _ _ himage hquotient

/-- Paper: thm:automatic-orbit, b:aut-law. The prescribed
fixed terminal padding transports equal image/coset laws to equal actual
padded laws, for every output and without any extra invariance assumption. -/
theorem paddedWordLaw_eq_of_transitionCoset {A : Type*} [Fintype A]
    (hq : 2 ≤ q) (zero : Fin q) (output : S → A) (low : List (Fin q))
    (hlow : M.MinimalImage (M.image Finset.univ low)) (first second : List (Fin q))
    (himage : F.act ⟨M.image Finset.univ low, hlow⟩ first =
      F.act ⟨M.image Finset.univ low, hlow⟩ second)
    (hquotient : F.quotientHom hq (F.groupTransition ⟨M.image Finset.univ low, hlow⟩ first) =
      F.quotientHom hq (F.groupTransition ⟨M.image Finset.univ low, hlow⟩ second)) :
    F.paddedWordLaw hq zero output (low ++ first) =
      F.paddedWordLaw hq zero output (low ++ second) := by
  let padding := List.replicate (Fintype.card S) zero
  have himage' : F.act ⟨M.image Finset.univ low, hlow⟩ (first ++ padding) =
      F.act ⟨M.image Finset.univ low, hlow⟩ (second ++ padding) := by
    rw [F.act_append, F.act_append, himage]
  have hquotient' :
      F.quotientHom hq (F.groupTransition ⟨M.image Finset.univ low, hlow⟩ (first ++ padding)) =
      F.quotientHom hq (F.groupTransition ⟨M.image Finset.univ low, hlow⟩ (second ++ padding)) := by
    rw [F.groupTransition_append, F.groupTransition_append, map_mul, map_mul, himage, hquotient]
  simpa only [paddedWordLaw, List.append_assoc] using
    F.wordLaw_eq_of_transitionCoset hq output low hlow (first ++ padding) (second ++ padding)
      himage' hquotient'

/-- Paper: thm:automatic-orbit. A minimal upper word
sends every actual minimal incoming image onto its own full image. -/
theorem act_eq_minimal_word_image (U : Image (M := M)) (word : List (Fin q))
    (hword : M.MinimalImage (M.image Finset.univ word)) :
    F.act U word = ⟨M.image Finset.univ word, hword⟩ := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · exact M.image_mono (Finset.subset_univ U.val) word
  · change (M.image Finset.univ word).card ≤ (M.image U.val word).card
    rw [U.property.card_image M word]
    exact (hword.card_eq M U.property).le

/-- Paper: b:aut-quotient, thm:automatic-orbit. Equal
literal lengths and equal base values modulo the actual increment order
give equal arithmetic transition cosets. -/
theorem quotient_word_eq_of_length_value (hq : 2 ≤ q) (U : Image (M := M))
    (first second : List (Fin q)) (hlength : first.length = second.length)
    (hvalue : Nat.ModEq (F.incrementOrder hq) (lsdWordValue first) (lsdWordValue second)) :
    F.quotientHom hq (F.groupTransition U first) =
      F.quotientHom hq (F.groupTransition U second) := by
  rw [F.quotient_word, F.quotient_word, hlength]
  congr 1
  exact pow_eq_pow_of_modEq hvalue (pow_orderOf_eq_one _)

/-- Paper: thm:automatic-orbit, b:aut-law. The two actual
minimal word ends, the actual middle length, and the surviving arithmetic
upper-word class determine the entire prescribed padded structured law. -/
theorem paddedWordLaw_eq_of_two_ends {A : Type*} [Fintype A]
    (hq : 2 ≤ q) (zero : Fin q) (output : S → A)
    (low first second high : List (Fin q))
    (hlow : M.MinimalImage (M.image Finset.univ low))
    (hhigh : M.MinimalImage (M.image Finset.univ high))
    (hlength : first.length = second.length)
    (hvalue : Nat.ModEq (F.incrementOrder hq)
      (lsdWordValue (first ++ high)) (lsdWordValue (second ++ high))) :
    F.paddedWordLaw hq zero output (low ++ (first ++ high)) =
      F.paddedWordLaw hq zero output (low ++ (second ++ high)) := by
  apply F.paddedWordLaw_eq_of_transitionCoset hq zero output low hlow (first ++ high) (second ++ high)
  · rw [F.act_append, F.act_append, F.act_eq_minimal_word_image _ high hhigh,
      F.act_eq_minimal_word_image _ high hhigh]
  · apply F.quotient_word_eq_of_length_value hq _ (first ++ high) (second ++ high)
    · simp only [List.length_append, hlength]
    · exact hvalue

end ResetFrame
end
end GelfondSarnak.Automata
