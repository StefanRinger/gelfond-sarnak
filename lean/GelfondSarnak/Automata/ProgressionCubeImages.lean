import GelfondSarnak.Automata.RoundedImages

/-!
# The actual first geometric family of the window argument

The finite family is indexed by a progression position and two subsets
of cube coordinates. Its rounded lower inputs have exactly the image
at p - |S| + |S intersect I|. Empty vertices include the flat comparison.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

/-- The actual progression index reached at one vertex of a selected
subcube. The proof records both finite bounds needed by the construction. -/
def progressionCubePosition {J : Type*} [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Fin (n + 1)) (S I : Finset J) (hp : Fintype.card J ≤ p.val) : Fin (n + 1) :=
  ⟨p.val - S.card + (S ∩ I).card, by
    have hS : S.card ≤ Fintype.card J := Finset.card_le_univ S
    have hI : (S ∩ I).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    omega⟩

@[simp] theorem progressionCubePosition_val {J : Type*} [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Fin (n + 1)) (S I : Finset J) (hp : Fintype.card J ≤ p.val) :
    (progressionCubePosition p S I hp).val = p.val - S.card + (S ∩ I).card := rfl

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:aut-vertex-tuples (actual lower-word realization).
A single sufficiently large block length realizes every desired
p - |S| + |S intersect I| minimal image of the first comparison family,
including flat comparisons and every incoming carry at most a + 1.
The integer inputs, finite words, lengths and images are all explicit. -/
theorem progressionCube_common_images {J : Type*} [Fintype J] [DecidableEq J]
    (hq : 2 ≤ q) (n : ℕ) (x₀ t : ℝ) (w : Fin (n + 1) → List (Fin q))
    (hword : ∀ i, M.MinimalImage (M.image Finset.univ (w i)))
    (hpoint : ∀ i : Fin (n + 1), x₀ + (i.val : ℝ) * t ∈ lsdWordCylinder (w i)) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (p : Fin (n + 1)) (hp : Fintype.card J ≤ p.val) (T I : Finset J),
      ∀ carry : ℕ, carry ≤ Fintype.card J + 1 →
        ∃ v : List (Fin q), v.length = L ∧
          (lsdWordValue v : ℤ) = roundedCubeInput (q ^ L)
            (x₀ + ((p.val - T.card : ℕ) : ℝ) * t) t (T ∩ I).card carry ∧
          M.image Finset.univ v = M.image Finset.univ (w (progressionCubePosition p T I hp)) := by
  classical
  let X := {z : Fin (n + 1) × Finset J × Finset J // Fintype.card J ≤ z.1.val}
  let k : X → ℕ := fun z => (z.val.2.1 ∩ z.val.2.2).card
  let start : X → ℝ := fun z => x₀ + ((z.val.1.val - z.val.2.1.card : ℕ) : ℝ) * t
  let word : X → List (Fin q) := fun z =>
    w (progressionCubePosition z.val.1 z.val.2.1 z.val.2.2 z.property)
  have hk : ∀ z : X, k z ≤ Fintype.card J := by
    intro z
    exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_le_univ z.val.2.1)
  have hw : ∀ z : X, M.MinimalImage (M.image Finset.univ (word z)) := fun z => hword _
  have hpt : ∀ z : X, start z + (k z : ℝ) * t ∈ lsdWordCylinder (word z) := by
    intro z
    have heq : start z + (k z : ℝ) * t =
        x₀ + ((progressionCubePosition z.val.1 z.val.2.1 z.val.2.2 z.property).val : ℝ) * t := by
      simp only [start, k, progressionCubePosition_val, Nat.cast_add]
      ring
    rw [heq]
    exact hpoint _
  obtain ⟨L₀, hL₀⟩ := M.roundedCubeInput_common_images hq (Fintype.card J) k start
    (fun _ => t) word hk hw hpt
  refine ⟨L₀, ?_⟩
  intro L hL p hp T I carry hc
  exact hL₀ L hL ⟨(p, T, I), hp⟩ carry hc

end Automaton
end
end GelfondSarnak.Automata
