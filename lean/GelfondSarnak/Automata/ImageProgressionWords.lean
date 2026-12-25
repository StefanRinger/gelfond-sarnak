import GelfondSarnak.Automata.CylinderOverlap

/-!
# Concrete witnessing words along actual colour progressions

Open dense real colours now produce a finite list of actual digit words.
The initial constant image segment and the prescribed final image follow
from the proved uniqueness of the actual cylinder colours.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. Every pair of ordered actual colour
witnesses admits a short progression with concrete witnessing words.
All word images are minimal, the first a+1 images equal the prescribed
initial image, and the final image is the prescribed endpoint image. -/
theorem exists_minimalImage_progression_words (hq : 2 ≤ q)
    (U V : Image (M := M)) (u v : ℝ)
    (hu : u ∈ F.minimalColor U) (hv : v ∈ F.minimalColor V)
    (huv : u < v) (a : ℕ) :
    ∃ (n : ℕ) (x t : ℝ) (w : Fin (n + 1) → List (Fin q)),
      a < n ∧ 0 < t ∧ (n : ℝ) * t = v - u ∧
      (∀ i, M.MinimalImage (M.image Finset.univ (w i))) ∧
      (∀ i : Fin (n + 1), x + (i.val : ℝ) * t ∈ lsdWordCylinder (w i)) ∧
      (∀ i : Fin (n + 1), i.val ≤ a → M.image Finset.univ (w i) = U.val) ∧
      M.image Finset.univ (w (Fin.last n)) = V.val := by
  classical
  obtain ⟨n, x, t, han, ht, hspan, _, hend, hfirst, hall⟩ :=
    F.exists_minimalColor_progression hq U V u v hu hv huv a
  have hex (i : Fin (n + 1)) : ∃ w : List (Fin q),
      M.MinimalImage (M.image Finset.univ w) ∧
        x + (i.val : ℝ) * t ∈ lsdWordCylinder w := by
    obtain ⟨W, hW⟩ := hall i.val (by omega)
    obtain ⟨w, hw, hxw⟩ := (F.mem_minimalColor W _).mp hW
    exact ⟨w, hw.symm ▸ W.property, hxw⟩
  choose w hwmin hwpoint using hex
  let wordImage (i : Fin (n + 1)) : Image (M := M) :=
    ⟨M.image Finset.univ (w i), hwmin i⟩
  have hwordColor (i : Fin (n + 1)) : x + (i.val : ℝ) * t ∈ F.minimalColor (wordImage i) :=
    (F.mem_minimalColor (wordImage i) _).mpr ⟨w i, rfl, hwpoint i⟩
  refine ⟨n, x, t, w, han, ht, hspan, hwmin, hwpoint, ?_, ?_⟩
  · intro i hi
    exact congrArg Subtype.val
      (F.minimalColor_eq_of_mem hq (wordImage i) U _ (hwordColor i) (hfirst i.val hi))
  · exact congrArg Subtype.val
      (F.minimalColor_eq_of_mem hq (wordImage (Fin.last n)) V _
        (hwordColor (Fin.last n)) (by simpa using hend))

end
end GelfondSarnak.Automata.ResetFrame
