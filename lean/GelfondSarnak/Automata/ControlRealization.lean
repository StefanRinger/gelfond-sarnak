import GelfondSarnak.Automata.ProgressionCubeImages
import GelfondSarnak.Automata.ImageControlWords
import GelfondSarnak.Automata.VertexIsolation

/-!
# Concrete word transitions give the vertex-comparison tuples

The lower numerical-word construction supplies exact full-state images.
They force the same image from every minimal entering image. The actual
upper-word left quotients and their flat comparison then equal the
noncommutative tuples already treated by the subset-isolation theorem.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace ResetFrame

noncomputable section

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. An actual word whose full-state image is
minimal has that same image from every minimal entering image. -/
theorem act_eq_of_full_minimal_image (U V : Image (M := M))
    (w : List (Fin q)) (hw : M.image Finset.univ w = V.val) : F.act U w = V := by
  apply Subtype.ext
  change M.image U.val w = V.val
  rw [M.minimal_image_of_minimal_word U.val U.property w (hw.symm ▸ V.property), hw]

/-- The actual left quotient for complete low-control-padding words. -/
def imageControlFullRatio (zero d : Fin q) (loop padding : List (Fin q))
    (U : Image (M := M)) (low : List (Fin q)) : F.transitionGroup :=
  F.groupTransition U (low ++ (F.imageControlRight d loop ++ padding)) *
    (F.groupTransition U (low ++ (F.imageControlLeft zero loop ++ padding)))⁻¹

/-- Paper: b:finite-window. The full actual-word quotient depends on
the lower word only through its proved minimum image. -/
theorem imageControlFullRatio_eq (zero d : Fin q) (loop padding : List (Fin q))
    (U V : Image (M := M)) (low : List (Fin q))
    (hlow : M.image Finset.univ low = V.val) :
    F.imageControlFullRatio zero d loop padding U low = F.imageControlRatio zero d loop padding V := by
  unfold imageControlFullRatio
  rw [F.imageControlRatio_prefix, F.act_eq_of_full_minimal_image U V low hlow]

/-- Paper: b:aut-vertex-tuples. The actual complete word comparisons
with the actual flat choices give exactly the claimed tuple at every
vertex, including all entering minimal images and low-word choices.
The lower-image hypotheses are furnished by the rounded cube theorem. -/
theorem imageControlFull_vertex_tuple {J : Type*} [Fintype J] [DecidableEq J]
    (zero d : Fin q) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (p : ℕ) (T : Finset J) (images : ℕ → Image (M := M))
    (incoming : Finset J → Image (M := M)) (low flat : Finset J → List (Fin q))
    (hlow : ∀ I, M.image Finset.univ (low I) = (images (p - T.card + (T ∩ I).card)).val)
    (hflat : ∀ I, M.image Finset.univ (flat I) = (images (p - T.card)).val) :
    (fun I : Finset J =>
      F.imageControlFullRatio zero d loop padding (incoming I) (low I) *
        (F.imageControlFullRatio zero d loop padding (incoming I) (flat I))⁻¹) =
      vertexComparisonTuple (fun i =>
        (F.groupTransition F.baseImage padding * σ) * F.groupTransition (images i) [d] *
          (F.groupTransition F.baseImage padding * σ)⁻¹) p T := by
  funext I
  rw [F.imageControlFullRatio_eq zero d loop padding (incoming I) _ (low I) (hlow I),
    F.imageControlFullRatio_eq zero d loop padding (incoming I) _ (flat I) (hflat I)]
  have hdec : (fun a b : J => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq J) := Subsingleton.elim _ _
  unfold vertexComparisonTuple
  rw [hdec]
  exact F.imageControlRatio_div_flat zero d loop padding hloop σ hσ
    (images (p - T.card + (T ∩ I).card)) (images (p - T.card))

end
end ResetFrame
end GelfondSarnak.Automata
