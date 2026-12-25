import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-!
# Finite automata and their minimum-rank images

Words are always written in reading order. Thus concatenation first reads
the left word and then the right word. The same transition object can be
used for either digit-reading convention; the caller specifies how a
natural number is represented by a word. Output maps are kept separate.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- Paper: b:aut-frames. A deterministic digit automaton before choosing
an output map or a digit-reading convention. -/
structure Automaton (q : ℕ) (S : Type*) where
  initial : S
  step : Fin q → S → S

namespace Automaton

variable {q : ℕ} {S : Type*} (M : Automaton q S)

/-- Read a word from left to right, starting in the specified state. -/
def run : List (Fin q) → S → S
  | [], s => s
  | d :: w, s => run w (M.step d s)

@[simp] theorem run_nil (s : S) : M.run [] s = s := rfl

@[simp] theorem run_cons (d : Fin q) (w : List (Fin q)) (s : S) :
    M.run (d :: w) s = M.run w (M.step d s) := rfl

@[simp] theorem run_singleton (d : Fin q) (s : S) :
    M.run [d] s = M.step d s := rfl

/-- Paper: b:aut-frames. Word concatenation composes transitions in
the order dictated by least-significant-digit reading. -/
theorem run_append (u v : List (Fin q)) (s : S) :
    M.run (u ++ v) s = M.run v (M.run u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons d u ih => simpa only [List.cons_append, run_cons] using ih (M.step d s)

section Finite

variable [Fintype S] [DecidableEq S]

/-- The image of a set of states after reading a word. -/
def image (U : Finset S) (w : List (Fin q)) : Finset S := U.image (M.run w)

@[simp] theorem image_nil (U : Finset S) : M.image U [] = U := by
  change U.image id = U
  exact Finset.image_id

theorem run_mem_image {U : Finset S} (w : List (Fin q)) {s : S} (hs : s ∈ U) :
    M.run w s ∈ M.image U w := Finset.mem_image_of_mem _ hs

theorem mem_image_iff {U : Finset S} {w : List (Fin q)} {t : S} :
    t ∈ M.image U w ↔ ∃ s ∈ U, M.run w s = t := Finset.mem_image

/-- Paper: b:aut-frames. Images are functorial under concatenation. -/
theorem image_append (U : Finset S) (u v : List (Fin q)) :
    M.image U (u ++ v) = M.image (M.image U u) v := by
  simp only [image, Finset.image_image]
  congr 1
  funext s
  exact M.run_append u v s

theorem image_mono {U V : Finset S} (h : U ⊆ V) (w : List (Fin q)) :
    M.image U w ⊆ M.image V w := Finset.image_subset_image h

theorem image_nonempty {U : Finset S} (h : U.Nonempty) (w : List (Fin q)) :
    (M.image U w).Nonempty := h.image _

theorem full_image_nonempty (w : List (Fin q)) :
    (M.image Finset.univ w).Nonempty :=
  ⟨M.run w M.initial, M.run_mem_image w (Finset.mem_univ _)⟩

theorem image_card_le (U : Finset S) (w : List (Fin q)) :
    (M.image U w).card ≤ U.card := Finset.card_image_le

/-- Paper: b:aut-frames. A minimum-rank image is a full-state image
whose cardinality is no larger than that of any other full-state image. -/
def MinimalImage (U : Finset S) : Prop :=
  (∃ w : List (Fin q), M.image Finset.univ w = U) ∧
    ∀ w : List (Fin q), U.card ≤ (M.image Finset.univ w).card

/-- Paper: b:aut-frames. Minimum-rank images exist for every finite
nonempty state space; no irreducibility hypothesis is needed. -/
theorem exists_minimalImage : ∃ U : Finset S, M.MinimalImage U := by
  classical
  let h : ∃ n : ℕ, ∃ w : List (Fin q), (M.image Finset.univ w).card = n :=
    ⟨(M.image Finset.univ []).card, [], rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec h
  refine ⟨M.image Finset.univ w, ⟨⟨w, rfl⟩, ?_⟩⟩
  intro v
  rw [hw]
  exact Nat.find_min' h ⟨v, rfl⟩

theorem MinimalImage.nonempty {U : Finset S} (hU : M.MinimalImage U) :
    U.Nonempty := by
  obtain ⟨w, rfl⟩ := hU.1
  exact M.full_image_nonempty w

theorem MinimalImage.card_pos {U : Finset S} (hU : M.MinimalImage U) :
    0 < U.card := Finset.card_pos.mpr (hU.nonempty M)

/-- Paper: b:aut-frames. Every word preserves the cardinality of a
minimum-rank image. -/
theorem MinimalImage.card_image {U : Finset S} (hU : M.MinimalImage U)
    (w : List (Fin q)) : (M.image U w).card = U.card := by
  apply le_antisymm (M.image_card_le U w)
  obtain ⟨v, hv⟩ := hU.1
  simpa only [M.image_append, hv] using hU.2 (v ++ w)

/-- Paper: b:aut-frames. A word sends a minimum-rank image to another
minimum-rank image. -/
theorem MinimalImage.image {U : Finset S} (hU : M.MinimalImage U)
    (w : List (Fin q)) : M.MinimalImage (M.image U w) := by
  constructor
  · obtain ⟨v, hv⟩ := hU.1
    exact ⟨v ++ w, by rw [M.image_append, hv]⟩
  · intro v
    rw [hU.card_image M w]
    exact hU.2 v

/-- Paper: b:aut-frames. A transition word is injective on each
minimum-rank image. -/
theorem MinimalImage.injOn {U : Finset S} (hU : M.MinimalImage U)
    (w : List (Fin q)) : Set.InjOn (M.run w) (↑U : Set S) := by
  exact Finset.card_image_iff.mp (hU.card_image M w)

/-- The restricted transition from an image to its image. -/
def imageMap (U : Finset S) (w : List (Fin q)) : U → M.image U w :=
  fun s => ⟨M.run w s, M.run_mem_image w s.property⟩

@[simp] theorem imageMap_coe (U : Finset S) (w : List (Fin q)) (s : U) :
    ((M.imageMap U w s : M.image U w) : S) = M.run w s := rfl

theorem imageMap_surjective (U : Finset S) (w : List (Fin q)) :
    Function.Surjective (M.imageMap U w) := by
  intro t
  obtain ⟨s, hs, hst⟩ := M.mem_image_iff.mp t.property
  exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

theorem MinimalImage.imageMap_bijective {U : Finset S} (hU : M.MinimalImage U)
    (w : List (Fin q)) : Function.Bijective (M.imageMap U w) := by
  constructor
  · intro s t h
    exact Subtype.ext (hU.injOn M w s.property t.property (congrArg Subtype.val h))
  · exact M.imageMap_surjective U w

/-- Paper: b:aut-frames. The actual transition bijection between
minimum-rank images, with no arbitrary enumeration of the state sets. -/
noncomputable def imageEquiv {U : Finset S} (hU : M.MinimalImage U)
    (w : List (Fin q)) : U ≃ M.image U w :=
  Equiv.ofBijective (M.imageMap U w) (hU.imageMap_bijective M w)

@[simp] theorem imageEquiv_apply_coe {U : Finset S} (hU : M.MinimalImage U)
    (w : List (Fin q)) (s : U) : ((M.imageEquiv hU w s) : S) = M.run w s := rfl

/-- Paper: b:aut-frames. All minimum-rank images have the same size. -/
theorem MinimalImage.card_eq {U V : Finset S} (hU : M.MinimalImage U)
    (hV : M.MinimalImage V) : U.card = V.card := by
  obtain ⟨u, hu⟩ := hU.1
  obtain ⟨v, hv⟩ := hV.1
  exact le_antisymm (hv ▸ hU.2 v) (hu ▸ hV.2 u)

end Finite
end Automaton
end GelfondSarnak.Automata
