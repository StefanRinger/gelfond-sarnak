import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Stable images of finite self maps

After at most the number of states, the image of a finite self map has
stabilized and the map permutes that image. This supplies both the precise
zero-padding cutoff and the residue-product argument for general moduli.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Full-state image after a fixed number of iterations. -/
def iterateImage (f : S → S) (n : ℕ) : Finset S := Finset.univ.image (f^[n])

@[simp] theorem iterateImage_zero (f : S → S) : iterateImage f 0 = Finset.univ := by
  simp [iterateImage]

theorem iterateImage_succ_subset (f : S → S) (n : ℕ) :
    iterateImage f (n + 1) ⊆ iterateImage f n := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨f x, Finset.mem_univ _, (Function.iterate_succ_apply f n x).symm⟩

theorem image_iterateImage (f : S → S) (n : ℕ) :
    (iterateImage f n).image f = iterateImage f (n + 1) := by
  simp only [iterateImage, Finset.image_image]
  congr 1
  funext x
  exact (Function.iterate_succ_apply' f n x).symm

theorem iterateImage_card_antitone (f : S → S) :
    Antitone (fun n => (iterateImage f n).card) :=
  antitone_nat_of_succ_le fun n => Finset.card_le_card (iterateImage_succ_subset f n)

theorem iterateImage_card_stays (f : S → S) (n : ℕ)
    (h : (iterateImage f n).card = (iterateImage f (n + 1)).card) :
    (iterateImage f (n + 1)).card = (iterateImage f (n + 2)).card := by
  have heq : iterateImage f n = iterateImage f (n + 1) :=
    (Finset.eq_of_subset_of_card_le (iterateImage_succ_subset f n) h.le).symm
  have hnext := congrArg (fun U : Finset S => U.image f) heq
  simp only [image_iterateImage] at hnext
  exact congrArg Finset.card hnext

/-- Paper: b:aut-law. Full-state images have stabilized by the exact
number-of-states cutoff used in the paper. -/
theorem iterateImage_stable (f : S → S) :
    iterateImage f (Fintype.card S + 1) = iterateImage f (Fintype.card S) := by
  obtain ⟨n, hn, hflat⟩ := Nat.stabilises_of_antitone (iterateImage_card_antitone f)
    (iterateImage_card_stays f)
  have hn' : n ≤ Fintype.card S := by simpa using hn
  apply Finset.eq_of_subset_of_card_le (iterateImage_succ_subset f _)
  rw [hflat _ hn', hflat _ (Nat.le_trans hn' (Nat.le_succ _))]

/-- The stable image of a finite self map. -/
def stableImage (f : S → S) : Finset S := iterateImage f (Fintype.card S)

@[simp] theorem image_stableImage (f : S → S) : (stableImage f).image f = stableImage f := by
  rw [stableImage, image_iterateImage, iterateImage_stable]

theorem map_mem_stableImage (f : S → S) {s : S} (hs : s ∈ stableImage f) :
    f s ∈ stableImage f := by
  rw [← image_stableImage f]
  exact Finset.mem_image_of_mem _ hs

theorem injectiveOn_stableImage (f : S → S) : Set.InjOn f (↑(stableImage f) : Set S) :=
  Finset.card_image_iff.mp (congrArg Finset.card (image_stableImage f))

/-- Paper: b:aut-law. The transition permutes its stable image. -/
noncomputable def stablePerm (f : S → S) : Equiv.Perm (stableImage f) := by
  let g : stableImage f → stableImage f := fun s => ⟨f s, map_mem_stableImage f s.property⟩
  have hg : Function.Injective g := fun s t h =>
    Subtype.ext (injectiveOn_stableImage f s.property t.property (congrArg Subtype.val h))
  exact Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩

@[simp] theorem stablePerm_apply_coe (f : S → S) (s : stableImage f) :
    ((stablePerm f s) : S) = f s := rfl

theorem iterate_mem_stableImage (f : S → S) (s : S) :
    (f^[Fintype.card S]) s ∈ stableImage f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ s)

theorem mem_stableImage_of_fixed (f : S → S) (s : S) (hs : f s = s) :
    s ∈ stableImage f := by
  have hiter (n : ℕ) : (f^[n]) s = s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hs, ih]
  simpa only [hiter] using iterate_mem_stableImage f s

end GelfondSarnak.Automata
