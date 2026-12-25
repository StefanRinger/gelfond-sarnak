import GelfondSarnak.Automata.WordCylinders
import GelfondSarnak.Automata.ColoredProgression

/-!
# Open dense colours from actual minimum-rank images

Each colour is the union of the actual cylinders of words with that
minimum-rank image. Prefixing the fixed reset word produces a minimum-
rank subcylinder inside every ordinary cylinder. This proves density
from the automaton, with no density assumption on the colours.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Set

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- The actual open real colour corresponding to one minimum-rank image. -/
def minimalColor (_F : ResetFrame M) (U : Image (M := M)) : Set ℝ :=
  ⋃ w : List (Fin q), ⋃ (_h : M.image Finset.univ w = U.val), lsdWordCylinder w

@[simp] theorem mem_minimalColor (U : Image (M := M)) (x : ℝ) :
    x ∈ F.minimalColor U ↔
      ∃ w : List (Fin q), M.image Finset.univ w = U.val ∧ x ∈ lsdWordCylinder w := by
  simp [minimalColor]

/-- Paper: b:finite-window. Every actual minimum-image colour is open. -/
theorem minimalColor_isOpen (U : Image (M := M)) : IsOpen (F.minimalColor U) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => lsdWordCylinder_isOpen _

/-- Paper: b:finite-window. Every minimum-image colour actually occurs. -/
theorem minimalColor_nonempty (hq : 2 ≤ q) (U : Image (M := M)) :
    (F.minimalColor U).Nonempty := by
  obtain ⟨w, hw⟩ := U.property.1
  obtain ⟨x, hx⟩ := lsdWordCylinder_nonempty hq w
  exact ⟨x, (F.mem_minimalColor U x).mpr ⟨w, hw, hx⟩⟩

/-- Every actual colour lies in the open unit interval. -/
theorem minimalColor_subset_unit (hq : 2 ≤ q) (U : Image (M := M)) :
    F.minimalColor U ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨w, _, hw⟩ := (F.mem_minimalColor U x).mp hx
  exact lsdWordCylinder_subset_unit hq w hw

/-- Paper: b:finite-window. Every ordinary cylinder has a smaller
actual cylinder whose full-state image has minimum rank. -/
theorem reset_subcylinder (hq : 2 ≤ q) (w : List (Fin q)) :
    lsdWordCylinder (F.word ++ w) ⊆ F.minimalColor (F.act F.baseImage w) ∩
      lsdWordCylinder w := by
  intro x hx
  constructor
  · apply (F.mem_minimalColor _ _).mpr
    refine ⟨F.word ++ w, ?_, hx⟩
    rw [M.image_append, F.image_eq]
    rfl
  · exact lsdWordCylinder_append_subset hq F.word w hx

/-- Paper: b:finite-window. The actual minimum-image colours meet
every nonempty subinterval of the unit interval. -/
theorem minimalColors_meet_interval (hq : 2 ≤ q)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ x ∈ Ioo a b, x ∈ ⋃ U, F.minimalColor U := by
  obtain ⟨w, hw⟩ := exists_lsdWordCylinder_subset hq a b ha hab hb
  obtain ⟨x, hx⟩ := lsdWordCylinder_nonempty hq (F.word ++ w)
  have hs := F.reset_subcylinder hq w hx
  exact ⟨x, hw hs.2, mem_iUnion.mpr ⟨F.act F.baseImage w, hs.1⟩⟩

/-- Paper: b:finite-window. The union of the actual open colours is
dense in the entire closed unit interval. This is derived from reset
words and exact numerical cylinders, rather than supplied as an input. -/
theorem minimalColors_dense (hq : 2 ≤ q) :
    Icc (0 : ℝ) 1 ⊆ closure (⋃ U, F.minimalColor U) := by
  have hinterior : Ioo (0 : ℝ) 1 ⊆ closure (⋃ U, F.minimalColor U) := by
    intro x hx
    apply mem_closure_iff.mpr
    intro O hO hxO
    obtain ⟨a, b, hab, hsub⟩ := (hO.inter isOpen_Ioo).exists_Ioo_subset ⟨x, hxO, hx⟩
    have hunit : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun y hy => (hsub hy).2
    have hbnd := (Ioo_subset_Ioo_iff hab).mp hunit
    obtain ⟨y, hyab, hycolor⟩ := F.minimalColors_meet_interval hq a b hbnd.1 hab hbnd.2
    exact ⟨y, (hsub hyab).1, hycolor⟩
  have hclosed := closure_minimal hinterior isClosed_closure
  simpa only [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] using hclosed

/-- Paper: b:finite-window. Short progressions with prescribed
endpoint colours now exist for the actual automaton, with no assumed
density, measure statement, or preselected colour itinerary. -/
theorem exists_minimalColor_progression (hq : 2 ≤ q)
    (U V : Image (M := M)) (u v : ℝ)
    (hu : u ∈ F.minimalColor U) (hv : v ∈ F.minimalColor V)
    (huv : u < v) (a : ℕ) :
    ∃ (n : ℕ) (x t : ℝ), a < n ∧ 0 < t ∧ (n : ℝ) * t = v - u ∧
      x ∈ F.minimalColor U ∧ x + (n : ℝ) * t ∈ F.minimalColor V ∧
      (∀ i ≤ a, x + (i : ℝ) * t ∈ F.minimalColor U) ∧
      (∀ i ≤ n, ∃ W, x + (i : ℝ) * t ∈ F.minimalColor W) :=
  exists_progression_through_open_colors F.minimalColor 0 1 u v U V
    F.minimalColor_isOpen (F.minimalColor_subset_unit hq) (F.minimalColors_dense hq)
    hu hv huv a

end ResetFrame
end
end GelfondSarnak.Automata
