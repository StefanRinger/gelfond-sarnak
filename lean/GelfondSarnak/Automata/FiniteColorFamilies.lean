import GelfondSarnak.Automata.ImageProgressionWords
import GelfondSarnak.Automata.MinimalColorConnectivity

/-!
# The finite family of actual oriented color comparisons

The numerical witnesses belong to the actual minimum-image cylinders.
Only pairs of image colors index families; the number of progression
positions and cube subsets does not enter the family count.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- A close pair of actual colors with witnesses ordered from left to right. -/
def orderedColorProximity (epsilon : ℝ) (U V : Image (M := M)) : Prop :=
  ∃ u v : ℝ, u ∈ F.minimalColor U ∧ v ∈ F.minimalColor V ∧
    u < v ∧ v - u < epsilon

/-- The finite set of ordered color pairs requiring a progression family. -/
abbrev OrientedColorEdge (epsilon : ℝ) :=
  {e : Image (M := M) × Image (M := M) // F.orderedColorProximity epsilon e.1 e.2}

/-- Paper: b:finite-window. Every nontrivial edge in the actual
connected proximity graph has one of the two allowed orientations. -/
theorem minimalColorProximity_oriented (hq : 2 ≤ q) (epsilon : ℝ)
    (U V : Image (M := M)) (hedge : F.minimalColorProximity epsilon U V) :
    U = V ∨ F.orderedColorProximity epsilon U V ∨
      F.orderedColorProximity epsilon V U := by
  obtain ⟨p, r, hp, hr, hnear⟩ := hedge
  have hpcolor : p.2.val ∈ F.minimalColor U := by
    rw [← hp]
    exact p.2.property
  have hrcolor : r.2.val ∈ F.minimalColor V := by
    rw [← hr]
    exact r.2.property
  rcases lt_trichotomy p.2.val r.2.val with hlt | heq | hgt
  · refine Or.inr (Or.inl ⟨p.2.val, r.2.val, hpcolor, hrcolor, hlt, ?_⟩)
    have h := (abs_lt.mp hnear).1
    linarith
  · exact Or.inl (F.minimalColor_eq_of_mem hq U V p.2.val hpcolor
      (by simpa only [heq] using hrcolor))
  · refine Or.inr (Or.inr ⟨r.2.val, p.2.val, hrcolor, hpcolor, hgt, ?_⟩)
    exact (abs_lt.mp hnear).2

/-- Paper: b:finite-window. There are at most the square of the
number of actual minimal images many oriented progression families. -/
theorem card_orientedColorEdge_le (epsilon : ℝ) :
    Fintype.card (F.OrientedColorEdge epsilon) ≤ (Fintype.card (Image (M := M))) ^ 2 := by
  have h := Fintype.card_le_of_injective
    (fun e : F.OrientedColorEdge epsilon => e.val) Subtype.val_injective
  simpa only [Fintype.card_prod, pow_two] using h

/-- Paper: b:finite-window, b:aut-vertex-tuples. All actual oriented
edges admit a simultaneous fixed choice of finite colored progressions
and concrete cylinder words. These choices precede the common block
length and contain no estimates for the final window operator. -/
theorem exists_orientedColor_progressions (hq : 2 ≤ q) (a : ℕ) (epsilon : ℝ) :
    ∃ (n : F.OrientedColorEdge epsilon → ℕ)
      (x t : F.OrientedColorEdge epsilon → ℝ)
      (w : (e : F.OrientedColorEdge epsilon) → Fin (n e + 1) → List (Fin q)),
      ∀ e : F.OrientedColorEdge epsilon,
        a < n e ∧ 0 < t e ∧ (n e : ℝ) * t e < epsilon ∧
        (∀ i, M.MinimalImage (M.image Finset.univ (w e i))) ∧
        (∀ i : Fin (n e + 1), x e + (i.val : ℝ) * t e ∈ lsdWordCylinder (w e i)) ∧
        (∀ i : Fin (n e + 1), i.val ≤ a → M.image Finset.univ (w e i) = e.val.1.val) ∧
        M.image Finset.univ (w e (Fin.last (n e))) = e.val.2.val := by
  have hex (e : F.OrientedColorEdge epsilon) :
      ∃ (n : ℕ) (x t : ℝ) (w : Fin (n + 1) → List (Fin q)),
        a < n ∧ 0 < t ∧ (n : ℝ) * t < epsilon ∧
        (∀ i, M.MinimalImage (M.image Finset.univ (w i))) ∧
        (∀ i : Fin (n + 1), x + (i.val : ℝ) * t ∈ lsdWordCylinder (w i)) ∧
        (∀ i : Fin (n + 1), i.val ≤ a → M.image Finset.univ (w i) = e.val.1.val) ∧
        M.image Finset.univ (w (Fin.last n)) = e.val.2.val := by
    obtain ⟨u, v, hu, hv, huv, hsmall⟩ := e.property
    obtain ⟨n, x, t, w, hn, ht, hspan, hwmin, hwpoint, hwfirst, hwlast⟩ :=
      F.exists_minimalImage_progression_words hq e.val.1 e.val.2 u v hu hv huv a
    exact ⟨n, x, t, w, hn, ht, hspan.trans_lt hsmall, hwmin, hwpoint, hwfirst, hwlast⟩
  choose n x t w h using hex
  exact ⟨n, x, t, w, h⟩

/-- The actual family index: one type of family for each oriented color
edge, one carry type, a digit, and a loop group element. -/
abbrev ControlFamily (epsilon : ℝ) :=
  Option (F.OrientedColorEdge epsilon) × Fin q × F.transitionGroup

/-- Paper: b:finite-window. The full actual finite family has the
paper's bound q |G| (|U|²+1). The progression positions, flat choices,
and cube vertices are choices inside a family and incur no extra tests. -/
theorem card_controlFamily_le (epsilon : ℝ) :
    Fintype.card (F.ControlFamily epsilon) ≤
      q * Fintype.card F.transitionGroup * ((Fintype.card (Image (M := M))) ^ 2 + 1) := by
  have h := F.card_orientedColorEdge_le epsilon
  have hmul := Nat.mul_le_mul_right (q * Fintype.card F.transitionGroup)
    (Nat.add_le_add_right h 1)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul

/-- Paper: b:finite-window. All loop representatives are chosen
simultaneously from the actual finite transition group, before any
upper-word lengths or common total block length are fixed. -/
theorem exists_all_control_loops :
    ∃ loop : F.transitionGroup → List (Fin q),
      (∀ sigma, F.act F.baseImage (loop sigma) = F.baseImage) ∧
      ∀ sigma, F.groupTransition F.baseImage (loop sigma) = sigma := by
  choose loop hloop hvalue using F.exists_loop
  exact ⟨loop, hloop, hvalue⟩

end
end GelfondSarnak.Automata.ResetFrame
