import GelfondSarnak.Morphic.OAITreePaths

/-!
# Tree facts for corrupted singleton labels

OAI, proof of Lemma 14.6: "Distance from a vertex to an edge means its minimum tree distance to the
two endpoints. ... Use the path from the nearer edge endpoint to its witness. This path avoids the
prime's sole edge" and, for the far case, "Root the two blocks at `c₁, c₂`. In block 1 let `x₁ₚ`
be the nearer endpoint of the prime edge ... If it contains a selected prime `q`, the nearer
endpoint of the `q`-edge is a strict ancestor of `x₁ₚ`."

Edges of an `RTree` are child vertices `c ≠ 0` (the edge from `par c` to `c`).

* `nearEnd c w`, `farEnd c w`: the endpoints of the edge `c` on the side of `w` and on the other
  side. The path from `nearEnd c w` to `w` avoids the edge (`nearEnd_not_mem_pathE`), and the path
  from the far endpoint is one edge longer (`pathE_farEnd`, `card_pathE_farEnd`).
* `lowEnd R c`: inside the blocks given by the roots `R` (`blockRoot`), the endpoint of `c` nearer
  to the block root. It lies in the block of `c` (`blockRoot_lowEnd`), the path from the block root
  to it avoids the edge `c` (`not_mem_pathE_lowEnd`), and every edge `c'` on the path from the block
  root of `x` to `x` is not a root, lies in the same block, and has `lowEnd R c'` strictly shallower
  than `x` (`pathE_blockRoot_spec`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Classical

namespace RTree

variable (T : RTree)

/-- The endpoint of the edge from `par c` to `c` on the side of `w`. -/
def nearEnd (c w : ℕ) : ℕ := if c ∈ T.anc w then c else T.par c

/-- The endpoint of the edge from `par c` to `c` on the side away from `w`. -/
def farEnd (c w : ℕ) : ℕ := if c ∈ T.anc w then T.par c else c

theorem nearEnd_not_mem_pathE {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) (w : ℕ) :
    c ∉ T.pathE (T.nearEnd c w) w := by
  unfold nearEnd
  split_ifs with h
  · rw [T.mem_pathE]
    have := T.mem_anc_self c
    tauto
  · rw [T.mem_pathE]
    have := T.par_not_mem_self hc hc0
    tauto

/-- Membership in `pathE (par c) w` and `pathE c w` agrees off the edge `c`. -/
theorem mem_pathE_par_iff {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) {w x : ℕ} (hx : x ≠ c) :
    x ∈ T.pathE (T.par c) w ↔ x ∈ T.pathE c w := by
  rw [T.mem_pathE, T.mem_pathE, T.anc_eq_insert hc hc0, Finset.mem_insert]
  constructor <;> intro h
  · constructor
    · rintro (h1 | h1)
      · exact absurd h1 hx
      · exact h.1 h1
    · intro h2; exact Or.inr (h.2 h2)
  · constructor
    · intro h1; exact h.1 (Or.inr h1)
    · intro h2
      rcases h.2 h2 with h3 | h3
      · exact absurd h3 hx
      · exact h3

theorem pathE_farEnd {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) (w : ℕ) :
    T.pathE (T.farEnd c w) w = insert c (T.pathE (T.nearEnd c w) w) := by
  ext x
  rw [Finset.mem_insert]
  by_cases hx : x = c
  · subst hx
    simp only [true_or, iff_true]
    unfold farEnd
    split_ifs with h
    · rw [T.mem_pathE]
      have := T.par_not_mem_self hc hc0
      tauto
    · rw [T.mem_pathE]
      have := T.mem_anc_self x
      tauto
  · simp only [hx, false_or]
    unfold farEnd nearEnd
    split_ifs with h
    · exact T.mem_pathE_par_iff hc hc0 hx
    · exact (T.mem_pathE_par_iff hc hc0 hx).symm

theorem card_pathE_farEnd {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) (w : ℕ) :
    (T.pathE (T.farEnd c w) w).card = (T.pathE (T.nearEnd c w) w).card + 1 := by
  rw [T.pathE_farEnd hc hc0, Finset.card_insert_of_notMem (T.nearEnd_not_mem_pathE hc hc0 w)]

/-- The nearer endpoint is at least as close to `w` as either endpoint. -/
theorem card_pathE_nearEnd_le {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) (w : ℕ) {u : ℕ}
    (hu : u = c ∨ u = T.par c) : (T.pathE (T.nearEnd c w) w).card ≤ (T.pathE u w).card := by
  have hfar := T.card_pathE_farEnd hc hc0 w
  have hcases : u = T.nearEnd c w ∨ u = T.farEnd c w := by
    unfold nearEnd farEnd
    split_ifs <;> tauto
  rcases hcases with h | h
  · rw [h]
  · rw [h]; omega

theorem nearEnd_eq_or {c w : ℕ} : T.nearEnd c w = c ∨ T.nearEnd c w = T.par c := by
  unfold nearEnd; split_ifs <;> simp

theorem nearEnd_mem_V {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) (w : ℕ) : T.nearEnd c w ∈ T.V := by
  rcases T.nearEnd_eq_or (c := c) (w := w) with h | h <;> rw [h]
  · exact hc
  · exact T.par_mem c hc hc0

/-- The endpoint of the edge `c` nearer to its block root. -/
def lowEnd (R : Finset ℕ) (c : ℕ) : ℕ := if c ∈ R then c else T.par c

theorem lowEnd_eq_or {R : Finset ℕ} {c : ℕ} : T.lowEnd R c = c ∨ T.lowEnd R c = T.par c := by
  unfold lowEnd; split_ifs <;> simp

theorem lowEnd_mem_V {R : Finset ℕ} {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) : T.lowEnd R c ∈ T.V := by
  rcases T.lowEnd_eq_or (R := R) (c := c) with h | h <;> rw [h]
  · exact hc
  · exact T.par_mem c hc hc0

theorem blockRoot_par_of_not_mem {R : Finset ℕ} {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) (hcR : c ∉ R) :
    T.blockRoot R (T.par c) = T.blockRoot R c := by
  unfold blockRoot
  congr 1
  rw [T.anc_eq_insert hc hc0, Finset.insert_inter_of_notMem hcR]

theorem blockRoot_lowEnd {R : Finset ℕ} {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) :
    T.blockRoot R (T.lowEnd R c) = T.blockRoot R c := by
  unfold lowEnd
  split_ifs with h
  · rfl
  · exact T.blockRoot_par_of_not_mem hc hc0 h

/-- The block root is an ancestor, so the path from it is a descending path. -/
theorem mem_pathE_blockRoot {R : Finset ℕ} (hR : 0 ∈ R) {x c' : ℕ} (hx : x ∈ T.V)
    (hc' : c' ∈ T.pathE (T.blockRoot R x) x) : c' ∈ T.anc x ∧ c' ∉ T.anc (T.blockRoot R x) := by
  have hr := (Finset.mem_inter.1 (T.blockRoot_mem hR hx)).1
  have hsub := T.anc_subset_of_mem hx hr
  rw [T.mem_pathE] at hc'
  by_cases h1 : c' ∈ T.anc (T.blockRoot R x)
  · exact absurd (hsub h1) (hc'.1 h1)
  · exact ⟨by tauto, h1⟩

theorem not_mem_pathE_lowEnd {R : Finset ℕ} (hR : 0 ∈ R) {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) :
    c ∉ T.pathE (T.blockRoot R c) (T.lowEnd R c) := by
  intro hmem
  rw [← T.blockRoot_lowEnd (R := R) hc hc0] at hmem
  have hlV := T.lowEnd_mem_V (R := R) hc hc0
  obtain ⟨h1, h2⟩ := T.mem_pathE_blockRoot hR hlV hmem
  unfold lowEnd at h1 h2
  split_ifs at h1 h2 with hcR
  · rw [T.blockRoot_self hc hcR] at h2
    exact h2 (T.mem_anc_self c)
  · exact T.par_not_mem_self hc hc0 h1

/-- Edges on the path from the block root of `x` down to `x`: they are not roots, lie in the block
of `x`, and their lower endpoints are strictly shallower than `x`. -/
theorem pathE_blockRoot_spec {R : Finset ℕ} (hR : 0 ∈ R) {x c' : ℕ} (hx : x ∈ T.V)
    (hc' : c' ∈ T.pathE (T.blockRoot R x) x) :
    c' ∈ T.V ∧ c' ≠ 0 ∧ c' ∉ R ∧ T.blockRoot R c' = T.blockRoot R x ∧
      T.depth (T.lowEnd R c') < T.depth x := by
  obtain ⟨h1, h2⟩ := T.mem_pathE_blockRoot hR hx hc'
  have hr := T.blockRoot_mem hR hx
  have hrx := (Finset.mem_inter.1 hr).1
  have hc'V := T.mem_V_of_mem_anc hx h1
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    exact h2 (T.zero_mem_anc (T.mem_V_of_mem_anc hx hrx))
  -- `r` is an ancestor of `c'`
  have hrc' : T.blockRoot R x ∈ T.anc c' := by
    rcases T.anc_total hx h1 hrx with h | h
    · exact absurd h h2
    · exact h
  have hc'R : c' ∉ R := by
    intro hR'
    have hle := T.le_blockRoot (R := R) (Finset.mem_inter.2 ⟨h1, hR'⟩)
    have hge := T.le_of_mem_anc hc'V hrc'
    have : c' = T.blockRoot R x := le_antisymm hle hge
    exact h2 (this ▸ T.mem_anc_self c')
  refine ⟨hc'V, hc'0, hc'R, ?_, ?_⟩
  · apply le_antisymm
    · have hm := T.blockRoot_mem hR hc'V
      exact T.le_blockRoot (R := R) (Finset.mem_inter.2
        ⟨T.anc_subset_of_mem hx h1 (Finset.mem_inter.1 hm).1, (Finset.mem_inter.1 hm).2⟩)
    · exact T.le_blockRoot (R := R) (Finset.mem_inter.2 ⟨hrc', (Finset.mem_inter.1 hr).2⟩)
  · have hlow : T.lowEnd R c' = T.par c' := by unfold lowEnd; simp [hc'R]
    rw [hlow]
    have hd := T.depth_par hc'V hc'0
    have hle := T.depth_le_of_mem_anc hx h1
    omega

end RTree

end GelfondSarnak.Morphic
