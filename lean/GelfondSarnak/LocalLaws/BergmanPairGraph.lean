import GelfondSarnak.LocalLaws.BergmanSync

/-!
# The primitive pair graph (Section `cllt:bgmodel`)

Paper, `pisot-laws.tex`, Section `cllt:bgmodel`, "A primitive finite graph" and "Exact finite
certificate": the pair graph on the even states `S = {0,…,19} ∖ {2}` of `D`, its 46 pair edges,
the excluded state `2`, and the positivity of `T(1)^5` with minimum one.

All finite facts are checked by the kernel (`decide +kernel`). The powers of `T(1)` are checked
through the explicit integer matrices `T(1)²`, `T(1)⁴`, `T(1)⁵`.

Main result: `bgPairGraph_holds : BgPairGraphStatement`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

theorem bg_mem_allTriples (x : Bool × Bool × Bool) : x ∈ bgAllTriples := by
  revert x; decide

/-! ## Vertices and edges -/

theorem bg_pair_vertices : ∀ k : Fin 19, bgPairState k ∈ bgDList ∧ (bgPairState k).t = false ∧
    bgPairState k ≠ bgDList.getD 2 bgZero := by decide +kernel

theorem bg_pair_vertices_all : ∀ s ∈ bgDList, s.t = false → s ≠ bgDList.getD 2 bgZero →
    ∃ k, bgPairState k = s := by decide +kernel

theorem bg_pair_inj : ∀ a b : Fin 19, bgPairState a = bgPairState b → a = b := by decide +kernel

theorem bg_pair_edges_paths : ∀ e ∈ bgPairEdges, ∃ m ∈ bgDList,
    bgStep (bgPairState e.u) e.z₁ e.p₁ e.r₁ = some m ∧
      bgStep m e.z₂ e.p₂ e.r₂ = some (bgPairState e.v) := by decide +kernel

/-- Every path of length two in `D` between vertices is a listed pair edge. -/
def bgCheckPairComplete : Bool :=
  (List.finRange 19).all fun u => bgAllTriples.all fun t₁ =>
    match bgStep (bgPairState u) t₁.1 t₁.2.1 t₁.2.2 with
    | none => true
    | some m => !(decide (m ∈ bgDList)) || bgAllTriples.all fun t₂ =>
        match bgStep m t₂.1 t₂.2.1 t₂.2.2 with
        | none => true
        | some s' => (List.finRange 19).all fun v => !(decide (s' = bgPairState v)) ||
            decide ((⟨u, v, t₁.1, t₁.2.1, t₁.2.2, t₂.1, t₂.2.1, t₂.2.2⟩ : BgPairEdge) ∈
              bgPairEdges)

theorem bgCheckPairComplete_eq : bgCheckPairComplete = true := by decide +kernel

theorem bg_pair_complete (u v : Fin 19) (z₁ p₁ r₁ z₂ p₂ r₂ : Bool) (m : BgState)
    (hm : m ∈ bgDList) (h₁ : bgStep (bgPairState u) z₁ p₁ r₁ = some m)
    (h₂ : bgStep m z₂ p₂ r₂ = some (bgPairState v)) :
    (⟨u, v, z₁, p₁, r₁, z₂, p₂, r₂⟩ : BgPairEdge) ∈ bgPairEdges := by
  have h := List.all_eq_true.1 bgCheckPairComplete_eq u (List.mem_finRange u)
  have h' := List.all_eq_true.1 h (z₁, p₁, r₁) (bg_mem_allTriples _)
  simp only [h₁] at h'
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h'
  rcases h' with h' | h'
  · exact absurd hm h'
  have h'' := List.all_eq_true.1 h' (z₂, p₂, r₂) (bg_mem_allTriples _)
  simp only [h₂] at h''
  have h3 := List.all_eq_true.1 h'' v (List.mem_finRange v)
  simpa using h3

theorem bg_pairEdges_nodup : bgPairEdges.Nodup := by decide +kernel

theorem bg_pairEdges_length : bgPairEdges.length = 46 := by decide +kernel

/-- The excluded even state `2`. -/
def bgCheckExcluded : Bool :=
  bgAllTriples.all fun t₁ =>
    match bgDStep (bgDList.getD 2 bgZero) t₁.1 t₁.2.1 t₁.2.2 with
    | none => true
    | some m => bgAllTriples.all fun t₂ =>
        match bgDStep m t₂.1 t₂.2.1 t₂.2.2 with
        | none => true
        | some s' => decide (s' = bgDList.getD 2 bgZero) &&
            decide (bgBit t₁.2.1 + bgBit t₁.2.2 + bgBit t₂.2.1 + bgBit t₂.2.2 = 2)

theorem bgCheckExcluded_eq : bgCheckExcluded = true := by decide +kernel

theorem bg_pair_excluded (z₁ p₁ r₁ z₂ p₂ r₂ : Bool) (m s' : BgState)
    (h₁ : bgDStep (bgDList.getD 2 bgZero) z₁ p₁ r₁ = some m) (h₂ : bgDStep m z₂ p₂ r₂ = some s') :
    s' = bgDList.getD 2 bgZero ∧ bgBit p₁ + bgBit r₁ + bgBit p₂ + bgBit r₂ = 2 := by
  have h := List.all_eq_true.1 bgCheckExcluded_eq (z₁, p₁, r₁) (bg_mem_allTriples _)
  simp only [h₁] at h
  have h' := List.all_eq_true.1 h (z₂, p₂, r₂) (bg_mem_allTriples _)
  simp only [h₂, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h'

/-! ## The powers of `T(1)` -/

/-- An explicit `19 × 19` matrix from a list of rows. -/
def bgLM (L : List (List ℕ)) : Matrix (Fin 19) (Fin 19) ℕ := fun u v => (L.getD u.val []).getD v.val 0

def bgPC1L : List (List ℕ) :=
  [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0]]

def bgPC2L : List (List ℕ) :=
  [[1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1],
    [1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0],
    [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1],
    [1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0],
    [1, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
    [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1],
    [1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    [0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]]

def bgPC4L : List (List ℕ) :=
  [[4, 1, 5, 3, 2, 1, 1, 2, 3, 3, 4, 1, 3, 2, 2, 1, 1, 2, 3],
    [5, 3, 7, 2, 3, 1, 2, 5, 7, 2, 6, 3, 5, 5, 3, 1, 2, 3, 2],
    [4, 2, 8, 2, 5, 1, 1, 5, 7, 2, 4, 2, 5, 5, 5, 1, 1, 5, 2],
    [4, 3, 3, 2, 2, 1, 1, 2, 4, 2, 4, 3, 2, 2, 2, 1, 1, 2, 2],
    [6, 4, 5, 3, 5, 2, 1, 3, 7, 3, 5, 4, 3, 3, 5, 2, 1, 5, 3],
    [1, 1, 2, 1, 1, 0, 2, 3, 2, 1, 3, 1, 2, 1, 1, 0, 2, 1, 1],
    [4, 1, 5, 3, 2, 1, 1, 2, 3, 3, 4, 1, 3, 2, 2, 1, 1, 2, 3],
    [4, 2, 7, 2, 3, 1, 3, 6, 7, 2, 6, 2, 5, 5, 3, 1, 3, 3, 2],
    [6, 2, 7, 2, 5, 3, 1, 3, 8, 2, 4, 2, 3, 5, 5, 3, 1, 5, 2],
    [2, 1, 2, 1, 3, 1, 0, 1, 3, 1, 1, 1, 1, 1, 3, 1, 0, 3, 1],
    [1, 1, 2, 1, 1, 0, 2, 3, 2, 1, 3, 1, 2, 1, 1, 0, 2, 1, 1],
    [3, 3, 3, 1, 4, 1, 0, 2, 5, 1, 2, 3, 2, 2, 4, 1, 0, 4, 1],
    [4, 1, 5, 3, 2, 1, 1, 2, 3, 3, 4, 1, 3, 2, 2, 1, 1, 2, 3],
    [4, 3, 3, 1, 2, 1, 1, 2, 5, 1, 4, 3, 2, 3, 2, 1, 1, 2, 1],
    [1, 0, 3, 1, 1, 0, 0, 1, 1, 1, 1, 0, 2, 1, 1, 0, 0, 1, 1],
    [4, 1, 5, 1, 2, 2, 1, 2, 5, 1, 3, 1, 2, 4, 2, 2, 1, 2, 1],
    [3, 3, 3, 1, 4, 1, 0, 2, 5, 1, 2, 3, 2, 2, 4, 1, 0, 4, 1],
    [1, 1, 2, 1, 2, 0, 1, 3, 2, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1],
    [4, 1, 5, 1, 2, 2, 1, 2, 5, 1, 3, 1, 2, 4, 2, 2, 1, 2, 1]]

def bgPC5L : List (List ℕ) :=
  [[8, 3, 13, 5, 7, 2, 2, 7, 10, 5, 8, 3, 8, 7, 7, 2, 2, 7, 5],
    [13, 8, 17, 7, 10, 3, 5, 12, 17, 7, 15, 8, 12, 10, 10, 3, 5, 10, 7],
    [15, 7, 17, 8, 10, 5, 5, 10, 17, 8, 15, 7, 10, 10, 10, 5, 5, 10, 8],
    [8, 5, 11, 3, 7, 2, 2, 7, 12, 3, 8, 5, 7, 8, 7, 2, 2, 7, 3],
    [14, 7, 18, 5, 12, 5, 3, 10, 20, 5, 12, 7, 10, 13, 12, 5, 3, 12, 5],
    [4, 2, 7, 2, 3, 1, 3, 6, 7, 2, 6, 2, 5, 5, 3, 1, 3, 3, 2],
    [8, 3, 13, 5, 7, 2, 2, 7, 10, 5, 8, 3, 8, 7, 7, 2, 2, 7, 5],
    [12, 7, 17, 7, 10, 3, 6, 13, 17, 7, 15, 7, 12, 10, 10, 3, 6, 10, 7],
    [14, 7, 17, 7, 13, 5, 3, 10, 18, 7, 12, 7, 10, 10, 13, 5, 3, 13, 7],
    [6, 2, 7, 2, 5, 3, 1, 3, 8, 2, 4, 2, 3, 5, 5, 3, 1, 5, 2],
    [4, 2, 7, 2, 3, 1, 3, 6, 7, 2, 6, 2, 5, 5, 3, 1, 3, 3, 2],
    [10, 5, 10, 3, 7, 4, 2, 5, 13, 3, 8, 5, 5, 8, 7, 4, 2, 7, 3],
    [8, 3, 13, 5, 7, 2, 2, 7, 10, 5, 8, 3, 8, 7, 7, 2, 2, 7, 5],
    [8, 6, 10, 3, 7, 2, 2, 7, 12, 3, 8, 6, 7, 7, 7, 2, 2, 7, 3],
    [4, 1, 5, 3, 2, 1, 1, 2, 3, 3, 4, 1, 3, 2, 2, 1, 1, 2, 3],
    [8, 5, 10, 5, 8, 2, 2, 7, 10, 5, 8, 5, 7, 5, 8, 2, 2, 8, 5],
    [10, 5, 10, 3, 7, 4, 2, 5, 13, 3, 8, 5, 5, 8, 7, 4, 2, 7, 3],
    [5, 2, 7, 2, 3, 2, 3, 5, 7, 2, 6, 2, 4, 5, 3, 2, 3, 3, 2],
    [8, 5, 10, 5, 8, 2, 2, 7, 10, 5, 8, 5, 7, 5, 8, 2, 2, 8, 5]]

/-- Entrywise comparison of two `19 × 19` matrices by a Boolean check. -/
def bgMatEq (A B : Matrix (Fin 19) (Fin 19) ℕ) : Bool :=
  (List.finRange 19).all fun u => (List.finRange 19).all fun v => A u v == B u v

theorem bg_mat_ext {A B : Matrix (Fin 19) (Fin 19) ℕ} (h : bgMatEq A B = true) : A = B := by
  ext u v
  have h1 := List.all_eq_true.1 h u (List.mem_finRange u)
  have h2 := List.all_eq_true.1 h1 v (List.mem_finRange v)
  exact beq_iff_eq.1 h2

theorem bg_pc1 : bgPairCount = bgLM bgPC1L := bg_mat_ext (by decide +kernel)

theorem bg_pc2 : bgLM bgPC1L * bgLM bgPC1L = bgLM bgPC2L := bg_mat_ext (by decide +kernel)

theorem bg_pc4 : bgLM bgPC2L * bgLM bgPC2L = bgLM bgPC4L := bg_mat_ext (by decide +kernel)

theorem bg_pc5 : bgLM bgPC4L * bgLM bgPC1L = bgLM bgPC5L := bg_mat_ext (by decide +kernel)

theorem bg_pc_pow : bgPairCount ^ 5 = bgLM bgPC5L := by
  rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, pow_succ, pow_mul, sq, sq, bg_pc1, bg_pc2, bg_pc4, bg_pc5]

theorem bg_pc5_pos_check :
    ((List.finRange 19).all fun u => (List.finRange 19).all fun v => decide (0 < bgLM bgPC5L u v))
      = true := by decide +kernel

theorem bg_pc5_pos (u v : Fin 19) : 0 < bgLM bgPC5L u v := by
  have h1 := List.all_eq_true.1 bg_pc5_pos_check u (List.mem_finRange u)
  have h2 := List.all_eq_true.1 h1 v (List.mem_finRange v)
  exact of_decide_eq_true h2

theorem bg_pc5_one : ∃ u v : Fin 19, bgLM bgPC5L u v = 1 := ⟨5, 5, by decide +kernel⟩

/-- Paper: `cllt:bgmodel`, "A primitive finite graph" and "Exact finite certificate". -/
theorem bgPairGraph_holds : BgPairGraphStatement := by
  refine ⟨bg_pair_vertices, bg_pair_vertices_all, fun a b h => bg_pair_inj a b h,
    bg_pair_edges_paths, fun u v z₁ p₁ r₁ z₂ p₂ r₂ m hm h₁ h₂ =>
      bg_pair_complete u v z₁ p₁ r₁ z₂ p₂ r₂ m hm h₁ h₂, bg_pairEdges_nodup, bg_pairEdges_length,
    bg_pair_excluded, ?_, ?_⟩
  · intro u v; rw [bg_pc_pow]; exact bg_pc5_pos u v
  · rw [bg_pc_pow]; exact bg_pc5_one

end GelfondSarnak.LocalLaws
