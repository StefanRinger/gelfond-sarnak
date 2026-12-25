import GelfondSarnak.Morphic.OAISubtreeWeights

/-!
# Good edges of the first-visit tree of a line

OAI Lemma 16.1, second assertion: "Call a tree edge `u → v` good if `s(u) = s(v) = 1`, `u` is not
the root, and neither endpoint belongs to any return step. ... Let `q` be the number of leaves
and `b` the number of vertices with at least two children. The adding steps occur in at most
`r∗ + 1` runs, each a downward path, so `q ≤ r∗ + 1`. Also `b ≤ q − 1` and
`∑_{s(v)≥2} s(v) = q + b − 1`. The number of edges incident with a leaf or such a branch vertex is
therefore at most `4q`. There are at most `2r∗` endpoints of return steps. An endpoint that has
not already been counted is unary and is incident with at most two tree edges, giving at most
`4r∗` further edges. The root adds at most one edge unless it was already counted as a branch
vertex. These bounds imply `|E(T) ∖ G| ≤ 10(r∗ + 1)`."

Lean representation. A line of length `n` with offsets `b : ℕ → ℤ` has first-visit tree
`lineTree n b`; step `i < n` (from time `i` to time `i + 1`) is a tree step if `i + 1` is a first
visit and a return step otherwise (`returnSteps`). The endpoints of step `i` are the vertices
`firstVisit b i` and `firstVisit b (i + 1)`; those of the return steps form `returnVerts`. A
tree edge is named by its lower endpoint `c ≠ 0` (the edge `par c → c`), and `IsGoodEdge`
records the paper's goodness condition.

Main results.
* `card_edges_add_returns`: `ℓ = |E(T)| + r` (the map `c ↦ c − 1` is a bijection from the
  non-root vertices onto the tree steps).
* `card_bad_edges_le`: (16.1), `|E(T) ∖ G| ≤ 10(r + 1)`.

Proof of (16.1). For a general rooted tree, `∑_v s(v) = |V| − 1`, whence
`∑_{s(v)≥2} (s(v) − 1) + 1 = q` (`RTree.sum_branch_add_one`). A bad edge `par c → c` has
`s(c) ≠ 1` (at most `q + b` edges), or `s(par c) ≥ 2` (at most `∑_{s(v)≥2} s(v)` edges), or
`s(par c) = 1` and `par c ∈ {0} ∪ R` (at most `1 + |R|` edges, `c` being the unique child), or
`c ∈ R`. This gives `|E(T) ∖ G| ≤ 4q + 2|R|` (`RTree.card_bad_le`). For the line, a leaf
`v < n` starts a return step (otherwise `v + 1` would be a child of `v`), so `q ≤ r + 1`, and
`|R| ≤ 2r`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

namespace RTree

/-- Handshake count: every non-root vertex has exactly one parent, so `∑_v s(v) + 1 = |V|`. -/
theorem sum_nChild_add_one (T : RTree) : ∑ v ∈ T.V, T.nChild v + 1 = T.V.card := by
  have h1 : (T.V.erase 0).card + 1 = T.V.card := Finset.card_erase_add_one T.zero_mem
  have h2 : (T.V.erase 0).card =
      ∑ v ∈ T.V, ((T.V.erase 0).filter fun c => T.par c = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun c hc =>
      T.par_mem c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc))
  have h3 : ∀ v, ((T.V.erase 0).filter fun c => T.par c = v) =
      T.V.filter fun c => c ≠ 0 ∧ T.par c = v := by
    intro v; ext c; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [← h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h3]; rfl

/-- Leaves versus branch vertices: `∑_{s(v)≥2} (s(v) − 1) + 1 = q`. -/
theorem sum_branch_add_one (T : RTree) :
    ∑ v ∈ T.V.filter (fun v => 2 ≤ T.nChild v), (T.nChild v - 1) + 1 =
      (T.V.filter fun v => T.nChild v = 0).card := by
  have hpt : ∀ v, T.nChild v + (if T.nChild v = 0 then 1 else 0) =
      1 + (if 2 ≤ T.nChild v then T.nChild v - 1 else 0) := by
    intro v; split_ifs <;> omega
  have hsum := Finset.sum_congr rfl (fun v (_ : v ∈ T.V) => hpt v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have := T.sum_nChild_add_one
  omega

/-- A vertex with a child `c` has at least one child. -/
theorem one_le_nChild_par (T : RTree) {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) :
    1 ≤ T.nChild (T.par c) :=
  Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, hc0, rfl⟩⟩

/-- Edges `par c → c` whose upper endpoint lies in `S` and is unary: at most `|S|`. -/
theorem card_filter_par_mem_le (T : RTree) (S : Finset ℕ) :
    ((T.V.erase 0).filter fun c => T.par c ∈ S ∧ T.nChild (T.par c) = 1).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn T.par (fun c hc => ?_) ?_
  · exact (Finset.mem_filter.1 hc).2.1
  · intro c hc c' hc' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_erase] at hc hc'
    obtain ⟨⟨hc0, hcV⟩, -, h1⟩ := hc
    obtain ⟨⟨hc0', hcV'⟩, -, -⟩ := hc'
    have hm : c ∈ T.V.filter (fun x => x ≠ 0 ∧ T.par x = T.par c) :=
      Finset.mem_filter.2 ⟨hcV, hc0, rfl⟩
    have hm' : c' ∈ T.V.filter (fun x => x ≠ 0 ∧ T.par x = T.par c) :=
      Finset.mem_filter.2 ⟨hcV', hc0', h.symm⟩
    have h1' : (T.V.filter (fun x => x ≠ 0 ∧ T.par x = T.par c)).card ≤ 1 := h1.le
    exact Finset.card_le_one.1 h1' c hm c' hm'

/-- The counting behind (16.1) for a general rooted tree and a set `R` of marked vertices:
the edges `par c → c` that fail `s(par c) = s(c) = 1`, `par c ≠ 0`, `par c ∉ R`, `c ∉ R` number
at most `4q + 2|R|`, `q` the number of leaves. -/
theorem card_bad_le (T : RTree) (R Bad : Finset ℕ)
    (hBad : ∀ c ∈ Bad, c ∈ T.V ∧ c ≠ 0 ∧ (T.nChild c ≠ 1 ∨ T.nChild (T.par c) ≠ 1 ∨
      T.par c = 0 ∨ T.par c ∈ R ∨ c ∈ R)) :
    Bad.card ≤ 4 * (T.V.filter fun v => T.nChild v = 0).card + 2 * R.card := by
  set Lf := T.V.filter fun v => T.nChild v = 0 with hLf
  set Br := T.V.filter fun v => 2 ≤ T.nChild v with hBr
  set A := Lf ∪ Br with hA
  set B := Br.biUnion (fun v => T.V.filter fun c => c ≠ 0 ∧ T.par c = v) with hB
  set C := (T.V.erase 0).filter fun c => T.par c ∈ ({0} : Finset ℕ) ∧ T.nChild (T.par c) = 1
    with hC
  set D := (T.V.erase 0).filter fun c => T.par c ∈ R ∧ T.nChild (T.par c) = 1 with hD
  have hsub : Bad ⊆ A ∪ B ∪ C ∪ D ∪ R := by
    intro c hc
    obtain ⟨hcV, hc0, hdis⟩ := hBad c hc
    have hpV : T.par c ∈ T.V := T.par_mem c hcV hc0
    have hp1 := T.one_le_nChild_par hcV hc0
    have hcE : c ∈ T.V.erase 0 := Finset.mem_erase.2 ⟨hc0, hcV⟩
    simp only [Finset.mem_union]
    by_cases h1 : T.nChild c = 1
    · by_cases h2 : T.nChild (T.par c) = 1
      · rcases hdis with h | h | h | h | h
        · exact absurd h1 h
        · exact absurd h2 h
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.2
            ⟨hcE, Finset.mem_singleton.2 h, h2⟩)))
        · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hcE, h, h2⟩))
        · exact Or.inr h
      · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
        refine Finset.mem_biUnion.2 ⟨T.par c, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨hpV, by omega⟩
        · exact Finset.mem_filter.2 ⟨hcV, hc0, rfl⟩
    · refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      rcases Nat.lt_or_ge (T.nChild c) 1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hcV, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hcV, by omega⟩)
  have hAc : A.card ≤ Lf.card + Br.card := Finset.card_union_le _ _
  have hBc : B.card ≤ ∑ v ∈ Br, T.nChild v := Finset.card_biUnion_le
  have hCc : C.card ≤ 1 := (T.card_filter_par_mem_le {0}).trans (by simp)
  have hDc : D.card ≤ R.card := T.card_filter_par_mem_le R
  have hX := T.sum_branch_add_one
  rw [← hBr, ← hLf] at hX
  have hBrX : Br.card ≤ ∑ v ∈ Br, (T.nChild v - 1) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    have := (Finset.mem_filter.1 hv).2
    omega
  have hSb : ∑ v ∈ Br, T.nChild v = ∑ v ∈ Br, (T.nChild v - 1) + Br.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := (Finset.mem_filter.1 hv).2
    omega
  have h1 := Finset.card_le_card hsub
  have h2 : (A ∪ B ∪ C ∪ D ∪ R).card ≤ A.card + B.card + C.card + D.card + R.card := by
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
    refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

end RTree

/-- The return steps `i < n` of a line: `i + 1` is not a first visit. -/
def returnSteps (n : ℕ) (b : ℕ → ℤ) : Finset ℕ :=
  (Finset.range n).filter fun i => firstVisit b (i + 1) ≠ i + 1

/-- The vertices touched by return steps. -/
def returnVerts (n : ℕ) (b : ℕ → ℤ) : Finset ℕ :=
  (returnSteps n b).biUnion fun i => {firstVisit b i, firstVisit b (i + 1)}

/-- OAI Section 16: a tree edge `par c → c` is good if both endpoints have exactly one child,
`par c` is not the root, and neither endpoint touches a return step. -/
def IsGoodEdge (n : ℕ) (b : ℕ → ℤ) (c : ℕ) : Prop :=
  (lineTree n b).nChild ((lineTree n b).par c) = 1 ∧ (lineTree n b).nChild c = 1 ∧
    (lineTree n b).par c ≠ 0 ∧ (lineTree n b).par c ∉ returnVerts n b ∧ c ∉ returnVerts n b

/-- At most `2r` vertices touch return steps. -/
theorem card_returnVerts_le (n : ℕ) (b : ℕ → ℤ) :
    (returnVerts n b).card ≤ 2 * (returnSteps n b).card := by
  unfold returnVerts
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => Finset.card_le_two).trans ?_
  rw [smul_eq_mul, mul_comm]

/-- A leaf of the first-visit tree is the final time `n` or starts a return step: `q ≤ r + 1`. -/
theorem leaves_subset (n : ℕ) (b : ℕ → ℤ) :
    ((lineTree n b).V.filter fun v => (lineTree n b).nChild v = 0) ⊆
      insert n (returnSteps n b) := by
  intro v hv
  obtain ⟨hvV, hv0⟩ := Finset.mem_filter.1 hv
  have hvV' := mem_lineTree_V.1 hvV
  rcases Nat.lt_or_ge v n with hvn | hvn
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 hvn, ?_⟩)
    intro h
    have hc : v + 1 ∈ (lineTree n b).V.filter
        (fun c => c ≠ 0 ∧ (lineTree n b).par c = v) := by
      refine Finset.mem_filter.2 ⟨mem_lineTree_V.2 ⟨by omega, h⟩, by omega, ?_⟩
      rw [lineTree_par, Nat.add_sub_cancel, hvV'.2]
    have hpos := Finset.card_pos.2 ⟨v + 1, hc⟩
    have h0 : ((lineTree n b).V.filter
        (fun c => c ≠ 0 ∧ (lineTree n b).par c = v)).card = 0 := hv0
    omega
  · rw [show v = n by omega]
    exact Finset.mem_insert_self _ _

theorem card_leaves_le (n : ℕ) (b : ℕ → ℤ) :
    ((lineTree n b).V.filter fun v => (lineTree n b).nChild v = 0).card ≤
      (returnSteps n b).card + 1 :=
  (Finset.card_le_card (leaves_subset n b)).trans (Finset.card_insert_le _ _)

/-- OAI Lemma 16.1, (16.1): `|E(T) ∖ G| ≤ 10(r + 1)`. -/
theorem card_bad_edges_le (n : ℕ) (b : ℕ → ℤ) :
    (((lineTree n b).V.erase 0).filter fun c => ¬ IsGoodEdge n b c).card ≤
      10 * ((returnSteps n b).card + 1) := by
  have h := (lineTree n b).card_bad_le (returnVerts n b)
    (((lineTree n b).V.erase 0).filter fun c => ¬ IsGoodEdge n b c) (by
      intro c hc
      obtain ⟨hcE, hng⟩ := Finset.mem_filter.1 hc
      obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hcE
      refine ⟨hcV, hc0, ?_⟩
      unfold IsGoodEdge at hng
      by_contra hcon
      simp only [not_or, not_not] at hcon
      exact hng ⟨hcon.2.1, hcon.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2⟩)
  have hL := card_leaves_le n b
  have hR := card_returnVerts_le n b
  omega

/-- `ℓ = |E(T)| + r`. -/
theorem card_edges_add_returns (n : ℕ) (b : ℕ → ℤ) :
    ((lineTree n b).V.erase 0).card + (returnSteps n b).card = n := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range n) (fun i => firstVisit b (i + 1) = i + 1)
  rw [Finset.card_range] at hsplit
  have hbij : ((lineTree n b).V.erase 0).card =
      ((Finset.range n).filter fun i => firstVisit b (i + 1) = i + 1).card := by
    refine Finset.card_nbij' (fun c => c - 1) (fun i => i + 1) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hc
      obtain ⟨hcV, hc0⟩ := hc
      obtain ⟨hcn, hfv⟩ := mem_lineTree_V.1 hcV
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0)]
      exact hfv
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨mem_lineTree_V.2 ⟨by omega, hi.2⟩, by omega⟩
    · intro c hc
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hc
      show c - 1 + 1 = c
      omega
    · intro i _
      show i + 1 - 1 = i
      omega
  rw [hbij]
  unfold returnSteps
  exact hsplit

end

end GelfondSarnak.Morphic
