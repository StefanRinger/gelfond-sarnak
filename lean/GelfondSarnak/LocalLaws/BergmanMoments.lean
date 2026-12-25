import GelfondSarnak.LocalLaws.BergmanProjection
import GelfondSarnak.LocalLaws.Statements
import GelfondSarnak.LocalLaws.ToolsMarkovEnd

/-!
# Moments of the stationary pair chain (Section `cllt:bgmodel`)

Paper, `pisot-laws.tex`, Section `cllt:bgmodel`, (cllt:bgmom) and (cllt:bgcf): "Apply Lemma
`a:markov-moments` directly to the vertex chain with its pair-edge costs."

The pair chain is written as a `MarkovGraph (Fin 19) (Fin 46)`, it is primitive
(`T(1)^5 > 0`), its Poisson data are those of `BgModelChainStatement` and
`BgModelMeanVarStatement`, and the chain mass `bgChainMass` (last-edge recursion) is identified
with the path expectations `pathExpect` (first-edge recursion). Then Lemma
`a:markov-moments` in the form `markovMoments_of_nonempty` (module
`ToolsMarkovEnd`; the vertex type `Fin 19` is nonempty) gives `BgModelMomentsStatement`.

Main result: `bgModelMoments_holds : BgModelMomentsStatement` (no hypotheses).
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

open Real BgQ GelfondSarnak.PisotNumeration

/-! ## Word sums (copied from `MixedModelMarkov.lean`: `mixedWordSum`,
`mixedWordSum_zero`, `mixedWordSum_succ`) -/

/-- The sum of `F` over the lists of length `N` (as `List.ofFn` of words). -/
def bgWordSum {α β : Type} [Fintype α] [AddCommMonoid β] (N : ℕ) (F : List α → β) : β :=
  ∑ u : Fin N → α, F (List.ofFn u)

theorem bgWordSum_zero {α β : Type} [Fintype α] [AddCommMonoid β] (F : List α → β) :
    bgWordSum 0 F = F [] := by
  simp [bgWordSum]

theorem bgWordSum_succ {α β : Type} [Fintype α] [AddCommMonoid β] (N : ℕ) (F : List α → β) :
    bgWordSum (N + 1) F = ∑ c : α, bgWordSum N (fun l => F (c :: l)) := by
  unfold bgWordSum
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

/-! ## The pair graph as a Markov graph -/

/-- The pair edge with index `k`. -/
def bgEdge (k : Fin 46) : BgPairEdge :=
  bgPairEdges.getD k.val ⟨0, 0, false, false, false, false, false, false⟩

theorem bg_edges_finRange : (List.finRange 46).map bgEdge = bgPairEdges := by decide +kernel

theorem bg_list_sum_ite {α M : Type} [AddCommMonoid M] (l : List α) (P : α → Prop)
    [DecidablePred P] (f : α → M) :
    (l.map fun e => if P e then f e else 0).sum = ((l.filter fun e => decide (P e)).map f).sum := by
  induction l with
  | nil => simp
  | cons e l ih => by_cases h : P e <;> simp [List.filter_cons, h, ih]

theorem bg_fin_edge_sum {M : Type} [AddCommMonoid M] (P : BgPairEdge → Prop) [DecidablePred P]
    (f : BgPairEdge → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin 46 => P (bgEdge k)), f (bgEdge k) =
      ((bgPairEdges.filter fun e => decide (P e)).map f).sum := by
  rw [Finset.sum_filter, Fin.sum_univ_def, ← bg_list_sum_ite, ← bg_edges_finRange, List.map_map]
  rfl

theorem bg_fin_edge_sum_all {M : Type} [AddCommMonoid M] (f : BgPairEdge → M) :
    ∑ k : Fin 46, f (bgEdge k) = (bgPairEdges.map f).sum := by
  rw [Fin.sum_univ_def, ← bg_edges_finRange, List.map_map]
  rfl

/-- Fibres of a filtered edge list, with a summand depending on the fibre. -/
theorem bg_fiberG {M : Type} [AddCommMonoid M] (l : List BgPairEdge) (key : BgPairEdge → Fin 19)
    (P : BgPairEdge → Prop) [DecidablePred P] (Q : BgPairEdge → Fin 19 → Prop)
    [∀ e u, Decidable (Q e u)] (hQ : ∀ e u, Q e u ↔ key e = u ∧ P e)
    (F : Fin 19 → BgPairEdge → M) :
    ∑ u, ((l.filter fun e => decide (Q e u)).map (F u)).sum =
      ((l.filter fun e => decide (P e)).map fun e => F (key e) e).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 : ∀ u, ((List.filter (fun e => decide (Q e u)) (e :: l)).map (F u)).sum =
        (if key e = u ∧ P e then F u e else 0) +
          ((List.filter (fun e => decide (Q e u)) l).map (F u)).sum := by
      intro u
      by_cases hk : key e = u ∧ P e
      · have : Q e u := (hQ e u).2 hk
        simp [List.filter_cons, this, hk]
      · have : ¬ Q e u := fun h => hk ((hQ e u).1 h)
        simp only [List.filter_cons, this, decide_false, Bool.false_eq_true, if_false, hk,
          zero_add]
    simp only [h1, Finset.sum_add_distrib, ih]
    by_cases hP : P e
    · simp [List.filter_cons, hP, Finset.sum_ite_eq']
    · simp [List.filter_cons, hP]

theorem bg_edgeProb_pos (e : BgPairEdge) : 0 < bgEdgeProb e := by
  have h := bgModelChain_holds
  unfold bgEdgeProb
  exact div_pos (h.1 e.v) (mul_pos (pow_pos goldenRatio_pos 2) (h.1 e.u))

/-- Paper: `cllt:bgmodel`. The vertex chain of the pair graph as a Markov graph. -/
noncomputable def bgGraph : MarkovGraph (Fin 19) (Fin 46) where
  src k := (bgEdge k).u
  tgt k := (bgEdge k).v
  prob k := bgEdgeProb (bgEdge k)
  prob_pos k := bg_edgeProb_pos _
  row_sum i := by
    rw [bg_fin_edge_sum (fun e => e.u = i) bgEdgeProb]
    exact bgModelChain_holds.2.2.1 i

/-- The pair cost of an edge index. -/
noncomputable def bgGraphCost (k : Fin 46) : ℝ := ((bgEdge k).cost : ℝ)

theorem bgGraph_mat (i j : Fin 19) :
    bgGraph.mat i j = ((bgPairEdges.filter fun e => e.u = i ∧ e.v = j).map bgEdgeProb).sum :=
  bg_fin_edge_sum (fun e => e.u = i ∧ e.v = j) bgEdgeProb

theorem bgGraph_mat_nonneg (i j : Fin 19) : 0 ≤ bgGraph.mat i j :=
  Finset.sum_nonneg fun k _ => (bgGraph.prob_pos k).le

/-- The minimal edge probability is positive. -/
theorem bg_prob_lower : ∃ δ : ℝ, 0 < δ ∧ ∀ e : BgPairEdge, e ∈ bgPairEdges → δ ≤ bgEdgeProb e := by
  refine ⟨(bgPairEdges.map bgEdgeProb).foldr min 1, ?_, ?_⟩
  · have : ∀ l : List BgPairEdge, 0 < (l.map bgEdgeProb).foldr min 1 := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih => simp only [List.map_cons, List.foldr_cons]; exact lt_min (bg_edgeProb_pos e) ih
    exact this _
  · have : ∀ l : List BgPairEdge, ∀ e ∈ l, (l.map bgEdgeProb).foldr min 1 ≤ bgEdgeProb e := by
      intro l
      induction l with
      | nil => simp
      | cons e' l ih =>
        intro e he
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.1 he with rfl | he
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih e he)
    exact this _

theorem bg_list_len_le_sum (l : List BgPairEdge) (δ : ℝ) (f : BgPairEdge → ℝ)
    (h : ∀ e ∈ l, δ ≤ f e) : δ * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
    have := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have := h e List.mem_cons_self
    linarith

/-- Paper: `cllt:bgmodel`, "A primitive finite graph": `T(1)^5 > 0` gives primitivity. -/
theorem bgGraph_primitive : bgGraph.Primitive := by
  obtain ⟨δ, hδ, hδe⟩ := bg_prob_lower
  have hlow : ∀ i j, δ * (bgPairCount i j : ℝ) ≤ bgGraph.mat i j := by
    intro i j
    rw [bgGraph_mat]
    exact bg_list_len_le_sum _ δ _ fun e he => hδe e (List.mem_of_mem_filter he)
  -- entrywise lower bound for the powers
  have hpow : ∀ n : ℕ, ∀ i j, δ ^ n * (((bgPairCount ^ n) i j : ℕ) : ℝ) ≤ (bgGraph.mat ^ n) i j ∧
      0 ≤ δ ^ n * (((bgPairCount ^ n) i j : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp only [pow_zero, one_mul, Matrix.one_apply]
      split_ifs <;> simp
    | succ n ih =>
      intro i j
      rw [pow_succ δ, pow_succ bgPairCount, pow_succ bgGraph.mat, Matrix.mul_apply,
        Matrix.mul_apply, Nat.cast_sum]
      simp only [Nat.cast_mul]
      refine ⟨?_, ?_⟩
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := ih i k
        have h2 := hlow k j
        calc δ ^ n * δ * ((((bgPairCount ^ n) i k : ℕ) : ℝ) * ((bgPairCount k j : ℕ) : ℝ))
            = (δ ^ n * (((bgPairCount ^ n) i k : ℕ) : ℝ)) * (δ * ((bgPairCount k j : ℕ) : ℝ)) := by
              ring
          _ ≤ (bgGraph.mat ^ n) i k * bgGraph.mat k j :=
              mul_le_mul h1.1 h2 (mul_nonneg hδ.le (Nat.cast_nonneg _))
                (h1.2.trans h1.1)
      · exact mul_nonneg (mul_nonneg (pow_nonneg hδ.le _) hδ.le) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine ⟨5, fun i j => ?_⟩
  have h1 := (hpow 5 i j).1
  have h2 : 0 < (bgPairCount ^ 5) i j := bgPairGraph_holds.2.2.2.2.2.2.2.2.1 i j
  have h3 : (0 : ℝ) < δ ^ 5 * (((bgPairCount ^ 5) i j : ℕ) : ℝ) :=
    mul_pos (pow_pos hδ 5) (by exact_mod_cast h2)
  linarith

/-- Paper: `cllt:bgmodel`. The Poisson data of the pair chain. -/
theorem bgGraph_poisson (h : Fin 19 → ℝ)
    (hh : (∀ u, h u - bgPairRowAvg h u = bgPairRowMean u - bgPairMean) ∧
      ∑ u, bgStat u * h u = 0 ∧ bgPairVarWith h = 2 * bgVar) :
    bgGraph.IsPoissonData bgGraphCost bgStat h bgPairMean (bgPairVarWith h) := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := bgModelChain_holds
  have hrow : ∀ i, bgGraph.rowMean bgGraphCost i = bgPairRowMean i := by
    intro i
    exact bg_fin_edge_sum (fun e => e.u = i) (fun e => bgEdgeProb e * (e.cost : ℝ))
  refine ⟨fun i => (hp4 i).le, hp5, fun j => ?_, ?_, fun i => ?_, hh.2.1, ?_⟩
  · simp only [bgGraph_mat, Finset.mul_sum, ← List.sum_map_mul_left]
    rw [bg_fiberG bgPairEdges (fun e => e.u) (fun e => e.v = j) (fun e u => e.u = u ∧ e.v = j)
      (fun _ _ => Iff.rfl) (fun u e => bgStat u * bgEdgeProb e)]
    exact hp6 j
  · simp only [hrow, bgPairRowMean, ← List.sum_map_mul_left]
    rw [bg_fiberG bgPairEdges (fun e => e.u) (fun _ => True) (fun e u => e.u = u)
      (fun _ _ => by simp) (fun u e => bgStat u * (bgEdgeProb e * (e.cost : ℝ)))]
    simp only [decide_true, List.filter_true, bgPairMean]
    congr 1
    apply List.map_congr_left
    intro e _
    ring
  · rw [hrow, ← hh.1 i]
    congr 1
    simp only [bgGraph_mat, bgPairRowAvg, ← List.sum_map_mul_right]
    rw [bg_fiberG bgPairEdges (fun e => e.v) (fun e => e.u = i) (fun e u => e.u = i ∧ e.v = u)
      (fun _ _ => and_comm) (fun u e => bgEdgeProb e * h u)]
  · simp only [Finset.mul_sum]
    have : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => bgGraph.src k = i),
        bgStat i * (bgGraph.prob k * (bgGraphCost k - bgPairMean + h (bgGraph.tgt k) - h i) ^ 2) =
        ((bgPairEdges.filter fun e => e.u = i).map fun e =>
          bgStat i * (bgEdgeProb e * ((e.cost : ℝ) - bgPairMean + h e.v - h i) ^ 2)).sum := by
      intro i
      exact bg_fin_edge_sum (fun e => e.u = i)
        (fun e => bgStat i * (bgEdgeProb e * ((e.cost : ℝ) - bgPairMean + h e.v - h i) ^ 2))
    simp only [this]
    rw [bg_fiberG bgPairEdges (fun e => e.u) (fun _ => True) (fun e u => e.u = u)
      (fun _ _ => by simp)
      (fun u e => bgStat u * (bgEdgeProb e * ((e.cost : ℝ) - bgPairMean + h e.v - h u) ^ 2))]
    simp only [decide_true, List.filter_true, bgPairVarWith]
    congr 1
    apply List.map_congr_left
    intro e _
    ring

/-! ## Chain mass and path expectations -/

/-- The end vertex of an edge path. -/
def bgEndV : Fin 19 → List (Fin 46) → Fin 19
  | i, [] => i
  | _, k :: w => bgEndV (bgEdge k).v w

/-- The total pair cost of an edge path. -/
def bgCosts (w : List (Fin 46)) : ℕ := (w.map fun k => (bgEdge k).cost).sum

/-- `E_i G(end, cost)` over the paths of length `m` from `i`. -/
noncomputable def bgB (m : ℕ) (i : Fin 19) (G : Fin 19 → ℕ → ℂ) : ℂ :=
  bgWordSum m fun w => (bgGraph.chainWeight i w : ℂ) * G (bgEndV i w) (bgCosts w)

/-- The one-step look-ahead `G'(u, c) = ∑_{e : u → v} p(e) G(v, c + g(e))`. -/
noncomputable def bgAhead (G : Fin 19 → ℕ → ℂ) : Fin 19 → ℕ → ℂ := fun u c =>
  ((bgPairEdges.filter fun e => e.u = u).map fun e => (bgEdgeProb e : ℂ) * G e.v (c + e.cost)).sum

theorem bgB_succ (m : ℕ) (i : Fin 19) (G : Fin 19 → ℕ → ℂ) :
    bgB (m + 1) i G = ∑ k : Fin 46, if (bgEdge k).u = i then
      (bgEdgeProb (bgEdge k) : ℂ) * bgB m (bgEdge k).v (fun v c => G v (c + (bgEdge k).cost))
      else 0 := by
  unfold bgB
  rw [bgWordSum_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (bgEdge k).u = i
  · rw [if_pos hk, bgWordSum, bgWordSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [MarkovGraph.chainWeight, bgGraph, hk, if_true, bgEndV, bgCosts, List.map_cons,
      List.sum_cons]
    push_cast
    rw [Nat.add_comm (bgEdge k).cost]
    ring
  · rw [if_neg hk, bgWordSum]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [MarkovGraph.chainWeight, bgGraph, hk, if_false, Complex.ofReal_zero, zero_mul]

theorem bgB_zero (i : Fin 19) (G : Fin 19 → ℕ → ℂ) : bgB 0 i G = G i 0 := by
  simp [bgB, bgWordSum_zero, MarkovGraph.chainWeight, bgEndV, bgCosts]

theorem bgAhead_eq (G : Fin 19 → ℕ → ℂ) (u : Fin 19) (c : ℕ) :
    bgAhead G u c = ∑ k : Fin 46, if (bgEdge k).u = u then
      (bgEdgeProb (bgEdge k) : ℂ) * G (bgEdge k).v (c + (bgEdge k).cost) else 0 := by
  rw [bgAhead, ← bg_list_sum_ite, ← bg_fin_edge_sum_all]

/-- The last step of a path as a look-ahead. -/
theorem bgB_ahead : ∀ (m : ℕ) (i : Fin 19) (G : Fin 19 → ℕ → ℂ),
    bgB (m + 1) i G = bgB m i (bgAhead G) := by
  intro m
  induction m with
  | zero =>
    intro i G
    rw [bgB_succ, bgB_zero, bgAhead_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [bgB_zero]
    · rfl
  | succ m ih =>
    intro i G
    rw [bgB_succ, bgB_succ]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [ih]
      congr 2
      funext u c
      simp only [bgAhead]
      congr 1
      apply List.map_congr_left
      intro e _
      rw [Nat.add_right_comm]
    · rfl

theorem bg_cost_le (e : BgPairEdge) : e.cost ≤ 4 := by
  unfold BgPairEdge.cost; split_ifs <;> simp

theorem bgChainMass_support : ∀ (m : ℕ) (v : Fin 19) (c : ℕ), 4 * m < c → bgChainMass m v c = 0 := by
  intro m
  induction m with
  | zero => intro v c hc; simp [bgChainMass]; omega
  | succ m ih =>
    intro v c hc
    simp only [bgChainMass]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    split_ifs with h
    · rw [ih e.u (c - e.cost) (by have := bg_cost_le e; omega), zero_mul]
    · rfl

/-- `Φ_m(G) = ∑_v ∑_c m_m(v, c) G(v, c)`. -/
noncomputable def bgPhi (m : ℕ) (G : Fin 19 → ℕ → ℂ) : ℂ :=
  ∑ v : Fin 19, ∑ c ∈ Finset.range (4 * m + 1), (bgChainMass m v c : ℂ) * G v c

theorem bg_range_shift (m a : ℕ) (ha : a ≤ 4) (f : ℕ → ℂ) (hf : ∀ c, 4 * m < c → f c = 0) :
    ∑ c ∈ Finset.range (4 * (m + 1) + 1), (if a ≤ c then f (c - a) else 0) =
      ∑ c ∈ Finset.range (4 * m + 1), f c := by
  have h1 : 4 * (m + 1) + 1 = a + (4 * m + 1 + (4 - a)) := by omega
  rw [h1, Finset.sum_range_add, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range a, (if a ≤ x then f (x - a) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [if_neg (by simp at hx; omega)]
  have h3 : ∑ x ∈ Finset.range (4 - a), (if a ≤ a + (4 * m + 1 + x) then
      f (a + (4 * m + 1 + x) - a) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_pos (by omega), hf _ (by omega)]
  rw [h2, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

theorem bg_ofReal_list_sum (l : List ℝ) : ((l.sum : ℝ) : ℂ) = (l.map fun x : ℝ => (x : ℂ)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem bg_sum_list_comm (l : List BgPairEdge) (s : Finset ℕ) (f : BgPairEdge → ℕ → ℂ) :
    ∑ c ∈ s, (l.map fun e => f e c).sum = (l.map fun e => ∑ c ∈ s, f e c).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem bgPhi_succ (m : ℕ) (G : Fin 19 → ℕ → ℂ) : bgPhi (m + 1) G = bgPhi m (bgAhead G) := by
  -- the left side as a sum over edges
  have e1 : ∀ v c, (bgChainMass (m + 1) v c : ℂ) * G v c =
      ((bgPairEdges.filter fun e => e.v = v ∧ True).map fun e => if e.cost ≤ c then
        (bgChainMass m e.u (c - e.cost) : ℂ) * (bgEdgeProb e : ℂ) * G v c else 0).sum := by
    intro v c
    simp only [bgChainMass, and_true]
    rw [← bg_list_sum_ite, bg_ofReal_list_sum, List.map_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro e _
    by_cases h1 : e.v = v <;> by_cases h2 : e.cost ≤ c <;> simp [h1, h2]
  have lhs : bgPhi (m + 1) G = (bgPairEdges.map fun e => ∑ c ∈ Finset.range (4 * m + 1),
      (bgChainMass m e.u c : ℂ) * ((bgEdgeProb e : ℂ) * G e.v (c + e.cost))).sum := by
    unfold bgPhi
    simp only [e1]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun c _ => bg_fiberG bgPairEdges (fun e => e.v) (fun _ => True)
      (fun e u => e.v = u ∧ True) (fun _ _ => Iff.rfl) (fun u e => if e.cost ≤ c then
        (bgChainMass m e.u (c - e.cost) : ℂ) * (bgEdgeProb e : ℂ) * G u c else 0)]
    simp only [decide_true, List.filter_true]
    rw [bg_sum_list_comm]
    congr 1
    apply List.map_congr_left
    intro e _
    have h := bg_range_shift m e.cost (bg_cost_le e)
      (fun c => (bgChainMass m e.u c : ℂ) * ((bgEdgeProb e : ℂ) * G e.v (c + e.cost)))
      (fun c hc => by rw [bgChainMass_support m e.u c hc]; simp)
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · simp only [Nat.sub_add_cancel hc]; ring
    · rfl
  rw [lhs]
  unfold bgPhi bgAhead
  simp only [← List.sum_map_mul_left]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun c _ => bg_fiberG bgPairEdges (fun e => e.u) (fun _ => True)
    (fun e u => e.u = u) (fun _ _ => by simp) (fun u e =>
      (bgChainMass m u c : ℂ) * ((bgEdgeProb e : ℂ) * G e.v (c + e.cost)))]
  simp only [decide_true, List.filter_true]
  rw [bg_sum_list_comm]

theorem bgPhi_eq : ∀ (m : ℕ) (G : Fin 19 → ℕ → ℂ),
    bgPhi m G = ∑ i, (bgStat i : ℂ) * bgB m i G := by
  intro m
  induction m with
  | zero =>
    intro G
    simp [bgPhi, bgChainMass, bgB_zero]
  | succ m ih =>
    intro G
    rw [bgPhi_succ, ih]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bgB_ahead]

theorem bg_centred (μ : ℝ) (l : List (Fin 46)) :
    markovCentredSum bgGraphCost μ l = (bgCosts l : ℝ) - μ * l.length := by
  induction l with
  | nil => simp [markovCentredSum, bgCosts]
  | cons k l ih =>
    simp only [markovCentredSum, bgCosts, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    push_cast
    simp only [bgGraphCost]
    ring

/-- The chain mass expectations are the path expectations (complex form). -/
theorem bg_expectC_eq (m : ℕ) (F : ℝ → ℂ) :
    bgModelExpectC m F =
      bgGraph.pathExpectC bgStat m (fun w => F (markovCentredSum bgGraphCost (2 * bgMu) w)) := by
  have h1 : bgModelExpectC m F = bgPhi m (fun _ c => F ((c : ℝ) - 2 * bgMu * m)) := rfl
  rw [h1, bgPhi_eq]
  unfold MarkovGraph.pathExpectC
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold bgB bgWordSum
  refine Finset.sum_congr rfl fun w _ => ?_
  beta_reduce
  rw [bg_centred, List.length_ofFn]

/-- The chain mass expectations are the path expectations (real form). -/
theorem bg_expect_eq (m : ℕ) (f : ℝ → ℝ) :
    bgModelExpect m f =
      bgGraph.pathExpect bgStat m (fun w => f (markovCentredSum bgGraphCost (2 * bgMu) w)) := by
  apply Complex.ofReal_injective
  have h := bg_expectC_eq m (fun x => (f x : ℂ))
  unfold bgModelExpectC at h
  unfold bgModelExpect MarkovGraph.pathExpect
  unfold MarkovGraph.pathExpectC at h
  push_cast
  exact h

/-! ## The moment and characteristic function bounds -/

/-- Paper: `cllt:bgmodel`, (cllt:bgmom) and (cllt:bgcf), from Lemma `a:markov-moments`
(`markovMoments_of_nonempty`, applied to the nonempty vertex type `Fin 19`). -/
theorem bgModelMoments_holds : BgModelMomentsStatement := by
  obtain ⟨hmean, h, hh⟩ := bgModelMeanVar_holds
  have hP := bgGraph_poisson h hh
  obtain ⟨⟨C, ρ, δ, K, hC, hρ, hρ1, hδ, hK, F, hF, hν⟩, -⟩ :=
    (markovMoments_of_nonempty (Fin 19) (Fin 46) bgGraph bgGraph_primitive bgGraphCost).2
      bgStat h bgPairMean
      (bgPairVarWith h) hP
  obtain ⟨hmom, cν, hcν, hcf⟩ := hν bgStat (fun i => (bgModelChain_holds.2.2.2.1 i).le)
    bgModelChain_holds.2.2.2.2.1
  have hpi : 0 < π := pi_pos
  have hpi1 : 2 * π ≤ 8 * π ^ 3 := by
    have h3 := pi_gt_three
    have h4 : (1 : ℝ) ≤ 4 * π ^ 2 := by nlinarith
    calc 2 * π = 2 * π * 1 := by ring
      _ ≤ 2 * π * (4 * π ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 8 * π ^ 3 := by ring
  refine ⟨C, ρ, δ / (2 * π), 8 * π ^ 3 * K, hC, hρ, hρ1, by positivity, by positivity, ?_, ?_⟩
  · intro m r hm hr
    rw [bg_expect_eq, ← hmean]
    exact hmom m r hm hr
  · intro m θ hθ
    set z : ℂ := 2 * π * Complex.I * θ with hzdef
    have hz : ‖z‖ = 2 * π * |θ| := by
      rw [hzdef]
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos hpi, mul_one]
    have hzδ : ‖z‖ ≤ δ := by
      rw [hz]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hθ
      calc 2 * π * |θ| = |θ| * (2 * π) := by ring
        _ ≤ δ := this
    have hpath : bgModelExpectC m (fun x => eR (θ * x)) =
        bgGraph.pathExpectC bgStat m (fun w => Complex.exp (z *
          (markovCentredSum bgGraphCost bgPairMean w : ℂ))) := by
      rw [bg_expectC_eq, ← hmean]
      unfold eR
      congr 1
      funext w
      congr 1
      rw [hzdef]
      push_cast
      ring
    refine ⟨cν z - 1, (m : ℂ) * (F z - ((bgPairVarWith h : ℝ) : ℂ) * z ^ 2 / 2),
      bgModelExpectC m (fun x => eR (θ * x)) - cν z * Complex.exp ((m : ℂ) * F z), ?_, ?_, ?_, ?_⟩
    · calc ‖cν z - 1‖ ≤ K * ‖z‖ := hcν z hzδ
        _ = K * (2 * π) * |θ| := by rw [hz]; ring
        _ ≤ K * (8 * π ^ 3) * |θ| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg θ)
          exact mul_le_mul_of_nonneg_left hpi1 hK
        _ = 8 * π ^ 3 * K * |θ| := by ring
    · rw [norm_mul, Complex.norm_natCast]
      calc (m : ℝ) * ‖F z - ((bgPairVarWith h : ℝ) : ℂ) * z ^ 2 / 2‖ ≤ m * (K * ‖z‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (hF z hzδ) (Nat.cast_nonneg m)
        _ = 8 * π ^ 3 * K * m * |θ| ^ 3 := by rw [hz]; ring
    · rw [hpath]
      calc _ ≤ K * ‖z‖ * ρ ^ m := hcf m z hzδ
        _ = K * (2 * π) * |θ| * ρ ^ m := by rw [hz]; ring
        _ ≤ K * (8 * π ^ 3) * |θ| * ρ ^ m := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ.le m)
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg θ)
          exact mul_le_mul_of_nonneg_left hpi1 hK
        _ = 8 * π ^ 3 * K * |θ| * ρ ^ m := by ring
    · have hexp : ((-(4 * π ^ 2 * bgVar * m * θ ^ 2) : ℝ) : ℂ) +
          (m : ℂ) * (F z - ((bgPairVarWith h : ℝ) : ℂ) * z ^ 2 / 2) = (m : ℂ) * F z := by
        rw [hh.2.2, hzdef]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hexp]
      ring

end GelfondSarnak.LocalLaws
