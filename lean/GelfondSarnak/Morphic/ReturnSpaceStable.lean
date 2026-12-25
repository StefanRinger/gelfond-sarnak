import GelfondSarnak.Morphic.ReturnSpace

/-!
# Lemma d:return-space: `𝓡 M ⊆ 𝓡`, and segment rows modulo `𝓡`

Paper, Lemma d:return-space: "The space `𝓡` is stable under right multiplication by `M`."
Proof: "Let `χ(a)` be the first active child of `σ(a)` and `Q_a` its preceding passive prefix row.
Inflating a return row `V` gives the return between the selected `χ(a)`'s with row
`VM − Q_a + Q_a = VM`." (Any active child serves; it need not be the first.)
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- Every active letter has an active child. -/
theorem exists_active_child {a₀ c : D.Letter} (hc : D.Active a₀ c) :
    ∃ c₁ ∈ D.subst c, D.Active a₀ c₁ := by
  obtain ⟨m, hm, hmem⟩ := hc.2
  obtain ⟨f, hf0, hfm, hf⟩ := D.exists_path m c a₀ hmem
  refine ⟨f 1, hf0 ▸ hf 0 (by omega), ?_, ?_⟩
  · exact D.reaches_trans hc.1 (D.reaches_of_mem_subst (hf0 ▸ hf 0 (by omega)))
  · rcases Nat.lt_or_ge 1 m with h1 | h1
    · have := D.path_reaches hf h1 le_rfl
      rwa [hfm] at this
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [hfm]
      exact D.reaches_trans hc.1 hc.2

/-- The image of a legal word is legal. -/
theorem legal_flatMap {a₀ : D.Letter} {w : List D.Letter} (hw : D.Legal a₀ w) :
    D.Legal a₀ (w.flatMap D.subst) := by
  obtain ⟨n, a, ha, hinf⟩ := hw
  refine ⟨n + 1, a, ha, ?_⟩
  rw [letterIter_succ']
  exact hinf.flatMap _

/-- A factor of a legal word is legal. -/
theorem legal_of_infix {a₀ : D.Letter} {w w' : List D.Letter} (hw : D.Legal a₀ w)
    (h : w' <:+: w) : D.Legal a₀ w' := by
  obtain ⟨n, a, ha, hinf⟩ := hw
  exact ⟨n, a, ha, h.trans hinf⟩

/-- The row of a concatenation. -/
theorem wordRow_append (u v : List D.Letter) : D.wordRow (u ++ v) = D.wordRow u + D.wordRow v := by
  funext x
  simp [wordRow, List.count_append]

/-- The row of the image of a word is the row times the incidence matrix. -/
theorem wordRow_flatMap (w : List D.Letter) :
    D.wordRow (w.flatMap D.subst) = Matrix.vecMul (D.wordRow w) D.incidenceQ := by
  induction w with
  | nil =>
    funext x
    simp [wordRow, Matrix.vecMul, dotProduct]
  | cons b w ih =>
    rw [List.flatMap_cons, wordRow_append, ih]
    funext x
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, wordRow, incidenceQ, incidence,
      Matrix.map_apply, List.count_cons, beq_iff_eq]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring

/-- Paper, Lemma d:return-space, first assertion: `𝓡 M ⊆ 𝓡`. -/
theorem vecMul_mem_returnSpace {a₀ : D.Letter} {V : D.Letter → ℚ} (hV : V ∈ D.returnSpace a₀) :
    Matrix.vecMul V D.incidenceQ ∈ D.returnSpace a₀ := by
  induction hV using Submodule.span_induction with
  | mem V hV =>
    obtain ⟨c, v, hc, hleg, rfl⟩ := hV
    obtain ⟨c₁, hc₁, hact⟩ := D.exists_active_child hc
    obtain ⟨Q, R, hQR⟩ := List.append_of_mem hc₁
    apply Submodule.subset_span
    refine ⟨c₁, R ++ v.flatMap D.subst ++ Q, hact, ?_, ?_⟩
    · have h1 := D.legal_flatMap hleg
      refine D.legal_of_infix h1 ?_
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_singleton, hQR]
      exact ⟨Q, R, by simp⟩
    · rw [← wordRow_flatMap, List.flatMap_cons, hQR]
      funext x
      simp only [wordRow, List.count_append, List.count_cons]
      push_cast
      ring
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ a hx

/-- Every iterate of an active letter contains an active letter. -/
theorem exists_active_mem_letterIter {a₀ b : D.Letter} (hb : D.Active a₀ b) (k : ℕ) :
    ∃ c ∈ D.letterIter k b, D.Active a₀ c := by
  induction k with
  | zero => exact ⟨b, by simp [letterIter], hb⟩
  | succ k ih =>
    obtain ⟨c, hc, hcact⟩ := ih
    obtain ⟨c₁, hc₁, hact⟩ := D.exists_active_child hcact
    refine ⟨c₁, ?_, hact⟩
    rw [letterIter_succ', List.mem_flatMap]
    exact ⟨c, hc, hc₁⟩

omit D in
theorem infix_flatMap_of_mem {α β : Type*} {l : List α} {f : α → List β} {a : α} (h : a ∈ l) :
    f a <:+: l.flatMap f := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s.flatMap f, t.flatMap f, by simp⟩

/-- Legal words occur in every sufficiently deep image of every active letter (the active block
is positive for a presentation with closed occurrences). -/
theorem legal_infix_letterIter (hocc : D.OccurrenceClosed) {a₀ : D.Letter} {w : List D.Letter}
    (hw : D.Legal a₀ w) : ∃ n : ℕ, ∀ N, n < N → ∀ b, D.Active a₀ b → w <:+: D.letterIter N b := by
  obtain ⟨n, a1, ha1, hinf⟩ := hw
  refine ⟨n, fun N hN b hb => ?_⟩
  obtain ⟨c, hc, hcact⟩ := D.exists_active_mem_letterIter hb (N - n - 1)
  have ha1c : a1 ∈ D.subst c := D.active_mem_subst hocc ha1 hcact
  have h1 : a1 ∈ D.letterIter (N - n) b := by
    have e : N - n = (N - n - 1) + 1 := by omega
    rw [e, letterIter_succ', List.mem_flatMap]
    exact ⟨c, hc, ha1c⟩
  have h2 : D.letterIter N b = (D.letterIter (N - n) b).flatMap (D.letterIter n) := by
    have := D.letterIter_add n (N - n) b
    rwa [show n + (N - n) = N by omega] at this
  rw [h2]
  exact hinf.trans (infix_flatMap_of_mem h1)

/-- The `N`-th image of a legal word is legal. -/
theorem legal_flatMap_letterIter {a₀ : D.Letter} {w : List D.Letter} (hw : D.Legal a₀ w)
    (N : ℕ) : D.Legal a₀ (w.flatMap (D.letterIter N)) := by
  obtain ⟨n, c, hc, hinf⟩ := hw
  refine ⟨N + n, c, hc, ?_⟩
  rw [D.letterIter_add N n c]
  exact hinf.flatMap _

/-- Paper, Lemma d:return-space, second assertion: for fixed active endpoints `a, b`, any two
legal segment rows from `a` to `b` agree modulo `𝓡`. ("Any two legal segments with given
endpoints can be embedded successively and disjointly in one sufficiently deep active word …
Their difference is the difference of a return at `a` and a return at `b`.") -/
theorem wordRow_sub_mem_returnSpace (hocc : D.OccurrenceClosed) {a₀ a b : D.Letter}
    (ha : D.Active a₀ a) (hb : D.Active a₀ b) {s1 s2 : List D.Letter}
    (h1 : D.Legal a₀ (a :: s1 ++ [b])) (h2 : D.Legal a₀ (a :: s2 ++ [b])) :
    D.wordRow (a :: s1) - D.wordRow (a :: s2) ∈ D.returnSpace a₀ := by
  obtain ⟨n1, hn1⟩ := D.legal_infix_letterIter hocc h1
  obtain ⟨n2, hn2⟩ := D.legal_infix_letterIter hocc h2
  set N := n1 + n2 + 1 with hN
  obtain ⟨P1, S1, e1⟩ := hn1 N (by omega) a ha
  obtain ⟨P2, S2, e2⟩ := hn2 N (by omega) b hb
  have hW := D.legal_flatMap_letterIter h1 N
  have hWe : (a :: s1 ++ [b]).flatMap (D.letterIter N) =
      P1 ++ (a :: s1 ++ [b]) ++ S1 ++ s1.flatMap (D.letterIter N) ++ P2 ++ (a :: s2 ++ [b]) ++
        S2 := by
    rw [List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_singleton,
      ← e1, ← e2]
    simp
  set G := S1 ++ s1.flatMap (D.letterIter N) ++ P2 with hG
  have hVa : D.wordRow (a :: (s1 ++ [b] ++ G)) ∈ D.returnSpace a₀ := by
    apply Submodule.subset_span
    refine ⟨a, s1 ++ [b] ++ G, ha, ?_, rfl⟩
    refine D.legal_of_infix hW ⟨P1, s2 ++ [b] ++ S2, ?_⟩
    rw [hWe, hG]
    simp
  have hVb : D.wordRow (b :: (G ++ a :: s2)) ∈ D.returnSpace a₀ := by
    apply Submodule.subset_span
    refine ⟨b, G ++ a :: s2, hb, ?_, rfl⟩
    refine D.legal_of_infix hW ⟨P1 ++ a :: s1, S2, ?_⟩
    rw [hWe, hG]
    simp
  have hdiff : D.wordRow (a :: s1) - D.wordRow (a :: s2) =
      D.wordRow (a :: (s1 ++ [b] ++ G)) - D.wordRow (b :: (G ++ a :: s2)) := by
    funext x
    simp only [Pi.sub_apply, wordRow, List.count_cons, List.count_append, List.count_nil]
    push_cast
    ring
  rw [hdiff]
  exact Submodule.sub_mem _ hVa hVb

end MorphicPresentation

end

end GelfondSarnak.Morphic
