import GelfondSarnak.LocalLaws.BlockStatements
import GelfondSarnak.LocalLaws.FibLoc
import GelfondSarnak.LocalLaws.ToolsMarkovEnd

/-!
# The Markov model on legal `m`-words (first part)

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-markov`:
* `blockM_row`, `blockM_stoch`: `M` is stochastic;
* `blockGraph m hm`: the block graph as `MarkovGraph`, with `blockGraph_mat : G.mat = M`;
* `blockM_pow_pos`: `M^{2m} > 0` (path through `0^m`), `blockState_transGen`: strong
  connectivity;
* `blockPi_pos`, `blockPi_sum`, `blockPi_stat`: `π` is a positive stationary probability vector.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio
open Classical

/-! ### Legal words of length `m` -/

lemma mem_blockStates {m : ℕ} (u : Fin m → ℕ) : u ∈ blockStates m ↔ BlockLegalWord u := by
  classical
  unfold blockStates
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    refine ⟨⟨fun t => ⟨u t, by have := h.1 t; omega⟩, mem_univ _, ?_⟩, h⟩
    funext t; rfl

lemma fibTrans_pos (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hab : ¬ (a = 1 ∧ b = 1)) :
    0 < fibTrans a b :=
  lt_of_lt_of_le (pow_pos fib_r_pos 2) (fibTrans_ge a b ha hb hab)

lemma fibTrans_row (a : ℕ) (ha : a ≤ 1) : fibTrans a 0 + fibTrans a 1 = 1 := by
  unfold fibTrans
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
  · simp only [↓reduceIte, one_ne_zero]; exact fib_r_sq
  · simp

/-- Shift one place and append the digit `d`. -/
def blockApp {m : ℕ} (u : Fin m → ℕ) (d : ℕ) : Fin m → ℕ :=
  fun t => if h : t.val + 1 < m then u ⟨t.val + 1, h⟩ else d

lemma blockLast_app {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℕ) (d : ℕ) :
    blockLast (blockApp u d) = d := by
  unfold blockLast blockApp
  simp only [show 0 < m by omega, ↓reduceDIte, show ¬ (m - 1 + 1 < m) by omega]

lemma blockLast_le {m : ℕ} {u : Fin m → ℕ} (hu : BlockLegalWord u) : blockLast u ≤ 1 := by
  unfold blockLast; split_ifs
  · exact hu.1 _
  · omega

lemma blockFirst_le {m : ℕ} {u : Fin m → ℕ} (hu : BlockLegalWord u) : blockFirst u ≤ 1 := by
  unfold blockFirst; split_ifs
  · exact hu.1 _
  · omega

lemma blockApp_edge {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℕ) (d : ℕ)
    (hd : ¬ (blockLast u = 1 ∧ d = 1)) : BlockEdge u (blockApp u d) := by
  refine ⟨fun t t' ht => ?_, by rw [blockLast_app hm]; exact hd⟩
  unfold blockApp
  have : t.val + 1 < m := by have := t'.2; omega
  simp only [this, ↓reduceDIte]
  congr 1; ext; simp [ht]

lemma blockApp_legal {m : ℕ} (_hm : 1 ≤ m) {u : Fin m → ℕ} (hu : BlockLegalWord u) (d : ℕ)
    (hd1 : d ≤ 1) (hd : ¬ (blockLast u = 1 ∧ d = 1)) : BlockLegalWord (blockApp u d) := by
  refine ⟨fun t => ?_, fun t t' ht => ?_⟩
  · unfold blockApp; split_ifs
    · exact hu.1 _
    · exact hd1
  · unfold blockApp
    have ht1 : t.val + 1 < m := by have := t'.2; omega
    simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t'.val + 1 < m
    · simp only [ht2, ↓reduceDIte]
      exact hu.2 _ _ (by simp [ht])
    · simp only [ht2, ↓reduceDIte]
      intro ⟨h1, h2⟩
      apply hd
      refine ⟨?_, h2⟩
      unfold blockLast
      simp only [show 0 < m by omega, ↓reduceDIte]
      have : (⟨t.val + 1, ht1⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; simp; omega
      rw [← this]; exact h1

lemma blockEdge_eq_app {m : ℕ} (hm : 1 ≤ m) {u u' : Fin m → ℕ} (h : BlockEdge u u') :
    u' = blockApp u (blockLast u') := by
  funext t
  unfold blockApp
  by_cases ht : t.val + 1 < m
  · simp only [ht, ↓reduceDIte]; exact h.1 t ⟨t.val + 1, ht⟩ rfl
  · simp only [ht, ↓reduceDIte]
    unfold blockLast
    simp only [show 0 < m by omega, ↓reduceDIte]
    congr 1; ext; simp; omega

/-! ### The Markov graph -/

lemma blockM_apply {m : ℕ} (u u' : BlockState m) :
    blockM m u u' = if BlockEdge u.1 u'.1 then fibTrans (blockLast u.1) (blockLast u'.1) else 0 :=
  rfl

lemma blockM_nonneg {m : ℕ} (u u' : BlockState m) : 0 ≤ blockM m u u' := by
  rw [blockM_apply]; split_ifs
  · exact fibTrans_nonneg _ _
  · exact le_rfl

lemma blockState_legal {m : ℕ} (u : BlockState m) : BlockLegalWord u.1 :=
  (mem_blockStates u.1).1 u.2

/-- The row sums of `M` are one. -/
lemma blockM_row {m : ℕ} (hm : 1 ≤ m) (u : BlockState m) : ∑ u', blockM m u u' = 1 := by
  classical
  have hu := blockState_legal u
  set l := blockLast u.1
  have hl := blockLast_le hu
  set s0 : BlockState m := ⟨blockApp u.1 0, (mem_blockStates _).2
    (blockApp_legal hm hu 0 (by norm_num) (by omega))⟩
  have hpt : ∀ u' : BlockState m, blockM m u u' =
      (if u' = s0 then fibTrans l 0 else 0) +
        (if u'.1 = blockApp u.1 1 ∧ l ≠ 1 then fibTrans l 1 else 0) := by
    intro u'
    rw [blockM_apply]
    by_cases he : BlockEdge u.1 u'.1
    · simp only [he, ↓reduceIte]
      have heq := blockEdge_eq_app hm he
      have hl' := blockLast_le (blockState_legal u')
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl' with h0 | h1
      · have : u' = s0 := Subtype.ext (by rw [heq, h0])
        have hne : ¬ (u'.1 = blockApp u.1 1 ∧ l ≠ 1) := by
          rintro ⟨e, -⟩
          have := congrArg blockLast e
          rw [blockLast_app hm, h0] at this; omega
        rw [h0, ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_right_of_eq_false _ _ (eq_false hne),
          add_zero]
      · have hne : u' ≠ s0 := by
          intro e
          have := congrArg (fun v : BlockState m => blockLast v.1) e
          simp only [s0, blockLast_app hm] at this; omega
        have hl1 : l ≠ 1 := fun e => he.2 ⟨e, h1⟩
        have hc : u'.1 = blockApp u.1 1 ∧ l ≠ 1 := ⟨by rw [heq, h1], hl1⟩
        rw [h1, ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_left_of_eq_true _ _ (eq_true hc),
          zero_add]
    · simp only [he, ↓reduceIte]
      have h1 : u' ≠ s0 := by
        rintro rfl; exact he (blockApp_edge hm _ _ (by omega))
      have h2 : ¬ (u'.1 = blockApp u.1 1 ∧ l ≠ 1) := by
        rintro ⟨e, hl1⟩
        exact he (e ▸ blockApp_edge hm _ _ (by omega))
      simp only [h1, h2, ↓reduceIte, add_zero]
  rw [sum_congr rfl fun u' _ => hpt u', sum_add_distrib, sum_ite_eq' univ s0]
  simp only [mem_univ, ↓reduceIte]
  by_cases hl1 : l = 1
  · have : ∀ u' : BlockState m, ¬ (u'.1 = blockApp u.1 1 ∧ l ≠ 1) := fun u' h => h.2 hl1
    simp only [this, ↓reduceIte, sum_const_zero, add_zero]
    rw [hl1]; simp [fibTrans]
  · have hs1 : blockApp u.1 1 ∈ blockStates m :=
      (mem_blockStates _).2 (blockApp_legal hm hu 1 le_rfl (by omega))
    rw [sum_eq_single ⟨blockApp u.1 1, hs1⟩]
    · simp only [hl1, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
      exact fibTrans_row l hl
    · intro b _ hb
      have : ¬ (b.1 = blockApp u.1 1 ∧ l ≠ 1) := by rintro ⟨e, -⟩; exact hb (Subtype.ext e)
      simp only [this, ↓reduceIte]
    · intro h; exact absurd (mem_univ _) h

lemma blockEdge_prob_pos {m : ℕ} (e : BlockEdgeT m) :
    0 < fibTrans (blockLast e.1.1.1) (blockLast e.1.2.1) :=
  fibTrans_pos _ _ (blockLast_le (blockState_legal _)) (blockLast_le (blockState_legal _)) e.2.2

/-- The block graph as a `MarkovGraph`. -/
def blockGraph (m : ℕ) (hm : 1 ≤ m) : MarkovGraph (BlockState m) (BlockEdgeT m) where
  src e := e.1.1
  tgt e := e.1.2
  prob e := fibTrans (blockLast e.1.1.1) (blockLast e.1.2.1)
  prob_pos e := blockEdge_prob_pos e
  row_sum i := by
    classical
    rw [← blockM_row hm i]
    have : ∀ j : BlockState m, blockM m i j = ∑ e ∈ univ.filter
        (fun e : BlockEdgeT m => e.1.1 = i ∧ e.1.2 = j),
          fibTrans (blockLast e.1.1.1) (blockLast e.1.2.1) := by
      intro j
      rw [blockM_apply]
      by_cases he : BlockEdge i.1 j.1
      · simp only [he, ↓reduceIte]
        rw [sum_eq_single ⟨(i, j), he⟩]
        · intro b hb hne
          exfalso; apply hne
          simp only [mem_filter, mem_univ, true_and] at hb
          exact Subtype.ext (Prod.ext hb.1 hb.2)
        · intro h; exact absurd (mem_filter.2 ⟨mem_univ _, rfl, rfl⟩) h
      · simp only [he, ↓reduceIte]
        symm; refine sum_eq_zero fun e he' => ?_
        simp only [mem_filter, mem_univ, true_and] at he'
        exfalso; apply he; rw [← he'.1, ← he'.2]; exact e.2
    simp_rw [this]
    rw [← sum_fiberwise (univ.filter fun e : BlockEdgeT m => e.1.1 = i) (fun e => e.1.2)]
    refine sum_congr rfl fun j _ => ?_
    rw [filter_filter]

lemma blockGraph_is {m : ℕ} (hm : 1 ≤ m) : BlockGraphIs (blockGraph m hm) :=
  fun _ => ⟨rfl, rfl, rfl⟩

lemma blockGraph_mat {m : ℕ} (hm : 1 ≤ m) : (blockGraph m hm).mat = blockM m := by
  classical
  funext i j
  unfold MarkovGraph.mat
  rw [blockM_apply]
  by_cases he : BlockEdge i.1 j.1
  · simp only [he, ↓reduceIte]
    rw [sum_eq_single ⟨(i, j), he⟩]
    · rfl
    · intro b hb hne
      exfalso; apply hne
      simp only [mem_filter, mem_univ, true_and] at hb
      exact Subtype.ext (Prod.ext hb.1 hb.2)
    · intro h; exact absurd (mem_filter.2 ⟨mem_univ _, rfl, rfl⟩) h
  · simp only [he, ↓reduceIte]
    refine sum_eq_zero fun e he' => ?_
    simp only [mem_filter, mem_univ, true_and] at he'
    exfalso; apply he; rw [← he'.1, ← he'.2]; exact e.2

lemma blockM_stoch {m : ℕ} (hm : 1 ≤ m) : IsStochMat (blockM m) :=
  ⟨blockM_nonneg, blockM_row hm⟩

/-! ### Windows of a legal sequence, primitivity, strong connectivity -/

/-- A legal digit sequence. -/
def BlockLegalSeq (c : ℕ → ℕ) : Prop := (∀ k, c k ≤ 1) ∧ ∀ k, ¬ (c k = 1 ∧ c (k + 1) = 1)

/-- The window `(c_k, …, c_{k+m-1})`. -/
def blockWinSeq (m : ℕ) (c : ℕ → ℕ) (k : ℕ) : Fin m → ℕ := fun t => c (k + t)

lemma blockWinSeq_legal {m : ℕ} {c : ℕ → ℕ} (hc : BlockLegalSeq c) (k : ℕ) :
    BlockLegalWord (blockWinSeq m c k) := by
  refine ⟨fun t => hc.1 _, fun t t' ht => ?_⟩
  unfold blockWinSeq; rw [ht, ← add_assoc]; exact hc.2 _

lemma blockLast_winSeq {m : ℕ} (hm : 1 ≤ m) (c : ℕ → ℕ) (k : ℕ) :
    blockLast (blockWinSeq m c k) = c (k + (m - 1)) := by
  unfold blockLast blockWinSeq; simp [show 0 < m by omega]

lemma blockWinSeq_edge {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℕ} (hc : BlockLegalSeq c) (k : ℕ) :
    BlockEdge (blockWinSeq m c k) (blockWinSeq m c (k + 1)) := by
  refine ⟨fun t t' ht => ?_, ?_⟩
  · unfold blockWinSeq; rw [ht]; congr 1; omega
  · rw [blockLast_winSeq hm, blockLast_winSeq hm,
      show k + 1 + (m - 1) = k + (m - 1) + 1 by omega]
    exact hc.2 _

/-- The window as a state. -/
def blockWinState (m : ℕ) {c : ℕ → ℕ} (hc : BlockLegalSeq c) (k : ℕ) : BlockState m :=
  ⟨blockWinSeq m c k, (mem_blockStates _).2 (blockWinSeq_legal hc k)⟩

lemma blockM_winSeq_pos {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℕ} (hc : BlockLegalSeq c) (k : ℕ) :
    0 < blockM m (blockWinState m hc k) (blockWinState m hc (k + 1)) := by
  have he : BlockEdge (blockWinState m hc k).1 (blockWinState m hc (k + 1)).1 :=
    blockWinSeq_edge hm hc k
  rw [blockM_apply, ite_eq_left_of_eq_true _ _ (eq_true he)]
  exact fibTrans_pos _ _ (blockLast_le (blockWinSeq_legal hc k))
    (blockLast_le (blockWinSeq_legal hc (k + 1))) (blockWinSeq_edge hm hc k).2

lemma matrix_pow_path {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsStochMat A) (w : ℕ → V) :
    ∀ n, ∏ k ∈ range n, A (w k) (w (k + 1)) ≤ (A ^ n) (w 0) (w n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ, Matrix.mul_apply]
    calc (∏ k ∈ range n, A (w k) (w (k + 1))) * A (w n) (w (n + 1))
        ≤ (A ^ n) (w 0) (w n) * A (w n) (w (n + 1)) :=
          mul_le_mul_of_nonneg_right ih (hA.1 _ _)
      _ ≤ ∑ j, (A ^ n) (w 0) j * A j (w (n + 1)) :=
          single_le_sum (f := fun j => (A ^ n) (w 0) j * A j (w (n + 1)))
            (fun j _ => mul_nonneg ((hA.pow n).1 _ _) (hA.1 _ _)) (mem_univ _)

/-- The connecting sequence `u 0^m u'`. -/
def blockConnect (m : ℕ) (u u' : Fin m → ℕ) : ℕ → ℕ := fun k =>
  if h : k < m then u ⟨k, h⟩ else if k < 2 * m then 0 else
    if h' : k - 2 * m < m then u' ⟨k - 2 * m, h'⟩ else 0

lemma blockConnect_legal {m : ℕ} {u u' : Fin m → ℕ} (hu : BlockLegalWord u)
    (hu' : BlockLegalWord u') : BlockLegalSeq (blockConnect m u u') := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · unfold blockConnect; split_ifs
    · exact hu.1 _
    · omega
    · exact hu'.1 _
    · omega
  · unfold blockConnect
    by_cases h1 : k + 1 < m
    · simp only [h1, show k < m by omega, ↓reduceDIte]
      exact hu.2 ⟨k, by omega⟩ ⟨k + 1, h1⟩ rfl
    · by_cases h2 : k < m
      · simp only [h1, h2, ↓reduceDIte, show k + 1 < 2 * m by omega, ↓reduceIte]; omega
      · by_cases h3 : k + 1 < 2 * m
        · simp only [h1, h2, ↓reduceDIte, h3, show k < 2 * m by omega, ↓reduceIte]; omega
        · by_cases h4 : k < 2 * m
          · simp only [h1, h2, ↓reduceDIte, h3, h4, ↓reduceIte]; omega
          · simp only [h1, h2, ↓reduceDIte, h3, h4, ↓reduceIte]
            by_cases h5 : k + 1 - 2 * m < m
            · simp only [h5, show k - 2 * m < m by omega, ↓reduceDIte]
              exact hu'.2 ⟨k - 2 * m, by omega⟩ ⟨k + 1 - 2 * m, h5⟩ (by simp; omega)
            · simp only [h5, ↓reduceDIte]; omega

lemma blockConnect_start {m : ℕ} (u u' : Fin m → ℕ) : blockWinSeq m (blockConnect m u u') 0 = u := by
  funext t; unfold blockWinSeq blockConnect; simp [t.2]

lemma blockConnect_end {m : ℕ} (u u' : Fin m → ℕ) :
    blockWinSeq m (blockConnect m u u') (2 * m) = u' := by
  funext t; unfold blockWinSeq blockConnect
  simp only [show ¬ (2 * m + t < m) by omega, ↓reduceDIte, show ¬ (2 * m + t < 2 * m) by omega,
    ↓reduceIte, show 2 * m + t - 2 * m < m by omega]
  congr 1; ext; simp

/-- `M^{2m} > 0`. -/
lemma blockM_pow_pos {m : ℕ} (hm : 1 ≤ m) (u u' : BlockState m) : 0 < (blockM m ^ (2 * m)) u u' := by
  have hc := blockConnect_legal (blockState_legal u) (blockState_legal u')
  have h0 : blockWinState m hc 0 = u := Subtype.ext (blockConnect_start u.1 u'.1)
  have h1 : blockWinState m hc (2 * m) = u' := Subtype.ext (blockConnect_end u.1 u'.1)
  have := matrix_pow_path (blockM_stoch hm) (blockWinState m hc) (2 * m)
  rw [h0, h1] at this
  exact lt_of_lt_of_le (prod_pos fun k _ => blockM_winSeq_pos hm hc k) this

lemma transGen_of_path {α : Type} {R : α → α → Prop} (w : ℕ → α) :
    ∀ n, 1 ≤ n → (∀ k, k < n → R (w k) (w (k + 1))) → Relation.TransGen R (w 0) (w n) := by
  intro n hn h
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Relation.TransGen.single (h 0 (by omega))
    · exact Relation.TransGen.tail (ih hpos fun k hk => h k (by omega)) (h n (by omega))

/-- The block graph is strongly connected. -/
lemma blockState_transGen {m : ℕ} (hm : 1 ≤ m) (u u' : BlockState m) :
    Relation.TransGen (fun a b : BlockState m => BlockEdge a.1 b.1) u u' := by
  have hc := blockConnect_legal (blockState_legal u) (blockState_legal u')
  have h0 : blockWinState m hc 0 = u := Subtype.ext (blockConnect_start u.1 u'.1)
  have h1 : blockWinState m hc (2 * m) = u' := Subtype.ext (blockConnect_end u.1 u'.1)
  have := transGen_of_path (R := fun a b : BlockState m => BlockEdge a.1 b.1)
    (blockWinState m hc) (2 * m) (by omega) fun k _ => blockWinSeq_edge hm hc k
  rwa [h0, h1] at this

/-! ### The stationary law `π` -/

/-- The chain product of a word. -/
def blockCP {k : ℕ} (u : Fin k → ℕ) : ℝ :=
  ∏ t : Fin k, (if h : t.val + 1 < k then fibTrans (u t) (u ⟨t.val + 1, h⟩) else 1)

lemma blockPi_eq {m : ℕ} (u : BlockState m) : blockPi m u = fibStat (blockFirst u.1) * blockCP u.1 :=
  rfl

lemma blockCP_eq {n : ℕ} (u : Fin (n + 1) → ℕ) :
    blockCP u = ∏ s : Fin n, fibTrans (u s.castSucc) (u s.succ) := by
  unfold blockCP
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_one, Fin.val_castSucc,
    add_lt_add_iff_right, Fin.is_lt]
  refine prod_congr rfl fun s _ => ?_
  congr 2

lemma blockCP_cons {n : ℕ} (a : ℕ) (v : Fin (n + 1) → ℕ) :
    blockCP (Fin.cons a v : Fin (n + 2) → ℕ) = fibTrans a (v 0) * blockCP v := by
  rw [blockCP_eq, blockCP_eq, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
  congr 1

lemma blockCP_init {n : ℕ} (u : Fin (n + 2) → ℕ) :
    blockCP u = blockCP (Fin.init u) * fibTrans (u (Fin.last n).castSucc) (u (Fin.last (n + 1))) := by
  rw [blockCP_eq, blockCP_eq, Fin.prod_univ_castSucc]
  congr 1

lemma blockFirst_succ {n : ℕ} (u : Fin (n + 1) → ℕ) : blockFirst u = u 0 := by
  unfold blockFirst; simp only [Nat.succ_pos, ↓reduceDIte]; rfl

lemma blockLast_succ {n : ℕ} (u : Fin (n + 1) → ℕ) : blockLast u = u (Fin.last n) := by
  unfold blockLast; simp only [Nat.succ_pos, ↓reduceDIte]; congr 1

lemma fibStat_trans (b : ℕ) (hb : b ≤ 1) :
    fibStat 0 * fibTrans 0 b + fibStat 1 * fibTrans 1 b = fibStat b := by
  have hsq := Real.goldenRatio_sq
  have hne := Real.goldenRatio_ne_zero
  unfold fibStat fibTrans
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · simp only [↓reduceIte, one_ne_zero, mul_one]
    have e : φ ^ 2 * φ⁻¹ = φ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [show φ ^ 2 / (φ ^ 2 + 1) * φ⁻¹ + 1 / (φ ^ 2 + 1) = (φ ^ 2 * φ⁻¹ + 1) / (φ ^ 2 + 1) by ring,
      e, ← hsq]
  · simp only [↓reduceIte, one_ne_zero, mul_zero, add_zero]
    rw [show φ ^ 2 / (φ ^ 2 + 1) * φ⁻¹ ^ 2 = φ ^ 2 * φ⁻¹ ^ 2 / (φ ^ 2 + 1) by ring, ← mul_pow,
      mul_inv_cancel₀ hne, one_pow]

lemma fibStat_sum : fibStat 0 + fibStat 1 = 1 := by
  have hpos : (0 : ℝ) < φ ^ 2 + 1 := by positivity
  unfold fibStat; simp only [↓reduceIte, one_ne_zero]
  rw [← add_div, div_self hpos.ne']

lemma fibStat_pos (a : ℕ) : 0 < fibStat a := by
  unfold fibStat; split_ifs <;> positivity

lemma blockCP_pos {m : ℕ} {u : Fin m → ℕ} (hu : BlockLegalWord u) : 0 < blockCP u := by
  refine prod_pos fun t _ => ?_
  split_ifs with h
  · exact fibTrans_pos _ _ (hu.1 _) (hu.1 _) (hu.2 t ⟨t.val + 1, h⟩ rfl)
  · exact one_pos

lemma blockCP_nonneg {m : ℕ} (u : Fin m → ℕ) : 0 ≤ blockCP u :=
  prod_nonneg fun t _ => by split_ifs <;> [exact fibTrans_nonneg _ _; exact zero_le_one]

lemma blockPi_pos {m : ℕ} (u : BlockState m) : 0 < blockPi m u :=
  mul_pos (fibStat_pos _) (blockCP_pos (blockState_legal u))

/-- The binary words of length `m` as natural-valued words. -/
def blockCastW {m : ℕ} (b : Fin m → Fin 2) : Fin m → ℕ := fun t => (b t : ℕ)

lemma blockCP_illegal {m : ℕ} (b : Fin m → Fin 2) (hb : ¬ BlockLegalWord (blockCastW b)) :
    blockCP (blockCastW b) = 0 := by
  have h1 : ∀ t, blockCastW b t ≤ 1 := fun t => by unfold blockCastW; omega
  have : ∃ t t' : Fin m, t'.val = t.val + 1 ∧ blockCastW b t = 1 ∧ blockCastW b t' = 1 := by
    by_contra hc; push Not at hc
    exact hb ⟨h1, fun t t' ht ⟨e1, e2⟩ => hc t t' ht e1 e2⟩
  obtain ⟨t, t', ht, e1, e2⟩ := this
  refine prod_eq_zero (i := t) (mem_univ _) ?_
  have hlt : t.val + 1 < m := by rw [← ht]; exact t'.2
  simp only [hlt, ↓reduceDIte]
  have : (⟨t.val + 1, hlt⟩ : Fin m) = t' := Fin.ext ht.symm
  rw [this, e1, e2]; simp [fibTrans]

lemma blockStates_sum {m : ℕ} (f : (Fin m → ℕ) → ℝ)
    (hf : ∀ b : Fin m → Fin 2, ¬ BlockLegalWord (blockCastW b) → f (blockCastW b) = 0) :
    ∑ u : BlockState m, f u.1 = ∑ b : Fin m → Fin 2, f (blockCastW b) := by
  rw [Finset.sum_coe_sort (blockStates m) f]
  unfold blockStates
  rw [sum_filter]
  rw [sum_image]
  · refine sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rfl
    · exact (hf b h).symm
  · intro b _ b' _ e
    funext t
    have := congrFun e t
    exact Fin.ext this

lemma blockCastW_cons {n : ℕ} (a : Fin 2) (v : Fin (n + 1) → Fin 2) :
    blockCastW (Fin.cons a v : Fin (n + 2) → Fin 2) = Fin.cons (a : ℕ) (blockCastW v) := by
  funext t
  refine Fin.cases ?_ (fun s => ?_) t
  · simp [blockCastW]
  · simp [blockCastW]

lemma blockPi_sum_aux (n : ℕ) :
    ∑ b : Fin (n + 1) → Fin 2, fibStat (b 0 : ℕ) * blockCP (blockCastW b) = 1 := by
  induction n with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    simp only [blockCP_eq, univ_eq_empty, prod_empty, mul_one]
    exact fibStat_sum
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 2) => Fin 2).sum_comp, Fintype.sum_prod_type]
    have hc : ∀ (a : Fin 2) (v : Fin (n + 1) → Fin 2),
        (Fin.consEquiv fun _ : Fin (n + 2) => Fin 2) (a, v) = Fin.cons a v := fun _ _ => rfl
    simp only [hc, Fin.cons_zero, blockCastW_cons, blockCP_cons]
    rw [sum_comm, ← ih]
    refine sum_congr rfl fun v _ => ?_
    rw [Fin.sum_univ_two]
    have hv : (blockCastW v 0) ≤ 1 := by unfold blockCastW; omega
    have := fibStat_trans _ hv
    simp only [Fin.val_zero, Fin.val_one]
    have e : fibStat (v 0 : ℕ) = fibStat (blockCastW v 0) := rfl
    rw [e, ← this]; ring

lemma blockPi_sum {m : ℕ} (hm : 1 ≤ m) : ∑ u : BlockState m, blockPi m u = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have := blockStates_sum (m := n + 1) (fun u => fibStat (blockFirst u) * blockCP u)
    (fun b hb => by rw [blockCP_illegal b hb, mul_zero])
  simp only [blockPi_eq] at this ⊢
  rw [this, ← blockPi_sum_aux n]
  refine sum_congr rfl fun b _ => ?_
  rw [blockFirst_succ]; rfl

/-- The word `(a, u_0, …, u_{m-2})`. -/
def blockPre {n : ℕ} (a : ℕ) (u : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ := Fin.cons a (Fin.init u)

lemma blockPre_shift {n : ℕ} (a : ℕ) (u : Fin (n + 1) → ℕ) :
    ∀ t t' : Fin (n + 1), t'.val = t.val + 1 → u t = blockPre a u t' := by
  intro t t' ht
  have ht' : t' = (⟨t.val, by have := t'.2; omega⟩ : Fin n).succ := Fin.ext (by simp [ht])
  rw [ht', blockPre, Fin.cons_succ]
  unfold Fin.init; congr 1

lemma blockEdge_pre {n : ℕ} {u u' : Fin (n + 1) → ℕ} (he : BlockEdge u u') :
    u = blockPre (u 0) u' := by
  funext t
  refine Fin.cases ?_ (fun s => ?_) t
  · simp [blockPre]
  · rw [blockPre, Fin.cons_succ]
    unfold Fin.init
    exact (he.1 s.castSucc s.succ (by simp)).symm

lemma blockEdge_pre_iff {n : ℕ} (a : ℕ) (u : Fin (n + 1) → ℕ) :
    BlockEdge (blockPre a u) u ↔ ¬ (blockLast (blockPre a u) = 1 ∧ blockLast u = 1) :=
  ⟨fun h => h.2, fun h => ⟨blockPre_shift a u, h⟩⟩

lemma blockPre_ne {n : ℕ} {a b : ℕ} (u : Fin (n + 1) → ℕ) (hab : a ≠ b) :
    blockPre a u ≠ blockPre b u := by
  intro e; have := congrFun e 0; simp [blockPre] at this; exact hab this

lemma blockPi_pre {n : ℕ} (a : ℕ) (u : Fin (n + 1) → ℕ) :
    fibStat a * blockCP (blockPre a u) * fibTrans (blockLast (blockPre a u)) (blockLast u) =
      fibStat a * fibTrans a (u 0) * blockCP u := by
  rcases n with _ | k
  · rw [blockCP_eq, blockCP_eq, blockLast_succ, blockLast_succ]
    simp only [univ_eq_empty, prod_empty, mul_one]
    simp [blockPre]
  · rw [blockPre, blockCP_cons, blockCP_init u, blockLast_succ, blockLast_succ]
    have e1 : (Fin.cons a (Fin.init u) : Fin (k + 2) → ℕ) (Fin.last (k + 1)) =
        u (Fin.last k).castSucc := by
      rw [show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cons_succ]; rfl
    have e2 : Fin.init u 0 = u 0 := rfl
    rw [e1, e2]; ring

lemma blockPre_val {n : ℕ} (a : ℕ) (u : Fin (n + 1) → ℕ) (t : Fin (n + 1)) :
    blockPre a u t = if t.val = 0 then a else u ⟨t.val - 1, by omega⟩ := by
  refine Fin.cases ?_ (fun s => ?_) t
  · simp [blockPre]
  · simp only [blockPre, Fin.cons_succ, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    rfl

lemma blockPre_legal {n : ℕ} (a : ℕ) (ha : a ≤ 1) {u : Fin (n + 1) → ℕ} (hu : BlockLegalWord u)
    (hau : ¬ (a = 1 ∧ u 0 = 1)) : BlockLegalWord (blockPre a u) := by
  refine ⟨fun t => ?_, fun t t' ht => ?_⟩
  · rw [blockPre_val]; split_ifs
    · exact ha
    · exact hu.1 _
  · rw [blockPre_val, blockPre_val]
    have h't : ¬ (t'.val = 0) := by omega
    simp only [h't, ↓reduceIte]
    by_cases h0 : t.val = 0
    · simp only [h0, ↓reduceIte]
      have : (⟨t'.val - 1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp; omega)
      rw [this]; exact hau
    · simp only [h0, ↓reduceIte]
      exact hu.2 _ _ (by simp; omega)

lemma blockSum_ite_eq {m : ℕ} (x : Fin m → ℕ) (c : ℝ) :
    ∑ u : BlockState m, (if u.1 = x then c else 0) = if x ∈ blockStates m then c else 0 := by
  by_cases hx : x ∈ blockStates m
  · rw [sum_eq_single ⟨x, hx⟩]
    · simp [hx]
    · intro b _ hb
      have : b.1 ≠ x := fun e => hb (Subtype.ext e)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
    refine sum_eq_zero fun u _ => ?_
    have : u.1 ≠ x := fun e => hx (e ▸ u.2)
    simp [this]

/-- `π` is stationary. -/
lemma blockPi_stat {m : ℕ} (hm : 1 ≤ m) (u' : BlockState m) :
    ∑ u, blockPi m u * blockM m u u' = blockPi m u' := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hu' := blockState_legal u'
  set K : ℕ → ℝ := fun a => fibStat a * fibTrans a (u'.1 0) * blockCP u'.1 with hK
  have hpt : ∀ u : BlockState (n + 1), blockPi (n + 1) u * blockM (n + 1) u u' =
      ∑ a : Fin 2, (if u.1 = blockPre (a : ℕ) u'.1 then K a else 0) := by
    intro u
    rw [blockM_apply, blockPi_eq, blockFirst_succ]
    have hu := blockState_legal u
    by_cases he : BlockEdge u.1 u'.1
    · obtain ⟨a, ha⟩ : ∃ a, u.1 0 = a := ⟨_, rfl⟩
      have hpre : u.1 = blockPre a u'.1 := by rw [← ha]; exact blockEdge_pre he
      have ha1 : a ≤ 1 := ha ▸ hu.1 0
      rw [ite_eq_left_of_eq_true _ _ (eq_true he), Fin.sum_univ_two, ha]
      have key : fibStat a * blockCP u.1 * fibTrans (blockLast u.1) (blockLast u'.1) = K a := by
        rw [hpre, blockPi_pre]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha1 with rfl | rfl
      · have hne : u.1 ≠ blockPre 1 u'.1 := by rw [hpre]; exact blockPre_ne _ (by norm_num)
        simp only [Fin.val_zero, Fin.val_one]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpre), ite_eq_right_of_eq_false _ _ (eq_false hne),
          add_zero, key]
      · have hne : u.1 ≠ blockPre 0 u'.1 := by rw [hpre]; exact blockPre_ne _ (by norm_num)
        simp only [Fin.val_zero, Fin.val_one]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpre), ite_eq_right_of_eq_false _ _ (eq_false hne),
          zero_add, key]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false he), mul_zero]
      symm
      refine sum_eq_zero fun a _ => ?_
      by_cases hua : u.1 = blockPre (a : ℕ) u'.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hua)]
        have he' : ¬ BlockEdge (blockPre (a : ℕ) u'.1) u'.1 := by rw [← hua]; exact he
        have hnot := (not_congr (blockEdge_pre_iff (a : ℕ) u'.1)).1 he'
        push Not at hnot
        have := blockPi_pre (a : ℕ) u'.1
        rw [hnot.1, hnot.2] at this
        simp only [hK]
        rw [← this]; simp [fibTrans]
      · simp [hua]
  rw [sum_congr rfl fun u _ => hpt u, sum_comm]
  simp only [blockSum_ite_eq]
  have hKa : ∀ a : Fin 2, (if blockPre (a : ℕ) u'.1 ∈ blockStates (n + 1) then K a else 0) = K a := by
    intro a
    by_cases hz : K a = 0
    · rw [hz]; simp
    · have hlegal : blockPre (a : ℕ) u'.1 ∈ blockStates (n + 1) := by
        rw [mem_blockStates]
        refine blockPre_legal _ (by omega) hu' fun ⟨h1, h2⟩ => hz ?_
        simp only [hK, h1, h2]; simp [fibTrans]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlegal)]
  simp only [hKa]
  rw [Fin.sum_univ_two, blockPi_eq, blockFirst_succ]
  simp only [hK, Fin.val_zero, Fin.val_one]
  rw [← fibStat_trans _ (hu'.1 0)]; ring

end GelfondSarnak.LocalLaws
