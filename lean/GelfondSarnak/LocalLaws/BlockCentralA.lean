import GelfondSarnak.LocalLaws.BlockMoments
import GelfondSarnak.LocalLaws.FibLinksProof
import GelfondSarnak.LocalLaws.MixedModelMarkov
import GelfondSarnak.LocalLaws.BlockCycles

set_option autoImplicit false

/-!
# Paper, Lemma `cllt:blockcentral`, part A: the circle model is a path of the block graph

"Here the model starts at the first index of `J` with its actual circle law. No assumption on
independence of the overlapping words was made."

The circle digits of `x ∈ [0, 1)` (Haar law, `fibMixedLink_holds`, i.e. (cllt:fibonacci-chain))
along `t` consecutive windows of length `m` starting at `q + 2` are a path of `t` edges of the
block graph, started from the circle law `bcNu m q` of the first window (`bc_circle_law`,
`bc_circle_cf`, `bc_circle_real`). The proof follows `mixed_zeck_window` (`MixedModelMarkov`)
with the `m`-word states in place of single digits.
-/

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio
open Classical

/-! ### The edges of the block graph through appended bits -/

/-- The last digit of a state as a bit. -/
def bcLastB {m : ℕ} (u : BlockState m) : Bool := decide (blockLast u.1 = 1)

lemma bc_fibBit_decide {a : ℕ} (ha : a ≤ 1) : fibBit (decide (a = 1)) = a := by
  unfold fibBit
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;> simp

lemma bc_decide_fibBit (c : Bool) : decide (fibBit c = 1) = c := by
  cases c <;> simp [fibBit]

lemma bc_fibBit_last {m : ℕ} (u : BlockState m) : fibBit (bcLastB u) = blockLast u.1 :=
  bc_fibBit_decide (blockLast_le (blockState_legal u))

lemma bc_goldenTrans (a b : Bool) : goldenTrans a b = fibTrans (fibBit a) (fibBit b) :=
  fibMixedLink_holds.2.2.1 a b

/-- The digit appended for the bit `c` after the state `u` (zero for the forbidden pair). -/
def bcNew {m : ℕ} (u : BlockState m) (c : Bool) : ℕ :=
  if c = true ∧ blockLast u.1 = 0 then 1 else 0

lemma bcNew_le {m : ℕ} (u : BlockState m) (c : Bool) : bcNew u c ≤ 1 := by
  unfold bcNew; split_ifs <;> norm_num

lemma bcNew_ok {m : ℕ} (u : BlockState m) (c : Bool) :
    ¬ (blockLast u.1 = 1 ∧ bcNew u c = 1) := by
  unfold bcNew; split_ifs with h
  · rintro ⟨h1, -⟩; rw [h.2] at h1; exact absurd h1 (by norm_num)
  · rintro ⟨-, h2⟩; exact absurd h2 (by norm_num)

lemma bcNew_eq {m : ℕ} (u : BlockState m) (c : Bool) (hc : goldenTrans (bcLastB u) c ≠ 0) :
    bcNew u c = fibBit c := by
  have hl := blockLast_le (blockState_legal u)
  unfold bcNew
  cases c
  · simp [fibBit]
  · have h0 : blockLast u.1 = 0 := by
      by_contra h
      have h1 : blockLast u.1 = 1 := by omega
      apply hc
      have : bcLastB u = true := by unfold bcLastB; simp [h1]
      rw [this]; simp [goldenTrans]
    simp [h0, fibBit]

/-- The state after appending the bit `c`. -/
def bcSucc {m : ℕ} (hm : 1 ≤ m) (u : BlockState m) (c : Bool) : BlockState m :=
  ⟨blockApp u.1 (bcNew u c), (mem_blockStates _).2
    (blockApp_legal hm (blockState_legal u) _ (bcNew_le u c) (bcNew_ok u c))⟩

/-- The edge for the appended bit `c`. -/
def bcEdge {m : ℕ} (hm : 1 ≤ m) (u : BlockState m) (c : Bool) : BlockEdgeT m :=
  ⟨(u, bcSucc hm u c), blockApp_edge hm u.1 _ (bcNew_ok u c)⟩

/-- The edges of a list of appended bits. -/
def bcEdges {m : ℕ} (hm : 1 ≤ m) : BlockState m → List Bool → List (BlockEdgeT m)
  | _, [] => []
  | u, c :: l => bcEdge hm u c :: bcEdges hm (bcSucc hm u c) l

lemma bc_last_succ {m : ℕ} (hm : 1 ≤ m) (u : BlockState m) (c : Bool)
    (hc : goldenTrans (bcLastB u) c ≠ 0) : bcLastB (bcSucc hm u c) = c := by
  unfold bcLastB bcSucc
  simp only [blockLast_app hm, bcNew_eq u c hc, bc_decide_fibBit]

lemma bc_prob_edge {m : ℕ} (hm : 1 ≤ m) {G : MarkovGraph (BlockState m) (BlockEdgeT m)}
    (hG : BlockGraphIs G) (u : BlockState m) (c : Bool) (hc : goldenTrans (bcLastB u) c ≠ 0) :
    G.prob (bcEdge hm u c) = goldenTrans (bcLastB u) c := by
  rw [(hG _).2.2, bc_goldenTrans, bc_fibBit_last]
  show fibTrans (blockLast u.1) (blockLast (blockApp u.1 (bcNew u c))) = _
  rw [blockLast_app hm, bcNew_eq u c hc]

/-- The edges leaving `u` are the edges of the two appended bits. -/
lemma bc_edge_sum {M : Type} [AddCommMonoid M] [Module ℝ M] {m : ℕ} (hm : 1 ≤ m)
    {G : MarkovGraph (BlockState m) (BlockEdgeT m)} (hG : BlockGraphIs G) (u : BlockState m)
    (Ψ : BlockEdgeT m → M) :
    ∑ e, (if G.src e = u then G.prob e else 0) • Ψ e =
      ∑ c : Bool, goldenTrans (bcLastB u) c • Ψ (bcEdge hm u c) := by
  set S := (univ : Finset Bool).filter (fun c => goldenTrans (bcLastB u) c ≠ 0) with hS
  have hR : ∑ c : Bool, goldenTrans (bcLastB u) c • Ψ (bcEdge hm u c) =
      ∑ c ∈ S, goldenTrans (bcLastB u) c • Ψ (bcEdge hm u c) := by
    rw [Finset.sum_filter]; refine sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h, zero_smul]
  have hL : ∑ e, (if G.src e = u then G.prob e else 0) • Ψ e =
      ∑ e ∈ univ.filter (fun e => G.src e = u), G.prob e • Ψ e := by
    rw [Finset.sum_filter]; refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hR, hL]
  symm
  refine Finset.sum_bij (fun c _ => bcEdge hm u c) ?_ ?_ ?_ ?_
  · intro c _
    simp only [mem_filter, mem_univ, true_and]
    exact (hG _).1
  · intro c₁ h₁ c₂ h₂ heq
    simp only [hS, mem_filter, mem_univ, true_and] at h₁ h₂
    have h3 := congrArg (fun e : BlockEdgeT m => blockLast e.1.2.1) heq
    simp only [bcEdge, bcSucc, blockLast_app hm, bcNew_eq u _ h₁, bcNew_eq u _ h₂] at h3
    cases c₁ <;> cases c₂ <;> simp_all [fibBit]
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    have hsrc : e.1.1 = u := by rw [← (hG e).1]; exact he
    have hl' := blockLast_le (blockState_legal e.1.2)
    have hpos := blockEdge_prob_pos e
    refine ⟨decide (blockLast e.1.2.1 = 1), ?_, ?_⟩
    · simp only [hS, mem_filter, mem_univ, true_and]
      rw [bc_goldenTrans, bc_fibBit_last, bc_fibBit_decide hl', ← hsrc]
      exact hpos.ne'
    · have hc : goldenTrans (bcLastB u) (decide (blockLast e.1.2.1 = 1)) ≠ 0 := by
        rw [bc_goldenTrans, bc_fibBit_last, bc_fibBit_decide hl', ← hsrc]
        exact hpos.ne'
      apply Subtype.ext
      apply Prod.ext
      · exact hsrc.symm
      · apply Subtype.ext
        show blockApp u.1 (bcNew u _) = e.1.2.1
        rw [bcNew_eq u _ hc, bc_fibBit_decide hl', ← hsrc]
        exact (blockEdge_eq_app hm e.2).symm
  · intro c hc
    simp only [hS, mem_filter, mem_univ, true_and] at hc
    rw [bc_prob_edge hm hG u c hc]

/-- Paths of the block graph are lists of appended bits (cf. `mixed_golden_edgeSum`). -/
theorem bc_path_sum {M : Type} [AddCommMonoid M] [Module ℝ M] {m : ℕ} (hm : 1 ≤ m)
    {G : MarkovGraph (BlockState m) (BlockEdgeT m)} (hG : BlockGraphIs G) (n : ℕ)
    (u : BlockState m) (Φ : List (BlockEdgeT m) → M) :
    ∑ ps : Fin n → BlockEdgeT m, G.chainWeight u (List.ofFn ps) • Φ (List.ofFn ps) =
      mixedWordSum n (fun l => goldenListW (bcLastB u) l • Φ (bcEdges hm u l)) := by
  induction n generalizing u Φ with
  | zero => simp [MarkovGraph.chainWeight, goldenListW, bcEdges, mixedWordSum_zero]
  | succ n ih =>
    have h1 : ∑ ps : Fin (n + 1) → BlockEdgeT m, G.chainWeight u (List.ofFn ps) •
        Φ (List.ofFn ps) = mixedWordSum (n + 1) (fun l => G.chainWeight u l • Φ l) := rfl
    rw [h1, mixedWordSum_succ, mixedWordSum_succ]
    have h2 : ∀ e : BlockEdgeT m, mixedWordSum n (fun l => G.chainWeight u (e :: l) • Φ (e :: l))
        = (if G.src e = u then G.prob e else 0) • mixedWordSum n
          (fun l => goldenListW (bcLastB (G.tgt e)) l • Φ (e :: bcEdges hm (G.tgt e) l)) := by
      intro e
      rw [← ih (G.tgt e) (fun l => Φ (e :: l))]
      unfold mixedWordSum; rw [Finset.smul_sum]
      refine sum_congr rfl fun ps _ => ?_
      simp only [MarkovGraph.chainWeight]
      split_ifs <;> simp [mul_smul]
    rw [Finset.sum_congr rfl fun e _ => h2 e, bc_edge_sum hm hG u]
    refine Fintype.sum_congr _ _ fun c => ?_
    by_cases hc : goldenTrans (bcLastB u) c = 0
    · simp [goldenListW, hc, mixedWordSum]
    · have ht : G.tgt (bcEdge hm u c) = bcSucc hm u c := (hG _).2.1
      rw [ht, bc_last_succ hm u c hc]
      simp only [goldenListW, bcEdges, mul_smul]
      unfold mixedWordSum; rw [Finset.smul_sum]

/-! ### The circle digits along a window are a path of the block graph -/

/-- `∑_{k<t} (F(δ_{p+k}, …, δ_{p+k+m-1}) - μ)` for a digit sequence `δ`. -/
def bcZd (m : ℕ) (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (p t : ℕ) (δ : ℕ → ℕ) : ℝ :=
  ∑ k ∈ range t, ((F (fun s : Fin m => δ (p + k + s)) : ℝ) - μ)

/-- The model variable `Z_t^*` of `cllt:blockcentral` for the circle digits of `x`. -/
def bcY (m : ℕ) (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (p t : ℕ) (x : ℝ) : ℝ :=
  bcZd m F μ p t (fun i => fibCircDigit i x)

/-- The state of a list of `m` bits (the zero state if it is not legal). -/
def bcState (m : ℕ) (l : List Bool) : BlockState m :=
  if h : (fun s : Fin m => fibBit (l.getD s false)) ∈ blockStates m then ⟨_, h⟩ else blockZero m

/-- The `k`-th window of the state `u` followed by the bits `l`. -/
def bcWin {m : ℕ} (u : BlockState m) (l : List Bool) (k : ℕ) : Fin m → ℕ :=
  fun s => if h : k + s.val < m then u.1 ⟨k + s.val, h⟩ else fibBit (l.getD (k + s.val - m) false)

lemma bc_listW_adj : ∀ (l : List Bool) (b : Bool), goldenListW b l ≠ 0 →
    (¬ (b = true ∧ l.getD 0 false = true)) ∧
      ∀ i, ¬ (l.getD i false = true ∧ l.getD (i + 1) false = true)
  | [], b, _ => by simp
  | c :: l, b, h => by
    have h' : goldenTrans b c * goldenListW c l ≠ 0 := h
    have hc : goldenTrans b c ≠ 0 := left_ne_zero_of_mul h'
    have hl : goldenListW c l ≠ 0 := right_ne_zero_of_mul h'
    obtain ⟨ih1, ih2⟩ := bc_listW_adj l c hl
    refine ⟨?_, fun i => ?_⟩
    · rintro ⟨rfl, h2⟩
      simp only [List.getD_cons_zero] at h2
      subst h2; simp [goldenTrans] at hc
    · rcases i with _ | i
      · simpa using ih1
      · simpa using ih2 i

lemma bc_fibBit_le (b : Bool) : fibBit b ≤ 1 := by cases b <;> simp [fibBit]

lemma bc_fibBit_one {b : Bool} (h : fibBit b = 1) : b = true := by
  cases b <;> simp_all [fibBit]

lemma bc_state_val {m : ℕ} {l : List Bool} {b : Bool} (hW : goldenListW b l ≠ 0) :
    (bcState m l).1 = fun s : Fin m => fibBit (l.getD s false) := by
  have hmem : (fun s : Fin m => fibBit (l.getD s false)) ∈ blockStates m := by
    refine (mem_blockStates _).2 ⟨fun s => bc_fibBit_le _, fun t t' ht h => ?_⟩
    have h1 : l.getD t false = true := bc_fibBit_one (h.1 : fibBit (l.getD t false) = 1)
    have h2 : l.getD (t + 1) false = true :=
      bc_fibBit_one (show fibBit (l.getD (t + 1) false) = 1 by rw [← ht]; exact h.2)
    exact (bc_listW_adj l b hW).2 t ⟨h1, h2⟩
  unfold bcState; simp only [hmem, ↓reduceDIte]

lemma bc_lastB_state {m : ℕ} (hm : 1 ≤ m) {l : List Bool} {b : Bool} (hl : l.length = m)
    (hW : goldenListW b l ≠ 0) (x : Bool) : bcLastB (bcState m l) = l.getLastD x := by
  unfold bcLastB blockLast
  rw [bc_state_val hW]
  simp only [show 0 < m by omega, ↓reduceDIte, bc_decide_fibBit]
  have hne : l ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  rw [List.getLastD_eq_getLast? , List.getLast?_eq_getElem?, hl]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m - 1 < l.length)]
  rfl

lemma bc_win_state {m : ℕ} {l₀ : List Bool} {b : Bool} (hl : l₀.length = m)
    (hW : goldenListW b l₀ ≠ 0) (l₂ : List Bool) (k : ℕ) :
    bcWin (bcState m l₀) l₂ k = fun s : Fin m => fibBit ((l₀ ++ l₂).getD (k + s) false) := by
  funext s
  unfold bcWin
  rw [bc_state_val hW]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), hl]

lemma bc_edges_centred {m : ℕ} (hm : 1 ≤ m) {G : MarkovGraph (BlockState m) (BlockEdgeT m)}
    (hG : BlockGraphIs G) (F : (Fin m → ℕ) → ℤ) (μ : ℝ) :
    ∀ (l : List Bool) (u : BlockState m), goldenListW (bcLastB u) l ≠ 0 →
      markovCentredSum (blockReward F G) μ (bcEdges hm u l) =
        ∑ k ∈ range l.length, ((F (bcWin u l k) : ℝ) - μ)
  | [], u, _ => by simp [bcEdges, markovCentredSum]
  | c :: l, u, hW => by
    have h' : goldenTrans (bcLastB u) c * goldenListW c l ≠ 0 := hW
    have hc : goldenTrans (bcLastB u) c ≠ 0 := left_ne_zero_of_mul h'
    have hl : goldenListW c l ≠ 0 := right_ne_zero_of_mul h'
    have ih := bc_edges_centred hm hG F μ l (bcSucc hm u c) (by rw [bc_last_succ hm u c hc]; exact hl)
    have e1 : markovCentredSum (blockReward F G) μ (bcEdges hm u (c :: l)) =
        ((F u.1 : ℝ) - μ) + markovCentredSum (blockReward F G) μ (bcEdges hm (bcSucc hm u c) l) := by
      simp only [bcEdges, markovCentredSum, List.map_cons, List.sum_cons]
      congr 2
      unfold blockReward; rw [(hG _).1]; rfl
    rw [e1, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · have hf : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a = b → u.1 ⟨a, ha⟩ = u.1 ⟨b, hb⟩ := by
        rintro a b ha hb rfl; rfl
      refine sum_congr rfl fun k _ => ?_
      congr 3
      funext s
      unfold bcWin
      show (if h : k + s.val < m then (blockApp u.1 (bcNew u c)) ⟨k + s.val, h⟩
          else fibBit (l.getD (k + s.val - m) false)) = _
      unfold blockApp
      by_cases h1 : k + 1 + s.val < m
      · have h2 : k + s.val < m := by omega
        have h3 : k + s.val + 1 < m := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        exact hf _ _ _ _ (by omega)
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : k + s.val < m
        · have h3 : ¬ (k + s.val + 1 < m) := by omega
          simp only [h2, h3, ↓reduceDIte]
          rw [bcNew_eq u c hc, show k + 1 + s.val - m = 0 by omega, List.getD_cons_zero]
        · simp only [h2, ↓reduceDIte]
          rw [show k + 1 + s.val - m = (k + s.val - m) + 1 by omega, List.getD_cons_succ]
    · congr 3
      funext s
      unfold bcWin
      have h2 : 0 + s.val < m := by omega
      simp only [h2, ↓reduceDIte]
      exact congrArg u.1 (Fin.ext (by simp))

/-- `ν`: the circle law of the window at `q + 2`. -/
def bcNu (m q : ℕ) (u : BlockState m) : ℝ :=
  mixedWordSum q (fun l₁ => mixedWordSum m (fun l₀ =>
    if bcState m l₀ = u then goldenListW false (l₁ ++ l₀) else 0))

lemma bcNu_nonneg (m q : ℕ) (u : BlockState m) : 0 ≤ bcNu m q u := by
  unfold bcNu mixedWordSum
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    dsimp only
    split_ifs
    exacts [goldenListW_nonneg _ _, le_rfl]

lemma bcNu_sum (m q : ℕ) : ∑ u, bcNu m q u = 1 := by
  unfold bcNu
  rw [← mixedWordSum_sum]
  have : ∀ l₁ : List Bool, ∑ u, mixedWordSum m (fun l₀ =>
      if bcState m l₀ = u then goldenListW false (l₁ ++ l₀) else 0) =
        mixedWordSum m (fun l₀ => goldenListW false (l₁ ++ l₀)) := by
    intro l₁
    rw [← mixedWordSum_sum]
    refine mixedWordSum_congr fun l₀ _ => ?_
    rw [Finset.sum_ite_eq]; simp
  simp only [this]
  rw [← mixedWordSum_add, goldenListW_sum]

lemma bc_digits_list {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (q t : ℕ) (l₁ l₀ l₂ l₃ : List Bool)
    (h₁ : l₁.length = q) (h₀ : l₀.length = m) (h₂ : l₂.length = t) :
    bcZd m F μ (q + 2) t (goldenListDigit (false :: (l₁ ++ (l₀ ++ (l₂ ++ l₃))))) =
      ∑ k ∈ range t, ((F (fun s : Fin m => fibBit ((l₀ ++ l₂).getD (k + s) false)) : ℝ) - μ) := by
  unfold bcZd
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  congr 3
  funext s
  rw [show q + 2 + k + (s : ℕ) = l₁.length + 2 + (k + s) by omega,
    show l₀ ++ (l₂ ++ l₃) = (l₀ ++ l₂) ++ l₃ by simp,
    goldenListDigit_window false l₁ (l₀ ++ l₂) l₃ (k + s) (by simp; omega)]
  rfl

/-- Paper, proof of `cllt:blockcentral`: "Here the model starts at the first index of `J`
with its actual circle law." The circle digits of `x ∈ [0, 1)` along the windows at
`q + 2, …, q + 1 + t` are a path of `t` edges of the block graph, started from the circle law
`bcNu` of the first window. -/
theorem bc_circle_law {m : ℕ} (hm : 1 ≤ m) {G : MarkovGraph (BlockState m) (BlockEdgeT m)}
    (hG : BlockGraphIs G) (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (q t : ℕ) (Φ : ℝ → ℂ) :
    ∫ x in Set.Ico (0 : ℝ) 1, Φ (bcY m F μ (q + 2) t x) =
      ∑ u, bcNu m q u • ∑ ps : Fin t → BlockEdgeT m, G.chainWeight u (List.ofFn ps) •
        Φ (markovCentredSum (blockReward F G) μ (List.ofFn ps)) := by
  set Ψ : BlockState m → ℂ := fun u => ∑ ps : Fin t → BlockEdgeT m,
    G.chainWeight u (List.ofFn ps) • Φ (markovCentredSum (blockReward F G) μ (List.ofFn ps))
    with hΨ
  have hint := fib_golden_integral (q + (m + (t + 1))) (fun δ => Φ (bcZd m F μ (q + 2) t δ)) (by
    intro δ δ' h
    congr 1
    unfold bcZd
    refine sum_congr rfl fun k hk => ?_
    congr 3
    funext s
    have := mem_range.1 hk
    have := s.2
    exact h _ (by omega) (by omega))
  unfold bcY
  rw [hint]
  simp only [goldenWordProb_eq_list, goldenWordDigit_eq_list, ← Complex.real_smul]
  change mixedWordSum (q + (m + (t + 1)) + 1) (fun ℓ => goldenListProb ℓ •
    Φ (bcZd m F μ (q + 2) t (goldenListDigit ℓ))) = _
  rw [mixedWordSum_succ, Fintype.sum_bool]
  simp only [goldenListProb, Bool.true_eq_false, ite_false, zero_smul, ite_true]
  rw [show mixedWordSum (q + (m + (t + 1))) (fun _ : List Bool => (0 : ℂ)) = 0 by
    simp [mixedWordSum], zero_add, mixedWordSum_add]
  have hinner : ∀ l₁ : List Bool, l₁.length = q →
      mixedWordSum (m + (t + 1)) (fun l => goldenListW false (l₁ ++ l) •
        Φ (bcZd m F μ (q + 2) t (goldenListDigit (false :: (l₁ ++ l))))) =
      mixedWordSum m (fun l₀ => goldenListW false (l₁ ++ l₀) • Ψ (bcState m l₀)) := by
    intro l₁ hl₁
    rw [mixedWordSum_add]
    refine mixedWordSum_congr fun l₀ hl₀ => ?_
    have hne : l₀ ≠ [] := by intro h; rw [h] at hl₀; simp at hl₀; omega
    have hlast : (l₁ ++ l₀).getLastD false = l₀.getLastD false := by
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, blockGetLast_append _ _ hne]
    have hW : ∀ l, goldenListW false (l₁ ++ (l₀ ++ l)) =
        goldenListW false (l₁ ++ l₀) * goldenListW (l₀.getLastD false) l := by
      intro l
      rw [← List.append_assoc, goldenListW_append, hlast]
    by_cases hW0 : goldenListW false (l₁ ++ l₀) = 0
    · rw [hW0, zero_smul]
      unfold mixedWordSum
      exact sum_eq_zero fun l _ => by dsimp only; rw [hW, hW0, zero_mul, zero_smul]
    have hW1 : goldenListW (l₁.getLastD false) l₀ ≠ 0 := by
      rw [goldenListW_append] at hW0; exact right_ne_zero_of_mul hW0
    have hb : bcLastB (bcState m l₀) = l₀.getLastD false := bc_lastB_state hm hl₀ hW1 false
    rw [mixedWordSum_add]
    have hterm : ∀ l₂ : List Bool, l₂.length = t →
        mixedWordSum 1 (fun l₃ => goldenListW false (l₁ ++ (l₀ ++ (l₂ ++ l₃))) •
          Φ (bcZd m F μ (q + 2) t (goldenListDigit (false :: (l₁ ++ (l₀ ++ (l₂ ++ l₃))))))) =
        goldenListW false (l₁ ++ l₀) • (goldenListW (bcLastB (bcState m l₀)) l₂ •
          Φ (markovCentredSum (blockReward F G) μ (bcEdges hm (bcState m l₀) l₂))) := by
      intro l₂ hl₂
      have e : ∀ l₃ : List Bool, goldenListW false (l₁ ++ (l₀ ++ (l₂ ++ l₃))) •
          Φ (bcZd m F μ (q + 2) t (goldenListDigit (false :: (l₁ ++ (l₀ ++ (l₂ ++ l₃)))))) =
          (goldenListW false (l₁ ++ l₀) * (goldenListW (bcLastB (bcState m l₀)) l₂ *
            goldenListW (l₂.getLastD (l₀.getLastD false)) l₃)) •
          Φ (∑ k ∈ range t, ((F (fun s : Fin m => fibBit ((l₀ ++ l₂).getD (k + s) false)) : ℝ)
            - μ)) := by
        intro l₃
        rw [bc_digits_list F μ q t l₁ l₀ l₂ l₃ hl₁ hl₀ hl₂, hW,
          goldenListW_append (l₀.getLastD false) l₂ l₃, hb]
      simp only [e]
      rw [mixed_window_tail]
      have hcs : goldenListW (bcLastB (bcState m l₀)) l₂ ≠ 0 →
          markovCentredSum (blockReward F G) μ (bcEdges hm (bcState m l₀) l₂) =
            ∑ k ∈ range t, ((F (fun s : Fin m => fibBit ((l₀ ++ l₂).getD (k + s) false)) : ℝ)
              - μ) := by
        intro hW2
        rw [bc_edges_centred hm hG F μ l₂ _ hW2, hl₂]
        refine sum_congr rfl fun k _ => ?_
        rw [bc_win_state hl₀ hW1]
      by_cases hW2 : goldenListW (bcLastB (bcState m l₀)) l₂ = 0
      · rw [hW2]; simp
      · rw [hcs hW2]
    rw [mixedWordSum_congr hterm, mixedWordSum_smul]
    congr 1
    simp only [hΨ]
    exact (bc_path_sum (M := ℂ) hm hG t (bcState m l₀)
      (fun l => Φ (markovCentredSum (blockReward F G) μ l))).symm
  rw [mixedWordSum_congr hinner]
  unfold bcNu
  simp only [← mixedWordSum_smul_const]
  rw [← mixedWordSum_sum]
  refine mixedWordSum_congr fun l₁ _ => ?_
  rw [← mixedWordSum_sum]
  refine mixedWordSum_congr fun l₀ _ => ?_
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, hΨ]

/-- The characteristic function of the model: (cllt:blockcf) applies to it. -/
theorem bc_circle_cf {m : ℕ} (hm : 1 ≤ m) {G : MarkovGraph (BlockState m) (BlockEdgeT m)}
    (hG : BlockGraphIs G) (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (q t : ℕ) (Φ : ℝ → ℂ) :
    ∫ x in Set.Ico (0 : ℝ) 1, Φ (bcY m F μ (q + 2) t x) =
      G.pathExpectC (bcNu m q) t (fun w => Φ (markovCentredSum (blockReward F G) μ w)) := by
  rw [bc_circle_law hm hG F μ q t Φ]
  unfold MarkovGraph.pathExpectC
  refine sum_congr rfl fun u _ => ?_
  rw [Complex.real_smul]
  congr 1

/-- The real moments of the model: (cllt:blockmom) applies to them. -/
theorem bc_circle_real {m : ℕ} (hm : 1 ≤ m) {G : MarkovGraph (BlockState m) (BlockEdgeT m)}
    (hG : BlockGraphIs G) (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (q t : ℕ) (g : ℝ → ℝ) :
    ∫ x in Set.Ico (0 : ℝ) 1, g (bcY m F μ (q + 2) t x) =
      G.pathExpect (bcNu m q) t (fun w => g (markovCentredSum (blockReward F G) μ w)) := by
  have h := bc_circle_cf hm hG F μ q t (fun y => (g y : ℂ))
  rw [integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]
  unfold MarkovGraph.pathExpectC MarkovGraph.pathExpect
  push_cast
  rfl

lemma bcZd_measurable_aux {m : ℕ} (F : (Fin m → ℕ) → ℤ) (p k : ℕ) :
    Measurable (fun x : ℝ => ((F (fun s : Fin m => fibCircDigit (p + k + s) x) : ℝ))) := by
  have h1 : Measurable (fun x : ℝ => (fun s : Fin m => fibCircDigit (p + k + s) x)) :=
    measurable_pi_iff.2 fun s => fibCircDigit_measurable (p + k + s)
  exact (measurable_of_countable (fun u : Fin m → ℕ => ((F u : ℤ) : ℝ))).comp h1

lemma bcY_measurable {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (p t : ℕ) :
    Measurable (bcY m F μ p t) := by
  unfold bcY bcZd
  exact Finset.measurable_sum _ fun k _ => (bcZd_measurable_aux F p k).sub measurable_const

end GelfondSarnak.LocalLaws
