import GelfondSarnak.LocalLaws.MixedModelMeasure
import GelfondSarnak.LocalLaws.ToolsMarkovEnd

/-!
# Mixed laws: the comparison model as two Markov chains

Paper, Section `cllt:mixed-inversion`: "In the comparison model the two retained sums are
independent. Lemma `a:markov-moments`, applied to the golden circle chain and to the independent
ordinary digits, gives `𝔼₀|Z|^{2r} ≤ 8(CL)^r r!` and the two characteristic functions."

This file writes the retained windows of the model as paths of two finite Markov graphs (the
golden graph on `{0, 1}` with three edges, eq. `cllt:fibonacci-chain`, and the one-vertex graph
with `q` loops) and derives `MixedModelStatement` from Lemma `a:markov-moments` for nonempty
vertex types (`markovMoments_of_nonempty`). Both graphs have vertices.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration Filter
open scoped BigOperators

/-! ## Sums over words as sums over lists -/

/-- The sum of `F` over the lists of length `N` (as `List.ofFn` of words). -/
def mixedWordSum {α β : Type} [Fintype α] [AddCommMonoid β] (N : ℕ) (F : List α → β) : β :=
  ∑ u : Fin N → α, F (List.ofFn u)

section WordSum

variable {α β : Type} [Fintype α] [AddCommMonoid β]

theorem mixedWordSum_zero (F : List α → β) : mixedWordSum 0 F = F [] := by
  simp [mixedWordSum]

theorem mixedWordSum_succ (N : ℕ) (F : List α → β) :
    mixedWordSum (N + 1) F = ∑ c : α, mixedWordSum N (fun l => F (c :: l)) := by
  unfold mixedWordSum
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

theorem mixedWordSum_congr {N : ℕ} {F G : List α → β} (h : ∀ l, l.length = N → F l = G l) :
    mixedWordSum N F = mixedWordSum N G :=
  Finset.sum_congr rfl fun _ _ => h _ List.length_ofFn

theorem mixedWordSum_add (N₁ N₂ : ℕ) (F : List α → β) :
    mixedWordSum (N₁ + N₂) F =
      mixedWordSum N₁ (fun l₁ => mixedWordSum N₂ (fun l₂ => F (l₁ ++ l₂))) := by
  induction N₁ generalizing F with
  | zero => rw [Nat.zero_add, mixedWordSum_zero]; rfl
  | succ N ih =>
    rw [show N + 1 + N₂ = (N + N₂) + 1 by omega, mixedWordSum_succ, mixedWordSum_succ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih]; rfl

theorem mixedWordSum_smul {M : Type} [AddCommMonoid M] [Module ℝ M] (N : ℕ) (k : ℝ)
    (F : List α → M) :
    mixedWordSum N (fun l => k • F l) = k • mixedWordSum N F := by
  unfold mixedWordSum; rw [Finset.smul_sum]

theorem mixedWordSum_const (N : ℕ) (b : β) :
    mixedWordSum (α := α) N (fun _ => b) = (Fintype.card α ^ N) • b := by
  unfold mixedWordSum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

theorem mixedWordSum_sum {ι : Type} (s : Finset ι) (N : ℕ) (F : ι → List α → β) :
    mixedWordSum N (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, mixedWordSum N (F i) := by
  unfold mixedWordSum; rw [Finset.sum_comm]

end WordSum

/-- Sum over `k < |l|` of `f(l_k)` is the sum over the list. -/
theorem mixed_sum_range_getD {α : Type} (l : List α) (d : α) (f : α → ℝ) :
    ∑ k ∈ Finset.range l.length, f (l.getD k d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

theorem mixed_sum_Icc_eq_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (lo hi : ℕ) :
    ∑ h ∈ Finset.Icc lo hi, f h = ∑ k ∈ Finset.range (hi + 1 - lo), f (lo + k) := by
  rw [← Finset.sum_Ico_eq_sum_range]
  congr 1

/-! ## The golden chain on lists -/

/-- The weight of a list of circle digits following the digit `b`. -/
def goldenListW : Bool → List Bool → ℝ
  | _, [] => 1
  | b, c :: l => goldenTrans b c * goldenListW c l

theorem goldenListW_nonneg (b : Bool) (l : List Bool) : 0 ≤ goldenListW b l := by
  induction l generalizing b with
  | nil => simp [goldenListW]
  | cons c l ih => exact mul_nonneg (goldenTrans_nonneg _ _) (ih c)

theorem goldenListW_append (b : Bool) (l₁ l₂ : List Bool) :
    goldenListW b (l₁ ++ l₂) = goldenListW b l₁ * goldenListW (l₁.getLastD b) l₂ := by
  induction l₁ generalizing b with
  | nil => simp [goldenListW]
  | cons c l ih =>
    simp only [List.cons_append, goldenListW, ih, List.getLastD_cons]
    ring

theorem goldenListW_sum (N : ℕ) (b : Bool) :
    mixedWordSum N (fun l => goldenListW b l) = 1 := by
  induction N generalizing b with
  | zero => simp [mixedWordSum_zero, goldenListW]
  | succ N ih =>
    rw [mixedWordSum_succ]
    simp only [goldenListW]
    have : ∀ c, mixedWordSum N (fun l => goldenTrans b c * goldenListW c l) = goldenTrans b c := by
      intro c
      have h := mixedWordSum_smul (α := Bool) N (goldenTrans b c) (fun l => goldenListW c l)
      simp only [smul_eq_mul] at h
      rw [h, ih, mul_one]
    simp only [this, Fintype.sum_bool]
    rw [add_comm]; exact goldenTrans_row b

theorem goldenPathW_eq_list (H : ℕ) (w : Fin (H + 1) → Bool) :
    goldenPathW H w = goldenListW (w 0) (List.ofFn fun i => w i.succ) := by
  induction H with
  | zero => simp [goldenPathW, goldenListW]
  | succ H ih =>
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw, goldenPathW_cons, ih, List.ofFn_succ]
    simp [goldenListW, Fin.tail]

/-- The probability of a full circle word (first digit zero). -/
def goldenListProb : List Bool → ℝ
  | [] => 0
  | b :: l => if b = false then goldenListW b l else 0

theorem goldenWordProb_eq_list (H : ℕ) (w : Fin (H + 1) → Bool) :
    goldenWordProb H w = goldenListProb (List.ofFn w) := by
  rw [goldenWordProb_eq, List.ofFn_succ, goldenListProb, goldenPathW_eq_list]

/-- The digit at index `i` of a list (position `i − 1`; zero outside `1 ≤ i ≤ |ℓ|`). -/
def goldenListDigit (ℓ : List Bool) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ ℓ.length then (if ℓ.getD (i - 1) false then 1 else 0) else 0

theorem goldenWordDigit_eq_list {H : ℕ} (w : Fin (H + 1) → Bool) :
    goldenWordDigit w = goldenListDigit (List.ofFn w) := by
  funext i
  unfold goldenWordDigit goldenListDigit
  rw [List.length_ofFn]
  by_cases h : 1 ≤ i ∧ i ≤ H + 1
  · rw [dif_pos h, if_pos h, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega),
      List.getElem_ofFn]
  · rw [dif_neg h, if_neg h]

theorem goldenListDigit_window (b : Bool) (l₁ l₂ l₃ : List Bool) (k : ℕ) (hk : k < l₂.length) :
    goldenListDigit (b :: (l₁ ++ (l₂ ++ l₃))) (l₁.length + 2 + k) =
      if l₂.getD k false then 1 else 0 := by
  unfold goldenListDigit
  have hlen : (b :: (l₁ ++ (l₂ ++ l₃))).length = l₁.length + l₂.length + l₃.length + 1 := by
    simp; omega
  rw [if_pos (by rw [hlen]; omega), show l₁.length + 2 + k - 1 = (l₁.length + k) + 1 by omega,
    List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega),
    show l₁.length + k - l₁.length = k by omega, List.getD_append _ _ _ _ hk]

/-- The ordinary digit at position `j` of a list of digits (zero beyond its end). -/
def ordListDigit {q : ℕ} (m : List (Fin q)) (j : ℕ) : ℕ := (m.map Fin.val).getD j 0

theorem ordListDigit_eq {q J : ℕ} (d : Fin J → Fin q) :
    ordListDigit (List.ofFn d) = fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0 := by
  funext j
  unfold ordListDigit
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem ordListDigit_window {q : ℕ} (l₁ l₂ l₃ : List (Fin q)) (k : ℕ) (hk : k < l₂.length) :
    ordListDigit (l₁ ++ (l₂ ++ l₃)) (l₁.length + k) = ((l₂.map Fin.val).getD k 0) := by
  unfold ordListDigit
  rw [List.map_append, List.map_append, List.getD_append_right _ _ _ _ (by simp),
    List.length_map, show l₁.length + k - l₁.length = k by omega,
    List.getD_append _ _ _ _ (by simp; omega)]

/-! ## The two Markov graphs -/

/-- Paper: eq. `cllt:fibonacci-chain` as a Markov graph: vertices `{0, 1}`, edges `0 → 0`
(probability `φ^{-1}`), `0 → 1` (`φ^{-2}`) and `1 → 0` (`1`). -/
def goldenGraph : MarkovGraph Bool (Fin 3) where
  src := ![false, false, true]
  tgt := ![false, true, false]
  prob := ![mixedPhi⁻¹, (mixedPhi ^ 2)⁻¹, 1]
  prob_pos := by
    have := mixedPhi_pos
    intro e; fin_cases e <;> simp <;> positivity
  row_sum := by
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_three]
    have h := goldenTrans_row false
    simp only [goldenTrans] at h
    cases i
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, if_true, Bool.true_eq_false, if_false, add_zero]
      exact h
    · simp

/-- The reward `g(e)`: the digit at the end of the edge. -/
def goldenReward : Fin 3 → ℝ := ![0, 1, 0]

/-- The edge from the digit `b` to the digit `c` (the edge `0 → 1` for the forbidden pair). -/
def goldenMkEdge (b c : Bool) : Fin 3 := if c then 1 else if b then 2 else 0

/-- The edges of a list of digits following the digit `b`. -/
def goldenEdges : Bool → List Bool → List (Fin 3)
  | _, [] => []
  | b, c :: l => goldenMkEdge b c :: goldenEdges c l

theorem goldenEdges_centred (μ : ℝ) (b : Bool) (l : List Bool) :
    markovCentredSum goldenReward μ (goldenEdges b l) =
      (l.map fun c => ((if c then 1 else 0 : ℕ) : ℝ) - μ).sum := by
  induction l generalizing b with
  | nil => simp [goldenEdges, markovCentredSum]
  | cons c l ih =>
    have h := ih c
    unfold markovCentredSum at h ⊢
    simp only [goldenEdges, List.map_cons, List.sum_cons, h]
    congr 1
    cases b <;> cases c <;> simp [goldenMkEdge, goldenReward]

theorem goldenGraph_mat (i j : Bool) : goldenGraph.mat i j = goldenTrans i j := by
  unfold MarkovGraph.mat
  rw [Finset.sum_filter, Fin.sum_univ_three]
  cases i <;> cases j <;> simp [goldenGraph, goldenTrans]

theorem goldenGraph_primitive : goldenGraph.Primitive := by
  refine ⟨2, fun i j => ?_⟩
  have hp := mixedPhi_pos
  rw [sq, Matrix.mul_apply, Fintype.sum_bool]
  simp only [goldenGraph_mat]
  cases i <;> cases j <;> simp [goldenTrans] <;> positivity

theorem mixed_golden_edgeSum {M : Type} [AddCommMonoid M] [Module ℝ M] (n : ℕ) (b : Bool)
    (F : List (Fin 3) → M) :
    ∑ ps : Fin n → Fin 3, goldenGraph.chainWeight b (List.ofFn ps) • F (List.ofFn ps) =
      mixedWordSum n (fun l => goldenListW b l • F (goldenEdges b l)) := by
  induction n generalizing b F with
  | zero => simp [MarkovGraph.chainWeight, goldenListW, goldenEdges, mixedWordSum_zero]
  | succ n ih =>
    change mixedWordSum (n + 1) (fun ps => goldenGraph.chainWeight b ps • F ps) = _
    rw [mixedWordSum_succ, mixedWordSum_succ]
    have hstep : ∀ e : Fin 3, mixedWordSum n (fun ps =>
        goldenGraph.chainWeight b (e :: ps) • F (e :: ps)) =
        if goldenGraph.src e = b then goldenGraph.prob e • mixedWordSum n (fun l =>
          goldenListW (goldenGraph.tgt e) l • F (e :: goldenEdges (goldenGraph.tgt e) l))
        else 0 := by
      intro e
      have h := ih (goldenGraph.tgt e) (fun ps => F (e :: ps))
      simp only [MarkovGraph.chainWeight]
      split_ifs
      · rw [← h, Finset.smul_sum]
        unfold mixedWordSum
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only; rw [mul_smul]
      · simp [mixedWordSum]
    have hc : ∀ c : Bool, mixedWordSum n (fun l => goldenListW b (c :: l) •
        F (goldenEdges b (c :: l))) = goldenTrans b c • mixedWordSum n (fun l =>
          goldenListW c l • F (goldenMkEdge b c :: goldenEdges c l)) := by
      intro c
      rw [← mixedWordSum_smul]
      unfold mixedWordSum
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [goldenListW, goldenEdges, mul_smul]
    simp only [hstep, hc, Fin.sum_univ_three, Fintype.sum_bool]
    cases b
    · simp [goldenGraph, goldenMkEdge, goldenTrans, add_comm]
    · simp [goldenGraph, goldenMkEdge, goldenTrans]

/-- The ordinary digits: one vertex and `q` loops of probability `1/q`. -/
def ordGraph (q : ℕ) (hq : 1 ≤ q) : MarkovGraph Unit (Fin q) where
  src := fun _ => ()
  tgt := fun _ => ()
  prob := fun _ => ((q : ℝ))⁻¹
  prob_pos := fun _ => by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  row_sum := by
    intro i
    have : (q : ℝ) ≠ 0 := by have : (0 : ℝ) < q := by exact_mod_cast hq
                             exact this.ne'
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, this]

/-- The reward of an ordinary digit: its value. -/
def ordReward {q : ℕ} (e : Fin q) : ℝ := ((e : ℕ) : ℝ)

theorem ordGraph_chainWeight {q : ℕ} (hq : 1 ≤ q) (l : List (Fin q)) :
    (ordGraph q hq).chainWeight () l = ((q : ℝ)⁻¹) ^ l.length := by
  induction l with
  | nil => simp [MarkovGraph.chainWeight]
  | cons e l ih =>
    rw [MarkovGraph.chainWeight, if_pos rfl]
    change ((q : ℝ))⁻¹ * (ordGraph q hq).chainWeight () l = _
    rw [ih, List.length_cons, pow_succ]; ring

theorem ordGraph_primitive {q : ℕ} (hq : 1 ≤ q) : (ordGraph q hq).Primitive := by
  refine ⟨1, fun i j => ?_⟩
  have : (q : ℝ) ≠ 0 := by have : (0 : ℝ) < q := by exact_mod_cast hq
                           exact this.ne'
  rw [pow_one]
  simp [MarkovGraph.mat, ordGraph, Finset.sum_const, Finset.card_univ, this]

/-! ## The retained windows of the model are Markov paths -/

/-- The law of the circle digit at index `p + 1` (the start of the window). -/
def goldenStartLaw (p : ℕ) (b : Bool) : ℝ :=
  mixedWordSum p (fun l => if l.getLastD false = b then goldenListW false l else 0)

theorem goldenStartLaw_nonneg (p : ℕ) (b : Bool) : 0 ≤ goldenStartLaw p b :=
  Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs; exacts [goldenListW_nonneg _ _, le_rfl]

theorem goldenStartLaw_sum (p : ℕ) : ∑ b, goldenStartLaw p b = 1 := by
  unfold goldenStartLaw
  rw [← mixedWordSum_sum, ← goldenListW_sum p false]
  refine mixedWordSum_congr fun l _ => ?_
  rw [Fintype.sum_bool]
  cases l.getLastD false <;> simp

theorem mixedWordSum_smul_const {α M : Type} [Fintype α] [AddCommMonoid M] [Module ℝ M]
    (N : ℕ) (f : List α → ℝ) (v : M) :
    mixedWordSum N (fun l => f l • v) = mixedWordSum N f • v := by
  unfold mixedWordSum; rw [Finset.sum_smul]

theorem mixed_window_tail {M : Type} [AddCommMonoid M] [Module ℝ M] (s : ℕ) (A B : ℝ)
    (x : Bool) (V : M) :
    mixedWordSum s (fun l₃ => (A * (B * goldenListW x l₃)) • V) = A • B • V := by
  rw [mixedWordSum_smul_const]
  have : mixedWordSum s (fun l₃ => A * (B * goldenListW x l₃)) = A * (B * 1) := by
    rw [← goldenListW_sum s x]; unfold mixedWordSum; rw [Finset.mul_sum, Finset.mul_sum]
  rw [this, mul_one, mul_smul]

theorem mixed_zeck_window {M : Type} [AddCommMonoid M] [Module ℝ M] (H p n : ℕ)
    (hpn : p + n ≤ H) (Φ : ℝ → M) :
    ∑ w : Fin (H + 1) → Bool, goldenWordProb H w •
        Φ (∑ k ∈ Finset.range n, ((goldenWordDigit w (p + 2 + k) : ℝ) - mixedMuZ)) =
      ∑ b : Bool, goldenStartLaw p b • ∑ ps : Fin n → Fin 3,
        goldenGraph.chainWeight b (List.ofFn ps) •
          Φ (markovCentredSum goldenReward mixedMuZ (List.ofFn ps)) := by
  obtain ⟨s, rfl⟩ : ∃ s, H = p + (n + s) := ⟨H - p - n, by omega⟩
  simp only [goldenWordProb_eq_list, goldenWordDigit_eq_list]
  change mixedWordSum (p + (n + s) + 1) (fun ℓ => goldenListProb ℓ •
    Φ (∑ k ∈ Finset.range n, ((goldenListDigit ℓ (p + 2 + k) : ℝ) - mixedMuZ))) = _
  rw [mixedWordSum_succ, Fintype.sum_bool]
  simp only [goldenListProb, Bool.true_eq_false, if_false, zero_smul, if_true]
  rw [show mixedWordSum (p + (n + s)) (fun _ : List Bool => (0 : M)) = 0 by
    simp [mixedWordSum], zero_add, mixedWordSum_add]
  -- the window
  have hwin : ∀ l₁ : List Bool, l₁.length = p →
      mixedWordSum (n + s) (fun l => goldenListW false (l₁ ++ l) • Φ (∑ k ∈ Finset.range n,
        ((goldenListDigit (false :: (l₁ ++ l)) (p + 2 + k) : ℝ) - mixedMuZ))) =
      goldenListW false l₁ • ∑ ps : Fin n → Fin 3,
        goldenGraph.chainWeight (l₁.getLastD false) (List.ofFn ps) •
          Φ (markovCentredSum goldenReward mixedMuZ (List.ofFn ps)) := by
    intro l₁ hl₁
    have hE := mixed_golden_edgeSum n (l₁.getLastD false)
      (fun ps => Φ (markovCentredSum goldenReward mixedMuZ ps))
    rw [hE, ← mixedWordSum_smul, mixedWordSum_add]
    refine mixedWordSum_congr fun l₂ hl₂ => ?_
    have hsum : ∀ l₃ : List Bool, ∑ k ∈ Finset.range n,
        ((goldenListDigit (false :: (l₁ ++ (l₂ ++ l₃))) (p + 2 + k) : ℝ) - mixedMuZ) =
        markovCentredSum goldenReward mixedMuZ (goldenEdges (l₁.getLastD false) l₂) := by
      intro l₃
      rw [goldenEdges_centred, ← mixed_sum_range_getD l₂ false, hl₂]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← hl₁, goldenListDigit_window _ _ _ _ _ (by rw [hl₂]; exact Finset.mem_range.mp hk)]
    simp only [hsum, goldenListW_append]
    exact mixed_window_tail s _ _ _ _
  rw [mixedWordSum_congr hwin]
  unfold goldenStartLaw
  simp only [← mixedWordSum_smul_const]
  rw [← mixedWordSum_sum]
  refine mixedWordSum_congr fun l _ => ?_
  rw [Fintype.sum_bool]
  cases h : l.getLastD false <;> simp

theorem mixed_ord_window {M : Type} [AddCommMonoid M] [Module ℝ M] {q : ℕ} (hq : 1 ≤ q)
    (J p n : ℕ) (hpn : p + n ≤ J) (Φ : ℝ → M) :
    ∑ d : Fin J → Fin q, ((q : ℝ) ^ J)⁻¹ • Φ (∑ k ∈ Finset.range n,
        ((((fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0) (p + k) : ℕ) : ℝ) -
          mixedMuQ q)) =
      ∑ ps : Fin n → Fin q, (ordGraph q hq).chainWeight () (List.ofFn ps) •
        Φ (markovCentredSum ordReward (mixedMuQ q) (List.ofFn ps)) := by
  obtain ⟨s, rfl⟩ : ∃ s, J = p + (n + s) := ⟨J - p - n, by omega⟩
  have hq0 : (q : ℝ) ≠ 0 := by have : (0 : ℝ) < q := by exact_mod_cast hq
                               exact this.ne'
  have e1 : ∀ (d : Fin (p + (n + s)) → Fin q) (j : ℕ),
      (if h : j < p + (n + s) then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0) =
        ordListDigit (List.ofFn d) j := fun d j => by rw [ordListDigit_eq]
  simp only [e1]
  change mixedWordSum (p + (n + s)) (fun m => ((q : ℝ) ^ (p + (n + s)))⁻¹ •
    Φ (∑ k ∈ Finset.range n, ((ordListDigit m (p + k) : ℝ) - mixedMuQ q))) =
    mixedWordSum n (fun l => (ordGraph q hq).chainWeight () l •
      Φ (markovCentredSum ordReward (mixedMuQ q) l))
  rw [mixedWordSum_add]
  have hwin : ∀ l₁ : List (Fin q), l₁.length = p →
      mixedWordSum (n + s) (fun l => ((q : ℝ) ^ (p + (n + s)))⁻¹ •
        Φ (∑ k ∈ Finset.range n, ((ordListDigit (l₁ ++ l) (p + k) : ℝ) - mixedMuQ q))) =
      ((q : ℝ) ^ p)⁻¹ • mixedWordSum n (fun l => (ordGraph q hq).chainWeight () l •
        Φ (markovCentredSum ordReward (mixedMuQ q) l)) := by
    intro l₁ hl₁
    rw [mixedWordSum_add, ← mixedWordSum_smul]
    refine mixedWordSum_congr fun l₂ hl₂ => ?_
    have hsum : ∀ l₃ : List (Fin q), ∑ k ∈ Finset.range n,
        ((ordListDigit (l₁ ++ (l₂ ++ l₃)) (p + k) : ℝ) - mixedMuQ q) =
        markovCentredSum ordReward (mixedMuQ q) l₂ := by
      intro l₃
      unfold markovCentredSum
      have h := mixed_sum_range_getD (l₂.map Fin.val) 0 (fun x : ℕ => (x : ℝ) - mixedMuQ q)
      rw [List.length_map, hl₂, List.map_map] at h
      rw [show (List.map (fun e => ordReward e - mixedMuQ q) l₂) =
        List.map ((fun x : ℕ => (x : ℝ) - mixedMuQ q) ∘ Fin.val) l₂ from rfl, ← h]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← hl₁, ordListDigit_window _ _ _ _ (by rw [hl₂]; exact Finset.mem_range.mp hk)]
    simp only [hsum]
    rw [mixedWordSum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ordGraph_chainWeight, hl₂,
      smul_smul]
    congr 1
    push_cast
    rw [Fintype.card_fin, pow_add, pow_add, inv_pow]
    field_simp
  rw [mixedWordSum_congr hwin, mixedWordSum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Fintype.card_fin]
  push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero _ hq0), one_smul]

/-! ## The Poisson data of the two graphs -/

theorem mixedPhi_inv : mixedPhi⁻¹ = mixedPhi - 1 := by
  have h := mixedPhi_sq
  have : mixedPhi * (mixedPhi - 1) = 1 := by linear_combination h
  exact inv_eq_of_mul_eq_one_right this

theorem mixedPhi_sq_inv : (mixedPhi ^ 2)⁻¹ = 2 - mixedPhi := by
  rw [← inv_pow, mixedPhi_inv]
  linear_combination mixedPhi_sq

theorem mixedMuZ_eq : mixedMuZ = (3 - mixedPhi) / 5 := by
  unfold mixedMuZ
  have hp := mixedPhi_pos
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (mixedPhi - 2) * mixedPhi_sq

theorem mixedVarZ_eq : mixedVarZ = mixedPhi ^ 3 * ((3 - mixedPhi) / 5) ^ 3 := by
  rw [← mixedMuZ_eq, mixedVarZ, mixedMuZ, div_pow, one_pow, mul_one_div]

theorem goldenTrans_ff : goldenTrans false false = mixedPhi - 1 := by
  rw [goldenTrans, mixedPhi_inv]

theorem goldenTrans_ft : goldenTrans false true = 2 - mixedPhi := by
  rw [goldenTrans, mixedPhi_sq_inv]

theorem mixedPhi_pow3 : mixedPhi ^ 3 = 2 * mixedPhi + 1 := by
  linear_combination (mixedPhi + 1) * mixedPhi_sq

theorem mixedPhi_pow4 : mixedPhi ^ 4 = 3 * mixedPhi + 2 := by
  linear_combination (mixedPhi ^ 2 + mixedPhi + 2) * mixedPhi_sq

theorem mixedPhi_pow5 : mixedPhi ^ 5 = 5 * mixedPhi + 3 := by
  linear_combination (mixedPhi ^ 3 + mixedPhi ^ 2 + 2 * mixedPhi + 3) * mixedPhi_sq

theorem mixedPhi_pow6 : mixedPhi ^ 6 = 8 * mixedPhi + 5 := by
  linear_combination (mixedPhi ^ 4 + mixedPhi ^ 3 + 2 * mixedPhi ^ 2 + 3 * mixedPhi + 5) *
    mixedPhi_sq

theorem mixedPhi_pow7 : mixedPhi ^ 7 = 13 * mixedPhi + 8 := by
  linear_combination (mixedPhi ^ 5 + mixedPhi ^ 4 + 2 * mixedPhi ^ 3 + 3 * mixedPhi ^ 2 +
    5 * mixedPhi + 8) * mixedPhi_sq

/-- Reduce a polynomial identity in `φ` modulo `φ² = φ + 1`. -/
macro "phi_reduce" : tactic => `(tactic| (ring_nf; (try simp only [mixedPhi_sq, mixedPhi_pow3,
  mixedPhi_pow4, mixedPhi_pow5, mixedPhi_pow6, mixedPhi_pow7]); ring_nf))

/-- The Poisson data of the golden graph: `π = (φ²μ_z, μ_z)`, `h = (μ_z², μ_z² − μ_z)`. -/
theorem goldenGraph_poisson :
    goldenGraph.IsPoissonData goldenReward
      (fun b => cond b ((3 - mixedPhi) / 5) ((mixedPhi + 1) * ((3 - mixedPhi) / 5)))
      (fun b => cond b (((3 - mixedPhi) / 5) ^ 2 - (3 - mixedPhi) / 5) (((3 - mixedPhi) / 5) ^ 2))
      mixedMuZ mixedVarZ := by
  have hx1 := mixedPhi_gt_one
  have hx2 : mixedPhi < 2 := by nlinarith [mixedPhi_sq]
  have hrow : ∀ i : Bool, goldenGraph.rowMean goldenReward i = cond i 0 (2 - mixedPhi) := by
    intro i
    unfold MarkovGraph.rowMean
    rw [Finset.sum_filter, Fin.sum_univ_three]
    cases i
    · simp [goldenGraph, goldenReward, mixedPhi_sq_inv]
    · simp [goldenGraph, goldenReward]
  have hvar : ∀ i : Bool, ∑ e ∈ Finset.univ.filter (fun e => goldenGraph.src e = i),
      goldenGraph.prob e * (goldenReward e - mixedMuZ +
        (fun b => cond b (((3 - mixedPhi) / 5) ^ 2 - (3 - mixedPhi) / 5)
          (((3 - mixedPhi) / 5) ^ 2)) (goldenGraph.tgt e) -
        (fun b => cond b (((3 - mixedPhi) / 5) ^ 2 - (3 - mixedPhi) / 5)
          (((3 - mixedPhi) / 5) ^ 2)) i) ^ 2 =
      cond i 0 ((mixedPhi - 1) * ((3 - mixedPhi) / 5) ^ 2 +
        (2 - mixedPhi) * (1 - 2 * ((3 - mixedPhi) / 5)) ^ 2) := by
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_three, mixedMuZ_eq]
    cases i
    · simp only [goldenGraph, goldenReward, mixedPhi_inv, mixedPhi_sq_inv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Bool.cond_true, Bool.cond_false, if_true, if_false, Bool.true_eq_false]
      ring
    · simp only [goldenGraph, goldenReward, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Bool.cond_true, Bool.cond_false, if_true, if_false, Bool.false_eq_true]
      ring
  refine ⟨fun i => ?_, ?_, fun j => ?_, ?_, fun i => ?_, ?_, ?_⟩
  · cases i <;> simp <;> nlinarith
  · rw [Fintype.sum_bool]; simp only [Bool.cond_true, Bool.cond_false]
    phi_reduce
  · rw [Fintype.sum_bool]
    simp only [goldenGraph_mat, Bool.cond_true, Bool.cond_false]
    cases j
    · simp only [goldenTrans_ff, Bool.cond_false]; simp only [goldenTrans]
      phi_reduce
    · simp only [goldenTrans_ft, Bool.cond_true]; simp only [goldenTrans]
      phi_reduce
  · rw [Fintype.sum_bool, hrow, hrow, mixedMuZ_eq]
    simp only [Bool.cond_true, Bool.cond_false]
    phi_reduce
  · rw [Fintype.sum_bool, hrow, mixedMuZ_eq]
    simp only [goldenGraph_mat]
    cases i
    · simp only [Bool.cond_true, Bool.cond_false, goldenTrans_ff, goldenTrans_ft]
      phi_reduce
    · simp only [Bool.cond_true, Bool.cond_false, goldenTrans]
      ring
  · rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    phi_reduce
  · rw [Fintype.sum_bool, hvar, hvar, mixedVarZ_eq]
    simp only [Bool.cond_true, Bool.cond_false]
    phi_reduce

theorem mixed_sum_range_id_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem mixed_sum_range_sq_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The Poisson data of the ordinary digits: `π = 1`, `h = 0`, `μ_q = (q−1)/2`,
`v_q = (q²−1)/12`. -/
theorem ordGraph_poisson {q : ℕ} (hq : 1 ≤ q) :
    (ordGraph q hq).IsPoissonData ordReward (fun _ => 1) (fun _ => 0) (mixedMuQ q)
      (mixedVarQ q) := by
  have hq0 : (q : ℝ) ≠ 0 := by have : (0 : ℝ) < q := by exact_mod_cast hq
                               exact this.ne'
  have hmat : (ordGraph q hq).mat () () = 1 := by
    simp [MarkovGraph.mat, ordGraph, Finset.sum_const, Finset.card_univ, hq0]
  have hsum1 : ∑ e : Fin q, (q : ℝ)⁻¹ * ordReward e = mixedMuQ q := by
    rw [← Finset.mul_sum]
    unfold ordReward
    rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)), mixed_sum_range_id_real, mixedMuQ]
    field_simp
  have hrow : (ordGraph q hq).rowMean ordReward () = mixedMuQ q := by
    unfold MarkovGraph.rowMean
    simpa [ordGraph] using hsum1
  refine ⟨fun _ => zero_le_one, by simp, fun j => by simp [hmat], ?_, fun i => ?_, by simp, ?_⟩
  · simp [hrow]
  · simp [hrow]
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, add_zero, sub_zero]
    simp only [ordGraph]
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
    rw [← Finset.mul_sum]
    unfold ordReward
    rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) - mixedMuQ q) ^ 2)]
    have : ∑ k ∈ Finset.range q, ((k : ℝ) - mixedMuQ q) ^ 2 =
        ∑ k ∈ Finset.range q, (k : ℝ) ^ 2 - 2 * mixedMuQ q * ∑ k ∈ Finset.range q, (k : ℝ) +
          (q : ℝ) * mixedMuQ q ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [show (q : ℝ) * mixedMuQ q ^ 2 = ∑ k ∈ Finset.range q, mixedMuQ q ^ 2 by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, mixed_sum_range_sq_real, mixed_sum_range_id_real, mixedMuQ, mixedVarQ]
    field_simp
    ring

/-! ## The model mean factorizes -/

theorem mixed_ordWeight_sum {q : ℕ} (hq : 1 ≤ q) (J : ℕ) :
    ∑ _d : Fin J → Fin q, ((q : ℝ) ^ J)⁻¹ = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by have : (0 : ℝ) < q := by exact_mod_cast hq
                               exact this.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ hq0)

theorem mixedModelMean_zeckOnly {q : ℕ} (hq : 1 ≤ q) (H J : ℕ) (f : (ℕ → ℕ) → ℝ) :
    mixedModelMean q H J (fun δ _ => f δ) =
      ∑ w : Fin (H + 1) → Bool, goldenWordProb H w • f (goldenWordDigit w) := by
  unfold mixedModelMean
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_eq_mul, ← one_mul (goldenWordProb H w * f (goldenWordDigit w)),
    ← mixed_ordWeight_sum hq J, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem mixedModelMean_ordOnly (q H J : ℕ) (g : (ℕ → ℕ) → ℝ) :
    mixedModelMean q H J (fun _ d => g d) =
      ∑ d : Fin J → Fin q, ((q : ℝ) ^ J)⁻¹ •
        g (fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0) := by
  unfold mixedModelMean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_eq_mul, ← one_mul (((q : ℝ) ^ J)⁻¹ * g _), ← goldenWordProb_sum H, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem mixedModelMean_mono' (q H J : ℕ) {F G : (ℕ → ℕ) → (ℕ → ℕ) → ℝ}
    (h : ∀ δ d, F δ d ≤ G δ d) : mixedModelMean q H J F ≤ mixedModelMean q H J G := by
  unfold mixedModelMean
  refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun d _ => ?_
  exact mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg (goldenWordProb_nonneg _ _) (by positivity))

theorem mixedModelMean_add' (q H J : ℕ) (F G : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    mixedModelMean q H J (fun δ d => F δ d + G δ d) =
      mixedModelMean q H J F + mixedModelMean q H J G := by
  unfold mixedModelMean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem mixedModelMean_cmul' (q H J : ℕ) (k : ℝ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    mixedModelMean q H J (fun δ d => k * F δ d) = k * mixedModelMean q H J F := by
  unfold mixedModelMean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem mixedModelMeanC_prod (q H J : ℕ) (f g : (ℕ → ℕ) → ℂ) :
    mixedModelMeanC q H J (fun δ d => f δ * g d) =
      (∑ w : Fin (H + 1) → Bool, goldenWordProb H w • f (goldenWordDigit w)) *
      ∑ d : Fin J → Fin q, ((q : ℝ) ^ J)⁻¹ •
        g (fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0) := by
  unfold mixedModelMeanC
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Complex.real_smul]
  push_cast
  ring

theorem mixed_norm_ordMean_le {q : ℕ} (hq : 1 ≤ q) (J : ℕ) (g : (ℕ → ℕ) → ℂ)
    (hg : ∀ d, ‖g d‖ ≤ 1) :
    ‖∑ d : Fin J → Fin q, ((q : ℝ) ^ J)⁻¹ •
        g (fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← mixed_ordWeight_sum hq J]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hg _)

/-! ## From the Markov estimate to the Gaussian factor -/

theorem mixed_exp_sub_exp_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
    have := Real.add_one_le_exp (-(b - a)); linarith
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 : 0 < Real.exp (-a) := Real.exp_pos _
  rw [h2]
  nlinarith

/-- The Markov expansion of a characteristic function gives the Gaussian factor:
`‖A − exp(−n v t²/2)‖ ≤ 4K|t| + 2nK|t|³` if `nK|t|³ ≤ 1`. -/
theorem mixed_markov_gauss_bound {v K ρ : ℝ} (hv : 0 ≤ v) (hK : 0 ≤ K) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (F cν : ℂ → ℂ) (n : ℕ) (t : ℝ) (A : ℂ)
    (hF : ‖F ((t : ℂ) * Complex.I) - (v : ℂ) * ((t : ℂ) * Complex.I) ^ 2 / 2‖ ≤ K * |t| ^ 3)
    (hc : ‖cν ((t : ℂ) * Complex.I) - 1‖ ≤ K * |t|)
    (hA : ‖A - cν ((t : ℂ) * Complex.I) * Complex.exp ((n : ℂ) * F ((t : ℂ) * Complex.I))‖ ≤
      K * |t| * ρ ^ n)
    (hsmall : (n : ℝ) * K * |t| ^ 3 ≤ 1) :
    ‖A - ((Real.exp (-((n : ℝ) * v * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      4 * K * |t| + 2 * ((n : ℝ) * K * |t| ^ 3) := by
  set z : ℂ := (t : ℂ) * Complex.I with hz
  set G : ℂ := ((Real.exp (-((n : ℝ) * v * t ^ 2 / 2)) : ℝ) : ℂ) with hG
  set w : ℂ := (n : ℂ) * (F z - (v : ℂ) * z ^ 2 / 2) with hw
  have hGexp : Complex.exp ((n : ℂ) * F z) = G * Complex.exp w := by
    rw [hG, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [hw, hz]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hGn : ‖G‖ ≤ 1 := by
    rw [hG, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (n : ℝ) * v * t ^ 2 / 2 := by positivity
      linarith)
  have hwn : ‖w‖ ≤ (n : ℝ) * K * |t| ^ 3 := by
    rw [hw, norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)
  have hw1 : ‖w‖ ≤ 1 := hwn.trans hsmall
  have hexpw : ‖Complex.exp w‖ ≤ 3 := by
    rw [Complex.norm_exp]
    calc Real.exp w.re ≤ Real.exp 1 := Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw1)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hE : ‖Complex.exp ((n : ℂ) * F z)‖ ≤ 3 := by
    rw [hGexp, norm_mul]
    calc ‖G‖ * ‖Complex.exp w‖ ≤ 1 * 3 := mul_le_mul hGn hexpw (norm_nonneg _) zero_le_one
      _ = 3 := one_mul 3
  have hEG : ‖Complex.exp ((n : ℂ) * F z) - G‖ ≤ 2 * ((n : ℝ) * K * |t| ^ 3) := by
    rw [hGexp, show G * Complex.exp w - G = G * (Complex.exp w - 1) by ring, norm_mul]
    calc ‖G‖ * ‖Complex.exp w - 1‖ ≤ 1 * (2 * ‖w‖) :=
          mul_le_mul hGn (Complex.norm_exp_sub_one_le hw1) (norm_nonneg _) zero_le_one
      _ ≤ 2 * ((n : ℝ) * K * |t| ^ 3) := by linarith
  have hρn : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have h1 : ‖A - cν z * Complex.exp ((n : ℂ) * F z)‖ ≤ K * |t| := by
    refine hA.trans ?_
    calc K * |t| * ρ ^ n ≤ K * |t| * 1 :=
          mul_le_mul_of_nonneg_left hρn (mul_nonneg hK (abs_nonneg _))
      _ = K * |t| := mul_one _
  have h2 : ‖cν z * Complex.exp ((n : ℂ) * F z) - Complex.exp ((n : ℂ) * F z)‖ ≤ 3 * (K * |t|) := by
    rw [show cν z * Complex.exp ((n : ℂ) * F z) - Complex.exp ((n : ℂ) * F z) =
      (cν z - 1) * Complex.exp ((n : ℂ) * F z) by ring, norm_mul]
    calc ‖cν z - 1‖ * ‖Complex.exp ((n : ℂ) * F z)‖ ≤ (K * |t|) * 3 :=
          mul_le_mul hc hE (norm_nonneg _) (mul_nonneg hK (abs_nonneg _))
      _ = 3 * (K * |t|) := mul_comm _ _
  have e : A - G = (A - cν z * Complex.exp ((n : ℂ) * F z)) +
      (cν z * Complex.exp ((n : ℂ) * F z) - Complex.exp ((n : ℂ) * F z)) +
      (Complex.exp ((n : ℂ) * F z) - G) := by ring
  rw [e]
  calc _ ≤ ‖A - cν z * Complex.exp ((n : ℂ) * F z)‖ +
        ‖cν z * Complex.exp ((n : ℂ) * F z) - Complex.exp ((n : ℂ) * F z)‖ +
        ‖Complex.exp ((n : ℂ) * F z) - G‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ K * |t| + 3 * (K * |t|) + 2 * ((n : ℝ) * K * |t| ^ 3) := by
        gcongr
    _ = 4 * K * |t| + 2 * ((n : ℝ) * K * |t| ^ 3) := by ring

theorem mixed_eR_mul_eq_exp (θ x : ℝ) :
    eR (θ * x) = Complex.exp ((((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) * (x : ℂ)) := by
  unfold eR
  congr 1
  push_cast
  ring

/-! ## The retained windows -/

/-- The first retained height `⌈w/c⌉`. -/
def mixedWinLo (c w : ℝ) : ℕ := ⌈w / c⌉₊

/-- The last retained height `⌊(L − w)/c⌋`. -/
def mixedWinHi (c w L : ℝ) : ℕ := ⌊(L - w) / c⌋₊

/-- The number of retained heights. -/
def mixedWinN (c w L : ℝ) : ℕ := mixedWinHi c w L + 1 - mixedWinLo c w

theorem mixed_window_le {c w L : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (hL : 2 * w + c ≤ L) :
    mixedWinLo c w ≤ mixedWinHi c w L + 1 ∧ mixedWinHi c w L ≤ ⌊L / c⌋₊ := by
  have hlo1 : (mixedWinLo c w : ℝ) < w / c + 1 := Nat.ceil_lt_add_one (div_nonneg hw hc.le)
  have hLw : 0 ≤ (L - w) / c := div_nonneg (by linarith) hc.le
  have hhi2 : (L - w) / c < (mixedWinHi c w L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hgap : w / c + 1 ≤ (L - w) / c := by
    rw [div_add_one hc.ne', div_le_div_iff_of_pos_right hc]; linarith
  refine ⟨?_, Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hc.le)⟩
  have : (mixedWinLo c w : ℝ) < (mixedWinHi c w L : ℝ) + 1 := by linarith
  exact_mod_cast this.le

theorem mixed_window_count {c w L : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (hL : 2 * w + c ≤ L) :
    |(mixedWinN c w L : ℝ) - L / c| ≤ 2 * w / c + 1 ∧ (mixedWinN c w L : ℝ) ≤ L / c + 1 := by
  have hlo1 : (mixedWinLo c w : ℝ) < w / c + 1 := Nat.ceil_lt_add_one (div_nonneg hw hc.le)
  have hlo2 : w / c ≤ (mixedWinLo c w : ℝ) := Nat.le_ceil _
  have hLw : 0 ≤ (L - w) / c := div_nonneg (by linarith) hc.le
  have hhi1 : (mixedWinHi c w L : ℝ) ≤ (L - w) / c := Nat.floor_le hLw
  have hhi2 : (L - w) / c < (mixedWinHi c w L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle := (mixed_window_le hc hw hL).1
  have hn : (mixedWinN c w L : ℝ) = (mixedWinHi c w L : ℝ) + 1 - mixedWinLo c w := by
    unfold mixedWinN; rw [Nat.cast_sub hle]; push_cast; ring
  have e1 : (L - w) / c = L / c - w / c := by ring
  have e2 : 2 * w / c = 2 * (w / c) := by ring
  have hwc : 0 ≤ w / c := div_nonneg hw hc.le
  rw [hn, e2]
  constructor
  · rw [abs_le]; constructor <;> linarith
  · linarith

theorem mixed_zeckRetained_window {η L : ℝ} (hw : 0 ≤ mixedW η L) (hwL : mixedW η L ≤ L)
    (hlo : 3 ≤ mixedWinLo (Real.log mixedPhi) (mixedW η L)) (δ : ℕ → ℕ) :
    ∑ h ∈ zeckRetained η L, ((δ (h - 1) : ℝ) - mixedMuZ) =
      ∑ k ∈ Finset.range (mixedWinN (Real.log mixedPhi) (mixedW η L) L),
        ((δ (mixedWinLo (Real.log mixedPhi) (mixedW η L) - 3 + 2 + k) : ℝ) - mixedMuZ) := by
  rw [mixed_zeckRetained_eq η L hw hwL, mixed_sum_Icc_eq_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : mixedWinLo (Real.log mixedPhi) (mixedW η L) + k - 1 =
      mixedWinLo (Real.log mixedPhi) (mixedW η L) - 3 + 2 + k := by omega
  unfold mixedWinLo at e
  rw [e]; rfl

theorem mixed_ordRetained_window {q : ℕ} (hq : 2 ≤ q) {η L : ℝ} (hw : 0 ≤ mixedW η L)
    (hwL : mixedW η L ≤ L) (hlo : 1 ≤ mixedWinLo (Real.log (q : ℝ)) (mixedW η L))
    (d : ℕ → ℕ) :
    ∑ j ∈ ordRetained q η L, ((d (j - 1) : ℝ) - mixedMuQ q) =
      ∑ k ∈ Finset.range (mixedWinN (Real.log (q : ℝ)) (mixedW η L) L),
        ((d (mixedWinLo (Real.log (q : ℝ)) (mixedW η L) - 1 + k) : ℝ) - mixedMuQ q) := by
  rw [mixed_ordRetained_eq hq η L hw hwL, mixed_sum_Icc_eq_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : mixedWinLo (Real.log (q : ℝ)) (mixedW η L) + k - 1 =
      mixedWinLo (Real.log (q : ℝ)) (mixedW η L) - 1 + k := by omega
  unfold mixedWinLo at e
  rw [e]; rfl

/-! ## The two sides as Markov path expectations -/

theorem mixed_pathExpectC_gauss {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MarkovGraph V E) (g : E → ℝ) (μ v K ρ δ : ℝ) (hv : 0 ≤ v) (hK : 0 ≤ K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, ‖z‖ ≤ δ → ‖F z - (v : ℂ) * z ^ 2 / 2‖ ≤ K * ‖z‖ ^ 3) (ν : V → ℝ)
    (cν : ℂ → ℂ) (hc : ∀ z : ℂ, ‖z‖ ≤ δ → ‖cν z - 1‖ ≤ K * ‖z‖)
    (hA : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ δ →
      ‖G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))) -
        cν z * Complex.exp ((n : ℂ) * F z)‖ ≤ K * ‖z‖ * ρ ^ n)
    (n : ℕ) (t : ℝ) (ht : |t| ≤ δ) (hsmall : (n : ℝ) * K * |t| ^ 3 ≤ 1) :
    ‖G.pathExpectC ν n (fun w => Complex.exp (((t : ℂ) * Complex.I) *
        (markovCentredSum g μ w : ℂ))) - ((Real.exp (-((n : ℝ) * v * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      4 * K * |t| + 2 * ((n : ℝ) * K * |t| ^ 3) := by
  have hz : ‖(t : ℂ) * Complex.I‖ = |t| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hF _ (hz ▸ ht)
  have h2 := hc _ (hz ▸ ht)
  have h3 := hA n _ (hz ▸ ht)
  rw [hz] at h1 h2 h3
  exact mixed_markov_gauss_bound hv hK hρ0 hρ1 F cν n t _ h1 h2 h3 hsmall

theorem mixed_zeck_side {M : Type} [AddCommMonoid M] [Module ℝ M] (H p n : ℕ) (hpn : p + n ≤ H)
    (Φ : ℝ → M) :
    ∑ w : Fin (H + 1) → Bool, goldenWordProb H w •
        Φ (∑ k ∈ Finset.range n, ((goldenWordDigit w (p + 2 + k) : ℝ) - mixedMuZ)) =
      ∑ b : Bool, goldenStartLaw p b • ∑ ps : Fin n → Fin 3,
        goldenGraph.chainWeight b (List.ofFn ps) •
          Φ (markovCentredSum goldenReward mixedMuZ (List.ofFn ps)) :=
  mixed_zeck_window H p n hpn Φ

theorem mixed_zeck_sideC (H p n : ℕ) (hpn : p + n ≤ H) (θ : ℝ) :
    ∑ w : Fin (H + 1) → Bool, goldenWordProb H w •
        eR (θ * ∑ k ∈ Finset.range n, ((goldenWordDigit w (p + 2 + k) : ℝ) - mixedMuZ)) =
      goldenGraph.pathExpectC (goldenStartLaw p) n (fun ps => Complex.exp
        ((((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum goldenReward mixedMuZ ps : ℂ))) := by
  rw [mixed_zeck_window H p n hpn (fun x => eR (θ * x))]
  unfold MarkovGraph.pathExpectC
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.real_smul]
  congr 1
  refine Finset.sum_congr rfl fun ps _ => ?_
  rw [Complex.real_smul, mixed_eR_mul_eq_exp]

theorem mixed_zeck_sideR (H p n : ℕ) (hpn : p + n ≤ H) (Φ : ℝ → ℝ) :
    ∑ w : Fin (H + 1) → Bool, goldenWordProb H w •
        Φ (∑ k ∈ Finset.range n, ((goldenWordDigit w (p + 2 + k) : ℝ) - mixedMuZ)) =
      goldenGraph.pathExpect (goldenStartLaw p) n
        (fun ps => Φ (markovCentredSum goldenReward mixedMuZ ps)) := by
  rw [mixed_zeck_window H p n hpn Φ]
  unfold MarkovGraph.pathExpect
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul]
  congr 1

theorem mixed_ord_sideC {q : ℕ} (hq : 1 ≤ q) (J p n : ℕ) (hpn : p + n ≤ J) (α : ℝ) :
    ∑ d : Fin J → Fin q, ((q : ℝ) ^ J)⁻¹ • eR (α * ∑ k ∈ Finset.range n,
        ((((fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0) (p + k) : ℕ) : ℝ) -
          mixedMuQ q)) =
      (ordGraph q hq).pathExpectC (fun _ => 1) n (fun ps => Complex.exp
        ((((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum ordReward (mixedMuQ q) ps : ℂ))) := by
  rw [mixed_ord_window hq J p n hpn (fun x => eR (α * x))]
  unfold MarkovGraph.pathExpectC
  rw [Fintype.sum_unique (ι := Unit)]
  simp only [Complex.ofReal_one, one_mul]
  refine Finset.sum_congr rfl fun ps _ => ?_
  rw [Complex.real_smul, mixed_eR_mul_eq_exp]

theorem mixed_ord_sideR {q : ℕ} (hq : 1 ≤ q) (J p n : ℕ) (hpn : p + n ≤ J) (Φ : ℝ → ℝ) :
    ∑ d : Fin J → Fin q, ((q : ℝ) ^ J)⁻¹ • Φ (∑ k ∈ Finset.range n,
        ((((fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0) (p + k) : ℕ) : ℝ) -
          mixedMuQ q)) =
      (ordGraph q hq).pathExpect (fun _ => 1) n
        (fun ps => Φ (markovCentredSum ordReward (mixedMuQ q) ps)) := by
  rw [mixed_ord_window hq J p n hpn Φ]
  unfold MarkovGraph.pathExpect
  rw [Fintype.sum_unique (ι := Unit), one_mul]
  rfl

theorem mixed_tendsto_sqrt_log_div :
    Tendsto (fun L : ℝ => Real.sqrt (Real.log L / L)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h2
  exact h2

theorem mixed_tendsto_sqrt_log_div_mul_log :
    Tendsto (fun L : ℝ => Real.sqrt (Real.log L / L) * Real.log L) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  simp only [one_mul, add_zero] at h
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL.le
  simp only [Function.comp]
  rw [show Real.log L ^ 3 / L = (Real.log L / L) * Real.log L ^ 2 by ring,
    Real.sqrt_mul (div_nonneg hlog (by linarith)), Real.sqrt_sq hlog]

/-! ## The model bounds -/

/-- The centred Zeckendorf window sum `∑_{k < n} (δ_{p+2+k} − μ_z)`. -/
def mixedZeckWin (p n : ℕ) (δ : ℕ → ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((δ (p + 2 + k) : ℝ) - mixedMuZ)

/-- The centred ordinary window sum `∑_{k < n} (d_{p+k} − μ_q)`. -/
def mixedOrdWin (q p n : ℕ) (d : ℕ → ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((d (p + k) : ℝ) - mixedMuQ q)

theorem mixed_model_zeck_moment {q : ℕ} (hq : 1 ≤ q) (H J p n : ℕ) (hpn : p + n ≤ H)
    (Φ : ℝ → ℝ) :
    mixedModelMean q H J (fun δ _ => Φ (mixedZeckWin p n δ)) =
      goldenGraph.pathExpect (goldenStartLaw p) n
        (fun ps => Φ (markovCentredSum goldenReward mixedMuZ ps)) := by
  rw [mixedModelMean_zeckOnly hq]
  exact mixed_zeck_sideR H p n hpn Φ

theorem mixed_model_ord_moment {q : ℕ} (hq : 1 ≤ q) (H J p n : ℕ) (hpn : p + n ≤ J)
    (Φ : ℝ → ℝ) :
    mixedModelMean q H J (fun _ d => Φ (mixedOrdWin q p n d)) =
      (ordGraph q hq).pathExpect (fun _ => 1) n
        (fun ps => Φ (markovCentredSum ordReward (mixedMuQ q) ps)) := by
  rw [mixedModelMean_ordOnly]
  exact mixed_ord_sideR hq J p n hpn Φ

theorem mixed_model_char {q : ℕ} (hq : 1 ≤ q) (H J pz nz pq nq : ℕ) (hz : pz + nz ≤ H)
    (hq' : pq + nq ≤ J) (θ α : ℝ) :
    mixedModelMeanC q H J (fun δ d => eR (θ * mixedZeckWin pz nz δ + α * mixedOrdWin q pq nq d)) =
      goldenGraph.pathExpectC (goldenStartLaw pz) nz (fun ps => Complex.exp
        ((((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum goldenReward mixedMuZ ps : ℂ))) *
      (ordGraph q hq).pathExpectC (fun _ => 1) nq (fun ps => Complex.exp
        ((((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum ordReward (mixedMuQ q) ps : ℂ))) := by
  simp only [mixed_eR_add]
  rw [mixedModelMeanC_prod, ← mixed_zeck_sideC H pz nz hz θ, ← mixed_ord_sideC hq J pq nq hq' α]
  rfl

theorem mixed_ord_charNorm {q : ℕ} (hq : 1 ≤ q) (J p n : ℕ) (hpn : p + n ≤ J) (α : ℝ) :
    ‖(ordGraph q hq).pathExpectC (fun _ => 1) n (fun ps => Complex.exp
        ((((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum ordReward (mixedMuQ q) ps : ℂ)))‖ ≤ 1 := by
  rw [← mixed_ord_sideC hq J p n hpn α]
  exact mixed_norm_ordMean_le hq J
    (fun D => eR (α * ∑ k ∈ Finset.range n, ((D (p + k) : ℝ) - mixedMuQ q)))
    fun d => by rw [mixed_norm_eR]

theorem mixed_two_pow_eight (r : ℕ) (hr : 1 ≤ r) :
    (2 : ℝ) ^ (2 * r - 1) * 8 = 4 * 4 ^ r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ, pow_mul, pow_succ]
  norm_num
  ring

theorem mixed_model_moment_bound {q : ℕ} (hq1 : 1 ≤ q) (H J pz nz pq nq : ℕ)
    (hpz : pz + nz ≤ H) (hpq : pq + nq ≤ J) (Cz Cq C' L : ℝ)
    (hMz : ∀ r : ℕ, 1 ≤ r → goldenGraph.pathExpect (goldenStartLaw pz) nz
      (fun ps => |markovCentredSum goldenReward mixedMuZ ps| ^ (2 * r)) ≤
        4 * (Cz * nz) ^ r * r.factorial)
    (hMq : ∀ r : ℕ, 1 ≤ r → (ordGraph q hq1).pathExpect (fun _ => 1) nq
      (fun ps => |markovCentredSum ordReward (mixedMuQ q) ps| ^ (2 * r)) ≤
        4 * (Cq * nq) ^ r * r.factorial)
    (hz0 : 0 ≤ Cz * nz) (hz' : Cz * nz ≤ C' * L) (hq0 : 0 ≤ Cq * nq) (hq' : Cq * nq ≤ C' * L)
    (a₁ a₂ : ℝ) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    mixedModelMean q H J (fun δ d =>
        |a₁ * mixedZeckWin pz nz δ + a₂ * mixedOrdWin q pq nq d| ^ (2 * r)) ≤
      4 * (4 * (C' * L)) ^ r * r.factorial := by
  have hpt : ∀ δ d : ℕ → ℕ, |a₁ * mixedZeckWin pz nz δ + a₂ * mixedOrdWin q pq nq d| ^ (2 * r) ≤
      2 ^ (2 * r - 1) * ((fun x => |x| ^ (2 * r)) (mixedZeckWin pz nz δ) +
        (fun x => |x| ^ (2 * r)) (mixedOrdWin q pq nq d)) := by
    intro δ d
    have h1 : |a₁ * mixedZeckWin pz nz δ + a₂ * mixedOrdWin q pq nq d| ≤
        |mixedZeckWin pz nz δ| + |mixedOrdWin q pq nq d| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha₁)
        (mul_le_of_le_one_left (abs_nonneg _) ha₂)
    calc _ ≤ (|mixedZeckWin pz nz δ| + |mixedOrdWin q pq nq d|) ^ (2 * r) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
      _ ≤ _ := add_pow_le (abs_nonneg _) (abs_nonneg _) _
  refine (mixedModelMean_mono' q _ _ hpt).trans ?_
  rw [mixedModelMean_cmul', mixedModelMean_add',
    mixed_model_zeck_moment hq1 _ _ pz nz hpz (fun x => |x| ^ (2 * r)),
    mixed_model_ord_moment hq1 _ _ pq nq hpq (fun x => |x| ^ (2 * r))]
  have hf : (0 : ℝ) ≤ r.factorial := by positivity
  have hpz' : (Cz * nz) ^ r ≤ (C' * L) ^ r := pow_le_pow_left₀ hz0 hz' r
  have hpq' : (Cq * nq) ^ r ≤ (C' * L) ^ r := pow_le_pow_left₀ hq0 hq' r
  have h2 : (0 : ℝ) ≤ 2 ^ (2 * r - 1) := by positivity
  calc 2 ^ (2 * r - 1) * (goldenGraph.pathExpect (goldenStartLaw pz) nz
        (fun ps => |markovCentredSum goldenReward mixedMuZ ps| ^ (2 * r)) +
        (ordGraph q hq1).pathExpect (fun _ => 1) nq
        (fun ps => |markovCentredSum ordReward (mixedMuQ q) ps| ^ (2 * r)))
      ≤ 2 ^ (2 * r - 1) * (4 * (Cz * nz) ^ r * r.factorial + 4 * (Cq * nq) ^ r * r.factorial) :=
        mul_le_mul_of_nonneg_left (add_le_add (hMz r hr) (hMq r hr)) h2
    _ ≤ 2 ^ (2 * r - 1) * (8 * (C' * L) ^ r * r.factorial) := by
        apply mul_le_mul_of_nonneg_left _ h2
        have e1 := mul_le_mul_of_nonneg_right hpz' hf
        have e2 := mul_le_mul_of_nonneg_right hpq' hf
        linarith
    _ = (2 ^ (2 * r - 1) * 8) * ((C' * L) ^ r * r.factorial) := by ring
    _ = 4 * (4 * (C' * L)) ^ r * r.factorial := by
        rw [mixed_two_pow_eight r hr, mul_pow]; ring

theorem mixed_model_char_bound {q : ℕ} (hq1 : 1 ≤ q) (H J pz nz pq nq : ℕ)
    (hpz : pz + nz ≤ H) (hpq : pq + nq ≤ J) (θ α Ez Eq : ℝ)
    (hEz : ‖goldenGraph.pathExpectC (goldenStartLaw pz) nz (fun ps => Complex.exp
        ((((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum goldenReward mixedMuZ ps : ℂ))) -
        ((Real.exp (-((nz : ℝ) * mixedVarZ * (2 * Real.pi * θ) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ Ez)
    (hEq : ‖(ordGraph q hq1).pathExpectC (fun _ => 1) nq (fun ps => Complex.exp
        ((((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum ordReward (mixedMuQ q) ps : ℂ))) -
        ((Real.exp (-((nq : ℝ) * mixedVarQ q * (2 * Real.pi * α) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ Eq)
    (hvq : 0 ≤ mixedVarQ q) :
    ‖mixedModelMeanC q H J (fun δ d =>
        eR (θ * mixedZeckWin pz nz δ + α * mixedOrdWin q pq nq d)) -
      ((Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * nz * θ ^ 2 + mixedVarQ q * nq * α ^ 2))) :
        ℝ) : ℂ)‖ ≤ Ez + Eq := by
  rw [mixed_model_char hq1 H J pz nz pq nq hpz hpq θ α]
  set Az := goldenGraph.pathExpectC (goldenStartLaw pz) nz (fun ps => Complex.exp
        ((((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum goldenReward mixedMuZ ps : ℂ)))
  set Aq := (ordGraph q hq1).pathExpectC (fun _ => 1) nq (fun ps => Complex.exp
        ((((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) *
          (markovCentredSum ordReward (mixedMuQ q) ps : ℂ)))
  set Gz : ℂ := ((Real.exp (-((nz : ℝ) * mixedVarZ * (2 * Real.pi * θ) ^ 2 / 2)) : ℝ) : ℂ)
  set Gq : ℂ := ((Real.exp (-((nq : ℝ) * mixedVarQ q * (2 * Real.pi * α) ^ 2 / 2)) : ℝ) : ℂ)
  have hG : ((Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * nz * θ ^ 2 + mixedVarQ q * nq * α ^ 2))) :
      ℝ) : ℂ) = Gz * Gq := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hAq : ‖Aq‖ ≤ 1 := mixed_ord_charNorm hq1 J pq nq hpq α
  have hGz : ‖Gz‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (nz : ℝ) * mixedVarZ * (2 * Real.pi * θ) ^ 2 / 2 := by
        have := mixedVarZ_pos; positivity
      linarith)
  rw [hG, show Az * Aq - Gz * Gq = (Az - Gz) * Aq + Gz * (Aq - Gq) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖Az - Gz‖ * ‖Aq‖ ≤ Ez * 1 :=
    mul_le_mul hEz hAq (norm_nonneg _) ((norm_nonneg _).trans hEz)
  have h2 : ‖Gz‖ * ‖Aq - Gq‖ ≤ 1 * Eq :=
    mul_le_mul hGz hEq (norm_nonneg _) zero_le_one
  linarith

theorem mixed_gauss_length_change (vz vq nz nq Lz Lq θ α : ℝ) (hvz : 0 ≤ vz) (hvq : 0 ≤ vq)
    (hnz : 0 ≤ nz) (hnq : 0 ≤ nq) (hLz : 0 ≤ Lz) (hLq : 0 ≤ Lq) :
    |Real.exp (-(2 * Real.pi ^ 2 * (vz * nz * θ ^ 2 + vq * nq * α ^ 2))) -
      Real.exp (-(2 * Real.pi ^ 2 * (vz * Lz * θ ^ 2 + vq * Lq * α ^ 2)))| ≤
      2 * Real.pi ^ 2 * (vz * θ ^ 2 * |nz - Lz| + vq * α ^ 2 * |nq - Lq|) := by
  refine (mixed_exp_sub_exp_le (by positivity) (by positivity)).trans ?_
  rw [show 2 * Real.pi ^ 2 * (vz * nz * θ ^ 2 + vq * nq * α ^ 2) -
      2 * Real.pi ^ 2 * (vz * Lz * θ ^ 2 + vq * Lq * α ^ 2) =
      2 * Real.pi ^ 2 * (vz * θ ^ 2 * (nz - Lz) + vq * α ^ 2 * (nq - Lq)) by ring,
    abs_mul, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  have e1 : |vz * θ ^ 2 * (nz - Lz)| = vz * θ ^ 2 * |nz - Lz| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ vz * θ ^ 2)]
  have e2 : |vq * α ^ 2 * (nq - Lq)| = vq * α ^ 2 * |nq - Lq| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ vq * α ^ 2)]
  rw [e1, e2]

theorem mixed_cube_bound {n K c L Cs u t : ℝ} (hn : 0 ≤ n) (hnL : n ≤ 2 * L / c) (hK : 0 ≤ K)
    (hc : 0 < c) (hL : 0 < L) (hlog : 0 ≤ Real.log L) (hu : 0 ≤ u)
    (huM : u ≤ Cs * Real.sqrt (Real.log L / L)) (ht : |t| ≤ 2 * Real.pi * u) :
    n * K * |t| ^ 3 ≤
      8 * Real.pi ^ 2 * Cs ^ 2 * K / c * (2 * Real.pi) * u * Real.log L := by
  have hπ := Real.pi_pos
  have hCs : 0 ≤ Cs * Real.sqrt (Real.log L / L) := hu.trans huM
  have ht2 : |t| ^ 2 ≤ 4 * Real.pi ^ 2 * Cs ^ 2 * (Real.log L / L) := by
    calc |t| ^ 2 ≤ (2 * Real.pi * (Cs * Real.sqrt (Real.log L / L))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (ht.trans (by gcongr)) 2
      _ = 4 * Real.pi ^ 2 * (Cs * Real.sqrt (Real.log L / L)) ^ 2 := by ring
      _ = 4 * Real.pi ^ 2 * Cs ^ 2 * (Real.log L / L) := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hlog hL.le)]; ring
  calc n * K * |t| ^ 3 = n * K * |t| ^ 2 * |t| := by ring
    _ ≤ (2 * L / c) * K * (4 * Real.pi ^ 2 * Cs ^ 2 * (Real.log L / L)) * (2 * Real.pi * u) := by
        have h0 : 0 ≤ |t| ^ 2 := by positivity
        gcongr
    _ = 8 * Real.pi ^ 2 * Cs ^ 2 * K / c * (2 * Real.pi) * u * Real.log L := by
        field_simp
        ring

set_option maxHeartbeats 1000000 in
/-- Paper: Section `cllt:mixed-inversion`, the bounds for the comparison model, from
Lemma `a:markov-moments` applied to the golden circle chain and to the ordinary digits. -/
theorem mixedModel_holds : MixedModelStatement := by
  intro q hq η hη hη4 Cstar hCstar
  have hq1 : 1 ≤ q := by omega
  obtain ⟨Cz, ρz, δz, Kz, hCz, hρz0, hρz1, hδz, hKz, Fz, hFz, hνz⟩ :=
    ((markovMoments_of_nonempty Bool (Fin 3) goldenGraph goldenGraph_primitive goldenReward).2
      _ _ _ _
      goldenGraph_poisson).1
  obtain ⟨Cq, ρq, δq, Kq, hCq, hρq0, hρq1, hδq, hKq, Fq, hFq, hνq⟩ :=
    ((markovMoments_of_nonempty Unit (Fin q) (ordGraph q hq1) (ordGraph_primitive hq1)
      ordReward).2 _ _ _ _
      (ordGraph_poisson hq1)).1
  have hcz0 : 0 < Real.log mixedPhi := mixed_log_phi_pos
  have hcq0 : 0 < Real.log (q : ℝ) := mixed_log_q_pos hq
  have hvz := mixedVarZ_pos
  have hvq := mixedVarQ_pos hq
  have hπ := Real.pi_pos
  obtain ⟨cz, hcz⟩ : ∃ c, c = Real.log mixedPhi := ⟨_, rfl⟩
  obtain ⟨cq, hcq⟩ : ∃ c, c = Real.log (q : ℝ) := ⟨_, rfl⟩
  rw [← hcz] at hcz0
  rw [← hcq] at hcq0
  obtain ⟨Kz', hKz'⟩ : ∃ k, k = 8 * Real.pi ^ 2 * Cstar ^ 2 * Kz / cz * (2 * Real.pi) :=
    ⟨_, rfl⟩
  obtain ⟨Kq', hKq'⟩ : ∃ k, k = 8 * Real.pi ^ 2 * Cstar ^ 2 * Kq / cq * (2 * Real.pi) :=
    ⟨_, rfl⟩
  have hKz'0 : 0 ≤ Kz' := by rw [hKz']; positivity
  have hKq'0 : 0 ≤ Kq' := by rw [hKq']; positivity
  obtain ⟨C', hC'⟩ : ∃ c, c = max (Cz * (2 / cz)) (Cq * (2 / cq)) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; exact le_trans (by positivity) (le_max_left _ _)
  obtain ⟨B, hB⟩ : ∃ b, b = (8 * Real.pi * Kz + 2 * Kz') + (8 * Real.pi * Kq + 2 * Kq') +
      2 * Real.pi ^ 2 * (mixedVarZ * (2 / cz + 1) + mixedVarQ q * (2 / cq + 1)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min (min δz δq) 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min (lt_min hδz hδq) one_pos
  have hmz : m ≤ δz := by rw [hm]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hmq : m ≤ δq := by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : m ≤ 1 := by rw [hm]; exact min_le_right _ _
  have hw_tend : Tendsto (fun L : ℝ => mixedW η L) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hwL_tend : Tendsto (fun L : ℝ => L ^ (η / 3 - 1)) atTop (nhds 0) := by
    have := tendsto_rpow_neg_atTop (show 0 < 1 - η / 3 by linarith)
    convert this using 2; ring
  have h6 : ∀ᶠ L : ℝ in atTop, 2 * Real.pi * Cstar * Real.sqrt (Real.log L / L) ≤ m := by
    have := mixed_tendsto_sqrt_log_div.const_mul (2 * Real.pi * Cstar)
    rw [mul_zero] at this
    filter_upwards [this.eventually (Iic_mem_nhds hm0)] with L hL using hL
  have h7 : ∀ᶠ L : ℝ in atTop,
      (Kz' + Kq') * Cstar * (Real.sqrt (Real.log L / L) * Real.log L) ≤ 1 := by
    have := mixed_tendsto_sqrt_log_div_mul_log.const_mul ((Kz' + Kq') * Cstar)
    rw [mul_zero] at this
    filter_upwards [this.eventually (Iic_mem_nhds one_pos)] with L hL using hL
  have hev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 2 * cz + 1 ≤ mixedW η L ∧ L ^ (η / 3 - 1) ≤ 1 / 4 ∧
      4 * (cz + cq) ≤ L ∧ Real.log L ≤ mixedW η L ∧
      2 * Real.pi * Cstar * Real.sqrt (Real.log L / L) ≤ m ∧
      (Kz' + Kq') * Cstar * (Real.sqrt (Real.log L / L) * Real.log L) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, hw_tend.eventually (eventually_ge_atTop (2 * cz + 1)),
      hwL_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop (4 * (cz + cq)), mixed_eventually_logpow_le 1 (η / 3) (by linarith),
      h6, h7] with L e1 e2 e3 e4 e5 e6 e7
    refine ⟨e1, e2, e3, e4, ?_, e6, e7⟩
    rw [Real.rpow_one] at e5; exact e5
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev
  refine ⟨max (4 * C') B, L₀, fun L hL => ?_⟩
  obtain ⟨hL1, hw2, hwL4, hLc, hlogw, hum, hsmall⟩ := hL₀ L hL
  have hLpos : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hw1 : 1 ≤ mixedW η L := by linarith
  have hw0 : 0 ≤ mixedW η L := by linarith
  have hw4 : 4 * mixedW η L ≤ L := by
    have : mixedW η L = L ^ (η / 3 - 1) * L := by
      rw [Real.rpow_sub_one hLpos.ne', div_mul_cancel₀ _ hLpos.ne']; rfl
    rw [this]; nlinarith
  have hLz : 2 * mixedW η L + cz ≤ L := by linarith
  have hLq : 2 * mixedW η L + cq ≤ L := by linarith
  have hwL : mixedW η L ≤ L := by linarith
  have hloz : 3 ≤ mixedWinLo cz (mixedW η L) := by
    have : ((2 : ℕ) : ℝ) < mixedW η L / cz := by
      rw [lt_div_iff₀ hcz0]; push_cast; linarith
    exact Nat.lt_ceil.mpr this
  have hloq : 1 ≤ mixedWinLo cq (mixedW η L) :=
    Nat.ceil_pos.mpr (div_pos (by linarith) hcq0)
  have hwinz := mixed_window_le hcz0 hw0 hLz
  have hwinq := mixed_window_le hcq0 hw0 hLq
  have hcntz := mixed_window_count hcz0 hw0 hLz
  have hcntq := mixed_window_count hcq0 hw0 hLq
  have hpz : mixedWinLo cz (mixedW η L) - 3 + mixedWinN cz (mixedW η L) L ≤
      zeckModelLength L := by
    rw [zeckModelLength, ← hcz]
    unfold mixedWinN
    omega
  have hpq : mixedWinLo cq (mixedW η L) - 1 + mixedWinN cq (mixedW η L) L ≤
      ordModelLength q L := by
    rw [ordModelLength, ← hcq]
    unfold mixedWinN
    omega
  have hZ : ∀ (a₁ a₂ : ℝ) (δ d : ℕ → ℕ), mixedZ q η L a₁ a₂ δ d =
      a₁ * mixedZeckWin (mixedWinLo cz (mixedW η L) - 3) (mixedWinN cz (mixedW η L) L) δ +
        a₂ * mixedOrdWin q (mixedWinLo cq (mixedW η L) - 1) (mixedWinN cq (mixedW η L) L) d := by
    intro a₁ a₂ δ d
    unfold mixedZ
    subst hcz hcq
    rw [mixed_zeckRetained_window hw0 hwL hloz δ, mixed_ordRetained_window hq hw0 hwL hloq d]
    rfl
  generalize mixedWinLo cz (mixedW η L) - 3 = pz at hpz hZ
  generalize mixedWinLo cq (mixedW η L) - 1 = pq at hpq hZ
  generalize hnz : mixedWinN cz (mixedW η L) L = nz at hpz hZ hcntz
  generalize hnq : mixedWinN cq (mixedW η L) L = nq at hpq hZ hcntq
  have hL2z : L / cz + 1 ≤ 2 * L / cz := by
    rw [show 2 * L / cz = L / cz + L / cz by ring]
    have : 1 ≤ L / cz := by rw [le_div_iff₀ hcz0]; linarith
    linarith
  have hL2q : L / cq + 1 ≤ 2 * L / cq := by
    rw [show 2 * L / cq = L / cq + L / cq by ring]
    have : 1 ≤ L / cq := by rw [le_div_iff₀ hcq0]; linarith
    linarith
  have hnz_le : (nz : ℝ) ≤ 2 * L / cz := hcntz.2.trans hL2z
  have hnq_le : (nq : ℝ) ≤ 2 * L / cq := hcntq.2.trans hL2q
  have hnz1 : 1 ≤ nz := by
    have h := (abs_le.mp hcntz.1).1
    have h2 : 2 ≤ (L - 2 * mixedW η L) / cz := by rw [le_div_iff₀ hcz0]; linarith
    have : (L - 2 * mixedW η L) / cz = L / cz - 2 * mixedW η L / cz := by ring
    have : (1 : ℝ) ≤ nz := by linarith
    exact_mod_cast this
  have hnq1 : 1 ≤ nq := by
    have h := (abs_le.mp hcntq.1).1
    have h2 : 2 ≤ (L - 2 * mixedW η L) / cq := by rw [le_div_iff₀ hcq0]; linarith
    have : (L - 2 * mixedW η L) / cq = L / cq - 2 * mixedW η L / cq := by ring
    have : (1 : ℝ) ≤ nq := by linarith
    exact_mod_cast this
  obtain ⟨hmomz, cνz, hcνz, hcharz⟩ :=
    hνz (goldenStartLaw pz) (goldenStartLaw_nonneg pz) (goldenStartLaw_sum pz)
  obtain ⟨hmomq, cνq, hcνq, hcharq⟩ := hνq (fun _ => 1) (fun _ => zero_le_one) (by simp)
  refine ⟨fun a₁ a₂ ha₁ ha₂ r hr => ?_, fun θ α hθ hα => ?_⟩
  · -- the moment bound
    simp only [hZ]
    have hz' : Cz * nz ≤ C' * L := by
      calc Cz * nz ≤ Cz * (2 * L / cz) := mul_le_mul_of_nonneg_left hnz_le (by linarith)
        _ = Cz * (2 / cz) * L := by ring
        _ ≤ C' * L := mul_le_mul_of_nonneg_right (hC' ▸ le_max_left _ _) hLpos.le
    have hq' : Cq * nq ≤ C' * L := by
      calc Cq * nq ≤ Cq * (2 * L / cq) := mul_le_mul_of_nonneg_left hnq_le (by linarith)
        _ = Cq * (2 / cq) * L := by ring
        _ ≤ C' * L := mul_le_mul_of_nonneg_right (hC' ▸ le_max_right _ _) hLpos.le
    refine (mixed_model_moment_bound hq1 _ _ pz nz pq nq hpz hpq Cz Cq C' L
      (fun r hr => hmomz nz r hnz1 hr) (fun r hr => hmomq nq r hnq1 hr) (by positivity) hz'
      (by positivity) hq' a₁ a₂ ha₁ ha₂ r hr).trans ?_
    have hf : (0 : ℝ) ≤ r.factorial := by positivity
    have hmax : (4 * (C' * L)) ^ r ≤ (max (4 * C') B * L) ^ r :=
      pow_le_pow_left₀ (by positivity)
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le) r
    have h0 : 0 ≤ (max (4 * C') B * L) ^ r * r.factorial :=
      mul_nonneg (pow_nonneg (mul_nonneg ((by positivity : (0 : ℝ) ≤ 4 * C').trans
        (le_max_left _ _)) hLpos.le) _) hf
    calc 4 * (4 * (C' * L)) ^ r * r.factorial ≤ 4 * (max (4 * C') B * L) ^ r * r.factorial := by
          gcongr
      _ ≤ 8 * (max (4 * C') B * L) ^ r * r.factorial := by linarith
  · -- the characteristic function
    simp only [hZ]
    rw [← hcz, ← hcq]
    obtain ⟨u, hu⟩ : ∃ u, u = max |θ| |α| := ⟨_, rfl⟩
    rw [← hu]
    have hθu : |θ| ≤ u := by rw [hu]; exact le_max_left _ _
    have hαu : |α| ≤ u := by rw [hu]; exact le_max_right _ _
    have hu0 : 0 ≤ u := le_trans (abs_nonneg _) hθu
    have huM : u ≤ Cstar * Real.sqrt (Real.log L / L) := by rw [hu]; exact max_le hθ hα
    have hsq0 : 0 ≤ Cstar * Real.sqrt (Real.log L / L) := by positivity
    have hu1 : u ≤ 1 := by
      have : Cstar * Real.sqrt (Real.log L / L) ≤ 2 * Real.pi * Cstar * Real.sqrt (Real.log L / L) := by
        rw [mul_assoc (2 * Real.pi)]
        exact le_mul_of_one_le_left hsq0 (by linarith [Real.pi_gt_three])
      linarith
    have huw : u ≤ u * mixedW η L := le_mul_of_one_le_right hu0 hw1
    have htz : |2 * Real.pi * θ| ≤ 2 * Real.pi * u := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hθu (by positivity)
    have htq : |2 * Real.pi * α| ≤ 2 * Real.pi * u := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hαu (by positivity)
    have h2u : 2 * Real.pi * u ≤ m := by
      have : 2 * Real.pi * u ≤ 2 * Real.pi * (Cstar * Real.sqrt (Real.log L / L)) :=
        mul_le_mul_of_nonneg_left huM (by positivity)
      linarith [show 2 * Real.pi * (Cstar * Real.sqrt (Real.log L / L)) =
        2 * Real.pi * Cstar * Real.sqrt (Real.log L / L) by ring]
    have hcz3 := mixed_cube_bound (Nat.cast_nonneg nz) hnz_le hKz hcz0 hLpos hlog0 hu0 huM htz
    have hcq3 := mixed_cube_bound (Nat.cast_nonneg nq) hnq_le hKq hcq0 hLpos hlog0 hu0 huM htq
    rw [← hKz'] at hcz3
    rw [← hKq'] at hcq3
    have hKlog : (Kz' + Kq') * u * Real.log L ≤ 1 := by
      have : (Kz' + Kq') * u * Real.log L ≤
          (Kz' + Kq') * (Cstar * Real.sqrt (Real.log L / L)) * Real.log L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huM (by positivity)) hlog0
      linarith [show (Kz' + Kq') * (Cstar * Real.sqrt (Real.log L / L)) * Real.log L =
        (Kz' + Kq') * Cstar * (Real.sqrt (Real.log L / L) * Real.log L) by ring]
    have hKzl : Kz' * u * Real.log L ≤ 1 := by
      have : Kz' * u * Real.log L ≤ (Kz' + Kq') * u * Real.log L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu0) hlog0
      linarith
    have hKql : Kq' * u * Real.log L ≤ 1 := by
      have : Kq' * u * Real.log L ≤ (Kz' + Kq') * u * Real.log L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu0) hlog0
      linarith
    have hEz := mixed_pathExpectC_gauss goldenGraph goldenReward mixedMuZ mixedVarZ Kz ρz δz
      hvz.le hKz hρz0 hρz1 Fz hFz (goldenStartLaw pz) cνz hcνz hcharz nz (2 * Real.pi * θ)
      (htz.trans (h2u.trans hmz)) (hcz3.trans hKzl)
    have hEq := mixed_pathExpectC_gauss (ordGraph q hq1) ordReward (mixedMuQ q) (mixedVarQ q)
      Kq ρq δq hvq.le hKq hρq0 hρq1 Fq hFq (fun _ => 1) cνq hcνq hcharq nq (2 * Real.pi * α)
      (htq.trans (h2u.trans hmq)) (hcq3.trans hKql)
    have hchar := mixed_model_char_bound hq1 _ _ pz nz pq nq hpz hpq θ α _ _ hEz hEq hvq.le
    have hlen := mixed_gauss_length_change mixedVarZ (mixedVarQ q) nz nq (L / cz) (L / cq) θ α
      hvz.le hvq.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (div_nonneg hLpos.le hcz0.le)
      (div_nonneg hLpos.le hcq0.le)
    -- the error terms
    have hθ2 : θ ^ 2 ≤ u := by
      have h1 : θ ^ 2 ≤ u ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθu 2
      have h2 : u ^ 2 ≤ u := by
        rw [sq]; exact (mul_le_mul_of_nonneg_right hu1 hu0).trans (one_mul u).le
      exact h1.trans h2
    have hα2 : α ^ 2 ≤ u := by
      have h1 : α ^ 2 ≤ u ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hαu 2
      have h2 : u ^ 2 ≤ u := by
        rw [sq]; exact (mul_le_mul_of_nonneg_right hu1 hu0).trans (one_mul u).le
      exact h1.trans h2
    have hdz : |(nz : ℝ) - L / cz| ≤ (2 / cz + 1) * mixedW η L := by
      refine hcntz.1.trans ?_
      have : 2 * mixedW η L / cz = 2 / cz * mixedW η L := by ring
      rw [add_mul, one_mul, ← this]; linarith
    have hdq : |(nq : ℝ) - L / cq| ≤ (2 / cq + 1) * mixedW η L := by
      refine hcntq.1.trans ?_
      have : 2 * mixedW η L / cq = 2 / cq * mixedW η L := by ring
      rw [add_mul, one_mul, ← this]; linarith
    have g1 : mixedVarZ * θ ^ 2 * |(nz : ℝ) - L / cz| ≤
        mixedVarZ * (2 / cz + 1) * (u * mixedW η L) := by
      calc mixedVarZ * θ ^ 2 * |(nz : ℝ) - L / cz| ≤
            mixedVarZ * u * ((2 / cz + 1) * mixedW η L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hθ2 hvz.le) hdz (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have g2 : mixedVarQ q * α ^ 2 * |(nq : ℝ) - L / cq| ≤
        mixedVarQ q * (2 / cq + 1) * (u * mixedW η L) := by
      calc mixedVarQ q * α ^ 2 * |(nq : ℝ) - L / cq| ≤
            mixedVarQ q * u * ((2 / cq + 1) * mixedW η L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα2 hvq.le) hdq (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have e1 : 4 * Kz * |2 * Real.pi * θ| ≤ 8 * Real.pi * Kz * (u * mixedW η L) := by
      have h4 : (0 : ℝ) ≤ 4 * Kz := mul_nonneg (by norm_num) hKz
      have h5 : (0 : ℝ) ≤ 8 * Real.pi * Kz := mul_nonneg (mul_nonneg (by norm_num) hπ.le) hKz
      have h1 := mul_le_mul_of_nonneg_left htz h4
      have h2 := mul_le_mul_of_nonneg_left huw h5
      have h3 : 4 * Kz * (2 * Real.pi * u) = 8 * Real.pi * Kz * u := by ring
      linarith only [h1, h2, h3]
    have e2 : 4 * Kq * |2 * Real.pi * α| ≤ 8 * Real.pi * Kq * (u * mixedW η L) := by
      have h4 : (0 : ℝ) ≤ 4 * Kq := mul_nonneg (by norm_num) hKq
      have h5 : (0 : ℝ) ≤ 8 * Real.pi * Kq := mul_nonneg (mul_nonneg (by norm_num) hπ.le) hKq
      have h1 := mul_le_mul_of_nonneg_left htq h4
      have h2 := mul_le_mul_of_nonneg_left huw h5
      have h3 : 4 * Kq * (2 * Real.pi * u) = 8 * Real.pi * Kq * u := by ring
      linarith only [h1, h2, h3]
    have e3 : (nz : ℝ) * Kz * |2 * Real.pi * θ| ^ 3 ≤ Kz' * (u * mixedW η L) := by
      refine hcz3.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogw hu0) hKz'0
    have e4 : (nq : ℝ) * Kq * |2 * Real.pi * α| ^ 3 ≤ Kq' * (u * mixedW η L) := by
      refine hcq3.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogw hu0) hKq'0
    have hT : ‖mixedModelMeanC q (zeckModelLength L) (ordModelLength q L) (fun δ d =>
          eR (θ * mixedZeckWin pz nz δ + α * mixedOrdWin q pq nq d)) -
        ((Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * (L / cz) * θ ^ 2 +
          mixedVarQ q * (L / cq) * α ^ 2))) : ℝ) : ℂ)‖ ≤ B * (u * mixedW η L) := by
      rw [show mixedModelMeanC q (zeckModelLength L) (ordModelLength q L) (fun δ d =>
          eR (θ * mixedZeckWin pz nz δ + α * mixedOrdWin q pq nq d)) -
        ((Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * (L / cz) * θ ^ 2 +
          mixedVarQ q * (L / cq) * α ^ 2))) : ℝ) : ℂ) =
        (mixedModelMeanC q (zeckModelLength L) (ordModelLength q L) (fun δ d =>
          eR (θ * mixedZeckWin pz nz δ + α * mixedOrdWin q pq nq d)) -
        ((Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * nz * θ ^ 2 +
          mixedVarQ q * nq * α ^ 2))) : ℝ) : ℂ)) +
        ((Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * nz * θ ^ 2 +
          mixedVarQ q * nq * α ^ 2))) -
         Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * (L / cz) * θ ^ 2 +
          mixedVarQ q * (L / cq) * α ^ 2))) : ℝ) : ℂ) by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hπ2 : (0 : ℝ) ≤ 2 * Real.pi ^ 2 := by positivity
      have g3 := mul_le_mul_of_nonneg_left (add_le_add g1 g2) hπ2
      rw [hB]
      linarith only [hchar, hlen, g3, e1, e2, e3, e4]
    refine hT.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hu0) hw0

end GelfondSarnak.LocalLaws
