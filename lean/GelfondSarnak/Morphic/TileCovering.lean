import GelfondSarnak.Morphic.TileOscillation
import GelfondSarnak.Morphic.SegmentCount

/-!
# Covering the segments of typical points by complete tiles

Paper, proof of d:tile-frequencies: "Every segment of a point of `X_w` is a segment of some
`π₀σ₀^N(a_*)`. Cut the latter into the tiles `U_{m+d₀}(e)`; inside, refine to the `m`-tiles.
On the points that carry no slot of a strict predecessor of the dominant component, the
`m`-tiles meeting an active slot are active (`active_of_tile`)." This file proves the list
part: the decomposition of a segment (`covering_decomp`) and the resulting two-sided bound for
the number of `Q`-windows in the segment, in terms of the extreme active tile means, the
number of long windows free of active slots, and constants independent of the segment length
(`covering_upper`, `covering_lower`).
-/

set_option autoImplicit false

open Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-- The first `H` coordinates of a sequence, as a list. -/
def seg (x : ℕ → ℂ) (H : ℕ) : List ℂ := (List.range H).map x

@[simp] theorem seg_length (x : ℕ → ℂ) (H : ℕ) : (seg x H).length = H := by simp [seg]

theorem mem_seg {x : ℕ → ℂ} {H : ℕ} {v : ℂ} (hv : v ∈ seg x H) : ∃ i, x i = v := by
  simp only [seg, List.mem_map, List.mem_range] at hv
  obtain ⟨i, -, rfl⟩ := hv
  exact ⟨i, rfl⟩

theorem seg_getD {x : ℕ → ℂ} {H i : ℕ} (hi : i < H) : (seg x H).getD i 0 = x i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [seg]

/-- A list sum of a two-way split. -/
theorem sum_ite_add_sum_ite {α : Type*} (M : List α) (p : α → Prop) [DecidablePred p]
    (f : α → ℕ) :
    (M.map fun c => if p c then f c else 0).sum + (M.map fun c => if p c then 0 else f c).sum =
      (M.map f).sum := by
  induction M with
  | nil => simp
  | cons c M ih =>
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> omega

theorem sum_ite_add_const {α : Type*} (M : List α) (p : α → Prop) [DecidablePred p]
    (f g : α → ℕ) (k : ℕ) :
    (M.map fun c => if p c then f c + k else g c).sum =
      (M.map fun c => if p c then f c else 0).sum + k * M.countP (fun c => decide (p c)) +
        (M.map fun c => if p c then 0 else g c).sum := by
  induction M with
  | nil => simp
  | cons c M ih =>
    by_cases h : p c
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_true, ite_true, ih]
      ring
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_false,
        Bool.false_eq_true, ite_false, ih]
      ring

theorem countP_mul_le_sum {α : Type*} (M : List α) (p : α → Prop) [DecidablePred p]
    (f : α → ℕ) (b : ℕ) (hb : ∀ c ∈ M, p c → b ≤ f c) :
    M.countP (fun c => decide (p c)) * b ≤ (M.map fun c => if p c then f c else 0).sum := by
  induction M with
  | nil => simp
  | cons c M ih =>
    have ih' := ih fun d hd => hb d (List.mem_cons_of_mem c hd)
    by_cases h : p c
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_true, ite_true]
      have := hb c List.mem_cons_self h
      nlinarith
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_false,
        Bool.false_eq_true, ite_false, add_zero, zero_add]
      exact ih'

namespace MorphicPresentation

variable (D : MorphicPresentation)

theorem outWord_eq_tile (N : ℕ) : D.outWord N = D.tile N D.start := rfl

/-- Every segment of a point of the orbit closure is a segment of an arbitrarily long output
prefix. -/
theorem exists_segment_infix (y : ℕ → ℂ) (hy : y ∈ D.orbitClosure) (H N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ ∃ n, ((D.outWord N).drop n).take H = seg y H := by
  classical
  set A := D.outputAlphabet
  let U : ℕ → Set ℂ := fun i => ((A.erase (y i) : Finset ℂ) : Set ℂ)ᶜ
  have hUo : ∀ i, IsOpen (U i) := fun i => (Finset.finite_toSet _).isClosed.isOpen_compl
  let V : Set (ℕ → ℂ) := ⋂ i ∈ Finset.range H, (fun z : ℕ → ℂ => z i) ⁻¹' U i
  have hVo : IsOpen V := isOpen_biInter_finset fun i _ => (hUo i).preimage (continuous_apply i)
  have hyV : y ∈ V := by
    simp only [V, Set.mem_iInter, Set.mem_preimage]
    intro i _
    simp [U]
  obtain ⟨z, hzV, ⟨m, rfl⟩⟩ := mem_closure_iff.mp hy V hVo hyV
  have heq : ∀ i < H, D.word (i + m) = y i := by
    intro i hi
    have h1 : (seqShift^[m] D.word) i ∈ U i := by
      simp only [V, Set.mem_iInter, Set.mem_preimage] at hzV
      exact hzV i (Finset.mem_range.mpr hi)
    rw [seqShift_iterate] at h1
    have h2 := D.word_mem_outputAlphabet (i + m)
    by_contra hne
    exact h1 (by simp [U, Finset.mem_erase, hne, h2, A])
  obtain ⟨k, hk⟩ := D.exists_outWord_length_gt (m + H)
  refine ⟨max k N₀, le_max_right _ _, m, ?_⟩
  have hlen : m + H < (D.outWord (max k N₀)).length :=
    lt_of_lt_of_le hk (D.outWord_prefix (le_max_left _ _)).length_le
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, seg_length]
    omega
  · intro i h1 h2
    rw [seg_length] at h2
    rw [List.getElem_take, List.getElem_drop]
    have hw := D.word_eq_getD (n := m + i) (k := max k N₀) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)] at hw
    rw [← hw, add_comm m i, heq i h2]
    simp [seg]

/-- Paper, proof of d:dominant-component: a letter whose `d₀`-tile shows a slot of `a₀`
without slots of strict predecessors of `a₀` forces `a₀` to recur. -/
theorem self_reaches_of_tile (hD : D.Decorated) (a₀ : D.Letter) {e : D.Letter}
    (hc : a₀ ∈ D.letterIter (Fintype.card D.Letter) e)
    (hno : ∀ v ∈ D.tile (Fintype.card D.Letter) e, v ∉ D.predSyms a₀) : D.Reaches a₀ a₀ := by
  obtain ⟨hne, hocc, hslot⟩ := hD
  by_contra hnot
  set d₀ := Fintype.card D.Letter with hd₀
  obtain ⟨f, hf0, hfk, hf⟩ := D.exists_path d₀ e a₀ hc
  have hreach : ∀ i ≤ d₀, f i = a₀ ∨ D.Reaches (f i) a₀ := by
    intro i hi
    rcases Nat.lt_or_ge i d₀ with h | h
    · right
      have := D.path_reaches hf h le_rfl
      rwa [hfk] at this
    · left
      rw [show i = d₀ by omega, hfk]
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (d₀ + 1) => f i) (by simp [hd₀])
  have hrec : ∃ i ≤ d₀, D.Reaches (f i) (f i) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · refine ⟨x, by omega, ?_⟩
      have := D.path_reaches hf h (by omega)
      rwa [← hfxy] at this
    · refine ⟨y, by omega, ?_⟩
      have := D.path_reaches hf h (by omega)
      rwa [hfxy] at this
  obtain ⟨i, hi, hii⟩ := hrec
  have hpred : D.StrictPred (f i) a₀ := by
    rcases hreach i hi with h | h
    · exact absurd (h ▸ hii) hnot
    · exact ⟨h, fun h' => hnot (D.reaches_trans h' h)⟩
  have hself : f i ∈ D.subst (f i) := (D.reaches_iff_mem_subst hocc).mp hii
  have hmem : f i ∈ D.letterIter (0 + d₀) e := by
    have h1 : f i ∈ D.letterIter i e := by
      have := D.path_mem_letterIter hf hi
      rwa [hf0] at this
    have h2 := D.mem_letterIter_self_of_mem_subst hself (0 + d₀ - i)
    rw [show 0 + d₀ = (0 + d₀ - i) + i by omega, letterIter_add, List.mem_flatMap]
    exact ⟨f i, h1, h2⟩
  rw [zero_add] at hmem
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (hne.2 (f i))
  exact hno u (D.mem_tile_of_mem_letterIter hmem hu)
    ((D.mem_predSyms).mpr ⟨f i, hpred, hu⟩)

/-- A bound for the tiles of level `m + d₀`. -/
def coverBound (m : ℕ) : ℕ := ∑ e, (D.tile (m + Fintype.card D.Letter) e).length

/-- Paper, proof of d:tile-frequencies: the segment of a point free of predecessor slots
consists of complete `m`-tiles, up to two ends of bounded length, and among these tiles only
the active ones carry active slots. -/
theorem covering_decomp (hD : D.Decorated) (a₀ : D.Letter) (y : ℕ → ℂ)
    (hy : y ∈ D.orbitClosure) (hG : ∀ i, y i ∉ D.predSyms a₀) (m H : ℕ) :
    ∃ (suf : List ℂ) (M : List D.Letter) (pre : List ℂ),
      seg y H = suf ++ M.flatMap (D.tile m) ++ pre ∧ suf.length ≤ D.coverBound m ∧
        pre.length ≤ D.coverBound m ∧
        (∀ c ∈ M, ∀ v ∈ D.tile m c, v ∈ D.activeSyms a₀ → D.Active a₀ c) ∧
        (∀ c ∈ M, ∃ e, c ∈ D.letterIter (Fintype.card D.Letter) e ∧
          ∀ v ∈ D.tile (m + Fintype.card D.Letter) e, v ∉ D.predSyms a₀) := by
  set d₀ := Fintype.card D.Letter with hd₀
  obtain ⟨N, hN, n, hseg⟩ := D.exists_segment_infix y hy H (m + d₀)
  have hB : ∀ e, (D.tile (m + d₀) e).length ≤ D.coverBound m := fun e =>
    Finset.single_le_sum (f := fun e => (D.tile (m + d₀) e).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  have hW : D.outWord N =
      (D.letterIter (N - (m + d₀)) D.start).flatMap fun e => D.tile (m + d₀) e := by
    rw [outWord_eq_tile, ← D.tile_add]
    congr 1
    omega
  obtain ⟨suf, mid, pre, hdec, hsuf, hpre⟩ := drop_take_flatMap_eq (fun e => D.tile (m + d₀) e)
    _ hB (D.letterIter (N - (m + d₀)) D.start) n H
  rw [← hW, hseg] at hdec
  have hmid : mid.flatMap (fun e => D.tile (m + d₀) e) =
      (mid.flatMap (D.letterIter d₀)).flatMap (D.tile m) := by
    rw [List.flatMap_assoc]
    congr 1
    funext e
    exact D.tile_add m d₀ e
  have hsub : ∀ e ∈ mid, ∀ v ∈ D.tile (m + d₀) e, v ∉ D.predSyms a₀ := by
    intro e he v hv
    have hv' : v ∈ seg y H := by
      rw [hdec]
      simp only [List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨e, he, hv⟩)
    obtain ⟨i, rfl⟩ := mem_seg hv'
    exact hG i
  refine ⟨suf, mid.flatMap (D.letterIter d₀), pre, ?_, hsuf, hpre, ?_, ?_⟩
  · rw [hdec, hmid]
  · intro c hc v hv hva
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
    exact D.active_of_tile hD a₀ hce (hsub e he) hv hva
  · intro c hc
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
    exact ⟨e, hce, hsub e he⟩

open Classical in
/-- The list facts behind the covering bounds: for a concatenation of `m`-tiles with two
short ends, in which only active tiles carry active slots. -/
theorem covering_facts (hD : D.Decorated) {a₀ : D.Letter} (K : ℕ) (hK : 1 ≤ K)
    (Q : (Fin K → ℂ) → Prop) (m l B : ℕ) (suf : List ℂ) (M : List D.Letter) (pre : List ℂ)
    (hsuf : suf.length ≤ B) (hpre : pre.length ≤ B)
    (hM : ∀ c ∈ M, ∀ v ∈ D.tile m c, v ∈ D.activeSyms a₀ → D.Active a₀ c) :
    let s := suf ++ M.flatMap (D.tile m) ++ pre
    let SA := (M.map fun c => if D.Active a₀ c then windowCount K Q (D.tile m c) else 0).sum
    let AL := (M.map fun c => if D.Active a₀ c then (D.tile m c).length else 0).sum
    let NL := (M.map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum
    let nA := M.countP fun c => decide (D.Active a₀ c)
    windowCount K Q s ≤ 2 * B + 2 * (K - 1) + SA + (K - 1) * nA + NL ∧
      SA ≤ windowCount K Q s ∧
      NL ≤ windowCount (2 * l + 1) (fun v => ∀ i, v i ∉ D.activeSyms a₀) s + 2 * l * nA + 2 * l ∧
      AL + NL ≤ s.length ∧ s.length ≤ AL + NL + 2 * B := by
  intro s SA AL NL nA
  have hlenM : (M.flatMap (D.tile m)).length = AL + NL := by
    rw [List.length_flatMap]
    exact (sum_ite_add_sum_ite M (D.Active a₀) fun c => (D.tile m c).length).symm
  have hslen : s.length = suf.length + (AL + NL) + pre.length := by
    simp only [s, List.length_append, hlenM]
  refine ⟨?_, ?_, ?_, by omega, by omega⟩
  · have h1 := windowCount_append_le K Q (suf ++ M.flatMap (D.tile m)) pre
    have h2 := windowCount_append_le K Q suf (M.flatMap (D.tile m))
    have h3 := windowCount_le_length K hK Q suf
    have h4 := windowCount_le_length K hK Q pre
    have h5 := windowCount_flatMap_le K hK Q (D.tile m) (D.Active a₀) M
    rw [sum_ite_add_const] at h5
    simp only [s, SA, NL, nA]
    omega
  · have h1 := windowCount_flatMap_ge' K hK Q (D.tile m) (D.Active a₀) M
    have h2 := windowCount_le_append_left K hK Q suf (M.flatMap (D.tile m))
    have h3 := windowCount_le_append_right K hK Q (suf ++ M.flatMap (D.tile m)) pre
    simp only [s, SA]
    omega
  · have hS : ∀ c ∈ M, ¬ D.Active a₀ c → ∀ v ∈ D.tile m c, v ∉ D.activeSyms a₀ :=
      fun c hc hna v hv hva => hna (hM c hc v hv hva)
    have h1 := nonActive_length_le_windowCount (D.activeSyms a₀) l (D.Active a₀) (D.tile m) M hS
    have h2 := windowCount_le_append_left (2 * l + 1) (by omega)
      (fun v => ∀ i, v i ∉ D.activeSyms a₀) suf (M.flatMap (D.tile m))
    have h3 := windowCount_le_append_right (2 * l + 1) (by omega)
      (fun v => ∀ i, v i ∉ D.activeSyms a₀) (suf ++ M.flatMap (D.tile m)) pre
    simp only [s, NL, nA]
    omega

open Classical in
/-- Paper, proof of d:tile-frequencies, the covering bound from above: the `Q`-windows of a
segment built from complete `m`-tiles are at most the largest active mean times the length,
plus the windows free of active slots, plus `O(length / L_min)` and a constant. -/
theorem covering_upper (hD : D.Decorated) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (m l B : ℕ) (Lmin : ℝ) (hLmin : 0 < Lmin)
    (hLc : ∀ c, D.Active a₀ c → Lmin ≤ (D.tile m c).length)
    (suf : List ℂ) (M : List D.Letter) (pre : List ℂ) (hsuf : suf.length ≤ B)
    (hpre : pre.length ≤ B) (hM : ∀ c ∈ M, ∀ v ∈ D.tile m c, v ∈ D.activeSyms a₀ → D.Active a₀ c) :
    (windowCount K Q (suf ++ M.flatMap (D.tile m) ++ pre) : ℝ) ≤
      (D.meanMax a₀ ha₀ K Q m + (K + 2 * l) / Lmin) *
          (suf ++ M.flatMap (D.tile m) ++ pre).length +
        windowCount (2 * l + 1) (fun v => ∀ i, v i ∉ D.activeSyms a₀)
          (suf ++ M.flatMap (D.tile m) ++ pre) + (2 * l + 2 * K + 2 * B) := by
  obtain ⟨h1, -, h3, h4, -⟩ := D.covering_facts hD K hK Q m l B suf M pre hsuf hpre hM
  set s := suf ++ M.flatMap (D.tile m) ++ pre with hs
  set SA := (M.map fun c => if D.Active a₀ c then windowCount K Q (D.tile m c) else 0).sum
  set AL := (M.map fun c => if D.Active a₀ c then (D.tile m c).length else 0).sum with hAL
  set NL := (M.map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum
  set nA := M.countP fun c => decide (D.Active a₀ c) with hnA
  set W := windowCount (2 * l + 1) (fun v => ∀ i, v i ∉ D.activeSyms a₀) s
  set qM := D.meanMax a₀ ha₀ K Q m
  have hne := hD.1
  have hqM0 : 0 ≤ qM := (D.tileMean_nonneg K Q m a₀).trans (D.tileMean_le_meanMax ha₀ K Q m ha₀)
  -- the active windows against the largest mean
  have hSA : (SA : ℝ) ≤ qM * AL := by
    simp only [SA, AL, Nat.cast_list_sum, List.map_map]
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun c _ => ?_
    simp only [Function.comp_apply]
    split_ifs with hc
    · rw [D.windowCount_eq_mul_tileMean hne]
      have := D.tileMean_le_meanMax ha₀ K Q m hc
      have hL : (0 : ℝ) ≤ (D.tile m c).length := Nat.cast_nonneg _
      push_cast
      nlinarith
    · simp
  -- the number of active tiles against the length
  have hnA : (nA : ℝ) * Lmin ≤ AL := by
    have hbound : ∀ c ∈ M, D.Active a₀ c → (nA : ℝ) * 0 ≤ 0 := fun _ _ _ => by simp
    clear hbound
    have key : ∀ (M' : List D.Letter), ((M'.countP fun c => decide (D.Active a₀ c) : ℕ) : ℝ) *
        Lmin ≤ ((M'.map fun c => if D.Active a₀ c then (D.tile m c).length else 0).sum : ℕ) := by
      intro M'
      induction M' with
      | nil => simp
      | cons c M' ih =>
        by_cases h : D.Active a₀ c
        · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_true, ite_true]
          push_cast
          have := hLc c h
          push_cast at ih
          linarith
        · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_false,
            Bool.false_eq_true, ite_false, add_zero, zero_add]
          exact ih
    exact key M
  have hlen : (AL : ℝ) + NL ≤ s.length := by exact_mod_cast h4
  have hnA' : (nA : ℝ) ≤ s.length / Lmin := by
    rw [le_div_iff₀ hLmin]
    have : (AL : ℝ) ≤ s.length := by
      have : (0 : ℝ) ≤ NL := Nat.cast_nonneg _
      linarith
    linarith
  have h1' : (windowCount K Q s : ℝ) ≤ 2 * B + 2 * (K - 1 : ℕ) + SA + (K - 1 : ℕ) * nA + NL := by
    exact_mod_cast h1
  have h3' : (NL : ℝ) ≤ W + 2 * l * nA + 2 * l := by exact_mod_cast h3
  have hK1 : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
  have hK1' : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnA0 : (0 : ℝ) ≤ nA := Nat.cast_nonneg _
  have hAL : (AL : ℝ) ≤ s.length := by
    have : (0 : ℝ) ≤ NL := Nat.cast_nonneg _
    linarith
  have hfrac : ((K : ℝ) + 2 * l) * nA ≤ (K + 2 * l) / Lmin * s.length := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLmin]
    have : (0 : ℝ) ≤ (K : ℝ) + 2 * l := by positivity
    rw [le_div_iff₀ hLmin] at hnA'
    nlinarith
  have hqAL : qM * AL ≤ qM * s.length := mul_le_mul_of_nonneg_left hAL hqM0
  have hKn : ((K - 1 : ℕ) : ℝ) * nA ≤ K * nA := mul_le_mul_of_nonneg_right hK1 hnA0
  nlinarith

open Classical in
/-- Paper, proof of d:tile-frequencies, the covering bound from below. -/
theorem covering_lower (hD : D.Decorated) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (m l B : ℕ) (Lmin : ℝ) (hLmin : 0 < Lmin)
    (hLc : ∀ c, D.Active a₀ c → Lmin ≤ (D.tile m c).length)
    (suf : List ℂ) (M : List D.Letter) (pre : List ℂ) (hsuf : suf.length ≤ B)
    (hpre : pre.length ≤ B) (hM : ∀ c ∈ M, ∀ v ∈ D.tile m c, v ∈ D.activeSyms a₀ → D.Active a₀ c) :
    (D.meanMin a₀ ha₀ K Q m - 2 * l / Lmin) * (suf ++ M.flatMap (D.tile m) ++ pre).length -
        windowCount (2 * l + 1) (fun v => ∀ i, v i ∉ D.activeSyms a₀)
          (suf ++ M.flatMap (D.tile m) ++ pre) - (2 * l + 2 * B) ≤
      (windowCount K Q (suf ++ M.flatMap (D.tile m) ++ pre) : ℝ) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := D.covering_facts hD K hK Q m l B suf M pre hsuf hpre hM
  set s := suf ++ M.flatMap (D.tile m) ++ pre with hs
  set SA := (M.map fun c => if D.Active a₀ c then windowCount K Q (D.tile m c) else 0).sum
  set AL := (M.map fun c => if D.Active a₀ c then (D.tile m c).length else 0).sum with hAL
  set NL := (M.map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum
  set nA := M.countP fun c => decide (D.Active a₀ c) with hnA
  set W := windowCount (2 * l + 1) (fun v => ∀ i, v i ∉ D.activeSyms a₀) s
  set qm := D.meanMin a₀ ha₀ K Q m
  have hne := hD.1
  have hqm1 : qm ≤ 1 := (D.meanMin_le_tileMean ha₀ K Q m ha₀).trans
    (D.tileMean_le_one hne K hK Q m a₀)
  have hqm0 : 0 ≤ qm := by
    obtain ⟨c, hc, hcq⟩ := (D.activeSet a₀).exists_mem_eq_inf'
      ⟨a₀, D.mem_activeSet.mpr ha₀⟩ (D.tileMean K Q m)
    show 0 ≤ D.meanMin a₀ ha₀ K Q m
    rw [meanMin, hcq]
    exact D.tileMean_nonneg K Q m c
  have hSA : qm * AL ≤ (SA : ℝ) := by
    simp only [SA, AL, Nat.cast_list_sum, List.map_map]
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun c _ => ?_
    simp only [Function.comp_apply]
    split_ifs with hc
    · rw [D.windowCount_eq_mul_tileMean hne]
      have := D.meanMin_le_tileMean ha₀ K Q m hc
      have hL : (0 : ℝ) ≤ (D.tile m c).length := Nat.cast_nonneg _
      push_cast
      nlinarith
    · simp
  have hnA : (nA : ℝ) * Lmin ≤ AL := by
    have key : ∀ (M' : List D.Letter), ((M'.countP fun c => decide (D.Active a₀ c) : ℕ) : ℝ) *
        Lmin ≤ ((M'.map fun c => if D.Active a₀ c then (D.tile m c).length else 0).sum : ℕ) := by
      intro M'
      induction M' with
      | nil => simp
      | cons c M' ih =>
        by_cases h : D.Active a₀ c
        · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_true, ite_true]
          push_cast
          have := hLc c h
          push_cast at ih
          linarith
        · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_false,
            Bool.false_eq_true, ite_false, add_zero, zero_add]
          exact ih
    exact key M
  have h2' : (SA : ℝ) ≤ windowCount K Q s := by exact_mod_cast h2
  have h3' : (NL : ℝ) ≤ W + 2 * l * nA + 2 * l := by exact_mod_cast h3
  have h5' : (s.length : ℝ) ≤ AL + NL + 2 * B := by exact_mod_cast h5
  have h4' : (AL : ℝ) + NL ≤ s.length := by exact_mod_cast h4
  have hNL0 : (0 : ℝ) ≤ NL := Nat.cast_nonneg _
  have hnA' : (nA : ℝ) * Lmin ≤ s.length := by linarith
  have hfrac : 2 * (l : ℝ) * nA ≤ 2 * l / Lmin * s.length := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLmin]
    have : (0 : ℝ) ≤ 2 * l := by positivity
    nlinarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  -- qm * |s| ≤ qm * (AL + NL + 2B) ≤ SA + NL + 2B
  have hq1 : qm * s.length ≤ qm * AL + (NL + 2 * B) := by
    have : qm * s.length ≤ qm * (AL + NL + 2 * B) := mul_le_mul_of_nonneg_left h5' hqm0
    have : qm * (NL + 2 * B) ≤ NL + 2 * B := by nlinarith
    nlinarith
  nlinarith

end MorphicPresentation

end

end GelfondSarnak.Morphic
