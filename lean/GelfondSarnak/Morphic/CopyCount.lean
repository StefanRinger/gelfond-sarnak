import GelfondSarnak.Morphic.Components
import GelfondSarnak.Morphic.RationalPrimesProof

/-!
# Recurrent copies from the tile frequencies (`d:positive-eq` at two tile copies)

Paper, proof of d:rational-primes: "choose two occurrences of the same active `a` in
`σ^k(j)` with `j` active ... For every cylinder `G` of radius `w`, the event `G = G∘T^{d_m}`
has measure at least `ℓ_j Λ^{-(m+k)}(L_m(a) − 2w)`. At large `m` this exceeds a constant
`c > 0` independent of `w`."

Here `j = a = a₀` is the dominant letter of `TileFrequencies`. Instead of the Perron limit
in d:positive-eq the bound is read off the tile frequencies directly:

* the frequency of `a₀`-slots in `U_n(a₀)` tends to the slot mass of `a₀`, so the number
  `β_n` of letters `a₀` in `σ^n(a₀)` is at least a fixed multiple of `L_n(a₀)`; in
  particular `a₀` occurs twice in some `σ^{k'}(a₀)` and `L_m(a₀) → ∞`;
* every occurrence of `a₀` in `σ^N(a₀)` produces, inside `U_{m+k'+N}(a₀)`, the two copies of
  `U_m(a₀)` at distance `d_m`, hence `L_m(a₀) + 1 − k` windows of the copy event;
* the transitively closed occurrence relation of the decorated presentation bounds
  `L_{m+k'+N}(a₀) ≤ L_N(a₀) · L_{m+k'+1}(a₀) ≤ L_N(a₀) · L_m(a₀) · R`.

The copy event is a finite union of cylinders, so its measure is the limit of its window
frequencies (`tendsto_windowCount`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Window counts -/

/-- The window of length `K` of the word `U` at position `j`. -/
def window (K : ℕ) (U : List ℂ) (j : ℕ) : Fin K → ℂ := fun i => U.getD (j + i) 0

open Classical in
/-- The number of windows `[j, j + K)` of `U` on which `Q` holds. -/
def windowCount (K : ℕ) (Q : (Fin K → ℂ) → Prop) (U : List ℂ) : ℕ :=
  ((Finset.range (U.length + 1 - K)).filter fun j => Q (window K U j)).card

theorem windowCount_le (K : ℕ) (Q : (Fin K → ℂ) → Prop) (U : List ℂ) :
    windowCount K Q U ≤ U.length + 1 - K := by
  classical
  unfold windowCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem windowCount_eq_zero (K : ℕ) (Q : (Fin K → ℂ) → Prop) (U : List ℂ)
    (h : ∀ j, j < U.length + 1 - K → ¬ Q (window K U j)) : windowCount K Q U = 0 := by
  classical
  unfold windowCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hj
  exact h j hj.1 hj.2

open Classical in
/-- Over a finite alphabet, a window count is a finite sum of word counts. -/
theorem windowCount_eq_sum (K : ℕ) (Q : (Fin K → ℂ) → Prop) (A : Finset ℂ) (U : List ℂ)
    (hU : ∀ v ∈ U, v ∈ A) :
    windowCount K Q U = ∑ w ∈ (Fintype.piFinset fun _ : Fin K => A).filter Q,
      MorphicPresentation.wordCount w U := by
  unfold windowCount
  rw [Finset.card_eq_sum_card_fiberwise (f := window K U)
    (t := (Fintype.piFinset fun _ : Fin K => A).filter Q)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_filter] at hw
    unfold MorphicPresentation.wordCount
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hj, -⟩, hwj⟩
      exact ⟨hj, fun i => congrFun hwj i⟩
    · rintro ⟨hj, h⟩
      have he : window K U j = w := funext h
      exact ⟨⟨hj, he ▸ hw.2⟩, he⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq]
    refine ⟨fun i => ?_, hj.2⟩
    have hi := i.isLt
    have hlt : j + i < U.length := by omega
    simp only [window]
    rw [List.getD_eq_getElem _ _ hlt]
    exact hU _ (List.getElem_mem hlt)

open Classical in
/-- An event depending on the first `K` coordinates is a finite disjoint union of
cylinders. -/
theorem measureReal_window_eq_sum (D : MorphicPresentation) (μ : Measure D.OrbitClosure)
    [IsFiniteMeasure μ] (K : ℕ) (Q : (Fin K → ℂ) → Prop) :
    μ.real {x : D.OrbitClosure | Q fun i => x.1 i} =
      ∑ w ∈ (Fintype.piFinset fun _ : Fin K => D.outputAlphabet).filter Q,
        μ.real (D.cyl K w) := by
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Fintype.mem_piFinset,
      exists_prop, MorphicPresentation.cyl]
    constructor
    · intro hx
      exact ⟨fun i => x.1 i, ⟨fun i => D.mem_outputAlphabet_of_mem_orbitClosure x.2 i, hx⟩,
        fun i => rfl⟩
    · rintro ⟨w, ⟨-, hw⟩, hxw⟩
      have : (fun i : Fin K => x.1 i) = w := funext hxw
      rw [this]
      exact hw
  · intro w _ w' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne (funext fun i => ?_)
    have h1 : ∀ i : Fin K, x.1 i = w i := hx
    have h2 : ∀ i : Fin K, x.1 i = w' i := hx'
    rw [← h1 i, ← h2 i]
  · intro w _
    exact D.measurableSet_cyl K w

/-- Frequencies of cylinders give frequencies of every event depending on finitely many
coordinates. -/
theorem tendsto_windowCount (D : MorphicPresentation) (μ : Measure D.OrbitClosure)
    [IsFiniteMeasure μ] (T : ℕ → List ℂ) (hT : ∀ n, ∀ v ∈ T n, v ∈ D.outputAlphabet) (K : ℕ)
    (hfreq : ∀ w : Fin K → ℂ, Tendsto (fun n => (MorphicPresentation.wordCount w (T n) : ℝ) /
      (T n).length) atTop (𝓝 (μ.real (D.cyl K w))))
    (Q : (Fin K → ℂ) → Prop) :
    Tendsto (fun n => (windowCount K Q (T n) : ℝ) / (T n).length) atTop
      (𝓝 (μ.real {x : D.OrbitClosure | Q fun i => x.1 i})) := by
  classical
  rw [measureReal_window_eq_sum D μ K Q]
  have : (fun n => (windowCount K Q (T n) : ℝ) / (T n).length) = fun n =>
      ∑ w ∈ (Fintype.piFinset fun _ : Fin K => D.outputAlphabet).filter Q,
        (MorphicPresentation.wordCount w (T n) : ℝ) / (T n).length := by
    funext n
    rw [windowCount_eq_sum K Q D.outputAlphabet (T n) (hT n), Nat.cast_sum, Finset.sum_div]
  rw [this]
  exact tendsto_finsetSum _ fun w _ => hfreq w

/-- Windows of the two halves are windows of the concatenation. -/
theorem windowCount_append_ge (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (U U' : List ℂ) :
    windowCount K Q U + windowCount K Q U' ≤ windowCount K Q (U ++ U') := by
  classical
  unfold windowCount
  set s₁ := (Finset.range (U.length + 1 - K)).filter fun j => Q (window K U j) with hs₁
  set s₂ := (Finset.range (U'.length + 1 - K)).filter fun j => Q (window K U' j) with hs₂
  set s := (Finset.range ((U ++ U').length + 1 - K)).filter
    fun j => Q (window K (U ++ U') j) with hs
  have hdisj : Disjoint s₁ (s₂.map (addLeftEmbedding U.length)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [hs₁, Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_map] at hj'
    obtain ⟨j', -, rfl⟩ := hj'
    simp only [addLeftEmbedding_apply] at hj
    omega
  calc s₁.card + s₂.card = (s₁ ∪ s₂.map (addLeftEmbedding U.length)).card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    _ ≤ s.card := by
        apply Finset.card_le_card
        intro j hj
        rcases Finset.mem_union.mp hj with hj | hj
        · rw [hs₁, Finset.mem_filter, Finset.mem_range] at hj
          rw [hs, Finset.mem_filter, Finset.mem_range, List.length_append]
          refine ⟨by omega, ?_⟩
          have : window K (U ++ U') j = window K U j := by
            funext i
            have hi := i.isLt
            simp only [window]
            rw [List.getD_append _ _ _ _ (by omega)]
          rw [this]
          exact hj.2
        · rw [Finset.mem_map] at hj
          obtain ⟨j', hj', rfl⟩ := hj
          rw [hs₂, Finset.mem_filter, Finset.mem_range] at hj'
          rw [hs, Finset.mem_filter, Finset.mem_range, List.length_append, addLeftEmbedding_apply]
          refine ⟨by omega, ?_⟩
          have : window K (U ++ U') (U.length + j') = window K U' j' := by
            funext i
            simp only [window]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            congr 1
            omega
          rw [this]
          exact hj'.2

/-- For windows of length one the count is subadditive as well. -/
theorem windowCount_one_append_le (Q : (Fin 1 → ℂ) → Prop) (U U' : List ℂ) :
    windowCount 1 Q (U ++ U') ≤ windowCount 1 Q U + windowCount 1 Q U' := by
  classical
  unfold windowCount
  set s₁ := (Finset.range (U.length + 1 - 1)).filter fun j => Q (window 1 U j) with hs₁
  set s₂ := (Finset.range (U'.length + 1 - 1)).filter fun j => Q (window 1 U' j) with hs₂
  calc ((Finset.range ((U ++ U').length + 1 - 1)).filter fun j => Q (window 1 (U ++ U') j)).card
      ≤ (s₁ ∪ s₂.map (addLeftEmbedding U.length)).card := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range, List.length_append] at hj
        rw [Finset.mem_union]
        by_cases hjU : j < U.length
        · left
          rw [hs₁, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have : window 1 (U ++ U') j = window 1 U j := by
            funext i
            have hi := i.isLt
            simp only [window]
            rw [List.getD_append _ _ _ _ (by omega)]
          rw [← this]
          exact hj.2
        · right
          rw [Finset.mem_map]
          refine ⟨j - U.length, ?_, by simp only [addLeftEmbedding_apply]; omega⟩
          rw [hs₂, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have : window 1 (U ++ U') j = window 1 U' (j - U.length) := by
            funext i
            simp only [window]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            congr 1
            omega
          rw [← this]
          exact hj.2
    _ ≤ s₁.card + (s₂.map (addLeftEmbedding U.length)).card := Finset.card_union_le _ _
    _ = s₁.card + s₂.card := by rw [Finset.card_map]

/-- The copy predicate: the window `[0,k)` reappears at distance `d`. -/
def copyPred (k d : ℕ) (v : Fin (d + k) → ℂ) : Prop :=
  ∀ i : Fin k, v (Fin.castLE (Nat.le_add_left k d) i) = v (Fin.natAdd d i)

/-- Two copies of `X` at distance `|X| + |Q'|` give `|X| + 1 − k` copy windows. -/
theorem windowCount_copy_pattern (k : ℕ) (P X Q' R : List ℂ) :
    X.length + 1 - k ≤ windowCount (X.length + Q'.length + k)
      (copyPred k (X.length + Q'.length)) (P ++ X ++ Q' ++ X ++ R) := by
  classical
  set U := P ++ X ++ Q' ++ X ++ R with hU
  have hlen : U.length = P.length + X.length + Q'.length + X.length + R.length := by
    simp only [hU, List.length_append]
  have h1 : ∀ j, j < X.length → U.getD (P.length + j) 0 = X.getD j 0 := by
    intro j hj
    rw [hU, List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  have h2 : ∀ j, j < X.length →
      U.getD (P.length + X.length + Q'.length + j) 0 = X.getD j 0 := by
    intro j hj
    rw [hU, List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_append]; omega)]
    congr 1
    simp only [List.length_append]
    omega
  unfold windowCount
  calc X.length + 1 - k = ((Finset.range (X.length + 1 - k)).map
        (addLeftEmbedding P.length)).card := by rw [Finset.card_map, Finset.card_range]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_map] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range, hlen, addLeftEmbedding_apply]
      refine ⟨by omega, fun i' => ?_⟩
      have hi' := i'.isLt
      simp only [window, Fin.val_castLE, Fin.val_natAdd]
      have e1 : P.length + i + (i' : ℕ) = P.length + (i + i') := by ring
      have e2 : P.length + i + (X.length + Q'.length + i') =
          P.length + X.length + Q'.length + (i + i') := by ring
      rw [e1, e2, h1 _ (by omega), h2 _ (by omega)]

/-- Copy windows inside a concatenation of tiles. -/
theorem windowCount_flatMap_ge (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) {α : Type*}
    [DecidableEq α] (f : α → List ℂ) (a : α) (c : ℕ) (ha : c ≤ windowCount K Q (f a))
    (L : List α) : L.count a * c ≤ windowCount K Q (L.flatMap f) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.flatMap_cons]
    refine le_trans ?_ (windowCount_append_ge K hK Q _ _)
    by_cases h : b = a
    · subst h
      rw [List.count_cons_self, Nat.add_mul, one_mul, add_comm]
      exact Nat.add_le_add ha ih
    · have : (b :: L).count a = L.count a := by simp [h]
      rw [this]
      exact le_add_left ih

/-! ### Lists -/

theorem length_le_length_flatMap {α β : Type*} (l : List α) (f : α → List β)
    (hf : ∀ a, f a ≠ []) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := List.length_pos_of_ne_nil (hf a)
    omega

theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hB a List.mem_cons_self
    have h2 := ih fun b hb => hB b (List.mem_cons_of_mem a hb)
    calc (f a).length + (l.flatMap f).length ≤ B + l.length * B := Nat.add_le_add h1 h2
      _ = (l.length + 1) * B := by ring

theorem length_le_of_mem_flatMap {α β : Type*} (l : List α) (f : α → List β) {c : α}
    (hc : c ∈ l) : (f c).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := ih hc
      omega

theorem exists_two_occurrences {α : Type*} [DecidableEq α] (l : List α) (a : α)
    (h : 2 ≤ l.count a) : ∃ x y z : List α, l = x ++ a :: (y ++ a :: z) := by
  have ha : a ∈ l := List.count_pos_iff.mp (by omega)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rw [List.count_append, List.count_cons_self] at h
  by_cases ht : 1 ≤ t.count a
  · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp ht)
    exact ⟨s, t₁, t₂, rfl⟩
  · obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0 < s.count a by omega))
    exact ⟨s₁, s₂, t, by simp⟩

/-! ### Tiles of the decorated system -/

namespace MorphicPresentation

variable (D : MorphicPresentation)

theorem sum_count_mul_eq (l : List D.Letter) (h : D.Letter → ℕ) :
    ∑ c, l.count c * h c = (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    have : ∀ c, (a :: l).count c * h c = l.count c * h c + if a = c then h c else 0 := by
      intro c
      by_cases hc : a = c
      · subst hc
        simp [List.count_cons_self, add_mul]
      · simp [hc]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

theorem mem_outputAlphabet_of_mem_tile (m : ℕ) (a : D.Letter) {v : ℂ} (hv : v ∈ D.tile m a) :
    v ∈ D.outputAlphabet := by
  rw [tile, List.mem_flatMap] at hv
  obtain ⟨c, -, hc⟩ := hv
  simp only [outputAlphabet, Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and]
  exact ⟨c, hc⟩

/-- Only `a₀`-blocks carry `a₀`-slots. -/
theorem windowCount_slot_le (hS : D.SlotOutputs) (a₀ : D.Letter) (L : List D.Letter) :
    windowCount 1 (fun v => v 0 ∈ D.out a₀) (L.flatMap D.out) ≤
      L.count a₀ * (D.out a₀).length := by
  induction L with
  | nil =>
    have := windowCount_le 1 (fun v => v 0 ∈ D.out a₀) []
    simp only [List.flatMap_nil, List.length_nil] at this ⊢
    omega
  | cons b L ih =>
    rw [List.flatMap_cons]
    refine (windowCount_one_append_le _ _ _).trans ?_
    by_cases h : b = a₀
    · subst h
      rw [List.count_cons_self, Nat.add_mul, one_mul]
      have := windowCount_le 1 (fun v => v 0 ∈ D.out b) (D.out b)
      calc _ ≤ (D.out b).length + L.count b * (D.out b).length := Nat.add_le_add (by omega) ih
        _ = _ := by ring
    · have h0 : windowCount 1 (fun v => v 0 ∈ D.out a₀) (D.out b) = 0 := by
        refine windowCount_eq_zero 1 _ _ fun j hj hmem => ?_
        have hjl : j < (D.out b).length := by omega
        simp only [window, Fin.val_zero, add_zero] at hmem
        rw [List.getD_eq_getElem _ _ hjl] at hmem
        obtain ⟨i', hi', he⟩ := List.mem_iff_getElem.mp hmem
        exact h (hS a₀ b i' j hi' hjl he).1.symm
      have : (b :: L).count a₀ = L.count a₀ := by simp [h]
      rw [h0, this, zero_add]
      exact ih

end MorphicPresentation

/-! ### Recurrent copies -/

theorem copyEvent_eq (D : MorphicPresentation) (k d : ℕ) :
    D.copyEvent k d = {x : D.OrbitClosure | copyPred k d fun i => x.1 i} := by
  ext x
  simp only [MorphicPresentation.copyEvent, copyPred, Set.mem_ofPred_eq, Fin.val_castLE,
    Fin.val_natAdd]
  constructor
  · intro h i
    exact h i i.isLt
  · intro h i hi
    exact h ⟨i, hi⟩

/-- Paper, proof of d:rational-primes: two copies of an active tile recur with
probability bounded below, from the tile frequencies (`TileFrequencies`) and the structure
of the decorated presentation. -/
theorem recurrentCopies_of (hT : TileFrequencies) : RecurrentCopies := by
  intro D hD μ _ herg ⟨g, hg, hμg⟩
  obtain ⟨a₀, ha₀g, ha₀μ, ha₀pred⟩ := exists_dominant_letter D μ hg hμg
  have hfreq := hT D hD μ herg a₀ ha₀g ha₀μ ha₀pred
  obtain ⟨hne, hocc, hslot⟩ := hD
  have hs₀pos : 0 < (D.out a₀).length := List.length_pos_of_ne_nil (hne.2 a₀)
  have hLtpos : ∀ m, 0 < (D.tile m a₀).length :=
    fun m => List.length_pos_of_ne_nil (D.tile_ne_nil hne m a₀)
  have hsym : ∀ n, ∀ v ∈ D.tile n a₀, v ∈ D.outputAlphabet :=
    fun n v hv => D.mem_outputAlphabet_of_mem_tile n a₀ hv
  -- the slot frequency of `a₀`
  set lam : ℝ := μ.real {x : D.OrbitClosure | x.1 0 ∈ D.out a₀} with hlam
  have hlampos : 0 < lam := ENNReal.toReal_pos (ne_of_gt ha₀μ) (measure_ne_top _ _)
  have hslotlim := tendsto_windowCount D μ (fun n => D.tile n a₀) hsym 1 (hfreq 1)
    (fun v => v 0 ∈ D.out a₀)
  have hev : ∀ᶠ N in atTop, lam / 2 * (D.tile N a₀).length ≤
      (D.out a₀).length * (D.letterIter N a₀).count a₀ := by
    filter_upwards [hslotlim.eventually (lt_mem_nhds (half_lt_self hlampos))] with N hN
    have hN' : lam / 2 < (windowCount 1 (fun v => v 0 ∈ D.out a₀) (D.tile N a₀) : ℝ) /
        (D.tile N a₀).length := hN
    have hpos : (0 : ℝ) < (D.tile N a₀).length := by exact_mod_cast hLtpos N
    have hle := D.windowCount_slot_le hslot a₀ (D.letterIter N a₀)
    have hle' : (windowCount 1 (fun v => v 0 ∈ D.out a₀) (D.tile N a₀) : ℝ) ≤
        (D.out a₀).length * (D.letterIter N a₀).count a₀ := by
      rw [mul_comm]
      exact_mod_cast hle
    rw [lt_div_iff₀ hpos] at hN'
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  -- `a₀` occurs in its own substitution, so its tiles grow monotonically to infinity
  have hβpos : ∀ N, N₀ ≤ N → 0 < (D.letterIter N a₀).count a₀ := by
    intro N hN
    have h1 := hN₀ N hN
    have h2 : (0 : ℝ) < lam / 2 * (D.tile N a₀).length := by
      have : (0 : ℝ) < (D.tile N a₀).length := by exact_mod_cast hLtpos N
      positivity
    have h3 : (0 : ℝ) < (D.out a₀).length * (D.letterIter N a₀).count a₀ :=
      lt_of_lt_of_le h2 h1
    have h4 : (0 : ℝ) < (D.letterIter N a₀).count a₀ :=
      pos_of_mul_pos_right h3 (by positivity)
    exact_mod_cast h4
  have hreach : ∀ N, 1 ≤ N → ∀ c ∈ D.letterIter N a₀, c ∈ D.subst a₀ :=
    fun N hN c hc => (D.reaches_iff_mem_subst hocc).mp ⟨N, hN, hc⟩
  have hself : a₀ ∈ D.subst a₀ :=
    hreach (max N₀ 1) (le_max_right _ _) a₀
      (List.count_pos_iff.mp (hβpos _ (le_max_left _ _)))
  have hsucc : ∀ t, ∀ c ∈ D.subst a₀, (D.tile t c).length ≤ (D.tile (t + 1) a₀).length := by
    intro t c hc
    rw [D.tile_succ t a₀]
    exact length_le_of_mem_flatMap _ _ hc
  have hmono : Monotone fun m => (D.tile m a₀).length :=
    monotone_nat_of_le_succ fun m => hsucc m a₀ hself
  have htop : Tendsto (fun m => (D.tile m a₀).length) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := not_bddAbove_iff.mp ha₀g b
    exact ⟨m, hm.le⟩
  -- two copies of `a₀` in some `σ^{k'}(a₀)`
  have hbig : ∀ᶠ N in atTop, 4 * ((D.out a₀).length : ℝ) / lam ≤ (D.tile N a₀).length :=
    (tendsto_natCast_atTop_atTop.comp htop).eventually_ge_atTop _
  obtain ⟨k', hk'⟩ := (hbig.and (eventually_ge_atTop (max N₀ 1))).exists
  have hk'N : N₀ ≤ k' := (le_max_left _ _).trans hk'.2
  have hβ2 : 2 ≤ (D.letterIter k' a₀).count a₀ := by
    have h1 := hN₀ k' hk'N
    have hk1 : 4 * ((D.out a₀).length : ℝ) / lam ≤ (D.tile k' a₀).length := hk'.1
    have h2 : 4 * ((D.out a₀).length : ℝ) / lam * (lam / 2) ≤
        (D.tile k' a₀).length * (lam / 2) :=
      mul_le_mul_of_nonneg_right hk1 (by positivity)
    have h3 : 4 * ((D.out a₀).length : ℝ) / lam * (lam / 2) = 2 * (D.out a₀).length := by
      field_simp
      ring
    have hs : (0 : ℝ) < (D.out a₀).length := by exact_mod_cast hs₀pos
    have h5 : (2 : ℝ) ≤ (D.letterIter k' a₀).count a₀ := by nlinarith
    exact_mod_cast h5
  obtain ⟨x, y, z, hsplit⟩ := exists_two_occurrences (D.letterIter k' a₀) a₀ hβ2
  -- the copy distance
  set V : D.Letter → ℕ := fun b => (a₀ :: y).count b with hV
  have hV0 : V ≠ 0 := by
    intro h
    have := congrFun h a₀
    simp [hV, List.count_cons_self] at this
  have hdist : ∀ m, D.copyDistance V m =
      (D.tile m a₀).length + (y.flatMap (D.tile m)).length := by
    intro m
    simp only [MorphicPresentation.copyDistance, hV]
    rw [D.sum_count_mul_eq (a₀ :: y) fun b => (D.tile m b).length, List.map_cons,
      List.sum_cons, List.length_flatMap]
  have hpattern : ∀ m, D.tile (m + k') a₀ = x.flatMap (D.tile m) ++ D.tile m a₀ ++
      y.flatMap (D.tile m) ++ D.tile m a₀ ++ z.flatMap (D.tile m) := by
    intro m
    rw [D.tile_add m k' a₀, hsplit]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  -- the constant
  set R : ℕ := ∑ c, (D.tile (k' + 1) c).length with hR
  have hRle : ∀ c, (D.tile (k' + 1) c).length ≤ R := fun c =>
    Finset.single_le_sum (f := fun c => (D.tile (k' + 1) c).length)
      (fun c _ => Nat.zero_le _) (Finset.mem_univ c)
  have hRpos : 0 < R :=
    lt_of_lt_of_le (List.length_pos_of_ne_nil (D.tile_ne_nil hne (k' + 1) a₀)) (hRle a₀)
  refine ⟨V, lam / (4 * (D.out a₀).length * R), hV0, by positivity, fun k => ?_⟩
  filter_upwards [htop.eventually_ge_atTop (2 * k)] with m hm
  have hm' : 2 * k ≤ (D.tile m a₀).length := hm
  set d := D.copyDistance V m with hd
  have hd1 : 1 ≤ d + k := by
    have := hLtpos m
    rw [hd, hdist]
    omega
  -- copy windows in the tiles of `a₀`
  have hcopy : ∀ N, (D.letterIter N a₀).count a₀ * ((D.tile m a₀).length + 1 - k) ≤
      windowCount (d + k) (copyPred k d) (D.tile (m + k' + N) a₀) := by
    intro N
    rw [D.tile_add (m + k') N a₀]
    refine windowCount_flatMap_ge (d + k) hd1 (copyPred k d) (D.tile (m + k')) a₀ _ ?_ _
    have := windowCount_copy_pattern k (x.flatMap (D.tile m)) (D.tile m a₀)
      (y.flatMap (D.tile m)) (z.flatMap (D.tile m))
    rw [hpattern, hd, hdist]
    exact this
  -- lengths
  have hlenN : ∀ N, 1 ≤ N → (D.tile (m + k' + N) a₀).length ≤
      (D.tile N a₀).length * ((D.tile m a₀).length * R) := by
    intro N hN
    have e1 : (D.tile (m + k' + N) a₀).length ≤
        (D.letterIter N a₀).length * (D.tile (m + k' + 1) a₀).length := by
      rw [D.tile_add (m + k') N a₀]
      exact length_flatMap_le _ _ _ fun c hc => hsucc (m + k') c (hreach N hN c hc)
    have e2 : (D.letterIter N a₀).length ≤ (D.tile N a₀).length :=
      length_le_length_flatMap _ _ hne.2
    have e3 : (D.tile (m + k' + 1) a₀).length ≤ (D.tile m a₀).length * R := by
      rw [show m + k' + 1 = (k' + 1) + m by omega, D.tile_add (k' + 1) m a₀]
      refine (length_flatMap_le _ _ R fun c _ => hRle c).trans ?_
      exact Nat.mul_le_mul_right _ (length_le_length_flatMap _ _ hne.2)
    calc (D.tile (m + k' + N) a₀).length
        ≤ (D.letterIter N a₀).length * (D.tile (m + k' + 1) a₀).length := e1
      _ ≤ (D.tile N a₀).length * ((D.tile m a₀).length * R) := Nat.mul_le_mul e2 e3
  -- the limit
  have hlim := (tendsto_windowCount D μ (fun n => D.tile n a₀) hsym (d + k) (hfreq (d + k))
    (copyPred k d)).comp (tendsto_atTop_mono (fun N => Nat.le_add_left N (m + k')) tendsto_id)
  rw [← copyEvent_eq] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  show lam / (4 * (D.out a₀).length * R) ≤
    (windowCount (d + k) (copyPred k d) (D.tile (m + k' + N) a₀) : ℝ) /
      (D.tile (m + k' + N) a₀).length
  have hW := hcopy N
  have hL := hlenN N hN1
  have hB := hN₀ N hN0
  have hE : ((D.tile m a₀).length : ℝ) ≤ 2 * (((D.tile m a₀).length + 1 - k : ℕ) : ℝ) := by
    have hk : k ≤ (D.tile m a₀).length + 1 := by omega
    rw [Nat.cast_sub hk]
    push_cast
    have : (2 * k : ℝ) ≤ (D.tile m a₀).length := by exact_mod_cast hm'
    linarith
  have hLtN : (0 : ℝ) < (D.tile N a₀).length := by exact_mod_cast hLtpos N
  have hLtt : (0 : ℝ) < (D.tile (m + k' + N) a₀).length := by exact_mod_cast hLtpos _
  have hRr : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hs : (0 : ℝ) < (D.out a₀).length := by exact_mod_cast hs₀pos
  have hW' : ((D.letterIter N a₀).count a₀ : ℝ) * (((D.tile m a₀).length + 1 - k : ℕ) : ℝ) ≤
      windowCount (d + k) (copyPred k d) (D.tile (m + k' + N) a₀) := by exact_mod_cast hW
  have hL' : ((D.tile (m + k' + N) a₀).length : ℝ) ≤
      (D.tile N a₀).length * ((D.tile m a₀).length * R) := by exact_mod_cast hL
  rw [div_le_div_iff₀ (by positivity) hLtt]
  calc lam * ((D.tile (m + k' + N) a₀).length : ℝ)
      ≤ lam * ((D.tile N a₀).length * ((D.tile m a₀).length * R)) :=
        mul_le_mul_of_nonneg_left hL' hlampos.le
    _ = 2 * (lam / 2 * (D.tile N a₀).length) * (D.tile m a₀).length * R := by ring
    _ ≤ 2 * ((D.out a₀).length * (D.letterIter N a₀).count a₀) *
          (2 * (((D.tile m a₀).length + 1 - k : ℕ) : ℝ)) * R := by gcongr
    _ = 4 * (D.out a₀).length * R * (((D.letterIter N a₀).count a₀ : ℝ) *
          (((D.tile m a₀).length + 1 - k : ℕ) : ℝ)) := by ring
    _ ≤ 4 * (D.out a₀).length * R *
          windowCount (d + k) (copyPred k d) (D.tile (m + k' + N) a₀) := by gcongr
    _ = _ := by ring

end

end GelfondSarnak.Morphic
