import GelfondSarnak.Morphic.SegmentCount

/-!
# Active letters and complete tiles (`d:dominant-component`)

Paper, proof of d:dominant-component: "An occurrence of a `𝒞`-slot farther than
`B_{m+d₀}` from the ends belongs to a complete `(m+d₀)`-tile. Its containing `m`-tile is of
type `𝒞` or of a predecessor. In the latter case the path down these `d₀` levels stays in
strict predecessors, repeats a vertex, and therefore passes through a recurrent
predecessor. Following its loop for the remaining levels supplies a slot of that predecessor
in the complete tile, a contradiction."

For a letter `a₀` the active letters are those of its component. `active_of_tile` is the
letter form of the quoted argument: if the `(m + d₀)`-tile of `e` has no slot of a strict
predecessor of `a₀`, then every letter `c` of `σ^{d₀}(e)` whose `m`-tile carries an active
slot is active (`d₀` the number of letters). The growth lemmas compare tile lengths along
the transitively closed occurrence relation.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The letters of the component of `a₀`. -/
def Active (a₀ c : D.Letter) : Prop := D.Reaches a₀ c ∧ D.Reaches c a₀

open Classical in
/-- The slots of the active letters. -/
def activeSyms (a₀ : D.Letter) : Finset ℂ :=
  (Finset.univ.filter fun c => D.Active a₀ c).biUnion fun c => (D.out c).toFinset

open Classical in
/-- The slots of the strict predecessors of `a₀`. -/
def predSyms (a₀ : D.Letter) : Finset ℂ :=
  (Finset.univ.filter fun c => D.StrictPred c a₀).biUnion fun c => (D.out c).toFinset

theorem mem_activeSyms {a₀ : D.Letter} {v : ℂ} :
    v ∈ D.activeSyms a₀ ↔ ∃ c, D.Active a₀ c ∧ v ∈ D.out c := by
  classical
  simp [activeSyms]

theorem mem_predSyms {a₀ : D.Letter} {v : ℂ} :
    v ∈ D.predSyms a₀ ↔ ∃ c, D.StrictPred c a₀ ∧ v ∈ D.out c := by
  classical
  simp [predSyms]

theorem reaches_of_mem_subst {a b : D.Letter} (h : b ∈ D.subst a) : D.Reaches a b :=
  ⟨1, le_rfl, by simpa [letterIter, substWord] using h⟩

theorem letterIter_succ' (k : ℕ) (e : D.Letter) :
    D.letterIter (k + 1) e = (D.letterIter k e).flatMap D.subst := by
  rw [letterIter, Function.iterate_succ_apply']
  rfl

theorem letterIter_add (n m : ℕ) (a : D.Letter) :
    D.letterIter (n + m) a = (D.letterIter m a).flatMap (D.letterIter n) := by
  rw [letterIter, iterate_substWord_add_single]
  rfl

theorem mem_letterIter_zero {a c : D.Letter} : c ∈ D.letterIter 0 a ↔ c = a := by
  simp [letterIter]

/-- A letter of `σ^k(e)` is the end of a path of length `k` from `e`. -/
theorem exists_path (k : ℕ) (e c : D.Letter) (h : c ∈ D.letterIter k e) :
    ∃ f : ℕ → D.Letter, f 0 = e ∧ f k = c ∧ ∀ i < k, f (i + 1) ∈ D.subst (f i) := by
  induction k generalizing c with
  | zero =>
    rw [mem_letterIter_zero] at h
    exact ⟨fun _ => e, rfl, h.symm, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    rw [letterIter_succ', List.mem_flatMap] at h
    obtain ⟨c', hc', hcc'⟩ := h
    obtain ⟨f, hf0, hfk, hf⟩ := ih c' hc'
    refine ⟨fun i => if i ≤ k then f i else c, by simp [hf0], by simp, fun i hi => ?_⟩
    by_cases hik : i + 1 ≤ k
    · simp only [hik, if_true, show i ≤ k by omega]
      exact hf i (by omega)
    · have : i = k := by omega
      subst this
      simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false, hfk]
      exact hcc'

theorem path_reaches {k : ℕ} {f : ℕ → D.Letter} (hf : ∀ i < k, f (i + 1) ∈ D.subst (f i))
    {i j : ℕ} (hij : i < j) (hjk : j ≤ k) : D.Reaches (f i) (f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := D.reaches_of_mem_subst (hf j (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact D.reaches_trans (ih h (by omega)) hstep
    · subst h
      exact hstep

theorem path_mem_letterIter {k : ℕ} {f : ℕ → D.Letter} (hf : ∀ i < k, f (i + 1) ∈ D.subst (f i))
    {i : ℕ} (hi : i ≤ k) : f i ∈ D.letterIter i (f 0) := by
  induction i with
  | zero => simp [letterIter]
  | succ i ih =>
    rw [letterIter_succ', List.mem_flatMap]
    exact ⟨f i, ih (by omega), hf i (by omega)⟩

theorem mem_letterIter_self_of_mem_subst {e : D.Letter} (he : e ∈ D.subst e) (k : ℕ) :
    e ∈ D.letterIter k e := by
  induction k with
  | zero => simp [letterIter]
  | succ k ih =>
    rw [letterIter_succ', List.mem_flatMap]
    exact ⟨e, ih, he⟩

/-- The `m`-tile of `c` carries a slot of `b` only if `c = b` or `c` reaches `b`. -/
theorem eq_or_reaches_of_mem_tile (hS : D.SlotOutputs) {m : ℕ} {c b : D.Letter} {v : ℂ}
    (hv : v ∈ D.tile m c) (hvb : v ∈ D.out b) : c = b ∨ D.Reaches c b := by
  rw [tile, List.mem_flatMap] at hv
  obtain ⟨c', hc', hvc'⟩ := hv
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hvc'
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hvb
  have hcb : c' = b := (hS c' b i j hi hj (hie.trans hje.symm)).1
  subst hcb
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mem_letterIter_zero] at hc'
    exact Or.inl hc'.symm
  · exact Or.inr ⟨m, hm, hc'⟩

theorem mem_tile_of_mem_letterIter {m : ℕ} {e c : D.Letter} (hc : c ∈ D.letterIter m e)
    {v : ℂ} (hv : v ∈ D.out c) : v ∈ D.tile m e := by
  rw [tile, List.mem_flatMap]
  exact ⟨c, hc, hv⟩

/-- Paper, proof of d:dominant-component (the complete-tile observation, letter form): if
the `(m + d₀)`-tile of `e` contains no slot of a strict predecessor of `a₀`, then every letter
`c` of `σ^{d₀}(e)` whose `m`-tile contains an active slot is active. -/
theorem active_of_tile (hD : D.Decorated) (a₀ : D.Letter) {m : ℕ} {e c : D.Letter}
    (hc : c ∈ D.letterIter (Fintype.card D.Letter) e)
    (hno : ∀ v ∈ D.tile (m + Fintype.card D.Letter) e, v ∉ D.predSyms a₀)
    {v : ℂ} (hv : v ∈ D.tile m c) (hva : v ∈ D.activeSyms a₀) : D.Active a₀ c := by
  obtain ⟨hne, hocc, hslot⟩ := hD
  obtain ⟨b, hb, hvb⟩ := (D.mem_activeSyms).mp hva
  have hcb := D.eq_or_reaches_of_mem_tile hslot hv hvb
  have hca : D.Reaches c a₀ := by
    rcases hcb with rfl | hcb
    · exact hb.2
    · exact D.reaches_trans hcb hb.2
  by_contra hnot
  have hna : ¬ D.Reaches a₀ c := fun h => hnot ⟨h, hca⟩
  set d₀ := Fintype.card D.Letter with hd₀
  obtain ⟨f, hf0, hfk, hf⟩ := D.exists_path d₀ e c hc
  -- every letter of the path is a strict predecessor of `a₀`
  have hreach_c : ∀ i ≤ d₀, f i = c ∨ D.Reaches (f i) c := by
    intro i hi
    rcases Nat.lt_or_ge i d₀ with h | h
    · right
      have := D.path_reaches hf h le_rfl
      rwa [hfk] at this
    · left
      rw [show i = d₀ by omega, hfk]
  have hpred : ∀ i ≤ d₀, D.StrictPred (f i) a₀ := by
    intro i hi
    rcases hreach_c i hi with h | h
    · rw [h]
      exact ⟨hca, hna⟩
    · exact ⟨D.reaches_trans h hca, fun h' => hna (D.reaches_trans h' h)⟩
  -- a repeated letter on the path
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
  have hself : f i ∈ D.subst (f i) := (D.reaches_iff_mem_subst hocc).mp hii
  have hmem : f i ∈ D.letterIter (m + d₀) e := by
    have h1 : f i ∈ D.letterIter i e := by
      have := D.path_mem_letterIter hf hi
      rwa [hf0] at this
    have h2 := D.mem_letterIter_self_of_mem_subst hself (m + d₀ - i)
    rw [show m + d₀ = (m + d₀ - i) + i by omega, letterIter_add, List.mem_flatMap]
    exact ⟨f i, h1, h2⟩
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (hne.2 (f i))
  exact hno u (D.mem_tile_of_mem_letterIter hmem hu)
    ((D.mem_predSyms).mpr ⟨f i, hpred i hi, hu⟩)

/-! ### Growth comparisons -/

/-- A uniform bound for one more level. -/
def growthBound : ℕ := ∑ c, (D.tile 1 c).length

theorem tile_length_le_of_mem_subst {c a : D.Letter} (h : c ∈ D.subst a) (m : ℕ) :
    (D.tile m c).length ≤ (D.tile (m + 1) a).length := by
  rw [D.tile_succ m a]
  exact length_le_of_mem_flatMap _ _ h

theorem length_letterIter_le_tile (hne : D.Nonerasing) (m : ℕ) (a : D.Letter) :
    (D.letterIter m a).length ≤ (D.tile m a).length :=
  length_le_length_flatMap _ _ hne.2

theorem tile_length_succ_le (hne : D.Nonerasing) (m : ℕ) (a : D.Letter) :
    (D.tile (m + 1) a).length ≤ D.growthBound * (D.tile m a).length := by
  rw [show m + 1 = 1 + m by omega, D.tile_add 1 m a]
  refine (length_flatMap_le _ _ D.growthBound fun c _ => ?_).trans ?_
  · exact Finset.single_le_sum (f := fun c => (D.tile 1 c).length) (fun c _ => Nat.zero_le _)
      (Finset.mem_univ c)
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ (D.length_letterIter_le_tile hne m a)

theorem active_mem_subst (hocc : D.OccurrenceClosed) {a₀ c c' : D.Letter}
    (hc : D.Active a₀ c) (hc' : D.Active a₀ c') : c ∈ D.subst c' :=
  (D.reaches_iff_mem_subst hocc).mp (D.reaches_trans hc'.2 hc.1)

/-- Active tiles have comparable lengths (only nonerasing and closed occurrences needed). -/
theorem active_tile_length_le_of (hD : D.Nonerasing ∧ D.OccurrenceClosed) {a₀ c c' : D.Letter}
    (hc : D.Active a₀ c) (hc' : D.Active a₀ c') (m : ℕ) :
    (D.tile m c).length ≤ D.growthBound * (D.tile m c').length :=
  (D.tile_length_le_of_mem_subst (D.active_mem_subst hD.2 hc hc') m).trans
    (D.tile_length_succ_le hD.1 m c')

/-- Active tiles have comparable lengths. -/
theorem active_tile_length_le (hD : D.Decorated) {a₀ c c' : D.Letter} (hc : D.Active a₀ c)
    (hc' : D.Active a₀ c') (m : ℕ) :
    (D.tile m c).length ≤ D.growthBound * (D.tile m c').length :=
  D.active_tile_length_le_of ⟨hD.1, hD.2.1⟩ hc hc' m

end MorphicPresentation

end

end GelfondSarnak.Morphic
