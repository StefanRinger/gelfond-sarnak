import GelfondSarnak.Morphic.PerronCells

/-!
# Geometry of the Perron subdivision: blocks, one cut, recurrence

Infrastructure for the proofs of Lemma d:neutral-multidepth and of the case `ρ > 1` of
Proposition d:translation-configurations (Paper, subsection d:returns):

* `blockStart`, `block_letter`, `block_prefixRow`, `block_rowVal`: the position `j` of `σ^h(b)`,
  for the letter `b` at position `π` of `σ^l(A)`, is the position `blockStart + j` of
  `σ^{h+l}(A)`; its prefix row is the row of the earlier blocks plus `P_h(b, j)`, and its prefix
  value is `Λ^h P_l(π) r + P_h(b, j) r` ("Common leading rows cancel inside one cell");
* `one_cut`: an interval on which the next cell is long contains half of it inside one cell
  (the paper's "at most two cuts" argument, applied one stream at a time);
* `rotZ_mem_orbitZ`, `norm_rotZ`, `exists_large_return`: `Z` is invariant under the rotation,
  which is an isometry, and "arbitrarily large powers `S^{-k}` approach the identity uniformly
  on `Z`".
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-! ### Blocks -/

/-- The start of the block `σ^h(b)` of the position `π` of `σ^l(A)` inside `σ^{h+l}(A)`. -/
def blockStart (h l : ℕ) (A : D.Letter) (π : ℕ) : ℕ :=
  (((D.letterIter l A).take π).flatMap (D.letterIter h)).length

theorem letterIter_split {l : ℕ} {A b : D.Letter} {π : ℕ}
    (hb : (D.letterIter l A)[π]? = some b) :
    D.letterIter l A = (D.letterIter l A).take π ++ b :: (D.letterIter l A).drop (π + 1) := by
  have hi : π < (D.letterIter l A).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  have hget : (D.letterIter l A)[π] = b := by
    rw [List.getElem?_eq_getElem hi] at hb
    exact Option.some.inj hb
  conv_lhs => rw [← List.take_append_drop π (D.letterIter l A)]
  rw [List.drop_eq_getElem_cons hi, hget]

theorem letterIter_block {h l : ℕ} {A b : D.Letter} {π : ℕ}
    (hb : (D.letterIter l A)[π]? = some b) :
    D.letterIter (h + l) A = ((D.letterIter l A).take π).flatMap (D.letterIter h) ++
      (D.letterIter h b ++ ((D.letterIter l A).drop (π + 1)).flatMap (D.letterIter h)) := by
  rw [D.letterIter_add h l A]
  conv_lhs => rw [D.letterIter_split hb]
  rw [List.flatMap_append, List.flatMap_cons]

/-- The letter at position `blockStart + j` of `σ^{h+l}(A)` is the letter at `j` of `σ^h(b)`. -/
theorem block_letter {h l : ℕ} {A b : D.Letter} {π j : ℕ}
    (hb : (D.letterIter l A)[π]? = some b) (hj : j < (D.letterIter h b).length) :
    (D.letterIter (h + l) A)[D.blockStart h l A π + j]? = (D.letterIter h b)[j]? := by
  rw [D.letterIter_block hb, blockStart, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hj]

/-- The prefix row at position `blockStart + j` of `σ^{h+l}(A)`. -/
theorem block_prefixRow {h l : ℕ} {A b : D.Letter} {π j : ℕ}
    (hb : (D.letterIter l A)[π]? = some b) (hj : j ≤ (D.letterIter h b).length) (c : D.Letter) :
    D.prefixRow (h + l) A (D.blockStart h l A π + j) c =
      (((D.letterIter l A).take π).flatMap (D.letterIter h)).count c + D.prefixRow h b j c := by
  unfold prefixRow
  rw [D.letterIter_block hb, blockStart, List.take_length_add_append,
    List.take_append_of_le_length hj, List.count_append]

/-- Differences inside one block are differences of depth-`h` prefix rows of `σ^h(b)`. -/
theorem block_prefixRow_sub {h l : ℕ} {A b : D.Letter} {π j j' : ℕ}
    (hb : (D.letterIter l A)[π]? = some b) (hj : j ≤ (D.letterIter h b).length)
    (hj' : j' ≤ (D.letterIter h b).length) (c : D.Letter) :
    (D.prefixRow (h + l) A (D.blockStart h l A π + j) c : ℝ) -
        D.prefixRow (h + l) A (D.blockStart h l A π + j') c =
      (D.prefixRow h b j c : ℝ) - D.prefixRow h b j' c := by
  rw [D.block_prefixRow hb hj, D.block_prefixRow hb hj']
  push_cast
  ring

/-- The prefix value at position `blockStart + j`: `Λ^h P_l(π) r + P_h(b, j) r`. -/
theorem block_rowVal {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    {h l : ℕ} {A b : D.Letter} (hA : D.Active a₀ A) {π j : ℕ}
    (hb : (D.letterIter l A)[π]? = some b) (hj : j ≤ (D.letterIter h b).length) :
    D.rowVal (D.prefixRow (h + l) A (D.blockStart h l A π + j)) r =
      Λ ^ h * D.rowVal (D.prefixRow l A π) r + D.rowVal (D.prefixRow h b j) r := by
  rw [D.rowVal_prefixRow_eq, D.rowVal_prefixRow_eq, D.rowVal_prefixRow_eq,
    D.letterIter_block hb, blockStart, List.take_length_add_append,
    List.take_append_of_le_length hj, List.map_append, List.sum_append, sum_map_flatMap]
  congr 1
  have : ∀ b' ∈ (D.letterIter l A).take π, ((D.letterIter h b').map r).sum = Λ ^ h * r b' :=
    fun b' hb' => D.sum_letterIter_eq hr0 heig
      (D.closed₀_of_mem_letterIter (Or.inl hA) l b' (List.mem_of_mem_take hb')) h
  rw [List.map_congr_left this, List.sum_map_mul_left]

/-- Prefix values are monotone in the position (for `r ≥ 0`). -/
theorem rowVal_prefixRow_mono {r : D.Letter → ℝ} (hrnn : ∀ c, 0 ≤ r c) (k : ℕ) (a : D.Letter)
    {i i' : ℕ} (hii : i ≤ i') :
    D.rowVal (D.prefixRow k a i) r ≤ D.rowVal (D.prefixRow k a i') r := by
  rw [D.rowVal_prefixRow_eq, D.rowVal_prefixRow_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hii
  rw [List.take_add, List.map_append, List.sum_append]
  have : 0 ≤ ((((D.letterIter k a).drop i).take d).map r).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      exact hrnn c
  linarith

/-! ### Cells inside a block -/

/-- The depth-`h` cells of `σ^h(b)` shifted by `base`: `[base + P_h(b, j)r, … + r_β]` for active
letters `β` at positions `j`. -/
def BlockCell (a₀ : D.Letter) (r : D.Letter → ℝ) (h : ℕ) (b : D.Letter) (base a e : ℝ) : Prop :=
  ∃ (j : ℕ) (β : D.Letter), (D.letterIter h b)[j]? = some β ∧ D.Active a₀ β ∧
    a = base + D.rowVal (D.prefixRow h b j) r ∧ e = a + r β

/-- Every point of the shifted interval `[base, base + Λ^h r_b)` lies in a cell. -/
theorem blockCell_cover {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    {h : ℕ} {b : D.Letter} (hb : D.Active a₀ b) {base x : ℝ} (hx0 : base ≤ x)
    (hx : x < base + Λ ^ h * r b) :
    ∃ a e, D.BlockCell a₀ r h b base a e ∧ a ≤ x ∧ x < e := by
  obtain ⟨j, β, hj, hβ, h1, h2⟩ :=
    D.exists_cell hr0 heig hb h (x := x - base) (by linarith) (by linarith)
  exact ⟨base + D.rowVal (D.prefixRow h b j) r, base + D.rowVal (D.prefixRow h b j) r + r β,
    ⟨j, β, hj, hβ, rfl, rfl⟩, by linarith, by linarith⟩

/-- The cell after a cell ending before the end of the block starts at its end. -/
theorem blockCell_next {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0) (hrnn : ∀ c, 0 ≤ r c)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    {rmin : ℝ} (hrmin : ∀ c, D.Active a₀ c → rmin ≤ r c)
    {h : ℕ} {b : D.Letter} (hb : D.Active a₀ b) {base a e : ℝ}
    (hC : D.BlockCell a₀ r h b base a e) (he : e < base + Λ ^ h * r b) :
    ∃ e', D.BlockCell a₀ r h b base e e' ∧ e + rmin ≤ e' := by
  obtain ⟨j, β, hj, hβ, rfl, rfl⟩ := hC
  have hsucc := D.rowVal_prefixRow_succ hj r
  have hnn : 0 ≤ D.rowVal (D.prefixRow h b (j + 1)) r := by
    unfold rowVal
    exact Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (hrnn c)
  obtain ⟨j', β', hj', hβ', h1, h2⟩ := D.exists_cell hr0 heig hb h
    (x := D.rowVal (D.prefixRow h b (j + 1)) r) hnn (by linarith)
  have hge : j + 1 ≤ j' := by
    by_contra hlt
    push Not at hlt
    have hmono := D.rowVal_prefixRow_mono hrnn h b (show j' + 1 ≤ j + 1 by omega)
    rw [D.rowVal_prefixRow_succ hj' r] at hmono
    linarith
  have heq : D.rowVal (D.prefixRow h b j') r = D.rowVal (D.prefixRow h b (j + 1)) r :=
    le_antisymm h1 (D.rowVal_prefixRow_mono hrnn h b hge)
  refine ⟨base + D.rowVal (D.prefixRow h b j) r + r β + r β', ⟨j', β', hj', hβ', ?_, rfl⟩, ?_⟩
  · rw [heq, hsucc]; ring
  · linarith [hrmin β' hβ']

/-- The last cell ends inside the block: `P_h(b, j)r + r_β ≤ Λ^h r_b`. -/
theorem rowVal_add_le {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0) (hrnn : ∀ c, 0 ≤ r c)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    {h : ℕ} {b β : D.Letter} (hb : D.Active a₀ b) {j : ℕ} (hj : (D.letterIter h b)[j]? = some β) :
    D.rowVal (D.prefixRow h b j) r + r β ≤ Λ ^ h * r b := by
  rw [← D.rowVal_prefixRow_succ hj r, ← D.sum_letterIter_eq hr0 heig (Or.inl hb) h,
    D.rowVal_prefixRow_eq]
  have hle : j + 1 ≤ (D.letterIter h b).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  have := D.rowVal_prefixRow_mono hrnn h b hle
  rw [D.rowVal_prefixRow_eq, D.rowVal_prefixRow_eq, List.take_length] at this
  exact this

end MorphicPresentation

/-! ### One cut -/

/-- One stream at a time of the paper's "at most two cuts" argument: if the cell `[a, e]`
contains `f(u)`, `f(t) = αt + c` increasing, and the cell after `e` (when `e` is reached before
`u + w`) has length at least `αw`, then half of `[u, u + w]` lies inside one cell. -/
theorem one_cut {C : ℝ → ℝ → Prop} {α c u w a e : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hC : C a e) (ha : a ≤ α * u + c) (he : α * u + c < e)
    (hnext : e < α * (u + w) + c → ∃ e', C e e' ∧ e + α * w ≤ e') :
    ∃ s a' e', u ≤ s ∧ s + w / 2 ≤ u + w ∧ C a' e' ∧ a' ≤ α * s + c ∧
      α * (s + w / 2) + c ≤ e' := by
  by_cases h : α * (u + w / 2) + c ≤ e
  · exact ⟨u, a, e, le_rfl, by linarith, hC, ha, h⟩
  · push Not at h
    set τ := (e - c) / α with hτ
    have hτe : α * τ + c = e := by rw [hτ]; field_simp; ring
    have hlt : e < α * (u + w) + c := by nlinarith
    obtain ⟨e', hC', he'⟩ := hnext hlt
    have hτu : u ≤ τ := by
      by_contra hc
      push Not at hc
      nlinarith
    have hτw : τ < u + w / 2 := by
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨τ, e, e', hτu, by linarith, hC', by rw [hτe], ?_⟩
    nlinarith

/-! ### The rotation on `Z` -/

theorem ne_zero_of_norm_one {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem rotZ_rotZ {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) (a b : ℤ) (z : Fin n → ℂ) :
    rotZ ζ a (rotZ ζ b z) = rotZ ζ (a + b) z := by
  funext i
  simp only [rotZ]
  rw [zpow_add₀ (ne_zero_of_norm_one (hζ i))]
  ring

theorem continuous_rotZ {n : ℕ} (ζ : Fin n → ℂ) (k : ℤ) : Continuous (rotZ ζ k) := by
  unfold rotZ
  fun_prop

/-- `Z` is invariant under the rotation. -/
theorem rotZ_mem_orbitZ {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) (k : ℤ) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) : rotZ ζ k z ∈ orbitZ ζ := by
  refine map_mem_closure (continuous_rotZ ζ k) hz ?_
  rintro _ ⟨m, rfl⟩
  refine ⟨k + m, ?_⟩
  funext i
  simp only [rotZ]
  rw [zpow_add₀ (ne_zero_of_norm_one (hζ i))]

/-- The rotation is an isometry. -/
theorem norm_rotZ {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) (k : ℤ) (w : Fin n → ℂ) :
    ‖rotZ ζ k w‖ = ‖w‖ := by
  have hc : ∀ i, ‖rotZ ζ k w i‖ = ‖w i‖ := fun i => by
    simp only [rotZ, norm_mul, norm_zpow, hζ i, one_zpow, one_mul]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (hc i).le.trans (norm_le_pi_norm w i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (hc i).symm.le.trans (norm_le_pi_norm (rotZ ζ k w) i)

theorem rotZ_sub {n : ℕ} (ζ : Fin n → ℂ) (k : ℤ) (z w : Fin n → ℂ) :
    rotZ ζ k z - rotZ ζ k w = rotZ ζ k (z - w) := by
  funext i
  simp only [rotZ, Pi.sub_apply]
  ring

/-- Points of `Z` have coordinates of norm at most one. -/
theorem norm_le_one_of_mem_orbitZ {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) : ‖z‖ ≤ 1 := by
  have hsub : orbitZ ζ ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨m, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp [norm_zpow, hζ i]
  simpa using hsub hz

/-- "Arbitrarily large powers `S^{-k}` approach the identity uniformly on `Z`, by gaps in a
convergent subsequence of its orbit." -/
theorem exists_large_return {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (L₀ : ℕ) : ∃ L : ℕ, L₀ ≤ L ∧ ∀ i, ‖ζ i ^ L - 1‖ < ε := by
  set u : ℕ → Fin n → ℂ := fun m i => ζ i ^ m with hu
  have hball : ∀ m, u m ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    intro m
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp [hu, norm_pow, hζ i]
  obtain ⟨z, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).tendsto_subseq hball
  have hcauchy := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy ε hε
  have hmono : φ N + L₀ ≤ φ (N + L₀) := by
    have : ∀ j, φ N + j ≤ φ (N + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hφ (show N + j < N + (j + 1) by omega)
        omega
    exact this L₀
  refine ⟨φ (N + L₀) - φ N, by omega, fun i => ?_⟩
  have hd := hN (N + L₀) (by omega)
  rw [dist_eq_norm] at hd
  have hi := (norm_le_pi_norm (u (φ (N + L₀)) - u (φ N)) i).trans_lt hd
  simp only [Pi.sub_apply, hu] at hi
  have hsplit : ζ i ^ φ (N + L₀) - ζ i ^ φ N = ζ i ^ φ N * (ζ i ^ (φ (N + L₀) - φ N) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' (by omega), mul_one]
  rw [hsplit, norm_mul, norm_pow, hζ i, one_pow, one_mul] at hi
  exact hi

end

end GelfondSarnak.Morphic
