import GelfondSarnak.Morphic.ExpandingCase

/-!
# Self-similarity and measurability of the prefix graphs

Paper, subsection d:returns, Lemma d:prefix-graphs: "Inside one depth-`l` cell of type `b`,
(d:graph-self) `F_{z,a}(x) − F_{z,a}(x') = ρ^{-l}{F_{S^{-l}z,b}(y) − F_{S^{-l}z,b}(y')}`."

* `cellIdx_in_block`: the depth-`(h+l)` cell of a point of a depth-`l` cell;
* `nval_block_sub`, `graphF_cell_sub`: (d:graph-self) for the normalized values and
  for the graphs;
* `graphG` (the graph extended by zero outside `[0, r_a)`), `abs_graphG_le`,
  `measurable_graphG`: bounded and measurable.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

/-- The end of a cell lies below the total length. -/
theorem cell_end_le {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {a : D.Letter} (ha : D.Active a₀ a) {l π : ℕ} {b : D.Letter}
    (hπ : (D.letterIter l a)[π]? = some b) :
    D.rowVal (D.prefixRow l a π) r + r b ≤ Λ ^ l * r a := by
  rw [← D.rowVal_prefixRow_succ hπ r]
  have h1 := D.rowVal_prefixRow_mono hP.nonneg l a
    (show π + 1 ≤ (D.letterIter l a).length by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hπ
      cases hπ)
  refine h1.trans (le_of_eq ?_)
  rw [D.rowVal_prefixRow_eq, List.take_length]
  exact D.sum_letterIter_eq hP.zero hP.eig (Or.inl ha) l

/-- The depth-`(h+l)` cell of `Λ^h s + y`, for `y` in the depth-`h` range of the cell of type
`b` starting at `s` (depth `l`). -/
theorem cellIdx_in_block {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {a : D.Letter} (ha : D.Active a₀ a) {l π : ℕ} {b : D.Letter}
    (hπ : (D.letterIter l a)[π]? = some b) (hb : D.Active a₀ b) (h : ℕ) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < Λ ^ h * r b) :
    D.cellIdx a₀ r (h + l) a (Λ ^ h * D.rowVal (D.prefixRow l a π) r + y) =
      D.blockStart h l a π + D.cellIdx a₀ r h b y := by
  obtain ⟨β, hj, hβ, hjlo, hjhi⟩ := cellIdx_spec hP hb h hy0 hy1
  set j := D.cellIdx a₀ r h b y with hjdef
  have hjlt : j < (D.letterIter h b).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  refine cellIdx_eq hP ⟨β, ?_, hβ, ?_, ?_⟩
  · rw [D.block_letter hπ hjlt, hj]
  · rw [D.block_rowVal hP.zero hP.eig ha hπ hjlt.le]
    linarith
  · rw [D.block_rowVal hP.zero hP.eig ha hπ hjlt.le]
    linarith

section Self

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ}

/-- (d:graph-self) at finite depth: differences of normalized values inside one depth-`l` cell
of type `b` are `ρ^{-l}` times differences of normalized values of `b` at `S^{-l}z`. -/
theorem nval_block_sub (hP : D.PerronVec a₀ Λ r) (hρ : 0 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    {a : D.Letter} (ha : D.Active a₀ a) {l π : ℕ} {b : D.Letter}
    (hπ : (D.letterIter l a)[π]? = some b) (hb : D.Active a₀ b) (h : ℕ) (z : Fin n → ℂ)
    {y y' : ℝ} (hy0 : 0 ≤ y) (hy1 : y < r b) (hy0' : 0 ≤ y') (hy1' : y' < r b) :
    D.nval a₀ Λ r ρ ζ v (h + l) a z ((D.rowVal (D.prefixRow l a π) r + y) / Λ ^ l) -
        D.nval a₀ Λ r ρ ζ v (h + l) a z ((D.rowVal (D.prefixRow l a π) r + y') / Λ ^ l) =
      (ρ ^ l)⁻¹ * (D.nval a₀ Λ r ρ ζ v h b (rotZ ζ (-(l : ℤ)) z) y -
        D.nval a₀ Λ r ρ ζ v h b (rotZ ζ (-(l : ℤ)) z) y') := by
  have hΛ := hP.pos_Λ
  have hΛh : 0 < Λ ^ h := pow_pos hΛ h
  have hΛl : 0 < Λ ^ l := pow_pos hΛ l
  set s := D.rowVal (D.prefixRow l a π) r with hs
  have hx : ∀ w : ℝ, Λ ^ (h + l) * ((s + w) / Λ ^ l) = Λ ^ h * s + Λ ^ h * w := by
    intro w
    rw [pow_add]
    field_simp
  have hc := cellIdx_in_block hP ha hπ hb h (y := Λ ^ h * y) (mul_nonneg hΛh.le hy0)
    (mul_lt_mul_of_pos_left hy1 hΛh)
  have hc' := cellIdx_in_block hP ha hπ hb h (y := Λ ^ h * y') (mul_nonneg hΛh.le hy0')
    (mul_lt_mul_of_pos_left hy1' hΛh)
  have hlen : ∀ {w : ℝ}, 0 ≤ w → w < r b →
      D.cellIdx a₀ r h b (Λ ^ h * w) ≤ (D.letterIter h b).length := by
    intro w hw0 hw1
    obtain ⟨β, hj, -, -, -⟩ := cellIdx_spec hP hb h (mul_nonneg hΛh.le hw0)
      (mul_lt_mul_of_pos_left hw1 hΛh)
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  unfold nval
  rw [hx, hx, hc, hc']
  have hrot : rotZ ζ (-((h + l : ℕ) : ℤ)) z = rotZ ζ (-(h : ℤ)) (rotZ ζ (-(l : ℤ)) z) := by
    rw [rotZ_rotZ hζ]
    congr 1
    push_cast
    ring
  have hρh : (ρ ^ (h + l))⁻¹ = (ρ ^ l)⁻¹ * (ρ ^ h)⁻¹ := by
    rw [pow_add, mul_inv]
    ring
  rw [hρh]
  unfold prefVal
  rw [hrot]
  have key : ∀ c, ((D.prefixRow (h + l) a (D.blockStart h l a π +
      D.cellIdx a₀ r h b (Λ ^ h * y)) c : ℝ) -
        D.prefixRow (h + l) a (D.blockStart h l a π + D.cellIdx a₀ r h b (Λ ^ h * y')) c) =
      (D.prefixRow h b (D.cellIdx a₀ r h b (Λ ^ h * y)) c : ℝ) -
        D.prefixRow h b (D.cellIdx a₀ r h b (Λ ^ h * y')) c :=
    fun c => D.block_prefixRow_sub hπ (hlen hy0 hy1) (hlen hy0' hy1') c
  have e1 : ∀ (J J' J0 : ℕ) (k : ℕ) (A : D.Letter) (g : D.Letter → ℝ),
      (∑ c, ((D.prefixRow k A J c : ℝ) - D.prefixRow k A J0 c) * g c) -
        (∑ c, ((D.prefixRow k A J' c : ℝ) - D.prefixRow k A J0 c) * g c) =
      ∑ c, ((D.prefixRow k A J c : ℝ) - D.prefixRow k A J' c) * g c := by
    intro J J' J0 k A g
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [show ∀ (A B : ℝ), (ρ ^ l)⁻¹ * (ρ ^ h)⁻¹ * A - (ρ ^ l)⁻¹ * (ρ ^ h)⁻¹ * B =
      (ρ ^ l)⁻¹ * ((ρ ^ h)⁻¹ * (A - B)) from fun A B => by ring, e1]
  rw [show ∀ (A B : ℝ), (ρ ^ h)⁻¹ * A - (ρ ^ h)⁻¹ * B = (ρ ^ h)⁻¹ * (A - B) from
    fun A B => by ring, e1]
  congr 2
  exact Finset.sum_congr rfl fun c _ => by rw [key c]

/-- Paper, Lemma d:prefix-graphs, (d:graph-self): "Inside one depth-`l` cell of type `b`,
`F_{z,a}(x) − F_{z,a}(x') = ρ^{-l}{F_{S^{-l}z,b}(y) − F_{S^{-l}z,b}(y')}`", with
`x = Λ^{-l}(s + y)`, `s` the start of the cell. -/
theorem graphF_cell_sub (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {l π : ℕ}
    {b : D.Letter} (hπ : (D.letterIter l a)[π]? = some b) (hb : D.Active a₀ b)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {y y' : ℝ} (hy0 : 0 ≤ y) (hy1 : y < r b)
    (hy0' : 0 ≤ y') (hy1' : y' < r b) :
    D.graphF a₀ Λ r ρ ζ v a z ((D.rowVal (D.prefixRow l a π) r + y) / Λ ^ l) -
        D.graphF a₀ Λ r ρ ζ v a z ((D.rowVal (D.prefixRow l a π) r + y') / Λ ^ l) =
      (ρ ^ l)⁻¹ * (D.graphF a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z) y -
        D.graphF a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z) y') := by
  have hΛl : 0 < Λ ^ l := pow_pos hP.pos_Λ l
  have hend := cell_end_le hP ha hπ
  have hs0 : 0 ≤ D.rowVal (D.prefixRow l a π) r := by
    rw [D.rowVal_prefixRow_eq]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact hP.nonneg c
  have hdom : ∀ {w : ℝ}, 0 ≤ w → w < r b →
      0 ≤ (D.rowVal (D.prefixRow l a π) r + w) / Λ ^ l ∧
        (D.rowVal (D.prefixRow l a π) r + w) / Λ ^ l < r a := by
    intro w hw0 hw1
    refine ⟨div_nonneg (by linarith) hΛl.le, ?_⟩
    rw [div_lt_iff₀ hΛl]
    linarith
  have hzl : rotZ ζ (-(l : ℤ)) z ∈ orbitZ ζ := rotZ_mem_orbitZ hζ _ hz
  have t1 := (tendsto_nval hP hρ hζ hC₀ ha hz (hdom hy0 hy1).1 (hdom hy0 hy1).2).comp
    (tendsto_add_atTop_nat l)
  have t2 := (tendsto_nval hP hρ hζ hC₀ ha hz (hdom hy0' hy1').1 (hdom hy0' hy1').2).comp
    (tendsto_add_atTop_nat l)
  have t3 := tendsto_nval hP hρ hζ hC₀ hb hzl hy0 hy1
  have t4 := tendsto_nval hP hρ hζ hC₀ hb hzl hy0' hy1'
  refine tendsto_nhds_unique (t1.sub t2) ?_
  refine ((t3.sub t4).const_mul (ρ ^ l)⁻¹).congr fun h => ?_
  exact (nval_block_sub hP (by linarith) hζ ha hπ hb h z hy0 hy1 hy0' hy1').symm

end Self

/-! ### The graph extended by zero -/

/-- `F_{z,a}` on `[0, r_a)`, extended by zero. -/
def graphG (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ}
    (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (a : D.Letter) (z : Fin n → ℂ) : ℝ → ℝ :=
  Set.indicator (Ico 0 (r a)) (D.graphF a₀ Λ r ρ ζ v a z)

theorem graphG_of_mem {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ}
    {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ} {a : D.Letter} {z : Fin n → ℂ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < r a) :
    D.graphG a₀ Λ r ρ ζ v a z x = D.graphF a₀ Λ r ρ ζ v a z x :=
  Set.indicator_of_mem (show x ∈ Ico 0 (r a) from ⟨hx0, hx1⟩) _

theorem abs_graphG_le {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ}
    {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ} {C₀ : ℝ} (hP : D.PerronVec a₀ Λ r)
    (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1) (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter}
    (ha : D.Active a₀ a) {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) (x : ℝ) :
    |D.graphG a₀ Λ r ρ ζ v a z x| ≤ D.iterConst C₀ v / (ρ - 1) := by
  unfold graphG
  by_cases hx : x ∈ Ico 0 (r a)
  · rw [Set.indicator_of_mem hx]
    exact abs_graphF_le hP hρ hζ hC₀ ha hz hx.1 hx.2
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact div_nonneg (D.iterConst_nonneg C₀ v) (by linarith)

/-! ### Measurability -/

theorem measurableSet_inCell (a₀ : D.Letter) (r : D.Letter → ℝ) (k : ℕ) (A : D.Letter)
    (i : ℕ) : MeasurableSet {y | D.InCell a₀ r k A y i} := by
  have : {y | D.InCell a₀ r k A y i} = ⋃ β : D.Letter,
      ({_y : ℝ | (D.letterIter k A)[i]? = some β ∧ D.Active a₀ β} ∩
        Ico (D.rowVal (D.prefixRow k A i) r) (D.rowVal (D.prefixRow k A i) r + r β)) := by
    ext y
    simp only [InCell, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨β, h1, h2, h3, h4⟩
      exact ⟨β, ⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨β, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨β, h1, h2, h3, h4⟩
  rw [this]
  exact MeasurableSet.iUnion fun β => (MeasurableSet.const _).inter measurableSet_Ico

theorem cellIdx_eq_iff {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    (k : ℕ) (A : D.Letter) (y : ℝ) (i : ℕ) :
    D.cellIdx a₀ r k A y = i ↔
      D.InCell a₀ r k A y i ∨ (i = 0 ∧ ∀ j, ¬ D.InCell a₀ r k A y j) := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ j, D.InCell a₀ r k A y j
    · left
      have hc : D.InCell a₀ r k A y (D.cellIdx a₀ r k A y) := by
        unfold cellIdx
        rw [dif_pos hex]
        exact Classical.choose_spec hex
      rwa [h] at hc
    · right
      push Not at hex
      refine ⟨?_, hex⟩
      rw [← h]
      unfold cellIdx
      rw [dif_neg (by push Not; exact hex)]
  · rintro (h | ⟨rfl, h⟩)
    · exact cellIdx_eq hP h
    · unfold cellIdx
      rw [dif_neg (by push Not; exact h)]

theorem measurable_cellIdx {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hP : D.PerronVec a₀ Λ r) (k : ℕ) (A : D.Letter) :
    Measurable (D.cellIdx a₀ r k A) := by
  refine measurable_to_countable' fun i => ?_
  have : D.cellIdx a₀ r k A ⁻¹' {i} = {y | D.InCell a₀ r k A y i} ∪
      ({_y : ℝ | i = 0} ∩ ⋂ j : ℕ, {y | D.InCell a₀ r k A y j}ᶜ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, cellIdx_eq_iff hP, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [this]
  exact (measurableSet_inCell a₀ r k A i).union ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun j => (measurableSet_inCell a₀ r k A j).compl))

theorem measurable_nval {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    (ρ : ℝ) {n : ℕ} (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (k : ℕ) (a : D.Letter)
    (z : Fin n → ℂ) : Measurable (D.nval a₀ Λ r ρ ζ v k a z) := by
  have hc : Measurable fun x : ℝ => D.cellIdx a₀ r k a (Λ ^ k * x) :=
    (measurable_cellIdx hP k a).comp (measurable_const.mul measurable_id)
  have hφ : Measurable fun i : ℕ =>
      (ρ ^ k)⁻¹ * D.prefVal k ζ v a i (D.cellIdx a₀ r k a 0) z := measurable_from_nat
  exact hφ.comp hc

theorem measurable_graphG {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ}
    {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ} {C₀ : ℝ} (hP : D.PerronVec a₀ Λ r)
    (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1) (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter}
    (ha : D.Active a₀ a) {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) :
    Measurable (D.graphG a₀ Λ r ρ ζ v a z) := by
  refine measurable_of_tendsto_metrizable (f := fun k =>
    Set.indicator (Ico 0 (r a)) (D.nval a₀ Λ r ρ ζ v k a z))
    (fun k => (measurable_nval hP ρ ζ v k a z).indicator measurableSet_Ico) ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  unfold graphG
  by_cases hx : x ∈ Ico 0 (r a)
  · simp only [Set.indicator_of_mem hx]
    exact tendsto_nval hP hρ hζ hC₀ ha hz hx.1 hx.2
  · simp only [Set.indicator_of_notMem hx]
    exact tendsto_const_nhds

end MorphicPresentation

end

end GelfondSarnak.Morphic
