import GelfondSarnak.Morphic.NeutralMultidepthProof

/-!
# Perron cells: the cell of a point, uniqueness and nesting

Paper, subsection d:returns, "Configurations in Perron subdivisions": "Subdivide `[0, r_a]` into
the active depth-`k` cells `Λ^{-k}(Pr + [0, r_b])` […]. The cells have disjoint interiors and
cover the interval." Here with half-open cells (in the unnormalized coordinate `y = Λ^k x`):

* `PerronVec`: the Perron data of the active component (`Λ > 1`, `r > 0` exactly on the active
  letters, `Mr = Λr` on them);
* `InCell`, `cellIdx`: the active position whose cell `[P r, P r + r_β)` contains `y`;
  `inCell_unique`: it is unique; `cellIdx_spec`, `cellIdx_eq`;
* `cellIdx_block`: nesting, the depth-`(h+l)` cell of `y` lies in the block of the
  depth-`l` cell of `y/Λ^h`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The Perron data of the active component of `a₀`. -/
structure PerronVec (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) : Prop where
  one_lt : 1 < Λ
  pos : ∀ c, D.Active a₀ c → 0 < r c
  zero : ∀ c, ¬ D.Active a₀ c → r c = 0
  eig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b

/-- The position `i` of `σ^k(A)` carries an active letter whose cell contains `y`. -/
def InCell (a₀ : D.Letter) (r : D.Letter → ℝ) (k : ℕ) (A : D.Letter) (y : ℝ) (i : ℕ) : Prop :=
  ∃ β, (D.letterIter k A)[i]? = some β ∧ D.Active a₀ β ∧
    D.rowVal (D.prefixRow k A i) r ≤ y ∧ y < D.rowVal (D.prefixRow k A i) r + r β

open Classical in
/-- The cell of `y` at depth `k` (an arbitrary value outside `[0, Λ^k r_A)`). -/
def cellIdx (a₀ : D.Letter) (r : D.Letter → ℝ) (k : ℕ) (A : D.Letter) (y : ℝ) : ℕ :=
  if h : ∃ i, D.InCell a₀ r k A y i then Classical.choose h else 0

variable {D}

theorem PerronVec.nonneg {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    (c : D.Letter) : 0 ≤ r c := by
  by_cases hc : D.Active a₀ c
  · exact (hP.pos c hc).le
  · rw [hP.zero c hc]

theorem PerronVec.pos_Λ {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r) :
    0 < Λ := by linarith [hP.one_lt]

theorem exists_inCell {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {A : D.Letter} (hA : D.Active a₀ A) (k : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < Λ ^ k * r A) :
    ∃ i, D.InCell a₀ r k A y i := by
  obtain ⟨i, β, hi, hβ, hlo, hhi⟩ := D.exists_cell hP.zero hP.eig hA k h0 h1
  exact ⟨i, β, hi, hβ, hlo, hhi⟩

theorem inCell_unique {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {k : ℕ} {A : D.Letter} {y : ℝ} {i i' : ℕ} (h : D.InCell a₀ r k A y i)
    (h' : D.InCell a₀ r k A y i') : i = i' := by
  obtain ⟨β, hi, _, hlo, hhi⟩ := h
  obtain ⟨β', hi', _, hlo', hhi'⟩ := h'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hmono := D.rowVal_prefixRow_mono hP.nonneg k A (show i + 1 ≤ i' by omega)
    rw [D.rowVal_prefixRow_succ hi r] at hmono
    linarith
  · have hmono := D.rowVal_prefixRow_mono hP.nonneg k A (show i' + 1 ≤ i by omega)
    rw [D.rowVal_prefixRow_succ hi' r] at hmono
    linarith

theorem cellIdx_spec {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {A : D.Letter} (hA : D.Active a₀ A) (k : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < Λ ^ k * r A) :
    D.InCell a₀ r k A y (D.cellIdx a₀ r k A y) := by
  classical
  have hex := exists_inCell hP hA k h0 h1
  unfold cellIdx
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem cellIdx_eq {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {k : ℕ} {A : D.Letter} {y : ℝ} {i : ℕ} (h : D.InCell a₀ r k A y i) :
    D.cellIdx a₀ r k A y = i := by
  classical
  have hex : ∃ i, D.InCell a₀ r k A y i := ⟨i, h⟩
  have hc : D.InCell a₀ r k A y (D.cellIdx a₀ r k A y) := by
    unfold cellIdx
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact inCell_unique hP hc h

/-- Nesting: the depth-`(h+l)` cell of `y` is the depth-`h` cell of `y − Λ^h s` inside the block
of the depth-`l` cell (start `s`, type `b`) of `y/Λ^h`. -/
theorem cellIdx_block {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {A : D.Letter} (hA : D.Active a₀ A) (h l : ℕ) {y : ℝ} (h0 : 0 ≤ y)
    (h1 : y < Λ ^ (h + l) * r A) :
    ∃ b, (D.letterIter l A)[D.cellIdx a₀ r l A (y / Λ ^ h)]? = some b ∧ D.Active a₀ b ∧
      0 ≤ y - Λ ^ h * D.rowVal (D.prefixRow l A (D.cellIdx a₀ r l A (y / Λ ^ h))) r ∧
      y - Λ ^ h * D.rowVal (D.prefixRow l A (D.cellIdx a₀ r l A (y / Λ ^ h))) r < Λ ^ h * r b ∧
      D.cellIdx a₀ r (h + l) A y = D.blockStart h l A (D.cellIdx a₀ r l A (y / Λ ^ h)) +
        D.cellIdx a₀ r h b
          (y - Λ ^ h * D.rowVal (D.prefixRow l A (D.cellIdx a₀ r l A (y / Λ ^ h))) r) := by
  have hΛh : 0 < Λ ^ h := pow_pos hP.pos_Λ h
  have hy0 : 0 ≤ y / Λ ^ h := div_nonneg h0 hΛh.le
  have hy1 : y / Λ ^ h < Λ ^ l * r A := by
    rw [div_lt_iff₀ hΛh, show Λ ^ l * r A * Λ ^ h = Λ ^ (h + l) * r A by rw [pow_add]; ring]
    exact h1
  set π := D.cellIdx a₀ r l A (y / Λ ^ h) with hπ
  obtain ⟨b, hb, hbact, hlo, hhi⟩ := cellIdx_spec hP hA l hy0 hy1
  rw [← hπ] at hb hlo hhi
  set s := D.rowVal (D.prefixRow l A π) r with hs
  have hlo' : Λ ^ h * s ≤ y := by
    have := mul_le_mul_of_nonneg_left hlo hΛh.le
    rwa [mul_div_cancel₀ y hΛh.ne'] at this
  have hhi' : y < Λ ^ h * s + Λ ^ h * r b := by
    have := mul_lt_mul_of_pos_left hhi hΛh
    rwa [mul_div_cancel₀ y hΛh.ne', mul_add] at this
  refine ⟨b, hb, hbact, by linarith, by linarith, ?_⟩
  obtain ⟨β, hj, hβ, hjlo, hjhi⟩ := cellIdx_spec hP hbact h (y := y - Λ ^ h * s)
    (by linarith) (by linarith)
  set j := D.cellIdx a₀ r h b (y - Λ ^ h * s) with hjdef
  have hjlt : j < (D.letterIter h b).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  refine cellIdx_eq hP ⟨β, ?_, hβ, ?_, ?_⟩
  · rw [D.block_letter hb hjlt, hj]
  · rw [D.block_rowVal hP.zero hP.eig hA hb hjlt.le]
    linarith
  · rw [D.block_rowVal hP.zero hP.eig hA hb hjlt.le]
    linarith

end MorphicPresentation

end

end GelfondSarnak.Morphic
