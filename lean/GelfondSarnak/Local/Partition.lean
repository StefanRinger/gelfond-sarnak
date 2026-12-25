module

public import GelfondSarnak.Local.ArcSteps
public import GelfondSarnak.Carry.WindowModels

@[expose] public section

/-! # Finite circle partitions without repeated refinement -/

set_option autoImplicit false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- A finite real boundary set containing the two endpoints of a fundamental interval. -/
structure CirclePartition where
  points : Finset ℝ
  zero_mem : 0 ∈ points
  one_mem : 1 ∈ points
  bounded : ∀ a ∈ points, 0 ≤ a ∧ a ≤ 1

namespace CirclePartition

/-- The next boundary, with a degenerate final cell at one. -/
def next (P : CirclePartition) (a : ℝ) : ℝ :=
  if h : (P.points.filter (fun b => a < b)).Nonempty then
    (P.points.filter (fun b => a < b)).min' h else 1

theorem next_mem (P : CirclePartition) {a : ℝ} (ha : a < 1) : P.next a ∈ P.points := by
  have h : (P.points.filter (fun b => a < b)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨P.one_mem, ha⟩⟩
  rw [next, dif_pos h]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

theorem lt_next (P : CirclePartition) {a : ℝ} (ha : a < 1) : a < P.next a := by
  have h : (P.points.filter (fun b => a < b)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨P.one_mem, ha⟩⟩
  rw [next, dif_pos h]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem le_next (P : CirclePartition) {a : ℝ} (ha : a ∈ P.points) : a ≤ P.next a := by
  unfold next
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.le
  · exact (P.bounded a ha).2

theorem next_le_one (P : CirclePartition) (a : ℝ) : P.next a ≤ 1 := by
  unfold next
  split_ifs with h
  · exact (P.bounded _ (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
  · exact le_rfl

theorem next_le_of_mem (P : CirclePartition) {a b : ℝ} (hb : b ∈ P.points) (hab : a < b) :
    P.next a ≤ b := by
  have hm : b ∈ P.points.filter (fun y => a < y) := Finset.mem_filter.mpr ⟨hb, hab⟩
  rw [next, dif_pos ⟨b, hm⟩]
  exact Finset.min'_le _ _ hm

/-- The cell beginning at a chosen boundary; all cells are genuinely half-open. -/
def cell (P : CirclePartition) (a : P.points) : CircleArc where
  start := a.val
  length := P.next a.val - a.val
  length_nonneg := sub_nonneg.mpr (P.le_next a.property)
  length_le_one := by linarith [(P.bounded a.val a.property).1, P.next_le_one a.val]

/-- A nonwrapping half-open arc has its ordinary interval membership on [0,1). -/
theorem arc_mem_iff {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hxone : x < 1) :
    (x : UnitAddCircle) ∈ (CircleArc.mk a (b - a) (by linarith) (by linarith)).toSet ↔
      a ≤ x ∧ x < b := by
  rw [CircleArc.coe_mem_toSet_iff]
  change Int.fract (x - a) < b - a ↔ _
  by_cases heq : a = 1
  · have hb' : b = 1 := le_antisymm hb (heq ▸ hab)
    subst a; subst b
    simp only [sub_self]
    constructor
    · intro h; exact False.elim ((not_lt_of_ge (Int.fract_nonneg _)) h)
    · rintro ⟨h, _⟩; linarith
  · have haone : a < 1 := lt_of_le_of_ne (hab.trans hb) heq
    by_cases hax : a ≤ x
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact ⟨fun h => ⟨hax, by linarith⟩, fun h => by linarith [h.2]⟩
    · have hxa : x < a := lt_of_not_ge hax
      have hfract : Int.fract (x - a) = x - a + 1 := by
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, -1, ?_⟩
        norm_num
      rw [hfract]
      constructor
      · intro h; exfalso; linarith
      · rintro ⟨h, _⟩; exact False.elim (hax h)

theorem mem_cell_iff (P : CirclePartition) (a : P.points) {x : ℝ}
    (hx : 0 ≤ x) (hxone : x < 1) :
    (x : UnitAddCircle) ∈ (P.cell a).toSet ↔ a.val ≤ x ∧ x < P.next a.val := by
  exact arc_mem_iff (P.bounded a.val a.property).1 (P.le_next a.property)
    (P.next_le_one a.val) hx hxone

/-- Every point of the fundamental interval belongs to exactly one cell. -/
theorem existsUnique_cell (P : CirclePartition) {x : ℝ} (hx : 0 ≤ x) (hxone : x < 1) :
    ∃! a : P.points, (x : UnitAddCircle) ∈ (P.cell a).toSet := by
  let S := P.points.filter (fun a => a ≤ x)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨P.zero_mem, hx⟩⟩
  let a := S.max' hS
  have hamem : a ∈ P.points := (Finset.mem_filter.mp (S.max'_mem hS)).1
  have hax : a ≤ x := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have haone : a < 1 := hax.trans_lt hxone
  have hxnext : x < P.next a := by
    by_contra hn
    have hnx : P.next a ≤ x := le_of_not_gt hn
    have hm : P.next a ∈ S := Finset.mem_filter.mpr ⟨P.next_mem haone, hnx⟩
    have hle : P.next a ≤ a := S.le_max' _ hm
    exact (not_lt_of_ge hle) (P.lt_next haone)
  refine ⟨⟨a, hamem⟩, (P.mem_cell_iff _ hx hxone).mpr ⟨hax, hxnext⟩, ?_⟩
  intro b hb
  have hbx := (P.mem_cell_iff b hx hxone).mp hb
  apply Subtype.ext
  apply le_antisymm
  · exact S.le_max' _ (Finset.mem_filter.mpr ⟨b.property, hbx.1⟩)
  · by_contra hn
    have hba : b.val < a := lt_of_not_ge hn
    have hnext : P.next b.val ≤ a := P.next_le_of_mem hamem hba
    exact (not_lt_of_ge (hnext.trans hax)) hbx.2

/-- A cellwise constant function has its exact finite arc expansion. -/
theorem expansion (P : CirclePartition) (f : UnitAddCircle → ℂ)
    (hconst : ∀ a : P.points, ∀ x : ℝ, a.val ≤ x → x < P.next a.val →
      f (x : UnitAddCircle) = f (a.val : UnitAddCircle)) (x : UnitAddCircle) :
    f x = ∑ a : P.points, arcStep (P.cell a) (f (a.val : UnitAddCircle)) x := by
  let y := circleRepresentative x
  have hy : 0 ≤ y := (AddCircle.equivIco 1 0 x).property.1
  have hyone : y < 1 := by
    simpa only [y, circleRepresentative, zero_add] using
      (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).property.2
  obtain ⟨a, ha, hu⟩ := P.existsUnique_cell hy hyone
  have heq : (y : UnitAddCircle) = x := coe_circleRepresentative x
  have hat := (P.mem_cell_iff a hy hyone).mp ha
  have hval : f x = f (a.val : UnitAddCircle) := by
    rw [← heq]
    exact hconst a y hat.1 hat.2
  rw [Finset.sum_eq_single a]
  · rw [arcStep, indicator_of_mem (heq ▸ ha)]
    exact hval
  · intro b _ hba
    apply indicator_of_notMem
    intro hb
    exact hba (hu b (heq.symm ▸ hb))
  · simp

end CirclePartition
end GelfondSarnak.Local
