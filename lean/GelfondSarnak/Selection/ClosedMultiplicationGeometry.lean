module

public import GelfondSarnak.Selection.MultiplicationGeometry
public import GelfondSarnak.Fourier.ArcGeometry

@[expose] public section

/-! # Multiplication geometry with arbitrary arc endpoints -/

noncomputable section

namespace GelfondSarnak

open Classical Set
open scoped BigOperators

/-- Paper: `b:sp-lowerdraw`, the closed hull of a half-open arc as an arc with explicit endpoint
choices. -/
def CircleArc.closedHull (I : CircleArc) : ArcSet where
  start := I.start
  length := I.length
  length_nonneg := I.length_nonneg
  length_le_one := I.length_le_one
  carrier := closedArcHull I.start I.length
  measurable := (isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))).isClosed.measurableSet
  subset_hull := Set.Subset.rfl
  complement_subset_hull := by
    intro x hx
    let y := AddCircle.equivIco (1 : ℝ) I.start x
    have hyco : (y.val : UnitAddCircle) = x := AddCircle.coe_equivIco
    have hylo : I.start + I.length ≤ y.val := by
      by_contra h
      apply hx
      exact ⟨y.val, ⟨y.property.1, (lt_of_not_ge h).le⟩, hyco⟩
    refine ⟨y.val, ⟨hylo, ?_⟩, hyco⟩
    have hyhi := y.property.2
    linarith

/-- Paper: `b:sp-lowerdraw`, forgetting the endpoint choice retains an arc's start and length. -/
def ArcSet.halfOpen (I : ArcSet) : CircleArc where
  start := I.start
  length := I.length
  length_nonneg := I.length_nonneg
  length_le_one := I.length_le_one

/-- Paper: `b:sp-lowerdraw`, the closed piece cover includes all endpoint atoms and all arc
conventions. -/
theorem multiplication_closed_arc_cover {R : ℕ} (hR : 0 < R) (I J : ArcSet)
    {x : UnitAddCircle} (hI : x ∈ I.carrier) (hJ : R • x ∈ J.carrier) :
    ∃ k ∈ multiplicationArcLevels R I.halfOpen J.halfOpen,
      x ∈ (multiplicationPreimageArc hR J.halfOpen k).closedHull.carrier := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨y, hy, hyco⟩ := I.subset_hull hI
  obtain ⟨t, ht, htco⟩ := J.subset_hull hJ
  have hco : (((R : ℝ) * y : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hyco, htco]
  have hnorm : circleNorm ((R : ℝ) * y - t) = 0 := by
    simp only [circleNorm, AddCircle.coe_sub, hco, sub_self, norm_zero]
  obtain ⟨k, hkval⟩ := (circleNorm_eq_zero_iff _).1 hnorm
  have hk : k ∈ multiplicationArcLevels R I.halfOpen J.halfOpen := by
    apply Finset.mem_Icc.2
    constructor
    · apply Int.ceil_le.2
      change (R : ℝ) * I.start - J.start - J.length ≤ (k : ℝ)
      nlinarith [hy.1, ht.2]
    · apply Int.le_floor.2
      change (k : ℝ) ≤ (R : ℝ) * (I.start + I.length) - J.start
      nlinarith [hy.2, ht.1]
  refine ⟨k, hk, y, ?_, hyco⟩
  change y ∈ Set.Icc ((J.start + k) / (R : ℝ))
    ((J.start + k) / (R : ℝ) + J.length / R)
  constructor
  · apply (div_le_iff₀ hRR).2
    nlinarith [ht.1]
  · rw [← add_div]
    apply (le_div_iff₀ hRR).2
    nlinarith [ht.2]

/-- Paper: `b:sp-lowerdraw`, the indicator bound for arbitrary endpoint choices. -/
theorem multiplication_closed_arc_indicator_le {R : ℕ} (hR : 0 < R)
    (I J : ArcSet) (x : UnitAddCircle) :
    (if x ∈ I.carrier ∧ R • x ∈ J.carrier then (1 : ℝ) else 0) ≤
      ∑ k ∈ multiplicationArcLevels R I.halfOpen J.halfOpen,
        if x ∈ (multiplicationPreimageArc hR J.halfOpen k).closedHull.carrier then (1 : ℝ) else 0 := by
  by_cases h : x ∈ I.carrier ∧ R • x ∈ J.carrier
  · rw [if_pos h]
    obtain ⟨k, hk, hkx⟩ := multiplication_closed_arc_cover hR I J h.1 h.2
    calc
      (1 : ℝ) = (if x ∈ (multiplicationPreimageArc hR J.halfOpen k).closedHull.carrier then (1 : ℝ) else 0) := (if_pos hkx).symm
      _ ≤ _ := Finset.single_le_sum
        (f := fun l => if x ∈ (multiplicationPreimageArc hR J.halfOpen l).closedHull.carrier then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hk
  · rw [if_neg h]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Paper: `b:sp-lowerdraw`, the complete finite-law intersection bound for all arc endpoints, with
exact accumulated discrepancy. -/
theorem multiplication_closed_arc_probability_le {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (x : ι → UnitAddCircle) {R : ℕ} (hR : 0 < R)
    (I J : ArcSet) {ε : ℝ} (hε : 0 ≤ ε)
    (hdisc : ∀ A : ArcSet, p.real (fun i => if x i ∈ A.carrier then 1 else 0) ≤ A.length + ε) :
    p.real (fun i => if x i ∈ I.carrier ∧ R • x i ∈ J.carrier then 1 else 0) ≤
      ((R : ℝ) * I.length + 2) * (J.length / R + ε) := by
  have hsum : p.real (fun i => ∑ k ∈ multiplicationArcLevels R I.halfOpen J.halfOpen,
      if x i ∈ (multiplicationPreimageArc hR J.halfOpen k).closedHull.carrier then (1 : ℝ) else 0) =
      ∑ k ∈ multiplicationArcLevels R I.halfOpen J.halfOpen,
        p.real (fun i => if x i ∈ (multiplicationPreimageArc hR J.halfOpen k).closedHull.carrier then 1 else 0) := by
    simp only [FiniteLaw.real, Finset.mul_sum]
    exact Finset.sum_comm
  calc
    _ ≤ p.real (fun i => ∑ k ∈ multiplicationArcLevels R I.halfOpen J.halfOpen,
        if x i ∈ (multiplicationPreimageArc hR J.halfOpen k).closedHull.carrier then (1 : ℝ) else 0) :=
      p.real_mono (fun i => multiplication_closed_arc_indicator_le hR I J (x i))
    _ = _ := hsum
    _ ≤ ∑ _k ∈ multiplicationArcLevels R I.halfOpen J.halfOpen, (J.length / R + ε) :=
      Finset.sum_le_sum fun k _ => hdisc (multiplicationPreimageArc hR J.halfOpen k).closedHull
    _ = ((multiplicationArcLevels R I.halfOpen J.halfOpen).card : ℝ) * (J.length / R + ε) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_multiplicationArcLevels_le R I.halfOpen J.halfOpen)
      (add_nonneg (div_nonneg J.length_nonneg (Nat.cast_nonneg R)) hε)

/-- Paper: `b:sp-lowerdraw`, equal arc lengths give the exact main term and piece-count error. -/
theorem multiplication_equal_arcs_probability_le {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (x : ι → UnitAddCircle) {R : ℕ} (hR : 0 < R)
    (I J : ArcSet) {Δ ε : ℝ} (hI : I.length = Δ) (hJ : J.length = Δ) (hε : 0 ≤ ε)
    (hdisc : ∀ A : ArcSet, p.real (fun i => if x i ∈ A.carrier then 1 else 0) ≤ A.length + ε) :
    p.real (fun i => if x i ∈ I.carrier ∧ R • x i ∈ J.carrier then 1 else 0) ≤
      (Δ + 2 / (R : ℝ)) * Δ + ((R : ℝ) * Δ + 2) * ε := by
  have hh := multiplication_closed_arc_probability_le p x hR I J hε hdisc
  rw [hI, hJ] at hh
  convert hh using 1
  have hRR : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp

end GelfondSarnak
