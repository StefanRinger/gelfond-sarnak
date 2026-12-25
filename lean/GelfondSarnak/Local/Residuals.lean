module

public import GelfondSarnak.Local.CircleWindow
public import GelfondSarnak.Selection.ClosedMultiplicationGeometry
public import GelfondSarnak.Drawing.ArcTranslation

@[expose] public section

/-! # Removing arbitrary small residuals at the original grid scale -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set Metric
open scoped BigOperators

namespace GelfondSarnak.Local

/-- A closed metric ball is covered by its exact closed lifted arc. -/
theorem closedBall_subset_arcHull (center radius : ℝ) :
    closedBall (center : UnitAddCircle) radius ⊆ closedArcHull (center - radius) (2 * radius) := by
  intro x hx
  have hnorm : circleNorm (circleRepresentative x - center) ≤ radius := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, circleNorm, AddCircle.coe_sub,
      coe_circleRepresentative] using hx
  simpa only [coe_circleRepresentative] using
    circleNorm_sub_mem_closedArcHull (circleRepresentative x) center radius hnorm

/-- Paper: lower elimination in b:local-window.
Original arc discrepancy bounds each closed boundary neighborhood, including atoms. -/
theorem finite_boundary_ball_probability {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (u : ι → UnitAddCircle) (center : ℝ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    (hdisc : ∀ A : ArcSet,
      p.real (fun i => if u i ∈ A.carrier then 1 else 0) ≤ A.length + ε) :
    p.real (fun i => if u i ∈ closedBall (center : UnitAddCircle) δ then 1 else 0) ≤ 2 * δ + ε := by
  let A : CircleArc := ⟨center - δ, 2 * δ, by positivity, by linarith⟩
  apply (p.real_mono (g := fun i => if u i ∈ A.closedHull.carrier then 1 else 0) ?_).trans
    (hdisc A.closedHull)
  intro i
  by_cases hi : u i ∈ closedBall (center : UnitAddCircle) δ
  · have hm : u i ∈ A.closedHull.carrier := closedBall_subset_arcHull center δ hi
    simp only [hi, hm, ite_true, le_refl]
  · simp only [hi, ite_false]
    split_ifs <;> norm_num

theorem windowBoundary_mono (Q : ℕ) {δ δ' : ℝ} (h : δ ≤ δ') :
    windowBoundary Q δ ⊆ windowBoundary Q δ' := by
  intro x hx
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨a, (closedBall_subset_closedBall h) ha⟩

/-- Paper: lower elimination in b:local-window.
The original Q boundaries have total sample mass at most Q(2δ+ε). -/
theorem finite_windowBoundary_probability {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (u : ι → UnitAddCircle) (Q : ℕ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    (hdisc : ∀ A : ArcSet,
      p.real (fun i => if u i ∈ A.carrier then 1 else 0) ≤ A.length + ε) :
    p.real (fun i => if u i ∈ windowBoundary Q δ then 1 else 0) ≤ (Q : ℝ) * (2 * δ + ε) := by
  have hpoint (i : ι) : (if u i ∈ windowBoundary Q δ then (1 : ℝ) else 0) ≤
      ∑ a : Fin Q, if u i ∈ closedBall (((a.val : ℝ) / Q : ℝ) : UnitAddCircle) δ then 1 else 0 := by
    by_cases hi : u i ∈ windowBoundary Q δ
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hi
      rw [ite_eq_left hi]
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun b : Fin Q => if u i ∈ closedBall (((b.val : ℝ) / Q : ℝ) : UnitAddCircle) δ then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
      simpa only [ite_eq_left ha] using h
    · rw [ite_eq_right hi]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  calc
    _ ≤ p.real (fun i => ∑ a : Fin Q,
        if u i ∈ closedBall (((a.val : ℝ) / Q : ℝ) : UnitAddCircle) δ then 1 else 0) :=
      p.real_mono hpoint
    _ = ∑ a : Fin Q, p.real (fun i =>
        if u i ∈ closedBall (((a.val : ℝ) / Q : ℝ) : UnitAddCircle) δ then 1 else 0) := p.real_sum _
    _ ≤ ∑ _a : Fin Q, (2 * δ + ε) := Finset.sum_le_sum (fun a _ =>
      finite_boundary_ball_probability p u ((a.val : ℝ) / Q) hδ hhalf hdisc)
    _ = _ := by simp; ring

/-- Paper: lower elimination in b:local-window.
Arbitrary point-dependent residuals have the original linear boundary cost. -/
theorem expected_norm_window_residual_le {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (u : ι → UnitAddCircle) {Q : ℕ} (hQ : 0 < Q)
    (q : ℕ) (w : ℕ → ℝ) (residual : ι → ℝ) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) (hresidual : ∀ i, |residual i| ≤ δ)
    (hdisc : ∀ A : ArcSet,
      p.real (fun i => if u i ∈ A.carrier then 1 else 0) ≤ A.length + ε) :
    p.real (fun i => ‖circleWindow q Q w (u i) -
      circleWindow q Q w (u i + (residual i : UnitAddCircle))‖) ≤
        2 * (Q : ℝ) * (2 * δ + ε) := by
  calc
    _ ≤ p.real (fun i => 2 * (if u i ∈ windowBoundary Q δ then 1 else 0)) := by
      apply p.real_mono
      intro i
      have h := norm_circleWindow_sub_translate_le hQ q w (residual i) (u i)
      apply h.trans
      by_cases hi : u i ∈ windowBoundary Q |residual i|
      · have hm := windowBoundary_mono Q (hresidual i) hi
        simp only [indicator_of_mem hi, ite_eq_left hm, mul_one, le_refl]
      · simp only [indicator_of_notMem hi]
        split_ifs <;> norm_num
    _ = 2 * p.real (fun i => if u i ∈ windowBoundary Q δ then 1 else 0) := p.real_const_mul _ _
    _ ≤ 2 * ((Q : ℝ) * (2 * δ + ε)) :=
      mul_le_mul_of_nonneg_left (finite_windowBoundary_probability p u Q hδ hhalf hdisc) (by norm_num)
    _ = _ := by ring

end GelfondSarnak.Local
