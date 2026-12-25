module

public import GelfondSarnak.Fourier.ArcGeometry
public import GelfondSarnak.Differencing.FiniteLaw

@[expose] public section

/-! # Exact Haar comparison for finite arc step functions -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- A complex-valued half-open arc step, retaining both endpoint conventions. -/
def arcStep (I : CircleArc) (c : ℂ) : UnitAddCircle → ℂ :=
  I.toSet.indicator (fun _ => c)

theorem integrable_arcStep (I : CircleArc) (c : ℂ) : Integrable (arcStep I c) :=
  (integrable_const c).indicator I.measurableSet_toSet

/-- The Haar integral of an actual half-open arc step. -/
theorem integral_arcStep (I : CircleArc) (c : ℂ) :
    (∫ x, arcStep I c x) = (I.length : ℂ) * c := by
  rw [arcStep, integral_indicator I.measurableSet_toSet, setIntegral_const,
    measureReal_def, I.volume_toSet, ENNReal.toReal_ofReal I.length_nonneg]
  rfl

/-- A finite law evaluates the exact arc carrier, including its endpoint atoms. -/
theorem finite_average_arcStep {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (u : ι → UnitAddCircle) (I : CircleArc) (c : ℂ) :
    p.complex (fun i => arcStep I c (u i)) =
      (p.real (fun i => if u i ∈ I.toSet then 1 else 0) : ℂ) * c := by
  unfold FiniteLaw.complex FiniteLaw.real arcStep
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : u i ∈ I.toSet <;> simp [hi]

/-- Paper: lower elimination in b:local-window.
Haar replacement of one step costs exactly its amplitude times arc discrepancy. -/
theorem norm_average_arcStep_sub_integral_le {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (u : ι → UnitAddCircle) (I : CircleArc) (c : ℂ) {ε : ℝ}
    (h : |p.real (fun i => if u i ∈ I.toSet then 1 else 0) - I.length| ≤ ε) :
    ‖p.complex (fun i => arcStep I c (u i)) - ∫ x, arcStep I c x‖ ≤ ε * ‖c‖ := by
  rw [finite_average_arcStep, integral_arcStep, ← sub_mul, ← Complex.ofReal_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg c)

/-- Paper: lower elimination in b:local-window.
A finite arc expansion has error bounded by its total amplitude. -/
theorem finite_arc_steps_discrepancy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : FiniteLaw ι) (u : ι → UnitAddCircle) (I : κ → CircleArc) (c : κ → ℂ)
    {ε : ℝ} (h : ∀ j, |p.real (fun i => if u i ∈ (I j).toSet then 1 else 0) -
      (I j).length| ≤ ε) :
    ‖p.complex (fun i => ∑ j, arcStep (I j) (c j) (u i)) -
      ∫ x, ∑ j, arcStep (I j) (c j) x‖ ≤ ε * ∑ j, ‖c j‖ := by
  rw [p.complex_sum, integral_finsetSum]
  · rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, ‖p.complex (fun i => arcStep (I j) (c j) (u i)) -
          ∫ x, arcStep (I j) (c j) x‖ := norm_sum_le _ _
      _ ≤ ∑ j, ε * ‖c j‖ := Finset.sum_le_sum (fun j _ =>
        norm_average_arcStep_sub_integral_le p u (I j) (c j) (h j))
      _ = _ := (Finset.mul_sum _ _ _).symm
  · intro j _
    exact integrable_arcStep _ _

/-- Paper: lower elimination in b:local-window.
A concrete unit-bounded partition into n arcs costs at most n times discrepancy. -/
theorem represented_window_discrepancy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : FiniteLaw ι) (u : ι → UnitAddCircle) (f : UnitAddCircle → ℂ)
    (I : κ → CircleArc) (c : κ → ℂ) (hf : ∀ x, f x = ∑ j, arcStep (I j) (c j) x)
    (hc : ∀ j, ‖c j‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ A : ArcSet,
      |p.real (fun i => if u i ∈ A.carrier then 1 else 0) - A.length| ≤ ε) :
    ‖p.complex (fun i => f (u i)) - ∫ x, f x‖ ≤ (Fintype.card κ : ℝ) * ε := by
  have heq : f = fun x => ∑ j, arcStep (I j) (c j) x := funext hf
  rw [heq]
  apply (finite_arc_steps_discrepancy p u I c (fun j => h (I j).asArcSet)).trans
  calc
    ε * ∑ j, ‖c j‖ ≤ ε * ∑ _j : κ, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hc j)) hε
    _ = _ := by simp; ring

end GelfondSarnak.Local
