module

public import GelfondSarnak.Local.WindowBoundary
public import GelfondSarnak.Carry.WindowModels

@[expose] public section

/-! # Actual digit windows on the circle and translation boundary errors -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The digit window evaluated at the canonical circle representative. -/
def circleWindow (q Q : ℕ) (w : ℕ → ℝ) (x : UnitAddCircle) : ℂ :=
  digitWindow q Q w (circleRepresentative x)

/-- The circle window agrees with every real lift. -/
@[simp] theorem circleWindow_coe (q Q : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    circleWindow q Q w (x : UnitAddCircle) = digitWindow q Q w x := by
  simp only [circleWindow, circleRepresentative_coe, digitWindow, windowReadout,
    Int.fract_fract]

/-- Every circle window has unit complex modulus. -/
@[simp] theorem norm_circleWindow (q Q : ℕ) (w : ℕ → ℝ) (x : UnitAddCircle) :
    ‖circleWindow q Q w x‖ = 1 := norm_digitWindow q Q w _

/-- The exact discontinuous circle window is measurable. -/
theorem measurable_circleWindow (q Q : ℕ) (w : ℕ → ℝ) :
    Measurable (circleWindow q Q w) :=
  (measurable_of_countable (digitCharacter q w)).comp
    ((measurable_windowReadout Q).comp measurable_circleRepresentative)

/-- The exact discontinuous circle window is Haar integrable. -/
theorem integrable_circleWindow (q Q : ℕ) (w : ℕ → ℝ) :
    Integrable (circleWindow q Q w) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_circleWindow q Q w).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => (norm_circleWindow q Q w x).le)

/-- Paper: lower elimination in b:local-window.
An actual changed circle window lies near an original grid boundary. -/
theorem changed_circleWindow_mem_boundary {Q : ℕ} (hQ : 0 < Q)
    (q : ℕ) (w : ℕ → ℝ) (x : UnitAddCircle) (shift : ℝ)
    (hchange : circleWindow q Q w x ≠ circleWindow q Q w (x + (shift : UnitAddCircle))) :
    x ∈ windowBoundary Q |shift| := by
  have hr : windowReadout Q (circleRepresentative x) ≠
      windowReadout Q (circleRepresentative x + shift) := by
    intro heq
    apply hchange
    rw [← coe_circleRepresentative x, ← AddCircle.coe_add]
    simp only [circleWindow_coe, digitWindow, heq]
  simpa only [coe_circleRepresentative] using
    changed_readout_mem_windowBoundary hQ (circleRepresentative x) shift hr

/-- Paper: lower elimination in b:local-window.
The translation error is supported on the original boundary set. -/
theorem norm_circleWindow_sub_translate_le {Q : ℕ} (hQ : 0 < Q)
    (q : ℕ) (w : ℕ → ℝ) (shift : ℝ) (x : UnitAddCircle) :
    ‖circleWindow q Q w x - circleWindow q Q w (x + (shift : UnitAddCircle))‖ ≤
      (windowBoundary Q |shift|).indicator (fun _ => (2 : ℝ)) x := by
  by_cases hx : x ∈ windowBoundary Q |shift|
  · rw [indicator_of_mem hx]
    calc
      _ ≤ ‖circleWindow q Q w x‖ +
          ‖circleWindow q Q w (x + (shift : UnitAddCircle))‖ := norm_sub_le _ _
      _ = 2 := by simp only [norm_circleWindow]; norm_num
  · rw [indicator_of_notMem hx]
    have heq : circleWindow q Q w x = circleWindow q Q w (x + (shift : UnitAddCircle)) := by
      by_contra hn
      exact hx (changed_circleWindow_mem_boundary hQ q w x shift hn)
    simp only [heq, sub_self, norm_zero, le_refl]

/-- Paper: lower elimination in b:local-window.
Haar translation costs at most four times the original number of grid points
times the real shift. The grid scale is never silently replaced. -/
theorem integral_norm_circleWindow_sub_translate_le {Q : ℕ} (hQ : 0 < Q)
    (q : ℕ) (w : ℕ → ℝ) (shift : ℝ) :
    (∫ x : UnitAddCircle,
      ‖circleWindow q Q w x - circleWindow q Q w (x + (shift : UnitAddCircle))‖) ≤
      4 * (Q : ℝ) * |shift| := by
  have hf := integrable_circleWindow q Q w
  have hb := measurable_windowBoundary Q |shift|
  calc
    _ ≤ ∫ x : UnitAddCircle, (windowBoundary Q |shift|).indicator (fun _ => (2 : ℝ)) x := by
      apply integral_mono (hf.sub (hf.comp_add_right (shift : UnitAddCircle))).norm
        ((integrable_const (2 : ℝ)).indicator hb)
      exact norm_circleWindow_sub_translate_le hQ q w shift
    _ = volume.real (windowBoundary Q |shift|) * 2 := by
      rw [integral_indicator hb, setIntegral_const]
      simp only [smul_eq_mul, measureReal_def]
    _ ≤ (2 * (Q : ℝ) * |shift|) * 2 :=
      mul_le_mul_of_nonneg_right (volume_windowBoundary_le Q (abs_nonneg shift)) (by norm_num)
    _ = _ := by ring

end GelfondSarnak.Local
