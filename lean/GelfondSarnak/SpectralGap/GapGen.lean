import GelfondSarnak.SpectralGap.GapFibre
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant

/-!
# Generic small perturbations avoid countably many null sets

Paper: e:overlap (choice of a generic base point). Preimages of Haar-null subsets of the letter
torus under the covering map `y ↦ z0 + gapPi y` are Lebesgue-null, and so are their preimages under
invertible linear maps. Hence a point in any open box avoids countably many such sets.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Set
open scoped Matrix

variable {d : ℕ}

theorem gapGen_circle_volume : (volume : Measure FrequencyCircle) = circleHaar := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]; rfl

/-- The unit cube `(0,1]^d`. -/
def gapGenBox (d : ℕ) : Set (Fin d → ℝ) := Set.pi univ fun _ => Ioc (0 : ℝ) (0 + 1)

theorem gapGen_measurePreserving :
    MeasurePreserving (gapPi (d := d)) (volume.restrict (gapGenBox d)) (letterTorusHaar d) := by
  have h := measurePreserving_pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Ioc 0 (0 + 1)))
    (fun _ : Fin d => (volume : Measure FrequencyCircle))
    (fun _ => AddCircle.measurePreserving_mk (1 : ℝ) 0)
  have h1 : Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Ioc 0 (0 + 1))) =
      volume.restrict (gapGenBox d) := by
    rw [gapGenBox, ← Measure.restrict_pi_pi]; rfl
  have h2 : Measure.pi (fun _ : Fin d => (volume : Measure FrequencyCircle)) = letterTorusHaar d := by
    rw [letterTorusHaar, gapGen_circle_volume]
  rw [h1, h2] at h
  exact h

theorem gapPi_add_intCast (y : Fin d → ℝ) (k : Fin d → ℤ) :
    gapPi (y + fun i => (k i : ℝ)) = gapPi y := by
  funext i
  simp only [gapPi, Pi.add_apply, AddCircle.coe_add]
  have : ((k i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨k i, by simp⟩
  rw [this, add_zero]

/-- Preimages of Haar-null sets under the covering map are Lebesgue-null. -/
theorem gapGen_preimage_null {N : Set (GapT d)} (hN : letterTorusHaar d N = 0) :
    volume (gapPi ⁻¹' N) = 0 := by
  have h0 : volume (gapPi ⁻¹' N ∩ gapGenBox d) = 0 := by
    have := gapGen_measurePreserving.quasiMeasurePreserving.preimage_null hN
    rwa [Measure.restrict_apply' ?_] at this
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hsub : gapPi ⁻¹' N ⊆ ⋃ k : Fin d → ℤ,
      (fun y => y + fun i => (k i : ℝ)) ⁻¹' (gapPi ⁻¹' N ∩ gapGenBox d) := by
    intro y hy
    refine mem_iUnion.2 ⟨fun i => 1 - ⌈y i⌉, ?_⟩
    refine ⟨?_, ?_⟩
    · show gapPi _ ∈ N
      rw [gapPi_add_intCast]; exact hy
    · intro i _
      simp only [Pi.add_apply, Int.cast_sub, Int.cast_one, zero_add, mem_Ioc]
      constructor
      · linarith [Int.ceil_lt_add_one (y i)]
      · linarith [Int.le_ceil (y i)]
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [measure_preimage_add_right]; exact h0

/-- Paper: e:overlap (choice of a generic base point). Generic small perturbations avoid countably
many null sets. -/
theorem gap_generic {d : ℕ} (z0 : GapT d) (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ n, IsUnit (A n)) (N : ℕ → Set (GapT d)) (hN : ∀ n, letterTorusHaar d (N n) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Fin d → ℝ, (∀ i, |y i| < ε) ∧ ∀ n, z0 + gapPi (A n *ᵥ y) ∉ N n := by
  have hbad : ∀ n, volume ((fun y => z0 + gapPi (A n *ᵥ y)) ⁻¹' N n) = 0 := by
    intro n
    have h1 : letterTorusHaar d ((fun w => z0 + w) ⁻¹' N n) = 0 := by
      rw [measure_preimage_add]; exact hN n
    have h2 := gapGen_preimage_null h1
    have hdet : LinearMap.det (Matrix.toLin' (A n)) ≠ 0 := by
      rw [LinearMap.det_toLin']
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (hA n)).ne_zero
    have h3 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin d → ℝ)) hdet
      (gapPi ⁻¹' ((fun w => z0 + w) ⁻¹' N n))
    rw [h2, mul_zero] at h3
    convert h3 using 2
    ext y; simp [Matrix.toLin'_apply]
  have hU : volume (⋃ n, (fun y => z0 + gapPi (A n *ᵥ y)) ⁻¹' N n) = 0 :=
    measure_iUnion_null hbad
  have hpos : 0 < volume (Metric.ball (0 : Fin d → ℝ) ε) := Metric.measure_ball_pos _ _ hε
  obtain ⟨y, hyB, hyU⟩ : ∃ y ∈ Metric.ball (0 : Fin d → ℝ) ε,
      y ∉ ⋃ n, (fun y => z0 + gapPi (A n *ᵥ y)) ⁻¹' N n := by
    by_contra hcon
    push Not at hcon
    have := measure_mono_null hcon hU
    exact hpos.ne' this
  refine ⟨y, fun i => ?_, fun n hn => hyU (mem_iUnion.2 ⟨n, hn⟩)⟩
  rw [ball_pi _ hε] at hyB
  have := hyB i (mem_univ _)
  simpa [Metric.mem_ball, Real.dist_eq] using this

end GelfondSarnak.Spectral
