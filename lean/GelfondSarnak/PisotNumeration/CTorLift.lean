import GelfondSarnak.PisotNumeration.CTorEndo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Canonical lifts and measure transfer between `𝕋^ι` and `ℝ^ι`

Tools for the measure estimates in `c:window-reading` (the paper):

* `ctorLift b`: the measurable lift `𝕋^ι → ∏ (b_i, b_i + 1]`;
* `ctorTor_volume_lift_preimage`: `vol(lift⁻¹ S) ≤ λ(S)` for every `S ⊆ ℝ^ι`;
* `ctorTor_mp_preimage_le`: the outer bound `μ(f⁻¹ s) ≤ ν(s)` for measure-preserving `f`;
* `ctorTor_volume_phys_le`: `λ{y ∈ box : phys y ∈ S'} ≤ λ(S')` (a shear of determinant `1`);
* `ctorTor_volume_affine_le`: `λ{s : αs + c ∈ B} ≤ λ(B)` for `|α| ≥ 1`;
* `ctorTor_exists_small_rep`: a point at circle distance `≤ s` is a translate by a real `|Δ| ≤ s`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

section Lift

variable {ι : Type*} [Fintype ι]

/-- The canonical lift of a torus point into the box `∏ (b_i, b_i + 1]`. -/
def ctorLift (b : ι → ℝ) (x : UnitAddTorus ι) : ι → ℝ :=
  fun i => ((AddCircle.equivIoc 1 (b i) (x i) : Set.Ioc (b i) (b i + 1)) : ℝ)

omit [Fintype ι] in
theorem ctorTor_proj_lift (b : ι → ℝ) (x : UnitAddTorus ι) : ctorProj (ctorLift b x) = x := by
  funext i
  exact AddCircle.coe_equivIoc

omit [Fintype ι] in
theorem ctorTor_lift_mem (b : ι → ℝ) (x : UnitAddTorus ι) (i : ι) :
    ctorLift b x i ∈ Set.Ioc (b i) (b i + 1) :=
  (AddCircle.equivIoc 1 (b i) (x i)).2

omit [Fintype ι] in
theorem ctorTor_lift_proj (b : ι → ℝ) {y : ι → ℝ} (hy : ∀ i, y i ∈ Set.Ioc (b i) (b i + 1)) :
    ctorLift b (ctorProj y) = y := by
  funext i
  exact AddCircle.equivIoc_coe_of_mem (hy i)

omit [Fintype ι] in
theorem ctorTor_lift_measurable (b : ι → ℝ) : Measurable (ctorLift b) := by
  refine Measurable.of_eval fun i => ?_
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc 1 (b i)).measurable.comp (measurable_pi_apply i))

/-- The projection `ℝ^ι → 𝕋^ι` is measure preserving from Lebesgue measure on a unit cube. -/
theorem ctorTor_proj_measurePreserving (b : ι → ℝ) :
    MeasurePreserving (ctorProj (ι := ι))
      (Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Ioc (b i) (b i + 1))) volume :=
  measurePreserving_pi _ _ fun i => AddCircle.measurePreserving_mk 1 (b i)

/-- Outer bound for measure-preserving maps, for arbitrary sets. -/
theorem ctorTor_mp_preimage_le {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} {f : α → γ} (hf : MeasurePreserving f μ ν) (s : Set γ) :
    μ (f ⁻¹' s) ≤ ν s := by
  calc μ (f ⁻¹' s) ≤ μ (f ⁻¹' toMeasurable ν s) := measure_mono (Set.preimage_mono
        (subset_toMeasurable ν s))
    _ = ν (toMeasurable ν s) := hf.measure_preimage (measurableSet_toMeasurable ν s).nullMeasurableSet
    _ = ν s := measure_toMeasurable s

/-- `vol(lift⁻¹ S) ≤ λ(S)` for every `S ⊆ ℝ^ι`. -/
theorem ctorTor_volume_lift_preimage (b : ι → ℝ) (S : Set (ι → ℝ)) :
    volume (ctorLift b ⁻¹' S) ≤ volume S := by
  set cube : Set (ι → ℝ) := Set.univ.pi fun i => Set.Ioc (b i) (b i + 1) with hcube
  set T := toMeasurable volume S
  have hT : MeasurableSet (ctorLift b ⁻¹' T) :=
    ctorTor_lift_measurable b (measurableSet_toMeasurable _ _)
  have hmp := ctorTor_proj_measurePreserving b
  rw [← Measure.restrict_pi_pi] at hmp
  calc volume (ctorLift b ⁻¹' S) ≤ volume (ctorLift b ⁻¹' T) :=
        measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
    _ = ((Measure.pi fun _ => (volume : Measure ℝ)).restrict cube)
          (ctorProj ⁻¹' (ctorLift b ⁻¹' T)) := (hmp.measure_preimage hT.nullMeasurableSet).symm
    _ = (Measure.pi fun _ => (volume : Measure ℝ)) (ctorProj ⁻¹' (ctorLift b ⁻¹' T) ∩ cube) :=
        Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    _ ≤ (Measure.pi fun _ => (volume : Measure ℝ)) T := by
        refine measure_mono fun y hy => ?_
        obtain ⟨h1, h2⟩ := hy
        simp only [Set.mem_preimage] at h1
        rwa [ctorTor_lift_proj b (fun i => by simpa [cube] using h2 i)] at h1
    _ = volume S := measure_toMeasurable S

end Lift

/-- A point at circle distance `≤ s` from another is its translate by a real `|Δ| ≤ s`. -/
theorem ctorTor_exists_small_rep (z : UnitAddCircle) : ∃ t : ℝ, (t : UnitAddCircle) = z ∧ |t| = ‖z‖ := by
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨t₀ - round t₀, ?_, ?_⟩
  · have h0 : (((round t₀ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round t₀, by simp⟩
    rw [AddCircle.coe_sub, h0, sub_zero]
  · exact (UnitAddCircle.norm_eq).symm

/-- Coordinatewise circle distance `≤ s` gives a real displacement of size `≤ s`. -/
theorem ctorTor_exists_small_disp {ι : Type*} {q q' : UnitAddTorus ι} {s : ℝ}
    (h : ∀ i, dist (q' i) (q i) ≤ s) :
    ∃ Δ : ι → ℝ, (∀ i, |Δ i| ≤ s) ∧ q' = q + ctorProj Δ := by
  choose Δ hΔ1 hΔ2 using fun i => ctorTor_exists_small_rep (q' i - q i)
  refine ⟨Δ, fun i => ?_, ?_⟩
  · rw [hΔ2, ← dist_eq_norm]; exact h i
  · funext i
    simp only [Pi.add_apply, ctorProj, hΔ1]
    abel

/-- `λ{s : αs + c ∈ B} ≤ λ(B)` for `|α| ≥ 1`. -/
theorem ctorTor_volume_affine_le {α : ℝ} (hα : 1 ≤ |α|) (c : ℝ) (B : Set ℝ) :
    volume {s : ℝ | α * s + c ∈ B} ≤ volume B := by
  have hα0 : α ≠ 0 := by intro h; rw [h, abs_zero] at hα; linarith
  have : {s : ℝ | α * s + c ∈ B} = (fun s => α * s) ⁻¹' ((fun t => t + c) ⁻¹' B) := rfl
  rw [this, Real.volume_preimage_mul_left hα0, measure_preimage_add_right]
  have h1 : ENNReal.ofReal |α⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hα)
  calc ENNReal.ofReal |α⁻¹| * volume B ≤ 1 * volume B := by gcongr
    _ = volume B := one_mul _

section Shear

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `λ{y : |y_i − a_i| < ε, phys(y) ∈ S'} ≤ λ(S')` for `ε ≤ 1/2`: the shear
`y ↦ (phys y, y_1, …)` has determinant `1`. -/
theorem ctorTor_volume_phys_le (a : Fin (dimP β) → ℝ) {ε : ℝ} (hε : ε ≤ 1 / 2) (S' : Set ℝ) :
    volume {y : Fin (dimP β) → ℝ | (∀ i, |y i - a i| < ε) ∧ phys β y ∈ S'} ≤ volume S' := by
  classical
  have hdim : 0 < dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  set i0 : Fin (dimP β) := ⟨0, hdim⟩ with hi0
  set Mt : Matrix (Fin (dimP β)) (Fin (dimP β)) ℝ :=
    fun i j => if i = i0 then β ^ (j : ℕ) else if i = j then 1 else 0 with hMt
  have hMv0 : ∀ y, (Mt *ᵥ y) i0 = phys β y := by
    intro y
    simp only [Matrix.mulVec, dotProduct, hMt, if_true, phys]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hMv : ∀ y i, i ≠ i0 → (Mt *ᵥ y) i = y i := by
    intro y i hi
    simp only [Matrix.mulVec, dotProduct, hMt, if_neg hi, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hupper : Mt.BlockTriangular id := by
    intro i j hji
    simp only [id] at hji
    have hi : i ≠ i0 := by
      intro h
      rw [h] at hji
      exact absurd hji (by simp [Fin.lt_def, hi0])
    simp only [hMt, if_neg hi, if_neg (ne_of_gt hji)]
  have hdet : Mt.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i = i0
    · subst hi; simp [hMt, hi0]
    · simp [hMt, hi]
  set s : Fin (dimP β) → Set ℝ := fun i => if i = i0 then S' else Set.Ioo (a i - ε) (a i + ε)
  have hsub : {y : Fin (dimP β) → ℝ | (∀ i, |y i - a i| < ε) ∧ phys β y ∈ S'} ⊆
      (Matrix.toLin' Mt) ⁻¹' (Set.univ.pi s) := by
    rintro y ⟨hy, hp⟩
    simp only [Set.mem_preimage, Matrix.toLin'_apply, Set.mem_univ_pi]
    intro i
    by_cases hi : i = i0
    · subst hi; simp only [s, if_true]; rw [hMv0]; exact hp
    · simp only [s, if_neg hi]
      rw [hMv y i hi]
      have := abs_lt.1 (hy i)
      constructor <;> linarith
  have hdetL : LinearMap.det (Matrix.toLin' Mt) = 1 := by rw [LinearMap.det_toLin', hdet]
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_preimage_linearMap _ (by rw [hdetL]; norm_num), hdetL, inv_one, abs_one,
    ENNReal.ofReal_one, one_mul, volume_pi_pi]
  calc ∏ i, volume (s i) ≤ ∏ i, (if i = i0 then volume S' else 1) := by
        refine Finset.prod_le_prod' fun i _ => ?_
        by_cases hi : i = i0
        · simp [s, hi]
        · simp only [s, if_neg hi, Real.volume_Ioo]
          exact ENNReal.ofReal_le_one.2 (by linarith)
    _ = volume S' := by simp

end Shear

end GelfondSarnak.PisotNumeration
