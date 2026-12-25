import GelfondSarnak.Spectral.MatrixTorus
import GelfondSarnak.SpectralGap.GapWord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverse-fibre averages on the letter torus

Paper: e:overlap-lemma. For a nonsingular integral matrix `A`, a measurable section of the
torus endomorphism is obtained by lifting to the half-open unit cube and applying `A⁻¹`. The
inverse-fibre average is the average over the finite kernel at that section. It is measurable,
preserves Haar integrals, has the covering form `P f (A u) = avg_k f (u + k)` and does not see
null sets at almost every point.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Set
open scoped BigOperators Matrix

variable {d : ℕ}

/-- The letter torus. -/
abbrev GapT (d : ℕ) := Fin d → FrequencyCircle

instance gap_isAddHaar_circle : Measure.IsAddHaarMeasure circleHaar := by
  unfold circleHaar; infer_instance

instance gap_isAddHaar_torus (d : ℕ) : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
  unfold letterTorusHaar; infer_instance

/-- The lift to the half-open unit cube. -/
def gapLift (w : GapT d) : Fin d → ℝ := fun i => (AddCircle.equivIco (1 : ℝ) 0 (w i)).1

theorem measurable_gapLift : Measurable (gapLift (d := d)) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

theorem gapPi_gapLift (w : GapT d) : gapPi (gapLift w) = w := by
  funext i
  simp only [gapPi, gapLift]
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (w i)

theorem continuous_gapPi : Continuous (gapPi (d := d)) :=
  continuous_pi fun i => AddCircle.continuous_mk' 1 |>.comp (continuous_apply i)

theorem gapPi_sub (u v : Fin d → ℝ) : gapPi (u - v) = gapPi u - gapPi v := by
  funext a; simp [gapPi]

theorem gapPi_zero : gapPi (0 : Fin d → ℝ) = 0 := by funext a; simp [gapPi]

/-- The real matrix of an integral matrix. -/
def gapRealMat (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ := A.map (Int.cast)

theorem integerTorusHom_gapPi (A : Matrix (Fin d) (Fin d) ℤ) (y : Fin d → ℝ) :
    integerTorusHom A (gapPi y) = gapPi (gapRealMat A *ᵥ y) := by
  funext i
  simp only [integerTorusHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gapPi, gapRealMat,
    Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hsum : ∀ (s : Finset (Fin d)) (g : Fin d → ℝ),
      ((∑ j ∈ s, g j : ℝ) : AddCircle (1 : ℝ)) = ∑ j ∈ s, (g j : AddCircle (1 : ℝ)) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCircle.coe_add, ih]
  rw [hsum]
  congr 1; funext j
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem gapRealMat_det (A : Matrix (Fin d) (Fin d) ℤ) :
    (gapRealMat A).det = (A.det : ℝ) := by
  have h := (Int.castRingHom ℝ).map_det A
  rw [RingHom.mapMatrix_apply] at h
  simpa [gapRealMat] using h.symm

/-- The measurable section. -/
def gapSec (A : Matrix (Fin d) (Fin d) ℤ) (w : GapT d) : GapT d :=
  gapPi ((gapRealMat A)⁻¹ *ᵥ gapLift w)

theorem measurable_gapSec (A : Matrix (Fin d) (Fin d) ℤ) : Measurable (gapSec A) :=
  continuous_gapPi.measurable.comp
    ((Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp measurable_gapLift)

theorem integerTorusHom_gapSec (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) (w : GapT d) :
    integerTorusHom A (gapSec A w) = w := by
  have hu : IsUnit (gapRealMat A).det := by
    rw [gapRealMat_det]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hdet)
  rw [gapSec, integerTorusHom_gapPi, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec, gapPi_gapLift]

/-- The finite kernel. -/
def gapKer (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) : Finset (GapT d) :=
  (finite_integerTorusHom_ker A hdet).toFinset

theorem mem_gapKer {A : Matrix (Fin d) (Fin d) ℤ} {hdet : A.det ≠ 0} {k : GapT d} :
    k ∈ gapKer A hdet ↔ integerTorusHom A k = 0 := by
  simp [gapKer]

theorem gapKer_card_pos (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) :
    0 < (gapKer A hdet).card :=
  Finset.card_pos.2 ⟨0, mem_gapKer.2 (map_zero _)⟩

/-- Translation by a kernel element permutes the kernel. -/
theorem gap_sum_ker_add {W : Type*} [AddCommMonoid W] (A : Matrix (Fin d) (Fin d) ℤ)
    (hdet : A.det ≠ 0) (f : GapT d → W) {k₀ : GapT d} (hk₀ : k₀ ∈ gapKer A hdet) :
    ∑ k ∈ gapKer A hdet, f (k₀ + k) = ∑ k ∈ gapKer A hdet, f k := by
  apply Finset.sum_nbij' (fun k => k₀ + k) (fun k => -k₀ + k)
  · intro k hk; rw [mem_gapKer] at *; rw [map_add, hk, hk₀, add_zero]
  · intro k hk; rw [mem_gapKer] at *; rw [map_add, hk, map_neg, hk₀]; simp
  · intro k _; simp
  · intro k _; simp
  · intro k _; rfl

/-- The inverse-fibre average. -/
def gapFib {W : Type*} [AddCommGroup W] [Module ℝ W] (A : Matrix (Fin d) (Fin d) ℤ)
    (hdet : A.det ≠ 0) (f : GapT d → W) (w : GapT d) : W :=
  ((gapKer A hdet).card : ℝ)⁻¹ • ∑ k ∈ gapKer A hdet, f (gapSec A w + k)

section Alg

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (A : Matrix (Fin d) (Fin d) ℤ)
  (hdet : A.det ≠ 0)

/-- Paper: e:overlap-lemma. The covering form of the inverse-fibre average. -/
theorem gapFib_cover (f : GapT d → W) (u : GapT d) :
    gapFib A hdet f (integerTorusHom A u) =
      ((gapKer A hdet).card : ℝ)⁻¹ • ∑ k ∈ gapKer A hdet, f (u + k) := by
  rw [gapFib]
  congr 1
  have hk : gapSec A (integerTorusHom A u) - u ∈ gapKer A hdet := by
    rw [mem_gapKer, map_sub, integerTorusHom_gapSec A hdet, sub_self]
  have := gap_sum_ker_add A hdet (fun k => f (u + k)) hk
  rw [← this]
  apply Finset.sum_congr rfl; intro k _; congr 1; abel

theorem gapFib_linear {W' : Type*} [AddCommGroup W'] [Module ℝ W'] (ℓ : W →ₗ[ℝ] W')
    (f : GapT d → W) (w : GapT d) : ℓ (gapFib A hdet f w) = gapFib A hdet (fun u => ℓ (f u)) w := by
  simp [gapFib, map_sum]

theorem gapFib_add (f g : GapT d → W) (w : GapT d) :
    gapFib A hdet (f + g) w = gapFib A hdet f w + gapFib A hdet g w := by
  simp [gapFib, Finset.sum_add_distrib, smul_add]

theorem gapFib_smul (c : ℝ) (f : GapT d → W) (w : GapT d) :
    gapFib A hdet (c • f) w = c • gapFib A hdet f w := by
  simp [gapFib, Finset.smul_sum, smul_comm c]

theorem gapFib_const (x : W) (w : GapT d) : gapFib A hdet (fun _ => x) w = x := by
  simp only [gapFib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast (gapKer_card_pos A hdet).ne'), one_smul]

end Alg

theorem gapFib_nonneg (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) {f : GapT d → ℝ}
    (hf : ∀ u, 0 ≤ f u) (w : GapT d) : 0 ≤ gapFib A hdet f w := by
  unfold gapFib
  exact smul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hf _)

theorem gapFib_mono (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) {f g : GapT d → ℝ}
    (hfg : ∀ u, f u ≤ g u) (w : GapT d) : gapFib A hdet f w ≤ gapFib A hdet g w := by
  unfold gapFib
  exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun k _ => hfg _) (by positivity)

theorem gapFib_le_sup (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) {f : GapT d → ℝ}
    {c : ℝ} (hf : ∀ u, f u ≤ c) (w : GapT d) : gapFib A hdet f w ≤ c := by
  have := gapFib_mono A hdet hf w
  rwa [gapFib_const] at this

theorem stronglyMeasurable_gapFib {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) {f : GapT d → W}
    (hf : StronglyMeasurable f) : StronglyMeasurable (gapFib A hdet f) := by
  unfold gapFib
  refine StronglyMeasurable.const_smul ?_ _
  refine Finset.stronglyMeasurable_fun_sum (f := fun k w => f (gapSec A w + k)) _ fun k _ => ?_
  exact hf.comp_measurable ((measurable_gapSec A).add measurable_const)

theorem measurePreserving_integerTorusHom (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) :
    MeasurePreserving (integerTorusHom A) (letterTorusHaar d) (letterTorusHaar d) :=
  integerTorusHom_measurePreserving A hdet

/-- Paper: e:overlap-lemma. Inverse-fibre averaging preserves Haar integrals. -/
theorem integral_gapFib {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) {f : GapT d → W}
    (hf : StronglyMeasurable f) (hfi : Integrable f (letterTorusHaar d)) :
    ∫ w, gapFib A hdet f w ∂letterTorusHaar d = ∫ u, f u ∂letterTorusHaar d := by
  have hmp := measurePreserving_integerTorusHom A hdet
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable
    ((stronglyMeasurable_gapFib A hdet hf).aestronglyMeasurable)]
  simp_rw [gapFib_cover A hdet]
  rw [integral_smul, integral_finset_sum _ fun k _ => ?_]
  · simp_rw [integral_add_right_eq_self (μ := letterTorusHaar d) f]
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (gapKer_card_pos A hdet).ne'), one_smul]
  · exact hfi.comp_add_right k

/-- Almost every point has its whole fibre outside a given null set. -/
theorem gap_ae_fib (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) {N : Set (GapT d)}
    (hN : letterTorusHaar d N = 0) :
    ∀ᵐ w ∂letterTorusHaar d, ∀ k ∈ gapKer A hdet, gapSec A w + k ∉ N := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  have hmp := measurePreserving_integerTorusHom A hdet
  rw [ae_iff]
  push Not
  have hsub : {w | ∃ k ∈ gapKer A hdet, gapSec A w + k ∈ N} ⊆
      ⋃ k ∈ gapKer A hdet, (fun w => gapSec A w + k) ⁻¹' N' := by
    rintro w ⟨k, hk, hw⟩
    exact mem_iUnion₂.2 ⟨k, hk, hNN' hw⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff (gapKer A hdet).countable_toSet).2 ?_)
  intro k hk
  have hmeas : MeasurableSet ((fun w => gapSec A w + k) ⁻¹' N') :=
    ((measurable_gapSec A).add measurable_const) hN'm
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet]
  have hsub2 : integerTorusHom A ⁻¹' ((fun w => gapSec A w + k) ⁻¹' N') ⊆
      ⋃ j ∈ gapKer A hdet, (fun u => u + j) ⁻¹' N' := by
    intro u hu
    simp only [mem_preimage] at hu
    have hj : gapSec A (integerTorusHom A u) - u + k ∈ gapKer A hdet := by
      rw [mem_gapKer, map_add, map_sub, integerTorusHom_gapSec A hdet, sub_self, zero_add,
        mem_gapKer.1 hk]
    refine mem_iUnion₂.2 ⟨_, hj, ?_⟩
    simp only [mem_preimage]
    convert hu using 1; abel
  refine measure_mono_null hsub2 ((measure_biUnion_null_iff (gapKer A hdet).countable_toSet).2 ?_)
  intro j _
  rw [measure_preimage_add_right]
  exact hN'0

/-- Null sets pull back to null sets. -/
theorem gap_ae_comp (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) {p : GapT d → Prop}
    (hp : ∀ᵐ w ∂letterTorusHaar d, p w) :
    ∀ᵐ u ∂letterTorusHaar d, p (integerTorusHom A u) :=
  (measurePreserving_integerTorusHom A hdet).quasiMeasurePreserving.ae hp

/-- The fibre of a product of matrices is parametrized by pairs of kernel elements. -/
theorem gap_sum_fib_mul {W : Type*} [AddCommMonoid W] (A B : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hAB : (A * B).det ≠ 0) (w : GapT d) (F : GapT d → W) :
    ∑ k ∈ gapKer (A * B) hAB, F (gapSec (A * B) w + k) =
      ∑ p ∈ gapKer A hA ×ˢ gapKer B hB, F (gapSec B (gapSec A w + p.1) + p.2) := by
  classical
  set s := gapSec (d := d)
  set Φ : GapT d × GapT d → GapT d := fun p => s B (s A w + p.1) + p.2 with hΦ
  have hAB' : ∀ u, integerTorusHom (A * B) u = integerTorusHom A (integerTorusHom B u) :=
    integerTorusHom_mul A B
  have hBΦ : ∀ p : GapT d × GapT d, p.2 ∈ gapKer B hB →
      integerTorusHom B (Φ p) = s A w + p.1 := by
    intro p hp
    simp only [hΦ, map_add, mem_gapKer.1 hp, add_zero]
    exact integerTorusHom_gapSec B hB _
  change ∑ k ∈ gapKer (A * B) hAB, F (s (A * B) w + k) = ∑ p ∈ gapKer A hA ×ˢ gapKer B hB, F (Φ p)
  apply Finset.sum_nbij'
    (fun k => (integerTorusHom B (s (A * B) w + k) - s A w,
      s (A * B) w + k - s B (integerTorusHom B (s (A * B) w + k))))
    (fun p => Φ p - s (A * B) w)
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_product, mem_gapKer] at hk ⊢
    refine ⟨?_, ?_⟩
    · rw [map_sub, ← hAB', map_add, hk, add_zero, integerTorusHom_gapSec _ hAB,
        integerTorusHom_gapSec _ hA, sub_self]
    · rw [map_sub, integerTorusHom_gapSec _ hB, sub_self]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp ⊢
    rw [mem_gapKer, map_sub, hAB', hBΦ p hp.2, map_add,
      integerTorusHom_gapSec _ hA, mem_gapKer.1 hp.1, add_zero,
      integerTorusHom_gapSec _ hAB, sub_self]
  · intro k _
    simp only [hΦ]
    abel_nf
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp
    simp only [add_sub_cancel, hBΦ p hp.2]
    ext1
    · simp
    · simp only [hΦ]; abel
  · intro k _
    simp only [hΦ]
    congr 1
    abel_nf

/-- Paper: e:overlap-lemma. Inverse-fibre averages compose. -/
theorem gapFib_mul {W : Type*} [AddCommGroup W] [Module ℝ W] (A B : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hAB : (A * B).det ≠ 0) (f : GapT d → W) (w : GapT d) :
    gapFib (A * B) hAB f w = gapFib A hA (gapFib B hB f) w := by
  have hcard : (gapKer (A * B) hAB).card = (gapKer A hA).card * (gapKer B hB).card := by
    rw [← Finset.card_product]
    have := gap_sum_fib_mul A B hA hB hAB w (fun _ => (1 : ℕ))
    simpa using this
  rw [gapFib, gap_sum_fib_mul A B hA hB hAB w f, hcard, Finset.sum_product]
  simp only [gapFib, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl; intro k₁ _
  apply Finset.sum_congr rfl; intro k _
  congr 1
  push_cast
  rw [mul_inv]

end GelfondSarnak.Spectral
