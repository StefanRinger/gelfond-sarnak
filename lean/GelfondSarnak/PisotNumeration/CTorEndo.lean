import GelfondSarnak.PisotNumeration.CTorStatement
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The torus endomorphism of `A` (Paper, `c:geometry`)

"In the basis `1, β, …, β^{d−1}`, the quotient `V = (ℝ × E)/𝓛` is `𝕋^d`, and `A` is an integral
surjective endomorphism with determinant of absolute value `N_β`."

* `ctorProj`: basic facts (additive, continuous, kernel `ℤ^ι`);
* `ctorEndo M`: an additive continuous endomorphism with `ctorEndo M (π y) = π(M y)`,
  `(ctorEndo M)^[e] = ctorEndo (M^e)`, acting on characters by `k ↦ kM` (`ctorTor_mFourier_endo`);
* for `det M ≠ 0` it is surjective and preserves the Haar probability `volume`
  (`ctorTor_endo_surjective`, `ctorTor_endo_measurePreserving`): the pushforward is a Haar
  probability measure (surjective continuous homomorphism of a compact group), hence `volume`;
* `ctor_endo_statement`: `CTorEndoStatement β`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Matrix

instance ctorTor_isProb_circle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

variable {ι : Type*}

theorem ctorProj_add (y z : ι → ℝ) : ctorProj (y + z) = ctorProj y + ctorProj z := by
  funext i; simp [ctorProj]

theorem ctorProj_sub (y z : ι → ℝ) : ctorProj (y - z) = ctorProj y - ctorProj z := by
  funext i; simp [ctorProj]

theorem ctorProj_zero : ctorProj (0 : ι → ℝ) = 0 := by
  funext i; simp [ctorProj]

theorem ctorProj_intVec (c : ι → ℤ) : ctorProj (fun i => (c i : ℝ)) = 0 := by
  funext i
  simp only [ctorProj, Pi.zero_apply]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨c i, by simp⟩

theorem ctorProj_continuous : Continuous (ctorProj (ι := ι)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

theorem ctorProj_surjective : Function.Surjective (ctorProj (ι := ι)) := by
  intro x
  refine ⟨fun i => (x i).out, ?_⟩
  funext i
  exact QuotientAddGroup.out_eq' (x i)

/-- Two lifts of the same torus point differ by an integer vector. -/
theorem ctorProj_eq_iff {y z : ι → ℝ} :
    ctorProj y = ctorProj z ↔ ∃ c : ι → ℤ, y = z + fun i => (c i : ℝ) := by
  constructor
  · intro h
    have : ∀ i, ∃ n : ℤ, y i - z i = n := by
      intro i
      have hi := congrFun h i
      simp only [ctorProj] at hi
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hi
      obtain ⟨n, hn⟩ := hi
      exact ⟨n, by simpa using hn.symm⟩
    choose c hc using this
    exact ⟨c, funext fun i => by simp only [Pi.add_apply]; linarith [hc i]⟩
  · rintro ⟨c, rfl⟩
    rw [ctorProj_add, ctorProj_intVec, add_zero]

theorem ctorProj_add_intVec (y : ι → ℝ) (c : ι → ℤ) :
    ctorProj (y + fun i => (c i : ℝ)) = ctorProj y :=
  ctorProj_eq_iff.2 ⟨c, rfl⟩

variable [Fintype ι]

/-! ### The endomorphism of an integer matrix -/

theorem ctorEndo_add (M : Matrix ι ι ℤ) (x z : UnitAddTorus ι) :
    ctorEndo M (x + z) = ctorEndo M x + ctorEndo M z := by
  funext i
  simp only [ctorEndo, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem ctorEndo_zero (M : Matrix ι ι ℤ) : ctorEndo M 0 = 0 := by
  funext i; simp [ctorEndo]

/-- `ctorEndo M` as an additive homomorphism. -/
def ctorEndoHom (M : Matrix ι ι ℤ) : UnitAddTorus ι →+ UnitAddTorus ι where
  toFun := ctorEndo M
  map_zero' := ctorEndo_zero M
  map_add' := ctorEndo_add M

theorem ctorEndo_continuous (M : Matrix ι ι ℤ) : Continuous (ctorEndo M) :=
  continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (continuous_zsmul (M i j)).comp (continuous_apply j)

theorem ctorEndo_proj (M : Matrix ι ι ℤ) (y : ι → ℝ) :
    ctorEndo M (ctorProj y) = ctorProj (M.map (Int.cast : ℤ → ℝ) *ᵥ y) := by
  funext i
  simp only [ctorEndo, ctorProj, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [show ((∑ j, ((M i j : ℤ) : ℝ) * y j : ℝ) : UnitAddCircle) =
      ∑ j, ((((M i j : ℤ) : ℝ) * y j : ℝ) : UnitAddCircle) from
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem ctorEndo_mul (M N : Matrix ι ι ℤ) (x : UnitAddTorus ι) [DecidableEq ι] :
    ctorEndo (M * N) x = ctorEndo M (ctorEndo N x) := by
  obtain ⟨y, rfl⟩ := ctorProj_surjective x
  rw [ctorEndo_proj, ctorEndo_proj, ctorEndo_proj, Matrix.mulVec_mulVec]
  congr 2
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem ctorEndo_one [DecidableEq ι] (x : UnitAddTorus ι) : ctorEndo (1 : Matrix ι ι ℤ) x = x := by
  obtain ⟨y, rfl⟩ := ctorProj_surjective x
  rw [ctorEndo_proj, Matrix.map_one (Int.cast : ℤ → ℝ) Int.cast_zero Int.cast_one,
    Matrix.one_mulVec]

theorem ctorEndo_iterate [DecidableEq ι] (M : Matrix ι ι ℤ) (e : ℕ) :
    (ctorEndo M)^[e] = ctorEndo (M ^ e) := by
  induction e with
  | zero => funext x; simp [ctorEndo_one]
  | succ e ih =>
    funext x
    rw [Function.iterate_succ_apply', ih, pow_succ', ctorEndo_mul]

/-- Characters at a lifted point: `e(k · y)`. -/
theorem ctorTor_mFourier_proj (k : ι → ℤ) (y : ι → ℝ) :
    mFourier k (ctorProj y) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * y i : ℝ) : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, ctorProj]
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [div_one]
  ring

/-- Characters: `e(k · Mx) = e((kM) · x)`. -/
theorem ctorTor_mFourier_endo (M : Matrix ι ι ℤ) (k : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier k (ctorEndo M x) = mFourier (Matrix.vecMul k M) x := by
  obtain ⟨y, rfl⟩ := ctorProj_surjective x
  rw [ctorEndo_proj, ctorTor_mFourier_proj, ctorTor_mFourier_proj]
  congr 3
  have h := Matrix.dotProduct_mulVec (fun i => (k i : ℝ)) (M.map (Int.cast : ℤ → ℝ)) y
  simp only [dotProduct] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  push_cast
  rfl

/-- A nonsingular integer matrix induces a surjective torus endomorphism. -/
theorem ctorTor_endo_surjective [DecidableEq ι] (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    Function.Surjective (ctorEndo M) := by
  intro x
  obtain ⟨y, rfl⟩ := ctorProj_surjective x
  set N := M.map (Int.cast : ℤ → ℝ) with hN
  have hdet : N.det ≠ 0 := by
    have := RingHom.map_det (Int.castRingHom ℝ) M
    rw [RingHom.mapMatrix_apply] at this
    rw [hN, show M.map (Int.cast : ℤ → ℝ) = M.map (Int.castRingHom ℝ) from rfl, ← this,
      eq_intCast]
    exact_mod_cast hM
  refine ⟨ctorProj (N⁻¹ *ᵥ y), ?_⟩
  rw [ctorEndo_proj, ← hN, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet),
    Matrix.one_mulVec]

/-- Paper: c:geometry. A nonsingular integer matrix induces a Haar-measure-preserving torus
endomorphism: the pushforward of `volume` is a Haar probability measure. -/
theorem ctorTor_endo_measurePreserving [DecidableEq ι] (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    MeasurePreserving (ctorEndo M) volume volume := by
  have hc := ctorEndo_continuous M
  refine ⟨hc.measurable, ?_⟩
  have : (Measure.map (ctorEndo M) volume).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume (ctorEndoHom M) hc (ctorTor_endo_surjective M hM)
      (by rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem ctorTor_endo_iterate_measurePreserving [DecidableEq ι] (M : Matrix ι ι ℤ)
    (hM : M.det ≠ 0) (e : ℕ) : MeasurePreserving ((ctorEndo M)^[e]) volume volume :=
  (ctorTor_endo_measurePreserving M hM).iterate e

/-! ### The endomorphism `A` -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ctorTor_calgA_det_ne_zero (hP : IsPisot β) : (calgA β).det ≠ 0 := by
  intro h
  have := calgA_det_natAbs (β := β)
  rw [h, Int.natAbs_zero] at this
  exact (calgNβ_pos (β := β) (by linarith [hP.2.1])).ne' this.symm

theorem ctorA_proj (y : Fin (dimP β) → ℝ) : ctorA β (ctorProj y) = ctorProj (Amul y) := by
  rw [ctorA, ctorEndo_proj, calgA_map_mulVec]

theorem ctorA_iterate_proj (j : ℕ) (y : Fin (dimP β) → ℝ) :
    (ctorA β)^[j] (ctorProj y) = ctorProj (Amul^[j] y) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, ctorA_proj, Function.iterate_succ_apply']

/-- Paper: c:geometry. `CTorEndoStatement`. -/
theorem ctor_endo_statement (hP : IsPisot β) : CTorEndoStatement β :=
  ⟨ctorEndo_continuous _, ctorTor_endo_surjective _ (ctorTor_calgA_det_ne_zero hP),
    ctorTor_endo_measurePreserving _ (ctorTor_calgA_det_ne_zero hP), ctorA_proj,
    fun k x => ctorTor_mFourier_endo _ k x⟩

end GelfondSarnak.PisotNumeration
