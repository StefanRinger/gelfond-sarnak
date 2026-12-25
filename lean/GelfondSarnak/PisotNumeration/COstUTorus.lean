import GelfondSarnak.PisotNumeration.CTorEndo

/-!
# Haar pushforward under a surjective rectangular torus homomorphism

Tool for the paper, c:ostrowski-resonance ("if `|S| ≤ s` and `(s_*, d_α) = 1`, the word law is
uniform"): for an integer matrix `M : κ × ι` whose rows are linearly independent over `ℝ`, the
affine map `x ↦ β + M x` pushes Haar measure on `𝕋^ι` to Haar measure on `𝕋^κ`. Hence, for
`1`-periodic measurable sets `E_j ⊆ ℝ`,

`|{x ∈ [0,1)^ι : β_j + (Mx)_j ∈ E_j for all j}| = ∏_j |E_j ∩ [0,1)|`  (`costu_volume_box`).

The pushforward is a Haar probability measure because `x ↦ Mx` is a continuous surjective
homomorphism of compact groups (the same argument as `ctorTor_endo_measurePreserving`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open MeasureTheory UnitAddTorus Matrix GelfondSarnak.PisotNumeration

variable {ι κ : Type*} [Fintype ι]

/-- The torus homomorphism `x ↦ Mx` of a rectangular integer matrix. -/
def costuHom (M : Matrix κ ι ℤ) : UnitAddTorus ι →+ UnitAddTorus κ where
  toFun x := fun j => ∑ l, M j l • x l
  map_zero' := by funext j; simp
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem costu_hom_continuous (M : Matrix κ ι ℤ) : Continuous (costuHom M) :=
  continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (continuous_zsmul (M i j)).comp (continuous_apply j)

theorem costu_hom_proj (M : Matrix κ ι ℤ) (y : ι → ℝ) :
    costuHom M (ctorProj y) = ctorProj (M.map (Int.cast : ℤ → ℝ) *ᵥ y) := by
  funext i
  change ∑ j, M i j • ((y j : ℝ) : UnitAddCircle) = _
  simp only [ctorProj, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [show ((∑ j, ((M i j : ℤ) : ℝ) * y j : ℝ) : UnitAddCircle) =
      ∑ j, ((((M i j : ℤ) : ℝ) * y j : ℝ) : UnitAddCircle) from
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

variable [Fintype κ]

/-- A real matrix with linearly independent rows is surjective (right inverse
`Mᵀ (M Mᵀ)⁻¹`). -/
theorem costu_mulVec_surjective [DecidableEq κ] (M : Matrix κ ι ℝ)
    (hM : ∀ v : κ → ℝ, v ᵥ* M = 0 → v = 0) : Function.Surjective M.mulVec := by
  have hinj : Function.Injective fun v => v ᵥ* (M * Mᵀ) := by
    intro v w hvw
    simp only at hvw
    have h0 : (v - w) ᵥ* (M * Mᵀ) = 0 := by rw [sub_vecMul, hvw, sub_self]
    rw [← vecMul_vecMul] at h0
    have h1 : ((v - w) ᵥ* M) ⬝ᵥ ((v - w) ᵥ* M) = 0 := by
      have e : ((v - w) ᵥ* M ᵥ* Mᵀ) ⬝ᵥ (v - w) = ((v - w) ᵥ* M) ⬝ᵥ ((v - w) ᵥ* M) := by
        rw [← dotProduct_mulVec, mulVec_transpose]
      rw [← e, h0, zero_dotProduct]
    exact sub_eq_zero.mp (hM _ (dotProduct_self_eq_zero.mp h1))
  obtain ⟨B, hB⟩ := isUnit_iff_exists_inv.mp (vecMul_injective_iff_isUnit.mp hinj)
  exact mulVec_surjective_iff_exists_right_inverse.mpr ⟨Mᵀ * B, by rw [← Matrix.mul_assoc, hB]⟩

theorem costu_hom_surjective (M : Matrix κ ι ℤ)
    (hM : ∀ v : κ → ℝ, v ᵥ* M.map (Int.cast : ℤ → ℝ) = 0 → v = 0) :
    Function.Surjective (costuHom M) := by
  classical
  intro x
  obtain ⟨y, rfl⟩ := ctorProj_surjective x
  obtain ⟨z, hz⟩ := costu_mulVec_surjective _ hM y
  exact ⟨ctorProj z, by rw [costu_hom_proj, hz]⟩

/-- A surjective rectangular torus homomorphism preserves the Haar probability measure. -/
theorem costu_hom_measurePreserving (M : Matrix κ ι ℤ)
    (hM : ∀ v : κ → ℝ, v ᵥ* M.map (Int.cast : ℤ → ℝ) = 0 → v = 0) :
    MeasurePreserving (costuHom M) volume volume := by
  have hc := costu_hom_continuous M
  refine ⟨hc.measurable, ?_⟩
  have : (Measure.map (costuHom M) volume).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume (costuHom M) hc (costu_hom_surjective M hM)
      (by rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-! ### Periodic sets -/

theorem costu_mem_add_int {E : Set ℝ} (hper : ∀ θ, θ + 1 ∈ E ↔ θ ∈ E) (θ : ℝ) (n : ℤ) :
    θ + n ∈ E ↔ θ ∈ E := by
  induction n using Int.induction_on generalizing θ with
  | zero => simp
  | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
  | pred n ih =>
    have e : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = θ + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [← hper, e, ih]

/-- The image of a `1`-periodic set on the circle. -/
def costuQ (E : Set ℝ) : Set UnitAddCircle := (fun θ : ℝ => (θ : UnitAddCircle)) '' E

theorem costu_mem_Q {E : Set ℝ} (hper : ∀ θ, θ + 1 ∈ E ↔ θ ∈ E) (θ : ℝ) :
    (θ : UnitAddCircle) ∈ costuQ E ↔ θ ∈ E := by
  constructor
  · rintro ⟨θ', hθ', he⟩
    change ((θ' : ℝ) : UnitAddCircle) = θ at he
    have : ((θ' - θ : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 this
    have : θ = θ' + ((-n : ℤ) : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hn
      push_cast; linarith
    rw [this, costu_mem_add_int hper]; exact hθ'
  · intro h; exact ⟨θ, h, rfl⟩

theorem costu_Q_measurable {E : Set ℝ} (hE : MeasurableSet E) : MeasurableSet (costuQ E) := by
  have hpre : ((fun θ : ℝ => (θ : UnitAddCircle)) ⁻¹' costuQ E) =
      ⋃ n : ℤ, (fun θ : ℝ => θ + n) ⁻¹' E := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨θ', hθ', he⟩
      change ((θ' : ℝ) : UnitAddCircle) = θ at he
      have : ((θ' - θ : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 this
      refine ⟨n, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hn
      have : θ + n = θ' := by linarith
      rw [this]; exact hθ'
    · rintro ⟨n, hn⟩
      refine ⟨θ + n, hn, ?_⟩
      simp
  change MeasurableSet ((fun θ : ℝ => (θ : UnitAddCircle)) ⁻¹' costuQ E)
  rw [hpre]
  exact MeasurableSet.iUnion fun n => (measurable_add_const (n : ℝ)) hE

theorem costu_volume_Q {E : Set ℝ} (hE : MeasurableSet E) (hper : ∀ θ, θ + 1 ∈ E ↔ θ ∈ E) :
    volume (costuQ E) = volume (E ∩ Set.Ico (0 : ℝ) 1) := by
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [← hmp.measure_preimage (costu_Q_measurable hE).nullMeasurableSet]
  have hpre : (QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' costuQ E = E := by
    ext θ; exact costu_mem_Q hper θ
  rw [hpre, Measure.restrict_apply' measurableSet_Ioc, zero_add]
  exact measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) Ico_ae_eq_Ioc.symm)

/-! ### The box volume -/

/-- `UnitAddTorus.lintegral_preimage` for the standard `volume` of `UnitAddCircle`. -/
theorem costu_lintegral_preimage {d : Type*} [Fintype d] (f : UnitAddTorus d → ENNReal)
    (a : d → ℝ) :
    ∫⁻ (x : UnitAddTorus d), f x =
      ∫⁻ (x : d → ℝ) in {x | ∀ (i : d), x i ∈ Set.Ioc (a i) (a i + 1)}, f fun i => ↑(x i) := by
  have h := UnitAddTorus.lintegral_preimage f a
  refine Eq.trans ?_ h
  congr 1
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  have := AddCircle.volume_eq_smul_haarAddCircle (T := 1)
  rw [ENNReal.ofReal_one, one_smul] at this
  exact this

/-- Paper: c:ostrowski-resonance (joint uniformity). For an integer matrix with linearly
independent real rows and `1`-periodic measurable sets `E_j`,
`|{x ∈ [0,1)^ι : β_j + (Mx)_j ∈ E_j ∀ j}| = ∏_j |E_j ∩ [0,1)|`. -/
theorem costu_volume_box (M : Matrix κ ι ℤ)
    (hM : ∀ v : κ → ℝ, v ᵥ* M.map (Int.cast : ℤ → ℝ) = 0 → v = 0) (β : κ → ℝ)
    (E : κ → Set ℝ) (hE : ∀ j, MeasurableSet (E j)) (hper : ∀ j θ, θ + 1 ∈ E j ↔ θ ∈ E j) :
    volume {x : ι → ℝ | (∀ l, x l ∈ Set.Ico (0 : ℝ) 1) ∧
        ∀ j, β j + ∑ l, (M j l : ℝ) * x l ∈ E j} =
      ∏ j, volume (E j ∩ Set.Ico (0 : ℝ) 1) := by
  set T : Set (UnitAddTorus κ) := Set.univ.pi fun j => costuQ (E j) with hT
  have hTm : MeasurableSet T := MeasurableSet.univ_pi fun j => costu_Q_measurable (hE j)
  set Φ : UnitAddTorus ι → UnitAddTorus κ := fun u => ctorProj β + costuHom M u with hΦ
  have hΦmp : MeasurePreserving Φ volume volume :=
    (measurePreserving_add_left volume (ctorProj β)).comp (costu_hom_measurePreserving M hM)
  have hΦx : ∀ x : ι → ℝ, Φ (ctorProj x) ∈ T ↔ ∀ j, β j + ∑ l, (M j l : ℝ) * x l ∈ E j := by
    intro x
    rw [hΦ]
    simp only [costu_hom_proj, ← ctorProj_add, hT, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    rw [show ctorProj (β + M.map (Int.cast : ℤ → ℝ) *ᵥ x) j =
      ((β j + ∑ l, (M j l : ℝ) * x l : ℝ) : UnitAddCircle) from rfl]
    exact costu_mem_Q (hper j) _
  have hset : {x : ι → ℝ | (∀ l, x l ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ j, β j + ∑ l, (M j l : ℝ) * x l ∈ E j} =
      (fun x => ctorProj x) ⁻¹' (Φ ⁻¹' T) ∩ Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi, hΦx]
    tauto
  have hmeas : MeasurableSet ((fun x : ι → ℝ => ctorProj x) ⁻¹' (Φ ⁻¹' T)) :=
    ctorProj_continuous.measurable (hΦmp.measurable hTm)
  rw [hset]
  have hae : (Set.univ.pi fun _ : ι => Set.Ico (0 : ℝ) 1) =ᵐ[volume]
      {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} := by
    have h1 := (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : ι => (volume : Measure ℝ))
      (f := (0 : ι → ℝ)) (g := fun _ => 1))
    have h2 := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : ι => (volume : Measure ℝ))
      (f := (0 : ι → ℝ)) (g := fun _ => 1))
    have h3 : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
        Set.univ.pi fun i => Set.Ioc ((0 : ι → ℝ) i) (1 : ℝ) := by
      ext x; simp
    rw [h3]
    exact h1.trans h2.symm
  rw [measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) hae),
    ← Measure.restrict_apply hmeas,
    ← lintegral_indicator_one hmeas]
  have hl := costu_lintegral_preimage ((Φ ⁻¹' T).indicator 1) (0 : ι → ℝ)
  refine (hl.symm.trans ?_ : _)
  rw [lintegral_indicator_one (hΦmp.measurable hTm)]
  refine (hΦmp.measure_preimage hTm.nullMeasurableSet).trans ?_
  rw [hT, volume_pi_pi]
  exact Finset.prod_congr rfl fun j _ => costu_volume_Q (hE j) (hper j)

end GelfondSarnak.PisotNumeration.COst
