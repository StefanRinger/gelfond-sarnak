import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Defs

/-!
# Isomorphism of measure-preserving systems

`MeasurablyIsomorphic` is reflexive, symmetric and transitive, and passes to all iterates outside
one null set. For probability measures it agrees with the textbook definition by an equivariant
measure-preserving bijection between invariant measurable sets of full measure
(`measurablyIsomorphic_iff_exists_equiv`). Used for `cor:momo-models`.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter MeasureTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {κ : Measure Z} {T : X → X} {S : Y → Y} {R : Z → Z}

theorem MeasurablyIsomorphic.refl (μ : Measure X) (T : X → X) : MeasurablyIsomorphic μ T μ T :=
  ⟨id, id, MeasurePreserving.id μ, MeasurePreserving.id μ, Eventually.of_forall fun _ => rfl,
    Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl⟩

theorem MeasurablyIsomorphic.symm (hT : MeasurePreserving T μ μ)
    (h : MeasurablyIsomorphic μ T κ R) : MeasurablyIsomorphic κ R μ T := by
  obtain ⟨φ, ψ, hφ, hψ, h1, h2, h3⟩ := h
  refine ⟨ψ, φ, hψ, hφ, h2, h1, ?_⟩
  -- `ψ (R z) = ψ (R (φ (ψ z))) = ψ (φ (T (ψ z))) = T (ψ z)`
  filter_upwards [h2, hψ.quasiMeasurePreserving.ae h3,
    hψ.quasiMeasurePreserving.ae (hT.quasiMeasurePreserving.ae h1)] with z hz1 hz2 hz3
  rw [← hz3, hz2, hz1]

theorem MeasurablyIsomorphic.trans (h : MeasurablyIsomorphic μ T ν S)
    (h' : MeasurablyIsomorphic ν S κ R) : MeasurablyIsomorphic μ T κ R := by
  obtain ⟨φ, ψ, hφ, hψ, h1, h2, h3⟩ := h
  obtain ⟨φ', ψ', hφ', hψ', h1', h2', h3'⟩ := h'
  refine ⟨φ' ∘ φ, ψ ∘ ψ', hφ'.comp hφ, hψ.comp hψ', ?_, ?_, ?_⟩
  · filter_upwards [h1, hφ.quasiMeasurePreserving.ae h1'] with x hx hx'
    simp only [Function.comp_apply, hx', hx]
  · filter_upwards [h2', hψ'.quasiMeasurePreserving.ae h2] with z hz hz'
    simp only [Function.comp_apply, hz', hz]
  · filter_upwards [h3, hφ.quasiMeasurePreserving.ae h3'] with x hx hx'
    simp only [Function.comp_apply, hx, hx']

omit [MeasurableSpace Y] in
/-- An almost everywhere equivariant map is equivariant for all iterates outside a null set. -/
theorem ae_iterate_equivariant (hT : MeasurePreserving T μ μ) {φ : X → Y}
    (h : ∀ᵐ x ∂μ, φ (T x) = S (φ x)) : ∀ᵐ x ∂μ, ∀ s : ℕ, φ (T^[s] x) = S^[s] (φ x) := by
  have hall : ∀ᵐ x ∂μ, ∀ s : ℕ, φ (T (T^[s] x)) = S (φ (T^[s] x)) :=
    ae_all_iff.mpr fun s => (hT.iterate s).quasiMeasurePreserving.ae h
  filter_upwards [hall] with x hx s
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', hx s, ih, Function.iterate_succ_apply']

/-- Textbook form of isomorphism: `(X, μ, T)` and `(Z, κ, R)` are isomorphic if and only if there
are measurable sets `A ⊆ X`, `B ⊆ Z` of full measure with `T A ⊆ A`, `R B ⊆ B` and a bimeasurable
measure-preserving bijection `e : A → B` with `e(T x) = R(e x)` for all `x ∈ A`. -/
theorem measurablyIsomorphic_iff_exists_equiv [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    (hT : MeasurePreserving T μ μ) :
    MeasurablyIsomorphic μ T κ R ↔
      ∃ (A : Set X) (B : Set Z) (hTA : ∀ x ∈ A, T x ∈ A) (_ : ∀ z ∈ B, R z ∈ B) (e : A ≃ᵐ B),
        MeasurableSet A ∧ MeasurableSet B ∧ μ Aᶜ = 0 ∧ κ Bᶜ = 0 ∧
          MeasurePreserving e (μ.comap Subtype.val) (κ.comap Subtype.val) ∧
          ∀ x : A, (e ⟨T x, hTA x x.2⟩ : Z) = R (e x) := by
  classical
  constructor
  · rintro ⟨φ, ψ, hφ, hψ, h1, h2, h3⟩
    -- measurable sets of full measure on which the identities hold everywhere
    obtain ⟨N₁, hN₁, hN₁m, hN₁0⟩ := exists_measurable_superset_of_null (ae_iff.mp (h1.and h3))
    obtain ⟨N₂, hN₂, hN₂m, hN₂0⟩ := exists_measurable_superset_of_null (ae_iff.mp h2)
    have k1 : ∀ x ∉ N₁, ψ (φ x) = x ∧ φ (T x) = R (φ x) := fun x hx => by
      by_contra h
      exact hx (hN₁ h)
    have k2 : ∀ z ∉ N₂, φ (ψ z) = z := fun z hz => by
      by_contra h
      exact hz (hN₂ h)
    let E : Set X := N₁ᶜ ∩ φ ⁻¹' N₂ᶜ
    have hEm : MeasurableSet E := hN₁m.compl.inter (hφ.measurable hN₂m.compl)
    have hE : ∀ᵐ x ∂μ, x ∈ E := by
      have a1 : ∀ᵐ x ∂μ, x ∉ N₁ := measure_eq_zero_iff_ae_notMem.mp hN₁0
      have a2 : ∀ᵐ z ∂κ, z ∉ N₂ := measure_eq_zero_iff_ae_notMem.mp hN₂0
      filter_upwards [a1, hφ.quasiMeasurePreserving.ae a2] with x hx1 hx2 using ⟨hx1, hx2⟩
    let A : Set X := ⋂ n : ℕ, T^[n] ⁻¹' E
    have hAm : MeasurableSet A :=
      MeasurableSet.iInter fun n => (hT.iterate n).measurable hEm
    have hA : ∀ᵐ x ∂μ, x ∈ A := by
      filter_upwards [ae_all_iff.mpr fun n => (hT.iterate n).quasiMeasurePreserving.ae hE]
        with x hx using Set.mem_iInter.mpr hx
    have hTA : ∀ x ∈ A, T x ∈ A := fun x hx => Set.mem_iInter.mpr fun n =>
      show T^[n] (T x) ∈ E from Function.iterate_succ_apply T n x ▸ Set.mem_iInter.mp hx (n + 1)
    have hAE : ∀ x ∈ A, x ∈ E := fun x hx => Set.mem_iInter.mp hx 0
    let B : Set Z := N₂ᶜ ∩ ψ ⁻¹' A
    have hBm : MeasurableSet B := hN₂m.compl.inter (hψ.measurable hAm)
    have hB : ∀ᵐ z ∂κ, z ∈ B := by
      have a2 : ∀ᵐ z ∂κ, z ∉ N₂ := measure_eq_zero_iff_ae_notMem.mp hN₂0
      filter_upwards [a2, hψ.quasiMeasurePreserving.ae hA] with z hz1 hz2 using ⟨hz1, hz2⟩
    have hφA : ∀ x ∈ A, φ x ∈ B := fun x hx =>
      ⟨(hAE x hx).2, show ψ (φ x) ∈ A from (k1 x (hAE x hx).1).1.symm ▸ hx⟩
    have hRB : ∀ z ∈ B, R z ∈ B := fun z hz => by
      have h4 := hφA _ (hTA _ hz.2)
      rwa [(k1 _ (hAE _ hz.2).1).2, k2 z hz.1] at h4
    let e : A ≃ᵐ B :=
      { toFun := fun x => ⟨φ x, hφA x x.2⟩
        invFun := fun z => ⟨ψ z, z.2.2⟩
        left_inv := fun x => Subtype.ext (k1 x (hAE x x.2).1).1
        right_inv := fun z => Subtype.ext (k2 z z.2.1)
        measurable_toFun := (hφ.measurable.comp measurable_subtype_coe).subtype_mk
        measurable_invFun := (hψ.measurable.comp measurable_subtype_coe).subtype_mk }
    refine ⟨A, B, hTA, hRB, e, hAm, hBm, ae_iff.mp hA, ae_iff.mp hB, ⟨e.measurable, ?_⟩,
      fun x => (k1 x (hAE x x.2).1).2⟩
    refine Measure.ext fun C hC => ?_
    rw [Measure.map_apply e.measurable hC, comap_subtype_coe_apply hAm,
      comap_subtype_coe_apply hBm, ← hφ.measure_preimage
        ((MeasurableEmbedding.subtype_coe hBm).measurableSet_image.mpr hC).nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [hA] with x hx
    refine propext ⟨?_, ?_⟩
    · rintro ⟨x', hx', rfl⟩
      exact ⟨e x', hx', rfl⟩
    · rintro ⟨z, hz, hzx⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      show e ⟨x, hx⟩ ∈ C
      have : e ⟨x, hx⟩ = z := Subtype.ext hzx.symm
      rwa [this]
  · rintro ⟨A, B, hTA, hRB, e, hAm, hBm, hA0, hB0, he, hequiv⟩
    have hA : ∀ᵐ x ∂μ, x ∈ A := hA0
    have hB : ∀ᵐ z ∂κ, z ∈ B := hB0
    obtain ⟨x₀, hx₀⟩ := hA.exists
    have hz₀ : (e ⟨x₀, hx₀⟩ : Z) ∈ B := (e ⟨x₀, hx₀⟩).2
    let φ : X → Z := fun x => if hx : x ∈ A then e ⟨x, hx⟩ else e ⟨x₀, hx₀⟩
    let ψ : Z → X := fun z => if hz : z ∈ B then e.symm ⟨z, hz⟩ else x₀
    have eφ : ∀ x (hx : x ∈ A), φ x = e ⟨x, hx⟩ := fun x hx => dite_eq_left hx
    have eψ : ∀ z (hz : z ∈ B), ψ z = e.symm ⟨z, hz⟩ := fun z hz => dite_eq_left hz
    have hφm : Measurable φ :=
      Measurable.dite (measurable_subtype_coe.comp e.measurable) measurable_const hAm
    have hψm : Measurable ψ :=
      Measurable.dite (measurable_subtype_coe.comp e.symm.measurable) measurable_const hBm
    have hφ : MeasurePreserving φ μ κ := by
      refine ⟨hφm, Measure.ext fun C hC => ?_⟩
      have h5 := he.measure_preimage (measurable_subtype_coe hC).nullMeasurableSet
      rw [comap_subtype_coe_apply hAm, comap_subtype_coe_apply hBm] at h5
      rw [Measure.map_apply hφm hC]
      calc μ (φ ⁻¹' C) = μ (Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' C))) := by
            refine measure_congr ?_
            filter_upwards [hA] with x hx
            refine propext ⟨fun h => ⟨⟨x, hx⟩, ?_, rfl⟩, ?_⟩
            · show (e ⟨x, hx⟩ : Z) ∈ C
              rw [← eφ x hx]
              exact h
            · rintro ⟨x', hx', rfl⟩
              show φ x' ∈ C
              rw [eφ x' x'.2]
              exact hx'
        _ = κ (Subtype.val '' ((Subtype.val : B → Z) ⁻¹' C)) := h5
        _ = κ C := by
            refine measure_congr ?_
            filter_upwards [hB] with z hz
            exact propext ⟨fun ⟨z', hz', hzz⟩ => hzz ▸ hz', fun h => ⟨⟨z, hz⟩, h, rfl⟩⟩
    have h1 : ∀ᵐ x ∂μ, ψ (φ x) = x := by
      filter_upwards [hA] with x hx
      rw [eφ x hx, eψ _ (e ⟨x, hx⟩).2]
      simp
    have h2 : ∀ᵐ z ∂κ, φ (ψ z) = z := by
      filter_upwards [hB] with z hz
      rw [eψ z hz, eφ _ (e.symm ⟨z, hz⟩).2]
      simp
    refine ⟨φ, ψ, hφ, ⟨hψm, ?_⟩, h1, h2, ?_⟩
    · rw [← hφ.map_eq, Measure.map_map hψm hφm]
      calc μ.map (ψ ∘ φ) = μ.map id := Measure.map_congr h1
        _ = μ := Measure.map_id
    · filter_upwards [hA] with x hx
      rw [eφ x hx, eφ _ (hTA x hx)]
      exact hequiv ⟨x, hx⟩

end GelfondSarnak.UniqueErgodicModels
