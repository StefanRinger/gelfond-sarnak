import GelfondSarnak.MorphicInputs.SpectralVectors

/-!
# Proof of the Lebesgue decomposition of spectral measures of an isometry

This file proves the standard statement `LebesgueSpectralDecomposition`
(`MorphicInputs/SpectralStandard.lean`) through the Wold decomposition of the isometry
(Sz.-Nagy–Foiaş–Bercovici–Kérchy, Theorem I.1.1):

* the unitary part `H_u = ⋂_n Uⁿ H` is closed, `U` maps it onto itself, and its orthogonal
  complement is invariant (`unitaryPart`);
* every vector orthogonal to all `Uⁿ W`, `W = (U H)ᗮ`, lies in `H_u`; the vectors `Uⁿ w`,
  `w ∈ W`, have spectral measure `‖w‖² · Lebesgue`, so `H_uᗮ` consists of absolutely continuous
  vectors (`orth_unitaryPart_le_acSubmodule`);
* on `H_u` the isometry is unitary (`unitaryEquiv`), and there the decomposition into
  absolutely continuous and singular vectors and their orthogonality are proved with
  trigonometric polynomials (`MorphicInputs/SpectralVectors.lean`).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open MeasureTheory Filter Topology Finset GelfondSarnak.Morphic
open scoped InnerProductSpace ComplexConjugate ENNReal

section Wold

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H)

/-- The unitary part `⋂_n Uⁿ H` of the Wold decomposition. -/
def unitaryPart : Submodule ℂ H := ⨅ n : ℕ, LinearMap.range (U.toLinearMap ^ n)

theorem mem_unitaryPart {x : H} : x ∈ unitaryPart U ↔ ∀ n : ℕ, ∃ y, (⇑U)^[n] y = x := by
  simp only [unitaryPart, Submodule.mem_iInf, LinearMap.mem_range, Module.End.pow_apply,
    LinearIsometry.coe_toLinearMap]

theorem isClosed_unitaryPart [CompleteSpace H] : IsClosed (unitaryPart U : Set H) := by
  have : (unitaryPart U : Set H) = ⋂ n : ℕ, Set.range ⇑(U ^ n) := by
    ext x
    simp only [SetLike.mem_coe, mem_unitaryPart, Set.mem_iInter, Set.mem_range,
      LinearIsometry.coe_pow]
  rw [this]
  exact isClosed_iInter fun n => (U ^ n).isometry.isClosedEmbedding.isClosed_range

theorem map_mem_unitaryPart {x : H} (hx : x ∈ unitaryPart U) : U x ∈ unitaryPart U := by
  rw [mem_unitaryPart] at hx ⊢
  intro n
  obtain ⟨y, hy⟩ := hx n
  exact ⟨U y, by rw [← hy, ← Function.iterate_succ_apply, Function.iterate_succ_apply']⟩

theorem iterate_mem_unitaryPart {x : H} (hx : x ∈ unitaryPart U) (n : ℕ) :
    (⇑U)^[n] x ∈ unitaryPart U := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact map_mem_unitaryPart U ih

theorem exists_preimage_unitaryPart {x : H} (hx : x ∈ unitaryPart U) :
    ∃ y ∈ unitaryPart U, U y = x := by
  rw [mem_unitaryPart] at hx
  obtain ⟨y, hy⟩ := hx 1
  have hy' : U y = x := by simpa using hy
  refine ⟨y, ?_, hy'⟩
  rw [mem_unitaryPart]
  intro n
  obtain ⟨z, hz⟩ := hx (n + 1)
  refine ⟨z, U.injective ?_⟩
  rw [← Function.iterate_succ_apply' (⇑U) n z, hz, hy']

theorem map_mem_unitaryPart_orth {x : H} (hx : x ∈ (unitaryPart U)ᗮ) :
    U x ∈ (unitaryPart U)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro z hz
  obtain ⟨y, hy, rfl⟩ := exists_preimage_unitaryPart U hz
  rw [LinearIsometry.inner_map_map]
  exact hx y hy

theorem iterate_mem_unitaryPart_orth {x : H} (hx : x ∈ (unitaryPart U)ᗮ) (n : ℕ) :
    (⇑U)^[n] x ∈ (unitaryPart U)ᗮ := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact map_mem_unitaryPart_orth U ih

/-- Spectral measures add over the Wold decomposition. -/
theorem specMeas_add_unitaryPart {u w : H} (hu : u ∈ unitaryPart U)
    (hw : w ∈ (unitaryPart U)ᗮ) : specMeas U (u + w) = specMeas U u + specMeas U w :=
  specMeas_add_of_orth U
    (fun n => Submodule.inner_right_of_mem_orthogonal hu (iterate_mem_unitaryPart_orth U hw n))
    (fun n => Submodule.inner_left_of_mem_orthogonal (iterate_mem_unitaryPart U hu n) hw)

/-- The orbit of a wandering vector `w ⟂ U H` has spectral measure `‖w‖² · Lebesgue`. -/
theorem isSpectralMeasure_wandering {w : H} (hw : w ∈ (LinearMap.range U.toLinearMap)ᗮ)
    (n : ℕ) : IsSpectralMeasure U ((⇑U)^[n] w)
      (ENNReal.ofReal (‖w‖ ^ 2) • (volume : Measure Circle1)) := by
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top, fun m => ?_⟩
  rw [integral_smul_measure, integral_fourier_circle, ENNReal.toReal_ofReal (by positivity),
    ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
    inner_iterate_iterate_same]
  rcases m with _ | k
  · simp only [Nat.cast_zero, if_true, Function.iterate_zero, id_eq,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.real_smul, mul_one]
    norm_cast
  · have hmem : (⇑U)^[k + 1] w ∈ LinearMap.range U.toLinearMap := by
      rw [Function.iterate_succ_apply']
      exact ⟨_, rfl⟩
    rw [Submodule.inner_left_of_mem_orthogonal hmem hw]
    have hk : (k : ℤ) + 1 ≠ 0 := by omega
    simp [hk]

/-- Every vector orthogonal to all `Uⁿ W` lies in the unitary part. -/
theorem mem_unitaryPart_of_orth_wandering [CompleteSpace H] {y : H}
    (hy : ∀ n : ℕ, ∀ w ∈ (LinearMap.range U.toLinearMap)ᗮ, ⟪(⇑U)^[n] w, y⟫_ℂ = 0) :
    y ∈ unitaryPart U := by
  have hR : IsClosed (LinearMap.range U.toLinearMap : Set H) := by
    have : (LinearMap.range U.toLinearMap : Set H) = Set.range ⇑U := by
      ext x
      simp
    rw [this]
    exact U.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace (LinearMap.range U.toLinearMap) := hR.completeSpace_coe
  rw [mem_unitaryPart]
  intro N
  induction N with
  | zero => exact ⟨y, rfl⟩
  | succ N ih =>
    obtain ⟨h, rfl⟩ := ih
    obtain ⟨r, hr, w, hw, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range U.toLinearMap) h
    have h0 := hy N w hw
    rw [inner_iterate_iterate_same, inner_add_right,
      Submodule.inner_left_of_mem_orthogonal hr hw, zero_add] at h0
    have hw0 : w = 0 := inner_self_eq_zero.1 h0
    obtain ⟨r', rfl⟩ := hr
    refine ⟨r', ?_⟩
    rw [hw0, add_zero, Function.iterate_succ_apply]
    rfl

/-- The orthogonal complement of the unitary part consists of absolutely continuous vectors. -/
theorem orth_unitaryPart_le_acSubmodule [CompleteSpace H] :
    (unitaryPart U)ᗮ ≤ acSubmodule U := by
  set S : Set H := ⋃ n : ℕ, (⇑U)^[n] '' ((LinearMap.range U.toLinearMap)ᗮ : Set H) with hS
  have h1 : (Submodule.span ℂ S)ᗮ ≤ unitaryPart U := by
    intro y hy
    refine mem_unitaryPart_of_orth_wandering U fun n w hw => ?_
    rw [Submodule.mem_orthogonal] at hy
    exact hy _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨n, w, hw, rfl⟩))
  have h2 : Submodule.span ℂ S ≤ acSubmodule U := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨n, rfl⟩, w, hw, rfl⟩
    show specMeas U _ ≪ volume
    rw [← eq_specMeas U (isSpectralMeasure_wandering U hw n)]
    exact Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.refl _) _
  calc (unitaryPart U)ᗮ ≤ (Submodule.span ℂ S)ᗮᗮ := Submodule.orthogonal_le h1
    _ = (Submodule.span ℂ S).topologicalClosure := Submodule.orthogonal_orthogonal_eq_closure _
    _ ≤ acSubmodule U :=
        Submodule.topologicalClosure_minimal _ h2 (isClosed_acSubmodule U)

/-- The restriction of `U` to its unitary part. -/
def unitaryRestrict : unitaryPart U →ₗᵢ[ℂ] unitaryPart U where
  toFun x := ⟨U x, map_mem_unitaryPart U x.2⟩
  map_add' x y := by
    ext
    simp
  map_smul' c x := by
    ext
    simp
  norm_map' x := by
    simp

/-- On its unitary part the isometry is unitary. -/
def unitaryEquiv : unitaryPart U ≃ₗᵢ[ℂ] unitaryPart U :=
  LinearIsometryEquiv.ofSurjective (unitaryRestrict U) fun y => by
    obtain ⟨x, hx, hxy⟩ := exists_preimage_unitaryPart U y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem coe_iterate_unitaryEquiv (x : unitaryPart U) (n : ℕ) :
    (((⇑(unitaryEquiv U).toLinearIsometry)^[n] x : unitaryPart U) : H) = (⇑U)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    rfl

/-- Spectral measures on the unitary part are those in `H`. -/
theorem specMeas_unitaryEquiv (x : unitaryPart U) :
    specMeas (unitaryEquiv U).toLinearIsometry x = specMeas U x := by
  apply eq_specMeas
  refine ⟨inferInstance, fun n => ?_⟩
  rw [(specMeas_spec _ x).2 n, Submodule.coe_inner, coe_iterate_unitaryEquiv]

end Wold

/-- Proof of `LebesgueSpectralDecomposition` (sources in
`MorphicInputs/SpectralStandard.lean`): Wold decomposition, absolutely continuous spectrum of
the shift part, and the decomposition and orthogonality on the unitary part. -/
theorem lebesgueSpectralDecomposition_holds : LebesgueSpectralDecomposition := by
  intro H _ _ _ U
  have hHuc : IsClosed (unitaryPart U : Set H) := isClosed_unitaryPart U
  have : CompleteSpace (unitaryPart U) := hHuc.completeSpace_coe
  have horth : ∀ w ∈ (unitaryPart U)ᗮ, specMeas U w ≪ volume := fun w hw =>
    orth_unitaryPart_le_acSubmodule U hw
  constructor
  · intro v
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := unitaryPart U) v
    obtain ⟨a', s', hdec, ha', hs'⟩ := exists_ac_singular_decomp (unitaryEquiv U) ⟨u, hu⟩
    rw [specMeas_unitaryEquiv] at ha' hs'
    refine ⟨(a' : H) + w, (s' : H), ?_, ?_, ?_⟩
    · have h := congrArg Subtype.val hdec
      simp only [Submodule.coe_add] at h
      rw [h]
      abel
    · rw [hasACSpectrum_iff]
      exact (acSubmodule U).add_mem ha' (horth w hw)
    · rw [hasSingularSpectrum_iff]
      exact hs'
  · intro a s ha hs
    rw [hasACSpectrum_iff] at ha
    rw [hasSingularSpectrum_iff] at hs
    obtain ⟨au, hau, aw, haw, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := unitaryPart U) a
    obtain ⟨su, hsu, sw, hsw, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := unitaryPart U) s
    have hsd := specMeas_add_unitaryPart U hsu hsw
    have had := specMeas_add_unitaryPart U hau haw
    have hsw0 : sw = 0 := by
      have h1 : specMeas U sw ≤ specMeas U (su + sw) := by
        rw [hsd]
        exact Measure.le_add_left le_rfl
      have h3 : specMeas U sw = 0 :=
        Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular (horth sw hsw)
          (hs.mono h1 le_rfl)
      have h4 := specMeas_real_univ U sw
      rw [h3] at h4
      simp only [Measure.coe_zero, Pi.zero_apply, measureReal_def, ENNReal.toReal_zero] at h4
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4.symm)
    subst hsw0
    rw [add_zero] at hs ⊢
    have hau_ac : specMeas U au ≪ volume := by
      refine (Measure.absolutelyContinuous_of_le ?_).trans ha
      rw [had]
      exact Measure.le_add_right le_rfl
    have key := inner_eq_zero_of_ac_singular (unitaryEquiv U) (a := ⟨au, hau⟩) (s := ⟨su, hsu⟩)
      (by rw [specMeas_unitaryEquiv]; exact hau_ac) (by rw [specMeas_unitaryEquiv]; exact hs)
    rw [Submodule.coe_inner] at key
    rw [inner_add_left, key, Submodule.inner_left_of_mem_orthogonal hsu haw, zero_add]

end

end GelfondSarnak.MorphicInputs
