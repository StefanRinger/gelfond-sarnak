import GelfondSarnak.PisotNumeration.CLowFDir

/-!
# The offset law of the retained cube, with a dummy copy

Paper, c:pisot-lower-elimination (proof), interface with c:cube: the data mass `∑_ω mass(ω)`
is spread over the torus: the datum `ω` gets the piece `P_ω` (first lifted coordinate in an
interval of length `mass(ω)/S`, `S = ∑ mass`), and the offset law is
`μ = S ∑_ω (Haar|_{P_ω}) ∘ (u ↦ (c_ω, u))⁻¹`: the real copies get the offsets `c_ω` of the datum,
the dummy last copy the Haar point `u`, which determines the datum (`clowFDec`). Hence the
direction kernels may depend on the datum.

* `clowFPiece`, `clowFPiece_volume`, `clowFPiece_disjoint`;
* `clowFOffMeas`, `clowFOffMeas_apply`, `clowFOffMeas_univ`;
* `clowF_off_first` (the first copy has offset `0`), `clowF_off_copy` (the law of a real
  offset is the data mass), `clowF_off_dummy` (the dummy offset is `S` times Haar);
* `clowF_off_integral`: `∫ f dμ = ∑_ω mass(ω) X_ω` if `f(c_ω, u) = X_ω` on `P_ω`;
* `clowFDec`: the datum of a dummy offset, measurable, `= ω` on `P_ω`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Type} [Fintype Ω]

/-- The lower breakpoint of the piece of `ω`. -/
def clowFLo (mass : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω' ∈ univ.filter (fun ω' => Fintype.equivFin Ω ω' < Fintype.equivFin Ω ω), mass ω') /
    ∑ ω', mass ω'

/-- The upper breakpoint of the piece of `ω`. -/
def clowFHi (mass : Ω → ℝ) (ω : Ω) : ℝ := clowFLo mass ω + mass ω / ∑ ω', mass ω'

/-- The piece of `ω`: first lifted coordinate in `(lo, hi]`. -/
def clowFPiece (i₀ : ι) (mass : Ω → ℝ) (ω : Ω) : Set (UnitAddTorus ι) :=
  ctorLift 0 ⁻¹' Set.univ.pi fun l =>
    Set.Ioc (if l = i₀ then clowFLo mass ω else 0) (if l = i₀ then clowFHi mass ω else 1)

theorem clowFPiece_measurable (i₀ : ι) (mass : Ω → ℝ) (ω : Ω) :
    MeasurableSet (clowFPiece i₀ mass ω) :=
  ctorTor_lift_measurable 0 (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem clowF_sum_lt_add_le {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω) {ω ω' : Ω}
    (h : Fintype.equivFin Ω ω < Fintype.equivFin Ω ω') :
    ∑ x ∈ univ.filter (fun x => Fintype.equivFin Ω x < Fintype.equivFin Ω ω), mass x + mass ω ≤
      ∑ x ∈ univ.filter (fun x => Fintype.equivFin Ω x < Fintype.equivFin Ω ω'), mass x := by
  classical
  have hnot : ω ∉ univ.filter (fun x => Fintype.equivFin Ω x < Fintype.equivFin Ω ω) := by
    simp
  rw [add_comm, ← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hm x
  rw [Finset.mem_insert] at hx
  rw [Finset.mem_filter]
  rcases hx with rfl | hx
  · exact ⟨Finset.mem_univ _, h⟩
  · exact ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.1 hx).2 h⟩

theorem clowF_lo_nonneg {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω) (ω : Ω) : 0 ≤ clowFLo mass ω :=
  div_nonneg (Finset.sum_nonneg fun x _ => hm x) (Finset.sum_nonneg fun x _ => hm x)

theorem clowF_hi_le_one {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω) (hS : 0 < ∑ ω, mass ω)
    (ω : Ω) : clowFHi mass ω ≤ 1 := by
  classical
  unfold clowFHi clowFLo
  rw [← add_div, div_le_one hS]
  have hnot : ω ∉ univ.filter (fun x => Fintype.equivFin Ω x < Fintype.equivFin Ω ω) := by
    simp
  rw [add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hm x

theorem clowF_hi_le_lo {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω) (hS : 0 < ∑ ω, mass ω)
    {ω ω' : Ω} (h : Fintype.equivFin Ω ω < Fintype.equivFin Ω ω') :
    clowFHi mass ω ≤ clowFLo mass ω' := by
  unfold clowFHi clowFLo
  rw [← add_div]
  exact div_le_div_of_nonneg_right (clowF_sum_lt_add_le hm h) hS.le

theorem clowF_mem_piece_lift {i₀ : ι} {mass : Ω → ℝ} {ω : Ω} {u : UnitAddTorus ι}
    (hu : u ∈ clowFPiece i₀ mass ω) :
    clowFLo mass ω < ctorLift 0 u i₀ ∧ ctorLift 0 u i₀ ≤ clowFHi mass ω := by
  have := hu i₀ (Set.mem_univ _)
  simpa using this

theorem clowFPiece_disjoint {i₀ : ι} {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω)
    (hS : 0 < ∑ ω, mass ω) {ω ω' : Ω} (h : ω ≠ ω') :
    Disjoint (clowFPiece i₀ mass ω) (clowFPiece i₀ mass ω') := by
  rw [Set.disjoint_left]
  intro u hu hu'
  have h1 := clowF_mem_piece_lift hu
  have h2 := clowF_mem_piece_lift hu'
  have hne : Fintype.equivFin Ω ω ≠ Fintype.equivFin Ω ω' := fun he =>
    h ((Fintype.equivFin Ω).injective he)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := clowF_hi_le_lo hm hS hlt; linarith
  · have := clowF_hi_le_lo hm hS hlt; linarith

theorem clowF_mass_pos_of_mem {i₀ : ι} {mass : Ω → ℝ} (hS : 0 < ∑ ω, mass ω) {ω : Ω}
    {u : UnitAddTorus ι} (hu : u ∈ clowFPiece i₀ mass ω) : 0 < mass ω := by
  have h1 := clowF_mem_piece_lift hu
  have h2 : 0 < mass ω / ∑ ω, mass ω := by unfold clowFHi at h1; linarith
  exact (div_pos_iff_of_pos_right hS).1 h2

theorem clowFPiece_volume (i₀ : ι) {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω)
    (hS : 0 < ∑ ω, mass ω) (ω : Ω) :
    volume (clowFPiece i₀ mass ω) = ENNReal.ofReal (mass ω / ∑ ω', mass ω') := by
  have hlo := clowF_lo_nonneg hm ω
  have hhi := clowF_hi_le_one hm hS ω
  have hlh : clowFLo mass ω ≤ clowFHi mass ω := by
    unfold clowFHi; have := div_nonneg (hm ω) hS.le; linarith
  unfold clowFPiece
  rw [clow_volume_lift_preimage_eq (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
  · rw [Real.volume_pi_Ioc, ← ENNReal.ofReal_prod_of_nonneg fun l _ => by
      split_ifs <;> linarith]
    congr 1
    rw [Finset.prod_eq_single i₀ (fun l _ hl => by simp [hl]) (fun h => absurd (mem_univ _) h)]
    simp only [if_true]
    unfold clowFHi; ring
  · intro y hy
    simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ioc] at hy ⊢
    intro l
    obtain ⟨h1, h2⟩ := hy l
    split_ifs at h1 h2 <;> constructor <;> linarith

/-! ### The offset measure -/

/-- Appending the dummy offset. -/
def clowFSnoc {X : Type} {r : ℕ} (a : Fin r → X) (u : X) : Fin (r + 1) → X := Fin.snoc a u

theorem clowFSnoc_castSucc {X : Type} {r : ℕ} (a : Fin r → X) (u : X) (j : Fin r) :
    clowFSnoc a u j.castSucc = a j := Fin.snoc_castSucc (α := fun _ => X) _ _ _

theorem clowFSnoc_last {X : Type} {r : ℕ} (a : Fin r → X) (u : X) :
    clowFSnoc a u (Fin.last r) = u := Fin.snoc_last (α := fun _ => X) _ _

theorem clowFSnoc_embedding {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] {r : ℕ}
    (a : Fin r → X) : MeasurableEmbedding (clowFSnoc a) := by
  have hm : Measurable (clowFSnoc a) := by
    refine measurable_pi_iff.2 fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [clowFSnoc_last]; exact measurable_id
    · simp only [clowFSnoc_castSucc]; exact measurable_const
  refine MeasurableEmbedding.of_measurable_inverse hm ?_ (measurable_pi_apply (Fin.last r))
    fun u => clowFSnoc_last a u
  have hrange : Set.range (clowFSnoc a) = ⋂ j : Fin r, (fun c => c j.castSucc) ⁻¹' {a j} := by
    ext c
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩ j; exact clowFSnoc_castSucc a u j
    · intro h
      refine ⟨c (Fin.last r), ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact clowFSnoc_last a _
      · rw [clowFSnoc_castSucc, h j]
  rw [hrange]
  exact MeasurableSet.iInter fun j => measurableSet_singleton _ |>.preimage
    (measurable_pi_apply _)

/-- The offset measure: the data mass spread over the pieces, the dummy offset Haar. -/
def clowFOffMeas (i₀ : ι) (mass : Ω → ℝ) {r : ℕ} (cof : Ω → Fin r → UnitAddTorus ι) :
    Measure (Fin (r + 1) → UnitAddTorus ι) :=
  ∑ ω, ENNReal.ofReal (∑ ω', mass ω') •
    (volume.restrict (clowFPiece i₀ mass ω)).map (clowFSnoc (cof ω))

theorem clowFOffMeas_apply (i₀ : ι) (mass : Ω → ℝ) {r : ℕ} (cof : Ω → Fin r → UnitAddTorus ι)
    (A : Set (Fin (r + 1) → UnitAddTorus ι)) :
    clowFOffMeas i₀ mass cof A = ∑ ω, ENNReal.ofReal (∑ ω', mass ω') *
      volume (clowFSnoc (cof ω) ⁻¹' A ∩ clowFPiece i₀ mass ω) := by
  unfold clowFOffMeas
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.smul_apply, (clowFSnoc_embedding (cof ω)).map_apply,
    Measure.restrict_apply' (clowFPiece_measurable i₀ mass ω), smul_eq_mul]

theorem clowFOffMeas_univ (i₀ : ι) {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω)
    (hS : 0 < ∑ ω, mass ω) {r : ℕ} (cof : Ω → Fin r → UnitAddTorus ι) :
    clowFOffMeas i₀ mass cof Set.univ = ENNReal.ofReal (∑ ω, mass ω) := by
  rw [clowFOffMeas_apply]
  simp only [Set.preimage_univ, Set.univ_inter, clowFPiece_volume i₀ hm hS]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun ω _ => div_nonneg (hm ω) hS.le,
    ← Finset.sum_div, div_self hS.ne', ENNReal.ofReal_one, mul_one]

/-- The first copy has offset `0`. -/
theorem clowF_off_first (i₀ : ι) (mass : Ω → ℝ) {r : ℕ} (hr : 0 < r)
    (cof : Ω → Fin r → UnitAddTorus ι) (h0 : ∀ ω, cof ω ⟨0, hr⟩ = 0) :
    ∀ᵐ c ∂(clowFOffMeas i₀ mass cof), ∀ j : Fin (r + 1), j.val = 0 → c j = 0 := by
  rw [ae_iff, clowFOffMeas_apply]
  refine Finset.sum_eq_zero fun ω _ => ?_
  have hempty : clowFSnoc (cof ω) ⁻¹' {c | ¬ ∀ j : Fin (r + 1), j.val = 0 → c j = 0} = ∅ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    intro j hj
    have hj' : j = (⟨0, hr⟩ : Fin r).castSucc := Fin.ext hj
    rw [hj', clowFSnoc_castSucc, h0]
  rw [hempty, Set.empty_inter, measure_empty, mul_zero]

/-- The law of a real offset is the data mass. -/
theorem clowF_off_copy (i₀ : ι) {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω) (hS : 0 < ∑ ω, mass ω)
    {r : ℕ} (cof : Ω → Fin r → UnitAddTorus ι) (j : Fin r) (B : Set (UnitAddTorus ι)) :
    clowFOffMeas i₀ mass cof {c | c j.castSucc ∈ B} =
      ENNReal.ofReal (∑ ω, mass ω * B.indicator 1 (cof ω j)) := by
  rw [clowFOffMeas_apply, ENNReal.ofReal_sum_of_nonneg
    (f := fun ω => mass ω * B.indicator 1 (cof ω j)) fun ω _ =>
    mul_nonneg (hm ω) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : cof ω j ∈ B
  · have hpre : clowFSnoc (cof ω) ⁻¹' {c | c j.castSucc ∈ B} = Set.univ := by
      ext u; simp [clowFSnoc_castSucc, h]
    rw [hpre, Set.univ_inter, clowFPiece_volume i₀ hm hS, ← ENNReal.ofReal_mul hS.le,
      Set.indicator_of_mem h, Pi.one_apply, mul_one, mul_div_cancel₀ _ hS.ne']
  · have hpre : clowFSnoc (cof ω) ⁻¹' {c | c j.castSucc ∈ B} = ∅ := by
      ext u; simp [clowFSnoc_castSucc, h]
    rw [hpre, Set.empty_inter, measure_empty, mul_zero, Set.indicator_of_notMem h, mul_zero,
      ENNReal.ofReal_zero]

/-- The dummy offset is `S` times Haar measure (at most). -/
theorem clowF_off_dummy (i₀ : ι) {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω) (hS : 0 < ∑ ω, mass ω)
    {r : ℕ} (cof : Ω → Fin r → UnitAddTorus ι) {B : Set (UnitAddTorus ι)} (hB : MeasurableSet B) :
    clowFOffMeas i₀ mass cof {c | c (Fin.last r) ∈ B} ≤
      ENNReal.ofReal (∑ ω, mass ω) * volume B := by
  rw [clowFOffMeas_apply]
  have hpre : ∀ ω, clowFSnoc (cof ω) ⁻¹' {c | c (Fin.last r) ∈ B} = B := fun ω => by
    ext u; simp [clowFSnoc_last]
  simp only [hpre]
  rw [← Finset.mul_sum]
  gcongr
  calc ∑ ω, volume (B ∩ clowFPiece i₀ mass ω)
      = volume (⋃ ω, B ∩ clowFPiece i₀ mass ω) := by
        rw [measure_iUnion (fun ω ω' h => ((clowFPiece_disjoint hm hS h).mono
          Set.inter_subset_right Set.inter_subset_right))
          (fun ω => hB.inter (clowFPiece_measurable i₀ mass ω)), tsum_fintype]
    _ ≤ volume B := measure_mono (Set.iUnion_subset fun ω => Set.inter_subset_left)

/-- `∫ f dμ = ∑_ω mass(ω) X_ω` if `f(c_ω, u) = X_ω` on the piece `P_ω`. -/
theorem clowF_off_integral (i₀ : ι) {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω)
    (hS : 0 < ∑ ω, mass ω) {r : ℕ} (cof : Ω → Fin r → UnitAddTorus ι)
    (f : (Fin (r + 1) → UnitAddTorus ι) → ℝ) (X : Ω → ℝ)
    (hX : ∀ ω, ∀ u ∈ clowFPiece i₀ mass ω, f (clowFSnoc (cof ω) u) = X ω) :
    ∫ c, f c ∂(clowFOffMeas i₀ mass cof) = ∑ ω, mass ω * X ω := by
  have hae : ∀ ω, (fun u => f (clowFSnoc (cof ω) u)) =ᵐ[volume.restrict (clowFPiece i₀ mass ω)]
      fun _ => X ω := fun ω =>
    ae_restrict_of_forall_mem (clowFPiece_measurable i₀ mass ω) fun u hu => hX ω u hu
  have hint : ∀ ω, Integrable f
      ((volume.restrict (clowFPiece i₀ mass ω)).map (clowFSnoc (cof ω))) := fun ω => by
    rw [(clowFSnoc_embedding (cof ω)).integrable_map_iff]
    exact (integrable_const (X ω)).congr (hae ω).symm
  unfold clowFOffMeas
  rw [integral_finset_sum_measure fun ω _ => (hint ω).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, (clowFSnoc_embedding (cof ω)).integral_map, integral_congr_ae (hae ω),
    integral_const, measureReal_restrict_apply_univ, measureReal_def, clowFPiece_volume i₀ hm hS,
    ENNReal.toReal_ofReal (div_nonneg (hm ω) hS.le), ENNReal.toReal_ofReal hS.le, smul_eq_mul,
    smul_eq_mul]
  field_simp

/-! ### The datum of a dummy offset -/

open Classical in
/-- The datum `ω` of a dummy offset `u ∈ P_ω`. -/
def clowFDec (i₀ : ι) (mass : Ω → ℝ) (ω₀ : Ω) (u : UnitAddTorus ι) : Ω :=
  if h : ∃ ω, u ∈ clowFPiece i₀ mass ω then h.choose else ω₀

theorem clowFDec_eq {i₀ : ι} {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω) (hS : 0 < ∑ ω, mass ω)
    (ω₀ : Ω) {ω : Ω} {u : UnitAddTorus ι} (hu : u ∈ clowFPiece i₀ mass ω) :
    clowFDec i₀ mass ω₀ u = ω := by
  have h : ∃ ω, u ∈ clowFPiece i₀ mass ω := ⟨ω, hu⟩
  unfold clowFDec
  rw [dif_pos h]
  by_contra hne
  exact Set.disjoint_left.1 (clowFPiece_disjoint hm hS hne) h.choose_spec hu

theorem clowFDec_measurable (i₀ : ι) {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω)
    (hS : 0 < ∑ ω, mass ω) (ω₀ : Ω) :
    @Measurable _ _ _ ⊤ (clowFDec i₀ mass ω₀) := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  refine measurable_to_countable' fun ω => ?_
  have hset : clowFDec i₀ mass ω₀ ⁻¹' {ω} = clowFPiece i₀ mass ω ∪
      ((⋂ ω', (clowFPiece i₀ mass ω')ᶜ) ∩ {_u | ω₀ = ω}) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq]
    constructor
    · intro h
      by_cases hu : ∃ ω', u ∈ clowFPiece i₀ mass ω'
      · obtain ⟨ω', hω'⟩ := hu
        rw [clowFDec_eq hm hS ω₀ hω'] at h
        exact Or.inl (h ▸ hω')
      · push_neg at hu
        refine Or.inr ⟨hu, ?_⟩
        unfold clowFDec at h
        rwa [dif_neg (by push_neg; exact hu)] at h
    · rintro (h | ⟨h1, h2⟩)
      · exact clowFDec_eq hm hS ω₀ h
      · unfold clowFDec
        rw [dif_neg (by push_neg; exact h1)]
        exact h2
  rw [hset]
  exact (clowFPiece_measurable i₀ mass ω).union
    ((MeasurableSet.iInter fun ω' => (clowFPiece_measurable i₀ mass ω').compl).inter
      (MeasurableSet.const _))

end GelfondSarnak.PisotNumeration
