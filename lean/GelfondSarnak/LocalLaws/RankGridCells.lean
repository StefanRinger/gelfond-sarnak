import GelfondSarnak.LocalLaws.RankInnerStatements
import GelfondSarnak.LocalLaws.ToolsReadoutMain
import GelfondSarnak.PisotNumeration.CTorEndo

/-!
# Grid functions on the torus and their Fejér smoothing

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, paragraph "Grids and
products": "Apply (cllt:readout-error) after division by `a_*`, with `K = K₀'`, dimension `d`
and `B = O(H^{10})`, the total number of grid hyperplanes. Apply it also to the failed-cell
indicator".

A *grid function* of denominator `N` on `𝕋^ι` is a function of the half-open grid cell
`ctorCell N g` (the cells of `c:window-reading`) containing the point: `rgGridFn N F`. It is
measurable, constant off the `|ι|N` grid hyperplanes `x_i ≡ m/N`, and the `δ`-thickening of its
jump set has Haar measure `≤ 2|ι|Nδ`. Hence Lemma `a:readout-smoothing` (`readoutSmoothing_holds`)
applies with `B = 2|ι|N` (`rgrid_grid_smoothing`).

Copied (with new names), `LocalLaws/OstReadout.lean`: the lift `rgLift`
(`ostLiftT`), its lemmas, the jump set `rgJump` (`ostJump`) with `rgJump_closed`,
`rgJump_const`, and `rgrid_near_lift` (`ost_near_lift`), `rgrid_not_jump` (`ost_not_jump`);
the projection is `PisotNumeration.ctorProj` (equal to `ostProj`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory UnitAddTorus Filter Topology GelfondSarnak.PisotNumeration

attribute [local instance] isProbabilityMeasure_volume_circle isProbabilityMeasure_volume_torus

/-! ### The lift `𝕋^ι → [0,1)^ι` (copied from `LocalLaws/OstReadout.lean`) -/

/-- The lift `𝕋^ι → [0,1)^ι` (copy of `ostLiftT`). -/
def rgLift {ι : Type} (x : UnitAddTorus ι) : ι → ℝ :=
  fun m => (AddCircle.equivIco (1 : ℝ) 0 (x m) : ℝ)

theorem rgLift_measurable {ι : Type} [Fintype ι] : Measurable (rgLift (ι := ι)) := by
  refine measurable_pi_iff.mpr fun m => ?_
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply m))

theorem rgLift_proj {ι : Type} (y : ι → ℝ) : rgLift (ctorProj y) = fun m => Int.fract (y m) := by
  funext m
  simp only [rgLift, ctorProj]
  rw [AddCircle.coe_equivIco_mk_apply]
  simp

theorem rgLift_proj_apply {ι : Type} (y : ι → ℝ) (m : ι) :
    rgLift (ctorProj y) m = Int.fract (y m) := by
  rw [rgLift_proj]

theorem rgProj_lift {ι : Type} (x : UnitAddTorus ι) : ctorProj (rgLift x) = x := by
  funext m
  simp only [ctorProj, rgLift]
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x m)

theorem rgLift_mem {ι : Type} (x : UnitAddTorus ι) (m : ι) : rgLift x m ∈ Set.Ico (0 : ℝ) 1 := by
  have := (AddCircle.equivIco (1 : ℝ) 0 (x m)).2
  simp only [zero_add] at this
  exact this

theorem rgrid_circle_coe_eq_iff (y y' : ℝ) :
    ((y : ℝ) : UnitAddCircle) = ((y' : ℝ) : UnitAddCircle) ↔ ∃ k : ℤ, y - y' = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; simp⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; simp⟩

theorem rgProj_eq_iff {ι : Type} (y y' : ι → ℝ) :
    ctorProj y = ctorProj y' ↔ ∃ n : ι → ℤ, ∀ m, y m - y' m = n m := by
  constructor
  · intro h
    have : ∀ m, ∃ k : ℤ, y m - y' m = k := fun m =>
      (rgrid_circle_coe_eq_iff _ _).mp (congrFun h m)
    choose n hn using this
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    funext m
    exact (rgrid_circle_coe_eq_iff _ _).mpr ⟨n m, hn m⟩

/-- A near lift (copy of `ost_near_lift`): if `x = π(y)`, every torus point `x'` has a lift `y'`
with `‖y' − y‖ ≤ dist x' x`. -/
theorem rgrid_near_lift {ι : Type} [Fintype ι] (y : ι → ℝ) (x' : UnitAddTorus ι) :
    ∃ y' : ι → ℝ, ctorProj y' = x' ∧ ∀ m, |y' m - y m| ≤ dist x' (ctorProj y) := by
  set r : ι → ℝ := fun m => (rgLift x' m - y m) - round (rgLift x' m - y m) with hr
  refine ⟨fun m => y m + r m, ?_, fun m => ?_⟩
  · rw [← rgProj_lift x']
    refine (rgProj_eq_iff _ _).mpr ⟨fun m => -round (rgLift x' m - y m), fun m => ?_⟩
    simp only [hr]; push_cast; ring
  · have h1 : |y m + r m - y m| = ‖(((rgLift x' m - y m : ℝ)) : UnitAddCircle)‖ := by
      rw [UnitAddCircle.norm_eq]; simp [hr]
    rw [h1, AddCircle.coe_sub, dist_eq_norm]
    have h2 : (((rgLift x' m : ℝ)) : UnitAddCircle) = x' m := by
      have := congrFun (rgProj_lift x') m; simpa [ctorProj] using this
    rw [h2]
    have h3 : x' m - ((y m : ℝ) : UnitAddCircle) = (x' - ctorProj y) m := by simp [ctorProj]
    rw [h3]
    exact norm_le_pi_norm (x' - ctorProj y) m

/-! ### The jump set (copied from `LocalLaws/OstReadout.lean`) -/

/-- The points where `f` is not locally constant (copy of `ostJump`). -/
def rgJump {X : Type} [TopologicalSpace X] (f : X → ℂ) : Set X :=
  {x | ¬ ∀ᶠ y in 𝓝 x, f y = f x}

theorem rgJump_closed {X : Type} [TopologicalSpace X] (f : X → ℂ) : IsClosed (rgJump f) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [rgJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
  have h2 := hx.eventually_nhds
  filter_upwards [h2, hx] with x' h1 h3
  simp only [rgJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  filter_upwards [h1] with y hy
  rw [hy, h3]

theorem rgJump_const {X : Type} [TopologicalSpace X] (f : X → ℂ) :
    ∀ x ∈ (rgJump f)ᶜ, ∀ y ∈ connectedComponentIn (rgJump f)ᶜ x, f y = f x := by
  intro x hx y hy
  set u := {z : X | ∀ᶠ y in 𝓝 z, f y = f x}
  set v := {z : X | ∀ᶠ y in 𝓝 z, f y ≠ f x}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hv : IsOpen v := isOpen_setOfPred_eventually_nhds
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact hzv.self_of_nhds hzu.self_of_nhds
  have hsub : connectedComponentIn (rgJump f)ᶜ x ⊆ u ∪ v := by
    intro z hz
    have hz' : z ∈ (rgJump f)ᶜ := connectedComponentIn_subset _ _ hz
    simp only [rgJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hz'
    by_cases hfz : f z = f x
    · left; filter_upwards [hz'] with w hw; rw [hw, hfz]
    · right; filter_upwards [hz'] with w hw; rw [hw]; exact hfz
  have hx' := hx
  simp only [rgJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx'
  have hne : (connectedComponentIn (rgJump f)ᶜ x ∩ u).Nonempty :=
    ⟨x, mem_connectedComponentIn hx, hx'⟩
  have := (isPreconnected_connectedComponentIn).subset_left_of_subset_union hu hv huv hsub hne hy
  exact this.self_of_nhds

/-- Copy of `ost_not_jump`: if every lift of `x` has a neighbourhood on which `F` is constant,
and `f ∘ π = F`, then `x` is not a jump point. -/
theorem rgrid_not_jump {ι : Type} [Fintype ι] {f : UnitAddTorus ι → ℂ} {F : (ι → ℝ) → ℂ}
    (hfF : ∀ y, f (ctorProj y) = F y) (y : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hloc : ∀ y' : ι → ℝ, (∀ m, |y' m - y m| < ε) → F y' = F y) : ctorProj y ∉ rgJump f := by
  simp only [rgJump, Set.mem_ofPred_eq, not_not]
  have hball : Metric.ball (ctorProj y) ε ∈ 𝓝 (ctorProj y) := Metric.ball_mem_nhds _ hε
  filter_upwards [hball] with x' hx'
  obtain ⟨y', hy'1, hy'2⟩ := rgrid_near_lift y x'
  have hd : dist x' (ctorProj y) < ε := hx'
  rw [← hy'1, hfF, hfF]
  exact hloc y' fun m => lt_of_le_of_lt (hy'2 m) hd

/-! ### Grid cells and grid functions -/

/-- The integer coordinates `⌊N·lift(x)_i⌋` of the grid cell of `x`. -/
def rgIdx {ι : Type} (N : ℕ) (x : UnitAddTorus ι) : ι → ℕ :=
  fun i => ⌊(N : ℝ) * rgLift x i⌋₊

theorem rgIdx_lt {ι : Type} {N : ℕ} (hN : 0 < N) (x : UnitAddTorus ι) (i : ι) :
    rgIdx N x i < N := by
  unfold rgIdx
  have h := rgLift_mem x i
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_lt (by have := h.1; positivity)]
  nlinarith [h.2]

theorem rgIdx_measurable {ι : Type} [Fintype ι] (N : ℕ) : Measurable (rgIdx (ι := ι) N) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact Nat.measurable_floor.comp
    (measurable_const.mul ((measurable_pi_apply i).comp rgLift_measurable))

open Classical in
/-- `F` extended by zero to all integer coordinate vectors. -/
def rgGridG {ι : Type} (N : ℕ) (F : (ι → Fin N) → ℂ) (v : ι → ℕ) : ℂ :=
  if h : ∀ i, v i < N then F (fun i => ⟨v i, h i⟩) else 0

/-- The grid function `x ↦ F(g)` for `x` in the cell `ctorCell N g`. -/
def rgGridFn {ι : Type} (N : ℕ) (F : (ι → Fin N) → ℂ) (x : UnitAddTorus ι) : ℂ :=
  rgGridG N F (rgIdx N x)

/-- Membership in a grid cell through the grid coordinates. -/
theorem rgrid_mem_cell_iff {ι : Type} {N : ℕ} (hN : 0 < N) (g : ι → Fin N)
    (x : UnitAddTorus ι) : x ∈ ctorCell N g ↔ ∀ i, rgIdx N x i = g i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have h1 := (hy i).1
    have h2 := (hy i).2
    have hg := (g i).2
    have hg' : ((g i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hg
    have hy0 : 0 ≤ y i := le_trans (by positivity) h1
    have hy1 : y i < 1 := lt_of_lt_of_le h2 (by rw [div_le_one hN']; exact hg')
    have hfr : Int.fract (y i) = y i := Int.fract_eq_self.2 ⟨hy0, hy1⟩
    unfold rgIdx
    rw [rgLift_proj_apply, hfr, Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [div_le_iff₀ hN'] at h1; linarith
    · rw [lt_div_iff₀ hN'] at h2; linarith
  · intro h
    refine ⟨rgLift x, fun i => ?_, rgProj_lift x⟩
    have hm := rgLift_mem x i
    have hfl := h i
    unfold rgIdx at hfl
    have h1 := Nat.floor_le (show 0 ≤ (N : ℝ) * rgLift x i by have := hm.1; positivity)
    have h2 := Nat.lt_floor_add_one ((N : ℝ) * rgLift x i)
    rw [hfl] at h1 h2
    constructor
    · rw [div_le_iff₀ hN']; linarith
    · rw [lt_div_iff₀ hN']; linarith

theorem rgGridFn_of_mem {ι : Type} {N : ℕ} (hN : 0 < N) (F : (ι → Fin N) → ℂ) {g : ι → Fin N}
    {x : UnitAddTorus ι} (hx : x ∈ ctorCell N g) : rgGridFn N F x = F g := by
  have h := (rgrid_mem_cell_iff hN g x).1 hx
  have hlt : ∀ i, rgIdx N x i < N := fun i => rgIdx_lt hN x i
  unfold rgGridFn rgGridG
  rw [dif_pos hlt]
  congr 1
  funext i
  exact Fin.ext (h i)

/-- Every point lies in the cell of its grid coordinates. -/
theorem rgrid_mem_cell_idx {ι : Type} {N : ℕ} (hN : 0 < N) (x : UnitAddTorus ι) :
    x ∈ ctorCell N (fun i => ⟨rgIdx N x i, rgIdx_lt hN x i⟩) :=
  (rgrid_mem_cell_iff hN _ x).2 fun _ => rfl

theorem rgGridFn_measurable {ι : Type} [Fintype ι] (N : ℕ) (F : (ι → Fin N) → ℂ) :
    Measurable (rgGridFn N F) := by
  have hG : Measurable (rgGridG N F) := measurable_of_countable _
  exact hG.comp (rgIdx_measurable N)

theorem rgGridFn_norm_le {ι : Type} (N : ℕ) {F : (ι → Fin N) → ℂ} (hF : ∀ g, ‖F g‖ ≤ 1)
    (x : UnitAddTorus ι) : ‖rgGridFn N F x‖ ≤ 1 := by
  unfold rgGridFn rgGridG
  split_ifs
  · exact hF _
  · simp

/-- The grid hyperplanes `x_i = m/N`. -/
def rgPlanes {ι : Type} (N : ℕ) : Set (UnitAddTorus ι) :=
  {x | ∃ i, ∃ m : ℕ, m < N ∧ x i = ((((m : ℝ) / N) : ℝ) : UnitAddCircle)}

/-- Jump points of a grid function lie on the grid hyperplanes. -/
theorem rgrid_jump_subset {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (hN : 0 < N)
    (F : (ι → Fin N) → ℂ) : rgJump (rgGridFn N F) ⊆ rgPlanes N := by
  intro x hx
  by_contra hplane
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set y := rgLift x with hy
  set m : ι → ℕ := rgIdx N x with hm
  -- strict inequalities `m_i < N y_i < m_i + 1`
  have hstrict : ∀ i, (m i : ℝ) < N * y i ∧ N * y i < m i + 1 := by
    intro i
    have h0 := (rgLift_mem x i).1
    have h1 := Nat.floor_le (show 0 ≤ (N : ℝ) * y i by positivity)
    have h2 := Nat.lt_floor_add_one ((N : ℝ) * y i)
    refine ⟨lt_of_le_of_ne h1 fun heq => hplane ⟨i, m i, rgIdx_lt hN x i, ?_⟩, h2⟩
    have hyi : y i = (m i : ℝ) / N := by rw [eq_div_iff hN'.ne']; linarith
    have := congrFun (rgProj_lift x) i
    simp only [ctorProj] at this
    rw [← this, ← hy, hyi]
  set εf : ι → ℝ := fun i => min ((N : ℝ) * y i - m i) ((m i : ℝ) + 1 - N * y i) / N
  have hεf : ∀ i, 0 < εf i := fun i => by
    have := hstrict i
    exact div_pos (lt_min (by linarith) (by linarith)) hN'
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min εf
  have hfF : ∀ y', rgGridFn N F (ctorProj y') = rgGridG N F (rgIdx N (ctorProj y')) :=
    fun _ => rfl
  refine rgrid_not_jump (F := fun y' => rgGridG N F (rgIdx N (ctorProj y'))) hfF y (hεf i₀) ?_
    (by rw [hy, rgProj_lift]; exact hx)
  intro y' hy'
  congr 1
  funext i
  have hd := lt_of_lt_of_le (hy' i) (hi₀ i)
  have hs := hstrict i
  have hmin1 : εf i ≤ ((N : ℝ) * y i - m i) / N :=
    div_le_div_of_nonneg_right (min_le_left _ _) hN'.le
  have hmin2 : εf i ≤ ((m i : ℝ) + 1 - N * y i) / N :=
    div_le_div_of_nonneg_right (min_le_right _ _) hN'.le
  rw [abs_lt] at hd
  have hl : (m i : ℝ) < N * y' i := by
    have : ((N : ℝ) * y i - m i) / N * N = N * y i - m i := by field_simp
    nlinarith
  have hu : (N : ℝ) * y' i < m i + 1 := by
    have : ((m i : ℝ) + 1 - N * y i) / N * N = m i + 1 - N * y i := by field_simp
    nlinarith
  have hmN : (m i : ℝ) + 1 ≤ N := by exact_mod_cast rgIdx_lt hN x i
  have hy'0 : 0 ≤ y' i := by
    have : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
    nlinarith
  have hy'1 : y' i < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hfr : Int.fract (y' i) = y' i := Int.fract_eq_self.2 ⟨hy'0, hy'1⟩
  have hR : rgIdx N (ctorProj y) i = m i := by rw [hy, rgProj_lift]
  rw [hR]
  show ⌊(N : ℝ) * rgLift (ctorProj y') i⌋₊ = m i
  rw [rgLift_proj_apply, hfr, Nat.floor_eq_iff (by positivity)]
  exact ⟨hl.le, hu⟩

/-- The Haar measure of a coordinate slab `{x : x_i ∈ S}` is the measure of `S`. -/
theorem rgrid_volume_slab {ι : Type} [Fintype ι] (i : ι) {S : Set UnitAddCircle}
    (hS : MeasurableSet S) :
    volume {x : UnitAddTorus ι | x i ∈ S} = volume S := by
  have h := MeasureTheory.measurePreserving_eval (fun _ : ι => (volume : Measure UnitAddCircle)) i
  rw [← volume_pi] at h
  exact h.measure_preimage hS.nullMeasurableSet

/-- The thickening of the grid hyperplanes. -/
theorem rgrid_thick_planes {ι : Type} [Fintype ι] {N : ℕ} {δ : ℝ} (_hδ : 0 < δ) :
    volume (Metric.thickening δ (rgPlanes (ι := ι) N)) ≤
      ENNReal.ofReal (2 * Fintype.card ι * N * δ) := by
  classical
  have hsub : Metric.thickening δ (rgPlanes (ι := ι) N) ⊆
      ⋃ i : ι, ⋃ m ∈ Finset.range N, {x : UnitAddTorus ι | x i ∈
        Metric.ball ((((m : ℝ) / N) : ℝ) : UnitAddCircle) δ} := by
    intro x hx
    obtain ⟨γ, ⟨i, m, hm, hγ⟩, hdist⟩ := Metric.mem_thickening_iff.mp hx
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, ?_⟩⟩
    simp only [Set.mem_ofPred_eq, Metric.mem_ball]
    rw [← hγ]
    exact lt_of_le_of_lt (dist_le_pi_dist x γ i) hdist
  refine (measure_mono hsub).trans ?_
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hball : ∀ (i : ι) (m : ℕ), volume {x : UnitAddTorus ι | x i ∈
      Metric.ball ((((m : ℝ) / N) : ℝ) : UnitAddCircle) δ} ≤ ENNReal.ofReal (2 * δ) := by
    intro i m
    rw [rgrid_volume_slab i Metric.isOpen_ball.measurableSet]
    refine (measure_mono Metric.ball_subset_closedBall).trans ?_
    rw [AddCircle.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc ∑ i : ι, volume (⋃ m ∈ Finset.range N, {x : UnitAddTorus ι | x i ∈
          Metric.ball ((((m : ℝ) / N) : ℝ) : UnitAddCircle) δ})
      ≤ ∑ _i : ι, ∑ _m ∈ Finset.range N, ENNReal.ofReal (2 * δ) := by
        refine Finset.sum_le_sum fun i _ => (measure_biUnion_finset_le _ _).trans ?_
        exact Finset.sum_le_sum fun m _ => hball i m
    _ = ENNReal.ofReal (2 * Fintype.card ι * N * δ) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ,
          nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Lemma `a:readout-smoothing` for grid functions of denominator `N`, with `B = 2|ι|N`. -/
theorem rgrid_grid_smoothing (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ (F : (ι → Fin N) → ℂ), (∀ g, ‖F g‖ ≤ 1) →
      ∀ (ν : Measure (UnitAddTorus ι)) (K : ℕ) (η : ℝ), ν Set.univ ≤ 1 → 2 ≤ K →
      (∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
        ‖∫ x, UnitAddTorus.mFourier k x ∂ν‖ ≤ η) →
      (∫ x, ‖rgGridFn N F x - fejerSmooth K (rgGridFn N F) x‖ ∂ν) +
            ‖(∫ x, rgGridFn N F x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, rgGridFn N F x‖ ≤
          C * (2 * Fintype.card ι * N * (K : ℝ) ^ (-(1 / 8 : ℝ)) +
            (K : ℝ) ^ Fintype.card ι * η) ∧
        (∀ x, ‖fejerSmooth K (rgGridFn N F) x‖ ≤ 1) ∧
        (∀ x, fejerSmooth K (rgGridFn N F) x =
          ∑ k ∈ torusBox K, ((fejerWeight K k : ℂ) * UnitAddTorus.mFourierCoeff
            (rgGridFn N F) k) * UnitAddTorus.mFourier k x) ∧
        ∑ k ∈ torusBox K, ‖(fejerWeight K k : ℂ) * UnitAddTorus.mFourierCoeff (rgGridFn N F) k‖ ≤
          (2 * (K : ℝ) + 1) ^ Fintype.card ι := by
  obtain ⟨C, hC, hmain⟩ := readoutSmoothing_holds ι
  refine ⟨C, hC, fun N hN F hF ν K η hν hK hfour => ?_⟩
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : 1 ≤ 2 * (Fintype.card ι : ℝ) * N := by nlinarith
  refine hmain (rgGridFn N F) (rgJump (rgGridFn N F)) (2 * Fintype.card ι * N) ν K η
    (rgGridFn_measurable N F) (rgGridFn_norm_le N hF) (rgJump_closed _) (rgJump_const _) hB
    (fun δ hδ _ => ?_) hν hK hfour
  refine (measure_mono (Metric.thickening_subset_of_subset δ (rgrid_jump_subset hN F))).trans ?_
  exact rgrid_thick_planes hδ

end GelfondSarnak.LocalLaws
