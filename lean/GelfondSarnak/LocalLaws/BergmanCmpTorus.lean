import GelfondSarnak.LocalLaws.ToolsReadoutMain
import GelfondSarnak.Morphic.FejerTransfer
import GelfondSarnak.PisotNumeration.Interface

/-!
# The two-torus, its projection, jump sets and point measures

Tools for Lemma `cllt:bgcompare` (Paper, `pisot-laws.tex`). Most of this file is copied,
under new names, from `LocalLaws/OstReadout.lean` (`ostProj`, `ostLiftT`, `ostJump`,
`ost_mp_torus`, `ost_volume_torus`, `ost_near_lift`, `ost_not_jump`, `ost_mFourier_proj`,
`ostPtMeasure`, `ost_integral_pt`, `ost_pt_univ`, `ost_readout_finite`) and from
`LocalLaws/ToolsReadoutKernel.lean` (`volume_unitAddCircle_eq`, `volume_unitAddTorus_eq`,
`integral_mFourier_volume`); the originals are unchanged.

New: the integral level map `A = [[1,1],[1,0]]` on the torus (`bgcAT`) and its action on
characters, the Haar measure as Lebesgue measure on `[0,1)²` for integrals.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix Filter Topology UnitAddTorus
open GelfondSarnak.PisotNumeration

/-! ## Haar measure and characters (copied from `ToolsReadoutKernel.lean`) -/

theorem bgct_volume_circle_eq :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

theorem bgct_volume_torus_eq {ι : Type} [Fintype ι] :
    (volume : Measure (UnitAddTorus ι)) = Measure.pi fun _ => AddCircle.haarAddCircle := by
  rw [volume_pi]
  congr 1
  funext _
  exact bgct_volume_circle_eq

theorem bgct_mFourier_apply' {ι : Type} [Fintype ι] (n : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier n x = ∏ i, fourier (n i) (x i) := rfl

theorem bgct_integral_fourier (n : ℤ) :
    ∫ t : UnitAddCircle, fourier n t = if n = 0 then 1 else 0 := by
  rw [bgct_volume_circle_eq]; exact GelfondSarnak.Morphic.integral_fourier_haar n

theorem bgct_integral_mFourier {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℤ) :
    ∫ t : UnitAddTorus ι, mFourier n t = if n = 0 then 1 else 0 := by
  rw [bgct_volume_torus_eq]
  simp_rw [bgct_mFourier_apply']
  rw [integral_fintype_prod_eq_prod (f := fun i (t : UnitAddCircle) => fourier (n i) t)]
  simp_rw [← bgct_volume_circle_eq, bgct_integral_fourier]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have hi' : n i ≠ 0 := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi'])

/-! ## Projection and lift (copied from `OstReadout.lean`) -/


/-- The projection `ℝ^ι → 𝕋^ι`. -/
def bgcProj {ι : Type} (y : ι → ℝ) : UnitAddTorus ι := fun m => ((y m : ℝ) : UnitAddCircle)

/-- The lift `𝕋^ι → [0,1)^ι`. -/
def bgcLift {ι : Type} (x : UnitAddTorus ι) : ι → ℝ :=
  fun m => (AddCircle.equivIco (1 : ℝ) 0 (x m) : ℝ)

theorem bgcLift_measurable {ι : Type} [Fintype ι] : Measurable (bgcLift (ι := ι)) := by
  refine measurable_pi_iff.mpr fun m => ?_
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply m))

theorem bgcLift_proj {ι : Type} (y : ι → ℝ) : bgcLift (bgcProj y) = fun m => Int.fract (y m) := by
  funext m
  simp only [bgcLift, bgcProj]
  rw [AddCircle.coe_equivIco_mk_apply]
  simp

theorem bgcProj_liftT {ι : Type} (x : UnitAddTorus ι) : bgcProj (bgcLift x) = x := by
  funext m
  simp only [bgcProj, bgcLift]
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x m)

theorem bgcLift_mem {ι : Type} (x : UnitAddTorus ι) (m : ι) : bgcLift x m ∈ Set.Ico (0 : ℝ) 1 := by
  have := (AddCircle.equivIco (1 : ℝ) 0 (x m)).2
  simp only [zero_add] at this
  exact this

theorem bgct_circle_coe_eq_iff (y y' : ℝ) :
    ((y : ℝ) : UnitAddCircle) = ((y' : ℝ) : UnitAddCircle) ↔ ∃ k : ℤ, y - y' = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; simp⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; simp⟩

theorem bgcProj_eq_iff {ι : Type} (y y' : ι → ℝ) :
    bgcProj y = bgcProj y' ↔ ∃ n : ι → ℤ, ∀ m, y m - y' m = n m := by
  constructor
  · intro h
    have : ∀ m, ∃ k : ℤ, y m - y' m = k := fun m => (bgct_circle_coe_eq_iff _ _).mp (congrFun h m)
    choose n hn using this
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    funext m
    exact (bgct_circle_coe_eq_iff _ _).mpr ⟨n m, hn m⟩

theorem bgcProj_sub_int {ι : Type} (y : ι → ℝ) (n : ι → ℤ) :
    bgcProj (fun m => y m - n m) = bgcProj y :=
  (bgcProj_eq_iff _ _).mpr ⟨fun m => -n m, fun m => by push_cast; ring⟩

theorem bgcLift_sub {ι : Type} (x : UnitAddTorus ι) (y : ι → ℝ) (hy : bgcProj y = x) :
    ∃ n : ι → ℤ, ∀ m, bgcLift x m = y m - n m := by
  have h := (bgcProj_eq_iff (bgcLift x) y).mp (by rw [bgcProj_liftT, hy])
  obtain ⟨n, hn⟩ := h
  exact ⟨fun m => -n m, fun m => by push_cast; linarith [hn m]⟩

/-- A near lift: if `x = π(y)` and `x'` is a torus point, there is a lift `y'` of `x'` with
`‖y' − y‖ ≤ dist x' x`. -/
theorem bgct_near_lift {ι : Type} [Fintype ι] (y : ι → ℝ) (x' : UnitAddTorus ι) :
    ∃ y' : ι → ℝ, bgcProj y' = x' ∧ ∀ m, |y' m - y m| ≤ dist x' (bgcProj y) := by
  set r : ι → ℝ := fun m => (bgcLift x' m - y m) - round (bgcLift x' m - y m) with hr
  refine ⟨fun m => y m + r m, ?_, fun m => ?_⟩
  · rw [← bgcProj_liftT x']
    refine (bgcProj_eq_iff _ _).mpr ⟨fun m => -round (bgcLift x' m - y m), fun m => ?_⟩
    simp only [hr]; push_cast; ring
  · have h1 : |y m + r m - y m| = ‖(((bgcLift x' m - y m : ℝ)) : UnitAddCircle)‖ := by
      rw [UnitAddCircle.norm_eq]; simp [hr]
    rw [h1, AddCircle.coe_sub, dist_eq_norm]
    have h2 : (((bgcLift x' m : ℝ)) : UnitAddCircle) = x' m := by
      have := congrFun (bgcProj_liftT x') m; simpa [bgcProj] using this
    rw [h2]
    have h3 : x' m - ((y m : ℝ) : UnitAddCircle) = (x' - bgcProj y) m := by simp [bgcProj]
    rw [h3]
    exact norm_le_pi_norm (x' - bgcProj y) m

/-! ## Haar measure on the torus -/

theorem bgct_mp_circle :
    MeasurePreserving (fun y : ℝ => ((y : ℝ) : UnitAddCircle))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) volume := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at h
  rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]

theorem bgct_mp_torus {ι : Type} [Fintype ι] :
    MeasurePreserving (bgcProj (ι := ι))
      (volume.restrict (Set.univ.pi fun _ : ι => Set.Ico (0 : ℝ) 1)) volume := by
  have h := measurePreserving_pi (fun _ : ι => volume.restrict (Set.Ico (0 : ℝ) 1))
    (fun _ : ι => (volume : Measure UnitAddCircle)) (fun _ => bgct_mp_circle)
  rw [← Measure.restrict_pi_pi] at h
  exact h

/-- Haar measure of a measurable set of `𝕋^ι` is the Lebesgue measure of its lift in
`[0,1)^ι`. -/
theorem bgct_volume_torus {ι : Type} [Fintype ι] {U : Set (UnitAddTorus ι)} (hU : MeasurableSet U) :
    volume U = volume (bgcProj ⁻¹' U ∩ Set.univ.pi fun _ : ι => Set.Ico (0 : ℝ) 1) := by
  rw [← (bgct_mp_torus (ι := ι)).measure_preimage hU.nullMeasurableSet,
    Measure.restrict_apply ((bgct_mp_torus (ι := ι)).measurable hU)]

/-! ## The jump set -/

/-- The points where `f` is not locally constant. -/
def bgcJump {X : Type} [TopologicalSpace X] (f : X → ℂ) : Set X :=
  {x | ¬ ∀ᶠ y in 𝓝 x, f y = f x}

theorem bgcJump_closed {X : Type} [TopologicalSpace X] (f : X → ℂ) : IsClosed (bgcJump f) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [bgcJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
  have h2 := hx.eventually_nhds
  filter_upwards [h2, hx] with x' h1 h3
  simp only [bgcJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  filter_upwards [h1] with y hy
  rw [hy, h3]

theorem bgcJump_const {X : Type} [TopologicalSpace X] (f : X → ℂ) :
    ∀ x ∈ (bgcJump f)ᶜ, ∀ y ∈ connectedComponentIn (bgcJump f)ᶜ x, f y = f x := by
  intro x hx y hy
  set u := {z : X | ∀ᶠ y in 𝓝 z, f y = f x}
  set v := {z : X | ∀ᶠ y in 𝓝 z, f y ≠ f x}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hv : IsOpen v := isOpen_setOfPred_eventually_nhds
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact hzv.self_of_nhds hzu.self_of_nhds
  have hsub : connectedComponentIn (bgcJump f)ᶜ x ⊆ u ∪ v := by
    intro z hz
    have hz' : z ∈ (bgcJump f)ᶜ := connectedComponentIn_subset _ _ hz
    simp only [bgcJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hz'
    by_cases hfz : f z = f x
    · left; filter_upwards [hz'] with w hw; rw [hw, hfz]
    · right; filter_upwards [hz'] with w hw; rw [hw]; exact hfz
  have hx' := hx
  simp only [bgcJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx'
  have hne : (connectedComponentIn (bgcJump f)ᶜ x ∩ u).Nonempty :=
    ⟨x, mem_connectedComponentIn hx, hx'⟩
  have := (isPreconnected_connectedComponentIn).subset_left_of_subset_union hu hv huv hsub hne hy
  exact this.self_of_nhds

theorem bgcJump_mul_const {X : Type} [TopologicalSpace X] (f : X → ℂ) {u : ℂ} (hu : u ≠ 0) :
    bgcJump (fun x => u * f x) = bgcJump f := by
  ext x
  simp only [bgcJump, Set.mem_ofPred_eq, mul_right_inj' hu]

/-- If every lift of `x` has a neighbourhood on which `F` is constant, and `f ∘ π = F`, then
`x` is not a jump point. -/
theorem bgct_not_jump {ι : Type} [Fintype ι] {f : UnitAddTorus ι → ℂ} {F : (ι → ℝ) → ℂ}
    (hfF : ∀ y, f (bgcProj y) = F y) (y : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hloc : ∀ y' : ι → ℝ, (∀ m, |y' m - y m| < ε) → F y' = F y) : bgcProj y ∉ bgcJump f := by
  simp only [bgcJump, Set.mem_ofPred_eq, not_not]
  have hball : Metric.ball (bgcProj y) ε ∈ 𝓝 (bgcProj y) := Metric.ball_mem_nhds _ hε
  filter_upwards [hball] with x' hx'
  obtain ⟨y', hy'1, hy'2⟩ := bgct_near_lift y x'
  have hd : dist x' (bgcProj y) < ε := hx'
  rw [← hy'1, hfF, hfF]
  exact hloc y' fun m => lt_of_le_of_lt (hy'2 m) hd

/-! ## The digit readout on `𝕋²` -/

variable {a : ℕ → ℕ} {A : ℕ}

/-! ## Characters and finite point measures (copied from `OstReadout.lean`) -/

/-! ## Characters at projected points -/

theorem bgct_mFourier_proj {ι : Type} [Fintype ι] (k : ι → ℤ) (y : ι → ℝ) :
    mFourier k (bgcProj y) = eR (∑ m, (k m : ℝ) * y m) := by
  rw [bgct_mFourier_apply']
  simp only [bgcProj, fourier_coe_apply]
  rw [← Complex.exp_sum]
  unfold eR
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [div_one]; ring

/-! ## Finite weighted point masses -/

/-- The measure `∑_{n ∈ S} w(n) δ_{Y(n)}`. -/
def bgcPtMeasure {Ω : Type} [MeasurableSpace Ω] (S : Finset ℕ) (wt : ℕ → ℝ) (Y : ℕ → Ω) :
    Measure Ω :=
  ∑ n ∈ S, ENNReal.ofReal (wt n) • Measure.dirac (Y n)

theorem bgct_integral_pt {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset ℕ) {wt : ℕ → ℝ} (hwt : ∀ n ∈ S, 0 ≤ wt n) (Y : ℕ → Ω) (g : Ω → E) :
    ∫ x, g x ∂(bgcPtMeasure S wt Y) = ∑ n ∈ S, wt n • g (Y n) := by
  unfold bgcPtMeasure
  rw [integral_finsetSum_measure (fun n _ => Integrable.smul_measure
    (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hwt n hn)]

theorem bgct_pt_univ {Ω : Type} [MeasurableSpace Ω] (S : Finset ℕ) {wt : ℕ → ℝ}
    (hwt : ∀ n ∈ S, 0 ≤ wt n) (Y : ℕ → Ω) :
    bgcPtMeasure S wt Y Set.univ = ENNReal.ofReal (∑ n ∈ S, wt n) := by
  unfold bgcPtMeasure
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [ENNReal.ofReal_sum_of_nonneg hwt]

/-- Lemma `a:readout-smoothing` (`ReadoutSmoothingStatement`) for finite weighted
point masses, with the jump set `bgcJump f`. -/
theorem bgct_readout_finite (hRS : ReadoutSmoothingStatement) (ι : Type) [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : UnitAddTorus ι → ℂ) (B : ℝ) (K : ℕ) (η : ℝ) (S : Finset ℕ)
      (wt : ℕ → ℝ) (Y : ℕ → UnitAddTorus ι),
      Measurable f → (∀ x, ‖f x‖ ≤ 1) → 1 ≤ B →
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 →
        volume (Metric.thickening δ (bgcJump f)) ≤ ENNReal.ofReal (B * δ)) →
      (∀ n ∈ S, 0 ≤ wt n) → ∑ n ∈ S, wt n ≤ 1 → 2 ≤ K →
      (∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
        ‖∑ n ∈ S, (wt n : ℂ) * mFourier k (Y n)‖ ≤ η) →
      ∑ n ∈ S, wt n * ‖f (Y n) - fejerSmooth K f (Y n)‖ ≤
          C * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ Fintype.card ι * η) ∧
        (∀ x, ‖fejerSmooth K f x‖ ≤ 1) ∧
        (∀ x, fejerSmooth K f x =
          ∑ k ∈ torusBox K,
            ((fejerWeight K k : ℂ) * mFourierCoeff f k) * mFourier k x) ∧
        ∑ k ∈ torusBox K, ‖(fejerWeight K k : ℂ) * mFourierCoeff f k‖ ≤
          (2 * (K : ℝ) + 1) ^ Fintype.card ι := by
  obtain ⟨C, hC, hmain⟩ := hRS ι
  refine ⟨C, hC, fun f B K η S wt Y hf hf1 hB hthick hwt hsum hK hfour => ?_⟩
  set ν := bgcPtMeasure S wt Y
  have hν : ν Set.univ ≤ 1 := by
    rw [bgct_pt_univ S hwt Y, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hsum
  have hfour' : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      ‖∫ x, mFourier k x ∂ν‖ ≤ η := by
    intro k hk hkK
    rw [bgct_integral_pt S hwt Y]
    simp only [Complex.real_smul]
    exact hfour k hk hkK
  obtain ⟨h1, h2, h3, h4⟩ := hmain f (bgcJump f) B ν K η hf hf1 (bgcJump_closed f)
    (bgcJump_const f) hB hthick hν hK hfour'
  refine ⟨?_, h2, h3, h4⟩
  have h5 : ∫ x, ‖f x - fejerSmooth K f x‖ ∂ν =
      ∑ n ∈ S, wt n * ‖f (Y n) - fejerSmooth K f (Y n)‖ := by
    rw [bgct_integral_pt S hwt Y]; simp [smul_eq_mul]
  rw [← h5]
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1



/-! ## The integral level map `A = [[1,1],[1,0]]` on the torus -/

/-- `A y = (y₀ + y₁, y₀)` on `ℝ²` (the level map `fibLevelMap`). -/
def bgcA (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![y 0 + y 1, y 0]

/-- `A n = (n₀ + n₁, n₀)` on `ℤ²`; since `A` is symmetric this is also its transpose, acting on
frequencies. -/
def bgcAZ (n : Fin 2 → ℤ) : Fin 2 → ℤ := ![n 0 + n 1, n 0]

/-- The level map on the torus. -/
def bgcAT (x : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) := bgcProj (bgcA (bgcLift x))

theorem bgcA_add_int (y : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    bgcA (fun m => y m + n m) = fun m => bgcA y m + bgcAZ n m := by
  funext m
  fin_cases m
  · simp [bgcA, bgcAZ]; ring
  · simp [bgcA, bgcAZ]

theorem bgcAT_proj (z : Fin 2 → ℝ) : bgcAT (bgcProj z) = bgcProj (bgcA z) := by
  unfold bgcAT
  obtain ⟨n, hn⟩ := bgcLift_sub (bgcProj z) z rfl
  have : bgcLift (bgcProj z) = fun m => z m + ((-n) m : ℤ) := by
    funext m; rw [hn m]; simp only [Pi.neg_apply, Int.cast_neg]; ring
  rw [this, bgcA_add_int]
  exact (bgcProj_eq_iff _ _).mpr ⟨bgcAZ (-n), fun m => by ring⟩

theorem bgcAT_iterate_proj (k : ℕ) (z : Fin 2 → ℝ) :
    bgcAT^[k] (bgcProj z) = bgcProj (bgcA^[k] z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, bgcAT_proj, ih]

theorem bgcA_measurable : Measurable bgcA := by
  unfold bgcA
  refine measurable_pi_iff.mpr fun m => ?_
  fin_cases m
  · exact (measurable_pi_apply 0).add (measurable_pi_apply 1)
  · exact measurable_pi_apply 0

theorem bgcProj_measurable : Measurable (bgcProj (ι := Fin 2)) := by
  unfold bgcProj
  refine measurable_pi_iff.mpr fun m => ?_
  exact AddCircle.measurable_mk'.comp (measurable_pi_apply m)

theorem bgcAT_measurable : Measurable bgcAT :=
  bgcProj_measurable.comp (bgcA_measurable.comp bgcLift_measurable)

theorem bgcAT_iterate_measurable (k : ℕ) : Measurable (bgcAT^[k]) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => rw [Function.iterate_succ]; exact ih.comp bgcAT_measurable

/-- `e(κ · A x) = e(Aᵀκ · x)`. -/
theorem bgct_mFourier_AT (κ : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) :
    mFourier κ (bgcAT x) = mFourier (bgcAZ κ) x := by
  conv_rhs => rw [← bgcProj_liftT x]
  unfold bgcAT
  rw [bgct_mFourier_proj, bgct_mFourier_proj]
  congr 1
  simp [Fin.sum_univ_two, bgcA, bgcAZ]
  ring

theorem bgct_mFourier_AT_iterate (k : ℕ) (κ : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) :
    mFourier κ (bgcAT^[k] x) = mFourier (bgcAZ^[k] κ) x := by
  induction k generalizing κ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', bgct_mFourier_AT, ih, Function.iterate_succ_apply]

theorem bgcAZ_eq_zero {κ : Fin 2 → ℤ} (h : bgcAZ κ = 0) : κ = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [bgcAZ] at h0 h1
  funext m; fin_cases m
  · simpa using h1
  · simp; omega

theorem bgcAZ_iterate_eq_zero (k : ℕ) {κ : Fin 2 → ℤ} (h : bgcAZ^[k] κ = 0) : κ = 0 := by
  induction k generalizing κ with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply] at h; exact bgcAZ_eq_zero (ih h)

/-- The characters of the image of Haar measure under `Aᵏ` vanish off zero. -/
theorem bgct_integral_mFourier_AT (k : ℕ) (κ : Fin 2 → ℤ) :
    ∫ x, mFourier κ (bgcAT^[k] x) = if κ = 0 then 1 else 0 := by
  simp_rw [bgct_mFourier_AT_iterate]
  rw [bgct_integral_mFourier]
  by_cases hκ : κ = 0
  · subst hκ
    have : bgcAZ^[k] 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; funext m; fin_cases m <;> simp [bgcAZ]
    simp [this]
  · rw [if_neg hκ, if_neg (fun h => hκ (bgcAZ_iterate_eq_zero k h))]

/-- Integrals over the torus are integrals over `[0,1)²` of the lifted function. -/
theorem bgct_integral_torus {ι : Type} [Fintype ι] {f : UnitAddTorus ι → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫ x, f x = ∫ z in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f (bgcProj z) := by
  have h := (bgct_mp_torus (ι := ι))
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.measurable.aemeasurable hf]

end GelfondSarnak.LocalLaws
