import GelfondSarnak.LocalLaws.OstStatements
import GelfondSarnak.LocalLaws.OstWordRec
import GelfondSarnak.LocalLaws.OstCut
import GelfondSarnak.LocalLaws.ToolsReadoutMain
import GelfondSarnak.PisotNumeration.COstMain
import GelfondSarnak.PisotNumeration.COstUSingle
import GelfondSarnak.PisotNumeration.COstBoundary

/-!
# The digit and arc readouts

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions": "The digit at `i` is an exact
bounded readout of `P_{i+1}` using Lemma `c:ostrowski-detection` on `[i, i+1)`, with uniform
boundary neighbourhood area `O(u)` at radius `u`. For `V` use (cllt:o-identity) at each residue
`n ≡ c mod Bd` and hence a fixed arc function `e(jG_{P(c)+b}(x)/d)` at `x = αV/d`. The number of
its endpoints is uniformly bounded since only `f mod d` matters for `G_f`."

* `ostProj`, `ostLiftT`: the projection `ℝ^ι → 𝕋^ι` and the lift `𝕋^ι → [0,1)^ι`;
  `ost_volume_torus`: Haar measure is Lebesgue measure on `[0,1)^ι`.
* `ostJump f`: the points where `f` is not locally constant (a closed set; `f` is constant on
  the components of its complement).
* `ostDigitRd a A i`: the normalized digit readout on `𝕋²` (`d_i(v)/A` at `P_{i+1}(v)`), with
  its boundary estimate (`ost_digitRd_thick`).
* `ostArcRd`: the arc readout `e(jG_c(x)/d)` on `𝕋¹`, with its boundary estimate.
* `ost_readout_finite`: Lemma `a:readout-smoothing` for finite weighted point
  masses.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix Filter Topology UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-! ## The torus, its projection and lift -/

/-- The projection `ℝ^ι → 𝕋^ι`. -/
def ostProj {ι : Type} (y : ι → ℝ) : UnitAddTorus ι := fun m => ((y m : ℝ) : UnitAddCircle)

/-- The lift `𝕋^ι → [0,1)^ι`. -/
def ostLiftT {ι : Type} (x : UnitAddTorus ι) : ι → ℝ :=
  fun m => (AddCircle.equivIco (1 : ℝ) 0 (x m) : ℝ)

theorem ostLiftT_measurable {ι : Type} [Fintype ι] : Measurable (ostLiftT (ι := ι)) := by
  refine measurable_pi_iff.mpr fun m => ?_
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply m))

theorem ostLiftT_proj {ι : Type} (y : ι → ℝ) : ostLiftT (ostProj y) = fun m => Int.fract (y m) := by
  funext m
  simp only [ostLiftT, ostProj]
  rw [AddCircle.coe_equivIco_mk_apply]
  simp

theorem ostProj_liftT {ι : Type} (x : UnitAddTorus ι) : ostProj (ostLiftT x) = x := by
  funext m
  simp only [ostProj, ostLiftT]
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x m)

theorem ostLiftT_mem {ι : Type} (x : UnitAddTorus ι) (m : ι) : ostLiftT x m ∈ Set.Ico (0 : ℝ) 1 := by
  have := (AddCircle.equivIco (1 : ℝ) 0 (x m)).2
  simp only [zero_add] at this
  exact this

theorem ost_circle_coe_eq_iff (y y' : ℝ) :
    ((y : ℝ) : UnitAddCircle) = ((y' : ℝ) : UnitAddCircle) ↔ ∃ k : ℤ, y - y' = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; simp⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; simp⟩

theorem ostProj_eq_iff {ι : Type} (y y' : ι → ℝ) :
    ostProj y = ostProj y' ↔ ∃ n : ι → ℤ, ∀ m, y m - y' m = n m := by
  constructor
  · intro h
    have : ∀ m, ∃ k : ℤ, y m - y' m = k := fun m => (ost_circle_coe_eq_iff _ _).mp (congrFun h m)
    choose n hn using this
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    funext m
    exact (ost_circle_coe_eq_iff _ _).mpr ⟨n m, hn m⟩

theorem ostProj_sub_int {ι : Type} (y : ι → ℝ) (n : ι → ℤ) :
    ostProj (fun m => y m - n m) = ostProj y :=
  (ostProj_eq_iff _ _).mpr ⟨fun m => -n m, fun m => by push_cast; ring⟩

theorem ostLiftT_sub {ι : Type} (x : UnitAddTorus ι) (y : ι → ℝ) (hy : ostProj y = x) :
    ∃ n : ι → ℤ, ∀ m, ostLiftT x m = y m - n m := by
  have h := (ostProj_eq_iff (ostLiftT x) y).mp (by rw [ostProj_liftT, hy])
  obtain ⟨n, hn⟩ := h
  exact ⟨fun m => -n m, fun m => by push_cast; linarith [hn m]⟩

/-- A near lift: if `x = π(y)` and `x'` is a torus point, there is a lift `y'` of `x'` with
`‖y' − y‖ ≤ dist x' x`. -/
theorem ost_near_lift {ι : Type} [Fintype ι] (y : ι → ℝ) (x' : UnitAddTorus ι) :
    ∃ y' : ι → ℝ, ostProj y' = x' ∧ ∀ m, |y' m - y m| ≤ dist x' (ostProj y) := by
  set r : ι → ℝ := fun m => (ostLiftT x' m - y m) - round (ostLiftT x' m - y m) with hr
  refine ⟨fun m => y m + r m, ?_, fun m => ?_⟩
  · rw [← ostProj_liftT x']
    refine (ostProj_eq_iff _ _).mpr ⟨fun m => -round (ostLiftT x' m - y m), fun m => ?_⟩
    simp only [hr]; push_cast; ring
  · have h1 : |y m + r m - y m| = ‖(((ostLiftT x' m - y m : ℝ)) : UnitAddCircle)‖ := by
      rw [UnitAddCircle.norm_eq]; simp [hr]
    rw [h1, AddCircle.coe_sub, dist_eq_norm]
    have h2 : (((ostLiftT x' m : ℝ)) : UnitAddCircle) = x' m := by
      have := congrFun (ostProj_liftT x') m; simpa [ostProj] using this
    rw [h2]
    have h3 : x' m - ((y m : ℝ) : UnitAddCircle) = (x' - ostProj y) m := by simp [ostProj]
    rw [h3]
    exact norm_le_pi_norm (x' - ostProj y) m

/-! ## Haar measure on the torus -/

theorem ost_mp_circle :
    MeasurePreserving (fun y : ℝ => ((y : ℝ) : UnitAddCircle))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) volume := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at h
  rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]

theorem ost_mp_torus {ι : Type} [Fintype ι] :
    MeasurePreserving (ostProj (ι := ι))
      (volume.restrict (Set.univ.pi fun _ : ι => Set.Ico (0 : ℝ) 1)) volume := by
  have h := measurePreserving_pi (fun _ : ι => volume.restrict (Set.Ico (0 : ℝ) 1))
    (fun _ : ι => (volume : Measure UnitAddCircle)) (fun _ => ost_mp_circle)
  rw [← Measure.restrict_pi_pi] at h
  exact h

/-- Haar measure of a measurable set of `𝕋^ι` is the Lebesgue measure of its lift in
`[0,1)^ι`. -/
theorem ost_volume_torus {ι : Type} [Fintype ι] {U : Set (UnitAddTorus ι)} (hU : MeasurableSet U) :
    volume U = volume (ostProj ⁻¹' U ∩ Set.univ.pi fun _ : ι => Set.Ico (0 : ℝ) 1) := by
  rw [← (ost_mp_torus (ι := ι)).measure_preimage hU.nullMeasurableSet,
    Measure.restrict_apply ((ost_mp_torus (ι := ι)).measurable hU)]

/-! ## The jump set -/

/-- The points where `f` is not locally constant. -/
def ostJump {X : Type} [TopologicalSpace X] (f : X → ℂ) : Set X :=
  {x | ¬ ∀ᶠ y in 𝓝 x, f y = f x}

theorem ostJump_closed {X : Type} [TopologicalSpace X] (f : X → ℂ) : IsClosed (ostJump f) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [ostJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
  have h2 := hx.eventually_nhds
  filter_upwards [h2, hx] with x' h1 h3
  simp only [ostJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  filter_upwards [h1] with y hy
  rw [hy, h3]

theorem ostJump_const {X : Type} [TopologicalSpace X] (f : X → ℂ) :
    ∀ x ∈ (ostJump f)ᶜ, ∀ y ∈ connectedComponentIn (ostJump f)ᶜ x, f y = f x := by
  intro x hx y hy
  set u := {z : X | ∀ᶠ y in 𝓝 z, f y = f x}
  set v := {z : X | ∀ᶠ y in 𝓝 z, f y ≠ f x}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hv : IsOpen v := isOpen_setOfPred_eventually_nhds
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact hzv.self_of_nhds hzu.self_of_nhds
  have hsub : connectedComponentIn (ostJump f)ᶜ x ⊆ u ∪ v := by
    intro z hz
    have hz' : z ∈ (ostJump f)ᶜ := connectedComponentIn_subset _ _ hz
    simp only [ostJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hz'
    by_cases hfz : f z = f x
    · left; filter_upwards [hz'] with w hw; rw [hw, hfz]
    · right; filter_upwards [hz'] with w hw; rw [hw]; exact hfz
  have hx' := hx
  simp only [ostJump, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx'
  have hne : (connectedComponentIn (ostJump f)ᶜ x ∩ u).Nonempty :=
    ⟨x, mem_connectedComponentIn hx, hx'⟩
  have := (isPreconnected_connectedComponentIn).subset_left_of_subset_union hu hv huv hsub hne hy
  exact this.self_of_nhds

theorem ostJump_mul_const {X : Type} [TopologicalSpace X] (f : X → ℂ) {u : ℂ} (hu : u ≠ 0) :
    ostJump (fun x => u * f x) = ostJump f := by
  ext x
  simp only [ostJump, Set.mem_ofPred_eq, mul_right_inj' hu]

/-- If every lift of `x` has a neighbourhood on which `F` is constant, and `f ∘ π = F`, then
`x` is not a jump point. -/
theorem ost_not_jump {ι : Type} [Fintype ι] {f : UnitAddTorus ι → ℂ} {F : (ι → ℝ) → ℂ}
    (hfF : ∀ y, f (ostProj y) = F y) (y : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hloc : ∀ y' : ι → ℝ, (∀ m, |y' m - y m| < ε) → F y' = F y) : ostProj y ∉ ostJump f := by
  simp only [ostJump, Set.mem_ofPred_eq, not_not]
  have hball : Metric.ball (ostProj y) ε ∈ 𝓝 (ostProj y) := Metric.ball_mem_nhds _ hε
  filter_upwards [hball] with x' hx'
  obtain ⟨y', hy'1, hy'2⟩ := ost_near_lift y x'
  have hd : dist x' (ostProj y) < ε := hx'
  rw [← hy'1, hfF, hfF]
  exact hloc y' fun m => lt_of_le_of_lt (hy'2 m) hd

/-! ## The digit readout on `𝕋²` -/

variable {a : ℕ → ℕ} {A : ℕ}

open Classical in
/-- The words on `[i, i+1)` (by their values), as a finset. -/
def ostWords (a : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  (range (q a (i + 1))).filter (· ∈ topWords a i (i + 1))

/-- The torus cell of the word `M` on `[i, i+1)`, lifted to `ℝ²` (all integer translates). -/
def ostCellSet (a : ℕ → ℕ) (i M : ℕ) : Set (Fin 2 → ℝ) :=
  {y | ∃ n : Fin 2 → ℤ, y - castZ2 n ∈ torusCell a i (i + 1) M}

open Classical in
/-- The digit read off the cell containing `y ∈ ℝ²`. -/
def ostDigitF (a : ℕ → ℕ) (i : ℕ) (y : Fin 2 → ℝ) : ℂ :=
  ∑ M ∈ ostWords a i, if y ∈ ostCellSet a i M then (digit a i M : ℂ) else 0

/-- Paper: `cllt:o-llt`, proof: the normalized digit readout `d_i/A` on `𝕋²`. -/
def ostDigitRd (a : ℕ → ℕ) (A i : ℕ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  ostDigitF a i (ostLiftT x) / A

theorem ost_topWords_lt (hb : Bounded a A) {lo h M : ℕ} (_hlo : lo ≤ h) (hM : M ∈ topWords a lo h) :
    M < q a h := by
  obtain ⟨v, hv, rfl⟩ := hM
  have hval := ((cost_expansion_thm a A hb v).2.1 h hv).2.1
  refine lt_of_le_of_lt ?_ hv
  calc ∑ i ∈ Ico lo h, digit a i v * q a i ≤ ∑ i ∈ range h, digit a i v * q a i := by
        refine Finset.sum_le_sum_of_subset ?_
        intro x hx; simp only [mem_Ico, mem_range] at hx ⊢; omega
    _ = v := hval

theorem ost_mem_words (hb : Bounded a A) {i M : ℕ} :
    M ∈ ostWords a i ↔ M ∈ topWords a i (i + 1) := by
  classical
  simp only [ostWords, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨ost_topWords_lt hb (by omega) h, h⟩⟩

theorem ost_cell_measurable (i M : ℕ) : MeasurableSet (torusCell a i (i + 1) M) := by
  have : torusCell a i (i + 1) M = {y | ((M : ℝ) - 1 / 2 ≤ Hform a (i + 1) y ∧
      Hform a (i + 1) y < M + lowerCount a i M - 1 / 2) ∧
        Kform a (i + 1) y ∈ J a (i + 1) (cflag a (i + 1) M)} := by
    ext y; exact cost_cell_iff y
  rw [this]
  have c1 := (cost_H_cont (a := a) (i + 1)).measurable
  have c2 := (cost_K_cont (a := a) (i + 1)).measurable
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · exact measurableSet_le measurable_const c1
  · exact measurableSet_lt c1 measurable_const
  · exact c2 measurableSet_Ico

theorem ost_cellSet_measurable (i M : ℕ) : MeasurableSet (ostCellSet a i M) := by
  have : ostCellSet a i M = ⋃ n : Fin 2 → ℤ,
      (fun y : Fin 2 → ℝ => y - castZ2 n) ⁻¹' torusCell a i (i + 1) M := by
    ext y; simp [ostCellSet]
  rw [this]
  exact MeasurableSet.iUnion fun n => (measurable_id.sub_const _) (ost_cell_measurable i M)

theorem ostDigitF_measurable (i : ℕ) : Measurable (ostDigitF a i) := by
  classical
  unfold ostDigitF
  refine Finset.measurable_sum _ fun M _ => ?_
  exact Measurable.ite (ost_cellSet_measurable i M) measurable_const measurable_const

theorem ost_cellSet_shift (i M : ℕ) (y : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    y - castZ2 n ∈ ostCellSet a i M ↔ y ∈ ostCellSet a i M := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : y - castZ2 (n + m) = y - castZ2 n - castZ2 m := by
      funext k; simp [castZ2]; ring
    rw [this]; exact hm
  · rintro ⟨m, hm⟩
    refine ⟨m - n, ?_⟩
    have : y - castZ2 n - castZ2 (m - n) = y - castZ2 m := by
      funext k; simp [castZ2]
    rw [this]; exact hm

/-- `F(y)` is the digit of the unique cell containing `y`. -/
theorem ostDigitF_eq (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) (y : Fin 2 → ℝ) :
    ∃ M ∈ topWords a i (i + 1), (∃ n, y - castZ2 n ∈ torusCell a i (i + 1) M) ∧
      ostDigitF a i y = digit a i M := by
  classical
  obtain ⟨M, ⟨hM, hMy⟩, huniq⟩ := (cost_cell_tiling hb hi (Nat.lt_succ_self i)).1 y
  refine ⟨M, hM, hMy, ?_⟩
  unfold ostDigitF
  rw [Finset.sum_eq_single M]
  · have h1 : y ∈ ostCellSet a i M := hMy
    simp [h1]
  · intro M' hM' hne
    have h1 : y ∉ ostCellSet a i M' := fun hM'y =>
      hne (huniq M' ⟨(ost_mem_words hb).mp hM', hM'y⟩)
    simp [h1]
  · intro hn
    exact absurd ((ost_mem_words hb).mpr hM) hn

theorem ostDigitF_shift (i : ℕ) (y : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    ostDigitF a i (y - castZ2 n) = ostDigitF a i y := by
  classical
  unfold ostDigitF
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [ost_cellSet_shift]

theorem ostDigitRd_proj (i : ℕ) (y : Fin 2 → ℝ) :
    ostDigitRd a A i (ostProj y) = ostDigitF a i y / A := by
  unfold ostDigitRd
  obtain ⟨n, hn⟩ := ostLiftT_sub (ostProj y) y rfl
  have : ostLiftT (ostProj y) = y - castZ2 n := by
    funext m; rw [hn m]; simp [castZ2]
  rw [this, ostDigitF_shift]

theorem ostDigitF_norm_le (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) (y : Fin 2 → ℝ) :
    ‖ostDigitF a i y‖ ≤ A := by
  obtain ⟨M, -, -, hM⟩ := ostDigitF_eq hb hi y
  rw [hM, Complex.norm_natCast]
  exact_mod_cast ost_digit_le hb i M

theorem ostDigitRd_norm_le (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) (x : UnitAddTorus (Fin 2)) :
    ‖ostDigitRd a A i x‖ ≤ 1 := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
  unfold ostDigitRd
  rw [norm_div, Complex.norm_natCast, div_le_one (by linarith)]
  exact ostDigitF_norm_le hb hi _

theorem ostDigitRd_measurable (i : ℕ) : Measurable (ostDigitRd a A i) :=
  ((ostDigitF_measurable i).comp ostLiftT_measurable).div_const _

/-- The readout identity: `F(v b_{i+1}) = d_i(v)`. -/
theorem ostDigitF_read (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) (v : ℕ) :
    ostDigitF a i ((v : ℝ) • bvec a (i + 1)) = digit a i v := by
  obtain ⟨M, hM, ⟨n, hn⟩, hF⟩ := ostDigitF_eq hb hi ((v : ℝ) • bvec a (i + 1))
  rw [hF]
  obtain ⟨n₀, hn₀⟩ := cost_torus_lift (a := a) (i + 1) (v : ℤ)
  have hx : (alpha a * (v : ℤ)) • lvec a (i + 1) - castZ2 (n - n₀) ∈ torusCell a i (i + 1) M := by
    have : (alpha a * ((v : ℤ) : ℝ)) • lvec a (i + 1) - castZ2 (n - n₀) =
        (v : ℝ) • bvec a (i + 1) - castZ2 n := by
      funext k
      have hk := congrFun hn₀ k
      simp only [Pi.sub_apply, Int.cast_natCast] at hk ⊢
      simp only [castZ2, Pi.sub_apply, Int.cast_sub]
      linarith
    rw [this]; exact hn
  have hread := ((cost_cell_tiling hb hi (Nat.lt_succ_self i)).2 _ M hM).mp ⟨_, hx⟩ i le_rfl
    (Nat.lt_succ_self i)
  have hcirc := (cost_det_circle a A hb).2.2.2.1 v i
  push_cast at hread
  rw [← hread, hcirc]

/-- The readout identity on the torus. -/
theorem ostDigitRd_read (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) (v : ℕ) :
    ostDigitRd a A i (ostProj ((v : ℝ) • bvec a (i + 1))) = (digit a i v : ℂ) / A := by
  rw [ostDigitRd_proj, ostDigitF_read hb hi]

/-- Jump points of the digit readout lie on cell boundaries, for every lift. -/
theorem ostDigitRd_jump (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) (y : Fin 2 → ℝ)
    (hy : ostProj y ∈ ostJump (ostDigitRd a A i)) :
    ∃ M ∈ topWords a i (i + 1), ∃ n : Fin 2 → ℤ,
      y - castZ2 n ∈ frontier (torusCell a i (i + 1) M) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM, ⟨n, hn⟩, hF⟩ := ostDigitF_eq hb hi y
  have hint : y - castZ2 n ∈ interior (torusCell a i (i + 1) M) := by
    have h1 := hcon M hM n
    rw [frontier, Set.mem_sdiff, not_and, not_not] at h1
    exact h1 (subset_closure hn)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  refine ost_not_jump (F := fun y => ostDigitF a i y / A) (fun y => ostDigitRd_proj i y) y hε ?_ hy
  intro y' hy'
  have hmem : y' - castZ2 n ∈ torusCell a i (i + 1) M := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : y' - castZ2 n - (y - castZ2 n) = y' - y := by abel
    rw [this, pi_norm_lt_iff hε]
    intro m; rw [Pi.sub_apply, Real.norm_eq_abs]; exact hy' m
  obtain ⟨M', hM', ⟨n', hn'⟩, hF'⟩ := ostDigitF_eq hb hi y'
  have huniq := ((cost_cell_tiling hb hi (Nat.lt_succ_self i)).1 y').unique
    ⟨hM', n', hn'⟩ ⟨hM, n, hmem⟩
  rw [hF', hF, huniq]

/-- The boundary estimate of the digit readouts, uniformly in `a` (with bound `A`) and `i`. -/
theorem ostDigitRd_thick (A : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ i, 1 ≤ i →
    ∀ δ : ℝ, 0 < δ →
      volume (Metric.thickening δ (ostJump (ostDigitRd a A i))) ≤ ENNReal.ofReal (B * δ) := by
  obtain ⟨C, hC, hbd⟩ := cost_det_cell_boundary A
  refine ⟨max 1 (C * (A + 1)), le_max_left _ _, fun a hb i hi δ hδ => ?_⟩
  set Γ := ostJump (ostDigitRd a A i)
  have hU : MeasurableSet (Metric.thickening δ Γ) := Metric.isOpen_thickening.measurableSet
  rw [ost_volume_torus hU]
  have hsub : ostProj ⁻¹' Metric.thickening δ Γ ∩ (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) ⊆
      {y : Fin 2 → ℝ | (∀ m, y m ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ M ∈ topWords a i (i + 1),
        ∃ n, y - castZ2 n ∈ Metric.thickening δ (frontier (torusCell a i (i + 1) M))} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨fun m => (Set.mem_univ_pi.mp hy2) m, ?_⟩
    obtain ⟨γ, hγ, hdist⟩ := Metric.mem_thickening_iff.mp hy1
    obtain ⟨γ', hγ'1, hγ'2⟩ := ost_near_lift y γ
    rw [← hγ'1] at hγ
    obtain ⟨M, hM, n, hfr⟩ := ostDigitRd_jump hb hi γ' hγ
    refine ⟨M, hM, n, Metric.mem_thickening_iff.mpr ⟨_, hfr, ?_⟩⟩
    rw [dist_eq_norm]
    have : y - castZ2 n - (γ' - castZ2 n) = y - γ' := by abel
    rw [this, pi_norm_lt_iff hδ]
    intro m
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    refine lt_of_le_of_lt (hγ'2 m) ?_
    rw [dist_comm]; exact hdist
  refine (measure_mono hsub).trans ((hbd a hb i (i + 1) hi (Nat.lt_succ_self i) δ hδ).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hq0 := cost_q_pos_real hb i
  have hq : (q a (i + 1) : ℝ) / q a i ≤ A + 1 := by
    rw [div_le_iff₀ hq0]; exact_mod_cast cost_q_succ_le hb i
  have h1 : C * (q a (i + 1) / q a i) * δ ≤ C * (A + 1) * δ := by gcongr
  have h2 : C * (A + 1) * δ ≤ max 1 (C * (A + 1)) * δ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  linarith

/-! ## The arc readout on `𝕋¹` -/

theorem ost_eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  unfold eR; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ost_eR_norm (x : ℝ) : ‖eR x‖ = 1 := by
  unfold eR; rw [Complex.norm_exp]; simp

/-- `e(jG_c(x)/d)` on `ℝ`. -/
def ostArcF (a : ℕ → ℕ) (d j₀ : ℕ) (rS sS c : ℤ) (j : ℕ) (x : ℝ) : ℂ :=
  eR ((j : ℝ) * (Gres a d j₀ rS sS c x : ℝ) / d)

/-- Paper: `cllt:o-llt`, proof: the arc readout `e(jG_c(x)/d)` on `𝕋¹`. -/
def ostArcRd (a : ℕ → ℕ) (d j₀ : ℕ) (rS sS c : ℤ) (j : ℕ) (x : UnitAddTorus (Fin 1)) : ℂ :=
  ostArcF a d j₀ rS sS c j (ostLiftT x 0)

theorem ostArcF_periodic (hb : Bounded a A) (d j₀ : ℕ) (rS sS c : ℤ) (j : ℕ) (x : ℝ) (n : ℤ) :
    ostArcF a d j₀ rS sS c j (x - n) = ostArcF a d j₀ rS sS c j x := by
  unfold ostArcF
  have hper : Function.Periodic (Gres a d j₀ rS sS c) 1 := fun θ => costu_Gres_periodic hb θ
  have := hper.sub_int_mul_eq (x := x) n
  rw [mul_one] at this
  rw [this]

theorem ostArcRd_proj (hb : Bounded a A) (d j₀ : ℕ) (rS sS c : ℤ) (j : ℕ) (y : Fin 1 → ℝ) :
    ostArcRd a d j₀ rS sS c j (ostProj y) = ostArcF a d j₀ rS sS c j (y 0) := by
  unfold ostArcRd
  obtain ⟨n, hn⟩ := ostLiftT_sub (ostProj y) y rfl
  rw [hn 0, ostArcF_periodic hb]

theorem ostArcRd_norm (d j₀ : ℕ) (rS sS c : ℤ) (j : ℕ) (x : UnitAddTorus (Fin 1)) :
    ‖ostArcRd a d j₀ rS sS c j x‖ = 1 := by
  unfold ostArcRd ostArcF
  exact ost_eR_norm _

theorem ostArcRd_measurable (hb : Bounded a A) (d j₀ : ℕ) (rS sS c : ℤ) (j : ℕ) :
    Measurable (ostArcRd a d j₀ rS sS c j) := by
  unfold ostArcRd ostArcF eR
  have h1 : Measurable fun x : UnitAddTorus (Fin 1) => Gres a d j₀ rS sS c (ostLiftT x 0) :=
    (costu_Gres_measurable hb d j₀ rS sS c).comp ((measurable_pi_apply 0).comp ostLiftT_measurable)
  have h2 : Measurable fun x : UnitAddTorus (Fin 1) => ((Gres a d j₀ rS sS c (ostLiftT x 0) : ℤ) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp h1
  refine Complex.measurable_exp.comp ?_
  refine measurable_const.mul ?_
  refine Complex.measurable_ofReal.comp ?_
  exact (h2.const_mul _).div_const _

/-- The residue enters only through a unimodular constant factor. -/
theorem ostArcRd_shift (d j₀ : ℕ) (rS sS c : ℤ) (j : ℕ) (x : UnitAddTorus (Fin 1)) :
    ostArcRd a d j₀ rS sS c j x =
      eR ((j : ℝ) * (rS * c : ℤ) / d) * ostArcRd a d j₀ rS sS 0 j x := by
  unfold ostArcRd ostArcF
  rw [← ost_eR_add]
  congr 1
  simp only [Gres]
  push_cast
  ring

/-- Local constancy of an arc reading away from its cut points and `0`. -/
theorem ost_arc_local {f : ℝ → ℤ} {F : Finset ℝ}
    (hF : ∀ x y, 0 ≤ x → x ≤ y → y < 1 → (∀ b ∈ F, ¬ (x < b ∧ b ≤ y)) → f x = f y)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hxF : x ∉ insert 0 F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x', |x' - x| < ε → f x' = f x := by
  classical
  set S : Finset ℝ := insert 1 (insert 0 F)
  have hSne : (S.image fun b => |b - x|).Nonempty := (Finset.insert_nonempty _ _).image _
  set ε := (S.image fun b => |b - x|).min' hSne
  have hεle : ∀ b ∈ S, ε ≤ |b - x| := fun b hb =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)
  have hεpos : 0 < ε := by
    obtain ⟨b, hb, hbε⟩ := Finset.mem_image.mp (Finset.min'_mem _ hSne)
    rw [show ε = |b - x| from hbε.symm, abs_pos, sub_ne_zero]
    rintro rfl
    rcases Finset.mem_insert.mp hb with h | h
    · exact absurd h (ne_of_lt hx1)
    · exact hxF h
  refine ⟨ε, hεpos, fun x' hx' => ?_⟩
  have h0 := hεle 0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h1 := hεle 1 (Finset.mem_insert_self _ _)
  rw [zero_sub, abs_neg, abs_of_nonneg hx0] at h0
  rw [abs_of_pos (by linarith)] at h1
  have hx'0 : 0 ≤ x' := by have := (abs_lt.mp hx').1; linarith
  have hx'1 : x' < 1 := by have := (abs_lt.mp hx').2; linarith
  have key : ∀ u v, 0 ≤ u → u ≤ v → v < 1 → (u = x ∨ v = x) → |v - u| < ε → f u = f v := by
    intro u v hu huv hv hor hdist
    refine hF u v hu huv hv fun b hb ⟨hub, hbv⟩ => ?_
    have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)
    have := hεle b hbS
    rcases hor with rfl | rfl
    · rw [abs_of_pos (by linarith)] at this
      rw [abs_of_nonneg (by linarith)] at hdist
      linarith
    · rw [abs_of_nonpos (by linarith)] at this
      rw [abs_of_nonneg (by linarith)] at hdist
      linarith
  rcases le_total x' x with h | h
  · exact key x' x hx'0 h hx1 (Or.inr rfl) (by rw [abs_sub_comm]; exact hx')
  · exact (key x x' hx0 h hx'1 (Or.inl rfl) hx').symm

/-- The cut set of the arc readout: the cut points of `G_0` and `0`. -/
theorem ostArcRd_jump (hb : Bounded a A) (j₀ : ℕ) (rS sS : ℤ) :
    ∃ F : Finset ℝ, ∀ (c : ℤ) (j : ℕ) (x : UnitAddTorus (Fin 1)),
      x ∈ ostJump (ostArcRd a (dAlpha a A) j₀ rS sS c j) → ostLiftT x 0 ∈ F := by
  classical
  obtain ⟨-, F, hF⟩ := (cost_residue_arcs_thm a A hb j₀ rS sS).2 0
  refine ⟨insert 0 F, fun c j x hx => ?_⟩
  have hjump : ostJump (ostArcRd a (dAlpha a A) j₀ rS sS c j) =
      ostJump (ostArcRd a (dAlpha a A) j₀ rS sS 0 j) := by
    have : ostArcRd a (dAlpha a A) j₀ rS sS c j = fun x =>
        eR ((j : ℝ) * (rS * c : ℤ) / dAlpha a A) * ostArcRd a (dAlpha a A) j₀ rS sS 0 j x := by
      funext x; exact ostArcRd_shift _ _ _ _ _ _ x
    rw [this, ostJump_mul_const]
    rw [← norm_ne_zero_iff, ost_eR_norm]; exact one_ne_zero
  rw [hjump] at hx
  by_contra hcon
  obtain ⟨ε, hε, hloc⟩ := ost_arc_local hF (ostLiftT_mem x 0).1 (ostLiftT_mem x 0).2 hcon
  have hx' : ostProj (ostLiftT x) ∈ ostJump (ostArcRd a (dAlpha a A) j₀ rS sS 0 j) := by
    rw [ostProj_liftT]; exact hx
  refine ost_not_jump (F := fun y => ostArcF a (dAlpha a A) j₀ rS sS 0 j (y 0))
    (fun y => ostArcRd_proj hb _ _ _ _ _ _ y) (ostLiftT x) hε (fun y' hy' => ?_) hx'
  simp only [ostArcF]
  rw [hloc (y' 0) (hy' 0)]

theorem ost_volume_ball_circle (z : UnitAddTorus (Fin 1)) {δ : ℝ} (hδ : 0 < δ) :
    volume (Metric.ball z δ) ≤ ENNReal.ofReal (2 * δ) := by
  refine (measure_mono Metric.ball_subset_closedBall).trans ?_
  rw [closedBall_pi z hδ.le, volume_pi_pi]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  rw [AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- The boundary estimate of the arc readouts, uniformly in the residue and the frequency. -/
theorem ostArcRd_thick (hb : Bounded a A) (j₀ : ℕ) (rS sS : ℤ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (c : ℤ) (j : ℕ) (δ : ℝ), 0 < δ →
      volume (Metric.thickening δ (ostJump (ostArcRd a (dAlpha a A) j₀ rS sS c j))) ≤
        ENNReal.ofReal (B * δ) := by
  classical
  obtain ⟨F, hF⟩ := ostArcRd_jump hb j₀ rS sS
  refine ⟨max (1 : ℝ) (2 * (F.card : ℝ)), le_max_left _ _, fun c j δ hδ => ?_⟩
  have hsub : Metric.thickening δ (ostJump (ostArcRd a (dAlpha a A) j₀ rS sS c j)) ⊆
      ⋃ b ∈ F, Metric.ball (ostProj (fun _ : Fin 1 => b)) δ := by
    intro x hx
    obtain ⟨γ, hγ, hdist⟩ := Metric.mem_thickening_iff.mp hx
    have hb' := hF c j γ hγ
    have hγeq : γ = ostProj (fun _ : Fin 1 => ostLiftT γ 0) := by
      conv_lhs => rw [← ostProj_liftT γ]
      congr 1; funext m; rw [Subsingleton.elim m 0]
    refine Set.mem_biUnion hb' ?_
    rw [Metric.mem_ball, ← hγeq]; exact hdist
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ b ∈ F, volume (Metric.ball (ostProj (fun _ : Fin 1 => b)) δ)
      ≤ ∑ _b ∈ F, ENNReal.ofReal (2 * δ) :=
        Finset.sum_le_sum fun b _ => ost_volume_ball_circle _ hδ
    _ = ENNReal.ofReal (F.card * (2 * δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (max (1 : ℝ) (2 * (F.card : ℝ)) * δ) := by
        apply ENNReal.ofReal_le_ofReal
        have : (2 * F.card : ℝ) * δ ≤ max (1 : ℝ) (2 * (F.card : ℝ)) * δ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
        linarith

/-! ## Characters at projected points -/

theorem ost_mFourier_proj {ι : Type} [Fintype ι] (k : ι → ℤ) (y : ι → ℝ) :
    mFourier k (ostProj y) = eR (∑ m, (k m : ℝ) * y m) := by
  rw [mFourier_apply']
  simp only [ostProj, fourier_coe_apply]
  rw [← Complex.exp_sum]
  unfold eR
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [div_one]; ring

/-! ## Finite weighted point masses -/

/-- The measure `∑_{n ∈ S} w(n) δ_{Y(n)}`. -/
def ostPtMeasure {Ω : Type} [MeasurableSpace Ω] (S : Finset ℕ) (wt : ℕ → ℝ) (Y : ℕ → Ω) :
    Measure Ω :=
  ∑ n ∈ S, ENNReal.ofReal (wt n) • Measure.dirac (Y n)

theorem ost_integral_pt {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset ℕ) {wt : ℕ → ℝ} (hwt : ∀ n ∈ S, 0 ≤ wt n) (Y : ℕ → Ω) (g : Ω → E) :
    ∫ x, g x ∂(ostPtMeasure S wt Y) = ∑ n ∈ S, wt n • g (Y n) := by
  unfold ostPtMeasure
  rw [integral_finsetSum_measure (fun n _ => Integrable.smul_measure
    (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hwt n hn)]

theorem ost_pt_univ {Ω : Type} [MeasurableSpace Ω] (S : Finset ℕ) {wt : ℕ → ℝ}
    (hwt : ∀ n ∈ S, 0 ≤ wt n) (Y : ℕ → Ω) :
    ostPtMeasure S wt Y Set.univ = ENNReal.ofReal (∑ n ∈ S, wt n) := by
  unfold ostPtMeasure
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [ENNReal.ofReal_sum_of_nonneg hwt]

/-- Lemma `a:readout-smoothing` (`ReadoutSmoothingStatement`) for finite weighted
point masses, with the jump set `ostJump f`. -/
theorem ost_readout_finite (hRS : ReadoutSmoothingStatement) (ι : Type) [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : UnitAddTorus ι → ℂ) (B : ℝ) (K : ℕ) (η : ℝ) (S : Finset ℕ)
      (wt : ℕ → ℝ) (Y : ℕ → UnitAddTorus ι),
      Measurable f → (∀ x, ‖f x‖ ≤ 1) → 1 ≤ B →
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 →
        volume (Metric.thickening δ (ostJump f)) ≤ ENNReal.ofReal (B * δ)) →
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
  set ν := ostPtMeasure S wt Y
  have hν : ν Set.univ ≤ 1 := by
    rw [ost_pt_univ S hwt Y, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hsum
  have hfour' : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      ‖∫ x, mFourier k x ∂ν‖ ≤ η := by
    intro k hk hkK
    rw [ost_integral_pt S hwt Y]
    simp only [Complex.real_smul]
    exact hfour k hk hkK
  obtain ⟨h1, h2, h3, h4⟩ := hmain f (ostJump f) B ν K η hf hf1 (ostJump_closed f)
    (ostJump_const f) hB hthick hν hK hfour'
  refine ⟨?_, h2, h3, h4⟩
  have h5 : ∫ x, ‖f x - fejerSmooth K f x‖ ∂ν =
      ∑ n ∈ S, wt n * ‖f (Y n) - fejerSmooth K f (Y n)‖ := by
    rw [ost_integral_pt S hwt Y]; simp [smul_eq_mul]
  rw [← h5]
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1

end GelfondSarnak.LocalLaws
