import GelfondSarnak.LocalLaws.FibStatements
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Block averaging: the integral identity

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-block-averaging`, first paragraph:
"every class is averaged by a measure-preserving piecewise translation, and these averages
commute on disjoint blocks."

* `fibavg_integral_translate`: Haar invariance of `∫_{[0,1)^n}` for `ℤ^n`-periodic integrands;
* `fibavg_single`: one class average preserves the integral (mass transport over the
  translation vectors `a ∈ ℤ^n`: the piece `{x : a ∈ cls x}` is carried by `x ↦ x + φa` onto
  the piece `{y : -a ∈ cls y}`, with the same class size);
* `fibavg_insert`: the joint class average at `insert k₀ K` is the class average at `k₀` of the
  joint class average at `K` (commutation on disjoint blocks);
* `fibBlockAveragingIdentity_holds`: Paper, `cllt:fibonacci-block-averaging`, identity.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory
open scoped goldenRatio

/-! ### Haar invariance on the cube -/

lemma fibavg_mp_circle : MeasurePreserving (fun y : ℝ => (y : UnitAddCircle))
    (volume.restrict (Set.Ico (0 : ℝ) 1)) volume := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at h
  rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]

/-- The projection `ℝ^n → 𝕋^n`. -/
def fibavgProj {n : ℕ} (x : Fin n → ℝ) : Fin n → UnitAddCircle := fun i => (x i : UnitAddCircle)

lemma fibavg_mp_cube (n : ℕ) :
    MeasurePreserving (fibavgProj (n := n)) (volume.restrict (fibCube n)) volume := by
  have h := measurePreserving_pi (fun _ : Fin n => volume.restrict (Set.Ico (0 : ℝ) 1))
    (fun _ : Fin n => (volume : Measure UnitAddCircle)) (fun _ => fibavg_mp_circle)
  rw [← Measure.restrict_pi_pi] at h
  exact h

/-- The lift `𝕋^n → [0,1)^n`. -/
def fibavgLift {n : ℕ} (t : Fin n → UnitAddCircle) : Fin n → ℝ :=
  fun i => ((AddCircle.equivIco 1 0 (t i) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)

lemma fibavgLift_measurable (n : ℕ) : Measurable (fibavgLift (n := n)) :=
  Measurable.of_eval fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply i))

lemma fibavg_coe_eq_coe {x y : ℝ} (h : (x : UnitAddCircle) = y) : ∃ m : ℤ, x = y + m := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by simp only [zsmul_eq_mul, mul_one] at hk; push_cast; linarith⟩

lemma fibavgLift_proj {n : ℕ} (x : Fin n → ℝ) :
    ∃ m : Fin n → ℤ, fibavgLift (fibavgProj x) = x + fibCastZ m := by
  have h : ∀ i, ∃ m : ℤ, fibavgLift (fibavgProj x) i = x i + m := fun i =>
    fibavg_coe_eq_coe ((AddCircle.equivIco 1 0).symm_apply_apply _)
  choose m hm using h
  exact ⟨m, funext fun i => by rw [hm i]; rfl⟩

lemma fibavgProj_add {n : ℕ} (x v : Fin n → ℝ) :
    fibavgProj (x + v) = fibavgProj x + fibavgProj v := by
  funext i; simp [fibavgProj]

/-- A `ℤ^n`-periodic function is read through the lift. -/
lemma fibavg_lift_comp {n : ℕ} {β : Type*} {f : (Fin n → ℝ) → β}
    (hf : ∀ x (m : Fin n → ℤ), f (x + fibCastZ m) = f x) (x : Fin n → ℝ) :
    f (fibavgLift (fibavgProj x)) = f x := by
  obtain ⟨m, hm⟩ := fibavgLift_proj x
  rw [hm, hf]

/-- Paper: cllt:fibonacci-block-averaging. Haar invariance of the cube integral of a
measurable `ℤ^n`-periodic function under real translations. -/
theorem fibavg_integral_translate {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hfm : Measurable f)
    (hf : ∀ x (m : Fin n → ℤ), f (x + fibCastZ m) = f x) (v : Fin n → ℝ) :
    ∫ x in fibCube n, f (x + v) = ∫ x in fibCube n, f x := by
  set g : (Fin n → UnitAddCircle) → ℂ := fun t => f (fibavgLift t)
  have hgm : Measurable g := hfm.comp (fibavgLift_measurable n)
  have hmp := fibavg_mp_cube n
  have key : ∀ s : Fin n → UnitAddCircle, ∫ x in fibCube n, g (fibavgProj x + s) =
      ∫ t, g (t + s) := by
    intro s
    have h1 := integral_map (μ := volume.restrict (fibCube n)) hmp.measurable.aemeasurable
      (f := fun t => g (t + s))
      (by rw [hmp.map_eq]; exact (hgm.comp (measurable_add_const s)).aestronglyMeasurable)
    rw [hmp.map_eq] at h1
    exact h1.symm
  have e1 : ∀ x, f (x + v) = g (fibavgProj x + fibavgProj v) := fun x => by
    simp only [g]; rw [← fibavgProj_add, fibavg_lift_comp hf]
  have e2 : ∀ x, f x = g (fibavgProj x + 0) := fun x => by
    simp only [g, add_zero]; rw [fibavg_lift_comp hf]
  calc ∫ x in fibCube n, f (x + v) = ∫ x in fibCube n, g (fibavgProj x + fibavgProj v) :=
        integral_congr_ae (Filter.Eventually.of_forall e1)
    _ = ∫ t, g t := by rw [key, integral_add_right_eq_self]
    _ = ∫ x in fibCube n, g (fibavgProj x + 0) := by rw [key]; simp
    _ = ∫ x in fibCube n, f x := integral_congr_ae (Filter.Eventually.of_forall fun x => (e2 x).symm)

lemma fibavg_vol_cube (n : ℕ) : volume (fibCube n) = 1 := by
  unfold fibCube; rw [volume_pi_pi]; simp [Real.volume_Ico]

/-! ### Measurability of class-valued data -/

section meas

variable {n : ℕ}

lemma fibavg_meas_set {S : (Fin n → ℝ) → Finset (Fin n → ℤ)}
    (hS : ∀ s, MeasurableSet {x | S x = s}) (T : Set (Finset (Fin n → ℤ))) :
    MeasurableSet {x | S x ∈ T} := by
  have : {x | S x ∈ T} = ⋃ s ∈ T, {x | S x = s} := by ext x; simp
  rw [this]; exact MeasurableSet.biUnion (Set.to_countable T) fun s _ => hS s

lemma fibavg_meas_comp {β : Type*} [MeasurableSpace β]
    {c : (Fin n → ℝ) → Finset (Fin n → ℤ)} (hc : ∀ s, MeasurableSet {x | c x = s})
    (Φ : Finset (Fin n → ℤ) → β) : Measurable fun x => Φ (c x) := by
  letI : MeasurableSpace (Finset (Fin n → ℤ)) := ⊤
  have hcm : Measurable c := measurable_to_countable' fun s => hc s
  exact (measurable_from_top (f := Φ)).comp hcm

lemma fibavg_meas_comp₂ {β : Type*} [MeasurableSpace β]
    {c : (Fin n → ℝ) → Finset (Fin n → ℤ)} (hc : ∀ s, MeasurableSet {x | c x = s})
    (Φ : Finset (Fin n → ℤ) → (Fin n → ℝ) → β) (hΦ : ∀ s, Measurable (Φ s)) :
    Measurable fun x => Φ (c x) x := by
  letI : MeasurableSpace (Finset (Fin n → ℤ)) := ⊤
  haveI : MeasurableSingletonClass (Finset (Fin n → ℤ)) := ⟨fun _ => trivial⟩
  have hcm : Measurable c := measurable_to_countable' fun s => hc s
  have h2 : Measurable fun p : (Fin n → ℝ) × Finset (Fin n → ℤ) => Φ p.2 p.1 :=
    measurable_from_prod_countable_left fun s => hΦ s
  exact h2.comp (measurable_id.prodMk hcm)

end meas

/-! ### Translations -/

lemma fibavg_shift_zero {n : ℕ} (x : Fin n → ℝ) : fibShift x 0 = x := by
  funext i; simp [fibShift]

lemma fibavg_shift_shift {n : ℕ} (x : Fin n → ℝ) (a b : Fin n → ℤ) :
    fibShift (fibShift x a) b = fibShift x (a + b) := by
  funext i; simp only [fibShift, Pi.add_apply, Int.cast_add]; ring

lemma fibavg_shift_add_int {n : ℕ} (x : Fin n → ℝ) (a m : Fin n → ℤ) :
    fibShift (x + fibCastZ m) a = fibShift x a + fibCastZ m := by
  funext i; simp only [fibShift, Pi.add_apply, fibCastZ]; ring

lemma fibavg_shift_eq_add {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℤ) :
    fibShift x a = x + fun i => φ * (a i : ℝ) := rfl

lemma fibavg_shift_measurable {n : ℕ} (a : Fin n → ℤ) :
    Measurable fun x : Fin n → ℝ => fibShift x a := by
  rw [show (fun x : Fin n → ℝ => fibShift x a) = fun x => x + fun i => φ * (a i : ℝ) from rfl]
  exact measurable_add_const _

/-! ### The sum over translation vectors -/

/-- Integral of a finite sum over a measurable class of translation vectors, as a sum over all
translation vectors. -/
lemma fibavg_integral_sum {n : ℕ} {S : (Fin n → ℝ) → Finset (Fin n → ℤ)}
    (hS : ∀ s, MeasurableSet {x | S x = s}) (f : (Fin n → ℤ) → (Fin n → ℝ) → ℂ)
    (hf : ∀ a, Measurable (f a)) {C : ℝ} (hC : ∀ x, ∑ a ∈ S x, ‖f a x‖ ≤ C) :
    ∫ x in fibCube n, ∑ a ∈ S x, f a x =
      ∑' a, ∫ x in fibCube n, (if a ∈ S x then f a x else 0) := by
  classical
  have hF : ∀ a, Measurable fun x => if a ∈ S x then f a x else 0 := fun a =>
    Measurable.ite (fibavg_meas_set hS {s | a ∈ s}) (hf a) measurable_const
  have hpt : ∀ x, ∑ a ∈ S x, f a x = ∑' a, (if a ∈ S x then f a x else 0) := fun x => by
    rw [tsum_eq_sum (s := S x) fun a ha => if_neg ha]
    exact sum_congr rfl fun a ha => (if_pos ha).symm
  simp_rw [hpt]
  refine integral_tsum (fun a => (hF a).aestronglyMeasurable) ?_
  rw [← lintegral_tsum fun a => (hF a).enorm.aemeasurable]
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in fibCube n, ENNReal.ofReal C) ?_
    (lintegral_mono fun x => ?_)
  · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      fibavg_vol_cube, mul_one]
    exact ENNReal.ofReal_ne_top
  · rw [tsum_eq_sum (s := S x) fun a ha => by simp [ha]]
    calc ∑ a ∈ S x, ‖if a ∈ S x then f a x else 0‖ₑ = ∑ a ∈ S x, ‖f a x‖ₑ :=
          sum_congr rfl fun a ha => by rw [if_pos ha]
      _ = ENNReal.ofReal (∑ a ∈ S x, ‖f a x‖) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
          exact sum_congr rfl fun a _ => (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC x)

/-! ### One class -/

/-- The average over one class. -/
def fibavgP {n : ℕ} (cl : (Fin n → ℝ) → Finset (Fin n → ℤ)) (H : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) : ℂ :=
  ((cl x).card : ℂ)⁻¹ * ∑ a ∈ cl x, H (fibShift x a)

/-- One class of `FibClasses`. -/
structure FibAvgClass (n : ℕ) (cl : (Fin n → ℝ) → Finset (Fin n → ℤ)) : Prop where
  zero_mem : ∀ x, (0 : Fin n → ℤ) ∈ cl x
  periodic : ∀ x (m : Fin n → ℤ), cl (x + fibCastZ m) = cl x
  measurable : ∀ s, MeasurableSet {x | cl x = s}
  shift : ∀ x, ∀ a ∈ cl x, cl (fibShift x a) = (cl x).image (· - a)

lemma FibClasses.cls {n : ℕ} {K : Finset ℕ} {cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ)}
    (h : FibClasses n K cls) {k : ℕ} (hk : k ∈ K) : FibAvgClass n (cls k) :=
  ⟨h.zero_mem k hk, h.periodic k hk, h.measurable k hk, h.shift k hk⟩

lemma FibClasses.mono {n : ℕ} {K K' : Finset ℕ} {cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ)}
    (h : FibClasses n K cls) (hKK : K' ⊆ K) : FibClasses n K' cls :=
  ⟨fun k hk => h.zero_mem k (hKK hk), fun k hk => h.periodic k (hKK hk),
    fun k hk => h.measurable k (hKK hk), fun k hk => h.shift k (hKK hk),
    fun k hk k' hk' => h.commute k (hKK hk) k' (hKK hk')⟩

section single

variable {n : ℕ} {cl : (Fin n → ℝ) → Finset (Fin n → ℤ)}

lemma FibAvgClass.card_pos (h : FibAvgClass n cl) (x : Fin n → ℝ) : 0 < (cl x).card :=
  Finset.card_pos.mpr ⟨0, h.zero_mem x⟩

lemma FibAvgClass.neg_mem_iff (h : FibAvgClass n cl) (x : Fin n → ℝ) (a : Fin n → ℤ) :
    -a ∈ cl (fibShift x a) ↔ a ∈ cl x := by
  constructor
  · intro ha
    have e : fibShift (fibShift x a) (-a) = x := by
      rw [fibavg_shift_shift, add_neg_cancel, fibavg_shift_zero]
    have := h.shift _ _ ha
    rw [e] at this
    rw [this, mem_image]
    exact ⟨0, h.zero_mem _, by simp⟩
  · intro ha
    rw [h.shift x a ha, mem_image]
    exact ⟨0, h.zero_mem x, by simp⟩

lemma FibAvgClass.card_shift (h : FibAvgClass n cl) {x : Fin n → ℝ} {a : Fin n → ℤ}
    (ha : a ∈ cl x) : (cl (fibShift x a)).card = (cl x).card := by
  rw [h.shift x a ha, card_image_of_injective _ (sub_left_injective)]

lemma fibavgP_measurable (h : FibAvgClass n cl) {H : (Fin n → ℝ) → ℂ} (hH : Measurable H) :
    Measurable (fibavgP cl H) := by
  refine fibavg_meas_comp₂ h.measurable
    (fun s x => ((s.card : ℂ))⁻¹ * ∑ a ∈ s, H (fibShift x a)) fun s => ?_
  exact measurable_const.mul (Finset.measurable_sum _ fun a _ =>
    hH.comp (fibavg_shift_measurable a))

lemma fibavgP_periodic (h : FibAvgClass n cl) {H : (Fin n → ℝ) → ℂ}
    (hH : ∀ x (m : Fin n → ℤ), H (x + fibCastZ m) = H x) (x : Fin n → ℝ) (m : Fin n → ℤ) :
    fibavgP cl H (x + fibCastZ m) = fibavgP cl H x := by
  unfold fibavgP
  rw [h.periodic]
  congr 1
  exact sum_congr rfl fun a _ => by rw [fibavg_shift_add_int, hH]

lemma fibavgP_bound (h : FibAvgClass n cl) {H : (Fin n → ℝ) → ℂ} {C : ℝ}
    (hC : ∀ x, ‖H x‖ ≤ C) (x : Fin n → ℝ) : ‖fibavgP cl H x‖ ≤ C := by
  unfold fibavgP
  have hpos : (0 : ℝ) < (cl x).card := by exact_mod_cast h.card_pos x
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc ((cl x).card : ℝ)⁻¹ * ‖∑ a ∈ cl x, H (fibShift x a)‖
      ≤ ((cl x).card : ℝ)⁻¹ * ∑ a ∈ cl x, C :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => hC _))
          (inv_nonneg.mpr hpos.le)
    _ = C := by rw [sum_const, nsmul_eq_mul]; field_simp

/-- Paper: cllt:fibonacci-block-averaging. One class average is a measure-preserving
piecewise translation: it preserves the Haar integral. -/
theorem fibavg_single (h : FibAvgClass n cl) {H : (Fin n → ℝ) → ℂ} (hHm : Measurable H)
    (hHp : ∀ x (m : Fin n → ℤ), H (x + fibCastZ m) = H x) {C : ℝ} (hC : ∀ x, ‖H x‖ ≤ C) :
    ∫ x in fibCube n, fibavgP cl H x = ∫ x in fibCube n, H x := by
  classical
  set w : (Fin n → ℝ) → ℂ := fun x => ((cl x).card : ℂ)⁻¹
  have hwm : Measurable w := fibavg_meas_comp h.measurable fun s => ((s.card : ℂ))⁻¹
  have hwn : ∀ x, ‖w x‖ * (cl x).card = 1 := fun x => by
    have hpos : (0 : ℝ) < (cl x).card := by exact_mod_cast h.card_pos x
    simp only [w, norm_inv, Complex.norm_natCast]; field_simp
  have hbound : ∀ (g : (Fin n → ℤ) → (Fin n → ℝ) → ℂ), (∀ a x, ‖g a x‖ ≤ C) →
      ∀ x, ∑ a ∈ cl x, ‖w x * g a x‖ ≤ C := fun g hg x => by
    calc ∑ a ∈ cl x, ‖w x * g a x‖ ≤ ∑ a ∈ cl x, ‖w x‖ * C :=
          sum_le_sum fun a _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg a x) (norm_nonneg _)
      _ = C := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (‖w x‖), hwn, one_mul]
  -- step 1: the sum over translation vectors
  have h1 : ∫ x in fibCube n, fibavgP cl H x =
      ∑' a, ∫ x in fibCube n, (if a ∈ cl x then w x * H (fibShift x a) else 0) := by
    have e : ∀ x, fibavgP cl H x = ∑ a ∈ cl x, w x * H (fibShift x a) := fun x => by
      unfold fibavgP; rw [mul_sum]
    simp_rw [e]
    exact fibavg_integral_sum h.measurable _ (fun a => hwm.mul (hHm.comp
      (fibavg_shift_measurable a))) (hbound _ fun a x => hC _)
  -- step 2: translate each piece
  have h2 : ∀ a : Fin n → ℤ,
      ∫ x in fibCube n, (if a ∈ cl x then w x * H (fibShift x a) else 0) =
        ∫ x in fibCube n, (if -a ∈ cl x then w x * H x else 0) := by
    intro a
    set g : (Fin n → ℝ) → ℂ := fun x => if -a ∈ cl x then w x * H x else 0
    have hgm : Measurable g := Measurable.ite (fibavg_meas_set h.measurable {s | -a ∈ s})
      (hwm.mul hHm) measurable_const
    have hgp : ∀ x (m : Fin n → ℤ), g (x + fibCastZ m) = g x := fun x m => by
      simp only [g, w, h.periodic, hHp]
    have hpt : ∀ x, (if a ∈ cl x then w x * H (fibShift x a) else 0) =
        g (x + fun i => φ * (a i : ℝ)) := fun x => by
      rw [← fibavg_shift_eq_add]
      simp only [g]
      by_cases ha : a ∈ cl x
      · rw [if_pos ha, if_pos ((h.neg_mem_iff x a).mpr ha)]
        simp only [w, h.card_shift ha]
      · rw [if_neg ha, if_neg (fun h' => ha ((h.neg_mem_iff x a).mp h'))]
    simp_rw [hpt]
    exact fibavg_integral_translate hgm hgp _
  -- step 3: reindex by `a ↦ -a` and sum back
  have h3 : ∑' a : Fin n → ℤ, ∫ x in fibCube n, (if -a ∈ cl x then w x * H x else 0) =
      ∑' a : Fin n → ℤ, ∫ x in fibCube n, (if a ∈ cl x then w x * H x else 0) :=
    (Equiv.neg (Fin n → ℤ)).tsum_eq (fun a => ∫ x in fibCube n,
      (if a ∈ cl x then w x * H x else 0))
  have h4 := fibavg_integral_sum h.measurable (fun _ x => w x * H x)
    (fun _ => hwm.mul hHm) (hbound _ fun _ x => hC x)
  rw [h1, tsum_congr h2, h3, ← h4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  have hpos : ((cl x).card : ℂ) ≠ 0 := by exact_mod_cast (h.card_pos x).ne'
  simp only [w]; rw [mul_inv_cancel₀ hpos, one_mul]

end single

/-! ### Several classes -/

section several

variable {n : ℕ}

lemma fibavg_pi_congr {X : Type*} {K : Finset ℕ} {t t' : ℕ → Finset X}
    (h : ∀ k ∈ K, t k = t' k) : K.pi t = K.pi t' := by
  ext f
  simp only [mem_pi]
  exact forall_congr' fun k => forall_congr' fun hk => by rw [h k hk]

lemma fibavg_prod_congr {K : Finset ℕ} {t t' : ℕ → Finset (Fin n → ℤ)}
    (h : ∀ k ∈ K, t k = t' k) :
    ∏ k ∈ K, ((t k).card : ℂ) = ∏ k ∈ K, ((t' k).card : ℂ) :=
  prod_congr rfl fun k hk => by rw [h k hk]

lemma fibavg_classAvg_congr {K : Finset ℕ} {cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ)}
    {G : (Fin n → ℝ) → ℂ} {x : Fin n → ℝ} {t : ℕ → Finset (Fin n → ℤ)}
    (h : ∀ k ∈ K, cls k x = t k) :
    fibClassAvg n K cls G x = (∏ k ∈ K, ((t k).card : ℂ))⁻¹ *
      ∑ a ∈ K.pi t, G (fibShift x (∑ k ∈ K.attach, a k.1 k.2)) := by
  unfold fibClassAvg
  rw [fibavg_prod_congr h, fibavg_pi_congr h]

lemma fibavg_classAvg_empty (cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ))
    (G : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : fibClassAvg n ∅ cls G x = G x := by
  unfold fibClassAvg
  simp [fibavg_shift_zero]

lemma fibavg_sum_attach_cons {X : Type*} [AddCommMonoid X] {K : Finset ℕ} {k₀ : ℕ}
    (hk₀ : k₀ ∉ K) (b : X) (g : ∀ k ∈ K, X) :
    ∑ k ∈ (insert k₀ K).attach, Finset.Pi.cons K k₀ b g k.1 k.2 =
      b + ∑ k ∈ K.attach, g k.1 k.2 := by
  classical
  rw [attach_insert, sum_insert, sum_image]
  · simp only [Finset.Pi.cons_same]
    congr 1
    refine sum_congr rfl fun ⟨v, hv⟩ _ => ?_
    exact Finset.Pi.cons_ne (by rintro rfl; exact hk₀ hv)
  · exact fun _ _ _ _ => Subtype.ext ∘ Subtype.mk.inj
  · simpa only [mem_image, mem_attach, Subtype.mk.injEq, true_and, Subtype.exists, exists_prop,
      exists_eq_right] using hk₀

/-- Paper: cllt:fibonacci-block-averaging. The joint class average at `insert k₀ K` is the
class average at `k₀` of the joint class average at `K`: averages on disjoint blocks commute. -/
theorem fibavg_insert {K : Finset ℕ} {k₀ : ℕ} (hk₀ : k₀ ∉ K)
    {cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ)} (h : FibClasses n (insert k₀ K) cls)
    (G : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    fibClassAvg n (insert k₀ K) cls G x = fibavgP (cls k₀) (fibClassAvg n K cls G) x := by
  classical
  have hk0 : k₀ ∈ insert k₀ K := mem_insert_self k₀ K
  -- the classes at `K` are unchanged by the translations at `k₀`
  have hcomm : ∀ b ∈ cls k₀ x, ∀ k ∈ K, cls k (fibShift x b) = cls k x := fun b hb k hk =>
    h.commute k₀ hk0 k (mem_insert_of_mem hk) (by rintro rfl; exact hk₀ hk) x b hb
  unfold fibavgP
  have hR : ∀ b ∈ cls k₀ x, fibClassAvg n K cls G (fibShift x b) =
      (∏ k ∈ K, ((cls k x).card : ℂ))⁻¹ *
        ∑ g ∈ K.pi fun k => cls k x, G (fibShift x (b + ∑ k ∈ K.attach, g k.1 k.2)) := by
    intro b hb
    rw [fibavg_classAvg_congr (hcomm b hb)]
    simp_rw [fibavg_shift_shift]
  rw [sum_congr rfl hR]
  unfold fibClassAvg
  have h₁ : ∀ b ∈ cls k₀ x, ∀ b' ∈ cls k₀ x, b ≠ b' →
      Disjoint ((K.pi fun k => cls k x).image (Finset.Pi.cons K k₀ b))
        ((K.pi fun k => cls k x).image (Finset.Pi.cons K k₀ b')) := by
    intro b _ b' _ hne
    simp only [disjoint_iff_ne, mem_image]
    rintro _ ⟨p₂, _, eq₂⟩ _ ⟨p₃, _, eq₃⟩ eq
    have : Finset.Pi.cons K k₀ b p₂ k₀ hk0 = Finset.Pi.cons K k₀ b' p₃ k₀ hk0 := by
      rw [eq₂, eq₃, eq]
    rw [Finset.Pi.cons_same, Finset.Pi.cons_same] at this
    exact hne this
  have h₂ : ∀ b : Fin n → ℤ, ∀ p₁ ∈ K.pi (fun k => cls k x), ∀ p₂ ∈ K.pi (fun k => cls k x),
      Finset.Pi.cons K k₀ b p₁ = Finset.Pi.cons K k₀ b p₂ → p₁ = p₂ :=
    fun b p₁ _ p₂ _ eq => Finset.Pi.cons_injective hk₀ eq
  rw [prod_insert hk₀, pi_insert hk₀, sum_biUnion h₁, mul_inv, mul_assoc, ← mul_sum]
  congr 2
  refine sum_congr rfl fun b _ => ?_
  rw [sum_image (h₂ b)]
  refine sum_congr rfl fun g _ => ?_
  rw [fibavg_sum_attach_cons hk₀]

/-- The joint class average is measurable, periodic, bounded and preserves the integral. -/
theorem fibavg_classAvg_props (K : Finset ℕ) {cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ)}
    (h : FibClasses n K cls) {G : (Fin n → ℝ) → ℂ} (hGm : Measurable G)
    (hGp : ∀ x (m : Fin n → ℤ), G (x + fibCastZ m) = G x) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C) :
    Measurable (fibClassAvg n K cls G) ∧
      (∀ x (m : Fin n → ℤ), fibClassAvg n K cls G (x + fibCastZ m) = fibClassAvg n K cls G x) ∧
      (∀ x, ‖fibClassAvg n K cls G x‖ ≤ C) ∧
      ∫ x in fibCube n, fibClassAvg n K cls G x = ∫ x in fibCube n, G x := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    have e : fibClassAvg n ∅ cls G = G := funext (fibavg_classAvg_empty cls G)
    rw [e]
    exact ⟨hGm, hGp, hC, rfl⟩
  | insert k₀ K hk₀ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (h.mono (subset_insert k₀ K))
    have hcl := h.cls (mem_insert_self k₀ K)
    have e : fibClassAvg n (insert k₀ K) cls G = fibavgP (cls k₀) (fibClassAvg n K cls G) :=
      funext (fibavg_insert hk₀ h G)
    rw [e]
    exact ⟨fibavgP_measurable hcl i1, fibavgP_periodic hcl i2, fibavgP_bound hcl i3,
      (fibavg_single hcl i1 i2 i3).trans i4⟩

end several

/-- Paper: cllt:fibonacci-block-averaging (first paragraph). The joint independent class
averaging at all centres preserves the Haar integral of a bounded measurable periodic
integrand. -/
theorem fibBlockAveragingIdentity_holds : FibBlockAveragingIdentity := by
  intro n K cls G hcls hGm hGp hC
  obtain ⟨C, hC⟩ := hC
  exact ((fibavg_classAvg_props K hcls hGm hGp hC).2.2.2).symm

end GelfondSarnak.LocalLaws
