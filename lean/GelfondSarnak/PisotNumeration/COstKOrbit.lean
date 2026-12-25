import GelfondSarnak.PisotNumeration.CCubeFactor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Measure

/-!
# Marked Ostrowski cube: the orbit average on the circle

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "Translating `y_0` by `α q_k`
performs them all. The domains are disjoint …, so swapping them gives a Haar-preserving
involution. Disjoint windows commute and preserve all tests. … The subset-averaging calculation
of Theorem c:cube bounds `𝒜(c)` by `𝔼_y exp(-2‖a_*θ_0‖² L)`."

We work with `1`-periodic data on `ℝ` (Haar measure on `𝕋` is Lebesgue measure on `[0,1)`) and
transfer to `UnitAddCircle`, where `ccube_orbit_avg` applies.

* `costk_good_all`: if every forward point is moved into the changed domain and every changed
  point back, both without changing the other types, every point is good (`CCubeGood`);
* `costk_orbit_bound`: the resulting bound
  `|∫_{[0,1)} G| ≤ ∫_{[0,1)} exp(-2‖a‖²)^{#{v : x ∈ fw_v ∪ bw_v}}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MeasureTheory

/-! ### Goodness of every point -/

section good

variable {X : Type*} [AddCommGroup X] {N : ℕ} {t : Fin N → X} {fw bw : Fin N → Set X}
  {G : X → ℂ} {a : Fin N → ℝ}

omit [AddCommGroup X] in
theorem costk_typ_congr {x y : X} {w : Fin N} (h1 : y ∈ fw w ↔ x ∈ fw w)
    (h2 : y ∈ bw w ↔ x ∈ bw w) : ccubeTyp fw bw y w = ccubeTyp fw bw x w := by
  classical
  unfold ccubeTyp
  simp only [h1, h2]

/-- Paper: c:ostrowski-cube. Local moves imply that every point is good. -/
theorem costk_good_all (hd : ∀ v, Disjoint (fw v) (bw v))
    (hF : ∀ v x, x ∈ fw v → x + t v ∈ bw v ∧
      ∀ w, w ≠ v → (x + t v ∈ fw w ↔ x ∈ fw w) ∧ (x + t v ∈ bw w ↔ x ∈ bw w))
    (hB : ∀ v x, x ∈ bw v → x - t v ∈ fw v ∧
      ∀ w, w ≠ v → (x - t v ∈ fw w ↔ x ∈ fw w) ∧ (x - t v ∈ bw w ↔ x ∈ bw w))
    (hph : ∀ v x, x ∈ fw v → G (x + t v) = G x * eR (a v)) (x : X) :
    CCubeGood t fw bw G a x := by
  classical
  intro η _ hall
  refine ⟨?_, fun v hv => hph v _ hv⟩
  -- restrictions of `η` to finite sets of centers
  suffices key : ∀ S : Finset (Fin N), ∀ v,
      ccubeTyp fw bw (ccubeShift t x fun w => if w ∈ S then η w else 0) v =
        ccubeTyp fw bw x v - 2 * (if v ∈ S then η v else 0) by
    intro v
    have := key Finset.univ v
    simp only [Finset.mem_univ, ite_true] at this
    exact this
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro v
    simp only [Finset.notMem_empty, ite_false, mul_zero, sub_zero]
    congr 1
    simp [ccubeShift]
  | insert w S hw ih =>
    set y := ccubeShift t x fun u => if u ∈ S then η u else 0 with hy
    have hshift : ccubeShift t x (fun u => if u ∈ insert w S then η u else 0) =
        y + η w • t w := by
      have hpt : ∀ u, (if u ∈ insert w S then η u else 0) • t u =
          (if u ∈ S then η u else 0) • t u + (if u = w then η w • t w else 0) := by
        intro u
        by_cases hu : u = w
        · subst hu; simp [hw]
        · simp [hu]
      simp only [hy, ccubeShift, add_assoc, Finset.sum_congr rfl (fun u _ => hpt u),
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hyw : ccubeTyp fw bw y w = ccubeTyp fw bw x w := by
      have := ih w; simp only [hw, ite_false, mul_zero, sub_zero] at this; exact this
    rcases hall w with h0 | ⟨h1, hxw⟩ | ⟨h1, hxw⟩
    · -- no move at `w`
      have hrestr : (fun u => if u ∈ insert w S then η u else 0) =
          fun u => if u ∈ S then η u else 0 := by
        funext u
        by_cases hu : u = w
        · subst hu; simp [hw, h0]
        · simp [hu]
      intro v
      rw [hrestr, ih v]
      by_cases hv : v = w
      · subst hv; simp [hw, h0]
      · simp [hv]
    · -- forward move
      have hyf : y ∈ fw w := by
        rw [← ccube_typ_eq_one (bw := bw), hyw, ccube_typ_eq_one]; exact hxw
      obtain ⟨hb, hoth⟩ := hF w y hyf
      rw [hshift, h1, one_smul]
      intro v
      by_cases hv : v = w
      · subst hv
        rw [ccube_typ_bw hd hb, ccube_typ_fw hxw]
        simp [h1]
      · rw [costk_typ_congr (hoth v hv).1 (hoth v hv).2, ih v]
        simp [hv]
    · -- backward move
      have hyb : y ∈ bw w := by
        rw [ccube_bw_iff hd, hyw, ← ccube_bw_iff hd]; exact hxw
      obtain ⟨hf, hoth⟩ := hB w y hyb
      rw [hshift, h1, neg_one_zsmul, ← sub_eq_add_neg]
      intro v
      by_cases hv : v = w
      · subst hv
        rw [ccube_typ_fw hf, ccube_typ_bw hd hxw]
        simp [h1]
      · rw [costk_typ_congr (hoth v hv).1 (hoth v hv).2, ih v]
        simp [hv]

end good

/-! ### Periodic data on `ℝ` and the circle -/

/-- The representative in `[0,1)` of a point of the unit circle. -/
def costkRep (θ : UnitAddCircle) : ℝ := ((AddCircle.equivIco 1 0 θ : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)

theorem costk_rep_measurable : Measurable costkRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem costk_rep_coe (θ : UnitAddCircle) : ((costkRep θ : ℝ) : UnitAddCircle) = θ := by
  unfold costkRep
  exact (AddCircle.equivIco 1 0).symm_apply_apply θ

theorem costk_coe_eq_coe {x y : ℝ} (h : (x : UnitAddCircle) = y) : ∃ n : ℤ, x = y + n := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by simp only [zsmul_eq_mul, mul_one] at hk; push_cast; linarith⟩

theorem costk_rep_add (θ : UnitAddCircle) (s : ℝ) :
    ∃ n : ℤ, costkRep (θ + (s : UnitAddCircle)) = costkRep θ + s + n := by
  refine costk_coe_eq_coe ?_
  rw [costk_rep_coe, AddCircle.coe_add, costk_rep_coe]

theorem costk_rep_ofReal (x : ℝ) : ∃ n : ℤ, costkRep (x : UnitAddCircle) = x + n :=
  costk_coe_eq_coe (costk_rep_coe _)

/-- `1`-periodic functions are invariant under integer translations. -/
theorem costk_periodic_int {β : Type*} {f : ℝ → β} (hf : ∀ x, f (x + 1) = f x) (x : ℝ) (n : ℤ) :
    f (x + n) = f x := by
  have hp : Function.Periodic f 1 := hf
  have := hp.int_mul n x
  simpa using this

/-- The lift of a periodic function to the circle. -/
def costkLift {β : Type*} (f : ℝ → β) (θ : UnitAddCircle) : β := f (costkRep θ)

theorem costk_lift_coe {β : Type*} {f : ℝ → β} (hf : ∀ x, f (x + 1) = f x) (x : ℝ) :
    costkLift f (x : UnitAddCircle) = f x := by
  obtain ⟨n, hn⟩ := costk_rep_ofReal x
  unfold costkLift; rw [hn, costk_periodic_int hf]

theorem costk_lift_add {β : Type*} {f : ℝ → β} (hf : ∀ x, f (x + 1) = f x) (θ : UnitAddCircle)
    (s : ℝ) : costkLift f (θ + (s : UnitAddCircle)) = f (costkRep θ + s) := by
  obtain ⟨n, hn⟩ := costk_rep_add θ s
  unfold costkLift; rw [hn, costk_periodic_int hf]

theorem costk_integral_lift {f : ℝ → ℂ} (hf : ∀ x, f (x + 1) = f x) :
    ∫ θ : UnitAddCircle, costkLift f θ = ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  rw [← UnitAddCircle.integral_preimage 0, integral_Ico_eq_integral_Ioo, zero_add,
    ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => costk_lift_coe hf x

theorem costk_integral_lift_real {f : ℝ → ℝ} (hf : ∀ x, f (x + 1) = f x) :
    ∫ θ : UnitAddCircle, costkLift f θ = ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  rw [← UnitAddCircle.integral_preimage 0, integral_Ico_eq_integral_Ioo, zero_add,
    ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => costk_lift_coe hf x

/-! ### The orbit bound on `[0,1)` -/

open Classical in
/-- Paper: c:ostrowski-cube (the involutions and the averaging). For `1`-periodic data on `ℝ`
(`|G| ≤ 1` measurable, disjoint measurable forward/changed domains), if translation by `t_v`
maps forward points to changed points and back, without changing the other domains, and
`G(x + t_v) = G(x) e(a)` at forward points, then
`|∫_{[0,1)} G| ≤ ∫_{[0,1)} exp(-2‖a‖²)^{#{v : x ∈ fw_v ∪ bw_v}}`. -/
theorem costk_orbit_bound {N : ℕ} (G : ℝ → ℂ) (hGm : Measurable G) (hG1 : ∀ x, ‖G x‖ ≤ 1)
    (hGp : ∀ x, G (x + 1) = G x) (t : Fin N → ℝ) (fw bw : Fin N → Set ℝ)
    (hfw : ∀ v, MeasurableSet (fw v)) (hbw : ∀ v, MeasurableSet (bw v))
    (hfwp : ∀ v x, x + 1 ∈ fw v ↔ x ∈ fw v) (hbwp : ∀ v x, x + 1 ∈ bw v ↔ x ∈ bw v)
    (hd : ∀ v, Disjoint (fw v) (bw v))
    (hF : ∀ v x, x ∈ fw v → x + t v ∈ bw v ∧
      ∀ w, w ≠ v → (x + t v ∈ fw w ↔ x ∈ fw w) ∧ (x + t v ∈ bw w ↔ x ∈ bw w))
    (hB : ∀ v x, x ∈ bw v → x - t v ∈ fw v ∧
      ∀ w, w ≠ v → (x - t v ∈ fw w ↔ x ∈ fw w) ∧ (x - t v ∈ bw w ↔ x ∈ bw w))
    (aa : ℝ) (hph : ∀ v x, x ∈ fw v → G (x + t v) = G x * eR aa) :
    ‖∫ x in Set.Ico (0 : ℝ) 1, G x‖ ≤
      ∫ x in Set.Ico (0 : ℝ) 1, Real.exp (-2 * distZ aa ^ 2) ^
        (Finset.univ.filter fun v => x ∈ fw v ∪ bw v).card := by
  classical
  -- membership functions
  have hmemp : ∀ (S : Set ℝ), (∀ x, x + 1 ∈ S ↔ x ∈ S) → ∀ x, (x + 1 ∈ S) = (x ∈ S) :=
    fun S h x => propext (h x)
  set fw' : Fin N → Set UnitAddCircle := fun v => {θ | costkRep θ ∈ fw v}
  set bw' : Fin N → Set UnitAddCircle := fun v => {θ | costkRep θ ∈ bw v}
  set t' : Fin N → UnitAddCircle := fun v => (t v : UnitAddCircle)
  set G' : UnitAddCircle → ℂ := costkLift G
  have hmem_add : ∀ (S : Set ℝ), (∀ x, x + 1 ∈ S ↔ x ∈ S) → ∀ (θ : UnitAddCircle) (s : ℝ),
      costkRep (θ + (s : UnitAddCircle)) ∈ S ↔ costkRep θ + s ∈ S := by
    intro S hS θ s
    have := costk_lift_add (f := fun x => x ∈ S) (hmemp S hS) θ s
    simp only [costkLift] at this
    rw [this]
  have hfw' : ∀ v, MeasurableSet (fw' v) := fun v => costk_rep_measurable (hfw v)
  have hbw' : ∀ v, MeasurableSet (bw' v) := fun v => costk_rep_measurable (hbw v)
  have hd' : ∀ v, Disjoint (fw' v) (bw' v) := fun v =>
    Set.disjoint_left.2 fun θ h1 h2 => Set.disjoint_left.1 (hd v) h1 h2
  have hG'm : Measurable G' := hGm.comp costk_rep_measurable
  have hG'1 : ∀ θ, ‖G' θ‖ ≤ 1 := fun θ => hG1 _
  have hF' : ∀ v θ, θ ∈ fw' v → θ + t' v ∈ bw' v ∧
      ∀ w, w ≠ v → (θ + t' v ∈ fw' w ↔ θ ∈ fw' w) ∧ (θ + t' v ∈ bw' w ↔ θ ∈ bw' w) := by
    intro v θ hθ
    obtain ⟨h1, h2⟩ := hF v _ hθ
    refine ⟨(hmem_add _ (hbwp v) θ (t v)).2 h1, fun w hw => ?_⟩
    exact ⟨(hmem_add _ (hfwp w) θ (t v)).trans (h2 w hw).1,
      (hmem_add _ (hbwp w) θ (t v)).trans (h2 w hw).2⟩
  have hB' : ∀ v θ, θ ∈ bw' v → θ - t' v ∈ fw' v ∧
      ∀ w, w ≠ v → (θ - t' v ∈ fw' w ↔ θ ∈ fw' w) ∧ (θ - t' v ∈ bw' w ↔ θ ∈ bw' w) := by
    intro v θ hθ
    obtain ⟨h1, h2⟩ := hB v _ hθ
    have e : θ - t' v = θ + ((-t v : ℝ) : UnitAddCircle) := by
      simp only [t', AddCircle.coe_neg, sub_eq_add_neg]
    rw [e]
    refine ⟨(hmem_add _ (hfwp v) θ (-t v)).2 (by rw [← sub_eq_add_neg]; exact h1),
      fun w hw => ?_⟩
    refine ⟨(hmem_add _ (hfwp w) θ (-t v)).trans ?_, (hmem_add _ (hbwp w) θ (-t v)).trans ?_⟩
    · rw [← sub_eq_add_neg]; exact (h2 w hw).1
    · rw [← sub_eq_add_neg]; exact (h2 w hw).2
  have hph' : ∀ v θ, θ ∈ fw' v → G' (θ + t' v) = G' θ * eR ((fun _ => aa) v) := by
    intro v θ hθ
    simp only [G', t']
    rw [costk_lift_add hGp]
    exact hph v _ hθ
  have hgood := costk_good_all hd' hF' hB' hph'
  have htr : ∀ s : UnitAddCircle, MeasurePreserving (· + s) volume volume :=
    fun s => measurePreserving_add_right volume s
  have havg := ccube_orbit_avg (t := t') (a := fun _ => aa) hd' hfw' hbw' hG'm hG'1 htr
  -- the integrand bound
  set F : ℝ → ℝ := fun x => Real.exp (-2 * distZ aa ^ 2) ^
    (Finset.univ.filter fun v => x ∈ fw v ∪ bw v).card
  have hFp : ∀ x, F (x + 1) = F x := by
    intro x
    simp only [F, Set.mem_union, hfwp, hbwp]
  have hbound : ∀ θ, ∏ v, ‖1 + ccubeFlipPhase t' fw' bw' G' (fun _ => aa) v θ‖ / 2 ≤
      costkLift F θ := by
    intro θ
    have := ccube_flip_factor_le t' fw' bw' G' (fun _ => aa)
      (Finset.univ.filter fun v => θ ∈ fw' v ∪ bw' v) θ (hgood θ)
      (fun v hv => (Finset.mem_filter.mp hv).2)
    refine this.trans (le_of_eq ?_)
    simp only [costkLift, F, Finset.sum_const, nsmul_eq_mul, ← Real.exp_nat_mul]
    congr 1
    simp only [fw', bw', Set.mem_union, Set.mem_ofPred_eq]
    ring
  have hFm : Measurable F := by
      refine Measurable.pow measurable_const ?_
      refine measurable_to_countable' fun n => ?_
      have : (fun x => (Finset.univ.filter fun v => x ∈ fw v ∪ bw v).card) ⁻¹' {n} =
          ⋃ T ∈ (Finset.univ.filter fun T : Finset (Fin N) => T.card = n),
            {x | ∀ v, v ∈ T ↔ x ∈ fw v ∪ bw v} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_ofPred_eq, exists_prop]
        constructor
        · intro h; exact ⟨_, h, fun v => by simp⟩
        · rintro ⟨T, hT, hTx⟩
          rw [← hT]; congr 1; ext v; simp [hTx v]
      rw [this]
      refine MeasurableSet.biUnion (Finset.countable_toSet _) fun T _ => ?_
      have : {x | ∀ v, v ∈ T ↔ x ∈ fw v ∪ bw v} = ⋂ v, {x | v ∈ T ↔ x ∈ fw v ∪ bw v} := by
        ext x; simp
      rw [this]
      refine MeasurableSet.iInter fun v => ?_
      by_cases hv : v ∈ T
      · simp only [hv, true_iff]; exact (hfw v).union (hbw v)
      · simp only [hv, false_iff]; exact ((hfw v).union (hbw v)).compl
  have hF1 : ∀ x, ‖F x‖ ≤ 1 := by
    intro x
    simp only [F, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (distZ aa)]))
  have hint : Integrable (costkLift F) (volume : Measure UnitAddCircle) :=
    ccube_integrable_of_bound (hFm.comp costk_rep_measurable) (fun θ => hF1 _)
  rw [← costk_integral_lift hGp, ← costk_integral_lift_real hFp]
  refine havg.trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ =>
    Finset.prod_nonneg fun v _ => by positivity) hint (Filter.Eventually.of_forall hbound))

end GelfondSarnak.PisotNumeration
