import GelfondSarnak.PisotNumeration.CCubeKGoodThm
import GelfondSarnak.PisotNumeration.CCubeKExist

/-!
# The bound for fixed offsets and directions (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Averaging over all subsets of the
involutions bounds the absolute integral by the integral of `|cos(π mθ₀)|^{V₀} ≤
exp(−2‖mθ₀‖² V₀)`."

`ccubeK_inner_bound`: for fixed offsets `c` and directions `y`, if all reference alternating
increments equal `m` and the bases outside a measurable set `E` are regular, then
`|∫ G| ≤ exp(−2 N₀ ‖θ₀ m‖²) + vol(E) + vol{x : fewer than N₀ forward centers}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {r J N : ℕ}

theorem ccubeK_vtx_measurable (c : Fin r → CTorV β) (y : Fin J → CTorV β) (ω : Fin J → Bool)
    (j : Fin r) : Measurable fun x : CTorV β => ccubeKVtx c y x ω j := by
  unfold ccubeKVtx ccubeVertex
  exact (measurable_id.add_const _).add_const _

/-- The domains are measurable. -/
theorem ccubeK_dom_measurable (W : ℕ) (D : CCubeKData J N) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) (b : Bool) (v : Fin N) : MeasurableSet (ccubeKDom W D c y b v) := by
  classical
  have hw : ∀ (ω : Fin J → Bool) (j : Fin r) (p : ℕ) (P : List ℕ),
      MeasurableSet {x : CTorV β | ∀ w ∈ ccubeWords (2 * W) (ccubeKVtx c y x ω j),
        CCubeHas p P w} := fun ω j p P =>
    (ccube_measurableSet_forall (2 * W) (CCubeHas p P)).preimage (ccubeK_vtx_measurable c y ω j)
  have e : ccubeKDom W D c y b v =
      (⋂ j : Fin r, ⋂ (_ : j.val = 0), ⋂ ω, {x : CTorV β | ∀ w ∈ ccubeWords (2 * W)
        (ccubeKVtx c y x ω j), CCubeHas (D.ref v ω).1
          (if b then (D.ref v ω).2.1 else (D.ref v ω).2.2) w}) ∩
      ⋂ j : Fin r, ⋂ (_ : j.val ≠ 0), ⋃ e ∈ D.ext v, ⋂ ω, {x : CTorV β | ∀ w ∈ ccubeWords (2 * W)
        (ccubeKVtx c y x ω j), CCubeHas e.1 (if b then e.2.1 else e.2.2) w} := by
    ext x
    simp only [ccubeKDom, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      exists_prop]
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun ω => hw ω j _ _) (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_)
  exact Finset.measurableSet_biUnion _ fun e _ => MeasurableSet.iInter fun ω => hw ω j _ _

/-- The number of forward centers of `x`. -/
def ccubeKCount (W : ℕ) (D : CCubeKData J N) (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (x : CTorV β) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => x ∈ ccubeKFw W D c y v).card

theorem ccubeK_count_measurable (W : ℕ) (D : CCubeKData J N) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) (N₀ : ℕ) :
    MeasurableSet {x : CTorV β | ccubeKCount W D c y x < N₀} := by
  classical
  have : {x : CTorV β | ccubeKCount W D c y x < N₀} =
      ⋃ T ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card < N₀),
        {x | ∀ v, x ∈ ccubeKFw W D c y v ↔ v ∈ T} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, ccubeKCount]
    constructor
    · intro h
      exact ⟨_, h, fun v => by simp⟩
    · rintro ⟨T, hT, hx⟩
      convert hT using 2
      ext v; simp [hx v]
  rw [this]
  refine Finset.measurableSet_biUnion _ fun T _ => ?_
  have : {x : CTorV β | ∀ v, x ∈ ccubeKFw W D c y v ↔ v ∈ T} =
      ⋂ v, {x | x ∈ ccubeKFw W D c y v ↔ v ∈ T} := by ext x; simp
  rw [this]
  refine MeasurableSet.iInter fun v => ?_
  by_cases hv : v ∈ T
  · have e1 : {x | x ∈ ccubeKFw W D c y v ↔ v ∈ T} = ccubeKFw W D c y v := by ext x; simp [hv]
    rw [e1]; exact ccubeK_dom_measurable W D c y true v
  · have e1 : {x | x ∈ ccubeKFw W D c y v ↔ v ∈ T} = (ccubeKFw W D c y v)ᶜ := by ext x; simp [hv]
    rw [e1]; exact (ccubeK_dom_measurable W D c y true v).compl

/-- Paper: c:cube (the bound at fixed offsets and directions). -/
theorem ccubeK_inner_bound (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {W : ℕ} {D : CCubeKData J N}
    (hD : CCubeKValid β W D) (hr : 0 < r) (hJ : 1 ≤ J) (θ : Fin r → ℝ) (m : ℝ)
    (hm : ∀ v, ccubeKPh (θ ⟨0, hr⟩) D v = θ ⟨0, hr⟩ * m)
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) (E : Set (CTorV β)) (hE : MeasurableSet E)
    (hreg : ∀ x ∉ E, CCubeKReg β J₀ a ε c₀ W D c y x) (N₀ : ℕ) :
    ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ≤
      Real.exp (-2 * N₀ * distZ (θ ⟨0, hr⟩ * m) ^ 2) + (volume E).toReal +
        (volume {x : CTorV β | ccubeKCount W D c y x < N₀}).toReal := by
  classical
  have hex : ∀ q : CTorV β, (ccubeWords (2 * W) q).Nonempty := ccubeK_codings_exist hP (2 * W)
  set G := ccubeProd (ccubeZs W) θ c y with hG
  set fw := ccubeKFw W D c y
  set bw := ccubeKBw W D c y
  set t := ccubeKTrans (β := β) D
  set ph := ccubeKPh (θ ⟨0, hr⟩) D
  have hd : ∀ v, Disjoint (fw v) (bw v) := ccubeK_dom_disj hD hr hex c y
  have hfw : ∀ v, MeasurableSet (fw v) := ccubeK_dom_measurable W D c y true
  have hbw : ∀ v, MeasurableSet (bw v) := ccubeK_dom_measurable W D c y false
  have hGm : Measurable G :=
    ccubeProd_measurable (ccubeZs_measurable W) θ measurable_const measurable_id measurable_const
  have hG1 : ∀ x, ‖G x‖ ≤ 1 := fun x => (ccubeProd_norm _ θ c y x).le
  have htr : ∀ s : CTorV β, MeasurePreserving (· + s) volume volume :=
    fun s => measurePreserving_add_right volume s
  have havg := ccube_orbit_avg (t := t) (a := ph) hd hfw hbw hGm hG1 htr
  set Pr : CTorV β → ℝ := fun x => ∏ v, ‖1 + ccubeFlipPhase t fw bw G ph v x‖ / 2 with hPr
  set F := {x : CTorV β | ccubeKCount W D c y x < N₀} with hF
  set e := Real.exp (-2 * N₀ * distZ (θ ⟨0, hr⟩ * m) ^ 2) with he
  -- measurability of the bounding function
  have hgood : MeasurableSet {x | CCubeGood t fw bw G ph x} := ccube_good_measurable hfw hbw hGm
  have hPrm : Measurable Pr := by
    refine Finset.measurable_prod _ fun v _ => ?_
    refine (Measurable.norm (measurable_const.add ?_)).div_const _
    unfold ccubeFlipPhase
    exact Measurable.ite (hgood.inter (hfw v)) measurable_const
      (Measurable.ite (hgood.inter (hbw v)) measurable_const measurable_const)
  have hPr0 : ∀ x, 0 ≤ Pr x := fun x => Finset.prod_nonneg fun v _ => by positivity
  have hPr1 : ∀ x, Pr x ≤ 1 := fun x => ccube_flip_factor_le_one t fw bw G ph x
  -- the pointwise bound
  have hpt : ∀ x, Pr x ≤ e + E.indicator 1 x + F.indicator 1 x := by
    intro x
    have hi0 : 0 ≤ E.indicator (1 : CTorV β → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hj0 : 0 ≤ F.indicator (1 : CTorV β → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE]; simp only [Pi.one_apply]; linarith [hPr1 x]
    by_cases hxF : x ∈ F
    · rw [Set.indicator_of_mem hxF]; simp only [Pi.one_apply]; linarith [hPr1 x]
    have hcount : N₀ ≤ ccubeKCount W D c y x := by
      simp only [hF, Set.mem_ofPred_eq, not_lt] at hxF; exact hxF
    have hgx := ccubeK_good hP hmark hD hr hJ hex θ (hreg x hxE)
    set S := Finset.univ.filter fun v => x ∈ fw v with hS
    have h1 := ccube_flip_factor_le t fw bw G ph S x hgx (fun v hv => Or.inl
      (Finset.mem_filter.1 hv).2)
    have h2 : ∑ v ∈ S, distZ (ph v) ^ 2 = S.card * distZ (θ ⟨0, hr⟩ * m) ^ 2 := by
      rw [Finset.sum_congr rfl fun v _ => by rw [hm v], Finset.sum_const, nsmul_eq_mul]
    have h3 : (N₀ : ℝ) ≤ S.card := by exact_mod_cast hcount
    have h4 : Real.exp (-2 * ∑ v ∈ S, distZ (ph v) ^ 2) ≤ e := by
      rw [he, h2]
      refine Real.exp_le_exp.2 ?_
      have := sq_nonneg (distZ (θ ⟨0, hr⟩ * m))
      nlinarith
    linarith
  -- integrate
  have hint : Integrable Pr := Integrable.of_bound hPrm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hPr0 x)]; exact hPr1 x)
  have hFm : MeasurableSet F := ccubeK_count_measurable W D c y N₀
  have hiE : Integrable (E.indicator (1 : CTorV β → ℝ)) := (integrable_const 1).indicator hE
  have hiF : Integrable (F.indicator (1 : CTorV β → ℝ)) := (integrable_const 1).indicator hFm
  calc ‖∫ x, G x‖ ≤ ∫ x, Pr x := havg
    _ ≤ ∫ x, (e + E.indicator 1 x + F.indicator 1 x) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall hPr0) ?_
          (Filter.Eventually.of_forall hpt)
        exact ((integrable_const e).add hiE).add hiF
    _ = e + (volume E).toReal + (volume F).toReal := by
        have h1 : Integrable (fun x => e + E.indicator (1 : CTorV β → ℝ) x) :=
          (integrable_const e).add hiE
        rw [integral_add h1 hiF, integral_add (integrable_const e) hiE,
          integral_const, integral_indicator_one hE, integral_indicator_one hFm]
        simp [Measure.real]

end GelfondSarnak.PisotNumeration
