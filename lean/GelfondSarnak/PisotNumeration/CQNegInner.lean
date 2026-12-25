import GelfondSarnak.PisotNumeration.CQNegComb
import GelfondSarnak.PisotNumeration.CCubeKBound

/-!
# The paired bound for fixed offsets and directions (`c:quadratic-cube`)

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "For fixed directions, swap
the old and new tuples by base translation `u_k` or `−u_k` and fix the complement. … External
increments cancel and the reference increment is `L_jθ₀`. The subset-averaging calculation in
Theorem `c:cube` therefore gives `|cos(πL_jθ₀)|^{c₃W} ≤ exp(−2c₃W‖L_jθ₀‖²)` outside the
exceptional mass."

`cqn_inner_bound`: data `D₁` for the first reading (at `x`, offsets `c`, directions `y`) and `D₂`
for the second reading (at `Φx`, offsets `Φc`, directions `Φy`) whose translations correspond
under `Φ` (`Φ t¹_v = t²_v`, the paired displacement), with total phases `θ₀ m`. If both
readings are regular outside a measurable set `E`, then
`|∫ G| ≤ exp(−2N₀‖θ₀m‖²) + vol(E) + vol{x : fewer than N₀ paired forward centres}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {q : CQuadData} {r J N : ℕ}

/-- The paired forward domain at the centre `v`. -/
def cqnFw (W : ℕ) (s : ℤ) (D₁ D₂ : CCubeKData J N) (c : Fin r → CTorV q.β)
    (y : Fin J → CTorV q.β) (v : Fin N) : Set (CTorV q.β) :=
  ccubeKFw W D₁ c y v ∩ cqnPhi q W s ⁻¹'
    ccubeKFw W D₂ (fun j => cqnPhi q W s (c j)) (fun i => cqnPhi q W s (y i)) v

/-- The paired changed domain at the centre `v`. -/
def cqnBw (W : ℕ) (s : ℤ) (D₁ D₂ : CCubeKData J N) (c : Fin r → CTorV q.β)
    (y : Fin J → CTorV q.β) (v : Fin N) : Set (CTorV q.β) :=
  ccubeKBw W D₁ c y v ∩ cqnPhi q W s ⁻¹'
    ccubeKBw W D₂ (fun j => cqnPhi q W s (c j)) (fun i => cqnPhi q W s (y i)) v

theorem cqn_fw_measurable (W : ℕ) (s : ℤ) (D₁ D₂ : CCubeKData J N) (c : Fin r → CTorV q.β)
    (y : Fin J → CTorV q.β) (v : Fin N) : MeasurableSet (cqnFw W s D₁ D₂ c y v) :=
  (ccubeK_dom_measurable W D₁ c y true v).inter
    ((ccubeK_dom_measurable W D₂ _ _ true v).preimage (cqn_phi_measurable q W s))

theorem cqn_bw_measurable (W : ℕ) (s : ℤ) (D₁ D₂ : CCubeKData J N) (c : Fin r → CTorV q.β)
    (y : Fin J → CTorV q.β) (v : Fin N) : MeasurableSet (cqnBw W s D₁ D₂ c y v) :=
  (ccubeK_dom_measurable W D₁ c y false v).inter
    ((ccubeK_dom_measurable W D₂ _ _ false v).preimage (cqn_phi_measurable q W s))

/-- The number of paired forward centres of `x`. -/
def cqnCount (W : ℕ) (s : ℤ) (D₁ D₂ : CCubeKData J N) (c : Fin r → CTorV q.β)
    (y : Fin J → CTorV q.β) (x : CTorV q.β) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => x ∈ cqnFw W s D₁ D₂ c y v).card

theorem cqn_count_measurable (W : ℕ) (s : ℤ) (D₁ D₂ : CCubeKData J N) (c : Fin r → CTorV q.β)
    (y : Fin J → CTorV q.β) (N₀ : ℕ) :
    MeasurableSet {x : CTorV q.β | cqnCount W s D₁ D₂ c y x < N₀} := by
  classical
  have : {x : CTorV q.β | cqnCount W s D₁ D₂ c y x < N₀} =
      ⋃ T ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card < N₀),
        {x | ∀ v, x ∈ cqnFw W s D₁ D₂ c y v ↔ v ∈ T} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, cqnCount]
    constructor
    · intro h
      exact ⟨_, h, fun v => by simp⟩
    · rintro ⟨T, hT, hx⟩
      convert hT using 2
      ext v; simp [hx v]
  rw [this]
  refine Finset.measurableSet_biUnion _ fun T _ => ?_
  have : {x : CTorV q.β | ∀ v, x ∈ cqnFw W s D₁ D₂ c y v ↔ v ∈ T} =
      ⋂ v, {x | x ∈ cqnFw W s D₁ D₂ c y v ↔ v ∈ T} := by ext x; simp
  rw [this]
  refine MeasurableSet.iInter fun v => ?_
  by_cases hv : v ∈ T
  · have e1 : {x | x ∈ cqnFw W s D₁ D₂ c y v ↔ v ∈ T} = cqnFw W s D₁ D₂ c y v := by
      ext x; simp [hv]
    rw [e1]; exact cqn_fw_measurable W s D₁ D₂ c y v
  · have e1 : {x | x ∈ cqnFw W s D₁ D₂ c y v ↔ v ∈ T} = (cqnFw W s D₁ D₂ c y v)ᶜ := by
      ext x; simp [hv]
    rw [e1]; exact (cqn_fw_measurable W s D₁ D₂ c y v).compl

/-- Paper: c:quadratic-cube (the bound at fixed offsets and directions). -/
theorem cqn_inner_bound {J₀ : ℕ} {a : Fin (dimP q.β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP q.β) → ℤ} (hmark : CCubeKMarker q.β J₀ a ε c₀) {W : ℕ} {s : ℤ}
    {D₁ D₂ : CCubeKData J N} (hD₁ : CCubeKValid q.β W D₁) (hD₂ : CCubeKValid q.β W D₂)
    (htr : ∀ v, cqnPhi q W s (ccubeKTrans D₁ v) = ccubeKTrans D₂ v)
    (hr : 0 < r) (hJ : 1 ≤ J) (θ : Fin r → ℝ) (m : ℝ)
    (hm : ∀ v, ccubeKPh (θ ⟨0, hr⟩) D₁ v + ccubeKPh (θ ⟨0, hr⟩) D₂ v = θ ⟨0, hr⟩ * m)
    (c : Fin r → CTorV q.β) (y : Fin J → CTorV q.β) (E : Set (CTorV q.β))
    (hE : MeasurableSet E)
    (hreg : ∀ x ∉ E, CCubeKReg q.β J₀ a ε c₀ W D₁ c y x ∧
      CCubeKReg q.β J₀ a ε c₀ W D₂ (fun j => cqnPhi q W s (c j)) (fun i => cqnPhi q W s (y i))
        (cqnPhi q W s x)) (N₀ : ℕ) :
    ‖∫ x, ccubeProd (cqnPair q W s (ccubeZs W)) θ c y x‖ ≤
      Real.exp (-2 * N₀ * distZ (θ ⟨0, hr⟩ * m) ^ 2) + (volume E).toReal +
        (volume {x : CTorV q.β | cqnCount W s D₁ D₂ c y x < N₀}).toReal := by
  classical
  have hP := q.isPisot
  have hex : ∀ p : CTorV q.β, (ccubeWords (2 * W) p).Nonempty := ccubeK_codings_exist hP (2 * W)
  set Φ := cqnPhiHom q W s with hΦ
  set c₂ : Fin r → CTorV q.β := fun j => cqnPhi q W s (c j) with hc₂
  set y₂ : Fin J → CTorV q.β := fun i => cqnPhi q W s (y i) with hy₂
  set G₁ := ccubeProd (ccubeZs W) θ c y with hG₁
  set G₂ := ccubeProd (ccubeZs W) θ c₂ y₂ with hG₂
  set G := ccubeProd (cqnPair q W s (ccubeZs W)) θ c y with hG
  have hGsplit : G = fun z => G₁ z * G₂ (Φ z) := by
    funext z; rw [hG, cqn_prod_split]; rfl
  set fw := cqnFw W s D₁ D₂ c y
  set bw := cqnBw W s D₁ D₂ c y
  set t := ccubeKTrans (β := q.β) D₁
  set ph : Fin N → ℝ := ccubeKPh (θ ⟨0, hr⟩) D₁ + ccubeKPh (θ ⟨0, hr⟩) D₂ with hph
  have hd1 : ∀ v, Disjoint (ccubeKFw W D₁ c y v) (ccubeKBw W D₁ c y v) :=
    ccubeK_dom_disj hD₁ hr hex c y
  have hd2 : ∀ v, Disjoint (ccubeKFw W D₂ c₂ y₂ v) (ccubeKBw W D₂ c₂ y₂ v) :=
    ccubeK_dom_disj hD₂ hr hex c₂ y₂
  have hd : ∀ v, Disjoint (fw v) (bw v) := fun v =>
    Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left (hd1 v)
  have hfw : ∀ v, MeasurableSet (fw v) := cqn_fw_measurable W s D₁ D₂ c y
  have hbw : ∀ v, MeasurableSet (bw v) := cqn_bw_measurable W s D₁ D₂ c y
  have hZm : Measurable (cqnPair q W s (ccubeZs (β := q.β) W)) :=
    (ccubeZs_measurable W).add ((ccubeZs_measurable W).comp (cqn_phi_measurable q W s))
  have hGm : Measurable G :=
    ccubeProd_measurable hZm θ measurable_const measurable_id measurable_const
  have hG1 : ∀ x, ‖G x‖ ≤ 1 := fun x => (ccubeProd_norm _ θ c y x).le
  have htrm : ∀ z : CTorV q.β, MeasurePreserving (· + z) volume volume :=
    fun z => measurePreserving_add_right volume z
  have havg := ccube_orbit_avg (t := t) (a := ph) hd hfw hbw hGm hG1 htrm
  set Pr : CTorV q.β → ℝ := fun x => ∏ v, ‖1 + ccubeFlipPhase t fw bw G ph v x‖ / 2 with hPr
  set F := {x : CTorV q.β | cqnCount W s D₁ D₂ c y x < N₀} with hF
  set e := Real.exp (-2 * N₀ * distZ (θ ⟨0, hr⟩ * m) ^ 2) with he
  have hgood : MeasurableSet {x | CCubeGood t fw bw G ph x} := ccube_good_measurable hfw hbw hGm
  have hPrm : Measurable Pr := by
    refine Finset.measurable_prod _ fun v _ => ?_
    refine (Measurable.norm (measurable_const.add ?_)).div_const _
    unfold ccubeFlipPhase
    exact Measurable.ite (hgood.inter (hfw v)) measurable_const
      (Measurable.ite (hgood.inter (hbw v)) measurable_const measurable_const)
  have hPr0 : ∀ x, 0 ≤ Pr x := fun x => Finset.prod_nonneg fun v _ => by positivity
  have hPr1 : ∀ x, Pr x ≤ 1 := fun x => ccube_flip_factor_le_one t fw bw G ph x
  -- goodness of regular bases
  have hgx : ∀ x ∉ E, CCubeGood t fw bw G ph x := by
    intro x hxE
    obtain ⟨hr1, hr2⟩ := hreg x hxE
    have g1 := ccubeK_good hP hmark hD₁ hr hJ hex θ hr1
    have g2 := ccubeK_good hP hmark hD₂ hr hJ hex θ hr2
    have htr' : (fun v => Φ (t v)) = ccubeKTrans (β := q.β) D₂ := funext fun v => htr v
    rw [← htr'] at g2
    have := cqn_good_comb Φ hd1 hd2 g1 g2
    rw [hGsplit]
    exact this
  -- the pointwise bound
  have hpt : ∀ x, Pr x ≤ e + E.indicator 1 x + F.indicator 1 x := by
    intro x
    have hi0 : 0 ≤ E.indicator (1 : CTorV q.β → ℝ) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hj0 : 0 ≤ F.indicator (1 : CTorV q.β → ℝ) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE]; simp only [Pi.one_apply]; linarith [hPr1 x]
    by_cases hxF : x ∈ F
    · rw [Set.indicator_of_mem hxF]; simp only [Pi.one_apply]; linarith [hPr1 x]
    have hcount : N₀ ≤ cqnCount W s D₁ D₂ c y x := by
      simp only [hF, Set.mem_ofPred_eq, not_lt] at hxF; exact hxF
    set S := Finset.univ.filter fun v => x ∈ fw v with hS
    have h1 := ccube_flip_factor_le t fw bw G ph S x (hgx x hxE) (fun v hv => Or.inl
      (Finset.mem_filter.1 hv).2)
    have h2 : ∑ v ∈ S, distZ (ph v) ^ 2 = S.card * distZ (θ ⟨0, hr⟩ * m) ^ 2 := by
      rw [Finset.sum_congr rfl fun v _ => by rw [hph, Pi.add_apply, hm v], Finset.sum_const,
        nsmul_eq_mul]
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
  have hFm : MeasurableSet F := cqn_count_measurable W s D₁ D₂ c y N₀
  have hiE : Integrable (E.indicator (1 : CTorV q.β → ℝ)) := (integrable_const 1).indicator hE
  have hiF : Integrable (F.indicator (1 : CTorV q.β → ℝ)) := (integrable_const 1).indicator hFm
  calc ‖∫ x, G x‖ ≤ ∫ x, Pr x := havg
    _ ≤ ∫ x, (e + E.indicator 1 x + F.indicator 1 x) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall hPr0) ?_
          (Filter.Eventually.of_forall hpt)
        exact ((integrable_const e).add hiE).add hiF
    _ = e + (volume E).toReal + (volume F).toReal := by
        have h1 : Integrable (fun x => e + E.indicator (1 : CTorV q.β → ℝ) x) :=
          (integrable_const e).add hiE
        rw [integral_add h1 hiF, integral_add (integrable_const e) hiE,
          integral_const, integral_indicator_one hE, integral_indicator_one hFm]
        simp [Measure.real]

end GelfondSarnak.PisotNumeration
