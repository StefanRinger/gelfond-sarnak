import GelfondSarnak.PisotNumeration.CCubeWords

/-!
# Measurability of coding-word predicates (`c:cube`)

`{q | w ∈ ccubeWords n q}` is the image under `ℝ^d → 𝕋^d` of a closed set of lifts, hence a
countable union of compact sets; so all predicates "every (some) coding word of `q` has
property `P`" are measurable, and so is the canonical digit sum `ccubeZs`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ccube_phys_continuous : Continuous (phys β) := by
  unfold phys
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const

theorem ccube_conjF_continuous (σ : Emb β) : Continuous (conjF β σ) := by
  unfold conjF
  exact continuous_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp (continuous_apply k)).mul continuous_const

/-- The closed set of lifts of the codings with word `w`. -/
def ccubeLiftSet (n : ℕ) (w : List ℕ) : Set (Fin (dimP β) → ℝ) :=
  {l | phys β l ≤ 0 ∧ -phys β l ≤ 1 ∧
    (∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ l‖ ≤ (⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹) ∧
    0 ≤ β ^ n * -phys β l - hornerR β w ∧ β ^ n * -phys β l - hornerR β w ≤ capAfter β 1 w}

theorem ccube_liftSet_closed (n : ℕ) (w : List ℕ) : IsClosed (ccubeLiftSet (β := β) n w) := by
  have hp := ccube_phys_continuous (β := β)
  have hr : Continuous fun l : Fin (dimP β) → ℝ => β ^ n * -phys β l - hornerR β w :=
    (continuous_const.mul hp.neg).sub continuous_const
  have e : ccubeLiftSet (β := β) n w = {l | phys β l ≤ 0} ∩ ({l | -phys β l ≤ 1} ∩
      ((⋂ σ : Emb β, ⋂ (_ : σ ≠ realEmb β),
        {l | ‖conjF β σ l‖ ≤ (⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹}) ∩
      ({l | 0 ≤ β ^ n * -phys β l - hornerR β w} ∩
        {l | β ^ n * -phys β l - hornerR β w ≤ capAfter β 1 w}))) := by
    ext l; simp [ccubeLiftSet]
  rw [e]
  exact (isClosed_le hp continuous_const).inter ((isClosed_le hp.neg continuous_const).inter
    ((isClosed_iInter fun σ => isClosed_iInter fun _ =>
      isClosed_le (ccube_conjF_continuous σ).norm continuous_const).inter
    ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))))

theorem ccube_mem_words_iff {n : ℕ} {w : List ℕ} {q : CTorV β} :
    w ∈ ccubeWords n q ↔ (w.length = n ∧ Legal β w) ∧ q ∈ ctorProj '' ccubeLiftSet n w := by
  constructor
  · rintro ⟨κ, rfl⟩
    exact ⟨⟨κ.length_word, κ.legal_word⟩, κ.lift,
      ⟨κ.phys_nonpos, κ.neg_phys_le_one, κ.conj_le, κ.rem_nonneg, κ.rem_le_cap⟩, κ.proj_lift⟩
  · rintro ⟨⟨hlen, hleg⟩, l, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    exact ⟨⟨l, rfl, h1, h2, h3, w, hlen, hleg, hlen ▸ h4, hlen ▸ h5⟩, rfl⟩

theorem ccube_measurableSet_proj_closed {S : Set (Fin (dimP β) → ℝ)} (hS : IsClosed S) :
    MeasurableSet (ctorProj '' S : Set (CTorV β)) := by
  have hcov : ctorProj '' S = ⋃ z : Fin (dimP β) → ℤ,
      ctorProj '' (S ∩ Set.Icc (fun i => (z i : ℝ)) (fun i => (z i : ℝ) + 1)) := by
    ext q
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact Set.mem_iUnion.2 ⟨fun i => ⌊l i⌋, l, ⟨hl, fun i => Int.floor_le (l i),
        fun i => (Int.lt_floor_add_one (l i)).le⟩, rfl⟩
    · intro hq
      obtain ⟨z, l, hl, hlq⟩ := Set.mem_iUnion.1 hq
      exact ⟨l, hl.1, hlq⟩
  rw [hcov]
  exact MeasurableSet.iUnion fun z =>
    (((isCompact_Icc).of_isClosed_subset (hS.inter isClosed_Icc)
      Set.inter_subset_right).image ctorProj_continuous).isClosed.measurableSet

theorem ccube_measurableSet_mem_words (n : ℕ) (w : List ℕ) :
    MeasurableSet {q : CTorV β | w ∈ ccubeWords n q} := by
  classical
  by_cases h : w.length = n ∧ Legal β w
  · have : {q : CTorV β | w ∈ ccubeWords n q} = ctorProj '' ccubeLiftSet n w := by
      ext q; simp only [Set.mem_ofPred_eq, ccube_mem_words_iff, h, true_and]
    rw [this]
    exact ccube_measurableSet_proj_closed (ccube_liftSet_closed n w)
  · have : {q : CTorV β | w ∈ ccubeWords n q} = ∅ := by
      ext q; simp only [Set.mem_ofPred_eq, ccube_mem_words_iff, h, false_and]; rfl
    rw [this]; exact MeasurableSet.empty

theorem ccube_measurableSet_forall (n : ℕ) (P : List ℕ → Prop) :
    MeasurableSet {q : CTorV β | ∀ w ∈ ccubeWords n q, P w} := by
  classical
  have : {q : CTorV β | ∀ w ∈ ccubeWords n q, P w} =
      ⋂ w : List ℕ, ⋂ (_ : ¬ P w), {q | w ∈ ccubeWords n q}ᶜ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h w hw hm => hw (h w hm), fun h w hm => by_contra fun hw => h w hw hm⟩
  rw [this]
  exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
    (ccube_measurableSet_mem_words n w).compl

theorem ccube_measurableSet_exists (n : ℕ) (P : List ℕ → Prop) :
    MeasurableSet {q : CTorV β | ∃ w ∈ ccubeWords n q, P w} := by
  classical
  have : {q : CTorV β | ∃ w ∈ ccubeWords n q, P w} =
      ⋃ w : List ℕ, ⋃ (_ : P w), {q | w ∈ ccubeWords n q} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨w, hm, hw⟩ => ⟨w, hw, hm⟩, fun ⟨w, hw, hm⟩ => ⟨w, hm, hw⟩⟩
  rw [this]
  exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ =>
    ccube_measurableSet_mem_words n w

theorem ccubeDig_measurable (n i : ℕ) :
    Measurable fun q : CTorV β => ccubeDig (ccubeWords n q) i := by
  classical
  refine measurable_to_countable' fun e => ?_
  set C : ℕ → Set (CTorV β) := fun e => {q | ∃ w ∈ ccubeWords n q, ccubeAt w i = e} ∩
    {q | ∀ w ∈ ccubeWords n q, ccubeAt w i = e}
  have hC : ∀ e, MeasurableSet (C e) := fun e =>
    (ccube_measurableSet_exists n _).inter (ccube_measurableSet_forall n _)
  have : (fun q : CTorV β => ccubeDig (ccubeWords n q) i) ⁻¹' {e} =
      C e ∪ ((⋂ e', (C e')ᶜ) ∩ {_q | (0 : ℕ) = e}) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, C]
    unfold ccubeDig
    by_cases h : ∃ e, (∃ w ∈ ccubeWords n q, ccubeAt w i = e) ∧
        ∀ w ∈ ccubeWords n q, ccubeAt w i = e
    · rw [dite_eq_left h]
      have hs := h.choose_spec
      constructor
      · intro he; left; rw [← he]; exact hs
      · rintro (⟨⟨w, hw, hwe⟩, hall⟩ | ⟨hn, _⟩)
        · obtain ⟨⟨w', hw', hw'e⟩, hall'⟩ := hs
          rw [← hw'e, hall w' hw']
        · exact absurd hs (hn _)
    · rw [dite_eq_right h]
      constructor
      · intro he
        right
        exact ⟨fun e' he' => h ⟨e', he'⟩, he⟩
      · rintro (h' | ⟨_, he⟩)
        · exact absurd ⟨e, h'⟩ h
        · exact he
  rw [this]
  exact (hC e).union ((MeasurableSet.iInter fun e' => (hC e').compl).inter
    (MeasurableSet.const _))

theorem ccubeZs_measurable (W : ℕ) : Measurable (ccubeZs (β := β) W) := by
  unfold ccubeZs
  exact Finset.measurable_sum _ fun i _ =>
    measurable_from_top.comp (ccubeDig_measurable (2 * W) i)

end GelfondSarnak.PisotNumeration
