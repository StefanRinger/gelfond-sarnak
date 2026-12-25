import GelfondSarnak.PisotNumeration.CCubeLInner

/-!
# Good offsets (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "the offsets are controlled at `R_*`
by domination: for each external offset, separated trials of the closed failure set `Oᶜ` (of
small Haar measure) succeed at most a proportion `1/(2r)` of the centres, except on mass
`O(Q^{−c})`" (`ctorTor_trials_bad_gen` with `CCubeOffsetLaw`).

* `ccubeL_hits_measurable`: the sets `{z : t ≤ #hits(z)}` are measurable.
* `ccubeL_good_card`: if every external offset fails at fewer than `N/(2r)` centres, at least
  `N/2` centres are good for all external offsets.
* `ccubeL_bad_mass`: the mass of the bad offsets.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ccubeL_hits_measurable {ι : Type*} [Fintype ι] {T : UnitAddTorus ι → UnitAddTorus ι}
    (hT : Measurable T) {L : ℕ} (e : Fin L → ℕ) (τ : Fin L → UnitAddTorus ι)
    {K : Set (UnitAddTorus ι)} (hK : MeasurableSet K) (t : ℝ) :
    MeasurableSet {z | t ≤ (ctorHits T e τ K z : ℝ)} := by
  classical
  have hf : Measurable fun z => (ctorHits T e τ K z : ℝ) := by
    have : (fun z => (ctorHits T e τ K z : ℝ)) =
        fun z => ∑ j : Fin L, ((fun z => T^[e j] z + τ j) ⁻¹' K).indicator (fun _ => (1 : ℝ)) z := by
      funext z
      unfold ctorHits
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : T^[e j] z + τ j ∈ K
      · rw [ite_eq_left_iff.2 (fun h' => absurd hj h'), Set.indicator_of_mem
          (show z ∈ (fun z => T^[e j] z + τ j) ⁻¹' K from hj)]
        simp
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' hj), Set.indicator_of_notMem
          (show z ∉ (fun z => T^[e j] z + τ j) ⁻¹' K from hj)]
        simp
    rw [this]
    refine Finset.measurable_sum _ fun j _ => measurable_const.indicator ?_
    exact ((hT.iterate (e j)).add_const (τ j)) hK
  exact measurableSet_le measurable_const hf

open Classical in
/-- Paper: c:cube (good offsets: at least half of the centres). -/
theorem ccubeL_good_card {r N : ℕ} (hr : 1 ≤ r) (O : Set (CTorV β)) (τ : CTorV β) (sd : ℕ)
    (ed : Fin N → ℕ) (c : Fin r → CTorV β)
    (hgood : ∀ j : Fin r, j.val ≠ 0 →
      (ctorHits (ctorEndo (calgA β)) ed (fun _ => τ) Oᶜ ((ctorA β)^[sd] (c j)) : ℝ) <
        1 / (2 * r) * N) :
    (N : ℝ) / 2 ≤ ((Finset.univ.filter fun v : Fin N =>
      ∀ j : Fin r, j.val ≠ 0 → (ctorA β)^[sd + ed v] (c j) + τ ∈ O).card : ℝ) := by
  classical
  set P : Fin N → Prop := fun v => ∀ j : Fin r, j.val ≠ 0 → (ctorA β)^[sd + ed v] (c j) + τ ∈ O
    with hPd
  set R := Finset.univ.filter fun j : Fin r => j.val ≠ 0 with hR
  set B : Fin r → Finset (Fin N) := fun j => Finset.univ.filter fun v =>
    (ctorEndo (calgA β))^[ed v] ((ctorA β)^[sd] (c j)) + τ ∈ Oᶜ with hB
  have hsub : (Finset.univ.filter fun v => ¬ P v) ⊆ R.biUnion B := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPd, not_forall] at hv
    obtain ⟨j, hj, hjv⟩ := hv
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, ?_⟩
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]
    have e : (ctorEndo (calgA β))^[ed v] ((ctorA β)^[sd] (c j)) = (ctorA β)^[sd + ed v] (c j) := by
      rw [Nat.add_comm, Function.iterate_add_apply]; rfl
    rw [e]; exact hjv
  have hcardB : ∀ j ∈ R, ((B j).card : ℝ) < 1 / (2 * r) * N := by
    intro j hj
    have := hgood j (Finset.mem_filter.1 hj).2
    unfold ctorHits at this
    simpa [hB] using this
  have hR : (R.card : ℝ) ≤ r := by
    have : R.card ≤ r := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hbad : ((Finset.univ.filter fun v => ¬ P v).card : ℝ) ≤ N / 2 := by
    have h1 : (Finset.univ.filter fun v => ¬ P v).card ≤ ∑ j ∈ R, (B j).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((∑ j ∈ R, (B j).card : ℕ) : ℝ) ≤ R.card * (1 / (2 * r) * N) := by
      push_cast
      have := Finset.sum_le_sum fun j hj => (hcardB j hj).le
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have h3 : (R.card : ℝ) * (1 / (2 * r) * N) ≤ N / 2 := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      calc (R.card : ℝ) * (1 / (2 * r) * N) ≤ r * (1 / (2 * r) * N) :=
            mul_le_mul_of_nonneg_right hR (by positivity)
        _ = N / 2 := by field_simp
    calc _ ≤ ((∑ j ∈ R, (B j).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2.trans h3
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have htot' : ((Finset.univ.filter P).card : ℝ) + (Finset.univ.filter fun v => ¬ P v).card = N := by
    exact_mod_cast htot
  linarith

/-- Paper: c:cube (the mass of the bad offsets). -/
theorem ccubeL_bad_mass {r : ℕ} (μ : Measure (Fin r → CTorV β)) (sd : ℕ) (S : Set (CTorV β))
    (ν : Fin r → Measure (CTorV β)) {Cdom D : ℝ} {Bν : ℝ}
    (hdom : ∀ j : Fin r, j.val ≠ 0 →
      μ {c | (ctorA β)^[sd] (c j) ∈ S} ≤ ENNReal.ofReal Cdom * ν j S + ENNReal.ofReal D)
    (hν : ∀ j : Fin r, j.val ≠ 0 → ν j S ≤ ENNReal.ofReal Bν) :
    μ {c | ∃ j : Fin r, j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S} ≤
      ENNReal.ofReal (r * (max Cdom 0 * max Bν 0 + max D 0)) := by
  classical
  have hsub : {c : Fin r → CTorV β | ∃ j : Fin r, j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S} ⊆
      ⋃ j : Fin r, {c | j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S} := by
    intro c ⟨j, hj, hc⟩; exact Set.mem_iUnion.2 ⟨j, hj, hc⟩
  have hj : ∀ j : Fin r, μ {c | j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S} ≤
      ENNReal.ofReal (max Cdom 0 * max Bν 0 + max D 0) := by
    intro j
    by_cases hj0 : j.val = 0
    · have : {c : Fin r → CTorV β | j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S} = ∅ := by
        ext c; simp [hj0]
      rw [this, measure_empty]; exact zero_le
    · have e : {c : Fin r → CTorV β | j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S} =
          {c | (ctorA β)^[sd] (c j) ∈ S} := by ext c; simp [hj0]
      rw [e]
      refine (hdom j hj0).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (le_max_right _ _),
        ENNReal.ofReal_mul (le_max_right _ _)]
      gcongr
      · exact le_max_left _ _
      · exact (hν j hj0).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · exact le_max_left _ _
  calc _ ≤ μ (⋃ j : Fin r, {c | j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S}) := measure_mono hsub
    _ ≤ ∑ j : Fin r, μ {c | j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin r, ENNReal.ofReal (max Cdom 0 * max Bν 0 + max D 0) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = ENNReal.ofReal (r * (max Cdom 0 * max Bν 0 + max D 0)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end GelfondSarnak.PisotNumeration
