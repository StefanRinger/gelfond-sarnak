import GelfondSarnak.PisotNumeration.CQNegLInner
import GelfondSarnak.PisotNumeration.CCubeLExt

/-!
# Paired changes of `c:quadratic-cube`: robust changes and the full-measure set

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "A local change replaces a
legal word on `[−U, U]` by one of value one greater … These paired changes hold on an open set
`𝒢` of full Haar measure."

The centre point `z` (paper: `z = M^{−k}y`) is read by the first reading at `z` and by the
second reading at `𝓡z`. A *robust change at depth `k`* of a torus point `z` is a guarded change
`e` with `Δ(e) = β^{−k}` whose word `e.P` sits in every coding of every point `σ`-close to
`M^{−k}z` (`CQNegKRob`). A *paired change* of `z` with cost `c` is a robust change of `z` and
one of `𝓡z` whose digit increments add up to `c` (`CQNegKPair`).

* `cqnk_lift`: a torus point `σ`-close to `π(X)` has a lift `σ`-close to `X`;
* `cqnk_pair_ae`: almost every point has a paired change (two families of calls of
  `ccubeL_ext` with `Δ = 1`, `M^{−k}` and `𝓡` preserve Haar measure);
* `cqnk_pair_open`: a paired change persists on an open neighbourhood.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

/-! ### Lifts of close points -/

section lift

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A torus point `σ`-close to `π(X)` (coordinatewise) has a lift `σ`-close to `X`. -/
theorem cqnk_lift (p : CTorV β) (X : Fin (dimP β) → ℝ) {σ : ℝ}
    (h : ∀ i, dist (p i) (ctorProj X i) < σ) :
    ∃ yy : Fin (dimP β) → ℝ, p = ctorProj yy ∧ ∀ i, |yy i - X i| < σ := by
  obtain ⟨Y, rfl⟩ := ctorProj_surjective p
  refine ⟨Y + fun i => ((-round (Y i - X i) : ℤ) : ℝ), (ctorProj_add_intVec _ _).symm,
    fun i => ?_⟩
  have hi := h i
  rw [dist_eq_norm] at hi
  simp only [ctorProj] at hi
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hi
  simp only [Pi.add_apply, Int.cast_neg]
  rw [show Y i + -(round (Y i - X i) : ℝ) - X i = Y i - X i - round (Y i - X i) by ring]
  exact hi

/-- Two torus points close to each other: the triangle inequality coordinatewise. -/
theorem cqnk_dist_tri (p p' p'' : CTorV β) {s t : ℝ} (h1 : ∀ i, dist (p i) (p' i) < s)
    (h2 : ∀ i, dist (p' i) (p'' i) < t) : ∀ i, dist (p i) (p'' i) < s + t :=
  fun i => (dist_triangle _ _ _).trans_lt (add_lt_add (h1 i) (h2 i))

end lift

variable (q : CQuadData)

/-! ### Definitions -/

/-- `M^{−k}` on the torus (`M^{−1} = calgAinvN β` is integral for a unit). -/
def cqnkInv (k : ℕ) : CTorV q.β → CTorV q.β := ctorEndo (calgAinvN q.β ^ k)

/-- The reflection `𝓡` on the torus. -/
def cqnkR : CTorV q.β → CTorV q.β := ctorEndo (cqnRefl q)

/-- The digit increment of a change `(p, P, P')`: `∑P' − ∑P`. -/
def cqnkCost (e : ℕ × List ℕ × List ℕ) : ℤ := (e.2.2.sum : ℤ) - (e.2.1.sum : ℤ)

/-- Paper: c:quadratic-cube. A robust change of `z` at depth `k`: a guarded change `e` of
length `≤ n` with `Δ(e) = β^{−k}` whose word sits in every coding of length `n` of every point
`σ`-close to `M^{−k}z`. -/
def CQNegKRob (z : CTorV q.β) (k n : ℕ) (e : ℕ × List ℕ × List ℕ) (σ : ℝ) : Prop :=
  CCubeKChange q.β n e ∧ ccubeKDelta q.β e = 1 / q.β ^ k ∧ 0 < σ ∧
    ∀ p' : CTorV q.β, (∀ i, dist (p' i) (cqnkInv q k z i) < σ) →
      ∀ w ∈ ccubeWords n p', CCubeHas e.1 e.2.1 w

/-- Paper: c:quadratic-cube. A paired change of the centre point `z` with cost `c`: robust
changes of `z` (first reading) and of `𝓡z` (second reading) with total increment `c`. -/
def CQNegKPair (z : CTorV q.β) (c : ℤ) : Prop :=
  ∃ (k n : ℕ) (e : ℕ × List ℕ × List ℕ) (σ : ℝ) (k' n' : ℕ) (e' : ℕ × List ℕ × List ℕ)
    (σ' : ℝ), CQNegKRob q z k n e σ ∧ CQNegKRob q (cqnkR q z) k' n' e' σ' ∧
      cqnkCost e + cqnkCost e' = c

/-! ### Basic facts -/

theorem cqnkInv_proj (k : ℕ) (X : Fin (dimP q.β) → ℝ) :
    cqnkInv q k (ctorProj X) = ctorProj (cqnAct q (calgAinvN q.β ^ k) X) :=
  cqn_endo_proj q _ X

theorem cqnkR_proj (X : Fin (dimP q.β) → ℝ) :
    cqnkR q (ctorProj X) = ctorProj (cqnAct q (cqnRefl q) X) :=
  cqn_endo_proj q _ X

theorem cqnkInv_continuous (k : ℕ) : Continuous (cqnkInv q k) := ctorEndo_continuous _

theorem cqnkR_continuous : Continuous (cqnkR q) := ctorEndo_continuous _

theorem cqnkInv_mp (k : ℕ) : MeasurePreserving (cqnkInv q k) volume volume := by
  refine ctorTor_endo_measurePreserving _ ?_
  rw [Matrix.det_pow]
  exact pow_ne_zero _ (cqn_ainv_det q)

theorem cqnkR_mp : MeasurePreserving (cqnkR q) volume volume := by
  have h := cqn_refl_mp q (ε := 1) (Or.inl rfl)
  rw [one_smul] at h
  exact h

/-! ### Almost every point has a paired change -/

/-- Almost every point has a robust change (for every `a₀`, `ccubeL_ext` with `Δ = 1` gives a
success set of measure `≥ 1 − a₀` at the centre depth `k₀`). -/
theorem cqnk_rob_ae (hW : WeakFiniteness) :
    volume {z : CTorV q.β | ∀ (k n : ℕ) (e : ℕ × List ℕ × List ℕ) (σ : ℝ),
      ¬ CQNegKRob q z k n e σ} = 0 := by
  have hP := q.isPisot
  have hβ0 := q.beta_pos
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hΔz : (1 : ℝ) ∈ ZInv q.β := one_mem _
  obtain ⟨k₀, n₀, E₀, O, σ, hσ, hOo, hOc, hE₀, hOp⟩ :=
    ccubeL_ext hW hP (Δ := 1) one_pos hΔz (a₀ := (ε : ℝ)) (by exact_mod_cast hε)
  have hsub : {z : CTorV q.β | ∀ (k n : ℕ) (e : ℕ × List ℕ × List ℕ) (σ : ℝ),
      ¬ CQNegKRob q z k n e σ} ⊆ cqnkInv q k₀ ⁻¹' Oᶜ := by
    intro z hz hzO
    obtain ⟨e, he, hrob⟩ := hOp _ hzO
    refine hz k₀ n₀ e σ ⟨(hE₀ e he).1, ?_, hσ, hrob⟩
    rw [(hE₀ e he).2]
  calc volume _ ≤ volume (cqnkInv q k₀ ⁻¹' Oᶜ) := measure_mono hsub
    _ = volume Oᶜ := (cqnkInv_mp q k₀).measure_preimage hOo.isClosed_compl.measurableSet.nullMeasurableSet
    _ ≤ ENNReal.ofReal ε := hOc
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- Paper: c:quadratic-cube ("These paired changes hold on an open set `𝒢` of full Haar
measure"). Almost every centre point has a paired change. -/
theorem cqnk_pair_ae (hW : WeakFiniteness) :
    volume {z : CTorV q.β | ∀ c : ℤ, ¬ CQNegKPair q z c} = 0 := by
  set B := {z : CTorV q.β | ∀ (k n : ℕ) (e : ℕ × List ℕ × List ℕ) (σ : ℝ),
      ¬ CQNegKRob q z k n e σ} with hB
  have hB0 := cqnk_rob_ae q hW
  have hsub : {z : CTorV q.β | ∀ c : ℤ, ¬ CQNegKPair q z c} ⊆ B ∪ cqnkR q ⁻¹' B := by
    intro z hz
    by_contra hzB
    simp only [Set.mem_union, not_or, Set.mem_preimage, hB, Set.mem_ofPred_eq, not_forall,
      not_not] at hzB
    obtain ⟨⟨k, n, e, σ, h1⟩, ⟨k', n', e', σ', h2⟩⟩ := hzB
    exact hz _ ⟨k, n, e, σ, k', n', e', σ', h1, h2, rfl⟩
  refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
  rw [hB0, (cqnkR_mp q).quasiMeasurePreserving.preimage_null hB0, add_zero]

/-! ### Paired changes persist on open sets -/

theorem cqnk_rob_near {z z' : CTorV q.β} {k n : ℕ} {e : ℕ × List ℕ × List ℕ} {σ : ℝ}
    (h : CQNegKRob q z k n e σ) (hz : ∀ i, dist (cqnkInv q k z' i) (cqnkInv q k z i) < σ / 2) :
    CQNegKRob q z' k n e (σ / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, by positivity, fun p' hp' => h4 p' ?_⟩
  have := cqnk_dist_tri _ _ _ hp' hz
  intro i
  have hi := this i
  linarith

/-- A paired change persists on an open neighbourhood. -/
theorem cqnk_pair_open {z : CTorV q.β} {c : ℤ} (h : CQNegKPair q z c) :
    ∃ U : Set (CTorV q.β), IsOpen U ∧ z ∈ U ∧ ∀ z' ∈ U, CQNegKPair q z' c := by
  obtain ⟨k, n, e, σ, k', n', e', σ', h1, h2, hc⟩ := h
  refine ⟨{z' | (∀ i, dist (cqnkInv q k z' i) (cqnkInv q k z i) < σ / 2) ∧
      ∀ i, dist (cqnkInv q k' (cqnkR q z') i) (cqnkInv q k' (cqnkR q z) i) < σ' / 2}, ?_, ?_, ?_⟩
  · refine IsOpen.inter ?_ ?_
    · exact (ccubeL_nbhd_isOpen (cqnkInv q k z) (σ / 2)).preimage (cqnkInv_continuous q k)
    · exact (ccubeL_nbhd_isOpen (cqnkInv q k' (cqnkR q z)) (σ' / 2)).preimage
        ((cqnkInv_continuous q k').comp (cqnkR_continuous q))
  · have h3 := h1.2.2.1
    have h4 := h2.2.2.1
    exact ⟨fun i => by simp only [dist_self]; positivity,
      fun i => by simp only [dist_self]; positivity⟩
  · rintro z' ⟨hz1, hz2⟩
    exact ⟨k, n, e, σ / 2, k', n', e', σ' / 2, cqnk_rob_near q h1 hz1, cqnk_rob_near q h2 hz2, hc⟩

end GelfondSarnak.PisotNumeration
