import GelfondSarnak.MorphicInputs.Birkhoff
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proof of Birkhoff's pointwise ergodic theorem (bounded case)

This file proves the standard statement `BirkhoffPointwise` (module `Birkhoff`): for a
measure-preserving map `S` of a probability space and a bounded measurable `f : Ω → ℂ`, the
averages `N⁻¹ ∑_{n<N} f(S^n z)` converge almost everywhere to a measurable function.

The proof is the classical one via the maximal ergodic theorem in Garsia's form
(P. Walters, *An Introduction to Ergodic Theory*, GTM 79, Theorems 1.14 and its maximal lemma;
M. Einsiedler, T. Ward, *Ergodic Theory with a view towards Number Theory*, GTM 259,
Theorem 2.30 and Proposition 2.24).

* `integral_indicator_maxSum_nonneg`: with `M_N = max_{0 ≤ k ≤ N} S_k h`, one has
  `∫_{M_N > 0} h ≥ 0` (Garsia).
* `integral_indicator_nonneg_of_invariant`: if `E` is `S`-invariant and every point of `E`
  has a positive partial sum, then `∫_E h ≥ 0`.
* `measure_lo_inter_hi`: for `a < b` the invariant set where the averages are frequently
  below `a` and frequently above `b` is null.
* `ae_exists_tendsto_birkhoffAverage`: real case, a.e. convergence.
* `birkhoffPointwise_holds`: the complex statement with a measurable limit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset

namespace GelfondSarnak.MorphicInputs

section Maximal

variable {Ω : Type*} [MeasurableSpace Ω] {τ : Measure Ω} {S : Ω → Ω}

/-- The maximal partial sum `M_N(z) = max_{0 ≤ k ≤ N} S_k h(z)`, where `S_k h` is the Birkhoff
sum (maximal ergodic theorem, Garsia's form). -/
noncomputable def maxSum (S : Ω → Ω) (h : Ω → ℝ) (N : ℕ) (z : Ω) : ℝ :=
  (range (N + 1)).sup' nonempty_range_add_one fun k => birkhoffSum S h k z

theorem le_maxSum (h : Ω → ℝ) {k N : ℕ} (hk : k ≤ N) (z : Ω) :
    birkhoffSum S h k z ≤ maxSum S h N z :=
  le_sup' (fun k => birkhoffSum S h k z) (mem_range.2 (Nat.lt_succ_of_le hk))

theorem maxSum_nonneg (h : Ω → ℝ) (N : ℕ) (z : Ω) : 0 ≤ maxSum S h N z := by
  have := le_maxSum (S := S) h (Nat.zero_le N) z
  rwa [birkhoffSum_zero_apply] at this

/-- Garsia's key inequality: where `M_N > 0`, `M_N ≤ h + M_N ∘ S`. -/
theorem maxSum_le_add (h : Ω → ℝ) (N : ℕ) (z : Ω) (hpos : 0 < maxSum S h N z) :
    maxSum S h N z ≤ h z + maxSum S h N (S z) := by
  obtain ⟨k, hk, hkeq⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := N))
    (fun k => birkhoffSum S h k z)
  change maxSum S h N z = birkhoffSum S h k z at hkeq
  rw [hkeq] at hpos ⊢
  cases k with
  | zero => rw [birkhoffSum_zero_apply] at hpos; exact absurd hpos (lt_irrefl 0)
  | succ j =>
    rw [birkhoffSum_succ_apply']
    have hj : j ≤ N := by have := mem_range.1 hk; omega
    linarith [le_maxSum (S := S) h hj (S z)]

theorem birkhoffSum_le_mul {h : Ω → ℝ} {C : ℝ} (hC : ∀ z, |h z| ≤ C) (k : ℕ) (z : Ω) :
    birkhoffSum S h k z ≤ k * C := by
  unfold birkhoffSum
  calc ∑ n ∈ range k, h (S^[n] z) ≤ ∑ _n ∈ range k, C :=
        sum_le_sum fun n _ => (le_abs_self _).trans (hC _)
    _ = k * C := by rw [sum_const, card_range, nsmul_eq_mul]

theorem measurable_birkhoffSum (hS : Measurable S) {h : Ω → ℝ} (hh : Measurable h) (k : ℕ) :
    Measurable (birkhoffSum S h k) := by
  unfold birkhoffSum
  exact Finset.measurable_sum _ fun n _ => hh.comp (hS.iterate n)

theorem measurable_maxSum (hS : Measurable S) {h : Ω → ℝ} (hh : Measurable h) (N : ℕ) :
    Measurable (maxSum S h N) :=
  Finset.measurable_range_sup'' fun k _ => measurable_birkhoffSum hS hh k

variable [IsProbabilityMeasure τ]

/-- MAXIMAL ERGODIC THEOREM (Garsia's form): `∫_{M_N > 0} h ≥ 0` for bounded measurable `h`. -/
theorem integral_indicator_maxSum_nonneg (hS : MeasurePreserving S τ τ) {h : Ω → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) (N : ℕ) :
    0 ≤ ∫ z, {z | 0 < maxSum S h N z}.indicator h z ∂τ := by
  have hM := measurable_maxSum hS.measurable hh N
  have hC0 : ∀ z, 0 ≤ C := fun z => (abs_nonneg _).trans (hC z)
  have hMi : Integrable (maxSum S h N) τ := by
    refine Integrable.of_bound hM.aestronglyMeasurable (N * C) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (maxSum_nonneg h N z)]
    refine sup'_le _ _ fun k hk => (birkhoffSum_le_mul hC k z).trans ?_
    have := mem_range.1 hk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 this) (hC0 z)
  have hMSi : Integrable (fun z => maxSum S h N (S z)) τ := hS.integrable_comp_of_integrable hMi
  have hhi : Integrable h τ :=
    Integrable.of_bound hh.aestronglyMeasurable C (Eventually.of_forall fun z => hC z)
  have hset : MeasurableSet {z | 0 < maxSum S h N z} := measurableSet_lt measurable_const hM
  have key : ∀ z, maxSum S h N z - maxSum S h N (S z) ≤
      {z | 0 < maxSum S h N z}.indicator h z := by
    intro z
    by_cases hz : 0 < maxSum S h N z
    · rw [Set.indicator_of_mem (show z ∈ {z | 0 < maxSum S h N z} from hz)]
      linarith [maxSum_le_add h N z hz]
    · rw [Set.indicator_of_notMem (show z ∉ {z | 0 < maxSum S h N z} from hz)]
      have h0 : maxSum S h N z = 0 := le_antisymm (not_lt.1 hz) (maxSum_nonneg h N z)
      linarith [maxSum_nonneg (S := S) h N (S z)]
  have e : ∫ z, (maxSum S h N z - maxSum S h N (S z)) ∂τ = 0 := by
    have hmap : ∫ z, maxSum S h N (S z) ∂τ = ∫ z, maxSum S h N z ∂τ := by
      rw [← integral_map hS.measurable.aemeasurable (by rw [hS.map_eq]; exact hM.aestronglyMeasurable),
        hS.map_eq]
    rw [integral_sub hMi hMSi, hmap, sub_self]
  calc (0 : ℝ) = ∫ z, (maxSum S h N z - maxSum S h N (S z)) ∂τ := e.symm
    _ ≤ _ := integral_mono (hMi.sub hMSi) (hhi.indicator hset) key

/-- If `E` is `S`-invariant and every point of `E` has a positive Birkhoff sum of `h`, then
`∫_E h ≥ 0` (consequence of the maximal ergodic theorem). -/
theorem integral_indicator_nonneg_of_invariant (hS : MeasurePreserving S τ τ) {h : Ω → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) {E : Set Ω} (hE : MeasurableSet E)
    (hinv : ∀ z, S z ∈ E ↔ z ∈ E) (hpos : ∀ z ∈ E, ∃ k, 0 < birkhoffSum S h k z) :
    0 ≤ ∫ z, E.indicator h z ∂τ := by
  set hE' : Ω → ℝ := E.indicator h with hE'def
  have hit : ∀ n z, S^[n] z ∈ E ↔ z ∈ E := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [Function.iterate_succ_apply', hinv, ih]
  have hsum : ∀ k z, z ∈ E → birkhoffSum S hE' k z = birkhoffSum S h k z := by
    intro k z hz
    unfold birkhoffSum
    exact sum_congr rfl fun n _ => Set.indicator_of_mem ((hit n z).2 hz) h
  have hmeas' : Measurable hE' := hh.indicator hE
  have hC' : ∀ z, |hE' z| ≤ C := by
    intro z
    by_cases hz : z ∈ E
    · rw [hE'def, Set.indicator_of_mem hz]; exact hC z
    · rw [hE'def, Set.indicator_of_notMem hz, abs_zero]; exact (abs_nonneg _).trans (hC z)
  have hlim : Tendsto (fun N => ∫ z, {z | 0 < maxSum S hE' N z}.indicator hE' z ∂τ) atTop
      (𝓝 (∫ z, hE' z ∂τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun N => ?_)
      (integrable_const C) (fun N => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · exact (hmeas'.indicator (measurableSet_lt measurable_const
        (measurable_maxSum hS.measurable hmeas' N))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      by_cases hz : 0 < maxSum S hE' N z
      · rw [Set.indicator_of_mem (show z ∈ {z | 0 < maxSum S hE' N z} from hz)]; exact hC' z
      · rw [Set.indicator_of_notMem (show z ∉ {z | 0 < maxSum S hE' N z} from hz), abs_zero]
        exact (abs_nonneg _).trans (hC' z)
    · by_cases hz : z ∈ E
      · obtain ⟨k, hk⟩ := hpos z hz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k] with N hN
        have h1 : 0 < maxSum S hE' N z :=
          lt_of_lt_of_le (by rw [hsum k z hz]; exact hk) (le_maxSum hE' hN z)
        rw [Set.indicator_of_mem (show z ∈ {z | 0 < maxSum S hE' N z} from h1)]
      · have h0 : hE' z = 0 := Set.indicator_of_notMem hz h
        refine tendsto_const_nhds.congr fun N => ?_
        rw [Set.indicator_apply, h0, ite_self]
  exact ge_of_tendsto' hlim fun N => integral_indicator_maxSum_nonneg hS hmeas' hC' N

end Maximal

section Real

theorem frequently_lt_shift {u v : ℕ → ℝ} (hd : Tendsto (fun N => u N - v N) atTop (𝓝 0))
    {q q' : ℝ} (hq : q < q') (h : ∃ᶠ N in atTop, v N < q) : ∃ᶠ N in atTop, u N < q' := by
  have hev : ∀ᶠ N in atTop, u N - v N < q' - q := (tendsto_order.1 hd).2 _ (by linarith)
  exact (h.and_eventually hev).mono fun N ⟨h1, h2⟩ => by linarith

theorem frequently_gt_shift {u v : ℕ → ℝ} (hd : Tendsto (fun N => u N - v N) atTop (𝓝 0))
    {q q' : ℝ} (hq : q' < q) (h : ∃ᶠ N in atTop, q < v N) : ∃ᶠ N in atTop, q' < u N := by
  have hev : ∀ᶠ N in atTop, q' - q < u N - v N := (tendsto_order.1 hd).1 _ (by linarith)
  exact (h.and_eventually hev).mono fun N ⟨h1, h2⟩ => by linarith

theorem measurableSet_frequently {Ω : Type*} [MeasurableSpace Ω] {p : ℕ → Ω → Prop}
    (hp : ∀ N, MeasurableSet {z | p N z}) : MeasurableSet {z | ∃ᶠ N in atTop, p N z} := by
  have e : {z | ∃ᶠ N in atTop, p N z} = ⋂ M : ℕ, ⋃ N : ℕ, ⋃ (_ : M ≤ N), {z | p N z} := by
    ext z; simp [Filter.frequently_atTop]
  rw [e]
  exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N =>
    MeasurableSet.iUnion fun _ => hp N

variable {Ω : Type*} [MeasurableSpace Ω] {τ : Measure Ω} [IsProbabilityMeasure τ] {S : Ω → Ω}

/-- Points whose Birkhoff averages are frequently below some rational `q < a`. -/
def loSet (S : Ω → Ω) (g : Ω → ℝ) (a : ℝ) : Set Ω :=
  {z | ∃ q : ℚ, (q : ℝ) < a ∧ ∃ᶠ N in atTop, birkhoffAverage ℝ S g N z < q}

/-- Points whose Birkhoff averages are frequently above some rational `q > b`. -/
def hiSet (S : Ω → Ω) (g : Ω → ℝ) (b : ℝ) : Set Ω :=
  {z | ∃ q : ℚ, b < q ∧ ∃ᶠ N in atTop, (q : ℝ) < birkhoffAverage ℝ S g N z}

theorem measurable_birkhoffAverage (hS : Measurable S) {g : Ω → ℝ} (hg : Measurable g) (N : ℕ) :
    Measurable (birkhoffAverage ℝ S g N) := by
  change Measurable fun z => (N : ℝ)⁻¹ * birkhoffSum S g N z
  exact measurable_const.mul (measurable_birkhoffSum hS hg N)

theorem measurableSet_loSet (hS : Measurable S) {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) :
    MeasurableSet (loSet S g a) := by
  have e : loSet S g a = ⋃ q : {q : ℚ // (q : ℝ) < a},
      {z | ∃ᶠ N in atTop, birkhoffAverage ℝ S g N z < (q : ℚ)} := by
    ext z; simp [loSet]
  rw [e]
  exact MeasurableSet.iUnion fun q => measurableSet_frequently fun N =>
    measurableSet_lt (measurable_birkhoffAverage hS hg N) measurable_const

theorem measurableSet_hiSet (hS : Measurable S) {g : Ω → ℝ} (hg : Measurable g) (b : ℝ) :
    MeasurableSet (hiSet S g b) := by
  have e : hiSet S g b = ⋃ q : {q : ℚ // b < (q : ℝ)},
      {z | ∃ᶠ N in atTop, ((q : ℚ) : ℝ) < birkhoffAverage ℝ S g N z} := by
    ext z; simp [hiSet]
  rw [e]
  exact MeasurableSet.iUnion fun q => measurableSet_frequently fun N =>
    measurableSet_lt measurable_const (measurable_birkhoffAverage hS hg N)

theorem tendsto_birkhoffAverage_shift {g : Ω → ℝ} {C : ℝ} (hC : ∀ z, |g z| ≤ C) (z : Ω) :
    Tendsto (fun N => birkhoffAverage ℝ S g N (S z) - birkhoffAverage ℝ S g N z) atTop (𝓝 0) := by
  have hb : Bornology.IsBounded (Set.range g) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
  exact tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb S z

theorem loSet_invariant {g : Ω → ℝ} {C : ℝ} (hC : ∀ z, |g z| ≤ C) (a : ℝ) (z : Ω) :
    S z ∈ loSet S g a ↔ z ∈ loSet S g a := by
  have h1 := tendsto_birkhoffAverage_shift (S := S) hC z
  have h2 : Tendsto (fun N => birkhoffAverage ℝ S g N z - birkhoffAverage ℝ S g N (S z)) atTop
      (𝓝 0) := by simpa using h1.neg
  constructor
  · rintro ⟨q, hqa, hq⟩
    obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hqa
    exact ⟨q', hq2, frequently_lt_shift h2 hq1 hq⟩
  · rintro ⟨q, hqa, hq⟩
    obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hqa
    exact ⟨q', hq2, frequently_lt_shift h1 hq1 hq⟩

theorem hiSet_invariant {g : Ω → ℝ} {C : ℝ} (hC : ∀ z, |g z| ≤ C) (b : ℝ) (z : Ω) :
    S z ∈ hiSet S g b ↔ z ∈ hiSet S g b := by
  have h1 := tendsto_birkhoffAverage_shift (S := S) hC z
  have h2 : Tendsto (fun N => birkhoffAverage ℝ S g N z - birkhoffAverage ℝ S g N (S z)) atTop
      (𝓝 0) := by simpa using h1.neg
  constructor
  · rintro ⟨q, hqb, hq⟩
    obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hqb
    exact ⟨q', hq1, frequently_gt_shift h2 hq2 hq⟩
  · rintro ⟨q, hqb, hq⟩
    obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hqb
    exact ⟨q', hq1, frequently_gt_shift h1 hq2 hq⟩

theorem birkhoffAverage_eq (g : Ω → ℝ) (N : ℕ) (z : Ω) :
    birkhoffAverage ℝ S g N z = (N : ℝ)⁻¹ * ∑ n ∈ range N, g (S^[n] z) := rfl

theorem exists_pos_of_frequently {u : ℕ → ℝ} {q : ℝ} (h : ∃ᶠ N in atTop, q < u N) :
    ∃ N, 1 ≤ N ∧ q < u N := by
  obtain ⟨N, hN, hq⟩ := Filter.frequently_atTop.1 h 1
  exact ⟨N, hN, hq⟩

/-- For `a < b`, the invariant set where the averages are frequently below `a` and frequently
above `b` is null (Walters, proof of Theorem 1.14). -/
theorem measure_lo_inter_hi (hS : MeasurePreserving S τ τ) {g : Ω → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) {a b : ℝ} (hab : a < b) :
    τ (loSet S g a ∩ hiSet S g b) = 0 := by
  set E := loSet S g a ∩ hiSet S g b with hEdef
  have hEm : MeasurableSet E :=
    (measurableSet_loSet hS.measurable hg a).inter (measurableSet_hiSet hS.measurable hg b)
  have hinv : ∀ z, S z ∈ E ↔ z ∈ E := fun z => by
    simp only [hEdef, Set.mem_inter_iff, loSet_invariant hC, hiSet_invariant hC]
  -- `h₁ = g - b` and `h₂ = a - g`
  have hb1 : ∀ z, |g z - b| ≤ C + |b| := fun z =>
    (abs_sub _ _).trans (add_le_add (hC z) le_rfl)
  have hb2 : ∀ z, |a - g z| ≤ |a| + C := fun z =>
    (abs_sub _ _).trans (add_le_add le_rfl (hC z))
  have I1 : 0 ≤ ∫ z, E.indicator (fun z => g z - b) z ∂τ := by
    refine integral_indicator_nonneg_of_invariant hS (hg.sub measurable_const) hb1 hEm hinv ?_
    rintro z ⟨-, q, hqb, hq⟩
    obtain ⟨N, hN, hqN⟩ := exists_pos_of_frequently hq
    refine ⟨N, ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [birkhoffAverage_eq, lt_inv_mul_iff₀ hNpos] at hqN
    show 0 < ∑ n ∈ range N, (g (S^[n] z) - b)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    nlinarith
  have I2 : 0 ≤ ∫ z, E.indicator (fun z => a - g z) z ∂τ := by
    refine integral_indicator_nonneg_of_invariant hS (measurable_const.sub hg) hb2 hEm hinv ?_
    rintro z ⟨⟨q, hqa, hq⟩, -⟩
    obtain ⟨N, hN, hqN⟩ := Filter.frequently_atTop.1 hq 1
    refine ⟨N, ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [birkhoffAverage_eq, inv_mul_lt_iff₀ hNpos] at hqN
    show 0 < ∑ n ∈ range N, (a - g (S^[n] z))
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    nlinarith
  have hi1 : Integrable (fun z => g z - b) τ :=
    Integrable.of_bound (hg.sub measurable_const).aestronglyMeasurable _
      (Eventually.of_forall fun z => hb1 z)
  have hi2 : Integrable (fun z => a - g z) τ :=
    Integrable.of_bound (measurable_const.sub hg).aestronglyMeasurable _
      (Eventually.of_forall fun z => hb2 z)
  have hsum : ∫ z, E.indicator (fun z => g z - b) z ∂τ + ∫ z, E.indicator (fun z => a - g z) z ∂τ
      = τ.real E * (a - b) := by
    rw [← integral_add (hi1.indicator hEm) (hi2.indicator hEm), ← smul_eq_mul,
      ← integral_indicator_const (a - b) hEm]
    congr 1; ext z
    by_cases hz : z ∈ E
    · simp only [Set.indicator_of_mem hz]; ring
    · simp only [Set.indicator_of_notMem hz]; ring
  have hle : τ.real E ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : τ.real E * (a - b) < 0 := mul_neg_of_pos_of_neg hcon (by linarith)
    linarith
  exact (measureReal_eq_zero_iff).1 (le_antisymm hle measureReal_nonneg)

/-- BIRKHOFF'S POINTWISE ERGODIC THEOREM, real bounded case: the averages converge a.e. -/
theorem ae_exists_tendsto_birkhoffAverage (hS : MeasurePreserving S τ τ) {g : Ω → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    ∀ᵐ z ∂τ, ∃ l, Tendsto (fun N => birkhoffAverage ℝ S g N z) atTop (𝓝 l) := by
  set B : Set Ω := ⋃ p : {p : ℚ × ℚ // p.1 < p.2},
    loSet S g (p.1.1 : ℝ) ∩ hiSet S g (p.1.2 : ℝ) with hB
  have hBnull : τ B = 0 :=
    measure_iUnion_null fun p => measure_lo_inter_hi hS hg hC (by exact_mod_cast p.2)
  have hbd : ∀ N z, |birkhoffAverage ℝ S g N z| ≤ C := by
    intro N z
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [birkhoffAverage_zero_apply, abs_zero]; exact (abs_nonneg _).trans (hC z)
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [birkhoffAverage_eq, abs_mul, abs_of_pos (inv_pos.2 hNpos), inv_mul_le_iff₀ hNpos]
      calc |∑ n ∈ range N, g (S^[n] z)| ≤ ∑ n ∈ range N, |g (S^[n] z)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ range N, C := sum_le_sum fun n _ => hC _
        _ = N * C := by rw [sum_const, card_range, nsmul_eq_mul]
  have hae : ∀ᵐ z ∂τ, z ∉ B := measure_eq_zero_iff_ae_notMem.1 hBnull
  filter_upwards [hae] with z hz
  set u : ℕ → ℝ := fun N => birkhoffAverage ℝ S g N z with hu
  have hb1 : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨C, fun N => (abs_le.1 (hbd N z)).2⟩
  have hb2 : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of ⟨-C, fun N => (abs_le.1 (hbd N z)).1⟩
  have hle : liminf u atTop ≤ limsup u atTop := liminf_le_limsup hb1 hb2
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
    obtain ⟨b, hb1', hb2'⟩ := exists_rat_btwn ha2
    obtain ⟨q1, hq1, hq1'⟩ := exists_rat_btwn ha1
    obtain ⟨q2, hq2, hq2'⟩ := exists_rat_btwn hb2'
    have hab : a < b := by exact_mod_cast hb1'
    apply hz
    rw [hB, Set.mem_iUnion]
    refine ⟨⟨(a, b), hab⟩, ⟨q1, hq1', frequently_lt_of_liminf_lt hb1.isCoboundedUnder_ge hq1⟩,
      ⟨q2, hq2, frequently_lt_of_lt_limsup hb2.isCoboundedUnder_le hq2'⟩⟩
  · exact ⟨_, tendsto_of_liminf_eq_limsup heq rfl hb1 hb2⟩

end Real

section Complex

/-- Proof of `BirkhoffPointwise` (Birkhoff's pointwise ergodic theorem for bounded
measurable functions), by the real case applied to real and imaginary parts. -/
theorem birkhoffPointwise_holds : BirkhoffPointwise := by
  intro Ω _ τ _ S hS f hf ⟨M, hM⟩
  set avg : ℕ → Ω → ℂ := fun N z => (N : ℂ)⁻¹ * ∑ n ∈ range N, f (S^[n] z) with havg
  have hinv : ∀ N : ℕ, ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := fun N => by push_cast; rfl
  have hre : ∀ N z, (avg N z).re = birkhoffAverage ℝ S (fun z => (f z).re) N z := by
    intro N z
    rw [havg, birkhoffAverage_eq]
    simp only
    rw [hinv, Complex.re_ofReal_mul, Complex.re_sum]
  have him : ∀ N z, (avg N z).im = birkhoffAverage ℝ S (fun z => (f z).im) N z := by
    intro N z
    rw [havg, birkhoffAverage_eq]
    simp only
    rw [hinv, Complex.im_ofReal_mul, Complex.im_sum]
  have h1 := ae_exists_tendsto_birkhoffAverage hS (Complex.measurable_re.comp hf)
    (fun z => (Complex.abs_re_le_norm _).trans (hM z))
  have h2 := ae_exists_tendsto_birkhoffAverage hS (Complex.measurable_im.comp hf)
    (fun z => (Complex.abs_im_le_norm _).trans (hM z))
  have hconv : ∀ᵐ z ∂τ, ∃ l, Tendsto (fun N => avg N z) atTop (𝓝 l) := by
    filter_upwards [h1, h2] with z ⟨l1, hl1⟩ ⟨l2, hl2⟩
    refine ⟨(l1 : ℂ) + (l2 : ℂ) * Complex.I, ?_⟩
    have := ((Complex.continuous_ofReal.tendsto l1).comp hl1).add
      (((Complex.continuous_ofReal.tendsto l2).comp hl2).mul_const Complex.I)
    refine this.congr fun N => ?_
    have e := Complex.re_add_im (avg N z)
    rw [hre, him] at e
    exact e
  have hmeas : ∀ N, Measurable (avg N) := fun N =>
    measurable_const.mul (Finset.measurable_sum _ fun n _ => hf.comp (hS.measurable.iterate n))
  set L : Ω → ℂ := fun z => limUnder atTop (fun N => avg N z) with hL
  have hLt : ∀ᵐ z ∂τ, Tendsto (fun N => avg N z) atTop (𝓝 (L z)) :=
    hconv.mono fun z ⟨l, hl⟩ => tendsto_nhds_limUnder ⟨l, hl⟩
  have hLm : AEMeasurable L τ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun N => (hmeas N).aemeasurable) hLt
  refine ⟨hLm.mk L, hLm.measurable_mk, ?_⟩
  filter_upwards [hLt, hLm.ae_eq_mk] with z hz hz'
  rwa [← hz']

end Complex


end GelfondSarnak.MorphicInputs
