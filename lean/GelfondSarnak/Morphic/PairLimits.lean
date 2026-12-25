import GelfondSarnak.Morphic.ACReduction
import GelfondSarnak.Morphic.TransferStatements

/-!
# Pair limits `τ_{p,q}` (Appendix E, proof of `d:ac-transfer`, `d:pair-limit`)

`τ_{p,q} = lim_N N⁻¹ ∑_{m ≥ 1, pm, qm ∈ I_N} δ_{(x_{N,pm}, x_{N,qm})}` along a subsequence;
invariance under `T^{Dp} × T^{Dq}` by telescoping on the interval of eligible `m`,
and marginals at most `ρ/p`, `ρ/q` by `d:multiples-marginal`.
First a general extraction lemma for finite measures of mass at most one carried by a
fixed compact set (normalize, then Prokhorov).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction ENNReal
  NNReal

/-! ### Extraction for finite measures -/

section Extraction

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.SeparableSpace X]

/-- A sequence of measures of mass `≤ 1` carried by a compact set has a subsequence
converging against all bounded continuous functions to a finite measure. -/
theorem exists_subseq_tendsto_finiteMeasure {K : Set X} (hK : IsCompact K)
    (μ : ℕ → Measure X) (hμ : ∀ j, μ j Set.univ ≤ 1) (hμK : ∀ j, μ j Kᶜ = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : Measure X, IsFiniteMeasure τ ∧
      ∀ f : X →ᵇ ℂ, Tendsto (fun j => ∫ x, f x ∂(μ (φ j))) atTop (𝓝 (∫ x, f x ∂τ)) := by
  have hfin : ∀ j, IsFiniteMeasure (μ j) := fun j =>
    ⟨lt_of_le_of_lt (hμ j) ENNReal.one_lt_top⟩
  rcases K.eq_empty_or_nonempty with hK0 | ⟨x₀, hx₀⟩
  · refine ⟨id, strictMono_id, 0, inferInstance, fun f => ?_⟩
    have hzero : ∀ j, μ j = 0 := fun j => by
      have := hμK j
      rw [hK0, Set.compl_empty] at this
      exact Measure.measure_univ_eq_zero.mp this
    simp [hzero]
  -- masses and normalized measures
  let κ : ℕ → ℝ := fun j => (μ j Set.univ).toReal
  have hκ : ∀ j, κ j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hμ j)⟩
  have hnorm : ∀ j, μ j Set.univ ≠ 0 → IsProbabilityMeasure ((μ j Set.univ)⁻¹ • μ j) := by
    intro j hj
    constructor
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hj (measure_ne_top _ _)]
  let πm : ℕ → Measure X := fun j =>
    if μ j Set.univ = 0 then Measure.dirac x₀ else (μ j Set.univ)⁻¹ • μ j
  have hπm : ∀ j, IsProbabilityMeasure (πm j) := by
    intro j
    simp only [πm]
    split_ifs with hj
    · infer_instance
    · exact hnorm j hj
  let π : ℕ → ProbabilityMeasure X := fun j => ⟨πm j, hπm j⟩
  have hπcoe : ∀ j, (π j : Measure X) = πm j := fun j => rfl
  have hπK : ∀ j, (π j : Measure X) Kᶜ = 0 := by
    intro j
    rw [hπcoe]
    simp only [πm]
    split_ifs with hj
    · rw [Measure.dirac_apply' _ hK.isClosed.measurableSet.compl]
      exact Set.indicator_of_notMem (fun h : x₀ ∈ Kᶜ => h hx₀) _
    · rw [Measure.smul_apply, smul_eq_mul, hμK j, mul_zero]
  have hint : ∀ j (f : X →ᵇ ℂ), ∫ x, f x ∂(μ j) = (κ j : ℂ) * ∫ x, f x ∂(π j : Measure X) := by
    intro j f
    rw [hπcoe]
    by_cases hj : μ j Set.univ = 0
    · have h0 : μ j = 0 := Measure.measure_univ_eq_zero.mp hj
      simp [h0, κ]
    · simp only [πm, if_neg hj]
      rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, ← mul_assoc]
      simp only [κ]
      push_cast
      rw [mul_inv_cancel₀ (by exact_mod_cast (ENNReal.toReal_pos hj (measure_ne_top _ _)).ne'),
        one_mul]
  -- extract the masses
  obtain ⟨κ₀, hκ₀, φ1, hφ1, hκlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) hκ
  rw [isClosed_Icc.closure_eq] at hκ₀
  -- extract the normalized measures (Prokhorov)
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure X) : Measure X) | ν ∈ Set.range (π ∘ φ1)} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [Function.comp_apply, hπK]
    exact bot_le
  obtain ⟨π₀, -, φ2, hφ2, hπlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun j => subset_closure (Set.mem_range_self j))
  have hfinτ : IsFiniteMeasure (ENNReal.ofReal κ₀ • (π₀ : Measure X)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, ENNReal.ofReal κ₀ • (π₀ : Measure X), hfinτ, fun f => ?_⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hπlim f
  have h2 := (Complex.continuous_ofReal.tendsto _).comp (hκlim.comp hφ2.tendsto_atTop)
  have h3 := h2.mul h1
  rw [integral_smul_measure, ENNReal.toReal_ofReal hκ₀.1, Complex.real_smul]
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [hint]

/-- Simultaneous extraction for finitely many sequences. -/
theorem exists_subseq_tendsto_finiteMeasure_family {ι : Type*} (S : Finset ι) {K : Set X}
    (hK : IsCompact K) (μ : ι → ℕ → Measure X) (hμ : ∀ i j, μ i j Set.univ ≤ 1)
    (hμK : ∀ i j, μ i j Kᶜ = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ S, ∃ τ : Measure X, IsFiniteMeasure τ ∧
      ∀ f : X →ᵇ ℂ, Tendsto (fun j => ∫ x, f x ∂(μ i (φ j))) atTop (𝓝 (∫ x, f x ∂τ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a S _ ih =>
    obtain ⟨φ, hφ, hS⟩ := ih
    obtain ⟨ψ, hψ, τ, hτ, hlim⟩ := exists_subseq_tendsto_finiteMeasure hK (fun j => μ a (φ j))
      (fun j => hμ a _) (fun j => hμK a _)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact ⟨τ, hτ, hlim⟩
    · obtain ⟨τ', hτ', hlim'⟩ := hS i hiS
      exact ⟨τ', hτ', fun f => (hlim' f).comp hψ.tendsto_atTop⟩

end Extraction

/-- Invariance from equality of integrals of bounded continuous functions. -/
theorem measurePreserving_of_forall_integral_comp_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {τ : Measure X} [IsFiniteMeasure τ] {R : X → X} (hR : Continuous R)
    (h : ∀ f : X →ᵇ ℂ, ∫ x, f (R x) ∂τ = ∫ x, f x ∂τ) : MeasurePreserving R τ τ := by
  refine ⟨hR.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hR.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have := h (bcfOfReal f)
  simp only [bcfOfReal_apply] at this
  have hre : ∀ g : X → ℝ, ∫ x, (g x : ℂ) ∂τ = ((∫ x, g x ∂τ : ℝ) : ℂ) := fun g => integral_ofReal
  rw [hre (fun x => f (R x)), hre (fun x => f x)] at this
  exact_mod_cast this

/-- Telescoping over an order-convex finite set of naturals. -/
theorem norm_sum_telescope_convex_le {E : Type*} [NormedAddCommGroup E] (M : Finset ℕ)
    (hM : ∀ a ∈ M, ∀ b ∈ M, ∀ m, a ≤ m → m ≤ b → m ∈ M) (g : ℕ → E) {B : ℝ}
    (hg : ∀ m, ‖g m‖ ≤ B) : ‖∑ m ∈ M, (g (m + 1) - g m)‖ ≤ 2 * B := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty, norm_zero]
    linarith [(norm_nonneg (g 0)).trans (hg 0)]
  · have hIcc : M = Finset.Icc (M.min' hne) (M.max' hne) := by
      ext m
      constructor
      · intro hm
        exact Finset.mem_Icc.mpr ⟨M.min'_le m hm, M.le_max' m hm⟩
      · intro hm
        rw [Finset.mem_Icc] at hm
        exact hM _ (M.min'_mem hne) _ (M.max'_mem hne) m hm.1 hm.2
    rw [hIcc, sum_Icc_telescope g _ _ (by linarith [M.min'_le _ (M.max'_mem hne)])]
    calc ‖g (M.max' hne + 1) - g (M.min' hne)‖ ≤ ‖g (M.max' hne + 1)‖ + ‖g (M.min' hne)‖ :=
          norm_sub_le _ _
      _ ≤ B + B := add_le_add (hg _) (hg _)
      _ = 2 * B := by ring

/-! ### Pair measures -/

variable {P : MorphicPresentation}

namespace EmpiricalData

variable (d : EmpiricalData P)

/-- The eligible `m`: `1 ≤ m ≤ N/max(p,q)` with `pm, qm ∈ I`. -/
def pairSet (j p q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (d.N j / max p q)).filter (fun m => p * m ∈ d.window j ∧ q * m ∈ d.window j)

/-- The pair `(x_{pm}, x_{qm})`. -/
def pairPoint (j p q m : ℕ) : P.SysPoint × P.SysPoint := (d.point j (p * m), d.point j (q * m))

/-- `N⁻¹ ∑_{m eligible} δ_{(x_{pm}, x_{qm})}`. -/
def pairMeasure (j p q : ℕ) : Measure (P.SysPoint × P.SysPoint) :=
  ((d.N j : ℝ≥0∞))⁻¹ • ∑ m ∈ d.pairSet j p q, Measure.dirac (d.pairPoint j p q m)

theorem integral_pairMeasure (j p q : ℕ) (f : P.SysPoint × P.SysPoint →ᵇ ℂ) :
    ∫ z, f z ∂(d.pairMeasure j p q) =
      ((d.N j : ℂ))⁻¹ * ∑ m ∈ d.pairSet j p q, f (d.pairPoint j p q m) := by
  rw [pairMeasure, integral_smul_measure, integral_finsetSum_measure
    (fun m _ => (f.integrable _))]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

theorem pairSet_card_le (j p q : ℕ) : (d.pairSet j p q).card ≤ d.N j :=
  calc (d.pairSet j p q).card ≤ (Finset.Icc 1 (d.N j / max p q)).card :=
        Finset.card_filter_le _ _
    _ = d.N j / max p q := by simp
    _ ≤ d.N j := Nat.div_le_self _ _

theorem pairMeasure_univ_le (j p q : ℕ) : d.pairMeasure j p q Set.univ ≤ 1 := by
  simp only [pairMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  rcases Nat.eq_zero_or_pos (d.N j) with h0 | hpos
  · have : d.pairSet j p q = ∅ := by
      apply Finset.card_eq_zero.mp
      have := d.pairSet_card_le j p q
      omega
    simp [this]
  · calc ((d.N j : ℝ≥0∞))⁻¹ * ((d.pairSet j p q).card : ℝ≥0∞)
        ≤ ((d.N j : ℝ≥0∞))⁻¹ * (d.N j : ℝ≥0∞) := by
          gcongr
          exact_mod_cast d.pairSet_card_le j p q
      _ = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)

theorem pairMeasure_compl (j p q : ℕ) {K : Set (P.SysPoint × P.SysPoint)} (hK : MeasurableSet K)
    (hmem : ∀ m, d.pairPoint j p q m ∈ K) : d.pairMeasure j p q Kᶜ = 0 := by
  simp only [pairMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero fun m _ => ?_, mul_zero]
  rw [Measure.dirac_apply' _ hK.compl]
  exact Set.indicator_of_notMem (fun h : d.pairPoint j p q m ∈ Kᶜ => h (hmem m)) _

theorem pairSet_convex (j p q : ℕ) :
    ∀ a ∈ d.pairSet j p q, ∀ b ∈ d.pairSet j p q, ∀ m, a ≤ m → m ≤ b → m ∈ d.pairSet j p q := by
  intro a ha b hb m ham hmb
  simp only [pairSet, Finset.mem_filter, Finset.mem_Icc, window] at ha hb ⊢
  refine ⟨⟨by omega, by omega⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans ha.2.1.1 (Nat.mul_le_mul_left p ham)
  · exact le_trans (Nat.mul_le_mul_left p hmb) hb.2.1.2
  · exact le_trans ha.2.2.1 (Nat.mul_le_mul_left q ham)
  · exact le_trans (Nat.mul_le_mul_left q hmb) hb.2.2.2

/-- Following the points without reset for `k` steps. -/
theorem point_add_of_no_reset (D j a k : ℕ)
    (h : ∀ n, a ≤ n → n < a + k → d.point j (n + 1) = P.sysStep D (d.point j n)) :
    d.point j (a + k) = P.sysStep (D * k) (d.point j a) := by
  induction k with
  | zero => simp [MorphicPresentation.sysStep_zero]
  | succ k ih =>
      rw [← add_assoc, h (a + k) (by omega) (by omega), ih (fun n h1 h2 => h n h1 (by omega)),
        ← MorphicPresentation.sysStep_add, mul_add, mul_one, add_comm D (D * k)]

open Classical in
/-- The reset set `{1 ≤ n ≤ N_j : x_{j,n+1} ≠ T^D x_{j,n}}`. -/
def resetSet (D j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (d.N j)).filter (fun n => d.point j (n + 1) ≠ P.sysStep D (d.point j n))

theorem card_resetSet (D j : ℕ) : (d.resetSet D j).card = d.resetCount D j := rfl

theorem point_succ_of_notMem_resetSet {D j n : ℕ} (h1 : n ∈ Finset.Icc 1 (d.N j))
    (h2 : n ∉ d.resetSet D j) : d.point j (n + 1) = P.sysStep D (d.point j n) := by
  classical
  by_contra hne
  apply h2
  simp only [resetSet, Finset.mem_filter]
  exact ⟨h1, hne⟩

/-- The exceptional `m`: a reset in `[pm, pm+p)` or `[qm, qm+q)`, or the last block. -/
def pairBad (D j p q : ℕ) : Finset ℕ :=
  (d.resetSet D j).image (· / p) ∪ (d.resetSet D j).image (· / q) ∪ {d.N j / p, d.N j / q}

theorem card_pairBad_le (D j p q : ℕ) :
    (d.pairBad D j p q).card ≤ 2 * (d.resetSet D j).card + 2 := by
  classical
  unfold pairBad
  calc _ ≤ ((d.resetSet D j).image (· / p) ∪ (d.resetSet D j).image (· / q)).card +
        ({d.N j / p, d.N j / q} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ ((d.resetSet D j).image (· / p)).card + ((d.resetSet D j).image (· / q)).card + 2 := by
        gcongr
        · exact Finset.card_union_le _ _
        · exact Finset.card_le_two
    _ ≤ (d.resetSet D j).card + (d.resetSet D j).card + 2 :=
        add_le_add (add_le_add Finset.card_image_le Finset.card_image_le) le_rfl
    _ = 2 * (d.resetSet D j).card + 2 := by ring

theorem point_block_of_notMem_pairBad {D j p m : ℕ} (hp : 1 ≤ p) (hm1 : 1 ≤ m)
    (hpm : p * m ≤ d.N j) (hbad1 : m ∉ (d.resetSet D j).image (· / p))
    (hbad2 : m ≠ d.N j / p) :
    d.point j (p * (m + 1)) = P.sysStep (D * p) (d.point j (p * m)) := by
  rw [mul_add, mul_one]
  refine d.point_add_of_no_reset D j (p * m) p fun n h1 h2 => ?_
  have hdiv : n / p = m := Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1)
    (by rw [add_mul, one_mul, mul_comm]; exact h2)
  have hnN : n ≤ d.N j := by
    by_contra hlt
    rw [not_le] at hlt
    apply hbad2
    exact (Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hpm)
      (by rw [add_mul, one_mul, mul_comm]; omega)).symm
  have hn1 : 1 ≤ n := le_trans (le_trans hm1 (Nat.le_mul_of_pos_left m hp)) h1
  refine d.point_succ_of_notMem_resetSet (Finset.mem_Icc.mpr ⟨hn1, hnN⟩) fun hR => ?_
  exact hbad1 (Finset.mem_image.mpr ⟨n, hR, hdiv⟩)

theorem pairPoint_step {D j p q m : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hwin : d.window j ⊆ Finset.Icc 1 (d.N j)) (hm : m ∈ d.pairSet j p q)
    (hbad : m ∉ d.pairBad D j p q) :
    Prod.map (P.sysStep (D * p)) (P.sysStep (D * q)) (d.pairPoint j p q m) =
      d.pairPoint j p q (m + 1) := by
  classical
  simp only [pairSet, Finset.mem_filter, Finset.mem_Icc] at hm
  simp only [pairBad, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hbad
  have hpm := (Finset.mem_Icc.mp (hwin hm.2.1)).2
  have hqm := (Finset.mem_Icc.mp (hwin hm.2.2)).2
  simp only [pairPoint, Prod.map]
  rw [d.point_block_of_notMem_pairBad hp hm.1.1 hpm hbad.1.1 hbad.2.1,
    d.point_block_of_notMem_pairBad hq hm.1.1 hqm hbad.1.2 hbad.2.2]

theorem norm_sum_pair_step_sub_le (D j p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hwin : d.window j ⊆ Finset.Icc 1 (d.N j)) (f : P.SysPoint × P.SysPoint →ᵇ ℂ) :
    ‖∑ m ∈ d.pairSet j p q, (f (Prod.map (P.sysStep (D * p)) (P.sysStep (D * q))
      (d.pairPoint j p q m)) - f (d.pairPoint j p q m))‖ ≤
      2 * ‖f‖ * (3 + 2 * (d.resetSet D j).card) := by
  classical
  set R := Prod.map (P.sysStep (D * p)) (P.sysStep (D * q)) with hR
  have hbound : ∀ x y, ‖f x - f y‖ ≤ 2 * ‖f‖ := fun x y =>
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm y)
      _ = 2 * ‖f‖ := by ring
  have hsplit : ∀ m, f (R (d.pairPoint j p q m)) - f (d.pairPoint j p q m) =
      (f (d.pairPoint j p q (m + 1)) - f (d.pairPoint j p q m)) +
        (f (R (d.pairPoint j p q m)) - f (d.pairPoint j p q (m + 1))) := fun m => by abel
  rw [Finset.sum_congr rfl fun m _ => hsplit m, Finset.sum_add_distrib]
  have h1 : ‖∑ m ∈ d.pairSet j p q, (f (d.pairPoint j p q (m + 1)) - f (d.pairPoint j p q m))‖
      ≤ 2 * ‖f‖ :=
    norm_sum_telescope_convex_le _ (d.pairSet_convex j p q) (fun m => f (d.pairPoint j p q m))
      fun m => f.norm_coe_le_norm _
  have h2 : ‖∑ m ∈ d.pairSet j p q,
      (f (R (d.pairPoint j p q m)) - f (d.pairPoint j p q (m + 1)))‖ ≤
      2 * ‖f‖ * (2 * (d.resetSet D j).card + 2) := by
    calc _ ≤ ∑ m ∈ d.pairSet j p q, ‖f (R (d.pairPoint j p q m)) -
          f (d.pairPoint j p q (m + 1))‖ := norm_sum_le _ _
      _ = ∑ m ∈ (d.pairSet j p q).filter (fun m => m ∈ d.pairBad D j p q),
          ‖f (R (d.pairPoint j p q m)) - f (d.pairPoint j p q (m + 1))‖ := by
          refine (Finset.sum_filter_of_ne fun m hm hne => ?_).symm
          by_contra hbad
          apply hne
          rw [hR, d.pairPoint_step hp hq hwin hm hbad, sub_self, norm_zero]
      _ ≤ ∑ m ∈ d.pairBad D j p q, 2 * ‖f‖ := by
          refine (Finset.sum_le_sum fun m _ => hbound _ _).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.mp hm).2)
            fun _ _ _ => by positivity
      _ = 2 * ‖f‖ * (d.pairBad D j p q).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * ‖f‖ * (2 * (d.resetSet D j).card + 2) := by
          gcongr
          exact_mod_cast d.card_pairBad_le D j p q
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * ‖f‖ + 2 * ‖f‖ * (2 * (d.resetSet D j).card + 2) := add_le_add h1 h2
    _ = 2 * ‖f‖ * (3 + 2 * (d.resetSet D j).card) := by ring

end EmpiricalData

/-- Paper, proof of d:ac-transfer: every pair limit `τ_{p,q}` is invariant under
`T^{Dp} × T^{Dq}`, by telescoping on the interval of eligible `m`. -/
theorem pairLimit_invariant {d : EmpiricalData P} {D p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hres : d.FewResets D) (hN : Tendsto d.N atTop atTop)
    (hwin : ∀ j, d.window j ⊆ Finset.Icc 1 (d.N j))
    {τ : Measure (P.SysPoint × P.SysPoint)} [IsFiniteMeasure τ]
    (hτ : ∀ f : P.SysPoint × P.SysPoint →ᵇ ℂ,
      Tendsto (fun j => ∫ z, f z ∂(d.pairMeasure j p q)) atTop (𝓝 (∫ z, f z ∂τ))) :
    MeasurePreserving (Prod.map (P.sysStep (D * p)) (P.sysStep (D * q))) τ τ := by
  have hRc : Continuous (Prod.map (P.sysStep (D * p)) (P.sysStep (D * q))) :=
    (P.continuous_sysStep _).prodMap (P.continuous_sysStep _)
  refine measurePreserving_of_forall_integral_comp_eq hRc fun f => ?_
  let fR : P.SysPoint × P.SysPoint →ᵇ ℂ := f.compContinuous ⟨_, hRc⟩
  have h1 := (hτ fR).sub (hτ f)
  have hRN : Tendsto (fun j => ((d.resetSet D j).card : ℝ) / d.N j) atTop (𝓝 0) := hres
  have hinvN : Tendsto (fun j => ((d.N j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hmaj : Tendsto (fun j => 2 * ‖f‖ * (3 * ((d.N j : ℝ))⁻¹ +
      2 * (((d.resetSet D j).card : ℝ) / d.N j))) atTop (𝓝 0) := by
    simpa using ((hinvN.const_mul 3).add (hRN.const_mul 2)).const_mul (2 * ‖f‖)
  have h0 : Tendsto (fun j => ∫ z, fR z ∂(d.pairMeasure j p q) -
      ∫ z, f z ∂(d.pairMeasure j p q)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) hmaj
    rw [d.integral_pairMeasure, d.integral_pairMeasure, ← mul_sub, ← Finset.sum_sub_distrib,
      norm_mul, norm_inv, Complex.norm_natCast]
    calc ((d.N j : ℝ))⁻¹ * ‖∑ m ∈ d.pairSet j p q, (fR (d.pairPoint j p q m) -
          f (d.pairPoint j p q m))‖
        ≤ ((d.N j : ℝ))⁻¹ * (2 * ‖f‖ * (3 + 2 * (d.resetSet D j).card)) :=
          mul_le_mul_of_nonneg_left (d.norm_sum_pair_step_sub_le D j p q hp hq (hwin j) f)
            (by positivity)
      _ = 2 * ‖f‖ * (3 * ((d.N j : ℝ))⁻¹ + 2 * (((d.resetSet D j).card : ℝ) / d.N j)) := by
          ring
  have := tendsto_nhds_unique h1 h0
  have heq : ∫ z, fR z ∂τ = ∫ z, f (Prod.map (P.sysStep (D * p)) (P.sysStep (D * q)) z) ∂τ :=
    rfl
  rw [← heq]
  exact sub_eq_zero.mp this

theorem tendsto_re_of_ofReal {a : ℕ → ℝ} {z : ℂ}
    (h : Tendsto (fun j => (a j : ℂ)) atTop (𝓝 z)) : Tendsto a atTop (𝓝 z.re) := by
  have := (Complex.continuous_re.tendsto z).comp h
  refine this.congr fun j => ?_
  simp

/-- The marginals of a pair limit are dominated by the full limit `ρ`. -/
theorem pairLimit_marginal_le {d : EmpiricalData P} {p q k : ℕ} (hk : 1 ≤ k)
    (sel : P.SysPoint × P.SysPoint → P.SysPoint) (hsel : Continuous sel)
    (hselp : ∀ j m, sel (d.pairPoint j p q m) = d.point j (k * m))
    (hselw : ∀ j m, m ∈ d.pairSet j p q → k * m ∈ d.window j)
    (hwin : ∀ j, d.window j ⊆ Finset.Icc 1 (d.N j)) {ρ : Measure P.SysPoint}
    (hρ : IsFullLimit d ρ) {τ : Measure (P.SysPoint × P.SysPoint)} [IsFiniteMeasure τ]
    (hτ : ∀ f : P.SysPoint × P.SysPoint →ᵇ ℂ,
      Tendsto (fun j => ∫ z, f z ∂(d.pairMeasure j p q)) atTop (𝓝 (∫ z, f z ∂τ))) :
    τ.map sel ≤ ρ := by
  have := hρ.1
  rw [← one_smul ℝ≥0∞ ρ]
  refine le_smul_of_forall_lintegral_le ENNReal.one_ne_top fun g => ?_
  set gR : P.SysPoint →ᵇ ℝ := bcfNNRealToReal g with hgR
  rw [one_mul, lintegral_bcf_eq, lintegral_bcf_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show ∫ x, (g x : ℝ) ∂(τ.map sel) = ∫ z, (g (sel z) : ℝ) ∂τ from
    integral_map hsel.measurable.aemeasurable gR.continuous.aestronglyMeasurable]
  let a : ℕ → ℝ := fun j => ((d.N j : ℝ))⁻¹ * ∑ m ∈ d.pairSet j p q, (g (sel (d.pairPoint j p q m)) : ℝ)
  let b : ℕ → ℝ := fun j => ((d.N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), (g (d.point j n) : ℝ)
  have ha : Tendsto a atTop (𝓝 (∫ z, (g (sel z) : ℝ) ∂τ)) := by
    have h1 := hτ (bcfOfReal (gR.compContinuous ⟨sel, hsel⟩))
    have hint : ∫ z, bcfOfReal (gR.compContinuous ⟨sel, hsel⟩) z ∂τ =
        ((∫ z, (g (sel z) : ℝ) ∂τ : ℝ) : ℂ) := integral_ofReal
    rw [hint] at h1
    have h2 := tendsto_re_of_ofReal (a := a) (h1.congr fun j => by
      rw [d.integral_pairMeasure]
      simp only [a, bcfOfReal_apply]
      push_cast
      rfl)
    simpa using h2
  have hb : Tendsto b atTop (𝓝 (∫ x, (g x : ℝ) ∂ρ)) := by
    have h1 := hρ.2 (bcfOfReal gR)
    have hint : ∫ x, bcfOfReal gR x ∂ρ = ((∫ x, (g x : ℝ) ∂ρ : ℝ) : ℂ) := integral_ofReal
    rw [hint] at h1
    have h2 := tendsto_re_of_ofReal (a := b) (h1.congr fun j => by
      simp only [b, bcfOfReal_apply]
      push_cast
      rfl)
    simpa using h2
  refine le_of_tendsto_of_tendsto' ha hb fun j => ?_
  simp only [a, b]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_congr rfl fun m _ => by rw [hselp j m]]
  rw [← Finset.sum_image (f := fun n => (g (d.point j n) : ℝ)) (g := fun m => k * m)
    (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hk h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => NNReal.coe_nonneg _
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  exact hwin j (hselw j m hm)

end

end GelfondSarnak.Morphic
