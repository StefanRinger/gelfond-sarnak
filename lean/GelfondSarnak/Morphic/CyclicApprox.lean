import GelfondSarnak.Morphic.CyclicTuples
import GelfondSarnak.Morphic.Extraction

/-!
# Progression averages are close to cyclic tuples (proof of `d:progression-projection`)

Paper, Appendix E, proof of `d:integral-pair`, equation `d:progression-projection`:
"Indeed pass to limits of interval proportions; negligible intervals cost zero. On each other
interval the class limits `ξ_r` are `T^{aB₂}`-invariant. Their equal mixture `ξ` is
`T^a`-invariant."

Formalization: the empirical probabilities of the `B` residue classes of a progression
`T^{a(Bm + r)} z`, `m < M`, satisfy `T^a_* e_r ≈ e_{r+1}` up to `O(1/M)` (`approx_shift`).
By compactness of the space of probabilities on a compact metrizable space (Prokhorov), every
sequence of such tuples with `M → ∞` has a subsequence converging to a cyclic tuple
(`T^a_* ξ_r = ξ_{r+1}`, `ξ_{r+B} = ξ_r`). By contradiction this gives a uniform statement
(`exists_cyclic_approx`): for `M` large, every progression average of a fixed continuous `F`
is within `δ` of the integrals of some cyclic tuple.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GelfondSarnak.Morphic

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The empirical probability of the progression `T^{a(Bm + r)} z`, `m < M`. -/
def progEmp (T : X → X) (a B r M : ℕ) (z : X) : Measure X :=
  (M : ℝ≥0∞)⁻¹ • ∑ m ∈ Finset.range M, Measure.dirac (T^[a * (B * m + r)] z)

theorem progEmp_univ (T : X → X) (a B r M : ℕ) (z : X) (hM : 1 ≤ M) :
    progEmp T a B r M z Set.univ = 1 := by
  simp only [progEmp, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : M ≠ 0)) (ENNReal.natCast_ne_top _)

theorem integral_progEmp_real (T : X → X) (a B r M : ℕ) (z : X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(progEmp T a B r M z) =
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, f (T^[a * (B * m + r)] z) := by
  rw [progEmp, integral_smul_measure, integral_finsetSum_measure (fun m _ => f.integrable _)]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

theorem integral_progEmp_complex (T : X → X) (a B r M : ℕ) (z : X) (f : X →ᵇ ℂ) :
    ∫ x, f x ∂(progEmp T a B r M z) =
      (M : ℂ)⁻¹ * ∑ m ∈ Finset.range M, f (T^[a * (B * m + r)] z) := by
  rw [progEmp, integral_smul_measure, integral_finsetSum_measure (fun m _ => f.integrable _)]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

theorem mod_succ_cases (r B : ℕ) (hB : 1 ≤ B) :
    (r % B + 1 < B ∧ (r + 1) % B = r % B + 1) ∨ (r % B + 1 = B ∧ (r + 1) % B = 0) := by
  have hlt : r % B < B := Nat.mod_lt _ (by omega)
  have hr : r + 1 = (r % B + 1) + B * (r / B) := by
    have := Nat.mod_add_div r B
    omega
  rcases Nat.lt_or_ge (r % B + 1) B with h | h
  · left
    refine ⟨h, ?_⟩
    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · right
    have h' : r % B + 1 = B := by omega
    refine ⟨h', ?_⟩
    rw [hr, Nat.add_mul_mod_self_left, h', Nat.mod_self]

/-- The shift of the `r`-th class is the `(r+1)`-th class up to `2‖f‖/M`. -/
theorem approx_shift (T : X → X) (hT : Continuous T) (a B : ℕ) (hB : 1 ≤ B) (r M : ℕ)
    (hM : 1 ≤ M) (z : X) (f : X →ᵇ ℝ) :
    |∫ x, (f.compContinuous ⟨T^[a], hT.iterate a⟩) x ∂(progEmp T a B (r % B) M z) -
        ∫ x, f x ∂(progEmp T a B ((r + 1) % B) M z)| ≤ 2 * ‖f‖ / M := by
  rw [integral_progEmp_real, integral_progEmp_real]
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hit : ∀ m s, T^[a] (T^[a * (B * m + s)] z) = T^[a * (B * m + (s + 1))] z := by
    intro m s
    rw [← Function.iterate_add_apply]
    congr 1
    ring
  rcases mod_succ_cases r B hB with ⟨_, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    simp_rw [hit]
    simp only [sub_self, abs_zero]
    positivity
  · rw [h2]
    simp_rw [hit, h1]
    have e : ∀ m, B * m + B = B * (m + 1) + 0 := fun m => by ring
    simp_rw [e]
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun m => f (T^[a * (B * m + 0)] z)) M]
    rw [abs_mul, abs_inv, abs_of_pos hMpos, inv_mul_eq_div]
    gcongr
    calc |f (T^[a * (B * M + 0)] z) - f (T^[a * (B * 0 + 0)] z)|
        ≤ |f (T^[a * (B * M + 0)] z)| + |f (T^[a * (B * 0 + 0)] z)| := abs_sub _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
      _ = 2 * ‖f‖ := by ring

/-- Paper, proof of d:progression-projection: uniformly in the starting point, the class
averages of a long progression of `T^a`-steps are within `δ` of the integrals of a cyclic
tuple of probabilities. -/
theorem exists_cyclic_approx (T : X → X) (hT : Continuous T) (a B : ℕ) (hB : 1 ≤ B)
    (F : X →ᵇ ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ z : X, ∃ ξ : ℕ → Measure X,
      (∀ r, IsProbabilityMeasure (ξ r)) ∧ (∀ r, (ξ r).map (T^[a]) = ξ (r + 1)) ∧
      (∀ r, ξ (r + B) = ξ r) ∧
      ∀ r < B, ‖(M : ℂ)⁻¹ * ∑ m ∈ Finset.range M, F (T^[a * (B * m + r)] z) -
        ∫ x, F x ∂(ξ r)‖ ≤ δ := by
  by_contra hcon
  push Not at hcon
  choose M hM z hz using hcon
  have hM1 : ∀ j, 1 ≤ M (j + 1) := fun j => le_trans (by omega) (hM (j + 1))
  set e : ℕ → Fin B → ProbabilityMeasure X := fun j r =>
    ⟨progEmp T a B r (M (j + 1)) (z (j + 1)), ⟨progEmp_univ T a B r _ _ (hM1 j)⟩⟩ with he
  obtain ⟨L, -, φ, hφ, hlim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Fin B → ProbabilityMeasure X))).tendsto_subseq
      (x := e) (fun j => Set.mem_univ _)
  have hcoord : ∀ r : Fin B, Tendsto (fun j => e (φ j) r) atTop (𝓝 (L r)) := fun r =>
    ((continuous_apply r).tendsto L).comp hlim
  have hint : ∀ (r : Fin B) (f : X →ᵇ ℝ), Tendsto
      (fun j => ∫ x, f x ∂(progEmp T a B r (M (φ j + 1)) (z (φ j + 1)))) atTop
      (𝓝 (∫ x, f x ∂(L r : Measure X))) := fun r f =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hcoord r)) f
  have hintC : ∀ (r : Fin B) (f : X →ᵇ ℂ), Tendsto
      (fun j => ∫ x, f x ∂(progEmp T a B r (M (φ j + 1)) (z (φ j + 1)))) atTop
      (𝓝 (∫ x, f x ∂(L r : Measure X))) := fun r f =>
    ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (hcoord r)) f
  -- the cyclic tuple
  set ξ : ℕ → Measure X := fun r => (L ⟨r % B, Nat.mod_lt _ (by omega)⟩ : Measure X) with hξ
  have hprob : ∀ r, IsProbabilityMeasure (ξ r) := fun r => inferInstance
  have hper : ∀ r, ξ (r + B) = ξ r := by
    intro r
    simp only [hξ, Nat.add_mod_right]
  -- the lengths tend to infinity
  have hMt : Tendsto (fun j => (M (φ j + 1) : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun j => (hφ.id_le j).trans (Nat.le_succ _ |>.trans (hM _))) tendsto_id
  have hcyc : ∀ r, (ξ r).map (T^[a]) = ξ (r + 1) := by
    intro r
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (hT.iterate a).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    set g : X →ᵇ ℝ := f.compContinuous ⟨T^[a], hT.iterate a⟩ with hg
    have h1 := hint ⟨r % B, Nat.mod_lt _ (by omega)⟩ g
    have h2 := hint ⟨(r + 1) % B, Nat.mod_lt _ (by omega)⟩ f
    have hd : Tendsto (fun j =>
        ∫ x, g x ∂(progEmp T a B (r % B) (M (φ j + 1)) (z (φ j + 1))) -
          ∫ x, f x ∂(progEmp T a B ((r + 1) % B) (M (φ j + 1)) (z (φ j + 1)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).comp hMt)
      rw [Real.norm_eq_abs]
      exact approx_shift T hT a B hB r _ (hM1 _) _ f
    have h3 := h2.add hd
    simp only [add_zero, add_sub_cancel] at h3
    have := tendsto_nhds_unique h1 h3
    simpa [hξ, hg] using this
  -- contradiction with the choice
  have hall : ∀ᶠ j in atTop, ∀ r ∈ Finset.range B,
      ‖(M (φ j + 1) : ℂ)⁻¹ * ∑ m ∈ Finset.range (M (φ j + 1)),
          F (T^[a * (B * m + r)] (z (φ j + 1))) - ∫ x, F x ∂(ξ r)‖ < δ := by
    refine (Filter.eventually_all_finset _).mpr fun r hr => ?_
    have hrB : r < B := Finset.mem_range.mp hr
    have h := hintC ⟨r, hrB⟩ F
    have hξr : ξ r = (L ⟨r, hrB⟩ : Measure X) := by
      simp only [hξ, Nat.mod_eq_of_lt hrB]
    rw [hξr]
    have h' := (tendsto_iff_norm_sub_tendsto_zero.mp h).eventually (gt_mem_nhds hδ)
    filter_upwards [h'] with j hj
    rwa [integral_progEmp_complex] at hj
  obtain ⟨j, hj⟩ := hall.exists
  obtain ⟨r, hr, hlt⟩ := hz (φ j + 1) ξ hprob hcyc hper
  exact absurd (hj r (Finset.mem_range.mpr hr)) (not_lt.mpr hlt.le)

end

end GelfondSarnak.Morphic
