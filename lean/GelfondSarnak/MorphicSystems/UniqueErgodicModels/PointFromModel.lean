import GelfondSarnak.MorphicSystems.UniqueErgodicModels.EmpiricalLimits
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Isomorphism
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Shadowing
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The implication P1 ⇒ P2

arXiv:1704.03506, Main Theorem, first implication, used for `cor:momo-models`: if one topological
system `(Y, S)` isomorphic to `(Z, κ, R)` has the strong MOMO property relative to a bounded `u`,
then every point `x` of a topological system `(X, T)`, all of whose quasi-generic measures lie in
the convex hull of finitely many measures isomorphic to `(Z, κ, R)`, satisfies
`N⁻¹ ∑_{n < N} f(T^n x) u(n) → 0` for all `f ∈ C(X)` (`propertyP2_of_propertyP1`).

An isomorphism `φ_j : (X, ρ_j) → (Y, ν)` with inverse `ψ_j` turns `f` into `f ∘ ψ_j`, which is
approximated in `L¹(ν)` by a continuous function `g_j` on `Y` with the same bound. By Markov's
inequality, for most points `z` of `(X, ρ_j)` the sequence `f(T^s z)` is shadowed by
`g_j(S^s φ_j(z))` over the first `L` times (`exists_model_function`). The orbit of `x` spends most
of its time in the open neighbourhood of these points on which `f ∘ T^s` varies little for
`s < L`, so it is shadowed by orbit segments of `(Y, S)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal BoundedContinuousFunction

/-- Radial truncation of a continuous function to the disc of radius `A` at most doubles the
distance to every point of that disc. -/
theorem exists_truncation {Y : Type*} [TopologicalSpace Y] {g' : Y → ℂ} (hg' : Continuous g')
    {A : ℝ} (hA : 0 < A) :
    ∃ g : C(Y, ℂ), (∀ y, ‖g y‖ ≤ A) ∧ ∀ y w, ‖w‖ ≤ A → ‖w - g y‖ ≤ 2 * ‖w - g' y‖ := by
  have hpos : ∀ y, 0 < max A ‖g' y‖ := fun y => lt_max_of_lt_left hA
  have hcont : Continuous fun y => ((A / max A ‖g' y‖ : ℝ) : ℂ) * g' y := by
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_) hg'
    exact continuous_const.div (continuous_const.max hg'.norm) fun y => (hpos y).ne'
  refine ⟨⟨_, hcont⟩, fun y => ?_, fun y w hw => ?_⟩
  · show ‖((A / max A ‖g' y‖ : ℝ) : ℂ) * g' y‖ ≤ A
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hA.le (hpos y).le),
      div_mul_eq_mul_div, div_le_iff₀ (hpos y)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hA.le
  · show ‖w - ((A / max A ‖g' y‖ : ℝ) : ℂ) * g' y‖ ≤ 2 * ‖w - g' y‖
    rcases le_total ‖g' y‖ A with h | h
    · rw [max_eq_left h, div_self hA.ne', Complex.ofReal_one, one_mul]
      linarith [norm_nonneg (w - g' y)]
    · have hg0 : 0 < ‖g' y‖ := hA.trans_le h
      rw [max_eq_right h]
      have e : g' y - ((A / ‖g' y‖ : ℝ) : ℂ) * g' y = ((1 - A / ‖g' y‖ : ℝ) : ℂ) * g' y := by
        push_cast
        ring
      have h1 : ‖g' y - ((A / ‖g' y‖ : ℝ) : ℂ) * g' y‖ = ‖g' y‖ - A := by
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (sub_nonneg.mpr ((div_le_one hg0).mpr h)), sub_mul, one_mul,
          div_mul_cancel₀ _ hg0.ne']
      have h2 : ‖g' y‖ - ‖w‖ ≤ ‖w - g' y‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      calc ‖w - ((A / ‖g' y‖ : ℝ) : ℂ) * g' y‖
          = ‖(w - g' y) + (g' y - ((A / ‖g' y‖ : ℝ) : ℂ) * g' y)‖ := by congr 1; ring
        _ ≤ ‖w - g' y‖ + (‖g' y‖ - A) := (norm_add_le _ _).trans (by rw [h1])
        _ ≤ 2 * ‖w - g' y‖ := by linarith

section

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [CompactSpace X] [MetrizableSpace X] [CompactSpace Y] in
/-- Reading a continuous function `f` on `X` through an isomorphism with a system on `Y`: there
is one continuous function `g` on `Y`, bounded as `f` is, such that for every length `L`, outside
a set of measure at most `δ`, the sequence `f(T^s w)`, `s < L`, is approximated in mean by
`g(S^s y)` for some `y ∈ Y`. -/
theorem exists_model_function {T : X → X} {S : Y → Y} (hT : Continuous T)
    {ρ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] (hTρ : MeasurePreserving T ρ ρ)
    (hiso : MeasurablyIsomorphic ρ T ν S) (f : C(X, ℂ)) {A : ℝ} (hA : 0 < A)
    (hf : ∀ x, ‖f x‖ ≤ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(Y, ℂ), (∀ y, ‖g y‖ ≤ A) ∧ ∀ L : ℕ, 1 ≤ L →
      ρ {w | ¬ ∃ y, ∑ s ∈ Finset.range L, ‖f (T^[s] w) - g (S^[s] y)‖ ≤ δ * L} ≤
        ENNReal.ofReal δ := by
  obtain ⟨φ, ψ, hφ, hψ, h1, -, h3⟩ := hiso
  -- approximation of `f ∘ ψ` in `L¹(ν)`
  have hmeas : Measurable fun y => f (ψ y) := f.continuous.measurable.comp hψ.measurable
  have hmem : MemLp (fun y => f (ψ y)) 1 ν :=
    MemLp.of_bound hmeas.aestronglyMeasurable A (Eventually.of_forall fun y => hf _)
  have hδ2 : 0 < δ * δ / 2 := by positivity
  obtain ⟨g', hg', -⟩ := hmem.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ENNReal.ofReal_pos.mpr hδ2).ne'
  obtain ⟨g, hgA, hg⟩ := exists_truncation g'.continuous hA
  refine ⟨g, hgA, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hgmeas : Measurable fun w : X => ‖f w - g (φ w)‖ₑ :=
    (f.continuous.measurable.sub (g.continuous.measurable.comp hφ.measurable)).enorm
  have hν : ∫⁻ y, ‖f (ψ y) - g y‖ₑ ∂ν ≤ ENNReal.ofReal (δ * δ) := by
    rw [eLpNorm_one_eq_lintegral_enorm
      (hmeas.sub g'.continuous.measurable).aestronglyMeasurable] at hg'
    calc ∫⁻ y, ‖f (ψ y) - g y‖ₑ ∂ν
        ≤ ∫⁻ y, 2 * ‖f (ψ y) - g' y‖ₑ ∂ν := by
          refine lintegral_mono fun y => ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hg y _ (hf _))
      _ = 2 * ∫⁻ y, ‖f (ψ y) - g' y‖ₑ ∂ν :=
          lintegral_const_mul _ (hmeas.sub g'.continuous.measurable).enorm
      _ ≤ 2 * ENNReal.ofReal (δ * δ / 2) := by gcongr; exact hg'
      _ = ENNReal.ofReal (δ * δ) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have hρ : ∫⁻ w, ‖f w - g (φ w)‖ₑ ∂ρ ≤ ENNReal.ofReal (δ * δ) := by
    have e : ∫⁻ w, ‖f w - g (φ w)‖ₑ ∂ρ = ∫⁻ w, ‖f (ψ (φ w)) - g (φ w)‖ₑ ∂ρ :=
      lintegral_congr_ae (h1.mono fun w hw => by simp only [hw])
    rw [e, hφ.lintegral_comp (f := fun y => ‖f (ψ y) - g y‖ₑ)
      (hmeas.sub g.continuous.measurable).enorm]
    exact hν
  -- the sum over the orbit
  have hsum : ∫⁻ w, ∑ s ∈ Finset.range L, ‖f (T^[s] w) - g (φ (T^[s] w))‖ₑ ∂ρ ≤
      L * ENNReal.ofReal (δ * δ) := by
    rw [lintegral_finsetSum (f := fun s w => ‖f (T^[s] w) - g (φ (T^[s] w))‖ₑ) _
      fun s _ => hgmeas.comp (hT.iterate s).measurable]
    have : ∀ s ∈ Finset.range L, ∫⁻ w, ‖f (T^[s] w) - g (φ (T^[s] w))‖ₑ ∂ρ ≤
        ENNReal.ofReal (δ * δ) := fun s _ => by
      rw [(hTρ.iterate s).lintegral_comp hgmeas]
      exact hρ
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsummeas : Measurable fun w => ∑ s ∈ Finset.range L, ‖f (T^[s] w) - g (φ (T^[s] w))‖ₑ :=
    Finset.measurable_sum _ fun s _ => hgmeas.comp (hT.iterate s).measurable
  have hδL : 0 < δ * L := by positivity
  have hmarkov := meas_ge_le_lintegral_div (μ := ρ) hsummeas.aemeasurable
    (ENNReal.ofReal_pos.mpr hδL).ne' ENNReal.ofReal_ne_top
  have hratio : (∫⁻ w, ∑ s ∈ Finset.range L, ‖f (T^[s] w) - g (φ (T^[s] w))‖ₑ ∂ρ) /
      ENNReal.ofReal (δ * L) ≤ ENNReal.ofReal δ := by
    refine ENNReal.div_le_of_le_mul (hsum.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L),
      ← ENNReal.ofReal_mul hδ.le]
    congr 1
    ring
  refine le_trans (measure_mono_ae ?_) (hmarkov.trans hratio)
  filter_upwards [ae_iterate_equivariant hTρ h3] with w hw hbad
  by_contra hlt
  refine hbad ⟨φ w, ?_⟩
  have hlt' : ∑ s ∈ Finset.range L, ‖f (T^[s] w) - g (φ (T^[s] w))‖ₑ < ENNReal.ofReal (δ * L) :=
    not_le.mp hlt
  have e : ∑ s ∈ Finset.range L, ‖f (T^[s] w) - g (φ (T^[s] w))‖ₑ =
      ENNReal.ofReal (∑ s ∈ Finset.range L, ‖f (T^[s] w) - g (S^[s] (φ w))‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun s _ => by rw [hw s, ofReal_norm]
  rw [e] at hlt'
  exact ((ENNReal.ofReal_lt_ofReal_iff hδL).mp hlt').le

end

/-- P1 ⇒ P2 (arXiv:1704.03506, Main Theorem) for bounded `u`. -/
theorem propertyP2_of_propertyP1.{v₁, v₂, w} {Z : Type w} [MeasurableSpace Z] {κ : Measure Z}
    {R : Z → Z} {u : ℕ → ℂ} (hu : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) (h : PropertyP1.{v₁} κ R u) :
    PropertyP2.{v₂} κ R u := by
  classical
  obtain ⟨Y, _, _, _, _, _, S, ν, -, hmomo, hν, hSν, hisoY⟩ := h
  obtain ⟨C, hC⟩ := hu
  intro X _ _ _ _ _ T hT x t ρ hρ hhull f
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set A : ℝ := ‖f‖ + 1 with hAdef
  have hA : 0 < A := by positivity
  have hfA : ∀ y, ‖f y‖ ≤ A := fun y => (f.norm_coe_le_norm y).trans (by linarith)
  have hprob : ∀ j, IsProbabilityMeasure (ρ j) := fun j => (hρ j).1
  have hiso : ∀ j, MeasurablyIsomorphic (ρ j) T ν S := fun j =>
    (hρ j).2.2.trans (hisoY.symm hSν)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the accuracy
  set B : ℝ := C * (1 + 10 * A) + 2 with hBdef
  have hB : 0 < B := by positivity
  obtain ⟨η, hη, hη1, hηB⟩ : ∃ η : ℝ, 0 < η ∧ 3 * η < 1 ∧ B * η < ε := by
    refine ⟨min (1 / 4) (ε / (2 * B)), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 4) (ε / (2 * B))]
    · have h1 : B * min (1 / 4) (ε / (2 * B)) ≤ B * (ε / (2 * B)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      have h2 : B * (ε / (2 * B)) = ε / 2 := by field_simp
      linarith
  have hδ : 0 < η / 2 := half_pos hη
  choose g hgA hg using fun j =>
    exists_model_function hT (hρ j).2.1 (hiso j) f hA hfA hδ
  -- the orbit of `x` is shadowed most of the time
  have hsh : ∀ L : ℕ, 1 ≤ L → ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter fun n =>
        ¬ Shadowed S g (fun n => f (T^[n] x)) η L n).card : ℝ) ≤ η * N := by
    intro L hL
    let G : Set X := {z | ∃ (j : Fin t) (y : Y),
      ∑ s ∈ Finset.range L, ‖f (T^[s] z) - g j (S^[s] y)‖ ≤ η / 2 * L}
    let U : Set X := ⋃ z ∈ G, ⋂ s ∈ Finset.range L, {w | ‖f (T^[s] w) - f (T^[s] z)‖ < η / 2}
    have hU : IsOpen U := by
      refine isOpen_biUnion fun z _ => isOpen_biInter_finset fun s _ => ?_
      exact isOpen_lt ((f.continuous.comp (hT.iterate s)).sub continuous_const).norm
        continuous_const
    have hGU : G ⊆ U := by
      intro z hz
      refine Set.mem_biUnion hz (Set.mem_iInter₂.mpr fun s _ => ?_)
      show ‖f (T^[s] z) - f (T^[s] z)‖ < η / 2
      rwa [sub_self, norm_zero]
    have hUρ : ∀ j, ρ j Uᶜ ≤ ENNReal.ofReal (η / 2) := by
      intro j
      refine le_trans (measure_mono fun w hw => ?_) (hg j L hL)
      rintro ⟨y, hy⟩
      exact hw (hGU ⟨j, y, hy⟩)
    have hvis := eventually_card_visits_le T x hU.isClosed_compl (ε := η) fun μ hμ => by
      obtain ⟨c, hc, rfl⟩ := hhull μ hμ
      rw [Measure.finsetSum_apply]
      calc ∑ j, (c j • ρ j) Uᶜ ≤ ∑ j, c j * ENNReal.ofReal (η / 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Measure.smul_apply, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hUρ j) zero_le
        _ = ENNReal.ofReal (η / 2) := by rw [← Finset.sum_mul, hc, one_mul]
        _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)
    filter_upwards [hvis] with N hN
    refine le_trans ?_ hN
    refine Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_)
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun hmem => hn.2 ?_⟩
    obtain ⟨z, hz, hzn⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨j, y, hy⟩ := hz
    refine ⟨j, y, ?_⟩
    have h1 : ∀ s ∈ Finset.range L, ‖f (T^[n + s] x) - g j (S^[s] y)‖ ≤
        η / 2 + ‖f (T^[s] z) - g j (S^[s] y)‖ := by
      intro s hs
      have h2 : ‖f (T^[s] (T^[n] x)) - f (T^[s] z)‖ < η / 2 := Set.mem_iInter₂.mp hzn s hs
      rw [add_comm n s, Function.iterate_add_apply]
      calc _ = ‖(f (T^[s] (T^[n] x)) - f (T^[s] z)) + (f (T^[s] z) - g j (S^[s] y))‖ := by
            congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2.le le_rfl)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hfin := eventually_norm_sum_le_of_shadowed hmomo hC0 hA.le hC (fun n => hfA _) hgA hη hη1 hsh
  filter_upwards [hfin, eventually_gt_atTop 0] with N hN hNpos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div,
    div_lt_iff₀ hN0]
  exact hN.trans_lt (mul_lt_mul_of_pos_right hηB hN0)

end GelfondSarnak.UniqueErgodicModels
