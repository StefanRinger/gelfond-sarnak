import GelfondSarnak.Morphic.GeometricPair

/-!
# The case `ρ ≥ 1`: the pointwise form of the geometric pair bound

Paper, subsection d:returns, proof of (d:geometric-pair-bound): "Under `τ`, the
ergodic theorem makes `a_n = F(T^{Dpn}x) conj G(T^{Dqn}y)` have a limiting mean `Z(x,y)`. If a
positive-measure set violates the bound in (d:geometric-pair-bound) pointwise for `|Z|`, …":
the bound is proved pointwise for the means and then integrated.

The pointwise bound is `limsup_N |N⁻¹ ∑_{n<N} a_n| ≤ C ‖F_s‖₂ ‖G‖₂` for `τ`-almost every pair.
Cylinder functions are continuous (locally constant on `X_w`), the pairing equals the integral of
every orbit average, and dominated convergence applies to the excess over the bound. The final
statement is `geometricPairBound_of_decorated` in `GeometricLift.lean`.
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate Polynomial Topology
open scoped ENNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {P : MorphicPresentation}

/-- Cylinder functions are locally constant, hence continuous, on the orbit closure. -/
theorem IsCylFun.continuous {F : P.OrbitClosure → ℂ} (hF : P.IsCylFun F) : Continuous F := by
  obtain ⟨k, hk⟩ := hF
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hcoord : ∀ i, ∀ᶠ y in 𝓝 x, y.1 i = x.1 i := by
    intro i
    have hfin : IsClosed (((P.outputAlphabet : Set ℂ)) \ {x.1 i}) :=
      ((P.outputAlphabet.finite_toSet).sdiff).isClosed
    have hopen : IsOpen ((((P.outputAlphabet : Set ℂ)) \ {x.1 i})ᶜ) := hfin.isOpen_compl
    have hxmem : x.1 i ∈ (((P.outputAlphabet : Set ℂ)) \ {x.1 i})ᶜ := by simp
    have hc : Continuous fun y : P.OrbitClosure => y.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hxmem)] with y hy
    have hyA : y.1 i ∈ P.outputAlphabet := P.mem_outputAlphabet_of_mem_orbitClosure y.2 i
    by_contra hne
    exact hy ⟨hyA, hne⟩
  have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range k, y.1 i = x.1 i :=
    (Finset.range k).eventually_all.mpr fun i _ => hcoord i
  have hconst : F =ᶠ[𝓝 x] fun _ => F x := by
    filter_upwards [hall] with y hy
    exact hk y x fun i hi => hy i (Finset.mem_range.mpr hi)
  exact (continuousAt_const.congr hconst.symm)

end MorphicPresentation

/-- Integrating a pointwise bound on orbit averages under an invariant probability. -/
theorem pair_bound_of_ae_avg {P : MorphicPresentation} {a b : ℕ}
    (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ]
    (hτ : MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ)
    (F G : C(P.OrbitClosure, ℂ)) (B : ℝ)
    (h : ∀ᵐ z ∂τ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          F (P.orbitShift^[a * n] z.1) * conj (G (P.orbitShift^[b * n] z.2))‖ ≤ B + ε) :
    ‖∫ z, F z.1 * conj (G z.2) ∂τ‖ ≤ B := by
  set f : P.OrbitClosure × P.OrbitClosure → ℂ := fun z => F z.1 * conj (G z.2) with hfdef
  have hfc : Continuous f :=
    (F.continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp (G.continuous.comp continuous_snd))
  set S := Prod.map (P.orbitShift^[a]) (P.orbitShift^[b]) with hSdef
  have hScont : Continuous S :=
    (P.continuous_orbitShift.iterate a).prodMap (P.continuous_orbitShift.iterate b)
  have hinv : ∀ n, ∫ z, f (S^[n] z) ∂τ = ∫ z, f z ∂τ := by
    intro n
    have hmp := hτ.iterate n
    rw [← integral_map hmp.measurable.aemeasurable
      (hfc.aestronglyMeasurable), hmp.map_eq]
  have hiter : ∀ n z, S^[n] z = (P.orbitShift^[a * n] z.1, P.orbitShift^[b * n] z.2) := by
    intro n z
    rw [hSdef, Prod.map_iterate, Function.iterate_mul, Function.iterate_mul]
    rfl
  set avg : ℕ → P.OrbitClosure × P.OrbitClosure → ℂ :=
    fun N z => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (S^[n] z) with havgdef
  have havgc : ∀ N, Continuous (avg N) := fun N =>
    continuous_const.mul (continuous_finsetSum _ fun n _ => hfc.comp (hScont.iterate n))
  have havg : ∀ N, 1 ≤ N → ∫ z, f z ∂τ = ∫ z, avg N z ∂τ := by
    intro N hN1
    have hNpos : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hint : ∀ n, Integrable (fun z => f (S^[n] z)) τ := fun n =>
      integrable_of_continuous_compact τ (hfc.comp (hScont.iterate n))
    rw [havgdef]
    simp only
    rw [integral_const_mul, integral_finsetSum _ (fun n _ => hint n)]
    simp only [hinv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  -- a uniform bound for the averages
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_univ.image hfc.norm).bddAbove
    exact ⟨max M 0, le_max_right _ _,
      fun z => (hM ⟨z, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)⟩
  have havgM : ∀ N z, ‖avg N z‖ ≤ M := by
    intro N z
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [havgdef, hM0]
    · rw [havgdef]
      simp only
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hs : ‖∑ n ∈ Finset.range N, f (S^[n] z)‖ ≤ N * M := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ Finset.range N, ‖f (S^[n] z)‖ ≤ ∑ _n ∈ Finset.range N, M :=
              Finset.sum_le_sum fun n _ => hM _
          _ = N * M := by simp
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, f (S^[n] z)‖ ≤ (N : ℝ)⁻¹ * (N * M) :=
            mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hNr.le)
        _ = M := by field_simp
  have h' : ∀ᵐ z ∂τ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ‖avg N z‖ ≤ B + ε := by
    filter_upwards [h] with z hz ε hε
    filter_upwards [hz ε hε] with N hN
    simp only [havgdef, hfdef, hiter]
    exact hN
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set g : ℕ → P.OrbitClosure × P.OrbitClosure → ℝ := fun N z => max (‖avg N z‖ - (B + ε)) 0
    with hgdef
  have hgc : ∀ N, Continuous (g N) := fun N =>
    ((havgc N).norm.sub continuous_const).max continuous_const
  have hglim : Tendsto (fun N => ∫ z, g N z ∂τ) atTop (𝓝 (∫ _z, (0 : ℝ) ∂τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M + |B + ε|)
      (fun N => (hgc N).aestronglyMeasurable) (integrable_const _) (fun N => ?_) ?_
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      have := havgM N z
      have := neg_abs_le (B + ε)
      linarith
    · filter_upwards [h'] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz ε hε] with N hN
      simp only [hgdef]
      exact (max_eq_right (by linarith)).symm
  rw [integral_zero] at hglim
  have hbound : ∀ N, 1 ≤ N → ‖∫ z, f z ∂τ‖ ≤ B + ε + ∫ z, g N z ∂τ := by
    intro N hN
    rw [havg N hN]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint1 : Integrable (fun z => ‖avg N z‖) τ :=
      integrable_of_continuous_compact τ (havgc N) |>.norm
    have hint2 : Integrable (g N) τ := by
      have := integrable_of_continuous_compact τ
        (show Continuous fun z => ((g N z : ℝ) : ℂ) from Complex.continuous_ofReal.comp (hgc N))
      exact this.re
    calc ∫ z, ‖avg N z‖ ∂τ ≤ ∫ z, (B + ε + g N z) ∂τ := by
          refine integral_mono hint1 ((integrable_const _).add hint2) fun z => ?_
          simp only [hgdef]
          have := le_max_left (‖avg N z‖ - (B + ε)) 0
          linarith
      _ = B + ε + ∫ z, g N z ∂τ := by
          rw [integral_add (integrable_const _) hint2]
          simp
  have hlim2 : Tendsto (fun N => B + ε + ∫ z, g N z ∂τ) atTop (𝓝 (B + ε + 0)) :=
    tendsto_const_nhds.add hglim
  rw [add_zero] at hlim2
  exact ge_of_tendsto hlim2 (eventually_atTop.mpr ⟨1, fun N hN => hbound N hN⟩)

end

end GelfondSarnak.Morphic
