import GelfondSarnak.Morphic.ProjectedMultiplicativity
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# The rational projection does not increase sup bounds

Paper, proof of Proposition d:projected-flatness: (d:graph-input) is applied "for bounded
`|F|, |G| ≤ 2`" with `F = conj(A°)`, `G = A°`, and later "`σ_V` of mass at most four" for
`V = w_u A°`. Both use `|A°| ≤ 2` for `A° = A − 𝓡A`, `|A| ≤ 1`, that is, the projection `𝓡`
onto the closed span of the eigenvectors with root-of-unity eigenvalues does not increase
`L^∞` bounds. The paper uses this without comment; here it is proved:

* the closed span of the rational eigenvectors is the closure of the increasing union of the
  fixed spaces of `U^{m!}` (`closure_iSup_factFix`), so `𝓡 x = lim_m P_{Fix(U^{m!})} x`
  (`tendsto_factFix_starProjection`);
* by von Neumann's mean ergodic theorem (Mathlib), `P_{Fix(V)} x` is the limit of the Birkhoff
  averages of `V = U^{m!}`, which for the Koopman operator are averages of `x ∘ S^{m! i}`;
* the set of `L²` elements with `|g| ≤ C` almost everywhere is closed (a.e. convergent
  subsequences) and contains these averages.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `U^{m!}` as a continuous linear map. -/
def factPow (U : H →ₗᵢ[ℂ] H) (m : ℕ) : H →L[ℂ] H := (U ^ m.factorial).toContinuousLinearMap

theorem factPow_apply (U : H →ₗᵢ[ℂ] H) (m : ℕ) (x : H) :
    factPow U m x = (⇑U)^[m.factorial] x := by
  show (U ^ m.factorial) x = _
  rw [LinearIsometry.coe_pow]

/-- The fixed vectors of `U^{m!}`. -/
def factFix (U : H →ₗᵢ[ℂ] H) (m : ℕ) : Submodule ℂ H :=
  (factPow U m).eqLocus (1 : H →L[ℂ] H)

theorem mem_factFix {U : H →ₗᵢ[ℂ] H} {m : ℕ} {x : H} :
    x ∈ factFix U m ↔ (⇑U)^[m.factorial] x = x := by
  rw [factFix, LinearMap.mem_eqLocus]
  simp only [ContinuousLinearMap.coe_coe, factPow_apply, ContinuousLinearMap.one_apply]

instance factFix_completeSpace (U : H →ₗᵢ[ℂ] H) (m : ℕ) : CompleteSpace (factFix U m) :=
  (ContinuousLinearMap.isClosed_eqLocus _ _).completeSpace_coe

theorem factFix_mono (U : H →ₗᵢ[ℂ] H) : Monotone (factFix U) := by
  intro m m' hmm' x hx
  rw [mem_factFix] at hx ⊢
  obtain ⟨r, hr⟩ := Nat.factorial_dvd_factorial hmm'
  rw [hr, Function.iterate_mul]
  exact Function.iterate_fixed hx r

/-- The closed span of the rational eigenvectors is the closure of `⋃_m Fix(U^{m!})`. -/
theorem closure_iSup_factFix (U : H →ₗᵢ[ℂ] H) :
    (⨆ m, factFix U m).topologicalClosure = rationalEigenspan U := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun m => ?_)
      (Submodule.isClosed_topologicalClosure _)
    intro x hx
    exact Submodule.le_topologicalClosure _ (mem_span_rationalEigenvectors_of_iterate U
      (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)) (mem_factFix.mp hx))
  · refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun v hv => ?_)
    obtain ⟨α, ⟨q, rfl⟩, hUv⟩ := hv
    have hfix : (⇑U)^[q.den] v = v := by
      rw [iterate_eigen U hUv, fourier_rat_pow_den, one_smul]
    refine Submodule.mem_iSup_of_mem q.den (mem_factFix.mpr ?_)
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero q.den_nz) (le_refl q.den)
    rw [hr, Function.iterate_mul]
    exact Function.iterate_fixed hfix r

theorem starProjection_eq_of_eq {K K' : Submodule ℂ H} (h : K = K') [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] (x : H) : K.starProjection x = K'.starProjection x := by
  subst h; rfl

/-- `𝓡 x = lim_m P_{Fix(U^{m!})} x`. -/
theorem tendsto_factFix_starProjection (U : H →ₗᵢ[ℂ] H) (x : H) :
    Tendsto (fun m => (factFix U m).starProjection x) atTop (𝓝 (rationalProjection U x)) := by
  haveI : CompleteSpace (⨆ m, factFix U m).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have h := Submodule.starProjection_tendsto_closure_iSup (factFix U) (factFix_mono U) x
  rw [starProjection_eq_of_eq (closure_iSup_factFix U)] at h
  exact h

/-- `P_{Fix(U^{m!})} x` is the limit of the Birkhoff averages of `U^{m!}` (von Neumann). -/
theorem tendsto_birkhoffAverage_factFix (U : H →ₗᵢ[ℂ] H) (m : ℕ) (x : H) :
    Tendsto (fun n => birkhoffAverage ℂ (factPow U m) id n x) atTop
      (𝓝 ((factFix U m).starProjection x)) := by
  have h := (factPow U m).tendsto_birkhoffAverage_orthogonalProjection
    (LinearIsometry.norm_toContinuousLinearMap_le _) x
  rw [Submodule.starProjection_apply]
  exact h

end Abstract

section Bounded

variable {Z : Type} [MeasurableSpace Z] {ξ : Measure Z}

/-- The `L²` elements bounded by `C` almost everywhere. -/
def aeBounded (ξ : Measure Z) (C : ℝ) : Set (Lp ℂ 2 ξ) := {g | ∀ᵐ z ∂ξ, ‖g z‖ ≤ C}

theorem isClosed_aeBounded (C : ℝ) : IsClosed (aeBounded ξ C) := by
  refine isSeqClosed_iff_isClosed.mp fun x p hx hp => ?_
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  have hall : ∀ᵐ z ∂ξ, ∀ i, ‖x (ns i) z‖ ≤ C := ae_all_iff.mpr fun i => hx (ns i)
  show ∀ᵐ z ∂ξ, ‖p z‖ ≤ C
  filter_upwards [hns, hall] with z h1 h2
  exact le_of_tendsto' h1.norm h2

theorem ae_norm_sum_le {ι : Type*} (s : Finset ι) (y : ι → Lp ℂ 2 ξ) {C : ℝ}
    (hy : ∀ i ∈ s, ∀ᵐ z ∂ξ, ‖y i z‖ ≤ C) :
    ∀ᵐ z ∂ξ, ‖(∑ i ∈ s, y i) z‖ ≤ s.card * C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 ξ] with z hz
    rw [Finset.sum_empty, hz]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (y a) (∑ i ∈ s, y i), hy a (Finset.mem_insert_self a s),
      ih fun i hi => hy i (Finset.mem_insert_of_mem hi)] with z h1 h2 h3
    rw [h1, Pi.add_apply, Finset.card_insert_of_notMem ha]
    calc ‖(y a) z + (∑ i ∈ s, y i) z‖ ≤ ‖(y a) z‖ + ‖(∑ i ∈ s, y i) z‖ := norm_add_le _ _
      _ ≤ C + s.card * C := add_le_add h2 h3
      _ = ((s.card + 1 : ℕ) : ℝ) * C := by push_cast; ring

theorem koopman_iterate_mem_aeBounded {S : Z → Z} (hS : MeasurePreserving S ξ ξ) {C : ℝ}
    {g : Lp ℂ 2 ξ} (hg : g ∈ aeBounded ξ C) (n : ℕ) :
    (⇑(koopman hS))^[n] g ∈ aeBounded ξ C := by
  have hg' : ∀ᵐ z ∂ξ, ‖g z‖ ≤ C := hg
  have h1 := koopman_iterate_ae_Lp hS g n
  have h2 := (hS.iterate n).quasiMeasurePreserving.ae hg'
  show ∀ᵐ z ∂ξ, ‖((⇑(koopman hS))^[n] g) z‖ ≤ C
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1]
  exact hz2

theorem birkhoffAverage_mem_aeBounded {S : Z → Z} (hS : MeasurePreserving S ξ ξ) (m : ℕ)
    {C : ℝ} (hC : 0 ≤ C) {g : Lp ℂ 2 ξ} (hg : g ∈ aeBounded ξ C) (n : ℕ) :
    birkhoffAverage ℂ (factPow (koopman hS) m) id n g ∈ aeBounded ξ C := by
  have hit : ∀ i, (⇑(factPow (koopman hS) m))^[i] g ∈ aeBounded ξ C := by
    intro i
    have e : (⇑(factPow (koopman hS) m))^[i] g = (⇑(koopman hS))^[m.factorial * i] g := by
      rw [Function.iterate_mul]
      congr 1
      funext x
      exact factPow_apply _ _ x
    rw [e]
    exact koopman_iterate_mem_aeBounded hS hg _
  have hsum := ae_norm_sum_le (Finset.range n)
    (fun i => (⇑(factPow (koopman hS) m))^[i] g) (fun i _ => hit i)
  show ∀ᵐ z ∂ξ, ‖(birkhoffAverage ℂ (factPow (koopman hS) m) id n g) z‖ ≤ C
  simp only [birkhoffAverage, birkhoffSum, id]
  filter_upwards [Lp.coeFn_smul ((n : ℂ)⁻¹)
    (∑ i ∈ Finset.range n, (⇑(factPow (koopman hS) m))^[i] g), hsum] with z h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
    Finset.card_range] at *
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hC]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn']
    exact h2

/-- The rational projection preserves almost sure bounds. -/
theorem rationalProjection_mem_aeBounded {S : Z → Z} (hS : MeasurePreserving S ξ ξ) {C : ℝ}
    (hC : 0 ≤ C) {g : Lp ℂ 2 ξ} (hg : ∀ᵐ z ∂ξ, ‖g z‖ ≤ C) :
    ∀ᵐ z ∂ξ, ‖rationalProjection (koopman hS) g z‖ ≤ C := by
  have hcl := isClosed_aeBounded (ξ := ξ) C
  have hm : ∀ m, (factFix (koopman hS) m).starProjection g ∈ aeBounded ξ C := fun m =>
    hcl.mem_of_tendsto (tendsto_birkhoffAverage_factFix _ m g)
      (Eventually.of_forall fun n => birkhoffAverage_mem_aeBounded hS m hC hg n)
  exact hcl.mem_of_tendsto (tendsto_factFix_starProjection _ g) (Eventually.of_forall hm)

end Bounded

/-- `|A°| ≤ 2` almost surely for `A° = A − 𝓡A` on a shift-invariant model. -/
theorem ae_norm_projCoord_le {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ)
    (hA : MemLp modelA 2 ξ) :
    ∀ᵐ ω ∂ξ, ‖(hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA)) ω‖ ≤ 2 := by
  have h1 : ∀ᵐ ω ∂ξ, ‖(hA.toLp modelA) ω‖ ≤ 1 := by
    filter_upwards [hA.coeFn_toLp] with ω hω
    rw [hω]
    exact norm_ballPart_le _
  have h2 := rationalProjection_mem_aeBounded hS zero_le_one h1
  filter_upwards [Lp.coeFn_sub (hA.toLp modelA) (rationalProjection (koopman hS)
    (hA.toLp modelA)), h1, h2] with ω e a b
  rw [e, Pi.sub_apply]
  calc _ ≤ ‖(hA.toLp modelA) ω‖ + ‖rationalProjection (koopman hS) (hA.toLp modelA) ω‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add a b
    _ = 2 := by norm_num

end

end GelfondSarnak.Morphic
