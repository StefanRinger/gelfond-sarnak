import GelfondSarnak.PisotNumeration.CTermRay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Weyl equidistribution of linear flows on the torus

Paper, Lemma `c:ray-tori`, eq. `c:class-torus-law`: "on the input class `v ≡ r (mod M)`
the point `x_v` is `ar/M + Uα(r/M + m)` modulo `𝓛`; since `1, β, …, β^{d−1}` are linearly
independent over `ℚ`, the sequence `α(r/M + m)` is equidistributed on `𝕋^{d−1}` (Weyl)".

The Weyl criterion is proved for continuous `ℤ^ι`-periodic functions on `ℝ^ι`: such a function
descends to `C(𝕋^ι, ℂ)`, where the trigonometric monomials span a dense subspace
(`UnitAddTorus.span_mFourier_closure_eq_top`); for a monomial the flow average is a geometric
sum and its cube integral is `δ_{n,0}`. Averages are compared with the integral over the cube
`[0,1)^ι` (Lebesgue measure), the Haar measure in the coordinates `t`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Filter MeasureTheory

open scoped Topology

variable {ι : Type} [Fintype ι]

/-- The projection `ℝ^ι → 𝕋^ι`. -/
def ctermProj (t : ι → ℝ) : UnitAddTorus ι := fun i => (t i : UnitAddCircle)

omit [Fintype ι] in
theorem cterm_proj_isOpenQuotientMap : IsOpenQuotientMap (ctermProj (ι := ι)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem cterm_mFourier_proj (n : ι → ℤ) (t : ι → ℝ) :
    UnitAddTorus.mFourier n (ctermProj t) = ePhase (∑ i, (n i : ℝ) * t i) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ctermProj, ePhase_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  unfold ePhase
  congr 1
  push_cast
  ring

omit [Fintype ι] in
/-- Points with the same projection differ by an integer vector. -/
theorem cterm_proj_eq {t t' : ι → ℝ} (h : ctermProj t = ctermProj t') :
    ∃ z : ι → ℤ, t' = t + fun i => (z i : ℝ) := by
  have hi : ∀ i, ∃ k : ℤ, t' i = t i + k := by
    intro i
    have := congrFun h i
    simp only [ctermProj] at this
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 this)
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hk
    linarith
  choose z hz using hi
  exact ⟨z, funext fun i => hz i⟩

omit [Fintype ι] in
/-- A continuous `ℤ^ι`-periodic function descends to the torus. -/
theorem cterm_descend (g : (ι → ℝ) → ℂ) (hg : Continuous g)
    (hper : ∀ (t : ι → ℝ) (z : ι → ℤ), g (t + fun i => (z i : ℝ)) = g t) :
    ∃ G : C(UnitAddTorus ι, ℂ), ∀ t, G (ctermProj t) = g t := by
  have hsurj := (cterm_proj_isOpenQuotientMap (ι := ι)).surjective
  set G0 : UnitAddTorus ι → ℂ := fun x => g (Function.surjInv hsurj x) with hG0
  have hG0t : ∀ t, G0 (ctermProj t) = g t := by
    intro t
    obtain ⟨z, hz⟩ := cterm_proj_eq (Function.surjInv_eq hsurj (ctermProj t)).symm
    simp only [hG0]
    rw [hz, hper]
  have hcomp : G0 ∘ ctermProj = g := funext hG0t
  have hcont : Continuous G0 :=
    (cterm_proj_isOpenQuotientMap (ι := ι)).continuous_comp_iff.1 (hcomp ▸ hg)
  exact ⟨⟨G0, hcont⟩, hG0t⟩

/-- Continuous functions are integrable on the cube. -/
theorem cterm_integrableOn_cube {f : (ι → ℝ) → ℂ} (hf : Continuous f) :
    IntegrableOn f (cTermCube ι) := by
  refine (hf.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set ?_
  intro t ht
  simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies] at ht ⊢
  exact fun i => Set.Ico_subset_Icc_self (ht i)

theorem cterm_volume_cube : (volume (cTermCube ι)) = 1 := by
  have := (Real.volume_pi_Ico (ι := ι) (a := fun _ => (0 : ℝ)) (b := fun _ => 1))
  simp only [sub_zero, ENNReal.ofReal_one, Finset.prod_const_one] at this
  exact this

theorem cterm_volume_cube_real : volume.real (cTermCube ι) = 1 := by
  rw [measureReal_def, cterm_volume_cube]; rfl

/-- `∫_0^1 e(kx) dx = δ_{k,0}`. -/
theorem cterm_Ico_char (k : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, ePhase ((k : ℝ) * x) = if k = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp [ePhase_zero]
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have e : ∀ x : ℝ, ePhase ((k : ℝ) * x) = Complex.exp ((2 * Real.pi * Complex.I * k) * x) := by
      intro x; unfold ePhase; push_cast; ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * k) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
    rw [h1]; simp

/-- `∫_{[0,1)^ι} e(n·t) dt = δ_{n,0}`. -/
theorem cterm_cube_char (n : ι → ℤ) :
    ∫ t in cTermCube ι, ePhase (∑ i, (n i : ℝ) * t i) = if n = 0 then 1 else 0 := by
  classical
  simp_rw [ePhase_sum]
  rw [cTermCube, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun i x => ePhase ((n i : ℝ) * x))]
  simp_rw [cterm_Ico_char]
  split_ifs with hn
  · subst hn; simp
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h; push Not at h; exact hn (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Flow averages of a trigonometric monomial. -/
theorem cterm_char_avg (α θ0 : ι → ℝ)
    (hα : ∀ n : ι → ℤ, n ≠ 0 → ePhase (∑ i, (n i : ℝ) * α i) ≠ 1) (n : ι → ℤ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
        ∑ m ∈ range N, ePhase (∑ i, (n i : ℝ) * (θ0 i + m * α i)))
      atTop (𝓝 (if n = 0 then 1 else 0)) := by
  split_ifs with hn
  · subst hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, ePhase_zero,
      Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact (inv_mul_cancel₀ this).symm
  · have h1 := hα n hn
    set θ := ∑ i, (n i : ℝ) * α i with hθ
    have hsplit : ∀ m : ℕ, ePhase (∑ i, (n i : ℝ) * (θ0 i + m * α i)) =
        ePhase (∑ i, (n i : ℝ) * θ0 i) * ePhase (m * θ) := by
      intro m
      rw [← ePhase_add, hθ, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hb : ∀ N : ℕ, ‖(N : ℂ)⁻¹ * ∑ m ∈ range N, ePhase (∑ i, (n i : ℝ) * (θ0 i + m * α i))‖ ≤
        (N : ℝ)⁻¹ * (2 / ‖ePhase θ - 1‖) := by
      intro N
      simp_rw [hsplit]
      rw [← Finset.mul_sum, norm_mul, norm_mul, norm_ePhase, one_mul, norm_inv,
        Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_ePhase_le h1 N) (by positivity)
    refine squeeze_zero_norm hb ?_
    have : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using this.mul_const (2 / ‖ePhase θ - 1‖)

/-- Paper: c:ray-tori, eq. `c:class-torus-law` (Weyl). For a nonresonant direction `α` the
averages of a continuous `ℤ^ι`-periodic function along `θ₀ + mα` tend to its cube integral. -/
theorem cterm_weyl_torus (α θ0 : ι → ℝ)
    (hα : ∀ n : ι → ℤ, n ≠ 0 → ePhase (∑ i, (n i : ℝ) * α i) ≠ 1)
    (g : (ι → ℝ) → ℂ) (hg : Continuous g)
    (hper : ∀ (t : ι → ℝ) (z : ι → ℤ), g (t + fun i => (z i : ℝ)) = g t) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ m ∈ range N, g (fun i => θ0 i + m * α i))
      atTop (𝓝 (∫ t in cTermCube ι, g t)) := by
  obtain ⟨G, hG⟩ := cterm_descend g hg hper
  set Av : ℕ → C(UnitAddTorus ι, ℂ) → ℂ := fun N p =>
    (N : ℂ)⁻¹ * ∑ m ∈ range N, p (ctermProj fun i => θ0 i + m * α i) with hAv
  set I : C(UnitAddTorus ι, ℂ) → ℂ := fun p => ∫ t in cTermCube ι, p (ctermProj t) with hI
  have hpc : ∀ p : C(UnitAddTorus ι, ℂ), Continuous fun t => p (ctermProj t) :=
    fun p => p.continuous.comp (cterm_proj_isOpenQuotientMap (ι := ι)).continuous
  -- the trigonometric polynomials
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))),
      Tendsto (fun N => Av N p) atTop (𝓝 (I p)) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      have e1 : ∀ N, Av N (UnitAddTorus.mFourier n) = (N : ℂ)⁻¹ *
          ∑ m ∈ range N, ePhase (∑ i, (n i : ℝ) * (θ0 i + m * α i)) := by
        intro N; simp only [hAv, cterm_mFourier_proj]
      have e2 : I (UnitAddTorus.mFourier n) = if n = 0 then 1 else 0 := by
        simp only [hI, cterm_mFourier_proj]; exact cterm_cube_char n
      simp_rw [e1, e2]
      exact cterm_char_avg α θ0 hα n
    | zero =>
      simp only [hAv, hI, ContinuousMap.zero_apply, Finset.sum_const_zero, mul_zero,
        integral_zero]
      exact tendsto_const_nhds
    | add x y _ _ hx hy =>
      have e1 : ∀ N, Av N (x + y) = Av N x + Av N y := by
        intro N; simp only [hAv, ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
      have e2 : I (x + y) = I x + I y := by
        simp only [hI, ContinuousMap.add_apply]
        exact integral_add (cterm_integrableOn_cube (hpc x)) (cterm_integrableOn_cube (hpc y))
      simp_rw [e1, e2]
      exact hx.add hy
    | smul a x _ hx =>
      have e1 : ∀ N, Av N (a • x) = a * Av N x := by
        intro N
        simp only [hAv, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring
      have e2 : I (a • x) = a * I x := by
        simp only [hI, ContinuousMap.smul_apply, smul_eq_mul]
        exact integral_const_mul a _
      simp_rw [e1, e2]
      exact hx.const_mul a
  -- density
  have hmem : G ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  have hmem' : G ∈ closure ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))) :
      Set C(UnitAddTorus ι, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hmem
  have hgoal : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ m ∈ range N, g (fun i => θ0 i + m * α i) = Av N G := by
    intro N; simp only [hAv, hG]
  have hIG : ∫ t in cTermCube ι, g t = I G := by simp only [hI, hG]
  simp_rw [hgoal, hIG]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp, hGp⟩ := Metric.mem_closure_iff.1 hmem' (ε / 4) (by positivity)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (hspan p hp) (ε / 4) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have hpt : ∀ x, ‖G x - p x‖ ≤ ε / 4 := fun x => by
    rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist x).trans hGp.le
  have hA : dist (Av N G) (Av N p) ≤ ε / 4 := by
    rw [dist_eq_norm]
    simp only [hAv]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp; positivity
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hpos
      rw [inv_mul_le_iff₀ hN']
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _m ∈ range N, ε / 4 := Finset.sum_le_sum fun m _ => hpt _
        _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have hIb : dist (I G) (I p) ≤ ε / 4 := by
    rw [dist_eq_norm]
    simp only [hI]
    rw [← integral_sub (cterm_integrableOn_cube (hpc G)) (cterm_integrableOn_cube (hpc p))]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cTermCube ι)
      (f := fun t => G (ctermProj t) - p (ctermProj t)) (C := ε / 4)
      (by rw [cterm_volume_cube]; exact ENNReal.one_lt_top) (fun t _ => hpt _)
    rw [cterm_volume_cube_real, mul_one] at this
    exact this
  have h3 := hN0 N hN
  calc dist (Av N G) (I G) ≤ dist (Av N G) (Av N p) + dist (Av N p) (I p) + dist (I p) (I G) :=
        dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by
        rw [dist_comm (I p)]; linarith
    _ = ε := by ring

end GelfondSarnak.PisotNumeration
