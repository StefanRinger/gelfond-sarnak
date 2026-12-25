import GelfondSarnak.MorphicInputs.MRTLemmaC1
import GelfondSarnak.MorphicInputs.MertensBounds
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTWeakVKApplications
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszWeakHurwitzTheorem
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszHighPrimeInput

/-!
# MRT Lemma C.1 for `f = 1`, from `LambertDigits`

The paper uses [MRT, Lemma C.1] only for `f = 1` and only through the divergence of
`𝔻(1, ψ(n)n^{iα}; x)` uniformly in `1 ≤ |α| ≤ x` (proof of `d:weight-spectrum`, equation
(d:unique-twist)). This file proves that divergence form, `MRTLemmaC1Unit`, without GRH:

* principal case: `LambertDigits` proves `HalaszHighPrimeInput`
  (`MRTWeakHurwitzGrowthInput.high_prime` with `mrt_weak_hurwitz_growth`) and from it
  `HalaszHighPrimeInput.distance_off_unit`, which for the one-bounded function `1` and the twists
  `n^{iv}`, `n^{i0}` gives `𝔻(1, n^{iv}; N)² ≥ (31/500) log log N` for `1/2 ≤ |v| ≤ N`,
  eventually in `N`;
* a character `ψ` modulo `q` is reduced to the principal case by the `φ(q)`-th power: for `|z| = 1`,
  `1 − Re z^m ≤ m²(1 − Re z)`, and `ψ(p)^{φ(q)} = 1` for `p ∤ q`;
* the cutoff change from `⌈φ(q)x⌉` to `x` costs at most `4`, by Chebyshev's bound
  `∑_{p ≤ y} log p/p ≤ log y + log 4` (`sum_log_div_le_of_le`).

The constant `1/4` of (C.1) is not reached; `master_D` uses the weaker form `MRTLemmaC1Unit`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open Filter Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped ComplexConjugate

/-- For `|z| = 1` and `m : ℕ`, `1 − Re z^m ≤ m²(1 − Re z)`, from `|z^m − 1| ≤ m|z − 1|` and
`|w − 1|² = 2(1 − Re w)` for `|w| = 1`. -/
theorem one_sub_re_pow_le {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    1 - (z ^ m).re ≤ (m : ℝ) ^ 2 * (1 - z.re) := by
  have key : ∀ w : ℂ, ‖w‖ = 1 → ‖w - 1‖ ^ 2 = 2 * (1 - w.re) := by
    intro w hw
    have h1 : w.re * w.re + w.im * w.im = 1 := by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at this
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    linear_combination h1
  have hzm : ‖z ^ m‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hgeom : z ^ m - 1 = (∑ i ∈ range m, z ^ i) * (z - 1) := (geom_sum_mul z m).symm
  have hsum : ‖∑ i ∈ range m, z ^ i‖ ≤ m := by
    calc ‖∑ i ∈ range m, z ^ i‖ ≤ ∑ i ∈ range m, ‖z ^ i‖ := norm_sum_le _ _
      _ = m := by simp [norm_pow, hz]
  have hle : ‖z ^ m - 1‖ ≤ m * ‖z - 1‖ := by
    rw [hgeom, norm_mul]
    exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  have hsq : ‖z ^ m - 1‖ ^ 2 ≤ (m * ‖z - 1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [key _ hzm, mul_pow, key _ hz] at hsq
  linarith

/-- The real part of `e(θ) = exp(iθ)` is `cos θ`. -/
theorem re_exp_mul_I (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ :=
  Complex.exp_ofReal_mul_I_re θ

/-- Per-prime reduction to the principal character: with `m = φ(q)`,
`(1 − cos(mα log p))/(2m²) ≤ 1 − Re conj(ψ(p) p^{iα})`. -/
theorem char_term_ge {q : ℕ} (hq : 1 ≤ q) (ψ : DirichletCharacter ℂ q) (α : ℝ) (p : ℕ) :
    (1 - Real.cos (q.totient * α * Real.log p)) / (2 * (q.totient : ℝ) ^ 2) ≤
      1 - ((1 : ℂ) * conj (ψ (p : ZMod q) *
        Complex.exp (((α * Real.log p : ℝ) : ℂ) * Complex.I))).re := by
  set m : ℕ := q.totient with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hm2 : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
  have hcos : 0 ≤ 1 - Real.cos (m * α * Real.log p) := by linarith [Real.cos_le_one (m * α * Real.log p)]
  rw [one_mul, Complex.conj_re]
  by_cases hu : IsUnit (p : ZMod q)
  · set w : ℂ := ψ (p : ZMod q) * Complex.exp (((α * Real.log p : ℝ) : ℂ) * Complex.I) with hw
    have hwn : ‖w‖ = 1 := by
      rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have := ψ.unit_norm_eq_one hu.unit
      simpa using this
    have hpow : ψ (p : ZMod q) ^ m = 1 := by
      rw [← map_pow]
      have : (p : ZMod q) ^ m = 1 := by
        have h := ZMod.pow_totient hu.unit
        have h2 := congrArg Units.val h
        rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h2
      rw [this, map_one]
    have hwm : w ^ m = Complex.exp (((m * α * Real.log p : ℝ) : ℂ) * Complex.I) := by
      rw [hw, mul_pow, hpow, one_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h1 := one_sub_re_pow_le hwn m
    rw [hwm, re_exp_mul_I] at h1
    rw [div_le_iff₀ hm2]
    have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans hwn.le
    nlinarith
  · have h0 : ψ (p : ZMod q) = 0 := MulChar.map_nonunit ψ hu
    rw [h0, zero_mul, Complex.zero_re, sub_zero, div_le_iff₀ hm2]
    have : 1 - Real.cos (m * α * Real.log p) ≤ 2 := by
      linarith [Real.neg_one_le_cos (m * α * Real.log p)]
    nlinarith

/-- The squared distance from `1` to `n^{iv}` in the `LambertDigits` normalization. -/
theorem squaredDistance_one_twist (v : ℝ) (N : ℕ) :
    squaredDistance (fun _ => 1) (mrtArchimedeanTwist v) N =
      ∑ p ∈ primesUpTo N, (1 - Real.cos (v * Real.log p)) / p := by
  unfold squaredDistance mrtArchimedeanTwist
  refine sum_congr rfl (fun p _ => ?_)
  rw [one_mul, Complex.conj_re, re_exp_mul_I]

theorem mem_primesUpTo_iff {N p : ℕ} : p ∈ primesUpTo N ↔ p ≤ N ∧ p.Prime := by
  unfold primesUpTo
  rw [mem_filter, mem_range, Nat.lt_succ_iff]

/-- Cutoff change: the primes in `(x, N]` contribute at most `2(log N + log 4)/log x` to
`∑ (1 − cos(v log p))/p`. -/
theorem tail_le {x : ℝ} {N : ℕ} (hx : 1 < x) (hN : 1 ≤ N) (v : ℝ) :
    ∑ p ∈ primesUpTo N \ primesUpTo ⌊x⌋₊, (1 - Real.cos (v * Real.log p)) / p ≤
      2 * (Real.log N + Real.log 4) / Real.log x := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 ≤ x := by linarith
  have hmem : ∀ p ∈ primesUpTo N \ primesUpTo ⌊x⌋₊, p.Prime ∧ (p : ℝ) ≤ N ∧ x < p := by
    intro p hp
    rw [Finset.mem_sdiff, mem_primesUpTo_iff, mem_primesUpTo_iff] at hp
    obtain ⟨⟨hpN, hpp⟩, hnot⟩ := hp
    refine ⟨hpp, by exact_mod_cast hpN, ?_⟩
    have : ⌊x⌋₊ < p := by
      by_contra h
      exact hnot ⟨by omega, hpp⟩
    exact (Nat.floor_lt hx0).1 this
  have hterm : ∀ p ∈ primesUpTo N \ primesUpTo ⌊x⌋₊,
      (1 - Real.cos (v * Real.log p)) / p ≤ 2 / Real.log x * (Real.log p / p) := by
    intro p hp
    obtain ⟨hpp, _, hxp⟩ := hmem p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlp : Real.log x ≤ Real.log p := Real.log_le_log (by linarith) hxp.le
    have hc : 1 - Real.cos (v * Real.log p) ≤ 2 := by
      linarith [Real.neg_one_le_cos (v * Real.log p)]
    rw [div_mul_div_comm, div_le_div_iff₀ hp0 (by positivity)]
    have : (1 - Real.cos (v * Real.log p)) * Real.log x ≤ 2 * Real.log p := by
      have h0 : 0 ≤ 1 - Real.cos (v * Real.log p) := by
        linarith [Real.cos_le_one (v * Real.log p)]
      nlinarith
    nlinarith
  calc ∑ p ∈ primesUpTo N \ primesUpTo ⌊x⌋₊, (1 - Real.cos (v * Real.log p)) / p
      ≤ ∑ p ∈ primesUpTo N \ primesUpTo ⌊x⌋₊, 2 / Real.log x * (Real.log p / p) :=
        sum_le_sum hterm
    _ = 2 / Real.log x * ∑ p ∈ primesUpTo N \ primesUpTo ⌊x⌋₊, Real.log p / p := by
        rw [mul_sum]
    _ ≤ 2 / Real.log x * (Real.log N + Real.log 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_log_div_le_of_le (by exact_mod_cast hN) _
          (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩)
    _ = 2 * (Real.log N + Real.log 4) / Real.log x := by ring

/-- MRT Lemma C.1, divergence form for `f = 1` (`MRTLemmaC1Unit`), proved from
`LambertDigits` without GRH. -/
theorem mrtLemmaC1Unit_holds : MRTLemmaC1Unit := by
  intro q hq ψ M
  set m : ℕ := q.totient with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hP := (MRTWeakHurwitzGrowthInput.high_prime mrt_weak_hurwitz_growth).distance_off_unit
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hP
  have hlim : Tendsto (fun x : ℝ => (31 / 500 : ℝ) * Real.log (Real.log x)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (N₀ : ℝ), eventually_ge_atTop (8 * (m : ℝ)),
    eventually_ge_atTop (3 : ℝ),
    hlim.eventually (eventually_gt_atTop (2 * (m : ℝ) ^ 2 * M + 4))] with x hxN hx8 hx3 hxM
  intro α hα1 hαx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  set N' : ℕ := ⌈(m : ℝ) * x⌉₊ with hN'
  have hmx : x ≤ (m : ℝ) * x := le_mul_of_one_le_left hx0.le hm1
  have hN'ge : (m : ℝ) * x ≤ N' := Nat.le_ceil _
  have hxN' : x ≤ (N' : ℝ) := hmx.trans hN'ge
  have hN'1 : 1 ≤ N' := by
    have : (1 : ℝ) ≤ N' := by linarith
    exact_mod_cast this
  have hN'le : (N' : ℝ) ≤ 2 * m * x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ) * x by positivity)
    nlinarith
  have hN₀N' : N₀ ≤ N' := by
    have : (N₀ : ℝ) ≤ N' := hxN.trans hxN'
    exact_mod_cast this
  -- the principal distance at the cutoff `N'`
  have hv : |(m : ℝ) * α| = m * |α| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
  have hD := hN₀ N' hN₀N' (fun _ => 1) (fun _ _ => by simp) ((m : ℝ) * α) 0
    (by rw [hv]; exact (mul_le_mul_of_nonneg_left hαx (by positivity)).trans hN'ge)
    (by simp)
    (by rw [sub_zero, hv]; nlinarith)
    (by
      rw [squaredDistance_one_twist, squaredDistance_one_twist]
      apply sum_le_sum
      intro p _
      simp only [zero_mul, Real.cos_zero, sub_self, zero_div]
      apply div_nonneg _ (Nat.cast_nonneg p)
      linarith [Real.cos_le_one ((m : ℝ) * α * Real.log p)])
  rw [squaredDistance_one_twist] at hD
  -- `log log x ≤ log log N'`
  have hll : Real.log (Real.log x) ≤ Real.log (Real.log N') :=
    Real.log_le_log (Real.log_pos hx1) (Real.log_le_log hx0 hxN')
  -- cutoff change
  have hsub : primesUpTo ⌊x⌋₊ ⊆ primesUpTo N' := by
    intro p hp
    rw [mem_primesUpTo_iff] at hp ⊢
    refine ⟨hp.1.trans ?_, hp.2⟩
    have : (⌊x⌋₊ : ℝ) ≤ N' := (Nat.floor_le hx0.le).trans hxN'
    exact_mod_cast this
  have hsplit := sum_sdiff hsub (f := fun p : ℕ => (1 - Real.cos ((m : ℝ) * α * Real.log p)) / p)
  have htail := tail_le hx1 hN'1 ((m : ℝ) * α)
  have hlogN' : Real.log N' ≤ Real.log (2 * m) + Real.log x := by
    rw [← Real.log_mul (by positivity) hx0.ne']
    exact Real.log_le_log (by positivity) hN'le
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hl8 : Real.log (2 * m) + Real.log 4 ≤ Real.log x := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have htail4 : 2 * (Real.log N' + Real.log 4) / Real.log x ≤ 4 := by
    rw [div_le_iff₀ hlx]
    linarith
  -- the character distance dominates the principal one at `⌊x⌋₊`
  have hchar : (1 / (2 * (m : ℝ) ^ 2)) *
      ∑ p ∈ primesUpTo ⌊x⌋₊, (1 - Real.cos ((m : ℝ) * α * Real.log p)) / p ≤
        charDistSq x (fun _ => 1) ψ α := by
    unfold charDistSq
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    have h := char_term_ge hq ψ α p
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    calc 1 / (2 * (m : ℝ) ^ 2) * ((1 - Real.cos ((m : ℝ) * α * Real.log p)) / p)
        = (1 - Real.cos ((m : ℝ) * α * Real.log p)) / (2 * (m : ℝ) ^ 2) / p := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h hp0
  have hm2 : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
  have hsum : 2 * (m : ℝ) ^ 2 * M <
      ∑ p ∈ primesUpTo ⌊x⌋₊, (1 - Real.cos ((m : ℝ) * α * Real.log p)) / p := by
    linarith
  have : M < (1 / (2 * (m : ℝ) ^ 2)) *
      ∑ p ∈ primesUpTo ⌊x⌋₊, (1 - Real.cos ((m : ℝ) * α * Real.log p)) / p := by
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hm2]
    linarith
  linarith

end

end GelfondSarnak.MorphicInputs
