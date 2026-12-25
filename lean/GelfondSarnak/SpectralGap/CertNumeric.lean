import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Exact rational enclosures for `π`, cosine and square roots

Paper: e:effective (rational Taylor bounds, bounds for `π`, square-root bisection).

* `certPiLo P ≤ π ≤ certPiHi P`, from Machin's formula and alternating arctangent series;
* `Real.cos (2 π r) ≤ certCosUp r P` for every rational `r`, from the Taylor polynomial at a
  rational point and the Lipschitz bound of cosine;
* `√q ≤ certSqrtUp q P`, from the integer square root.

All three bounds converge to the exact value as the precision `P` tends to infinity.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open Filter Finset Topology

/-! ### Computable definitions -/

/-- Partial sums of the arctangent series. -/
def certAtanSum (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range n, (-1 : ℚ) ^ i * (x ^ (2 * i + 1) / (2 * i + 1))

/-- A rational lower bound for `π` (Machin's formula, truncated alternating series). -/
def certPiLo (P : ℕ) : ℚ :=
  max 0 (4 * (4 * certAtanSum (1 / 5) (2 * P) - certAtanSum (1 / 239) (2 * P + 1)))

/-- A rational upper bound for `π`. -/
def certPiHi (P : ℕ) : ℚ :=
  min 4 (4 * (4 * certAtanSum (1 / 5) (2 * P + 1) - certAtanSum (1 / 239) (2 * P)))

/-- The Taylor polynomial of cosine of degree `< n`. -/
def certCosTaylor (y : ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ range n, if m % 2 = 0 then (-1 : ℚ) ^ (m / 2) * y ^ m / m.factorial else 0

/-- Reduction of `r` to `[0, 1/2]` modulo `1` and the reflection `r ↦ -r`. -/
def certReduce (r : ℚ) : ℚ := min (r - ⌊r⌋) (1 - (r - ⌊r⌋))

/-- A rational upper bound for `cos (2 π r)` at precision `P`. -/
def certCosUp (r : ℚ) (P : ℕ) : ℚ :=
  let t := certReduce r
  let y := 2 * certPiLo P * t
  certCosTaylor y (P + 8) + 2 * y ^ (P + 8) / (P + 8).factorial +
    2 * t * (certPiHi P - certPiLo P)

/-- A rational upper bound for `√q` at precision `P`. -/
def certSqrtUp (q : ℚ) (P : ℕ) : ℚ :=
  ((Nat.sqrt ⌈q * (4 : ℚ) ^ P⌉₊ + 1 : ℕ) : ℚ) / 2 ^ P

/-! ### Bounds for `π` -/

private theorem certAtanSum_cast (x : ℚ) (n : ℕ) :
    ((certAtanSum x n : ℚ) : ℝ) =
      ∑ i ∈ range n, (-1 : ℝ) ^ i * ((x : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
  simp [certAtanSum]

private theorem certAtan_tendsto (x : ℚ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * ((x : ℝ) ^ (2 * i + 1) / (2 * i + 1)))
      atTop (𝓝 (Real.arctan x)) := by
  have hx : ‖(x : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast h1
  have := (Real.hasSum_arctan hx).tendsto_sum_nat
  refine this.congr fun n => Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

private theorem certAtan_antitone (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone (fun i : ℕ => (x : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
  have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have h1' : (x : ℝ) ≤ 1 := by exact_mod_cast h1
  refine antitone_nat_of_succ_le fun i => ?_
  have hp : (x : ℝ) ^ (2 * (i + 1) + 1) ≤ (x : ℝ) ^ (2 * i + 1) :=
    pow_le_pow_of_le_one h0' h1' (by omega)
  have hpos : (0 : ℝ) < 2 * i + 1 := by positivity
  push_cast
  calc (x : ℝ) ^ (2 * (i + 1) + 1) / (2 * (i + 1 : ℝ) + 1)
      ≤ (x : ℝ) ^ (2 * i + 1) / (2 * (i + 1 : ℝ) + 1) := by gcongr
    _ ≤ (x : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
        apply div_le_div_of_nonneg_left (by positivity) hpos; linarith

private theorem certAtan_bounds (x : ℚ) (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) :
    ((certAtanSum x (2 * k) : ℚ) : ℝ) ≤ Real.arctan x ∧
      Real.arctan x ≤ ((certAtanSum x (2 * k + 1) : ℚ) : ℝ) := by
  rw [certAtanSum_cast, certAtanSum_cast]
  exact ⟨(certAtan_antitone x h0 h1.le).alternating_series_le_tendsto
      (certAtan_tendsto x h0 h1) k,
    (certAtan_antitone x h0 h1.le).tendsto_le_alternating_series (certAtan_tendsto x h0 h1) k⟩

private theorem certMachin :
    Real.pi = 4 * (4 * Real.arctan ((1 / 5 : ℚ) : ℝ) - Real.arctan ((1 / 239 : ℚ) : ℝ)) := by
  have := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have e5 : ((1 / 5 : ℚ) : ℝ) = 5⁻¹ := by norm_num
  have e239 : ((1 / 239 : ℚ) : ℝ) = 239⁻¹ := by norm_num
  rw [e5, e239]; linarith

theorem certPiLo_le (P : ℕ) : (certPiLo P : ℝ) ≤ Real.pi := by
  have a := certAtan_bounds (1 / 5) (by norm_num) (by norm_num) P
  have b := certAtan_bounds (1 / 239) (by norm_num) (by norm_num) P
  rw [certPiLo, Rat.cast_max]
  refine max_le (by simpa using Real.pi_pos.le) ?_
  push_cast at a b ⊢
  rw [certMachin]; push_cast; linarith [a.1, b.2]

theorem le_certPiHi (P : ℕ) : Real.pi ≤ (certPiHi P : ℝ) := by
  have a := certAtan_bounds (1 / 5) (by norm_num) (by norm_num) P
  have b := certAtan_bounds (1 / 239) (by norm_num) (by norm_num) P
  rw [certPiHi, Rat.cast_min]
  refine le_min (by simpa using Real.pi_le_four) ?_
  push_cast at a b ⊢
  rw [certMachin]; push_cast; linarith [a.2, b.1]

theorem certPiLo_nonneg (P : ℕ) : (0 : ℝ) ≤ certPiLo P := by
  rw [certPiLo, Rat.cast_max, Rat.cast_zero]; exact le_max_left _ _

private theorem certAtan_tendsto_even (x : ℚ) (h0 : 0 ≤ x) (h1 : x < 1) (c : ℕ) :
    Tendsto (fun P : ℕ => ((certAtanSum x (2 * P + c) : ℚ) : ℝ)) atTop
      (𝓝 (Real.arctan x)) := by
  simp_rw [certAtanSum_cast]
  exact (certAtan_tendsto x h0 h1).comp
    (tendsto_atTop_mono (fun P => show P ≤ 2 * P + c by omega) tendsto_id)

theorem certPiLo_tendsto : Tendsto (fun P => (certPiLo P : ℝ)) atTop (𝓝 Real.pi) := by
  have a := certAtan_tendsto_even (1 / 5) (by norm_num) (by norm_num) 0
  have b := certAtan_tendsto_even (1 / 239) (by norm_num) (by norm_num) 1
  have h := ((a.const_mul 4).sub b).const_mul 4
  rw [← certMachin] at h
  have := (tendsto_const_nhds (x := (0 : ℝ))).max h
  rw [max_eq_right Real.pi_pos.le] at this
  refine this.congr fun P => ?_
  simp [certPiLo]

theorem certPiHi_tendsto : Tendsto (fun P => (certPiHi P : ℝ)) atTop (𝓝 Real.pi) := by
  have a := certAtan_tendsto_even (1 / 5) (by norm_num) (by norm_num) 1
  have b := certAtan_tendsto_even (1 / 239) (by norm_num) (by norm_num) 0
  have h := ((a.const_mul 4).sub b).const_mul 4
  rw [← certMachin] at h
  have := (tendsto_const_nhds (x := (4 : ℝ))).min h
  rw [min_eq_right Real.pi_le_four] at this
  refine this.congr fun P => ?_
  simp [certPiHi]

/-! ### Cosine -/

private theorem certRe_I_pow (m : ℕ) :
    (Complex.I ^ m).re = if m % 2 = 0 then (-1 : ℝ) ^ (m / 2) else 0 := by
  conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, Complex.I_sq]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have e : ((-1 : ℂ)) ^ (m / 2) = (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by push_cast; rfl
    simp [h, e, -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_one]
  · have e : ((-1 : ℂ)) ^ (m / 2) = (((-1 : ℝ) ^ (m / 2) : ℝ) : ℂ) := by push_cast; rfl
    simp [h, e, -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_one]

private theorem certCosTaylor_cast (y : ℚ) (n : ℕ) :
    ((certCosTaylor y n : ℚ) : ℝ) =
      (∑ m ∈ range n, ((y : ℝ) * Complex.I) ^ m / m.factorial).re := by
  rw [certCosTaylor, Complex.re_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
    Complex.re_ofReal_mul, certRe_I_pow]
  split_ifs <;> push_cast <;> ring

/-- Taylor bound for cosine with explicit rational polynomial. -/
theorem certCosTaylor_err (y : ℚ) (n : ℕ) (hy : |(y : ℝ)| / (n.succ : ℝ) ≤ 1 / 2) :
    |Real.cos y - (certCosTaylor y n : ℝ)| ≤ |(y : ℝ)| ^ n / n.factorial * 2 := by
  have hx : ‖(y : ℂ) * Complex.I‖ = |(y : ℝ)| := by simp
  have := Complex.exp_bound' (x := (y : ℂ) * Complex.I) (n := n) (by rw [hx]; exact hy)
  rw [hx] at this
  refine le_trans ?_ this
  rw [certCosTaylor_cast, ← Complex.exp_ofReal_mul_I_re, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private theorem certReduce_bounds (r : ℚ) :
    0 ≤ certReduce r ∧ certReduce r ≤ 1 / 2 ∧
      Real.cos (2 * Real.pi * r) = Real.cos (2 * Real.pi * certReduce r) := by
  have h0 : 0 ≤ r - ⌊r⌋ := by linarith [Int.floor_le r]
  have h1 : r - ⌊r⌋ < 1 := by linarith [Int.lt_floor_add_one r]
  have hc : Real.cos (2 * Real.pi * r) = Real.cos (2 * Real.pi * ((r - ⌊r⌋ : ℚ) : ℝ)) := by
    rw [← Real.cos_sub_int_mul_two_pi _ ⌊r⌋]; congr 1; push_cast; ring
  have hle : certReduce r ≤ 1 / 2 := by
    rw [certReduce]
    rcases le_total (r - ⌊r⌋) (1 / 2) with h | h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (by linarith)
  refine ⟨le_min h0 (by linarith), hle, ?_⟩
  rw [hc, certReduce]
  rcases min_choice (r - ⌊r⌋) (1 - (r - ⌊r⌋)) with h | h
  · rw [h]
  · rw [h]; push_cast
    rw [show (2 : ℝ) * Real.pi * (1 - ((r : ℝ) - ⌊r⌋)) =
      2 * Real.pi - (2 * Real.pi * r - 2 * Real.pi * ⌊r⌋) by ring, Real.cos_two_pi_sub, mul_sub]

/-- Paper: e:effective. Soundness of the rational cosine upper bound. -/
theorem cos_le_certCosUp (r : ℚ) (P : ℕ) :
    Real.cos (2 * Real.pi * r) ≤ (certCosUp r P : ℝ) := by
  obtain ⟨t0, t1, hc⟩ := certReduce_bounds r
  set t := certReduce r
  have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast t0
  have ht1 : (t : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 t1; push_cast at this; linarith
  have hlo := certPiLo_le P
  have hhi := le_certPiHi P
  have hlo0 := certPiLo_nonneg P
  set y : ℚ := 2 * certPiLo P * t with hy
  have hy0 : (0 : ℝ) ≤ y := by rw [hy]; push_cast; positivity
  have hy4 : (y : ℝ) ≤ 4 := by
    rw [hy]; push_cast; nlinarith [Real.pi_le_four]
  have hn : |(y : ℝ)| / ((P + 8).succ : ℝ) ≤ 1 / 2 := by
    rw [abs_of_nonneg hy0, div_le_iff₀ (by positivity)]; push_cast; linarith
  have htay := certCosTaylor_err y (P + 8) hn
  rw [abs_of_nonneg hy0] at htay
  have hlip := Real.abs_cos_sub_cos_le (2 * Real.pi * t) y
  have hdist : |2 * Real.pi * t - y| ≤ 2 * t * ((certPiHi P : ℝ) - certPiLo P) := by
    rw [hy]; push_cast
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  rw [hc]
  change _ ≤ ((certCosTaylor y (P + 8) + 2 * y ^ (P + 8) / (P + 8).factorial +
    2 * t * (certPiHi P - certPiLo P) : ℚ) : ℝ)
  push_cast
  have e : 2 * (y : ℝ) ^ (P + 8) / (P + 8).factorial = (y : ℝ) ^ (P + 8) / (P + 8).factorial * 2 :=
    by ring
  rw [e]
  have := abs_le.1 htay
  have := abs_le.1 hlip
  have := abs_le.1 hdist
  linarith

/-- Paper: e:effective. Convergence of the rational cosine upper bound. -/
theorem certCosUp_tendsto (r : ℚ) :
    Tendsto (fun P => (certCosUp r P : ℝ)) atTop (𝓝 (Real.cos (2 * Real.pi * r))) := by
  obtain ⟨t0, t1, hc⟩ := certReduce_bounds r
  set t := certReduce r
  have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast t0
  have ht1 : (t : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 t1; push_cast at this; linarith
  set y : ℕ → ℝ := fun P => 2 * (certPiLo P : ℝ) * t with hydef
  have hyt : Tendsto y atTop (𝓝 (2 * Real.pi * t)) :=
    (certPiLo_tendsto.const_mul 2).mul_const _
  have hy0 : ∀ P, 0 ≤ y P := fun P => by have := certPiLo_nonneg P; positivity
  have hy4 : ∀ P, y P ≤ 4 := fun P => by
    have := certPiLo_le P; simp only [hydef]; nlinarith [Real.pi_le_four]
  have hfac : Tendsto (fun P : ℕ => (4 : ℝ) ^ (P + 8) / (P + 8).factorial) atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (4 : ℝ)).comp (tendsto_add_atTop_nat 8)
  have hpow : ∀ P, y P ^ (P + 8) / (P + 8).factorial ≤ (4 : ℝ) ^ (P + 8) / (P + 8).factorial :=
    fun P => div_le_div_of_nonneg_right (pow_le_pow_left₀ (hy0 P) (hy4 P) _) (by positivity)
  have hrem : Tendsto (fun P => y P ^ (P + 8) / (P + 8).factorial) atTop (𝓝 0) :=
    squeeze_zero (fun P => by have := hy0 P; positivity) hpow hfac
  have htay : Tendsto (fun P => (certCosTaylor (2 * certPiLo P * t) (P + 8) : ℝ) -
      Real.cos (y P)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun P => ?_) (by simpa using hrem.mul_const 2)
    have hn : |((2 * certPiLo P * t : ℚ) : ℝ)| / ((P + 8).succ : ℝ) ≤ 1 / 2 := by
      push_cast; rw [abs_of_nonneg (hy0 P), div_le_iff₀ (by positivity)]
      have := hy4 P; linarith
    have := certCosTaylor_err (2 * certPiLo P * t) (P + 8) hn
    push_cast at this
    rw [abs_of_nonneg (hy0 P)] at this
    rw [Real.norm_eq_abs, abs_sub_comm]; exact this
  have hwidth : Tendsto (fun P => 2 * (t : ℝ) * ((certPiHi P : ℝ) - certPiLo P)) atTop
      (𝓝 0) := by
    have := (tendsto_const_nhds (x := 2 * (t : ℝ))).mul
      (certPiHi_tendsto.sub certPiLo_tendsto)
    simpa using this
  have hcos := (Real.continuous_cos.tendsto _).comp hyt
  have key := ((htay.add hcos).add (hrem.const_mul 2)).add hwidth
  simp only [zero_add, mul_zero, add_zero] at key
  rw [hc]
  refine key.congr fun P => ?_
  simp only [certCosUp, Function.comp_apply, hydef]
  push_cast; ring

/-! ### Square roots -/

/-- Paper: e:effective. Soundness of the rational square-root upper bound. -/
theorem sqrt_le_certSqrtUp (q : ℚ) (P : ℕ) : Real.sqrt q ≤ (certSqrtUp q P : ℝ) := by
  rw [certSqrtUp, Real.sqrt_le_iff]
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  refine ⟨by push_cast; positivity, ?_⟩
  set c := ⌈q * (4 : ℚ) ^ P⌉₊
  have hc : (q * 4 ^ P : ℚ) ≤ c := Nat.le_ceil _
  have hs : c < (Nat.sqrt c + 1) ^ 2 := by have := Nat.lt_succ_sqrt c; rw [sq]; exact this
  have hs' : ((c : ℕ) : ℝ) < ((Nat.sqrt c + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hs
  have hc' : (q : ℝ) * 4 ^ P ≤ c := by exact_mod_cast hc
  push_cast at hs' ⊢
  rw [div_pow, le_div_iff₀ (by positivity), show ((2 : ℝ) ^ P) ^ 2 = 4 ^ P by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  linarith

theorem certSqrtUp_le (q : ℚ) (P : ℕ) :
    (certSqrtUp q P : ℝ) ≤ Real.sqrt (max (q : ℝ) 0 + 1 / 4 ^ P) + 1 / 2 ^ P := by
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have h4 : ((2 : ℝ) ^ P) ^ 2 = 4 ^ P := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set c := ⌈q * (4 : ℚ) ^ P⌉₊
  have hc : (c : ℝ) ≤ max (q : ℝ) 0 * 4 ^ P + 1 := by
    rcases le_or_gt q 0 with hq | hq
    · have : c = 0 := Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hq (by positivity))
      rw [this]; push_cast; have : (0 : ℝ) ≤ max (q : ℝ) 0 * 4 ^ P := by positivity
      linarith
    · have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ q * 4 ^ P by positivity)
      have h' := (Rat.cast_lt (K := ℝ)).2 this
      push_cast at h'
      rw [max_eq_left (by exact_mod_cast hq.le)]; linarith
  have hsq : (Nat.sqrt c : ℝ) ≤ Real.sqrt c := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast Nat.sqrt_le' c
  rw [certSqrtUp]; push_cast
  rw [add_div]
  gcongr
  rw [div_le_iff₀ h2]
  calc (Nat.sqrt c : ℝ) ≤ Real.sqrt c := hsq
    _ ≤ Real.sqrt ((max (q : ℝ) 0 + 1 / 4 ^ P) * 4 ^ P) := by
        apply Real.sqrt_le_sqrt; rw [add_mul, div_mul_cancel₀ _ (by positivity)]; exact hc
    _ = Real.sqrt (max (q : ℝ) 0 + 1 / 4 ^ P) * 2 ^ P := by
        rw [Real.sqrt_mul (by positivity), ← h4, Real.sqrt_sq h2.le]

/-- Paper: e:effective. Convergence of the rational square-root upper bound along a
convergent sequence of radicands. -/
theorem certSqrtUp_tendsto (q : ℕ → ℚ) (S : ℝ) (hS : 0 ≤ S)
    (hq : Tendsto (fun P => (q P : ℝ)) atTop (𝓝 S)) :
    Tendsto (fun P => (certSqrtUp (q P) P : ℝ)) atTop (𝓝 (Real.sqrt S)) := by
  have hlow := (Real.continuous_sqrt.tendsto _).comp hq
  have h4 : Tendsto (fun P : ℕ => (1 : ℝ) / 4 ^ P) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have h2 : Tendsto (fun P : ℕ => (1 : ℝ) / 2 ^ P) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hmax : Tendsto (fun P => max (q P : ℝ) 0 + 1 / 4 ^ P) atTop (𝓝 (max S 0 + 0)) :=
    ((continuous_id.max continuous_const).continuousAt.tendsto.comp hq).add h4
  have hup := ((Real.continuous_sqrt.tendsto _).comp hmax).add h2
  rw [max_eq_left hS, add_zero, add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun P => sqrt_le_certSqrtUp (q P) P) (fun P => certSqrtUp_le (q P) P)

end GelfondSarnak.Spectral
