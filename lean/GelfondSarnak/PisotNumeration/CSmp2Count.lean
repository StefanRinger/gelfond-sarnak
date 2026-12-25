import GelfondSarnak.PisotNumeration.CSampRowIndIMain

/-!
# One array of independent rows has few small values

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "Independence of the finite
polynomial rows". Both stages of the Type II verification (first in the multiplier `m`, then
in `y`) and the Type I verification use the same step: for one nonzero integral array on a
family of independent row coordinates (`RowCoordinates`, orders `1, …, s`) whose values pass
the row tests (`RowNonresonance`) at a sufficiently large coefficient range, Weyl's
inequality (`RowCoordinates.phasePolynomial_cancel`) bounds the character means through
`N^{2a}` by `N^{−a}`, and one tent (`csamp_count_small`) then counts the `n` of an interval of
length `L` with `‖P(A₀ + n) + θ₀‖ < N^{−a}` by `10 L N^{−a}`.

The exponents are explicit: differences through `N^E`, `E = a 2^s + 1`, coefficients through
`N^b`, the row tests through `N^{Es + 2a + b + 1}`, and an interval length
`L ≥ N^{2a 2^s + 2}`. The constant shift `θ₀` is arbitrary.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Parameters Filter

/-- The value `∑_i f_i v(row i) u^{order i}` of an array on row coordinates with multipliers one
is the evaluation of the phase polynomial. -/
theorem csmp2_phase_eval {ι κ : Type*} [Fintype ι] (data : RowCoordinates ι κ)
    (hmult : ∀ i, data.multiplier i = 1) (f : ι → ℤ) (value : κ → ℝ) (u : ℝ) :
    (data.phasePolynomial f value (fun _ => 0) 0).eval u =
      ∑ i, (f i : ℝ) * value (data.row i) * u ^ data.order i := by
  rw [RowCoordinates.phasePolynomial_eval]
  simp only [hmult, Nat.cast_one, one_mul, sub_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Paper: c:row-independence (one array). For row coordinates with multipliers one and
orders at most `s`, an array `f ≠ 0` through `N^b`, and values passing the row tests through
`N^{(a 2^s + 1)s + 2a + b + 1}` with a gap `γ` satisfying `1/(2Lγ) ≤ N^{−a 2^s}/3`, at most
`10 L N^{−a}` of the `n < L` have `‖∑_i f_i v(row i)(A₀+n)^{order i} + θ₀‖ < N^{−a}`. -/
theorem csmp2_count_array {ι κ : Type*} [Fintype ι] [Fintype κ] (data : RowCoordinates ι κ)
    (hmult : ∀ i, data.multiplier i = 1) {s : ℕ} (hs : 1 ≤ s) (hord : ∀ i, data.order i ≤ s)
    {a : ℝ} (ha : 0 < a) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ b : ℝ, 0 ≤ b → ∀ (value : κ → ℝ) (gap : ℝ), 0 < gap →
      ∀ L : ℕ, N ^ (2 * (a * 2 ^ s) + 2) ≤ L →
      1 / (2 * L * gap) ≤ N ^ (-(a * 2 ^ s)) / 3 →
      RowNonresonance value (N ^ ((a * 2 ^ s + 1) * s + 2 * a + b + 1)) gap →
      ∀ f : ι → ℤ, f ≠ 0 → (∀ i, |(f i : ℝ)| ≤ N ^ b) → ∀ (A₀ : ℤ) (θ₀ : ℝ),
        (((Finset.range L).filter (fun n : ℕ =>
          circleNorm ((∑ i, (f i : ℝ) * value (data.row i) * ((A₀ + n : ℤ) : ℝ) ^ data.order i)
            + θ₀) < N ^ (-a))).card : ℝ) ≤ 10 * L * N ^ (-a) := by
  set E : ℝ := a * 2 ^ s + 1 with hE
  have hE0 : 0 < E := by positivity
  have ev := (eventually_ge_atTop (1 : ℝ)).and <|
    (eventually_ge_atTop ((s.factorial : ℝ))).and <|
    (csamp_ev_mul_le (6 * s) (p := -E) (q := -(a * 2 ^ s)) (by linarith)).and <|
    (csamp_ev_mul_le (18 * 2 ^ s) (p := E - (2 * (a * 2 ^ s) + 2)) (q := -(a * 2 ^ s))
      (by linarith)).and <|
    (csamp_ev_mul_le 4 (p := -a) (q := 0) (by linarith)).and <|
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 2 * a) 2).and <|
    (eventually_constant_le_rpow hE0 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN b hb value gap hgap0 L hL hlin3 tests f hf hfb A₀ θ₀ => ?_⟩
  obtain ⟨hN1, hNfac, e1, e2, e3, e4, e5⟩ := hN₀ N hN
  have hN0 : 0 < N := by linarith
  have hLpos' : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hLpos : 0 < L := by exact_mod_cast hLpos'
  set Hn : ℕ := ⌊N ^ (2 * a)⌋₊ with hHn
  set Bw : ℕ := ⌊N ^ E⌋₊ with hBw
  set err : ℝ := N ^ (-a) with herr
  set ρt : ℝ := 2 * err with hρt
  set Fb : ℝ := N ^ b with hFb
  set X : ℝ := E * s + 2 * a + b + 1 with hX
  have hHlo : N ^ (2 * a) / 2 ≤ (Hn : ℝ) := half_le_floor e4
  have hBlo : N ^ E / 2 ≤ (Bw : ℝ) := half_le_floor e5
  have hBhi : (Bw : ℝ) ≤ N ^ E := Nat.floor_le (by positivity)
  have hHhi : (Hn : ℝ) ≤ N ^ (2 * a) := Nat.floor_le (by positivity)
  have hH1 : 1 ≤ Hn := by
    have : (1 : ℝ) ≤ Hn := by linarith
    exact_mod_cast this
  have hB1 : 1 ≤ Bw := by
    have : (1 : ℝ) ≤ Bw := by linarith
    exact_mod_cast this
  have hBpos : (0 : ℝ) < Bw := by exact_mod_cast hB1
  have herr0 : 0 < err := by positivity
  have herr1 : err ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have herrp : err ^ (2 ^ s) = N ^ (-(a * 2 ^ s)) := csamp_rpow_neg_pow hN0 a s
  have hlin : 1 / (2 * (L : ℝ) * gap) ≤ err := by
    have : err ^ (2 ^ s) ≤ err ^ 1 :=
      pow_le_pow_of_le_one herr0.le herr1 (Nat.one_le_two_pow)
    rw [pow_one] at this
    have h0 : 0 ≤ N ^ (-(a * 2 ^ s)) := by positivity
    rw [← herrp] at hlin3
    linarith
  have budget : RowFourierBudget s Bw L (Hn * Fb) 1 (N ^ X) gap err := by
    refine rowFourierBudget_of_uniform hs hB1 (by positivity) zero_le_one herr0.le herr1
      ?_ ?_ ?_ (by rw [herrp]; exact hlin3)
    · have hBs : (Bw : ℝ) ^ s ≤ N ^ (E * s) := by
        calc (Bw : ℝ) ^ s ≤ (N ^ E) ^ s := pow_le_pow_left₀ (by positivity) hBhi s
          _ = N ^ (E * s) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      calc (s.factorial : ℝ) * (Bw : ℝ) ^ s * ((Hn : ℝ) * Fb * 1)
          ≤ N * N ^ (E * s) * (N ^ (2 * a) * N ^ b * 1) := by gcongr
        _ = N ^ X := by
            rw [hX, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
            ring
    · rw [herrp, div_le_iff₀ hBpos]
      have hinv : N ^ (-E) * N ^ E = 1 := by
        rw [← Real.rpow_add hN0]; simp
      calc (s : ℝ) = 6 * s * N ^ (-E) * N ^ E / 6 := by
            rw [mul_assoc (6 * (s : ℝ)), hinv]; ring
        _ ≤ N ^ (-(a * 2 ^ s)) * N ^ E / 6 := by gcongr
        _ = N ^ (-(a * 2 ^ s)) / 3 * (N ^ E / 2) := by ring
        _ ≤ N ^ (-(a * 2 ^ s)) / 3 * Bw := by gcongr
    · rw [herrp]
      have hNK : 0 < N ^ (2 * (a * 2 ^ s) + 2) := by positivity
      calc 6 * (2 : ℝ) ^ s * Bw / L ≤ 6 * 2 ^ s * N ^ E / N ^ (2 * (a * 2 ^ s) + 2) :=
            div_le_div₀ (by positivity) (by gcongr) hNK hL
        _ = 18 * 2 ^ s * N ^ (E - (2 * (a * 2 ^ s) + 2)) / 3 := by
            rw [Real.rpow_sub hN0]; ring
        _ ≤ N ^ (-(a * 2 ^ s)) / 3 := by linarith
  -- the polynomial
  set P : ℤ → ℝ := fun n =>
    (∑ i, (f i : ℝ) * value (data.row i) * (n : ℝ) ^ data.order i) + θ₀ with hP
  have hρ : 0 < ρt := by positivity
  have hρ2 : ρt ≤ 1 / 2 := by
    have : 4 * err ≤ 1 := by have := e3; rwa [Real.rpow_zero] at this
    linarith only [this, hρt]
  have hmode : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn →
      ‖intervalMean A₀ L (fun n => e ((k : ℝ) * P n))‖ ≤ err := by
    intro k hk hkH
    have hfreq0 : (fun i => k * f i) ≠ 0 := by
      intro h0
      apply hf
      funext i
      have := congrFun h0 i
      simpa [hk] using this
    have hcancel := data.phasePolynomial_cancel (fun i => k * f i) hfreq0 value (fun _ => 0)
      (by omega : 0 < Bw) hLpos A₀ hord (H := Hn * Fb) (C := 1) (by positivity) zero_le_one
      hgap0 (fun i => by
        rw [Int.cast_mul, abs_mul]
        have hk' : |(k : ℝ)| ≤ Hn := by exact_mod_cast hkH
        exact mul_le_mul hk' (hfb i) (abs_nonneg _) (Nat.cast_nonneg _))
      (fun i => by rw [hmult]; simp) (tests.mono le_rfl) budget hlin
    have heq : (fun n : ℤ => e ((k : ℝ) * P n)) = fun n : ℤ =>
        e ((k : ℝ) * θ₀) *
          e ((data.phasePolynomial (fun i => k * f i) value (fun _ => 0) 0).eval (n : ℝ)) := by
      funext n
      rw [csmp2_phase_eval data hmult, ← e_add, hP]
      congr 1
      simp only [Int.cast_mul, mul_add, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [heq, csamp_intervalMean_const_mul, norm_mul, norm_e, one_mul]
    exact hcancel
  have h := csamp_count_small hLpos A₀ P hρ hρ2 Hn hH1 herr0.le hmode
  have hρe : ρt / 2 = err := by rw [hρt]; ring
  rw [hρe] at h
  have hid : err * N ^ (2 * a) = 1 / err := by
    rw [herr, ← Real.rpow_add hN0, one_div, ← Real.rpow_neg hN0.le]
    congr 1; ring
  have hρH : 1 / err ≤ ρt * Hn := by
    rw [← hid, hρt]
    calc err * N ^ (2 * a) = 2 * err * (N ^ (2 * a) / 2) := by ring
      _ ≤ 2 * err * Hn := by gcongr
  have h2 : 2 / (ρt * Hn) ≤ 2 * err := by
    calc 2 / (ρt * Hn) ≤ 2 / (1 / err) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hρH
      _ = 2 * err := by field_simp
  have hfin : (((Finset.range L).filter (fun n : ℕ => circleNorm (P (A₀ + n)) < err)).card : ℝ)
      ≤ 10 * L * err := by
    calc _ ≤ 2 * L * (ρt + err + 2 / (ρt * Hn)) := h
      _ ≤ 2 * L * (2 * err + err + 2 * err) := by rw [hρt]; gcongr
      _ = 10 * L * err := by ring
  convert hfin using 4

end GelfondSarnak.PisotNumeration
