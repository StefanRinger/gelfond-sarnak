import GelfondSarnak.AutomaticOrbits.NormalScales
import GelfondSarnak.Unconditional.GRHProved

/-!
# Integers and primes in the windows `[uX, vX]`

Paper: proof of `b:automatic-normality`: "This interval contains a fixed positive proportion of
the integer starts and, by the ordinary prime number theorem, of prime starts."

The prime number theorem is `Unconditional.primeNumberTheoremInProgressions` (proved from
GRH, `Unconditional.grhDirichlet`), used with modulus one. The paper needs only the ordinary
prime number theorem here.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Targets
open scoped BigOperators

/-- The von Mangoldt sum `ψ(N) = ∑_{n ≤ N} Λ(n)` satisfies `ψ(N)/N → 1` (the prime number
theorem in progressions with modulus one). -/
theorem normal_psi_tendsto :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n)
      atTop (𝓝 1) := by
  have h := Unconditional.primeNumberTheoremInProgressions 1 le_rfl 0
  have hunit : IsUnit (0 : ZMod 1) := by
    rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _]; exact isUnit_one
  rw [if_pos hunit, Nat.totient_one, Nat.cast_one, inv_one] at h
  refine h.congr fun N => ?_
  congr 2
  apply Finset.filter_true_of_mem
  intro n _
  exact Subsingleton.elim _ _

/-- The prime logarithm sum differs from `ψ(N)` by at most `2 √N log N`. -/
theorem normal_psi_sub_primeLog (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n -
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)| ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have h := Arithmetic.higherPrimePowers_error (fun _ => (1 : ℂ)) N hN (fun _ => by simp)
  unfold Arithmetic.mangoldtSum Arithmetic.primeLogSum at h
  simp only [mul_one] at h
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  simpa using h

/-- Paper: proof of `b:automatic-normality`: the windows contain a fixed proportion of the
integers and, by the prime number theorem, of the primes. -/
theorem normal_window_count {u v : ℝ} (hu : 0 < u) (huv : u < v) (b : Bool) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ᶠ X : ℝ in atTop, γ₀ * normalScaleBase X b ≤
      ((((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n => b = true → Nat.Prime n).card : ℕ) : ℝ) := by
  have hvpos : 0 < v := hu.trans huv
  have hvu : 0 < v - u := by linarith
  cases b
  · refine ⟨(v - u) / 2, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (4 / (v - u)), eventually_gt_atTop (0 : ℝ)] with X hX hX0
    simp only [normalScaleBase, Bool.false_eq_true, ite_false, IsEmpty.forall_iff,
      Finset.filter_true]
    rw [Nat.card_Icc]
    have h1 : (⌈u * X⌉₊ : ℝ) < u * X + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : v * X - 1 < (⌊v * X⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (v * X); linarith
    have h4 : 4 ≤ (v - u) * X := by rw [div_le_iff₀ hvu] at hX; linarith
    have hle : ⌈u * X⌉₊ ≤ ⌊v * X⌋₊ + 1 := by
      have : (⌈u * X⌉₊ : ℝ) ≤ (⌊v * X⌋₊ : ℝ) + 1 := by nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub hle]
    push_cast
    nlinarith
  · -- primes, via the prime number theorem
    set γ₀ := (v - u) / 16 with hγ₀
    refine ⟨γ₀, by positivity, ?_⟩
    set δ := (v - u) / (8 * (u + v)) with hδ
    have hδpos : 0 < δ := by positivity
    have hψ := normal_psi_tendsto
    have hψev : ∀ᶠ N : ℕ in atTop, |(N : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - 1| < δ := by
      have := hψ.eventually (Metric.ball_mem_nhds 1 hδpos)
      filter_upwards [this] with N hN
      rwa [Real.dist_eq] at hN
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hψev.and (eventually_ge_atTop 1))
    -- the error `2 √x log x` is `o(x)`
    have hsmall : Tendsto (fun x : ℝ => 2 * Real.sqrt x * Real.log x / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
        have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.sqrt_eq_rpow]
      have h2 := h1.const_mul 2
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      show 2 * (Real.log x / Real.sqrt x) = 2 * Real.sqrt x * Real.log x / x
      rw [eq_div_iff hx.ne']
      calc 2 * (Real.log x / Real.sqrt x) * x =
            2 * (Real.log x / Real.sqrt x) * (Real.sqrt x * Real.sqrt x) := by rw [hsx]
        _ = 2 * Real.sqrt x * Real.log x := by field_simp
    have hsmallev := (hsmall.comp (tendsto_id.const_mul_atTop hvpos)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (v - u) / (8 * v)))
    filter_upwards [hsmallev, eventually_ge_atTop ((N₁ + 2 : ℝ) / u), eventually_ge_atTop (v ^ 2),
      eventually_ge_atTop (16 / (v - u)), eventually_ge_atTop (3 : ℝ),
      eventually_ge_atTop ((v⁻¹) ^ 2)] with X hXsmall hXN hXv hXvu hX3 hXv'
    simp only [normalScaleBase, ite_true, forall_const]
    set a := ⌈u * X⌉₊ - 1 with ha
    set B := ⌊v * X⌋₊ with hB
    have huX : (N₁ + 2 : ℝ) ≤ u * X := by rw [div_le_iff₀ hu] at hXN; linarith
    have hceil1 : 1 ≤ ⌈u * X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    have haR : (a : ℝ) ≤ u * X := by
      rw [ha, Nat.cast_sub hceil1]; push_cast
      have := Nat.ceil_lt_add_one (show 0 ≤ u * X by linarith); linarith
    have haR' : u * X - 1 ≤ (a : ℝ) := by
      rw [ha, Nat.cast_sub hceil1]; push_cast
      have := Nat.le_ceil (u * X); linarith
    have hBR : (B : ℝ) ≤ v * X := Nat.floor_le (by nlinarith)
    have hBR' : v * X - 1 ≤ (B : ℝ) := by
      have := Nat.lt_floor_add_one (v * X); rw [← hB] at this; linarith
    have haN : N₁ ≤ a := by
      have : (N₁ : ℝ) ≤ a := by linarith
      exact_mod_cast this
    have h16 : 16 ≤ (v - u) * X := by rw [div_le_iff₀ hvu] at hXvu; linarith
    have haB : a ≤ B := by
      have : (a : ℝ) ≤ B := by nlinarith
      exact_mod_cast this
    have hBN : N₁ ≤ B := haN.trans haB
    obtain ⟨hψa, ha1⟩ := hN₁ a haN
    obtain ⟨hψB, hB1⟩ := hN₁ B hBN
    have haPos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hBPos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    -- ψ bounds
    set ψ : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n
    set θ : ℕ → ℝ := fun N => ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)
    have hψa' : ψ a ≤ (1 + δ) * a := by
      rw [abs_lt] at hψa
      have h : ψ a / a < 1 + δ := by
        have := hψa.2; rw [inv_mul_eq_div] at this; linarith
      rw [div_lt_iff₀ haPos] at h
      linarith
    have hψB' : (1 - δ) * B ≤ ψ B := by
      rw [abs_lt] at hψB
      have h : 1 - δ < ψ B / B := by
        have := hψB.1; rw [inv_mul_eq_div] at this; linarith
      rw [lt_div_iff₀ hBPos] at h
      linarith
    have hθa : θ a ≤ ψ a := by
      have := normal_psi_sub_primeLog a ha1
      have hnn : 0 ≤ ψ a - θ a := by
        simp only [ψ, θ]
        rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
        apply Finset.sum_nonneg
        intro n _
        split_ifs with hp
        · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
        · simp [ArithmeticFunction.vonMangoldt_nonneg]
      linarith
    have hθB : ψ B - 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤ θ B := by
      have := normal_psi_sub_primeLog B hB1
      rw [abs_le] at this
      linarith [this.2]
    -- the window prime logarithms
    have hsplit : θ B - θ a = ∑ p ∈ (Finset.Icc ⌈u * X⌉₊ B).filter Nat.Prime, Real.log (p : ℝ) := by
      simp only [θ]
      have hIcc : ∀ N, Finset.Icc 1 N = Finset.Ioc 0 N := fun N => by
        ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hIcc, hIcc, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) haB, add_sub_cancel_left]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc, ha]; omega
    have hvX : v ≤ X := by
      rcases le_or_gt v 1 with h | h
      · linarith
      · nlinarith
    have hlogB : Real.log (B : ℝ) ≤ 2 * Real.log X := by
      have hXX : v * X ≤ X * X := mul_le_mul_of_nonneg_right hvX (by linarith)
      have h := Real.log_le_log hBPos (hBR.trans hXX)
      rw [Real.log_mul (by linarith) (by linarith)] at h
      linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have hcount : θ B - θ a ≤ Real.log X * 2 *
        ((((Finset.Icc ⌈u * X⌉₊ B).filter Nat.Prime).card : ℕ) : ℝ) := by
      rw [hsplit]
      calc _ ≤ ∑ p ∈ (Finset.Icc ⌈u * X⌉₊ B).filter Nat.Prime, Real.log (B : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hp1 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
            have hpB : (p : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hp'.1).2
            exact Real.log_le_log hp1 hpB
        _ = Real.log (B : ℝ) * ((((Finset.Icc ⌈u * X⌉₊ B).filter Nat.Prime).card : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            linarith
    -- the main lower bound
    have hsqrt : 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤ (v - u) / 8 * X := by
      have hB' : (B : ℝ) ≤ v * X := hBR
      have hmono : 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤
          2 * Real.sqrt (v * X) * Real.log (v * X) := by
        have hlB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1)
        apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB') (by norm_num))
          (Real.log_le_log hBPos hB') hlB (by positivity)
      have hX' : 2 * Real.sqrt (v * X) * Real.log (v * X) / (v * X) < (v - u) / (8 * v) :=
        hXsmall
      have hvXpos : 0 < v * X := by positivity
      rw [div_lt_iff₀ hvXpos] at hX'
      have heq : (v - u) / (8 * v) * (v * X) = (v - u) / 8 * X := by field_simp
      linarith
    have hlower : (v - u) / 8 * X ≤ θ B - θ a := by
      have hδuv : δ * (u + v) = (v - u) / 8 := by rw [hδ]; field_simp
      have hδuvX : δ * u * X + δ * v * X = (v - u) / 8 * X := by
        rw [← hδuv]; ring
      have hδ1 : δ ≤ 1 := by
        rw [hδ, div_le_one (by positivity)]; linarith
      have e1 : (1 - δ) * (v * X - 1) ≤ (1 - δ) * B :=
        mul_le_mul_of_nonneg_left hBR' (by linarith)
      have e2 : (1 + δ) * a ≤ (1 + δ) * (u * X) :=
        mul_le_mul_of_nonneg_left haR (by linarith)
      linarith
    have hfinal : (v - u) / 16 * (X / Real.log X) ≤
        ((((Finset.Icc ⌈u * X⌉₊ B).filter Nat.Prime).card : ℕ) : ℝ) := by
      have h := hlower.trans hcount
      have heq : (v - u) / 16 * (X / Real.log X) = ((v - u) / 8 * X) / (Real.log X * 2) := by
        field_simp; ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    convert hfinal using 3

end GelfondSarnak.AutomaticOrbits
