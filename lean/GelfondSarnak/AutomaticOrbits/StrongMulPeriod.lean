import GelfondSarnak.AutomaticOrbits.StrongMulDigits
import GelfondSarnak.Automata.RationalPolynomialDenominator

/-!
# Periods, progressions, growth and level choice

Paper: proof of `b:z1-one-a` ("The coefficient depends only on `n mod Bq^l`", "sum on at most
`B(q−1)q^l` progressions", "choose `q^W` minimal above `max_{n ≤ X} P(n)`", "take
`l = ⌊θ log_q X⌋`").

* `smp_periodic`, `smp_mod_periodic`, `smp_zmod_periodic`: for integer-valued `P` there is a
  denominator `D ≥ 1` with `P(n + DL) ≡ P(n) (mod L)` for every `L` and every `n ≥ 0`.
* `smp_sum_periodic`: a periodic coefficient of modulus `≤ 1` costs the factor `R`.
* `smp_filter_zmod`, `smp_filter_modEq`: the residue filters `n % R = ρ` in the other forms.
* `smp_growth`: `P(n) ≤ C X^s` on `0 ≤ n ≤ X`.
* `smp_pow_above`: a power `q^W` above `M` with `q^W ≤ q (M + 1)`.
* `smp_level`: `q^l ≤ X^θ < q^{l+1}` and its consequence `(q^l)^{−σ} ≤ q^σ X^{−θσ}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.PisotNumeration

/-! ## Periodicity of integer-valued polynomials -/

/-- Paper: proof of `b:z1-pull` ("The exact input is periodic modulo `Bq^l` because
`F(n + Bq^l) ≡ F(n) mod Bq^l`"), for every modulus `L`. Origin: the evaluation step is copied
from `Automata.exists_integer_valued_polynomial_presentation`
(`Automata/RationalPolynomialDenominator.lean`). -/
theorem smp_periodic {P : Polynomial ℚ} (hP : IntegerValued P) :
    ∃ D : ℕ, 0 < D ∧ ∀ L n : ℕ, (L : ℤ) ∣ intEval P (n + D * L) - intEval P n := by
  obtain ⟨D, hD, F, hF⟩ := Automata.exists_positive_integer_polynomial_multiple P
  have hval : ∀ n : ℕ, (D : ℤ) * intEval P n = F.eval (n : ℤ) := by
    intro n
    obtain ⟨z, hz⟩ := hP n
    have hcast : ((intEval P n : ℤ) : ℚ) = P.eval (n : ℚ) := by
      rw [intEval, hz, Int.floor_intCast]
    have heval : ((F.eval (n : ℤ) : ℤ) : ℚ) = (D : ℚ) * P.eval (n : ℚ) := by
      calc
        _ = (F.map (Int.castRingHom ℚ)).eval (n : ℚ) := by
          symm
          simpa only [Int.coe_castRingHom, Int.cast_natCast] using
            Polynomial.eval_map_apply (p := F) (f := Int.castRingHom ℚ) (n : ℤ)
        _ = (Polynomial.C (D : ℚ) * P).eval (n : ℚ) := by rw [hF]
        _ = _ := by rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [← hcast] at heval
    exact_mod_cast heval.symm
  refine ⟨D, hD, fun L n => ?_⟩
  have hdiv : ((D * L : ℕ) : ℤ) ∣ F.eval ((n + D * L : ℕ) : ℤ) - F.eval (n : ℤ) := by
    have := Polynomial.sub_dvd_eval_sub ((n + D * L : ℕ) : ℤ) (n : ℤ) F
    simpa using this
  rw [← hval, ← hval, ← mul_sub] at hdiv
  have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  push_cast at hdiv
  exact (mul_dvd_mul_iff_left hD0).mp hdiv

/-- Iterated periodicity: `P(n) ≡ P(n mod DL) (mod L)`. -/
theorem smp_mod_periodic {P : Polynomial ℚ} {D : ℕ}
    (hD : ∀ L n : ℕ, (L : ℤ) ∣ intEval P (n + D * L) - intEval P n) (L n : ℕ) :
    (L : ℤ) ∣ intEval P n - intEval P (n % (D * L)) := by
  have hj : ∀ j r : ℕ, (L : ℤ) ∣ intEval P (r + D * L * j) - intEval P r := by
    intro j
    induction j with
    | zero => intro r; simp
    | succ j ih =>
      intro r
      have h1 := hD L (r + D * L * j)
      have h2 := ih r
      have he : r + D * L * j + D * L = r + D * L * (j + 1) := by ring
      rw [he] at h1
      have := dvd_add h1 h2
      simpa using this
  have := hj (n / (D * L)) (n % (D * L))
  rwa [Nat.mod_add_div] at this

/-- The residue of `P(n) + m` modulo `L` depends only on `n mod DL`. -/
theorem smp_zmod_periodic {P : Polynomial ℚ} {D : ℕ}
    (hD : ∀ L n : ℕ, (L : ℤ) ∣ intEval P (n + D * L) - intEval P n) (L : ℕ) (m : ℤ) (n : ℕ) :
    ((intEval P n + m : ℤ) : ZMod L) = ((intEval P (n % (D * L)) + m : ℤ) : ZMod L) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have := smp_mod_periodic hD L n
  have h : intEval P (n % (D * L)) + m - (intEval P n + m) =
      -(intEval P n - intEval P (n % (D * L))) := by ring
  rw [h]
  exact (dvd_neg).mpr this

/-! ## Periodic coefficients and progressions -/

/-- A coefficient periodic modulo `R` with modulus at most one costs the factor `R`. Origin:
the fibre argument of `aper_periodic_sum` (`AutomaticOrbits/AperiodicStructured.lean`). -/
theorem smp_sum_periodic (S : Finset ℕ) {R : ℕ} (hR : 0 < R) (c F : ℕ → ℂ)
    (hc : ∀ n, c n = c (n % R)) (hc1 : ∀ n, ‖c n‖ ≤ 1) {B : ℝ}
    (hB : ∀ ρ, ρ < R → ‖∑ n ∈ S.filter (fun n => n % R = ρ), F n‖ ≤ B) :
    ‖∑ n ∈ S, c n * F n‖ ≤ R * B := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range R)
    (g := fun n => n % R) (fun n _ => Finset.mem_range.mpr (Nat.mod_lt _ hR))
    (fun n => c n * F n)
  rw [← hfib]
  have hinner : ∀ ρ ∈ Finset.range R, ∑ n ∈ S.filter (fun n => n % R = ρ), c n * F n =
      c ρ * ∑ n ∈ S.filter (fun n => n % R = ρ), F n := by
    intro ρ hρ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnr : n % R = ρ := (Finset.mem_filter.mp hn).2
    rw [hc n, hnr]
  rw [Finset.sum_congr rfl hinner]
  calc _ ≤ ∑ ρ ∈ Finset.range R, ‖c ρ * ∑ n ∈ S.filter (fun n => n % R = ρ), F n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ρ ∈ Finset.range R, B := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [norm_mul]
        calc _ ≤ 1 * B := mul_le_mul (hc1 ρ) (hB ρ (Finset.mem_range.mp hρ)) (norm_nonneg _)
              zero_le_one
          _ = B := one_mul _
    _ = R * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem smp_filter_zmod (S : Finset ℕ) {R ρ : ℕ} (hρ : ρ < R) :
    S.filter (fun n => n % R = ρ) = S.filter (fun n : ℕ => (n : ZMod R) = (ρ : ZMod R)) := by
  apply Finset.filter_congr
  intro n _
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hρ]

theorem smp_filter_modEq (S : Finset ℕ) {R ρ : ℕ} (hρ : ρ < R) :
    S.filter (fun n => n % R = ρ) =
      S.filter (fun n : ℕ => Int.ModEq (R : ℤ) (n : ℤ) (ρ : ℤ)) := by
  apply Finset.filter_congr
  intro n _
  rw [Int.natCast_modEq_iff]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hρ]

/-! ## Growth and scales -/

/-- `P(n) ≤ C X^s` for `0 ≤ n ≤ X`, `X ≥ 1`. -/
theorem smp_growth (P : Polynomial ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (n : ℕ), 1 ≤ X → (n : ℝ) ≤ X →
      ((P.eval (n : ℚ) : ℚ) : ℝ) ≤ C * X ^ P.natDegree := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |((P.coeff i : ℚ) : ℝ)|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun X n hX hn => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) ^ i ≤ X ^ P.natDegree :=
    (pow_le_pow_left₀ hn0 hn i).trans (pow_le_pow_right₀ hX hi')
  calc ((P.coeff i : ℚ) : ℝ) * (n : ℝ) ^ i ≤ |((P.coeff i : ℚ) : ℝ)| * (n : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hn0 _)
    _ ≤ |((P.coeff i : ℚ) : ℝ)| * X ^ P.natDegree :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Paper: proof of `b:z1-one-a` ("choose `q^W` minimal above `max_{n ≤ X} P(n)`"): a power of
`q` above `M`, at most `q (M + 1)`. -/
theorem smp_pow_above {q : ℕ} (hq : 2 ≤ q) (M : ℕ) : ∃ W : ℕ, M < q ^ W ∧ q ^ W ≤ q * (M + 1) := by
  refine ⟨Nat.log q M + 1, Nat.lt_pow_succ_log_self (by omega) M, ?_⟩
  rw [pow_succ, mul_comm]
  apply Nat.mul_le_mul_left
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · subst h0; simp
  · exact (Nat.pow_log_le_self q hpos.ne').trans (Nat.le_succ M)

/-- Paper: proof of `b:z1-one-a` ("take `l = ⌊θ log_q X⌋`"): a level `l` with `q^l ≤ X^θ`,
whose savings `(q^l)^{−σ}` are at most `q^σ X^{−θσ}`. -/
theorem smp_level {q : ℕ} (hq : 2 ≤ q) {X θ : ℝ} (hX : 1 ≤ X) (hθ : 0 ≤ θ) :
    ∃ l : ℕ, (q : ℝ) ^ l ≤ X ^ θ ∧
      ∀ σ : ℝ, 0 ≤ σ → ((q : ℝ) ^ l) ^ (-σ) ≤ (q : ℝ) ^ σ * X ^ (-(θ * σ)) := by
  have hXθ : 1 ≤ X ^ θ := Real.one_le_rpow hX hθ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨l, hl1, hl2⟩ := exists_nat_pow_near hXθ hq1
  refine ⟨l, hl1, fun σ hσ => ?_⟩
  have hq0 : (0 : ℝ) < q := by linarith
  have hX0 : 0 < X := by linarith
  have hlow : X ^ θ / q ≤ (q : ℝ) ^ l := by
    rw [div_le_iff₀ hq0, ← pow_succ]; exact hl2.le
  have hpos : 0 < X ^ θ / q := by positivity
  calc ((q : ℝ) ^ l) ^ (-σ) ≤ (X ^ θ / q) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
    _ = (q : ℝ) ^ σ * X ^ (-(θ * σ)) := by
        rw [Real.div_rpow (by positivity) hq0.le, ← Real.rpow_mul hX0.le, Real.rpow_neg hq0.le]
        rw [show θ * -σ = -(θ * σ) by ring, div_eq_mul_inv, inv_inv, mul_comm]

/-- `X^{1−a} ≤ X^{1−η}` for `η ≤ a`, `X ≥ 1`. -/
theorem smp_rpow_mono {X a η : ℝ} (hX : 1 ≤ X) (hη : η ≤ a) : X ^ (1 - a) ≤ X ^ (1 - η) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

end GelfondSarnak.AutomaticOrbits
