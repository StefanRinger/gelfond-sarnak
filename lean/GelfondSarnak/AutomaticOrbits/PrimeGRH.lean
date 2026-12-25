import GelfondSarnak.AutomaticOrbits.PrimeSum
import GelfondSarnak.GRH.MangoldtProgressions
import GelfondSarnak.Automata.RationalPolynomialPullback

/-!
# Von Mangoldt sums of periodic sequences under GRH

Paper, proof of Theorem `thm:automatic-prime`, the step "Write `g` by residue classes and
apply Lemma `a:grh-progression` (with `Λ`) to each class with `R ≤ X^γ`; the classes with
`(r,R) > 1` contribute only prime powers dividing `R`."

* `periodic_mangoldt_sum_bound`: for `h` periodic modulo `R` on the positive integers and
  `|h| ≤ 1`, `∑_{n ≤ Y} Λ(n) h(n) = ⌊Y⌋ c_h + O(R Y^{1−γ})` for `R ≤ Y^γ`, with a constant
  `|c_h| ≤ 1` independent of `Y` (here `γ = 1/20000`, `GRH.progressionExponent`). The input is
  `GRH.progressionEstimate_of_GRH Unconditional.grhDirichlet`, which already covers the nonunit
  classes (main term zero there).
* `polynomial_residue_periodic`: the residues of the values `P(n) + b` of an integer-valued
  rational polynomial modulo `m` are periodic in `n ≥ 1` with period `d m`, `d` the
  denominator of `b:z1-pull` (`Automata.scaled_positive_residue_periodic`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace PrimeLevel

/-- Periodicity on the positive integers moves every positive `n` to the representative
`n mod R + R`. -/
theorem periodic_rep {h : ℕ → ℂ} {R : ℕ} (hR : 1 ≤ R)
    (hper : ∀ n, 1 ≤ n → h (n + R) = h n) : ∀ n, 1 ≤ n → h n = h (n % R + R) := by
  have hiter : ∀ j m, 1 ≤ m → h (m + R * j) = h m := by
    intro j
    induction j with
    | zero => intro m _; simp
    | succ j ih =>
        intro m hm
        rw [show m + R * (j + 1) = (m + R * j) + R by ring, hper _ (le_trans hm (Nat.le_add_right _ _)), ih m hm]
  intro n hn
  have hdiv := Nat.mod_add_div n R
  rcases Nat.eq_zero_or_pos (n / R) with hk | hk
  · rw [hk, mul_zero, add_zero] at hdiv
    rw [hper (n % R) (by omega), hdiv]
  · obtain ⟨k, hk'⟩ : ∃ k, n / R = k + 1 := ⟨n / R - 1, by omega⟩
    rw [hk'] at hdiv
    conv_lhs => rw [← hdiv]
    rw [show n % R + R * (k + 1) = (n % R + R) + R * k by ring]
    exact hiter k _ (by omega)

/-- The number of unit residues modulo `R` is `φ(R)`. -/
theorem card_filter_isUnit (R : ℕ) [NeZero R] :
    (Finset.univ.filter (fun r : ZMod R => IsUnit r)).card = Nat.totient R := by
  rw [← ZMod.card_units_eq_totient R, Fintype.card_congr ZMod.unitsEquivCoprime,
    Fintype.card_subtype]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_iff_coprime _ _

/-- Paper: proof of `thm:automatic-prime`, the residue-class step with Lemma
`a:grh-progression` (`Λ`, all classes). For `h` periodic modulo `R` on the positive integers
with `|h| ≤ 1` there is `c` with `|c| ≤ 1` and
`|∑_{n ≤ Y} Λ(n) h(n) − ⌊Y⌋ c| ≤ R · C Y^{1−γ}` whenever `R ≤ Y^γ`. -/
theorem periodic_mangoldt_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → ∀ h : ℕ → ℂ, (∀ n, ‖h n‖ ≤ 1) →
      (∀ n, 1 ≤ n → h (n + R) = h n) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ Y : ℝ, 2 ≤ Y → (R : ℝ) ≤ Y ^ GRH.progressionExponent →
        ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * h n -
            (⌊Y⌋₊ : ℂ) * c‖ ≤ R * (C * Y ^ (1 - GRH.progressionExponent)) := by
  obtain ⟨C, hC, hest⟩ := GRH.progressionEstimate_of_GRH Unconditional.grhDirichlet
  refine ⟨C, hC, ?_⟩
  intro R hR h hh hper
  have : NeZero R := ⟨by omega⟩
  set hr : ZMod R → ℂ := fun r => h (r.val + R) with hhr
  have hrep : ∀ n, 1 ≤ n → h n = hr (n : ZMod R) := by
    intro n hn
    simp only [hhr, ZMod.val_natCast]
    exact periodic_rep hR hper n hn
  have htot : (0 : ℝ) < Nat.totient R := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have htotC : (Nat.totient R : ℂ) ≠ 0 := by exact_mod_cast htot.ne'
  set c : ℂ := (∑ r : ZMod R, if IsUnit r then hr r else 0) / (Nat.totient R : ℂ) with hc
  refine ⟨c, ?_, ?_⟩
  · rw [hc, norm_div, Complex.norm_natCast, div_le_one htot]
    calc ‖∑ r : ZMod R, if IsUnit r then hr r else 0‖
        ≤ ∑ r : ZMod R, ‖if IsUnit r then hr r else 0‖ := norm_sum_le _ _
      _ ≤ ∑ r : ZMod R, (if IsUnit r then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs
          · exact hh _
          · simp
      _ = Nat.totient R := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_isUnit]
  · intro Y hY hRY
    set N := ⌊Y⌋₊ with hN
    have hNY : (N : ℝ) ≤ Y := Nat.floor_le (by linarith)
    have hsplit : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * h n =
        ∑ r : ZMod R, hr r * GRH.progressionSum .vonMangoldt 1 N R r := by
      rw [← Finset.sum_fiberwise (Finset.Icc 1 N) (fun n => (n : ZMod R))]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold GRH.progressionSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_filter] at hn
      rw [hrep n (Finset.mem_Icc.1 hn.1).1, hn.2]
      simp only [ArithmeticWeight.value]
      ring
    have hmain : (N : ℂ) * c = ∑ r : ZMod R, hr r * GRH.progressionMainTerm .vonMangoldt 1 N R r := by
      unfold GRH.progressionMainTerm
      simp only [true_and, Nat.card_Icc, add_tsub_cancel_right, hc]
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hsplit, hmain, ← Finset.sum_sub_distrib]
    calc ‖∑ r : ZMod R, (hr r * GRH.progressionSum .vonMangoldt 1 N R r -
          hr r * GRH.progressionMainTerm .vonMangoldt 1 N R r)‖
        ≤ ∑ r : ZMod R, ‖hr r * GRH.progressionSum .vonMangoldt 1 N R r -
          hr r * GRH.progressionMainTerm .vonMangoldt 1 N R r‖ := norm_sum_le _ _
      _ ≤ ∑ _r : ZMod R, C * Y ^ (1 - GRH.progressionExponent) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← mul_sub, norm_mul]
          have := hest Y hY R hR hRY r 1 N le_rfl hNY .vonMangoldt (Or.inr rfl)
          calc ‖hr r‖ * ‖GRH.progressionSum .vonMangoldt 1 N R r -
                GRH.progressionMainTerm .vonMangoldt 1 N R r‖
              ≤ 1 * (C * Y ^ (1 - GRH.progressionExponent)) :=
                mul_le_mul (hh _) this (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = R * (C * Y ^ (1 - GRH.progressionExponent)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Paper: `b:z1-pull` (periodicity part). The residues modulo `m` of the values `P(n) + b`
of an integer-valued rational polynomial are periodic on `n ≥ 1` with period `d m`. -/
theorem polynomial_residue_periodic (P : Polynomial ℚ) (hP : IntegerValued P) :
    ∃ d : ℕ, 0 < d ∧ ∀ (m : ℕ) (b : ℤ) (n : ℕ), 1 ≤ n →
      ((intEval P (n + d * m) + b : ℤ) : ZMod m) = ((intEval P n + b : ℤ) : ZMod m) := by
  have hint : IntegerValuedOnPositive P := fun n _ => by
    obtain ⟨z, hz⟩ := hP n
    exact ⟨z, hz.symm⟩
  obtain ⟨d, hd, Pz, -, hscaled⟩ := exists_integer_valued_polynomial_presentation P hint
  refine ⟨d, hd, fun m b n hn => ?_⟩
  have hper := scaled_positive_residue_periodic Pz d m hd (rationalPolynomialIntegerValue P)
    hscaled b (fun y => y = ((intEval P n + b : ℤ) : ZMod m))
  have h := hper (n - 1)
  simp only at h
  rw [show n - 1 + d * m + 1 = n + d * m by omega, show n - 1 + 1 = n by omega] at h
  exact h.mpr rfl

end PrimeLevel

end GelfondSarnak.AutomaticOrbits
