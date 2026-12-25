import GelfondSarnak.AutomaticOrbits.DilationF1Key
import GelfondSarnak.Automata.PrimePowerRoots

/-!
# The tested polynomial of `F1` and its prime-power root count

Paper, `appendices/integer-fixed.tex`: "the numerator of every tested phase is `u_0`
times the integer polynomial `G(x) = kΔ_{a,h}F_i'(x) + lΔ_*F_2'(x)`. […] We bound the valuation
of its highest nonzero coefficient independently of the origin. Indeed expand first in `n+x`. At a
positive degree `j` of `P` the corresponding coefficient is `j B [x^j]P (kΔ_{a,h}m_i^j+lΔ_*p^j)`.
Translation does not change the highest nonzero one. […] If `G` is constant this immediately gives
`v_{ℓ_0}(G) < (ρ/2)log_{ℓ_0}N`. Otherwise the prime-power count in §`b:prime-power-root-count` at
level `⌊(ρ/2)log_{ℓ_0} N⌋` excludes at most `O_s(N^{-ρ/(4s)})` of `x ∈ [Z]` per test, uniformly
in the origin."

Here `F = BP ∈ ℤ[X]` and, for multipliers `a`, `b` and integers `A = kΔ`, `B' = lΔ_*`, the tested
polynomial in `y = n + x` is the derivative of `A F(aX) + B' F(bX)` (`dilF1TestPoly`); its
degree-`i` coefficient is `(i+1) f_{i+1} (A a^{i+1} + B' b^{i+1})` (`dilF1TestPoly_coeff`).

* `dilF1_root_count`: for one test, if `μ_{j₁}` or `μ_s` is nonzero (two positive degrees of `F`),
  every nonzero `μ_j` has `ℓ`-part at most `Bμ` and every nonzero `j f_j` has `ℓ`-part at most
  `Cf`, then under `Cf Bμ ℓ^{(w-1)(s-1)} < ℓ^v` at most `s(Z/ℓ^w + 1)` of the `x < Z` have
  `ℓ^v ∣ G(n + x)` (`Automata.prime_power_root_interval_card_le`, any origin `n`).
* `dilF1_union_root_count`: the union over a finite family of tests.
-/

set_option autoImplicit false

noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets Transfer

/-- Paper: the tested polynomial `(A F(aX) + B F(bX))'` in the variable `n + x`. -/
def dilF1TestPoly (F : Polynomial ℤ) (a b : ℕ) (A B : ℤ) : Polynomial ℤ :=
  C A * derivative (F.comp (C (a : ℤ) * X)) + C B * derivative (F.comp (C (b : ℤ) * X))

/-- The value of the tested polynomial: `A a F'(a y) + B b F'(b y)`. -/
theorem dilF1TestPoly_eval (F : Polynomial ℤ) (a b : ℕ) (A B y : ℤ) :
    (dilF1TestPoly F a b A B).eval y =
      A * ((a : ℤ) * (derivative F).eval ((a : ℤ) * y)) +
        B * ((b : ℤ) * (derivative F).eval ((b : ℤ) * y)) := by
  simp only [dilF1TestPoly, derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X, mul_one, eval_add, eval_mul, eval_C, eval_comp, eval_X]

/-- Paper: "At a positive degree `j` of `P` the corresponding coefficient is
`j B [x^j]P (kΔ_{a,h}m_i^j+lΔ_*p^j)`". -/
theorem dilF1TestPoly_coeff (F : Polynomial ℤ) (a b : ℕ) (A B : ℤ) (i : ℕ) :
    (dilF1TestPoly F a b A B).coeff i =
      F.coeff (i + 1) * ((i : ℤ) + 1) * (A * (a : ℤ) ^ (i + 1) + B * (b : ℤ) ^ (i + 1)) := by
  simp only [dilF1TestPoly, coeff_add, coeff_C_mul, coeff_derivative, comp_C_mul_X_coeff]
  ring

/-- The tested polynomial has degree below `s = deg F`. -/
theorem dilF1TestPoly_natDegree_lt (F : Polynomial ℤ) {s : ℕ} (hF : F.natDegree = s)
    (hs : 1 ≤ s) (a b : ℕ) (A B : ℤ) : (dilF1TestPoly F a b A B).natDegree ≤ s - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [dilF1TestPoly_coeff, coeff_eq_zero_of_natDegree_lt (by
    rw [hF]; have : s - 1 < i := by exact_mod_cast hi
    omega), zero_mul, zero_mul]

/-- The `ℚ`-threshold of `Automata.prime_power_root_interval_card_le` from the natural
inequality `v + (w-1) d < h`. -/
theorem dilF1_threshold {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {c : ℤ} (hc : c ≠ 0)
    (height precision d : ℕ)
    (hlt : padicValInt ℓ c + (precision - 1) * d < height) :
    (ℓ : ℚ) ^ (-(height : ℤ)) / ((ℓ : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ d <
      padicNorm ℓ (c : ℚ) := by
  have hℓ1 : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by positivity
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  rw [padicNorm.eq_zpow_of_nonzero hcQ, padicValRat.of_int]
  have hlhs : (ℓ : ℚ) ^ (-(height : ℤ)) / ((ℓ : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ d =
      (ℓ : ℚ) ^ (-(height : ℤ) + ((precision - 1 : ℕ) : ℤ) * (d : ℤ)) := by
    rw [← zpow_natCast ((ℓ : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) d, ← zpow_mul,
      ← zpow_sub₀ hℓ0]
    congr 1
    ring
  rw [hlhs]
  apply zpow_lt_zpow_right₀ hℓ1
  have : ((padicValInt ℓ c : ℕ) : ℤ) + ((precision - 1 : ℕ) : ℤ) * (d : ℤ) < (height : ℤ) := by
    exact_mod_cast hlt
  linarith

/-- Paper: the prime-power root count for one test, uniformly in the origin `n`. -/
theorem dilF1_root_count {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (F : Polynomial ℤ) {s j₁ : ℕ}
    (hF : F.natDegree = s) (hj₁ : 1 ≤ j₁) (hj₁s : j₁ < s) (hFj : F.coeff j₁ ≠ 0)
    (hFs : F.coeff s ≠ 0) (a b : ℕ) (A B : ℤ)
    (hμ : A * (a : ℤ) ^ j₁ + B * (b : ℤ) ^ j₁ ≠ 0 ∨ A * (a : ℤ) ^ s + B * (b : ℤ) ^ s ≠ 0)
    (Bμ : ℝ) (hBμ : ∀ j, j ≤ s → A * (a : ℤ) ^ j + B * (b : ℤ) ^ j ≠ 0 →
      (ℓ : ℝ) ^ padicValInt ℓ (A * (a : ℤ) ^ j + B * (b : ℤ) ^ j) ≤ Bμ)
    (Cf : ℝ) (hCf : ∀ j, j ≤ s → F.coeff j * (j : ℤ) ≠ 0 →
      (ℓ : ℝ) ^ padicValInt ℓ (F.coeff j * (j : ℤ)) ≤ Cf)
    (height precision Z : ℕ) (hprec : 1 ≤ precision)
    (hthreshold : Cf * Bμ * (ℓ : ℝ) ^ ((precision - 1) * (s - 1)) < (ℓ : ℝ) ^ height)
    (n : ℤ) :
    Fintype.card {x : Fin Z // (ℓ : ℤ) ^ height ∣
        A * ((a : ℤ) * (derivative F).eval ((a : ℤ) * (n + (x.val : ℤ)))) +
          B * ((b : ℤ) * (derivative F).eval ((b : ℤ) * (n + (x.val : ℤ))))} ≤
      s * (Z / ℓ ^ precision + 1) := by
  have hs1 : 1 ≤ s := by omega
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  set H := dilF1TestPoly F a b A B with hHdef
  set G := H.comp (X + C n) with hGdef
  have hlin : (X + C n : Polynomial ℤ).natDegree = 1 := natDegree_X_add_C n
  have hGdeg : G.natDegree = H.natDegree := by rw [hGdef, natDegree_comp, hlin, mul_one]
  have hGlc : G.leadingCoeff = H.leadingCoeff := by
    rw [hGdef, leadingCoeff_comp (by rw [hlin]; norm_num), leadingCoeff_X_add_C, one_pow,
      mul_one]
  have hGeval : ∀ x : ℤ, G.eval x =
      A * ((a : ℤ) * (derivative F).eval ((a : ℤ) * (n + x))) +
        B * ((b : ℤ) * (derivative F).eval ((b : ℤ) * (n + x))) := by
    intro x
    rw [hGdef, eval_comp, eval_add, eval_X, eval_C, hHdef, dilF1TestPoly_eval, add_comm x n]
  -- `H ≠ 0`
  have hH0 : H ≠ 0 := by
    intro hzero
    rcases hμ with h | h
    · have hc := congrArg (fun P : Polynomial ℤ => P.coeff (j₁ - 1)) hzero
      simp only [hHdef, dilF1TestPoly_coeff, coeff_zero] at hc
      rw [show j₁ - 1 + 1 = j₁ by omega] at hc
      have : F.coeff j₁ * (((j₁ - 1 : ℕ) : ℤ) + 1) ≠ 0 :=
        mul_ne_zero hFj (by positivity)
      exact mul_ne_zero this h hc
    · have hc := congrArg (fun P : Polynomial ℤ => P.coeff (s - 1)) hzero
      simp only [hHdef, dilF1TestPoly_coeff, coeff_zero] at hc
      rw [show s - 1 + 1 = s by omega] at hc
      have : F.coeff s * (((s - 1 : ℕ) : ℤ) + 1) ≠ 0 :=
        mul_ne_zero hFs (by positivity)
      exact mul_ne_zero this h hc
  set d := H.natDegree with hddef
  have hds : d ≤ s - 1 := dilF1TestPoly_natDegree_lt F hF hs1 a b A B
  have hlc0 : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH0
  have hlcEq : H.leadingCoeff = (F.coeff (d + 1) * ((d + 1 : ℕ) : ℤ)) *
      (A * (a : ℤ) ^ (d + 1) + B * (b : ℤ) ^ (d + 1)) := by
    rw [leadingCoeff, ← hddef, hHdef, dilF1TestPoly_coeff]
    push_cast
    ring
  rw [hlcEq] at hlc0
  have hf0 := left_ne_zero_of_mul hlc0
  have hμ0 := right_ne_zero_of_mul hlc0
  have hvlc : padicValInt ℓ H.leadingCoeff =
      padicValInt ℓ (F.coeff (d + 1) * ((d + 1 : ℕ) : ℤ)) +
        padicValInt ℓ (A * (a : ℤ) ^ (d + 1) + B * (b : ℤ) ^ (d + 1)) := by
    rw [hlcEq, padicValInt.mul hf0 hμ0]
  -- the natural inequality behind the threshold
  have hnat : padicValInt ℓ H.leadingCoeff + (precision - 1) * d < height := by
    have hCf' := hCf (d + 1) (by omega) hf0
    have hBμ' := hBμ (d + 1) (by omega) hμ0
    have hpow : (ℓ : ℝ) ^ (padicValInt ℓ H.leadingCoeff + (precision - 1) * d) ≤
        Cf * Bμ * (ℓ : ℝ) ^ ((precision - 1) * (s - 1)) := by
      rw [pow_add, hvlc, pow_add]
      have h1 : (ℓ : ℝ) ^ ((precision - 1) * d) ≤ (ℓ : ℝ) ^ ((precision - 1) * (s - 1)) :=
        pow_le_pow_right₀ hℓ1.le (Nat.mul_le_mul_left _ hds)
      apply mul_le_mul (mul_le_mul hCf' hBμ' (by positivity)
        ((by positivity : (0 : ℝ) ≤ _).trans hCf')) h1 (by positivity)
      exact mul_nonneg ((by positivity : (0 : ℝ) ≤ _).trans hCf')
        ((by positivity : (0 : ℝ) ≤ _).trans hBμ')
    exact (pow_lt_pow_iff_right₀ hℓ1).mp (hpow.trans_lt hthreshold)
  have hthr := dilF1_threshold (c := H.leadingCoeff) (leadingCoeff_ne_zero.mpr hH0) height
    precision d hnat
  rw [← hGlc] at hthr
  have hthr' : (ℓ : ℚ) ^ (-(height : ℤ)) / ((ℓ : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^
      G.natDegree < padicNorm ℓ (G.leadingCoeff : ℚ) := by
    rw [hGdeg]; exact hthr
  have hcount := Automata.prime_power_root_interval_card_le G ℓ height precision Z hℓ.out hprec
    hthr'
  have hset : Fintype.card {x : Fin Z // (ℓ : ℤ) ^ height ∣
        A * ((a : ℤ) * (derivative F).eval ((a : ℤ) * (n + (x.val : ℤ)))) +
          B * ((b : ℤ) * (derivative F).eval ((b : ℤ) * (n + (x.val : ℤ))))} =
      Fintype.card {x : Fin Z // (ℓ : ℤ) ^ height ∣ G.eval (x.val : ℤ)} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun x => by rw [hGeval])
  rw [hset]
  refine hcount.trans (Nat.mul_le_mul_right _ ?_)
  rw [hGdeg]
  omega

/-- Paper: "excludes at most `O_s(N^{-ρ/(4s)})` of `x ∈ [Z]` per test": the union over a finite
family of tests. -/
theorem dilF1_union_root_count {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (F : Polynomial ℤ) {s j₁ : ℕ}
    (hF : F.natDegree = s) (hj₁ : 1 ≤ j₁) (hj₁s : j₁ < s) (hFj : F.coeff j₁ ≠ 0)
    (hFs : F.coeff s ≠ 0) {ι : Type*} (S : Finset ι) (valid : ι → Prop) (a b : ι → ℕ)
    (A B : ι → ℤ)
    (hμ : ∀ τ ∈ S, valid τ → A τ * (a τ : ℤ) ^ j₁ + B τ * (b τ : ℤ) ^ j₁ ≠ 0 ∨
      A τ * (a τ : ℤ) ^ s + B τ * (b τ : ℤ) ^ s ≠ 0)
    (Bμ : ℝ) (hBμ : ∀ τ ∈ S, valid τ → ∀ j, j ≤ s →
      A τ * (a τ : ℤ) ^ j + B τ * (b τ : ℤ) ^ j ≠ 0 →
      (ℓ : ℝ) ^ padicValInt ℓ (A τ * (a τ : ℤ) ^ j + B τ * (b τ : ℤ) ^ j) ≤ Bμ)
    (Cf : ℝ) (hCf : ∀ j, j ≤ s → F.coeff j * (j : ℤ) ≠ 0 →
      (ℓ : ℝ) ^ padicValInt ℓ (F.coeff j * (j : ℤ)) ≤ Cf)
    (height precision Z : ℕ) (hprec : 1 ≤ precision)
    (hthreshold : Cf * Bμ * (ℓ : ℝ) ^ ((precision - 1) * (s - 1)) < (ℓ : ℝ) ^ height)
    (n : ℤ) :
    (((Finset.univ : Finset (Fin Z)).filter (fun x => ∃ τ ∈ S, valid τ ∧
        (ℓ : ℤ) ^ height ∣
          A τ * ((a τ : ℤ) * (derivative F).eval ((a τ : ℤ) * (n + (x.val : ℤ)))) +
            B τ * ((b τ : ℤ) * (derivative F).eval ((b τ : ℤ) * (n + (x.val : ℤ)))))).card : ℝ) ≤
      (S.card : ℝ) * ((s : ℝ) * (((Z / ℓ ^ precision : ℕ) : ℝ) + 1)) := by
  let E : ι → Finset (Fin Z) := fun τ => (Finset.univ : Finset (Fin Z)).filter (fun x =>
    valid τ ∧ (ℓ : ℤ) ^ height ∣
      A τ * ((a τ : ℤ) * (derivative F).eval ((a τ : ℤ) * (n + (x.val : ℤ)))) +
        B τ * ((b τ : ℤ) * (derivative F).eval ((b τ : ℤ) * (n + (x.val : ℤ)))))
  have hsub : (Finset.univ : Finset (Fin Z)).filter (fun x => ∃ τ ∈ S, valid τ ∧
        (ℓ : ℤ) ^ height ∣
          A τ * ((a τ : ℤ) * (derivative F).eval ((a τ : ℤ) * (n + (x.val : ℤ)))) +
            B τ * ((b τ : ℤ) * (derivative F).eval ((b τ : ℤ) * (n + (x.val : ℤ))))) ⊆
      S.biUnion E := by
    intro x hx
    obtain ⟨τ, hτ, hv, hd⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hd⟩⟩
  have heach : ∀ τ ∈ S, ((E τ).card : ℝ) ≤ (s : ℝ) * (((Z / ℓ ^ precision : ℕ) : ℝ) + 1) := by
    intro τ hτ
    by_cases hv : valid τ
    · have hcard := dilF1_root_count F hF hj₁ hj₁s hFj hFs (a τ) (b τ) (A τ) (B τ)
        (hμ τ hτ hv) Bμ (hBμ τ hτ hv) Cf hCf height precision Z hprec hthreshold n
      have hE : (E τ).card = Fintype.card {x : Fin Z // (ℓ : ℤ) ^ height ∣
          A τ * ((a τ : ℤ) * (derivative F).eval ((a τ : ℤ) * (n + (x.val : ℤ)))) +
            B τ * ((b τ : ℤ) * (derivative F).eval ((b τ : ℤ) * (n + (x.val : ℤ))))} := by
        rw [Fintype.card_subtype]
        congr 1
        ext x
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hv]
      rw [hE]
      have : ((Fintype.card {x : Fin Z // (ℓ : ℤ) ^ height ∣
          A τ * ((a τ : ℤ) * (derivative F).eval ((a τ : ℤ) * (n + (x.val : ℤ)))) +
            B τ * ((b τ : ℤ) * (derivative F).eval ((b τ : ℤ) * (n + (x.val : ℤ))))} : ℕ) : ℝ) ≤
          ((s * (Z / ℓ ^ precision + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
      refine this.trans (le_of_eq ?_)
      push_cast
      ring
    · have hempty : E τ = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _ h
        exact hv h.1
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ ((S.biUnion E).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ τ ∈ S, ((E τ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _τ ∈ S, (s : ℝ) * (((Z / ℓ ^ precision : ℕ) : ℝ) + 1) := Finset.sum_le_sum heach
    _ = (S.card : ℝ) * ((s : ℝ) * (((Z / ℓ ^ precision : ℕ) : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end GelfondSarnak.AutomaticOrbits
