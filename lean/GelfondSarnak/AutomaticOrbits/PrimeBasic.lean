import GelfondSarnak.AutomaticOrbits.OrbitNormalForm
import GelfondSarnak.PisotNumeration.CFOrbConst
import GelfondSarnak.PisotNumeration.CFPrmPrimeAvg
import GelfondSarnak.Automata.IntegerConversion

/-!
# Prime means, the shift level estimate and the uniform constant `c_x`

Paper, Theorem `thm:automatic-prime`, Corollary `cor:automatic-prime-rate` and their
proof in Appendix `integer-automata.tex` (§`b:orbit-points`, "Proof of Theorem
thm:automatic-prime and Corollary cor:automatic-prime-rate").

## The intermediate statement

* `PrimeShiftLevelStatement`: for one least-significant-first automaton with zero-step invariant
  output whose progression means all exist, and a nonconstant integer-valued `P` with positive
  leading coefficient, the normalized von Mangoldt sums
  `X⁻¹ ∑_{n ≤ X} Λ(n) a(P(n) + b)` at two scales `X ≤ X'` differ by `O(X^{−η})`, uniformly in
  shifts `0 ≤ b ≤ X^{B₀}`. In the paper this is the display
  `X⁻¹ ∑_{n ≤ X} Λ(n) a(P(n)+b) = c(b) + O(q^{−δl} + X^{−η₀}) + O(BR X^{−γ})` (GRH form) with
  `l ≍ log X`; it is proved in `PrimeLevel.lean` from `b:z1-comparison`, (P), `b:z1-pull` and
  Lemma `a:grh-progression`.

## Results of this file

* `smallReps_of_lsd`: Lemma `b:integer-conversion` for one zero-step invariant LSD output, on the
  orbit closure (`Automata.Automaton.small_representatives` plus density of the shift orbit).
* `chain_limit`: a function with `|F(X) − F(Y)| ≤ K X^{−η}` for `X ≤ Y ≤ X²` has a limit with
  rate `2K X^{−η}` (the chain `X, X², X⁴, …`).
* `primeCoordRate_of_level`: the constant `c_x` and the coordinate rate of Corollary
  `cor:automatic-prime-rate` for every point of the orbit closure, from the level estimate
  and small representatives.

Deviation from the paper's route (not from its statements): the paper defines `c(b)` through
`c_l(b)` and compares two representatives of the same prefix with (U) (`b:z1-local-ap`). Here
`c_x` is the limit of the normalized von Mangoldt sums of `x` itself; two scales `X ≤ X' ≤ X²`
are compared at one common small representative of the prefix of length `max_{n ≤ X'} P(n) + 1`
(`b:integer-conversion`), so (U) is not needed.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped BigOperators

/-- The von Mangoldt sum `∑_{1 ≤ n ≤ X} Λ(n) a(P(n) + b)` along a shifted polynomial. -/
def primeShiftSum (a : ℕ → ℂ) (P : Polynomial ℚ) (b : ℕ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * a ((intEval P n).toNat + b)

/-- The von Mangoldt sum `∑_{1 ≤ n ≤ X} Λ(n) x_{P(n)}` at a point `x`. -/
def primeCoordSum (x : ℕ → ℂ) (P : Polynomial ℚ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * x (intEval P n).toNat

/-- Paper: proof of `thm:automatic-prime` / `cor:automatic-prime-rate` (the display
`X⁻¹∑_{n≤X} Λ(n) a(P(n)+b) = c(b) + O(q^{−δl} + X^{−η₀}) + O(BRX^{−γ})`, uniformly over the
shifts `0 ≤ b ≪ X^s`, with `l ≍ log X`). For one least-significant-first automaton with zero-step
invariant output whose progression means all exist, nonconstant integer-valued `P` with positive
leading coefficient (nonnegative on the positive integers) and every shift exponent `B₀`, the
normalized von Mangoldt sums at two scales `2 ≤ X ≤ X' ≤ X²` differ by at most `K X^{−η}` for all
shifts `0 ≤ b ≤ X^{B₀}`. -/
def PrimeShiftLevelStatement : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S : Type) [Fintype S] [DecidableEq S] (M : Automaton q S)
    (o : S → ℂ), (∀ s : S, o (M.step ⟨0, by omega⟩ s) = o s) →
    (∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R, HasProgressionMean (M.lsdOutput hq o) R r) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ B₀ : ℝ, 0 < B₀ →
    ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ X' : ℝ, X ≤ X' → X' ≤ X ^ 2 →
      ∀ b : ℕ, (b : ℝ) ≤ X ^ B₀ →
      ‖primeShiftSum (M.lsdOutput hq o) P b X / X -
          primeShiftSum (M.lsdOutput hq o) P b X' / X'‖ ≤ K * X ^ (-η)

/-! ### Elementary bounds -/

/-- A polynomial grows at most like `c₁ n^s` on the positive integers. -/
theorem intEval_toNat_le (P : Polynomial ℚ) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ n : ℕ, 1 ≤ n →
      (((intEval P n).toNat : ℕ) : ℝ) ≤ c₁ * (n : ℝ) ^ P.natDegree := by
  set c₁ : ℝ := 1 + ∑ i ∈ Finset.range (P.natDegree + 1), |(P.coeff i : ℝ)| with hc₁
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |(P.coeff i : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨c₁, by linarith, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have heval : ((P.eval (n : ℚ) : ℚ) : ℝ) =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * (n : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  have hbound : ((P.eval (n : ℚ) : ℚ) : ℝ) ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (n : ℝ) ^ P.natDegree := by
    rw [heval, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (n : ℝ) ^ i ≤ (n : ℝ) ^ P.natDegree := pow_le_pow_right₀ hn1 hi'
    have hpos : 0 ≤ (n : ℝ) ^ i := by positivity
    calc (P.coeff i : ℝ) * (n : ℝ) ^ i ≤ |(P.coeff i : ℝ)| * (n : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hpos
      _ ≤ |(P.coeff i : ℝ)| * (n : ℝ) ^ P.natDegree :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  have hfloor : ((intEval P n : ℤ) : ℝ) ≤ ((P.eval (n : ℚ) : ℚ) : ℝ) := by
    unfold intEval
    exact_mod_cast Int.floor_le _
  have hpow0 : 0 ≤ (n : ℝ) ^ P.natDegree := by positivity
  rcases le_or_gt 0 (intEval P n) with h0 | h0
  · have hcast : (((intEval P n).toNat : ℕ) : ℝ) = ((intEval P n : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [hcast]
    calc ((intEval P n : ℤ) : ℝ) ≤ _ := hfloor.trans hbound
      _ ≤ c₁ * (n : ℝ) ^ P.natDegree := by
        apply mul_le_mul_of_nonneg_right _ hpow0
        linarith
  · rw [Int.toNat_of_nonpos h0.le]
    simp only [Nat.cast_zero]
    positivity

/-- The von Mangoldt mass up to `X` is at most `X log X`. -/
theorem sum_vonMangoldt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ (N : ℝ) * Real.log N := by
  calc ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log N := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := Finset.mem_Icc.mp hn
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        exact Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2)
    _ = (N : ℝ) * Real.log N := by simp

/-- A von Mangoldt sum of a function bounded by `A`. -/
theorem norm_mangoldt_sum_le (g : ℕ → ℂ) {A : ℝ} (hg : ∀ n, ‖g n‖ ≤ A) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ ≤
      A * ((N : ℝ) * Real.log N) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hg 0)
  calc ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, A * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg n) ArithmeticFunction.vonMangoldt_nonneg
    _ = A * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by rw [Finset.mul_sum]
    _ ≤ A * ((N : ℝ) * Real.log N) := mul_le_mul_of_nonneg_left (sum_vonMangoldt_le N) hA

/-! ### Small representatives on the orbit closure -/

/-- A one-sided sequence all of whose prefixes occur in `a` lies in the orbit closure (copied
from `PisotNumeration.cxtwo_mem_closure_of_prefix`). -/
theorem mem_cfOrbClosure_of_prefix {a y : ℕ → ℂ}
    (hy : ∀ N : ℕ, ∃ b : ℕ, ∀ i < N, y i = a (b + i)) : y ∈ cfOrbClosure a := by
  choose b hb using hy
  refine mem_closure_of_tendsto (f := fun N => cfOrbShift (b N) a) (b := atTop) ?_
    (Eventually.of_forall fun N => ⟨b N, rfl⟩)
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop i] with N hN
  exact (hb N i hN).symm

/-- The values of a least-significant-first output form a finite set. -/
theorem lsdOutput_range_finite {q : ℕ} {S : Type} [Fintype S] (M : Automaton q S) (hq : 2 ≤ q)
    (o : S → ℂ) : (Set.range (M.lsdOutput hq o)).Finite := by
  refine (Set.finite_range o).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, rfl⟩

/-- Paper: Lemma `b:integer-conversion` for one automatic sequence, on the orbit closure. Every
length-`H` factor of a point of the orbit closure of a zero-step invariant LSD output occurs in
the sequence at a position `b ≤ C H`. -/
theorem smallReps_of_lsd {q : ℕ} {S : Type} [Fintype S] (M : Automaton q S) (hq : 2 ≤ q)
    (o : S → ℂ) (hzero : ∀ s : S, o (M.step ⟨0, by omega⟩ s) = o s) :
    ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ x ∈ cfOrbClosure (M.lsdOutput hq o),
      ∃ b : ℕ, b ≤ C * H ∧ ∀ i < H, M.lsdOutput hq o (b + i) = x i := by
  have hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial) := by
    intro w
    rw [M.run_append, M.run_singleton]
    exact hzero _
  obtain ⟨C, hC⟩ := M.small_representatives hq o hpad
  refine ⟨C, fun H hH x hx => ?_⟩
  obtain ⟨m, hm⟩ := cfOrb_prefix (lsdOutput_range_finite M hq o) hx H
  obtain ⟨b, hb, hbeq⟩ := hC H m hH
  exact ⟨b, hb, fun i hi => (hbeq i hi).trans (hm i hi).symm⟩

/-! ### The chain `X, X², X⁴, …` -/

theorem rpow_neg_le_half {X X₀ η : ℝ} (hX₀ : 0 < X₀) (hη : 0 < η) (hhalf : X₀ ^ (-η) ≤ 1 / 2)
    (hX : X₀ ≤ X) : X ^ (-η) ≤ 1 / 2 :=
  (Real.rpow_le_rpow_of_nonpos hX₀ hX (by linarith)).trans hhalf

/-- The chain estimate: if `|F(X) − F(Y)| ≤ K X^{−η}` whenever `X₀ ≤ X ≤ Y ≤ X²`, then
`|F(X) − F(Y)| ≤ 2K X^{−η}` for all `X₀ ≤ X ≤ Y`. -/
theorem chain_bound {F : ℝ → ℂ} {X₀ K η : ℝ} (hX₀ : 1 < X₀) (hη : 0 < η) (hK : 0 ≤ K)
    (hhalf : X₀ ^ (-η) ≤ 1 / 2)
    (h : ∀ X : ℝ, X₀ ≤ X → ∀ Y : ℝ, X ≤ Y → Y ≤ X ^ 2 → ‖F X - F Y‖ ≤ K * X ^ (-η)) :
    ∀ X : ℝ, X₀ ≤ X → ∀ Y : ℝ, X ≤ Y → ‖F X - F Y‖ ≤ 2 * K * X ^ (-η) := by
  have hstep : ∀ k : ℕ, ∀ X : ℝ, X₀ ≤ X → ∀ Y : ℝ, X ≤ Y → Y ≤ X ^ (2 ^ k) →
      ‖F X - F Y‖ ≤ 2 * K * X ^ (-η) := by
    intro k
    induction k with
    | zero =>
        intro X hX Y hXY hY
        have hYX : Y = X := le_antisymm (by simpa using hY) hXY
        rw [hYX, sub_self, norm_zero]
        have : 0 ≤ X ^ (-η) := Real.rpow_nonneg (by linarith) _
        positivity
    | succ k ih =>
        intro X hX Y hXY hY
        have hX1 : 1 < X := lt_of_lt_of_le hX₀ hX
        by_cases hY2 : Y ≤ X ^ 2
        · have h1 := h X hX Y hXY hY2
          have : 0 ≤ K * X ^ (-η) := mul_nonneg hK (Real.rpow_nonneg (by linarith) _)
          linarith
        · push Not at hY2
          have hX2 : X₀ ≤ X ^ 2 := by nlinarith
          have hYk : Y ≤ (X ^ 2) ^ (2 ^ k) := by
            rw [← pow_mul, ← pow_succ']
            exact hY
          have h1 := h X hX (X ^ 2) (by nlinarith) le_rfl
          have h2 := ih (X ^ 2) hX2 Y hY2.le hYk
          have hX0 : 0 < X := by linarith
          have hsq : (X ^ 2) ^ (-η) = X ^ (-η) * X ^ (-η) := by
            rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
            congr 1
            push_cast
            ring
          have hhalfX := rpow_neg_le_half (by linarith) hη hhalf hX
          have hXpos : 0 ≤ X ^ (-η) := Real.rpow_nonneg hX0.le _
          calc ‖F X - F Y‖ = ‖(F X - F (X ^ 2)) + (F (X ^ 2) - F Y)‖ := by ring_nf
            _ ≤ ‖F X - F (X ^ 2)‖ + ‖F (X ^ 2) - F Y‖ := norm_add_le _ _
            _ ≤ K * X ^ (-η) + 2 * K * (X ^ 2) ^ (-η) := add_le_add h1 h2
            _ = K * X ^ (-η) + 2 * K * X ^ (-η) * X ^ (-η) := by rw [hsq]; ring
            _ ≤ K * X ^ (-η) + 2 * K * X ^ (-η) * (1 / 2) := by
                gcongr
            _ = 2 * K * X ^ (-η) := by ring
  intro X hX Y hXY
  have hX1 : 1 < X := lt_of_lt_of_le hX₀ hX
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hX1).eventually_ge_atTop Y |>.exists
  refine hstep k X hX Y hXY (hk.trans ?_)
  exact pow_le_pow_right₀ hX1.le (Nat.lt_two_pow_self).le

/-- The limit of the chain: a function with the chain estimate converges at `+∞`, with rate
`2K X^{−η}`. -/
theorem chain_limit {F : ℝ → ℂ} {X₀ K η : ℝ} (hX₀ : 1 < X₀) (hη : 0 < η) (hK : 0 ≤ K)
    (hhalf : X₀ ^ (-η) ≤ 1 / 2)
    (h : ∀ X : ℝ, X₀ ≤ X → ∀ Y : ℝ, X ≤ Y → Y ≤ X ^ 2 → ‖F X - F Y‖ ≤ K * X ^ (-η)) :
    ∃ c : ℂ, ∀ X : ℝ, X₀ ≤ X → ‖F X - c‖ ≤ 2 * K * X ^ (-η) := by
  have hb := chain_bound hX₀ hη hK hhalf h
  have hcauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have ht : Tendsto (fun X : ℝ => 2 * K * X ^ (-η)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hη).const_mul (2 * K)
      simpa using this
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max N X₀, fun n hn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt (hb (max N X₀) (le_max_right _ _) n hn) ?_
    exact hN _ (le_max_left _ _)
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, fun X hX => ?_⟩
  have hlim : Tendsto (fun Y => ‖F X - F Y‖) atTop (𝓝 ‖F X - c‖) :=
    (tendsto_const_nhds.sub hc).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop X] with Y hY
  exact hb X hX Y hY

/-! ### The coordinate rate from the level estimate -/

/-- Paper: proof of `thm:automatic-prime` / `cor:automatic-prime-rate`, the uniform limit
`c_x` ("take representatives of successively longer prefixes ... their constants are Cauchy,
uniformly in `x`"). From small representatives and the shift level estimate with exponent
`B₀ = 2 deg P + 2`, every point of the orbit closure has a constant `c_x` with
`|∑_{n ≤ X} Λ(n) x_{P(n)} − X c_x| ≤ K X^{1−η}` for `X ≥ 2`, uniformly in `x`. -/
theorem primeCoordRate_of_level (a : ℕ → ℂ) {A : ℝ} (hA : ∀ n, ‖a n‖ ≤ A)
    (hsmall : ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ x ∈ cfOrbClosure a,
      ∃ b : ℕ, b ≤ C * H ∧ ∀ i < H, a (b + i) = x i)
    (P : Polynomial ℚ)
    (hlevel : ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ X' : ℝ, X ≤ X' → X' ≤ X ^ 2 → ∀ b : ℕ,
      (b : ℝ) ≤ X ^ ((2 * P.natDegree + 2 : ℕ) : ℝ) →
      ‖primeShiftSum a P b X / X - primeShiftSum a P b X' / X'‖ ≤ K * X ^ (-η)) :
    ∃ c : (ℕ → ℂ) → ℂ, ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure a,
      ‖primeCoordSum x P X - (X : ℂ) * c x‖ ≤ K * X ^ (1 - η) := by
  obtain ⟨C, hC⟩ := hsmall
  obtain ⟨η, K, hη, hlev⟩ := hlevel
  obtain ⟨c₁, hc₁, hgrowth⟩ := intEval_toNat_le P
  set s := P.natDegree with hs
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hK0 : 0 ≤ K := by
    have h := hlev 2 le_rfl 2 le_rfl (by norm_num) 0 (by simp; positivity)
    have : 0 ≤ K * (2 : ℝ) ^ (-η) := (norm_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this (by positivity)
  -- the threshold
  set X₁ : ℝ := max 2 (max ((C : ℝ) * (c₁ + 1) + 1) ((2 : ℝ) ^ (1 / η))) with hX₁
  have hX₁2 : 2 ≤ X₁ := le_max_left _ _
  have hX₁C : (C : ℝ) * (c₁ + 1) + 1 ≤ X₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hX₁η : (2 : ℝ) ^ (1 / η) ≤ X₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hhalf : X₁ ^ (-η) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ X₁ ^ η := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]
        _ ≤ X₁ ^ η := Real.rpow_le_rpow (by positivity) hX₁η hη.le
    rw [Real.rpow_neg (by linarith)]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  -- the normalized sums
  let F : (ℕ → ℂ) → ℝ → ℂ := fun x X => primeCoordSum x P X / X
  have hstepF : ∀ x ∈ cfOrbClosure a, ∀ X : ℝ, X₁ ≤ X → ∀ Y : ℝ, X ≤ Y → Y ≤ X ^ 2 →
      ‖F x X - F x Y‖ ≤ K * X ^ (-η) := by
    intro x hx X hX Y hXY hY
    have hX2 : 2 ≤ X := hX₁2.trans hX
    have hX0 : 0 < X := by linarith
    -- the prefix length
    set L : ℕ := (Finset.Icc 1 ⌊Y⌋₊).sup (fun n => (intEval P n).toNat) + 1 with hL
    obtain ⟨b, hb, hbeq⟩ := hC L (by omega) x hx
    have hsumX : ∀ Z : ℝ, Z ≤ Y → primeCoordSum x P Z = primeShiftSum a P b Z := by
      intro Z hZ
      unfold primeCoordSum primeShiftSum
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      have hnY : n ∈ Finset.Icc 1 ⌊Y⌋₊ :=
        Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans (Nat.floor_le_floor hZ)⟩
      have hlt : (intEval P n).toNat < L := by
        have := Finset.le_sup (f := fun n => (intEval P n).toNat) hnY
        omega
      rw [add_comm, hbeq _ hlt]
    have hLbound : (L : ℝ) ≤ c₁ * X ^ (2 * s) + 1 := by
      have hsup : (((Finset.Icc 1 ⌊Y⌋₊).sup (fun n => (intEval P n).toNat) : ℕ) : ℝ) ≤
          c₁ * X ^ (2 * s) := by
        obtain ⟨n, hn, hmax⟩ | hempty := (Finset.Icc 1 ⌊Y⌋₊).eq_empty_or_nonempty.symm.imp
          (fun hne => Finset.exists_max_image _ (fun n => (intEval P n).toNat) hne) id
        · have hsupeq : (Finset.Icc 1 ⌊Y⌋₊).sup (fun n => (intEval P n).toNat) =
              (intEval P n).toNat :=
            le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun n => (intEval P n).toNat) hn)
          rw [hsupeq]
          have hn' := Finset.mem_Icc.mp hn
          have hnY : (n : ℝ) ≤ Y := (Nat.cast_le.mpr hn'.2).trans (Nat.floor_le (by linarith))
          refine (hgrowth n hn'.1).trans ?_
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          calc (n : ℝ) ^ s ≤ (X ^ 2) ^ s :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hnY.trans hY) s
            _ = X ^ (2 * s) := by rw [← pow_mul]
        · rw [hempty, Finset.sup_empty]
          have : (0 : ℝ) ≤ c₁ * X ^ (2 * s) := by positivity
          simpa using this
      rw [hL]
      push_cast
      linarith
    have hbB : (b : ℝ) ≤ X ^ ((2 * s + 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have hX1 : 1 ≤ X := by linarith
      have hpow1 : 1 ≤ X ^ (2 * s) := one_le_pow₀ hX1
      calc (b : ℝ) ≤ (C : ℝ) * L := by exact_mod_cast hb
        _ ≤ (C : ℝ) * (c₁ * X ^ (2 * s) + 1) :=
            mul_le_mul_of_nonneg_left hLbound (Nat.cast_nonneg _)
        _ ≤ (C : ℝ) * ((c₁ + 1) * X ^ (2 * s)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            nlinarith
        _ = ((C : ℝ) * (c₁ + 1)) * X ^ (2 * s) := by ring
        _ ≤ X ^ 2 * X ^ (2 * s) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith
        _ = X ^ (2 * s + 2) := by ring
    have h := hlev X hX2 Y hXY hY b hbB
    simp only [F]
    rwa [hsumX X hXY, hsumX Y le_rfl]
  -- the limits
  have hlim : ∀ x ∈ cfOrbClosure a, ∃ c : ℂ, ∀ X : ℝ, X₁ ≤ X → ‖F x X - c‖ ≤ 2 * K * X ^ (-η) :=
    fun x hx => chain_limit (by linarith) hη hK0 hhalf (hstepF x hx)
  let c : (ℕ → ℂ) → ℂ := fun x => if hx : x ∈ cfOrbClosure a then (hlim x hx).choose else 0
  have hc : ∀ x ∈ cfOrbClosure a, ∀ X : ℝ, X₁ ≤ X → ‖F x X - c x‖ ≤ 2 * K * X ^ (-η) := by
    intro x hx X hX
    simp only [c, dif_pos hx]
    exact (hlim x hx).choose_spec X hX
  -- a bound for `x` on the orbit closure
  have hxA : ∀ x ∈ cfOrbClosure a, ∀ i, ‖x i‖ ≤ A := by
    intro x hx i
    obtain ⟨b, hb, hbeq⟩ := hC (i + 1) (by omega) x hx
    rw [← hbeq i (by omega)]
    exact hA _
  have hcoord : ∀ x ∈ cfOrbClosure a, ∀ X : ℝ, 1 ≤ X →
      ‖primeCoordSum x P X‖ ≤ A * (X * Real.log X) := by
    intro x hx X hX1
    have hX : 0 ≤ X := by linarith
    refine (norm_mangoldt_sum_le (fun n => x (intEval P n).toNat) (fun n => hxA x hx _) _).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA0
    rcases Nat.eq_zero_or_pos ⌊X⌋₊ with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg hX (Real.log_nonneg hX1)
    · have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
      have hfl1 : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hpos
      have hlog : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log (by linarith) hfl
      have hlog0 : 0 ≤ Real.log ⌊X⌋₊ := Real.log_nonneg hfl1
      calc (⌊X⌋₊ : ℝ) * Real.log ⌊X⌋₊ ≤ X * Real.log ⌊X⌋₊ :=
            mul_le_mul_of_nonneg_right hfl hlog0
        _ ≤ X * Real.log X := mul_le_mul_of_nonneg_left hlog hX
  -- bound for the constant
  have hcbound : ∀ x ∈ cfOrbClosure a, ‖c x‖ ≤ A * Real.log X₁ + 2 * K := by
    intro x hx
    have h1 := hc x hx X₁ le_rfl
    have hX₁0 : 0 < X₁ := by linarith
    have hF : ‖F x X₁‖ ≤ A * Real.log X₁ := by
      simp only [F]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX₁0, div_le_iff₀ hX₁0]
      have := hcoord x hx X₁ (by linarith)
      linarith
    have hpow : X₁ ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc ‖c x‖ = ‖F x X₁ - (F x X₁ - c x)‖ := by ring_nf
      _ ≤ ‖F x X₁‖ + ‖F x X₁ - c x‖ := norm_sub_le _ _
      _ ≤ A * Real.log X₁ + 2 * K * X₁ ^ (-η) := add_le_add hF h1
      _ ≤ A * Real.log X₁ + 2 * K := by nlinarith
  -- the final constants
  set η' : ℝ := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  set E : ℝ := A * (X₁ * Real.log X₁) + X₁ * (A * Real.log X₁ + 2 * K) with hE
  refine ⟨c, η', max (2 * K) E, hη'0, fun X hX x hx => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hpow' : X ^ (1 - η) ≤ X ^ (1 - η') :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left η 1])
  have hpow1 : 1 ≤ X ^ (1 - η') :=
    Real.one_le_rpow hX1 (by linarith [min_le_right η 1])
  rcases le_or_gt X₁ X with hXX | hXX
  · have h1 := hc x hx X hXX
    have heq : primeCoordSum x P X - (X : ℂ) * c x = (X : ℂ) * (F x X - c x) := by
      simp only [F]
      have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
      field_simp
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0]
    calc X * ‖F x X - c x‖ ≤ X * (2 * K * X ^ (-η)) := mul_le_mul_of_nonneg_left h1 hX0.le
      _ = 2 * K * X ^ (1 - η) := by
          rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]; ring
      _ ≤ 2 * K * X ^ (1 - η') := mul_le_mul_of_nonneg_left hpow' (by positivity)
      _ ≤ max (2 * K) E * X ^ (1 - η') :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have hlogX : Real.log X ≤ Real.log X₁ := Real.log_le_log hX0 hXX.le
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have h1 : ‖primeCoordSum x P X‖ ≤ A * (X₁ * Real.log X₁) := by
      refine (hcoord x hx X hX1).trans ?_
      apply mul_le_mul_of_nonneg_left _ hA0
      exact mul_le_mul hXX.le hlogX hlog0 (by linarith)
    have h2 : ‖(X : ℂ) * c x‖ ≤ X₁ * (A * Real.log X₁ + 2 * K) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0]
      exact mul_le_mul hXX.le (hcbound x hx) (norm_nonneg _) (by linarith)
    have hE0 : 0 ≤ E := by
      have : 0 ≤ Real.log X₁ := Real.log_nonneg (by linarith)
      positivity
    calc ‖primeCoordSum x P X - (X : ℂ) * c x‖
        ≤ ‖primeCoordSum x P X‖ + ‖(X : ℂ) * c x‖ := norm_sub_le _ _
      _ ≤ E := by rw [hE]; exact add_le_add h1 h2
      _ ≤ max (2 * K) E := le_max_right _ _
      _ ≤ max (2 * K) E * X ^ (1 - η') := by
          have : 0 ≤ max (2 * K) E := le_max_of_le_right hE0
          nlinarith

end GelfondSarnak.AutomaticOrbits
