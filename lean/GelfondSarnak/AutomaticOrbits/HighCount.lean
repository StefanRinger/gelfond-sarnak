import GelfondSarnak.AutomaticOrbits.Statements
import GelfondSarnak.Automata.PolynomialLeadingApproximation
import GelfondSarnak.Automata.PolynomialMonotonicity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-!
# The high-digit count (Lemma `b:z1-high`)

Paper, Appendix `integer-automata.tex`, Lemma `b:z1-high` ("the high-digit window of `P(n)+b`
lies in a sparse set only rarely"):

"If `E` is a set of residues modulo `q^l`, the number of `n ≤ X` with
`⌊(P(n)+b)/q^{W−l}⌋ ∈ E` is `O(X(|E|/q^l + q^l/X)^{1/s} + q^l)`."

The proof here follows the paper's monotonicity argument in a rearranged form.  From some
`N₀` on, `P` is increasing and convex on the integers.  For `n ≥ N₀` the inputs with high
window `e ∈ E` lie between the first and the last such input, and `P` grows by less than
`q^{W−l}` between them.  Dropping the last input of every window, the remaining set `D'`
satisfies `∑_{n ∈ D'} (P(n+1) − P(n)) ≤ |E| q^{W−l}`; by convexity the left side is at least
`P(N₀ + |D'|) − P(N₀) ≫ |D'|^s` once `|D'|` is large.  With `q^W ≤ c₁X^s` this gives
`|D'| ≪ X (|E|/q^l)^{1/s} + 1`, a slightly stronger bound than the one stated.

Main result: `zOneHigh_holds : ZOneHighStatement`.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.Automata GelfondSarnak.PisotNumeration Polynomial

namespace HighCount

/-- The integer value of an integer-valued rational polynomial is its real value. -/
theorem intEval_cast_real {P : Polynomial ℚ} (hP : IntegerValued P) (n : ℕ) :
    ((intEval P n : ℤ) : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  obtain ⟨m, hm⟩ := hP n
  have h1 : intEval P n = m := by unfold intEval; rw [hm, Int.floor_intCast]
  rw [h1, Polynomial.eval_natCast_map, hm]
  simp

/-- A real polynomial with positive leading coefficient has eventually nonnegative second
derivative. -/
theorem eventually_second_derivative_nonneg (p : Polynomial ℝ) (hlc : 0 < p.leadingCoeff) :
    ∃ c : ℝ, ∀ x : ℝ, c ≤ x → 0 ≤ p.derivative.derivative.eval x := by
  by_cases h : 2 ≤ p.natDegree
  · have hlc2 : 0 < p.derivative.derivative.leadingCoeff := by
      rw [leadingCoeff_derivative, leadingCoeff_derivative, natDegree_derivative]
      have h1 : (0 : ℝ) < (p.natDegree : ℝ) := by
        exact_mod_cast (show 0 < p.natDegree by omega)
      have h2 : (0 : ℝ) < ((p.natDegree - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < p.natDegree - 1 by omega)
      positivity
    obtain ⟨c, hc⟩ := real_polynomial_eventually_positive _ hlc2
    exact ⟨c, fun x hx => (hc x hx).le⟩
  · have h0 : p.derivative.derivative = 0 := by
      rw [derivative_eq_zero, natDegree_derivative]
      omega
    exact ⟨0, fun x _ => by rw [h0, eval_zero]⟩

/-- From some `N₀ ≥ 1` on, a real polynomial of positive degree and positive leading
coefficient is increasing and convex on the integers. -/
theorem eventually_convex_increasing (p : Polynomial ℝ) (hdeg : 1 ≤ p.natDegree)
    (hlc : 0 < p.leadingCoeff) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (∀ n : ℕ, N₀ ≤ n → p.eval (n : ℝ) < p.eval ((n : ℝ) + 1)) ∧
      ∀ n : ℕ, N₀ ≤ n → p.eval ((n : ℝ) + 1) - p.eval (n : ℝ) ≤
        p.eval ((n : ℝ) + 2) - p.eval ((n : ℝ) + 1) := by
  obtain ⟨c₁, hc₁⟩ := real_polynomial_eventually_strictMono p hdeg hlc
  obtain ⟨c₂, hc₂⟩ := eventually_second_derivative_nonneg p hlc
  have hd : deriv (fun x => p.eval x) = fun x => p.derivative.eval x :=
    funext fun x => Polynomial.deriv p
  have hconv : ConvexOn ℝ (Set.Ici c₂) (fun x => p.eval x) := by
    refine convexOn_of_deriv2_nonneg' (convex_Ici c₂) p.differentiable.differentiableOn ?_ ?_
    · rw [hd]
      exact p.derivative.differentiable.differentiableOn
    · intro x hx
      have e : (deriv^[2] fun x => p.eval x) x = deriv (deriv fun x => p.eval x) x := rfl
      rw [e, hd, Polynomial.deriv]
      exact hc₂ x hx
  refine ⟨⌈max c₁ c₂⌉₊ + 1, by omega, fun n hn => ?_, fun n hn => ?_⟩
  · have hn' : max c₁ c₂ ≤ (n : ℝ) :=
      (Nat.le_ceil (max c₁ c₂)).trans (by exact_mod_cast (by omega : ⌈max c₁ c₂⌉₊ ≤ n))
    have h1 : c₁ ≤ (n : ℝ) := (le_max_left _ _).trans hn'
    exact hc₁ (Set.mem_Ici.2 h1) (Set.mem_Ici.2 (by linarith)) (by linarith)
  · have hn' : max c₁ c₂ ≤ (n : ℝ) :=
      (Nat.le_ceil (max c₁ c₂)).trans (by exact_mod_cast (by omega : ⌈max c₁ c₂⌉₊ ≤ n))
    have h2 : c₂ ≤ (n : ℝ) := (le_max_right _ _).trans hn'
    have := hconv.slope_mono_adjacent (x := (n : ℝ)) (y := (n : ℝ) + 1) (z := (n : ℝ) + 2)
      (Set.mem_Ici.2 h2) (Set.mem_Ici.2 (by linarith)) (by linarith) (by linarith)
    have e1 : (n : ℝ) + 1 - n = 1 := by ring
    have e2 : (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 := by ring
    rw [e1, e2, div_one, div_one] at this
    exact this

/-- Growth of a shifted polynomial: `P(N₀ + k) − P(N₀) ≥ (a/2) k^s` for all large `k`. -/
theorem eventually_shift_growth (p : Polynomial ℝ) (hdeg : 1 ≤ p.natDegree)
    (hlc : 0 < p.leadingCoeff) (N₀ : ℝ) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
      p.leadingCoeff / 2 * (k : ℝ) ^ p.natDegree ≤ p.eval (N₀ + k) - p.eval N₀ := by
  set pc := p.comp (X + C N₀) with hpc
  have hdc : pc.natDegree = p.natDegree := by rw [hpc, natDegree_comp, natDegree_X_add_C, mul_one]
  have hlcc : pc.leadingCoeff = p.leadingCoeff := by
    rw [hpc, leadingCoeff_comp (by rw [natDegree_X_add_C]; norm_num), leadingCoeff_X_add_C,
      one_pow, mul_one]
  obtain ⟨C, hC, happ⟩ := polynomial_leading_approximation pc (by rw [hdc]; exact hdeg)
  set a := p.leadingCoeff with ha
  set s := p.natDegree with hs
  refine ⟨⌈max 1 (max (4 * C / a) (4 * |p.eval N₀| / a))⌉₊, fun k hk => ?_⟩
  have hk' : max 1 (max (4 * C / a) (4 * |p.eval N₀| / a)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk1 : 1 ≤ (k : ℝ) := (le_max_left _ _).trans hk'
  have hkC : 4 * C / a ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk'
  have hkP : 4 * |p.eval N₀| / a ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk'
  have hk0 : (0 : ℝ) < k := by linarith
  have h := happ k k hk1 hk0.le le_rfl
  rw [hdc, hlcc, div_self hk0.ne', one_pow, mul_one] at h
  have heval : pc.eval (k : ℝ) = p.eval (N₀ + k) := by
    rw [hpc, eval_comp, eval_add, eval_X, eval_C, add_comm]
  have hks : 0 < (k : ℝ) ^ s := by positivity
  have h1 : a - C / k ≤ pc.eval (k : ℝ) / (k : ℝ) ^ s := by linarith [(abs_le.1 h).1]
  have h2 : C / k ≤ a / 4 := by
    rw [div_le_iff₀ hk0]
    have := (div_le_iff₀ hlc).1 hkC
    linarith
  have h3 : (3 * a / 4) * (k : ℝ) ^ s ≤ pc.eval (k : ℝ) := by
    have := (le_div_iff₀ hks).1 (show 3 * a / 4 ≤ pc.eval (k : ℝ) / (k : ℝ) ^ s by linarith)
    linarith
  have h4 : p.eval N₀ ≤ a / 4 * (k : ℝ) ^ s := by
    have hab : |p.eval N₀| ≤ a / 4 * k := by
      have := (div_le_iff₀ hlc).1 hkP
      linarith
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ s := le_self_pow₀ hk1 (by omega)
    have := mul_le_mul_of_nonneg_left hkk (by linarith : (0 : ℝ) ≤ a / 4)
    linarith [le_abs_self (p.eval N₀)]
  rw [← heval]
  linarith

/-- Rearrangement: for `Δ` nondecreasing from `N₀` on and `T ⊆ [N₀, ∞)`,
`∑_{j < |T|} Δ(N₀ + j) ≤ ∑_{n ∈ T} Δ(n)`. -/
theorem sum_initial_le (Δ : ℕ → ℝ) (N₀ : ℕ) (hmono : ∀ n, N₀ ≤ n → Δ n ≤ Δ (n + 1)) :
    ∀ T : Finset ℕ, (∀ n ∈ T, N₀ ≤ n) →
      ∑ j ∈ Finset.range T.card, Δ (N₀ + j) ≤ ∑ n ∈ T, Δ n := by
  have hmono' : ∀ m n, N₀ ≤ m → m ≤ n → Δ m ≤ Δ n := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hmn ih => exact ih.trans (hmono n (hm.trans hmn))
  intro T
  induction T using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a T hlt ih =>
    intro hT
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem haT, Finset.sum_range_succ, Finset.sum_insert haT]
    have ih' := ih (fun n hn => hT n (Finset.mem_insert_of_mem hn))
    have hcard : N₀ + T.card ≤ a := by
      have hsub : T ⊆ Finset.Ico N₀ a := fun n hn =>
        Finset.mem_Ico.2 ⟨hT n (Finset.mem_insert_of_mem hn), hlt n hn⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      have := hT a (Finset.mem_insert_self _ _)
      omega
    have := hmono' (N₀ + T.card) a (by omega) hcard
    linarith

/-- The block count behind Lemma `b:z1-high`, for an abstract increasing convex sequence
`f` (from `N₀` on) and natural values `y(n) = f(n) + β`: there is `k` with
`|A| ≤ N₀ + |E| + k` and `f(N₀ + k) − f(N₀) ≤ |E| h`. -/
theorem block_count (f : ℕ → ℝ) (N₀ : ℕ) (hinc : ∀ n, N₀ ≤ n → f n ≤ f (n + 1))
    (hconv : ∀ n, N₀ ≤ n → f (n + 1) - f n ≤ f (n + 2) - f (n + 1))
    (β : ℝ) (y : ℕ → ℕ) (h : ℕ) (hh : 0 < h) (E A : Finset ℕ)
    (hy : ∀ n ∈ A, (y n : ℝ) = f n + β) (hE : ∀ n ∈ A, y n / h ∈ E) :
    ∃ k : ℕ, (A.card : ℝ) ≤ N₀ + E.card + k ∧ f (N₀ + k) - f N₀ ≤ E.card * h := by
  classical
  set D := A.filter (fun n => N₀ ≤ n) with hDdef
  set D' := D.filter (fun n => ∃ m ∈ D, n < m ∧ y m / h = y n / h) with hD'def
  refine ⟨D'.card, ?_, ?_⟩
  · have h1 : (A.filter (fun n => ¬ N₀ ≤ n)).card ≤ N₀ := by
      calc (A.filter (fun n => ¬ N₀ ≤ n)).card ≤ (Finset.range N₀).card :=
            Finset.card_le_card (fun n hn => by
              rw [Finset.mem_filter] at hn
              exact Finset.mem_range.2 (by omega))
        _ = N₀ := Finset.card_range _
    have h2 : (D.filter (fun n => ¬ ∃ m ∈ D, n < m ∧ y m / h = y n / h)).card ≤ E.card := by
      apply Finset.card_le_card_of_injOn (fun n => y n / h)
      · intro n hn
        have hn' := Finset.mem_coe.1 hn
        rw [Finset.mem_filter, hDdef, Finset.mem_filter] at hn'
        exact hE n hn'.1.1
      · intro n hn m hm hnm
        have hn' := Finset.mem_coe.1 hn
        have hm' := Finset.mem_coe.1 hm
        rw [Finset.mem_filter] at hn' hm'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hn'.2 ⟨m, hm'.1, hlt, hnm.symm⟩
        · exact hm'.2 ⟨n, hn'.1, hlt, hnm⟩
    have e1 := Finset.card_filter_add_card_filter_not (s := A) (fun n => N₀ ≤ n)
    have e2 := Finset.card_filter_add_card_filter_not (s := D)
      (fun n => ∃ m ∈ D, n < m ∧ y m / h = y n / h)
    have : A.card ≤ N₀ + E.card + D'.card := by
      rw [← hDdef] at e1
      rw [← hD'def] at e2
      omega
    exact_mod_cast this
  · set Δ : ℕ → ℝ := fun n => f (n + 1) - f n with hΔ
    have hD'N : ∀ n ∈ D', N₀ ≤ n := fun n hn =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 hn).1).2
    have hΔmono : ∀ n, N₀ ≤ n → Δ n ≤ Δ (n + 1) := fun n hn => hconv n hn
    have hΔ0 : ∀ n, N₀ ≤ n → 0 ≤ Δ n := fun n hn => by
      simp only [hΔ]
      linarith [hinc n hn]
    have hlow := sum_initial_le Δ N₀ hΔmono D' hD'N
    have htel : ∑ j ∈ Finset.range D'.card, Δ (N₀ + j) = f (N₀ + D'.card) - f N₀ := by
      have := Finset.sum_range_sub (fun j => f (N₀ + j)) D'.card
      simp only [add_zero] at this
      rw [← this]
      rfl
    rw [htel] at hlow
    refine hlow.trans ?_
    -- the sum over `D'`, window by window
    have hmaps : ∀ n ∈ D', y n / h ∈ E := fun n hn =>
      hE n (Finset.mem_filter.1 (Finset.mem_filter.1 hn).1).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hblock : ∀ e ∈ E, ∑ n ∈ D'.filter (fun n => y n / h = e), Δ n ≤ (h : ℝ) := by
      intro e _
      by_cases hB : (D'.filter (fun n => y n / h = e)).Nonempty
      · set a := (D'.filter (fun n => y n / h = e)).min' hB with ha
        have haB : a ∈ D'.filter (fun n => y n / h = e) := Finset.min'_mem _ hB
        have haD' : a ∈ D' := (Finset.mem_filter.1 haB).1
        have haD : a ∈ D := (Finset.mem_filter.1 haD').1
        have hae : y a / h = e := (Finset.mem_filter.1 haB).2
        have hBf : (D.filter (fun n => y n / h = e)).Nonempty :=
          ⟨a, Finset.mem_filter.2 ⟨haD, hae⟩⟩
        set M := (D.filter (fun n => y n / h = e)).max' hBf with hM
        have hMB : M ∈ D.filter (fun n => y n / h = e) := Finset.max'_mem _ hBf
        have hMD : M ∈ D := (Finset.mem_filter.1 hMB).1
        have hMe : y M / h = e := (Finset.mem_filter.1 hMB).2
        have haN : N₀ ≤ a := hD'N a haD'
        have hsub : D'.filter (fun n => y n / h = e) ⊆ Finset.Ico a M := by
          intro n hn
          have hnB := hn
          rw [Finset.mem_filter] at hn
          have h1 : a ≤ n := Finset.min'_le _ _ hnB
          obtain ⟨m, hmD, hnm, hmn⟩ := (Finset.mem_filter.1 hn.1).2
          have hmB : m ∈ D.filter (fun n => y n / h = e) :=
            Finset.mem_filter.2 ⟨hmD, by rw [hmn]; exact hn.2⟩
          have h2 : m ≤ M := Finset.le_max' _ _ hmB
          exact Finset.mem_Ico.2 ⟨h1, by omega⟩
        have haM : a ≤ M := by
          have := Finset.mem_Ico.1 (hsub haB)
          omega
        calc ∑ n ∈ D'.filter (fun n => y n / h = e), Δ n ≤ ∑ n ∈ Finset.Ico a M, Δ n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
                hΔ0 i (haN.trans (Finset.mem_Ico.1 hi).1)
          _ = f M - f a := Finset.sum_Ico_sub f haM
          _ = (y M : ℝ) - y a := by
              rw [hy M (Finset.mem_filter.1 hMD).1, hy a (Finset.mem_filter.1 haD).1]
              ring
          _ ≤ h := by
              have h1 : y M < h * (y M / h + 1) := Nat.lt_mul_div_succ _ hh
              have h2 : y a / h * h ≤ y a := Nat.div_mul_le_self _ _
              rw [hMe] at h1
              rw [hae] at h2
              have h3 : y M < y a + h := by nlinarith
              have h4 : ((y M : ℕ) : ℝ) < (y a : ℝ) + h := by exact_mod_cast h3
              linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        rw [hB, Finset.sum_empty]
        exact Nat.cast_nonneg _
    calc ∑ e ∈ E, ∑ n ∈ D'.filter (fun n => y n / h = e), Δ n ≤ ∑ _e ∈ E, (h : ℝ) :=
          Finset.sum_le_sum hblock
      _ = E.card * h := by rw [Finset.sum_const, nsmul_eq_mul]

end HighCount

open HighCount

/-- Paper: Lemma `b:z1-high`. -/
theorem zOneHigh_holds : ZOneHighStatement := by
  intro q hq P hP hdeg hlc Cb c₁ _hCb hc₁
  set Pr := P.map (algebraMap ℚ ℝ) with hPr
  have hdegr : Pr.natDegree = P.natDegree := natDegree_map _
  have hlcr : Pr.leadingCoeff = algebraMap ℚ ℝ P.leadingCoeff := leadingCoeff_map _
  have hlcr0 : 0 < Pr.leadingCoeff := by
    rw [hlcr, eq_ratCast]
    exact_mod_cast hlc
  have hdeg' : 1 ≤ Pr.natDegree := by rw [hdegr]; exact hdeg
  obtain ⟨N₀, _hN₀1, hinc, hconv⟩ := eventually_convex_increasing Pr hdeg' hlcr0
  obtain ⟨k₁, hk₁⟩ := eventually_shift_growth Pr hdeg' hlcr0 (N₀ : ℝ)
  set s := P.natDegree with hs
  set a := Pr.leadingCoeff with ha
  have hs0 : s ≠ 0 := by omega
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  set c' : ℝ := (2 * c₁ / a) ^ ((s : ℝ)⁻¹) with hc'
  have hc'0 : 0 ≤ c' := Real.rpow_nonneg (by positivity) _
  refine ⟨N₀ + k₁ + 1 + c', ?_⟩
  intro X hX b _hb0 _hb W _hW hWc l hlW E hE
  have hq0 : 0 < q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  set h := q ^ (W - l) with hh
  have hh0 : 0 < h := pow_pos hq0 _
  set A := (Finset.Icc 1 ⌊X⌋₊).filter (fun n => 0 ≤ intEval P n + b ∧
    (intEval P n + b).toNat / q ^ (W - l) ∈ E) with hAdef
  have hy : ∀ n ∈ A, (((intEval P n + b).toNat : ℕ) : ℝ) = Pr.eval (n : ℝ) + (b : ℝ) := by
    intro n hn
    have h0 := (Finset.mem_filter.1 hn).2.1
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, Int.cast_add, intEval_cast_real hP n]
  have hEA : ∀ n ∈ A, (intEval P n + b).toNat / h ∈ E := fun n hn => (Finset.mem_filter.1 hn).2.2
  obtain ⟨k, hAk, hk⟩ := block_count (fun n : ℕ => Pr.eval (n : ℝ)) N₀
    (fun n hn => by push_cast; exact (hinc n hn).le)
    (fun n hn => by
      have := hconv n hn
      push_cast
      exact this)
    (b : ℝ) (fun n => (intEval P n + b).toNat) h hh0 E A hy hEA
  -- the size of `E` and the window length
  have hEcard : (E.card : ℝ) ≤ (q : ℝ) ^ l := by
    have := Finset.card_le_card hE
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hql : (0 : ℝ) < (q : ℝ) ^ l := by positivity
  have hhR : (h : ℝ) = (q : ℝ) ^ W / (q : ℝ) ^ l := by
    rw [hh, Nat.cast_pow, pow_sub₀ _ (by positivity) hlW, div_eq_mul_inv]
  have hX0 : 0 < X := by linarith
  -- the bound on `k`
  have hkb : (k : ℝ) ≤ k₁ + c' * (X * ((E.card : ℝ) / (q : ℝ) ^ l) ^ ((s : ℝ)⁻¹)) := by
    by_cases hkk : k < k₁
    · have : (k : ℝ) ≤ k₁ := by exact_mod_cast hkk.le
      have : 0 ≤ c' * (X * ((E.card : ℝ) / (q : ℝ) ^ l) ^ ((s : ℝ)⁻¹)) := by positivity
      linarith
    · have hg := hk₁ k (by omega)
      rw [hdegr] at hg
      have hk' : Pr.eval ((N₀ + k : ℕ) : ℝ) - Pr.eval (N₀ : ℝ) ≤ E.card * h := hk
      push_cast at hk'
      have h1 : a / 2 * (k : ℝ) ^ s ≤ E.card * h := hg.trans hk'
      have h2 : (E.card : ℝ) * h ≤ c₁ * X ^ s * ((E.card : ℝ) / (q : ℝ) ^ l) := by
        rw [hhR]
        have : (E.card : ℝ) * ((q : ℝ) ^ W / (q : ℝ) ^ l) =
            (q : ℝ) ^ W * ((E.card : ℝ) / (q : ℝ) ^ l) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hWc (by positivity)
      have h3 : (k : ℝ) ^ s ≤ 2 * c₁ / a * X ^ s * ((E.card : ℝ) / (q : ℝ) ^ l) := by
        calc (k : ℝ) ^ s = (2 / a) * (a / 2 * (k : ℝ) ^ s) := by field_simp
          _ ≤ (2 / a) * (c₁ * X ^ s * ((E.card : ℝ) / (q : ℝ) ^ l)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
          _ = 2 * c₁ / a * X ^ s * ((E.card : ℝ) / (q : ℝ) ^ l) := by ring
      have h4 := Real.rpow_le_rpow (by positivity) h3 (inv_nonneg.2 hsR.le)
      rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hs0] at h4
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.pow_rpow_inv_natCast hX0.le hs0] at h4
      have : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
      calc (k : ℝ) ≤ c' * X * ((E.card : ℝ) / (q : ℝ) ^ l) ^ ((s : ℝ)⁻¹) := h4
        _ ≤ k₁ + c' * (X * ((E.card : ℝ) / (q : ℝ) ^ l) ^ ((s : ℝ)⁻¹)) := by
          rw [mul_assoc]
          linarith
  -- the final combination
  set Z : ℝ := (E.card : ℝ) / (q : ℝ) ^ l + (q : ℝ) ^ l / X with hZ
  have hqX : 0 ≤ (q : ℝ) ^ l / X := by positivity
  have hZ1 : ((E.card : ℝ) / (q : ℝ) ^ l) ^ ((s : ℝ)⁻¹) ≤ Z ^ ((s : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) (by simp only [hZ]; linarith) (inv_nonneg.2 hsR.le)
  have hZ0 : 0 ≤ X * Z ^ ((s : ℝ)⁻¹) := by positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ l := one_le_pow₀ hqR
  have hcX : c' * (X * ((E.card : ℝ) / (q : ℝ) ^ l) ^ ((s : ℝ)⁻¹)) ≤
      c' * (X * Z ^ ((s : ℝ)⁻¹)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ1 hX0.le) hc'0
  have hN : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hk1 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
  have e : ((N₀ : ℝ) + k₁ + 1 + c') * (X * Z ^ ((s : ℝ)⁻¹) + (q : ℝ) ^ l) =
      c' * (X * Z ^ ((s : ℝ)⁻¹)) + ((N₀ : ℝ) + k₁ + 1) * (q : ℝ) ^ l +
        ((N₀ : ℝ) + k₁ + 1) * (X * Z ^ ((s : ℝ)⁻¹)) + c' * (q : ℝ) ^ l := by ring
  change (A.card : ℝ) ≤ ((N₀ : ℝ) + k₁ + 1 + c') * (X * Z ^ ((s : ℝ)⁻¹) + (q : ℝ) ^ l)
  rw [e]
  have f1 : ((N₀ : ℝ) + k₁) * 1 ≤ ((N₀ : ℝ) + k₁) * (q : ℝ) ^ l :=
    mul_le_mul_of_nonneg_left hq1 (by positivity)
  have f2 : 0 ≤ ((N₀ : ℝ) + k₁ + 1) * (X * Z ^ ((s : ℝ)⁻¹)) := by positivity
  have f3 : 0 ≤ c' * (q : ℝ) ^ l := by positivity
  linarith

end GelfondSarnak.AutomaticOrbits
