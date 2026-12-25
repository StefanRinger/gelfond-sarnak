import GelfondSarnak.PisotNumeration.CAperHigh
import GelfondSarnak.Morphic.PrimeTransfer

/-!
# Rational phases: periodic means (Paper, proof of `ccost:aperiodic-phase`, first case)

"If all positive-degree coefficients of `Q` are rational, the phase is periodic and the
assertion follows by subtracting progression prefix sums. Such a prefix error is uniformly
`o(X)` up to `X`: first discard prefixes below a fixed threshold."

* `caperR_interval_of_prefix`: prefix sums `o(N)` give interval sums `o(N)` uniformly over all
  intervals `[a, b] ⊆ [1, N]`;
* `caperR_periodic`: `e(Q(n))` is periodic in `n` when the positive-degree coefficients of `Q`
  are rational;
* `caperR_rational`: the first case of `ccost:aperiodic-phase` for a progression-aperiodic `u`
  (`Morphic.ProgressionAperiodic`, Paper `master:D`).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open Filter Topology Finset Polynomial GelfondSarnak.Morphic
open scoped BigOperators

noncomputable section

/-- An interval `[a, b]` with `a ≥ 1` as a difference of two prefixes. -/
theorem caperR_sum_Icc_eq (g : ℕ → ℂ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    ∑ n ∈ Finset.Icc a b, g n =
      ∑ n ∈ Finset.Icc 1 b, g n - ∑ n ∈ Finset.Icc 1 (a - 1), g n := by
  have e1 : Finset.Icc a b = Finset.Ioc (a - 1) b := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e1, Icc_one_eq_Ioc, Icc_one_eq_Ioc, ← Finset.sum_Ioc_consecutive g (Nat.zero_le (a - 1))
    (by omega : a - 1 ≤ b)]
  ring

/-- Prefix sums `o(N)` give interval sums `o(N)`, uniformly over the intervals of `[1, N]`. -/
theorem caperR_interval_of_prefix (g : ℕ → ℂ) {C : ℝ} (hgC : ∀ n, ‖g n‖ ≤ C)
    (ht : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → b ≤ N →
      ‖∑ n ∈ Finset.Icc a b, g n‖ ≤ ε * N := by
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hgC 0)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) (ε / 2) (by positivity))
  -- every prefix up to `N` is at most `(ε/2) N` for large `N`
  have hpre : ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, x ≤ N →
      ‖∑ n ∈ Finset.Icc 1 x, g n‖ ≤ ε / 2 * N := by
    filter_upwards [eventually_ge_atTop ⌈2 * x₀ * C / ε⌉₊] with N hN x hx
    have hN' : 2 * x₀ * C / ε ≤ N := (Nat.ceil_le.mp hN)
    have htriv : ‖∑ n ∈ Finset.Icc 1 x, g n‖ ≤ x * C := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.Icc 1 x, ‖g n‖ ≤ ∑ _n ∈ Finset.Icc 1 x, C :=
            Finset.sum_le_sum fun n _ => hgC n
        _ = x * C := by simp
    rcases Nat.lt_or_ge x x₀ with hlt | hge
    · have h1 : (x : ℝ) * C ≤ x₀ * C :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hC0
      have h2 : (x₀ : ℝ) * C ≤ ε / 2 * N := by
        rw [div_le_iff₀ hε] at hN'
        nlinarith
      linarith
    · rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp; positivity
      have hxr : (0 : ℝ) < x := by exact_mod_cast h0
      have h1 := hx₀ x hge
      rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hxr] at h1
      have : (x : ℝ) ≤ N := by exact_mod_cast hx
      nlinarith
  filter_upwards [hpre] with N hN a b ha hb
  rcases Nat.lt_or_ge b a with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  · rw [caperR_sum_Icc_eq g ha (by omega)]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hN b hb
    have h2 := hN (a - 1) (by omega)
    linarith

/-- Membership in a residue class `s < D`, in the two notations. -/
theorem caperR_modEq_iff {n s D : ℕ} (hs : s < D) :
    (n : ℤ) ≡ (s : ℤ) [ZMOD (D : ℤ)] ↔ n % D = s := by
  rw [Int.ModEq, ← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_eq_of_lt hs, Nat.cast_inj]

/-- If the positive-degree coefficients of `Q` are rational, `e(Q(n))` is periodic. -/
theorem caperR_periodic (Q : ℝ[X])
    (hrat : ∀ i, 1 ≤ i → i ≤ Q.natDegree → ∃ q : ℚ, Q.coeff i = q) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, e (Q.eval (n : ℝ)) = e (Q.eval ((n % D : ℕ) : ℝ)) := by
  choose! qf hqf using hrat
  set d := Q.natDegree with hd
  obtain ⟨D, hD0, hdvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i ∈ Finset.Ico 1 (d + 1), (qf i).den ∣ D :=
    ⟨∏ i ∈ Finset.Ico 1 (d + 1), (qf i).den, Finset.prod_pos fun i _ => (qf i).den_pos,
      fun i hi => Finset.dvd_prod_of_mem _ hi⟩
  refine ⟨D, hD0, fun n => ?_⟩
  have hshift : ∀ i ∈ Finset.range (d + 1), ∃ z : ℤ,
      Q.coeff i * ((D : ℝ) * ((n / D : ℕ) : ℝ) + ((n % D : ℕ) : ℝ)) ^ i =
        Q.coeff i * ((n % D : ℕ) : ℝ) ^ i + z := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact ⟨0, by subst h0; simp⟩
    · have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hqf i h0 hi']
      exact caperH_int_shift (hdvd i (Finset.mem_Ico.mpr ⟨h0, by omega⟩)) i _ _
  choose! z hz using hshift
  have hn : (n : ℝ) = (D : ℝ) * ((n / D : ℕ) : ℝ) + ((n % D : ℕ) : ℝ) := by
    have := Nat.div_add_mod n D
    exact_mod_cast this.symm
  rw [eval_eq_sum_range, eval_eq_sum_range, hn, ← hd, Finset.sum_congr rfl hz,
    Finset.sum_add_distrib]
  have : ∑ i ∈ Finset.range (d + 1), ((z i : ℤ) : ℝ) =
      ((∑ i ∈ Finset.range (d + 1), z i : ℤ) : ℝ) := by push_cast; rfl
  rw [this, e_add_int]

/-- Paper: proof of ccost:aperiodic-phase, rational case. If all positive-degree coefficients
of `Q` are rational and `u` is progression-aperiodic, then
`sup_{[a,b] ⊆ [1,N]} |∑_{n ∈ [a,b]} u(n) e(Q(n))| = o(N)`. -/
theorem caperR_rational {u : ℕ → ℂ} (hap : ProgressionAperiodic u) (Q : ℝ[X])
    (hrat : ∀ i, 1 ≤ i → i ≤ Q.natDegree → ∃ q : ℚ, Q.coeff i = q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → b ≤ N →
      ‖∑ n ∈ Finset.Icc a b, u n * e (Q.eval (n : ℝ))‖ ≤ ε * N := by
  intro ε hε
  obtain ⟨⟨C, hC⟩, hzero⟩ := hap
  obtain ⟨D, hD0, hper⟩ := caperR_periodic Q hrat
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  set g : ℕ → ℕ → ℂ := fun s n => if (n : ℤ) ≡ (s : ℤ) [ZMOD (D : ℤ)] then u n else 0 with hg
  have hcls : ∀ s ∈ Finset.range D, ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → b ≤ N →
      ‖∑ n ∈ Finset.Icc a b, g s n‖ ≤ ε / D * N := by
    intro s _
    refine caperR_interval_of_prefix (g s) (C := C) (fun n => ?_) ?_ (ε / D) (by positivity)
    · simp only [hg]
      split_ifs
      · exact hC n
      · rw [norm_zero]; exact (norm_nonneg _).trans (hC 0)
    · have := hzero D (by omega) s
      refine this.congr fun N => ?_
      rw [progressionSum, Finset.sum_filter]
  rw [← Filter.eventually_all_finset] at hcls
  filter_upwards [hcls] with N hN a b ha hb
  have hexp : ∀ n, u n * e (Q.eval (n : ℝ)) =
      ∑ s ∈ Finset.range D, e (Q.eval (s : ℝ)) * g s n := by
    intro n
    rw [Finset.sum_eq_single (n % D)]
    · rw [hper n]
      simp only [hg, (caperR_modEq_iff (Nat.mod_lt n hD0)).mpr rfl, ↓reduceIte]
      ring
    · intro s hs hne
      have hs' := Finset.mem_range.mp hs
      have : ¬ ((n : ℤ) ≡ (s : ℤ) [ZMOD (D : ℤ)]) := fun h =>
        hne ((caperR_modEq_iff hs').mp h).symm
      simp only [hg, this, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt n hD0)) h
  rw [Finset.sum_congr rfl fun n _ => hexp n, Finset.sum_comm]
  calc ‖∑ s ∈ Finset.range D, ∑ n ∈ Finset.Icc a b, e (Q.eval (s : ℝ)) * g s n‖
      ≤ ∑ s ∈ Finset.range D, ‖∑ n ∈ Finset.Icc a b, e (Q.eval (s : ℝ)) * g s n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.range D, ε / D * N := Finset.sum_le_sum fun s hs => by
        rw [← Finset.mul_sum, norm_mul, norm_e, one_mul]
        exact hN s hs a b ha hb
    _ = ε * N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

end

end GelfondSarnak.PisotNumeration
