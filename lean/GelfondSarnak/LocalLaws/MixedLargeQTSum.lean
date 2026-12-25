import GelfondSarnak.LocalLaws.MixedLargeQTCoef

/-!
# Mixed character bounds, case Q: summation over the slope tests

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q": "Summing over `O(Q^{30})` tests and using (`cllt:jointweight`)
also on the exceptions gives total failure mass `O(Q^{-10})`."

* `qtIdx`, `qtValid`, `qtPhase`: the finite family of the tests of `MixedQSlopeTests`
  (group `i`, height `1 ≤ h ≤ H_1`, frequencies `k, l`): the first test (`i = g`,
  `|h − h_*| ≤ 8`, `l = 0`, `1 ≤ |k| ≤ Q^{30}`) and the second test (all other pairs,
  `1 ≤ |k|, |l| ≤ Q^8`), with the phase `k Ω_i/Q^h + l Ω_g/T_*`;
* `qt_fail_le`: the union bound `1[some test fails] ≤ ∑_τ 1[τ valid, ‖phase_τ‖ < Q^{-40}]`;
* `qt_idx_card`: `#tests ≤ n_g H_1 ((2Q^{30}+1) + (2Q^8+1)^2)`;
* `qt_test_mass`: the Fejér bound `qt_fejer_mass` summed over the retained `y`;
* `qt_pairsum_bound`, `qt_count_shift`: bookkeeping for the pair counts.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration Polynomial

/-! ## 1. The family of tests -/

/-- The first test applies at `(i, h)`: `i = g` and `|h − h_*| ≤ 8`. -/
def qtFirst (sh : MixedQShape) (ε N : ℝ) (i : Fin sh.ng) (h : ℕ) : Prop :=
  i = sh.g₀ ∧ |(h : ℤ) - (mixedQHstar sh.q sh.s ε N : ℤ)| ≤ 8

/-- The finite index set of the slope tests: `(i, h, k, l)` with `1 ≤ h ≤ H_1`, and
`|k| ≤ Q^{30}, l = 0` or `|k|, |l| ≤ Q^8`. -/
def qtIdx (sh : MixedQShape) (ε N : ℝ) : Finset (Fin sh.ng × ℕ × ℤ × ℤ) :=
  (Finset.univ : Finset (Fin sh.ng)) ×ˢ
    ((Finset.Icc 1 (mixedQH1 sh.q sh.s ε N) ×ˢ
        Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 30)) ((mixedQRadix sh.q ε N : ℤ) ^ 30) ×ˢ
          ({0} : Finset ℤ)) ∪
      (Finset.Icc 1 (mixedQH1 sh.q sh.s ε N) ×ˢ
        Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 8)) ((mixedQRadix sh.q ε N : ℤ) ^ 8) ×ˢ
          Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 8)) ((mixedQRadix sh.q ε N : ℤ) ^ 8)))

/-- A test `(i, h, k, l)` that occurs in `MixedQSlopeTests`. -/
def qtValid (sh : MixedQShape) (ε N : ℝ) (τ : Fin sh.ng × ℕ × ℤ × ℤ) : Prop :=
  (qtFirst sh ε N τ.1 τ.2.1 ∧ τ.2.2.2 = 0 ∧ τ.2.2.1 ≠ 0 ∧
      |τ.2.2.1| ≤ (mixedQRadix sh.q ε N : ℤ) ^ 30) ∨
    (¬ qtFirst sh ε N τ.1 τ.2.1 ∧ τ.2.2.1 ≠ 0 ∧ τ.2.2.2 ≠ 0 ∧
      |τ.2.2.1| ≤ (mixedQRadix sh.q ε N : ℤ) ^ 8 ∧ |τ.2.2.2| ≤ (mixedQRadix sh.q ε N : ℤ) ^ 8)

/-- The phase `k Ω_i/Q^h + l Ω_g/T_*` of the test `(i, h, k, l)`. -/
def qtPhase (sh : MixedQShape) (ε N : ℝ) (Ω : Fin sh.ng → ℤ) (τ : Fin sh.ng × ℕ × ℤ × ℤ) :
    ℝ :=
  (τ.2.2.1 : ℝ) * (Ω τ.1 : ℝ) / (mixedQRadix sh.q ε N : ℝ) ^ τ.2.1 +
    (τ.2.2.2 : ℝ) * (Ω sh.g₀ : ℝ) / (mixedQTstar sh.q sh.s ε N : ℝ)

theorem qt_int_bound_of_real {k : ℤ} {Q : ℕ} {n : ℕ} (h1 : 1 ≤ |(k : ℝ)|)
    (h2 : |(k : ℝ)| ≤ (Q : ℝ) ^ n) : k ≠ 0 ∧ |k| ≤ (Q : ℤ) ^ n := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [h] at h1; simp at h1; linarith
  · have : ((|k| : ℤ) : ℝ) ≤ (((Q : ℤ) ^ n : ℤ) : ℝ) := by push_cast; exact h2
    exact_mod_cast this

open Classical in
/-- Paper: `cllt:mixed-tests`, case Q, the union bound over the slope tests: if some test of
`MixedQSlopeTests` fails, then some valid test of the finite family has phase within `Q^{-40}`
of an integer. -/
theorem qt_fail_le (sh : MixedQShape) (ε N : ℝ) (Ω : Fin sh.ng → ℤ) (w : ℝ) (hw : 0 ≤ w)
    (hQ : 1 ≤ (mixedQRadix sh.q ε N : ℝ)) :
    (if MixedQSlopeTests sh ε N Ω then 0 else w) ≤
      ∑ τ ∈ qtIdx sh ε N, (if qtValid sh ε N τ ∧
        distZ (qtPhase sh ε N Ω τ) < ((mixedQRadix sh.q ε N : ℝ) ^ 40)⁻¹ then w else 0) := by
  have hnn : ∀ τ ∈ qtIdx sh ε N, 0 ≤ (if qtValid sh ε N τ ∧
      distZ (qtPhase sh ε N Ω τ) < ((mixedQRadix sh.q ε N : ℝ) ^ 40)⁻¹ then w else 0) := by
    intro τ _; split_ifs <;> linarith
  by_cases hT : MixedQSlopeTests sh ε N Ω
  · rw [ite_eq_left hT]; exact Finset.sum_nonneg hnn
  rw [ite_eq_right hT]
  set Q : ℕ := mixedQRadix sh.q ε N with hQdef
  unfold MixedQSlopeTests at hT
  push Not at hT
  obtain ⟨i, h, h1, hH, hcase⟩ := hT
  -- find the failing test
  obtain ⟨τ, hτ, hval, hd⟩ : ∃ τ ∈ qtIdx sh ε N, qtValid sh ε N τ ∧
      distZ (qtPhase sh ε N Ω τ) < ((Q : ℝ) ^ 40)⁻¹ := by
    by_cases hC : i = sh.g₀ ∧ |(h : ℤ) - (mixedQHstar sh.q sh.s ε N : ℤ)| ≤ 8
    · by_cases hall : ∀ k : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ (Q : ℝ) ^ 30 →
          ((Q : ℝ) ^ 40)⁻¹ ≤ distZ ((k : ℝ) * (Ω i : ℝ) / (Q : ℝ) ^ h)
      · exfalso
        have := (hcase (fun _ => hall)).1 hC.1
        linarith [hC.2]
      push Not at hall
      obtain ⟨k, hk1, hk2, hk3⟩ := hall
      obtain ⟨hk0, hkQ⟩ := qt_int_bound_of_real hk1 hk2
      refine ⟨(i, h, k, 0), ?_, Or.inl ⟨hC, rfl, hk0, hkQ⟩, ?_⟩
      · unfold qtIdx
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
        exact ⟨⟨h1, hH⟩, ⟨(abs_le.1 hkQ).1, (abs_le.1 hkQ).2⟩, trivial⟩
      · unfold qtPhase; simpa using hk3
    · obtain ⟨_, k, l, hk1, hk2, hl1, hl2, hkl⟩ := hcase (fun hc => absurd hc hC)
      have hC' : ¬ qtFirst sh ε N i h := hC
      obtain ⟨hk0, hkQ⟩ := qt_int_bound_of_real hk1 hk2
      obtain ⟨hl0, hlQ⟩ := qt_int_bound_of_real hl1 hl2
      refine ⟨(i, h, k, l), ?_, Or.inr ⟨hC', hk0, hl0, hkQ, hlQ⟩, ?_⟩
      · unfold qtIdx
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
        simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨h1, hH⟩, ⟨(abs_le.1 hkQ).1, (abs_le.1 hkQ).2⟩,
          ⟨(abs_le.1 hlQ).1, (abs_le.1 hlQ).2⟩⟩
      · unfold qtPhase
        refine lt_of_lt_of_le hkl ?_
        rw [hQdef] at hQ ⊢
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hQ (by norm_num))
  refine le_trans ?_ (Finset.single_le_sum hnn hτ)
  rw [ite_eq_left ⟨hval, hd⟩]

/-- `#Icc (-K) K = 2K + 1`. -/
theorem qt_card_Icc_sym (K : ℕ) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = 2 * K + 1 := by
  rw [Int.card_Icc]
  have : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]; push_cast; ring

/-- Paper: `cllt:mixed-tests`, case Q: the number of tests,
`≤ n_g H_1 ((2Q^{30} + 1) + (2Q^8 + 1)^2)`. -/
theorem qt_idx_card (sh : MixedQShape) (ε N : ℝ) :
    ((qtIdx sh ε N).card : ℝ) ≤ sh.ng * mixedQH1 sh.q sh.s ε N *
      ((2 * (mixedQRadix sh.q ε N : ℝ) ^ 30 + 1) + (2 * (mixedQRadix sh.q ε N : ℝ) ^ 8 + 1) ^ 2) := by
  unfold qtIdx
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hu := Finset.card_union_le
    (Finset.Icc 1 (mixedQH1 sh.q sh.s ε N) ×ˢ
        Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 30)) ((mixedQRadix sh.q ε N : ℤ) ^ 30) ×ˢ
          ({0} : Finset ℤ))
    (Finset.Icc 1 (mixedQH1 sh.q sh.s ε N) ×ˢ
        Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 8)) ((mixedQRadix sh.q ε N : ℤ) ^ 8) ×ˢ
          Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 8)) ((mixedQRadix sh.q ε N : ℤ) ^ 8))
  simp only [Finset.card_product, Nat.card_Icc, Finset.card_singleton] at hu
  have hu' : (((Finset.Icc 1 (mixedQH1 sh.q sh.s ε N) ×ˢ
        Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 30)) ((mixedQRadix sh.q ε N : ℤ) ^ 30) ×ˢ
          ({0} : Finset ℤ)) ∪
      (Finset.Icc 1 (mixedQH1 sh.q sh.s ε N) ×ˢ
        Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 8)) ((mixedQRadix sh.q ε N : ℤ) ^ 8) ×ˢ
          Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 8)) ((mixedQRadix sh.q ε N : ℤ) ^ 8))).card
        : ℝ) ≤
      ((mixedQH1 sh.q sh.s ε N + 1 - 1) *
        ((Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 30)) ((mixedQRadix sh.q ε N : ℤ) ^ 30)).card *
          1) +
        (mixedQH1 sh.q sh.s ε N + 1 - 1) *
          ((Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 8)) ((mixedQRadix sh.q ε N : ℤ) ^ 8)).card *
            (Finset.Icc (-((mixedQRadix sh.q ε N : ℤ) ^ 8))
              ((mixedQRadix sh.q ε N : ℤ) ^ 8)).card) : ℕ) := by
    exact_mod_cast hu
  have h30 := qt_card_Icc_sym (mixedQRadix sh.q ε N ^ 30)
  have h8 := qt_card_Icc_sym (mixedQRadix sh.q ε N ^ 8)
  push_cast at h30 h8
  rw [Nat.add_sub_cancel] at hu'
  push_cast at hu'
  rw [h30, h8] at hu'
  push_cast
  calc (sh.ng : ℝ) * _ ≤ (sh.ng : ℝ) * (mixedQH1 sh.q sh.s ε N *
        ((2 * (mixedQRadix sh.q ε N : ℝ) ^ 30 + 1) * 1) + mixedQH1 sh.q sh.s ε N *
          ((2 * (mixedQRadix sh.q ε N : ℝ) ^ 8 + 1) * (2 * (mixedQRadix sh.q ε N : ℝ) ^ 8 + 1))) :=
        mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)
    _ = _ := by ring

/-! ## 2. The Fejér bound summed over the retained `y` -/

/-- Paper: `cllt:mixed-tests`, case Q, one test summed over the retained `y`: with
`β(y) M_b ∈ ℤ` and the mean property `cllt:jointweight` at every retained `y`,
`∑_{y, u} W(y,u) 1[‖uβ(y)‖ < η] ≤ U (4/A²) (∑_{j,j'<A} #{y : (j − j')β(y) ∈ ℤ} + A² ν #Gd)`. -/
theorem qt_test_mass {U A : ℕ} (hA : 1 ≤ A) {η ν : ℝ} (hAη : 2 * Real.pi * A * η ≤ 1)
    {Mb : ℕ} (Gd : Finset ℤ) (β : ℤ → ℚ) (hβ : ∀ y ∈ Gd, (β y * Mb).den = 1)
    (W : ℤ → ℤ → ℝ) (hW : ∀ y u, 0 ≤ W y u)
    (hmean : ∀ y ∈ Gd, ∀ γ : ℚ, (γ * Mb).den = 1 →
      ‖intervalMean 1 U (fun u => (W y u : ℂ) * eR ((u : ℝ) * γ)) -
        (if γ.den = 1 then 1 else 0)‖ ≤ ν) :
    ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
        (if distZ ((u : ℝ) * (β y : ℝ)) < η then W y u else 0) ≤
      U * (4 / (A : ℝ) ^ 2) * (∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
        ((Gd.filter (fun y => (((j : ℚ) - j') * β y).den = 1)).card : ℝ) +
          (A : ℝ) ^ 2 * ν * Gd.card) := by
  classical
  have h1 : ∀ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
      (if distZ ((u : ℝ) * (β y : ℝ)) < η then W y u else 0) ≤
      U * (4 / (A : ℝ) ^ 2) * ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
        ((if (((j : ℚ) - j') * β y).den = 1 then 1 else 0 : ℝ) + ν) :=
    fun y hy => qt_fejer_mass hA hAη (β y) (hβ y hy) (W y) (hW y) (hmean y hy)
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have e1 : ∀ j ∈ Finset.range A, ∑ y ∈ Gd, ∑ j' ∈ Finset.range A,
      ((if (((j : ℚ) - j') * β y).den = 1 then 1 else 0 : ℝ) + ν) =
      ∑ j' ∈ Finset.range A, (((Gd.filter (fun y => (((j : ℚ) - j') * β y).den = 1)).card : ℝ) +
        ν * Gd.card) := by
    intro j _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl e1]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- `∑_{j, j' < A} c(j, j') ≤ A Y + A² X` when `c(j, j) ≤ Y` and `c(j, j') ≤ X` for `j ≠ j'`. -/
theorem qt_pairsum_bound (A : ℕ) (c : ℕ → ℕ → ℝ) {X Y : ℝ} (hX : 0 ≤ X)
    (hdiag : ∀ j, c j j ≤ Y) (hoff : ∀ j j', j ≠ j' → c j j' ≤ X) :
    ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, c j j' ≤ A * Y + (A : ℝ) ^ 2 * X := by
  have hpt : ∀ j j', c j j' ≤ (if j = j' then Y else 0) + X := by
    intro j j'
    by_cases h : j = j'
    · subst h; rw [ite_eq_left rfl]; linarith [hdiag j]
    · rw [ite_eq_right h, zero_add]; exact hoff j j' h
  calc ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, c j j'
      ≤ ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, ((if j = j' then Y else 0) + X) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => hpt j j'
    _ = A * Y + (A : ℝ) ^ 2 * X := by
        have e1 : ∀ j ∈ Finset.range A,
            ∑ j' ∈ Finset.range A, ((if j = j' then Y else 0) + X) = Y + A * X := by
          intro j hj
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hj, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
        rw [Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Translation of the counted variable: `#{y ∈ G : p(y + x)} ≤ #{y' ∈ [Y + x, 2Y + x) : p(y')}`
for `G ⊆ [Y, 2Y)`. -/
theorem qt_count_shift (p : ℤ → Prop) [DecidablePred p] (Gd : Finset ℤ) (Y : ℕ)
    (hGd : Gd ⊆ Finset.Ico (Y : ℤ) (2 * Y)) (x : ℤ) :
    (Gd.filter (fun y => p (y + x))).card ≤
      ((Finset.Ico ((Y : ℤ) + x) ((Y : ℤ) + x + Y)).filter p).card := by
  refine Finset.card_le_card_of_injOn (fun y => y + x) ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    have := Finset.mem_Ico.1 (hGd hy1)
    refine ⟨Finset.mem_Ico.2 ⟨by linarith [this.1], by linarith [this.2]⟩, hy2⟩
  · intro y _ y' _ h
    simpa using h

end GelfondSarnak.LocalLaws
