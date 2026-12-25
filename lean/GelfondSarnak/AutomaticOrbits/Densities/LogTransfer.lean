import GelfondSarnak.AutomaticOrbits.Densities.Sampling

/-!
# Logarithmic densities along regular samplings

For `cor:adm-densities` (i). Let `V` take values in `[0, 1]` and be a function of the top digits,
the length class and a residue class in the sense of `DigitCellApproximable`.

* `log_progression_mass`: for a regular sampling `y` of index `γ`, the weights `1 / (n + 1)` on
  the level `q ^ W ≤ y n < q ^ (W + 1)` give the progressions modulo `M` in `[q ^ W, b)` the mass
  `γ log (b / q ^ W) / M` up to `o(1)`.
* `logLevelSum_near_periodic`: the sum of `V (y n) / (n + 1)` over a level is, up to every `ε`,
  the product of `γ` and a sequence of fixed period in `W` that does not depend on the sampling.
* `log_transfer`: the logarithmic density of `V` exists, and the logarithmic density of
  `V (y n)` exists and has the same value for every regular sampling of index `γ ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset
open scoped BigOperators

/-! ### Harmonic sums -/

/-- Harmonic sums over `[A, B)` are logarithms up to `1 / A`. -/
theorem abs_harmonic_Ico_sub_log_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    |∑ n ∈ Ico A B, 1 / ((n : ℝ) + 1) - Real.log (B / A)| ≤ 1 / A := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hmain : 0 ≤ Real.log (B / A) - ∑ n ∈ Ico A B, 1 / ((n : ℝ) + 1) ∧
      Real.log (B / A) - ∑ n ∈ Ico A B, 1 / ((n : ℝ) + 1) ≤ 1 / A - 1 / B := by
    induction B, hAB using Nat.le_induction with
    | base => simp [hAr.ne']
    | succ B hB ih =>
      have hBr : (0 : ℝ) < B := by exact_mod_cast (hA.trans hB)
      have h1 : Real.log (((B + 1 : ℕ) : ℝ) / A) =
          Real.log (B / A) + Real.log (((B : ℝ) + 1) / B) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; push_cast; field_simp
      have h2 : Real.log (((B : ℝ) + 1) / B) ≤ 1 / B := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((B : ℝ) + 1) / B)
        have h3 : ((B : ℝ) + 1) / B - 1 = 1 / B := by field_simp; ring
        linarith
      have h4 : 1 / ((B : ℝ) + 1) ≤ Real.log (((B : ℝ) + 1) / B) := by
        have := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((B : ℝ) + 1) / B)
        have h3 : 1 - (((B : ℝ) + 1) / B)⁻¹ = 1 / ((B : ℝ) + 1) := by field_simp; ring
        linarith
      rw [sum_Ico_succ_top hB, h1]
      push_cast
      constructor <;> linarith [ih.1, ih.2]
  have hB0 : 0 ≤ 1 / (B : ℝ) := by positivity
  rw [abs_sub_comm, abs_of_nonneg hmain.1]
  linarith [hmain.2]

/-- The logarithm is Lipschitz with constant `1 / m` on `[m, ∞)`. -/
theorem abs_log_sub_log_le {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / m := by
  have hu0 : 0 < u := hm.trans_le hu
  have hv0 : 0 < v := hm.trans_le hv
  have key : ∀ a b : ℝ, 0 < a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb
    have hb0 : 0 < b := hm.trans_le hb
    rw [← Real.log_div ha.ne' hb0.ne']
    calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (a - b) / b := by field_simp
      _ ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
      _ ≤ |a - b| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hb
  rw [abs_le]
  constructor
  · have := key v u hv0 hu
    rw [abs_sub_comm] at this
    linarith
  · exact key u v hu0 hv

/-- If the partial sums `∑_{k < n} s k` are at most `ε n` for `n ≥ A`, then the sums of
`s n / (n + 1)` over `[A, B)` are at most `ε (2 + (B - A) / A)`. -/
theorem abs_log_weighted_sum_le {s : ℕ → ℝ} {ε : ℝ} {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B)
    (hs : ∀ n, A ≤ n → |∑ k ∈ range n, s k| ≤ ε * n) :
    |∑ n ∈ Ico A B, s n * (1 / ((n : ℝ) + 1))| ≤ ε * (2 + ((B : ℝ) - A) / A) := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hε : 0 ≤ ε := by
    have := (abs_nonneg _).trans (hs A le_rfl)
    exact nonneg_of_mul_nonneg_left this hAr
  set S : ℕ → ℝ := fun n => ∑ k ∈ range n, s k with hS
  have hident : ∑ n ∈ Ico A B, s n * (1 / ((n : ℝ) + 1)) =
      S B / B - S A / A + ∑ n ∈ Ico A B, S n / (n * ((n : ℝ) + 1)) := by
    clear hs
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ B hB ih =>
      have hBr : (0 : ℝ) < B := by exact_mod_cast (hA.trans hB)
      have h1 : S (B + 1) = S B + s B := sum_range_succ s B
      rw [sum_Ico_succ_top hB, sum_Ico_succ_top hB, ih, h1]
      push_cast
      field_simp
      ring
  have hquot : ∀ n, A ≤ n → |S n / n| ≤ ε := by
    intro n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast (hA.trans hn)
    rw [abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
    exact hs n hn
  have hsum : |∑ n ∈ Ico A B, S n / (n * ((n : ℝ) + 1))| ≤ ε * (((B : ℝ) - A) / A) := by
    calc _ ≤ ∑ n ∈ Ico A B, |S n / (n * ((n : ℝ) + 1))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Ico A B, ε * (1 / A) := by
          refine sum_le_sum fun n hn => ?_
          have hn' := (mem_Ico.mp hn).1
          have hnr : (0 : ℝ) < n := by exact_mod_cast (hA.trans hn')
          rw [← div_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
            div_eq_mul_one_div]
          refine mul_le_mul (hquot n hn') ?_ (by positivity) hε
          refine div_le_div_of_nonneg_left zero_le_one hAr ?_
          have : (A : ℝ) ≤ n := by exact_mod_cast hn'
          linarith
      _ = ε * (((B : ℝ) - A) / A) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hAB]; ring
  rw [hident]
  calc _ ≤ |S B / B - S A / A| + |∑ n ∈ Ico A B, S n / (n * ((n : ℝ) + 1))| := abs_add_le _ _
    _ ≤ (|S B / B| + |S A / A|) + ε * (((B : ℝ) - A) / A) := add_le_add (abs_sub _ _) hsum
    _ ≤ (ε + ε) + ε * (((B : ℝ) - A) / A) :=
        add_le_add (add_le_add (hquot B hAB) (hquot A le_rfl)) le_rfl
    _ = _ := by ring

/-! ### Logarithmic masses of progressions -/

/-- The function `b ↦ log⁺ (b / q ^ W)`. -/
def logProfile (q W b : ℕ) : ℝ := Real.log (((max b (q ^ W) : ℕ) : ℝ) / (q : ℝ) ^ W)

/-- The weights `1 / (n + 1)` on the indices with `q ^ W ≤ y n < q ^ (W + 1)` give the
progressions modulo `M` in `[0, b)` the mass `γ log⁺ (b / q ^ W) / M` up to `o(1)`. -/
theorem IsRegularSampling.log_progression_mass {q : ℕ} (hq : 2 ≤ q) {y Q : ℕ → ℕ} {γ : ℝ}
    (h : IsRegularSampling y Q γ) (hγ : 0 < γ) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, ∀ ρ < M, ∀ b ≤ q ^ (W + 1),
      |∑ i ∈ Ico (Q (q ^ W)) (Q (q ^ (W + 1))) with y i < b ∧ y i % M = ρ, 1 / ((i : ℝ) + 1) -
        γ * logProfile q W b / M| ≤ δ := by
  have hqpos : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hq1 : 1 < q := by omega
  set v : ℝ := (1 / (q : ℝ)) ^ γ with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos (by positivity) γ
  set η₁ : ℝ := min (v / 2) (δ * v / 16) with hη₁
  have hη₁pos : 0 < η₁ := lt_min (by positivity) (by positivity)
  set η₂ : ℝ := δ / (16 * (1 + 1 / v)) with hη₂
  have hη₂pos : 0 < η₂ := by positivity
  obtain ⟨C, hC, hbound⟩ := h.residue_count_bound hM hη₂pos
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hpowTop : Tendsto (fun W : ℕ => q ^ W) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq1
  have hpowTop' : Tendsto (fun W : ℕ => q ^ (W + 1)) atTop atTop :=
    hpowTop.comp (tendsto_add_atTop_nat 1)
  have hQtop : Tendsto (fun W : ℕ => (Q (q ^ W) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (h.tendsto_count.comp hpowTop)
  filter_upwards [hpowTop'.eventually (h.growth η₁ hη₁pos),
    hQtop.eventually (eventually_ge_atTop (C / η₂)),
    hQtop.eventually (eventually_ge_atTop (4 / δ)),
    hQtop.eventually (eventually_ge_atTop 1)] with W hg hA1 hA2 hA3 ρ hρ b hb
  set A := Q (q ^ W) with hAdef
  set Y := q ^ (W + 1) with hYdef
  set b' := max b (q ^ W) with hb'def
  set N := Q b' with hNdef
  have hWY : q ^ W ≤ Y := Nat.pow_le_pow_right hqpos (Nat.le_succ W)
  have hb'Y : b' ≤ Y := max_le hb hWY
  have hAN : A ≤ N := h.monotone_count (le_max_right _ _)
  have hNY : N ≤ Q Y := h.monotone_count hb'Y
  have hAr : (0 : ℝ) < A := by linarith
  have hA1' : 1 ≤ A := by exact_mod_cast hA3
  have hNr : (0 : ℝ) < N := by exact_mod_cast hA1'.trans hAN
  have hQYr : (0 : ℝ) < Q Y := by exact_mod_cast (hA1'.trans hAN).trans hNY
  have hYr : (0 : ℝ) < Y := by positivity
  have hWr : (0 : ℝ) < (q : ℝ) ^ W := by positivity
  -- the set of indices
  have hset : (Ico A (Q Y)).filter (fun i => y i < b ∧ y i % M = ρ) =
      (Ico A N).filter fun i => y i % M = ρ := by
    ext i
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, (h.lt_iff i b').mp (h3.trans_le (le_max_left _ _))⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      refine ⟨⟨h1, h2.trans_le hNY⟩, ?_, h4⟩
      have h5 : y i < b' := (h.lt_iff i b').mpr h2
      have h6 : ¬ y i < q ^ W := fun h7 => absurd ((h.lt_iff i _).mp h7) (not_lt.mpr h1)
      rcases lt_max_iff.mp h5 with h7 | h7
      · exact h7
      · exact absurd h7 h6
  -- equidistribution inside the level
  set s : ℕ → ℝ := fun n => (if y n % M = ρ then 1 else 0) - 1 / (M : ℝ) with hs
  have hpartial : ∀ n, A ≤ n → |∑ k ∈ range n, s k| ≤ 2 * η₂ * n := by
    intro n hn
    have h1 := hbound ρ hρ n
    have h2 : ∑ k ∈ range n, s k = (((range n).filter fun k => y k % M = ρ).card : ℝ) - n / M := by
      simp only [hs]
      rw [sum_sub_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul, mul_one_div]
    rw [h2]
    have h3 : (A : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ hη₂pos] at hA1
    nlinarith
  have hsplit : ∑ i ∈ Ico A N with y i % M = ρ, 1 / ((i : ℝ) + 1) =
      ∑ i ∈ Ico A N, s i * (1 / ((i : ℝ) + 1)) + (∑ i ∈ Ico A N, 1 / ((i : ℝ) + 1)) / M := by
    rw [sum_filter, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hs]
    by_cases hi : y i % M = ρ
    · rw [ite_eq_left_iff.mpr fun h => absurd hi h, ite_eq_left_iff.mpr fun h => absurd hi h]; ring
    · rw [ite_eq_right_iff.mpr fun h => absurd h hi, ite_eq_right_iff.mpr fun h => absurd h hi]
      ring
  -- growth
  have hvalA : (((q ^ W : ℕ) : ℝ) / (Y : ℕ)) ^ γ = v := by
    rw [hv]; congr 1
    rw [hYdef]; push_cast; rw [pow_succ]; field_simp
  have hgA := hg (q ^ W) hWY
  have hgN := hg b' hb'Y
  rw [hvalA] at hgA
  have hη₁v : η₁ ≤ v / 2 := min_le_left _ _
  have hη₁δ : η₁ ≤ δ * v / 16 := min_le_right _ _
  have hAv : v / 2 ≤ (A : ℝ) / Q Y := by linarith [(abs_le.mp hgA).1]
  have hratio : ((N : ℝ) - A) / A ≤ 2 / v := by
    have h1 : (Q Y : ℝ) / A ≤ 2 / v := by
      rw [div_le_div_iff₀ hAr hv0]
      rw [div_le_div_iff₀ (by norm_num) hQYr] at hAv
      linarith
    refine le_trans (div_le_div_of_nonneg_right ?_ hAr.le) h1
    have : (N : ℝ) ≤ Q Y := by exact_mod_cast hNY
    linarith
  have hfirst : |∑ i ∈ Ico A N, s i * (1 / ((i : ℝ) + 1))| ≤ δ / 4 := by
    refine (abs_log_weighted_sum_le hA1' hAN hpartial).trans ?_
    calc 2 * η₂ * (2 + ((N : ℝ) - A) / A) ≤ 2 * η₂ * (2 + 2 / v) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ / 4 := by rw [hη₂]; field_simp; ring
  have hharm := abs_harmonic_Ico_sub_log_le hA1' hAN
  have hinvA : 1 / (A : ℝ) ≤ δ / 4 := by
    rw [div_le_iff₀ hδ] at hA2
    rw [div_le_iff₀ hAr]; linarith
  -- the logarithm of the ratio
  have hwN : v ≤ ((b' : ℝ) / Y) ^ γ := by
    rw [← hvalA]
    refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hYr.le
  have hwN' : v / 2 ≤ (N : ℝ) / Q Y := by
    refine hAv.trans (div_le_div_of_nonneg_right ?_ hQYr.le)
    exact_mod_cast hAN
  have hb'r : (0 : ℝ) < b' := by
    have : 0 < b' := (pow_pos hqpos W).trans_le (le_max_right _ _)
    exact_mod_cast this
  have hlog : |Real.log (N / A) - γ * logProfile q W b| ≤ δ / 4 := by
    have hv2 : 0 < v / 2 := by positivity
    have hwge : v / 2 ≤ ((b' : ℝ) / Y) ^ γ := by linarith
    have h1 := abs_log_sub_log_le hv2 hwN' hwge
    have h2 := abs_log_sub_log_le hv2 hAv (by linarith : v / 2 ≤ v)
    have h3 : |(N : ℝ) / Q Y - ((b' : ℝ) / Y) ^ γ| / (v / 2) ≤ δ / 8 := by
      rw [div_le_iff₀ hv2]
      calc _ ≤ η₁ := hgN
        _ ≤ δ * v / 16 := hη₁δ
        _ = δ / 8 * (v / 2) := by ring
    have h4 : |(A : ℝ) / Q Y - v| / (v / 2) ≤ δ / 8 := by
      rw [div_le_iff₀ hv2]
      calc _ ≤ η₁ := hgA
        _ ≤ δ * v / 16 := hη₁δ
        _ = δ / 8 * (v / 2) := by ring
    have h5 : Real.log (N / A) = Real.log ((N : ℝ) / Q Y) - Real.log ((A : ℝ) / Q Y) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have h6 : γ * logProfile q W b = Real.log (((b' : ℝ) / Y) ^ γ) - Real.log v := by
      have h7 : logProfile q W b = Real.log ((b' : ℝ) / (q : ℝ) ^ W) := rfl
      rw [h7, ← hvalA, Real.log_rpow (by positivity), Real.log_rpow (by positivity), ← mul_sub,
        ← Real.log_div (by positivity) (by positivity)]
      congr 2
      rw [div_div_div_cancel_right₀ hYr.ne', Nat.cast_pow]
    rw [h5, h6]
    calc _ = |(Real.log ((N : ℝ) / Q Y) - Real.log (((b' : ℝ) / Y) ^ γ)) -
          (Real.log ((A : ℝ) / Q Y) - Real.log v)| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ δ / 8 + δ / 8 := add_le_add (h1.trans h3) (h2.trans h4)
      _ = δ / 4 := by ring
  rw [hset, hsplit]
  set X := ∑ i ∈ Ico A N, 1 / ((i : ℝ) + 1)
  have hsecond : |X / M - γ * logProfile q W b / M| ≤ δ / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
    have h1 : |X - γ * logProfile q W b| ≤ δ / 2 := by
      calc _ = |(X - Real.log (N / A)) + (Real.log (N / A) - γ * logProfile q W b)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ δ / 4 + δ / 4 := add_le_add (hharm.trans hinvA) hlog
        _ = δ / 2 := by ring
    nlinarith
  calc _ = |∑ i ∈ Ico A N, s i * (1 / ((i : ℝ) + 1)) +
        (X / M - γ * logProfile q W b / M)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ δ / 4 + δ / 2 := add_le_add hfirst hsecond
    _ ≤ δ := by linarith

/-! ### Sums over a level -/

/-- The logarithmically weighted sum of `V` over the indices with `q ^ W ≤ y n < q ^ (W + 1)`. -/
def logLevelSum (q : ℕ) (V : ℕ → ℝ) (y Q : ℕ → ℕ) (W : ℕ) : ℝ :=
  ∑ n ∈ Ico (Q (q ^ W)) (Q (q ^ (W + 1))), 1 / ((n : ℝ) + 1) * V (y n)

/-- The value of `logProfile` at the left end point of a cylinder. -/
theorem logProfile_mul_pow {q : ℕ} (hq : 0 < q) {B W : ℕ} (hB : B ≤ W + 1) (β : ℕ) :
    logProfile q W (β * q ^ (W + 1 - B)) = Real.log (max ((β : ℝ) * (q / (q : ℝ) ^ B)) 1) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ^ (W + 1 - B) = q / (q : ℝ) ^ B * (q : ℝ) ^ W := by
    rw [pow_sub₀ _ hqr.ne' hB, pow_succ]; field_simp
  unfold logProfile
  congr 1
  push_cast
  rw [h1, ← max_div_div_right (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ W), div_self (by positivity)]
  congr 1
  field_simp

/-- For `cor:adm-densities` (i): up to `ε`, the level sums of a regular sampling of index `γ` are
`γ` times a periodic sequence that is the same for all samplings. -/
theorem logLevelSum_near_periodic {q D : ℕ} (hq : 2 ≤ q) {V : ℕ → ℝ}
    (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1) (hcells : DigitCellApproximable q D V) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ → ℝ, Function.Periodic P D ∧ ∀ (y Q : ℕ → ℕ) (γ : ℝ), IsRegularSampling y Q γ →
      0 < γ → ∀ᶠ W : ℕ in atTop, |logLevelSum q V y Q W - γ * P W| ≤ (γ + 1) * ε := by
  have hqpos : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  obtain ⟨B, M, W₀, φ, E, hM, hBW₀, hB1, -, hE, hcard, hφ, hφper, hval⟩ :=
    hcells (ε / q) (by positivity)
  have hqBr : (0 : ℝ) < (q : ℝ) ^ B := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set ℓ : ℕ → ℝ := fun β => Real.log (max ((β : ℝ) * (q / (q : ℝ) ^ B)) 1) with hℓ
  have hℓstep : ∀ β : ℕ, ℓ (β + 1) - ℓ β ≤ q / (q : ℝ) ^ B := by
    intro β
    have h1 := (le_abs_self _).trans (abs_log_sub_log_le one_pos
      (le_max_right (((β + 1 : ℕ) : ℝ) * (q / (q : ℝ) ^ B)) 1)
      (le_max_right ((β : ℝ) * (q / (q : ℝ) ^ B)) 1))
    rw [div_one] at h1
    refine h1.trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
    rw [← sub_mul]
    push_cast
    rw [add_sub_cancel_left, one_mul, abs_of_pos (by positivity)]
  refine ⟨fun W => ∑ x ∈ range (q ^ B) ×ˢ range M,
    (if x ∈ E then 0 else φ (W + 1) x.1 x.2) * ((ℓ (x.1 + 1) - ℓ x.1) / M), ?_, ?_⟩
  · intro W
    refine sum_congr rfl fun x _ => ?_
    rw [show W + D + 1 = W + 1 + D by omega, hφper]
  intro y Q γ hy hγ
  set δ : ℝ := ε / (4 * ((q : ℝ) ^ B * M)) with hδdef
  have hδ : 0 < δ := by positivity
  filter_upwards [hy.log_progression_mass hq hγ hM hδ, eventually_ge_atTop W₀] with W hmass hW
  have hBW : B ≤ W + 1 := by omega
  have hpowW : q ^ B * q ^ (W + 1 - B) = q ^ (W + 1) := by rw [← pow_add, Nat.add_sub_of_le hBW]
  have hcell : ∀ j, j < q ^ B * q ^ (W + 1 - B) → (j / q ^ (W + 1 - B), j % M) ∉ E →
      V j = φ (W + 1) (j / q ^ (W + 1 - B)) (j % M) := by
    intro j hj hjE
    rw [hpowW] at hj
    exact hval (W + 1) (by omega) j hj hjE
  have h1 := cell_sum_approx_sampling hM (pow_pos hqpos (W + 1 - B)) (φ (W + 1)) E hE V hV
    (hφ (W + 1)) hcell (Ico (Q (q ^ W)) (Q (q ^ (W + 1)))) y
    (fun i hi => by rw [hpowW]; exact (hy.lt_iff i _).mpr (mem_Ico.mp hi).2)
    (fun i => 1 / ((i : ℝ) + 1)) (fun i => by positivity) (fun b => γ * logProfile q W b) δ
    (fun ρ hρ b hb => by rw [hpowW] at hb; exact hmass ρ hρ b hb)
  have hprof : ∀ β, logProfile q W (β * q ^ (W + 1 - B)) = ℓ β := logProfile_mul_pow hqpos hBW
  have h2 : cellSum (q ^ B) M (q ^ (W + 1 - B)) E (φ (W + 1)) (fun b => γ * logProfile q W b) =
      γ * ∑ x ∈ range (q ^ B) ×ˢ range M,
        (if x ∈ E then 0 else φ (W + 1) x.1 x.2) * ((ℓ (x.1 + 1) - ℓ x.1) / M) := by
    unfold cellSum
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [hprof]
    ring
  have h3 : badSum M (q ^ (W + 1 - B)) E (fun b => γ * logProfile q W b) ≤ γ * ε := by
    unfold badSum
    simp only [hprof]
    calc ∑ x ∈ E, (γ * ℓ (x.1 + 1) - γ * ℓ x.1) / M ≤
          ∑ _x ∈ E, γ * (q / (q : ℝ) ^ B) / M := by
          refine sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_ hMr.le
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (hℓstep x.1) hγ.le
      _ = E.card * (γ * (q / (q : ℝ) ^ B) / M) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ε / q * ((q : ℝ) ^ B * M) * (γ * (q / (q : ℝ) ^ B) / M) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = γ * ε := by field_simp
  have h4 : 4 * (((q ^ B : ℕ) : ℝ) * M) * δ = ε := by
    rw [hδdef]; push_cast; field_simp
  rw [h2, h4] at h1
  refine h1.trans ?_
  linarith

/-! ### The transfer theorem -/

/-- The identity is a regular sampling of index `1`. -/
theorem isRegularSampling_succ : IsRegularSampling (fun n => n + 1) (fun b => b - 1) 1 where
  lt_iff n b := by omega
  equidistributed M hM ρ hρ := by
    have h1 : ∀ N : ℕ, |(((range N).filter fun n => (n + 1) % M = ρ).card : ℝ) - N / M| ≤ 2 := by
      intro N
      have h2 := abs_residue_count_sub_le hM hρ N
      have h3 : ((range N).filter fun n => (n + 1) % M = ρ).card + (if 0 % M = ρ then 1 else 0) =
          ((range N).filter fun n => n % M = ρ).card + (if N % M = ρ then 1 else 0) := by
        rw [card_filter, card_filter, ← sum_range_succ (fun n => if n % M = ρ then 1 else 0),
          sum_range_succ' (fun n => if n % M = ρ then 1 else 0)]
      have h4 : |((if N % M = ρ then 1 else 0 : ℕ) : ℝ) - ((if 0 % M = ρ then 1 else 0 : ℕ) : ℝ)|
          ≤ 1 := by
        split_ifs <;> simp
      have h5 : (((range N).filter fun n => (n + 1) % M = ρ).card : ℝ) - N / M =
          ((((range N).filter fun n => n % M = ρ).card : ℝ) - N / M) +
          (((if N % M = ρ then 1 else 0 : ℕ) : ℝ) - ((if 0 % M = ρ then 1 else 0 : ℕ) : ℝ)) := by
        have h6 : (((range N).filter fun n => (n + 1) % M = ρ).card : ℝ) +
            ((if 0 % M = ρ then 1 else 0 : ℕ) : ℝ) =
            (((range N).filter fun n => n % M = ρ).card : ℝ) +
            ((if N % M = ρ then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast h3
        linarith
      rw [h5]
      exact (abs_add_le _ _).trans (by linarith)
    have hlim : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    rw [Real.norm_eq_abs, show (((range N).filter fun n => (n + 1) % M = ρ).card : ℝ) / N -
      1 / M = ((((range N).filter fun n => (n + 1) % M = ρ).card : ℝ) - N / M) / N by field_simp,
      abs_div, abs_of_pos hNr]
    exact div_le_div_of_nonneg_right (h1 N) hNr.le
  growth η hη := by
    have hlim : Tendsto (fun Y : ℕ => 1 / ((Y : ℝ) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℕ => (Y : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact h1.inv_tendsto_atTop.congr fun Y => by simp
    filter_upwards [hlim.eventually (ge_mem_nhds hη), eventually_ge_atTop 2] with Y hY hY2 b hb
    have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY2
    have hY1 : (0 : ℝ) < (Y : ℝ) - 1 := by linarith
    rw [Real.rpow_one, Nat.cast_sub (by omega : 1 ≤ Y), Nat.cast_one]
    refine le_trans ?_ hY
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simpa using hY1.le
    · have hbr : (b : ℝ) ≤ Y := by exact_mod_cast hb
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
      rw [Nat.cast_sub hb0, Nat.cast_one, show ((b : ℝ) - 1) / (Y - 1) - b / Y =
        -((Y - b) / Y * (1 / (Y - 1))) by field_simp; ring, abs_neg, abs_of_nonneg (by
          apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity))]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one (by linarith)]
      linarith

/-- For `cor:adm-densities` (i): the logarithmic mean of `V` along a regular sampling exists and
its value is the same for all regular samplings of positive index. -/
theorem log_transfer {q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D) {V : ℕ → ℝ}
    (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1) (hcells : DigitCellApproximable q D V) :
    ∃ d : ℝ, ∀ (y Q : ℕ → ℕ) (γ : ℝ), IsRegularSampling y Q γ → 0 < γ →
      Tendsto (fun N : ℕ => (∑ n ∈ range N, 1 / ((n : ℝ) + 1) * V (y n)) / Real.log N) atTop
        (𝓝 d) := by
  have hqpos : 0 < q := by omega
  have hq1 : 1 < q := by omega
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq1
  have hlogq : 0 < Real.log q := Real.log_pos hqr
  have hpowTop : Tendsto (fun W : ℕ => q ^ W) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq1
  set s₀ := logLevelSum q V (fun n => n + 1) (fun b => b - 1) with hs₀
  obtain ⟨m, hm⟩ : ∃ m : ℝ, Tendsto (fun N : ℕ => (∑ W ∈ range N, s₀ W) / (N : ℝ)) atTop
      (𝓝 m) := by
    refine exists_tendsto_cesaro_of_near_periodic hD fun ε hε => ?_
    obtain ⟨P, hP, hclose⟩ := logLevelSum_near_periodic hq hV hcells (ε := ε / 2) (by positivity)
    refine ⟨P, hP, (hclose _ _ 1 isRegularSampling_succ one_pos).mono fun W hW => ?_⟩
    rw [one_mul] at hW
    linarith
  refine ⟨m / Real.log q, fun y Q γ hy hγ => ?_⟩
  -- the level sums along the sampling
  set s := logLevelSum q V y Q with hs
  have hces : Tendsto (fun N : ℕ => (∑ W ∈ range N, s W) / (N : ℝ)) atTop (𝓝 (γ * m)) := by
    have hzero : Tendsto (fun N : ℕ => (∑ W ∈ range N, s W) / (N : ℝ) -
        (∑ W ∈ range N, γ * s₀ W) / (N : ℝ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨P, -, hclose⟩ := logLevelSum_near_periodic hq hV hcells
        (ε := ε / (4 * (3 * γ + 1))) (by positivity)
      have h1 : ∀ᶠ W in atTop, |s W - γ * s₀ W| ≤ ε / 4 := by
        filter_upwards [hclose y Q γ hy hγ, hclose _ _ 1 isRegularSampling_succ one_pos]
          with W h2 h3
        rw [one_mul] at h3
        have h4 : s W - γ * s₀ W = (s W - γ * P W) - γ * (s₀ W - P W) := by ring
        rw [h4]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hγ]
        have h5 := mul_le_mul_of_nonneg_left h3 hγ.le
        calc _ ≤ (γ + 1) * (ε / (4 * (3 * γ + 1))) +
              γ * ((1 + 1) * (ε / (4 * (3 * γ + 1)))) := add_le_add h2 h5
          _ = ε / 4 := by field_simp; ring
      filter_upwards [eventually_cesaro_close (by positivity) h1] with N hN
      rw [Real.dist_eq, sub_zero]
      linarith
    have hscaled : Tendsto (fun N : ℕ => (∑ W ∈ range N, γ * s₀ W) / (N : ℝ)) atTop
        (𝓝 (γ * m)) := by
      refine (hm.const_mul γ).congr fun N => ?_
      rw [← mul_sum]; ring
    simpa using hzero.add hscaled
  -- partial sums at the ends of the levels
  set T : ℕ → ℝ := fun N => ∑ n ∈ range N, 1 / ((n : ℝ) + 1) * V (y n) with hT
  have hTmono : Monotone T := by
    intro a b hab
    exact sum_le_sum_of_subset_of_nonneg (range_mono hab)
      fun n _ _ => mul_nonneg (by positivity) (hV _).1
  have hTnonneg : ∀ N, 0 ≤ T N := fun N =>
    sum_nonneg fun n _ => mul_nonneg (by positivity) (hV _).1
  have hTlevels : ∀ K : ℕ, T (Q (q ^ K)) = T (Q (q ^ 0)) + ∑ W ∈ range K, s W := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have h1 := sum_range_add_sum_Ico (fun n => 1 / ((n : ℝ) + 1) * V (y n))
        (hy.monotone_count (Nat.pow_le_pow_right hqpos (Nat.le_succ K)))
      rw [sum_range_succ, ← add_assoc, ← ih]
      exact h1.symm
  have hTlim : Tendsto (fun K : ℕ => T (Q (q ^ K)) / K) atTop (𝓝 (γ * m)) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (T (Q (q ^ 0)))).add hces
    rw [zero_add] at h1
    refine h1.congr fun K => ?_
    rw [hTlevels K]; ring
  -- the logarithms of the counting function
  have hQpow : Tendsto (fun K : ℕ => Q (q ^ K)) atTop atTop := hy.tendsto_count.comp hpowTop
  have hstep : Tendsto (fun W : ℕ => Real.log (Q (q ^ (W + 1))) - Real.log (Q (q ^ W))) atTop
      (𝓝 (γ * Real.log q)) := by
    have h1 : Tendsto (fun W : ℕ => (Q (q ^ W) : ℝ) / Q (q ^ (W + 1))) atTop
        (𝓝 ((1 / (q : ℝ)) ^ γ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(hpowTop.comp (tendsto_add_atTop_nat 1)).eventually
        (hy.growth (ε / 2) (by positivity))] with W hW
      have h2 := hW (q ^ W) (Nat.pow_le_pow_right hqpos (Nat.le_succ W))
      have h3 : ((q ^ W : ℕ) : ℝ) / ((q ^ (W + 1) : ℕ) : ℝ) = 1 / (q : ℝ) := by
        push_cast; rw [pow_succ]; field_simp
      simp only [Function.comp_apply] at h2
      rw [h3] at h2
      rw [Real.dist_eq]
      linarith
    have h4 : (0 : ℝ) < (1 / (q : ℝ)) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
    have h5 := (h1.log h4.ne').neg
    have h6 : -Real.log ((1 / (q : ℝ)) ^ γ) = γ * Real.log q := by
      rw [Real.log_rpow (by positivity), one_div, Real.log_inv]; ring
    rw [h6] at h5
    refine h5.congr' ?_
    filter_upwards [hQpow.eventually (eventually_ge_atTop 1),
      (hQpow.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop 1)] with W h7 h8
    have h7' : (0 : ℝ) < Q (q ^ W) := by exact_mod_cast h7
    have h8' : (0 : ℝ) < Q (q ^ (W + 1)) := by exact_mod_cast h8
    rw [Real.log_div h7'.ne' h8'.ne']; ring
  have hlogLim : Tendsto (fun K : ℕ => Real.log (Q (q ^ K)) / K) atTop (𝓝 (γ * Real.log q)) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (Q (q ^ 0)))).add hstep.cesaro
    rw [zero_add] at h1
    refine h1.congr fun K => ?_
    rw [sum_range_sub (fun W : ℕ => Real.log (Q (q ^ W)))]; ring
  -- shift by one level
  have hshift : Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ) / K) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have : (0 : ℝ) < K := by exact_mod_cast hK
    push_cast; field_simp
  have hnext : ∀ {f : ℕ → ℝ} {ℓ : ℝ}, Tendsto (fun K : ℕ => f K / K) atTop (𝓝 ℓ) →
      Tendsto (fun K : ℕ => f (K + 1) / K) atTop (𝓝 ℓ) := by
    intro f ℓ hf
    have h1 := (hf.comp (tendsto_add_atTop_nat 1)).mul hshift
    rw [mul_one] at h1
    refine h1.congr fun K => ?_
    simp only [Function.comp_apply]
    have : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hγlog : γ * Real.log q ≠ 0 := by positivity
  have hval : γ * m / (γ * Real.log q) = m / Real.log q := by field_simp
  have hlower : Tendsto (fun K : ℕ => T (Q (q ^ K)) / Real.log (Q (q ^ (K + 1)))) atTop
      (𝓝 (m / Real.log q)) := by
    have h1 := hTlim.div (hnext hlogLim) hγlog
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have : (K : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ this _ _
  have hupper : Tendsto (fun K : ℕ => T (Q (q ^ (K + 1))) / Real.log (Q (q ^ K))) atTop
      (𝓝 (m / Real.log q)) := by
    have h1 := (hnext hTlim).div hlogLim hγlog
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have : (K : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ this _ _
  -- all indices
  set κ : ℕ → ℕ := fun N => Nat.log q (y N) with hκ
  have hκtop : Tendsto κ atTop atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    filter_upwards [hy.tendsto_value.eventually (eventually_ge_atTop (q ^ K))] with N hN
    exact Nat.le_log_of_pow_le hq1 hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlower.comp hκtop) (hupper.comp hκtop) ?_ ?_
  all_goals
    filter_upwards [hy.tendsto_value.eventually (eventually_ge_atTop 1),
      hκtop.eventually (hQpow.eventually (eventually_ge_atTop 2)), eventually_ge_atTop 2]
      with N hN1 hQ2 hN2
    have hle : Q (q ^ κ N) ≤ N := by
      by_contra hlt
      push Not at hlt
      exact absurd ((hy.lt_iff N _).mpr hlt) (not_lt.mpr (Nat.pow_log_le_self q (by omega)))
    have hlt : N < Q (q ^ (κ N + 1)) := (hy.lt_iff N _).mp (Nat.lt_pow_succ_log_self hq1 _)
    have hQ2' : (2 : ℝ) ≤ Q (q ^ κ N) := by exact_mod_cast hQ2
    have hle' : (Q (q ^ κ N) : ℝ) ≤ N := by exact_mod_cast hle
    have hlt' : (N : ℝ) ≤ Q (q ^ (κ N + 1)) := by exact_mod_cast hlt.le
    have hlog0 : 0 < Real.log (Q (q ^ κ N)) := Real.log_pos (by linarith)
    have hlog1 := Real.log_le_log (by linarith) hle'
    have hlog2 := Real.log_le_log (by linarith) hlt'
    simp only [Function.comp_apply]
  · exact div_le_div₀ (hTnonneg _) (hTmono hle) (by linarith) hlog2
  · exact div_le_div₀ (hTnonneg _) (hTmono hlt.le) hlog0 hlog1

end GelfondSarnak.AutomaticOrbits.Densities
