import GelfondSarnak.AutomaticOrbits.DilationPowerCases
import GelfondSarnak.Transfer.RationalAffineCounts
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Elementary counts for the lower tests of `F2`

Paper, `appendices/integer-fixed.tex` and `:182–188`: "For every remaining `x` the
denominator of `G(x)/R_0` is at least `N^{ρ/2}/ℓ_0`. Thus the independent uniform `u_0` gives mass
`O(Q^{-40} + N^{-ρ/2})` to the violation of the marginal threshold `Q^{-40}` or of the mixed
threshold `Q^{-50}`."

* `dil_u_count`: for `R = ℓ^r` and `g ≠ 0`, the number of `u < R` with
  `‖(u + 1) g / R‖ ≤ δ` is at most `12 δ R + 6 ℓ^{v_ℓ(g)}` (complete periods of the reduced
  fraction, `Transfer.card_rational_near_int_le`).
* `dil_shift_dvd_count`: at most `Z/m + 1` of the `x < Z` have `m ∣ n + x`.
* `dil_pow_padicValInt_le`: `ℓ^{v_ℓ(g)} ≤ |g|`.
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets Transfer

/-- `ℓ^{v_ℓ(g)} ≤ |g|` for `g ≠ 0`. -/
theorem dil_pow_padicValInt_le {ℓ : ℕ} {g : ℤ} (hg : g ≠ 0) :
    (ℓ : ℝ) ^ padicValInt ℓ g ≤ |(g : ℝ)| := by
  have hdvd := padicValInt_dvd (p := ℓ) g
  have hnat : ((ℓ ^ padicValInt ℓ g : ℕ) : ℤ) ∣ g := by push_cast; exact hdvd
  have hle : ℓ ^ padicValInt ℓ g ≤ g.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hg) (Int.natCast_dvd.mp hnat)
  have hle' : ((ℓ ^ padicValInt ℓ g : ℕ) : ℝ) ≤ (g.natAbs : ℝ) := by exact_mod_cast hle
  rw [Nat.cast_natAbs] at hle'
  push_cast at hle'
  simpa [Int.cast_abs] using hle'

/-- Paper: the uniform average over `u_0`. For `R = ℓ^r` and `g ≠ 0`, at most
`12 δ R + 6 ℓ^{v_ℓ(g)}` of the `u < R` have `‖(u + 1) g / R‖ ≤ δ`. -/
theorem dil_u_count {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (r : ℕ) {g : ℤ} (hg : g ≠ 0) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (((Finset.range (ℓ ^ r)).filter (fun u : ℕ =>
        circleNorm ((g : ℝ) / ((ℓ ^ r : ℕ) : ℝ) * (u : ℝ) + (g : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) ≤
          δ)).card : ℝ) ≤
      12 * δ * ((ℓ ^ r : ℕ) : ℝ) + 6 * (ℓ : ℝ) ^ padicValInt ℓ g := by
  have hℓ1 : 1 < ℓ := hℓ.out.one_lt
  have hℓR : (1 : ℝ) < ℓ := by exact_mod_cast hℓ1
  set v := padicValInt ℓ g with hv
  by_cases hvr : r ≤ v
  · have hcard : (((Finset.range (ℓ ^ r)).filter (fun u : ℕ =>
        circleNorm ((g : ℝ) / ((ℓ ^ r : ℕ) : ℝ) * (u : ℝ) + (g : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) ≤
          δ)).card : ℝ) ≤ ((ℓ ^ r : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    have hpow : ((ℓ ^ r : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ v := by
      push_cast
      exact pow_le_pow_right₀ hℓR.le hvr
    have h0 : 0 ≤ 12 * δ * ((ℓ ^ r : ℕ) : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ (ℓ : ℝ) ^ v := by positivity
    linarith
  · push Not at hvr
    -- `g = ℓ^v g'` with `ℓ ∤ g'`
    obtain ⟨g', hg'⟩ := padicValInt_dvd (p := ℓ) g
    have hg'0 : g' ≠ 0 := by
      rintro rfl
      simp at hg'
      exact hg hg'
    have hnot : ¬ (ℓ : ℤ) ∣ g' := by
      intro hdiv
      have hsucc : (ℓ : ℤ) ^ (v + 1) ∣ g := by
        rw [hg', pow_succ]
        exact mul_dvd_mul_left _ hdiv
      rcases (padicValInt_dvd_iff (p := ℓ) (v + 1) g).mp hsucc with h | h
      · exact hg h
      · omega
    let d : ℕ := ℓ ^ (r - v)
    have hd : 1 ≤ d := Nat.one_le_pow _ _ hℓ.out.pos
    have hcop : Nat.Coprime g'.natAbs d := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr
      intro hdiv
      exact hnot (Int.natCast_dvd.mpr hdiv)
    have hfrac : (g : ℝ) / ((ℓ ^ r : ℕ) : ℝ) = (g' : ℝ) / (d : ℝ) := by
      have hsplit : ((ℓ ^ r : ℕ) : ℝ) = (ℓ : ℝ) ^ v * (d : ℝ) := by
        simp only [d]
        push_cast
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, hg']
      push_cast
      have : (ℓ : ℝ) ^ v ≠ 0 := by positivity
      rw [← hv]
      field_simp
    have hcount := card_rational_near_int_le 0 (ℓ ^ r) hd hcop ((g' : ℝ) / (d : ℝ)) hδ0 hδ1
    rw [zero_add, ← Finset.range_eq_Ico] at hcount
    have hset : (Finset.range (ℓ ^ r)).filter (fun u : ℕ =>
        circleNorm ((g : ℝ) / ((ℓ ^ r : ℕ) : ℝ) * (u : ℝ) + (g : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) ≤ δ) =
        (Finset.range (ℓ ^ r)).filter (fun u : ℕ =>
          circleNorm ((g' : ℝ) / (d : ℝ) * (u : ℝ) + (g' : ℝ) / (d : ℝ)) ≤ δ) := by
      rw [hfrac]
    rw [hset]
    refine hcount.trans ?_
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hratio : ((ℓ ^ r : ℕ) : ℝ) / (d : ℝ) = (ℓ : ℝ) ^ v := by
      have hsplit : ((ℓ ^ r : ℕ) : ℝ) = (ℓ : ℝ) ^ v * (d : ℝ) := by
        simp only [d]
        push_cast
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit]
      field_simp
    have hdle : (d : ℝ) ≤ ((ℓ ^ r : ℕ) : ℝ) := by
      have : d ≤ ℓ ^ r := Nat.pow_le_pow_right hℓ.out.pos (by omega)
      exact_mod_cast this
    have hv1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ v := one_le_pow₀ hℓR.le
    rw [hratio]
    have hexp : ((ℓ : ℝ) ^ v + 1) * (6 * δ * (d : ℝ) + 3) =
        6 * δ * ((ℓ : ℝ) ^ v * (d : ℝ)) + 6 * δ * (d : ℝ) + 3 * (ℓ : ℝ) ^ v + 3 := by ring
    have hsplit : ((ℓ ^ r : ℕ) : ℝ) = (ℓ : ℝ) ^ v * (d : ℝ) := by
      simp only [d]
      push_cast
      rw [← pow_add]
      congr 1
      omega
    rw [hexp, ← hsplit]
    have h6 : 6 * δ * (d : ℝ) ≤ 6 * δ * ((ℓ ^ r : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdle (by positivity)
    linarith

/-- Paper: the excluded outer samples. At most `Z/m + 1` of the `x < Z` satisfy `m ∣ n + x`. -/
theorem dil_shift_dvd_count (Z m n : ℕ) :
    ((Finset.range Z).filter (fun x : ℕ => m ∣ n + x)).card ≤ Z / m + 1 := by
  have hmaps : ∀ x ∈ (Finset.range Z).filter (fun x : ℕ => m ∣ n + x),
      x / m ∈ Finset.range (Z / m + 1) := by
    intro x hx
    have hxZ := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxZ.le))
  have hinj : Set.InjOn (fun x : ℕ => x / m)
      ((Finset.range Z).filter (fun x : ℕ => m ∣ n + x) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    have hmodx := (Nat.dvd_iff_mod_eq_zero).mp hx.2
    have hmody := (Nat.dvd_iff_mod_eq_zero).mp hy.2
    have hmod : x % m = y % m := by
      have h1 : (n + x) % m = (n + y) % m := by rw [hmodx, hmody]
      have h2 := Nat.ModEq.add_left_cancel' n h1
      exact h2
    have hx' := Nat.mod_add_div x m
    have hy' := Nat.mod_add_div y m
    simp only at hxy
    rw [hmod, hxy] at hx'
    omega
  calc ((Finset.range Z).filter (fun x : ℕ => m ∣ n + x)).card
      ≤ (Finset.range (Z / m + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Z / m + 1 := Finset.card_range _

/-- If `ℓ^{v_ℓ(y)+1}` divides `x`, then `x + y ≠ 0` and `v_ℓ(x + y) ≤ v_ℓ(y)`. -/
theorem dil_padic_add_le {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {x y : ℤ} (hy : y ≠ 0)
    (hx : (ℓ : ℤ) ^ (padicValInt ℓ y + 1) ∣ x) :
    x + y ≠ 0 ∧ padicValInt ℓ (x + y) ≤ padicValInt ℓ y := by
  have hnot : ¬ (ℓ : ℤ) ^ (padicValInt ℓ y + 1) ∣ y := by
    intro h
    rcases (padicValInt_dvd_iff (p := ℓ) _ y).mp h with h | h
    · exact hy h
    · omega
  have hnot' : ¬ (ℓ : ℤ) ^ (padicValInt ℓ y + 1) ∣ x + y := by
    intro h
    exact hnot ((dvd_add_right hx).mp h)
  have hne : x + y ≠ 0 := by
    intro h
    exact hnot' (h ▸ dvd_zero _)
  refine ⟨hne, ?_⟩
  by_contra hlt
  push Not at hlt
  exact hnot' ((padicValInt_dvd_iff (p := ℓ) _ _).mpr (Or.inr hlt))

/-- `ℓ^{v_ℓ(a b)} ≤ ℓ^{v_ℓ(a)} ℓ^{v_ℓ(b)}` as an equality for nonzero factors. -/
theorem dil_pow_padicValInt_mul {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {a b : ℤ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    (ℓ : ℝ) ^ padicValInt ℓ (a * b) = (ℓ : ℝ) ^ padicValInt ℓ a * (ℓ : ℝ) ^ padicValInt ℓ b := by
  rw [padicValInt.mul ha hb, pow_add]

/-- Paper: `integer-fixed.tex` for the multiplier one, foreign base: the tested
numerator `k R e + l w Y` (the first term is a multiple of `R = ℓ^r`, `w` is prime to `ℓ`) is
nonzero and its `ℓ`-part is at most `|l Y|`, provided `|l Y| < R`. -/
theorem dil_key_foreign {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (r : ℕ) (x l w Y : ℤ)
    (hx : (ℓ : ℤ) ^ r ∣ x) (hw : ¬ (ℓ : ℤ) ∣ w) (hl : l ≠ 0) (hY : Y ≠ 0)
    (hsize : |((l * Y : ℤ) : ℝ)| < (ℓ : ℝ) ^ r) :
    x + l * w * Y ≠ 0 ∧
      (ℓ : ℝ) ^ padicValInt ℓ (x + l * w * Y) ≤ |((l * Y : ℤ) : ℝ)| := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
  have hlY : l * Y ≠ 0 := mul_ne_zero hl hY
  have hy : l * w * Y ≠ 0 := mul_ne_zero (mul_ne_zero hl hw0) hY
  have hvy : padicValInt ℓ (l * w * Y) = padicValInt ℓ (l * Y) := by
    rw [show l * w * Y = (l * Y) * w by ring, padicValInt.mul hlY hw0,
      padicValInt.eq_zero_of_not_dvd hw, add_zero]
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  have hvr : padicValInt ℓ (l * Y) < r := by
    have h1 := dil_pow_padicValInt_le (ℓ := ℓ) hlY
    have h2 : (ℓ : ℝ) ^ padicValInt ℓ (l * Y) < (ℓ : ℝ) ^ r := h1.trans_lt hsize
    exact (pow_lt_pow_iff_right₀ hℓ1).mp h2
  have hdvd : (ℓ : ℤ) ^ (padicValInt ℓ (l * w * Y) + 1) ∣ x := by
    rw [hvy]
    exact (pow_dvd_pow _ (by omega)).trans hx
  obtain ⟨hne, hle⟩ := dil_padic_add_le hy hdvd
  refine ⟨hne, ?_⟩
  calc (ℓ : ℝ) ^ padicValInt ℓ (x + l * w * Y) ≤ (ℓ : ℝ) ^ padicValInt ℓ (l * Y) := by
        rw [← hvy]; exact pow_le_pow_right₀ hℓ1.le hle
    _ ≤ _ := dil_pow_padicValInt_le hlY

/-- Paper: `integer-fixed.tex` for the multiplier one, selected base. With `Q = q^e`, `ℓ ∣ q`,
the numerator `k Q^m + l Q^c` of a near test (`l = 0`, `|k| ≤ Q^30`, `m ≤ c + 8`) or of a
mixed test (`1 ≤ |k|, |l| ≤ Q^8`, `|m - c| ≥ 9`) is nonzero with `ℓ`-part at most
`2 Q^{40+8q} Q^c`: "If the `ℓ_0`-part of this power of `Q` exceeds `Q^8`, only the valuation
of `l` remains. Otherwise the power is `≤ Q^{8/λ}`" (here `Q^{8q}`). -/
theorem dil_key_star {ℓ q e : ℕ} [hℓ : Fact ℓ.Prime] (hℓq : ℓ ∣ q) (hQ : 2 ≤ q ^ e)
    (k l : ℤ) (m c : ℕ)
    (hcase : (l = 0 ∧ 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ ((q ^ e : ℕ) : ℝ) ^ 30 ∧ m ≤ c + 8) ∨
      (1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ ((q ^ e : ℕ) : ℝ) ^ 8 ∧ 1 ≤ |(l : ℝ)| ∧
        |(l : ℝ)| ≤ ((q ^ e : ℕ) : ℝ) ^ 8 ∧ (m + 9 ≤ c ∨ c + 9 ≤ m))) :
    k * ((q ^ e : ℕ) : ℤ) ^ m + l * ((q ^ e : ℕ) : ℤ) ^ c ≠ 0 ∧
      (ℓ : ℝ) ^ padicValInt ℓ (k * ((q ^ e : ℕ) : ℤ) ^ m + l * ((q ^ e : ℕ) : ℤ) ^ c) ≤
        2 * ((q ^ e : ℕ) : ℝ) ^ (40 + 8 * q) * ((q ^ e : ℕ) : ℝ) ^ c := by
  set Q : ℕ := q ^ e with hQdef
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  have hk0 : ∀ {k : ℤ}, 1 ≤ |(k : ℝ)| → k ≠ 0 := by
    intro k hk hk0; rw [hk0] at hk; simp at hk; linarith
  have hpowQ : ∀ j : ℕ, (((Q : ℤ) ^ j : ℤ) : ℝ) = (Q : ℝ) ^ j := by intro j; push_cast; rfl
  have hbig : (1 : ℝ) ≤ 2 * (Q : ℝ) ^ (40 + 8 * q) := by
    have : (1 : ℝ) ≤ (Q : ℝ) ^ (40 + 8 * q) := one_le_pow₀ hQ1
    linarith
  rcases hcase with ⟨hl0, hk1, hk2, hm⟩ | ⟨hk1, hk2, hl1, hl2, hmc | hmc⟩
  · -- near test
    subst hl0
    have hk : k ≠ 0 := hk0 hk1
    have hQm : (Q : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hQ0.ne')
    rw [zero_mul, add_zero]
    refine ⟨mul_ne_zero hk hQm, ?_⟩
    refine (dil_pow_padicValInt_le (mul_ne_zero hk hQm)).trans ?_
    push_cast
    rw [abs_mul, abs_pow, abs_of_pos hQ0]
    calc |(k : ℝ)| * (Q : ℝ) ^ m ≤ (Q : ℝ) ^ 30 * (Q : ℝ) ^ (c + 8) :=
          mul_le_mul hk2 (pow_le_pow_right₀ hQ1 hm) (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 38 * (Q : ℝ) ^ c := by ring
      _ ≤ 2 * (Q : ℝ) ^ (40 + 8 * q) * (Q : ℝ) ^ c := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Q : ℝ) ^ 38 ≤ (Q : ℝ) ^ (40 + 8 * q) := pow_le_pow_right₀ hQ1 (by omega)
          have : (0 : ℝ) ≤ (Q : ℝ) ^ (40 + 8 * q) := by positivity
          linarith
  · -- mixed test above the selected height: `m + 9 ≤ c`
    have hl : l ≠ 0 := hk0 hl1
    have habsk : |(k : ℝ)| * (Q : ℝ) ^ m < |(l : ℝ)| * (Q : ℝ) ^ c := by
      calc |(k : ℝ)| * (Q : ℝ) ^ m ≤ (Q : ℝ) ^ 8 * (Q : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hk2 (by positivity)
        _ < (Q : ℝ) ^ (m + 9) := by
            have heq : (Q : ℝ) ^ (m + 9) = (Q : ℝ) ^ 8 * (Q : ℝ) ^ m * Q := by ring
            have : (0 : ℝ) < (Q : ℝ) ^ 8 * (Q : ℝ) ^ m := by positivity
            rw [heq]
            exact lt_mul_of_one_lt_right this (by linarith)
        _ ≤ (Q : ℝ) ^ c := pow_le_pow_right₀ hQ1 hmc
        _ ≤ |(l : ℝ)| * (Q : ℝ) ^ c := le_mul_of_one_le_left (by positivity) hl1
    have hne : k * (Q : ℤ) ^ m + l * (Q : ℤ) ^ c ≠ 0 := by
      intro h
      have h' : ((k * (Q : ℤ) ^ m : ℤ) : ℝ) = -((l * (Q : ℤ) ^ c : ℤ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h
        push_cast at this ⊢
        linarith
      push_cast at h'
      have := congrArg abs h'
      rw [abs_neg, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hQ0] at this
      linarith
    refine ⟨hne, (dil_pow_padicValInt_le hne).trans ?_⟩
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hQ0]
    have h1 : |(l : ℝ)| * (Q : ℝ) ^ c ≤ (Q : ℝ) ^ 8 * (Q : ℝ) ^ c :=
      mul_le_mul_of_nonneg_right hl2 (by positivity)
    have h2 : (Q : ℝ) ^ 8 ≤ (Q : ℝ) ^ (40 + 8 * q) := pow_le_pow_right₀ hQ1 (by omega)
    have h3 : (Q : ℝ) ^ 8 * (Q : ℝ) ^ c ≤ (Q : ℝ) ^ (40 + 8 * q) * (Q : ℝ) ^ c :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  · -- mixed test below the selected height: `c + 9 ≤ m`
    have hl : l ≠ 0 := hk0 hl1
    have hk : k ≠ 0 := hk0 hk1
    obtain ⟨j, rfl⟩ : ∃ j, m = c + j := ⟨m - c, by omega⟩
    have hj : 9 ≤ j := by omega
    have hsplit : k * (Q : ℤ) ^ (c + j) + l * (Q : ℤ) ^ c =
        (Q : ℤ) ^ c * (k * (Q : ℤ) ^ j + l) := by ring
    have hQc : (Q : ℤ) ^ c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hQ0.ne')
    have hQj : (Q : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hQ0.ne')
    -- `|k Q^j| > |l|`
    have habs : |(l : ℝ)| < |(k : ℝ)| * (Q : ℝ) ^ j := by
      calc |(l : ℝ)| ≤ (Q : ℝ) ^ 8 := hl2
        _ < (Q : ℝ) ^ 9 := pow_lt_pow_right₀ (by linarith) (by norm_num)
        _ ≤ (Q : ℝ) ^ j := pow_le_pow_right₀ hQ1 hj
        _ ≤ |(k : ℝ)| * (Q : ℝ) ^ j := le_mul_of_one_le_left (by positivity) hk1
    have hsum : k * (Q : ℤ) ^ j + l ≠ 0 := by
      intro h
      have h' : ((k * (Q : ℤ) ^ j : ℤ) : ℝ) = -(l : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h
        push_cast at this ⊢
        linarith
      push_cast at h'
      have := congrArg abs h'
      rw [abs_neg, abs_mul, abs_pow, abs_of_pos hQ0] at this
      linarith
    rw [hsplit]
    refine ⟨mul_ne_zero hQc hsum, ?_⟩
    rw [dil_pow_padicValInt_mul hQc hsum]
    have hQcle : (ℓ : ℝ) ^ padicValInt ℓ ((Q : ℤ) ^ c) ≤ (Q : ℝ) ^ c := by
      refine (dil_pow_padicValInt_le hQc).trans ?_
      push_cast; rw [abs_pow, abs_of_pos hQ0]
    have hsumle : (ℓ : ℝ) ^ padicValInt ℓ (k * (Q : ℤ) ^ j + l) ≤
        2 * (Q : ℝ) ^ (40 + 8 * q) := by
      by_cases hv : padicValInt ℓ l < padicValInt ℓ ((Q : ℤ) ^ j)
      · -- only the valuation of `l` remains
        have hdvd : (ℓ : ℤ) ^ (padicValInt ℓ l + 1) ∣ k * (Q : ℤ) ^ j :=
          ((pow_dvd_pow _ (by omega)).trans (padicValInt_dvd _)).mul_left k
        obtain ⟨_, hle⟩ := dil_padic_add_le hl hdvd
        calc (ℓ : ℝ) ^ padicValInt ℓ (k * (Q : ℤ) ^ j + l) ≤ (ℓ : ℝ) ^ padicValInt ℓ l :=
              pow_le_pow_right₀ hℓ1.le hle
          _ ≤ |(l : ℝ)| := dil_pow_padicValInt_le hl
          _ ≤ (Q : ℝ) ^ 8 := hl2
          _ ≤ (Q : ℝ) ^ (40 + 8 * q) := pow_le_pow_right₀ hQ1 (by omega)
          _ ≤ 2 * (Q : ℝ) ^ (40 + 8 * q) := by
              have : (0 : ℝ) ≤ (Q : ℝ) ^ (40 + 8 * q) := by positivity
              linarith
      · -- the power of `Q` is at most `Q^{8q}`
        push Not at hv
        have hej : (ℓ : ℤ) ^ (e * j) ∣ (Q : ℤ) ^ j := by
          rw [hQdef]; push_cast
          rw [← pow_mul, mul_comm e j, pow_mul, pow_mul]
          exact pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hℓq) _) _
        have hvej : e * j ≤ padicValInt ℓ ((Q : ℤ) ^ j) := by
          rcases (padicValInt_dvd_iff (p := ℓ) _ _).mp hej with h | h
          · exact absurd h hQj
          · exact h
        have hℓej : (ℓ : ℝ) ^ (e * j) ≤ (Q : ℝ) ^ 8 :=
          calc (ℓ : ℝ) ^ (e * j) ≤ (ℓ : ℝ) ^ padicValInt ℓ l :=
                pow_le_pow_right₀ hℓ1.le (hvej.trans hv)
            _ ≤ |(l : ℝ)| := dil_pow_padicValInt_le hl
            _ ≤ (Q : ℝ) ^ 8 := hl2
        have hqℓ : (q : ℝ) ≤ (ℓ : ℝ) ^ q := by
          exact_mod_cast (Nat.lt_pow_self hℓ.out.one_lt).le
        have hQj' : (Q : ℝ) ^ j ≤ (Q : ℝ) ^ (8 * q) := by
          calc (Q : ℝ) ^ j = (q : ℝ) ^ (e * j) := by rw [hQdef]; push_cast; rw [← pow_mul]
            _ ≤ ((ℓ : ℝ) ^ q) ^ (e * j) := pow_le_pow_left₀ (Nat.cast_nonneg _) hqℓ _
            _ = ((ℓ : ℝ) ^ (e * j)) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ ((Q : ℝ) ^ 8) ^ q := pow_le_pow_left₀ (by positivity) hℓej _
            _ = (Q : ℝ) ^ (8 * q) := by rw [← pow_mul]
        refine (dil_pow_padicValInt_le hsum).trans ?_
        push_cast
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_pow, abs_of_pos hQ0]
        have h1 : |(k : ℝ)| * (Q : ℝ) ^ j ≤ (Q : ℝ) ^ 8 * (Q : ℝ) ^ (8 * q) :=
          mul_le_mul hk2 hQj' (by positivity) (by positivity)
        have h2 : (Q : ℝ) ^ 8 * (Q : ℝ) ^ (8 * q) ≤ (Q : ℝ) ^ (40 + 8 * q) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hQ1 (by omega)
        have h3 : (Q : ℝ) ^ 8 ≤ (Q : ℝ) ^ (40 + 8 * q) := pow_le_pow_right₀ hQ1 (by omega)
        linarith
    calc (ℓ : ℝ) ^ padicValInt ℓ ((Q : ℤ) ^ c) * (ℓ : ℝ) ^ padicValInt ℓ (k * (Q : ℤ) ^ j + l)
        ≤ (Q : ℝ) ^ c * (2 * (Q : ℝ) ^ (40 + 8 * q)) :=
          mul_le_mul hQcle hsumle (by positivity) (by positivity)
      _ = 2 * (Q : ℝ) ^ (40 + 8 * q) * (Q : ℝ) ^ c := by ring

/-- The `Fin R` and `range R` versions of a filtered count agree. -/
theorem dil_card_fin_filter (R : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun u : Fin R => P u.val)).card : ℝ) =
      (((Finset.range R).filter P).card : ℝ) := by
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter]
  exact Fin.sum_univ_eq_sum_range (fun u => if P u then (1 : ℝ) else 0) R

/-- Paper: "The sum over `O(Q^{30})` tests": the union bound for the uniform average over
`u_0`. A finite family of valid tests with nonzero numerators of `ℓ`-part at most `B` and
thresholds at most `δ_max ≤ 1/2` fails at most `#S (12 δ_max R + 6 B)` times. -/
theorem dil_union_u_count {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (r : ℕ) {ι : Type*} (S : Finset ι)
    (valid : ι → Prop) (g : ι → ℤ) (δ : ι → ℝ) (δmax B : ℝ)
    (hg : ∀ τ ∈ S, valid τ → g τ ≠ 0) (hδ0 : ∀ τ ∈ S, 0 ≤ δ τ) (hδ : ∀ τ ∈ S, δ τ ≤ δmax)
    (hδmax0 : 0 ≤ δmax) (hδmax : δmax ≤ 1 / 2) (hB0 : 0 ≤ B)
    (hB : ∀ τ ∈ S, valid τ → (ℓ : ℝ) ^ padicValInt ℓ (g τ) ≤ B)
    (bad : Finset ℕ) (hbad : ∀ u ∈ bad, u < ℓ ^ r ∧ ∃ τ ∈ S, valid τ ∧
        circleNorm ((g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ) * (u : ℝ) + (g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) <
          δ τ) :
    (bad.card : ℝ) ≤ S.card * (12 * δmax * ((ℓ ^ r : ℕ) : ℝ) + 6 * B) := by
  classical
  let F : ι → Finset ℕ := fun τ => (Finset.range (ℓ ^ r)).filter (fun u : ℕ => valid τ ∧
    circleNorm ((g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ) * (u : ℝ) + (g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) < δ τ)
  have hsub : bad ⊆ S.biUnion F := by
    intro u hu
    obtain ⟨hur, τ, hτ, hv, hlt⟩ := hbad u hu
    exact Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hur, hv, hlt⟩⟩
  have hcard : ((S.biUnion F).card : ℝ) ≤ ∑ τ ∈ S, ((F τ).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have heach : ∀ τ ∈ S, ((F τ).card : ℝ) ≤ 12 * δmax * ((ℓ ^ r : ℕ) : ℝ) + 6 * B := by
    intro τ hτ
    by_cases hv : valid τ
    · have hsub' : F τ ⊆ (Finset.range (ℓ ^ r)).filter (fun u : ℕ =>
          circleNorm ((g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ) * (u : ℝ) + (g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) ≤
            δ τ) := by
        intro u hu
        obtain ⟨hur, _, hlt⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨hur, hlt.le⟩
      have h1 : ((F τ).card : ℝ) ≤ (((Finset.range (ℓ ^ r)).filter (fun u : ℕ =>
          circleNorm ((g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ) * (u : ℝ) + (g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) ≤
            δ τ)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub'
      refine h1.trans ((dil_u_count r (hg τ hτ hv) (hδ0 τ hτ) ((hδ τ hτ).trans hδmax)).trans ?_)
      have hR : (0 : ℝ) ≤ ((ℓ ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
      have := hδ τ hτ
      have := hB τ hτ hv
      nlinarith
    · have hempty : F τ = ∅ := by
        apply Finset.filter_false_of_mem
        intro u _ h
        exact hv h.1
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  calc (bad.card : ℝ) ≤ ((S.biUnion F).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ τ ∈ S, ((F τ).card : ℝ) := hcard
    _ ≤ ∑ _τ ∈ S, (12 * δmax * ((ℓ ^ r : ℕ) : ℝ) + 6 * B) := Finset.sum_le_sum heach
    _ = S.card * (12 * δmax * ((ℓ ^ r : ℕ) : ℝ) + 6 * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The averaging step behind `dil_event_mass_le`, for an arbitrary number `Z` of outer
samples. -/
theorem dil_event_mass_aux {K R Z : ℕ} (hR : 1 ≤ R) (hZ : 1 ≤ Z) {X : ℝ} (hX : 0 < X)
    (hKX : (K : ℝ) ≤ X) (mass : Fin (K * R) → ℝ) (hmass : ∀ index, mass index = (X * R)⁻¹)
    (good : Fin (K * R) → Fin Z → Prop) (exc : Fin K → Fin Z → Prop) (E β : ℝ) (hE : 0 ≤ E)
    (hβ : 0 ≤ β)
    (hexc : ∀ i, ((Finset.univ.filter (exc i)).card : ℝ) ≤ E)
    (hcount : ∀ i x, ¬ exc i x →
      ((Finset.univ.filter (fun u : Fin R => ¬ good (finProdFinEquiv (i, u)) x)).card : ℝ) ≤
        β * R) :
    (∑ index : Fin (K * R), mass index *
      ((∑ x : Fin Z, if ¬ good index x then (1 : ℝ) else 0) / (Z : ℝ))) ≤ E / Z + β := by
  classical
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  simp_rw [hmass]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hper : ∀ i : Fin K, (∑ u : Fin R, (X * R)⁻¹ * ((∑ x : Fin Z,
      if ¬ good (finProdFinEquiv (i, u)) x then (1 : ℝ) else 0) / Z)) ≤
        X⁻¹ * (E / Z + β) := by
    intro i
    have hswap : (∑ u : Fin R, (X * R)⁻¹ * ((∑ x : Fin Z,
        if ¬ good (finProdFinEquiv (i, u)) x then (1 : ℝ) else 0) / Z)) =
        (X * R * Z)⁻¹ * ∑ x : Fin Z,
          ((Finset.univ.filter (fun u : Fin R => ¬ good (finProdFinEquiv (i, u)) x)).card : ℝ) := by
      simp_rw [Finset.natCast_card_filter, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro u _
      rw [mul_inv, mul_inv]
      ring
    rw [hswap]
    have hbound : (∑ x : Fin Z,
        ((Finset.univ.filter (fun u : Fin R => ¬ good (finProdFinEquiv (i, u)) x)).card : ℝ)) ≤
        ∑ x : Fin Z, ((R : ℝ) * (if exc i x then (1 : ℝ) else 0) + β * R) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : exc i x
      · have : ((Finset.univ.filter (fun u : Fin R =>
            ¬ good (finProdFinEquiv (i, u)) x)).card : ℝ) ≤ R := by
          have h := Finset.card_filter_le (Finset.univ : Finset (Fin R))
            (fun u : Fin R => ¬ good (finProdFinEquiv (i, u)) x)
          rw [Finset.card_univ, Fintype.card_fin] at h
          exact_mod_cast h
        simp only [hx, ↓reduceIte, mul_one]
        have : 0 ≤ β * R := by positivity
        linarith
      · simp only [hx, ↓reduceIte, mul_zero, zero_add]
        have := hcount i x hx
        linarith
    have hsum : (∑ x : Fin Z, ((R : ℝ) * (if exc i x then (1 : ℝ) else 0) + β * R)) ≤
        R * E + Z * (β * R) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := hexc i
      have : (R : ℝ) * ((Finset.univ.filter (exc i)).card : ℝ) ≤ R * E :=
        mul_le_mul_of_nonneg_left this hRR.le
      linarith
    have hpos : (0 : ℝ) ≤ (X * R * Z)⁻¹ := by positivity
    calc (X * R * Z)⁻¹ * ∑ x : Fin Z,
          ((Finset.univ.filter (fun u : Fin R => ¬ good (finProdFinEquiv (i, u)) x)).card : ℝ)
        ≤ (X * R * Z)⁻¹ * (R * E + Z * (β * R)) :=
          mul_le_mul_of_nonneg_left (hbound.trans hsum) hpos
      _ = X⁻¹ * (E / Z + β) := by field_simp
  calc (∑ i : Fin K, ∑ u : Fin R, (X * R)⁻¹ * ((∑ x : Fin Z,
        if ¬ good (finProdFinEquiv (i, u)) x then (1 : ℝ) else 0) / Z))
      ≤ ∑ _i : Fin K, X⁻¹ * (E / Z + β) := Finset.sum_le_sum fun i _ => hper i
    _ = (K : ℝ) * X⁻¹ * (E / Z + β) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (E / Z + β) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← div_eq_mul_inv, div_le_one hX]
        exact hKX
    _ = E / Z + β := one_mul _

/-- Paper: "This is the original data measure": the event mass for the data measure with
weight `1/(X R)` at each pair `(i, u_0)`, indices `finProdFinEquiv (i, u_0)`. If at most `E`
outer samples are exceptional for each `i`, and at every other outer sample at most `β R` of the
`u_0` fail, the mass of the failing pairs is at most `E/Z + β`. -/
theorem dil_event_mass_le {shape : LocalShape} {K R : ℕ} (hR : 1 ≤ R) {N X : ℝ} (hX : 0 < X)
    (hKX : (K : ℝ) ≤ X) (data : LocalData shape (K * R))
    (hmass : ∀ index, data.mass index = (X * R)⁻¹)
    (good : Fin (K * R) → Fin (localOuterLength N) → Prop)
    (event : Finset (Fin (K * R) × Fin (localOuterLength N)))
    (hevent : ∀ index x, (index, x) ∈ event ↔ ¬ good index x)
    (exc : Fin K → Fin (localOuterLength N) → Prop) (E β : ℝ) (hE : 0 ≤ E) (hβ : 0 ≤ β)
    (hZ : 1 ≤ localOuterLength N)
    (hexc : ∀ i, ((Finset.univ.filter (exc i)).card : ℝ) ≤ E)
    (hcount : ∀ i x, ¬ exc i x →
      ((Finset.univ.filter (fun u : Fin R => ¬ good (finProdFinEquiv (i, u)) x)).card : ℝ) ≤
        β * R) :
    localEventMass data N event ≤ E / (localOuterLength N : ℝ) + β := by
  classical
  unfold localEventMass
  have hind : ∀ index (x : Fin (localOuterLength N)),
      ((if (index, x) ∈ event then (1 : ℝ) else 0) =
        if ¬ good index x then (1 : ℝ) else 0) := by
    intro index x
    by_cases h : ¬ good index x
    · rw [if_pos ((hevent index x).mpr h), if_pos h]
    · have h' : (index, x) ∉ event := fun hm => h ((hevent index x).mp hm)
      rw [if_neg h', if_neg h]
  simp_rw [hind]
  exact dil_event_mass_aux hR hZ hX hKX data.mass hmass good exc E β hE hβ hexc hcount

/-- Paper: "Up to the unit `M_0/M_*` modulo `R_0`, the numerator of every tested phase is `u_0`
times the integer polynomial `G(x)`": with slope `(M/R)(u + 1) V`, the tested phase is
`(u + 1) g / R` for the integer `g = V (k M/U' + l M/T)`. -/
theorem dil_phase_eq {M R U T : ℕ} (hR : 0 < R) (hU : 0 < U) (hT : 0 < T) (hRM : R ∣ M)
    (hUM : U ∣ M) (hTM : T ∣ M) (u : ℕ) (V k l : ℤ) :
    (k : ℝ) * (((M / R : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) * (V : ℝ)) / (U : ℝ) +
        (l : ℝ) * (((M / R : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) * (V : ℝ)) / (T : ℝ) =
      ((V * (k * ((M / U : ℕ) : ℤ) + l * ((M / T : ℕ) : ℤ)) : ℤ) : ℝ) / (R : ℝ) * (u : ℝ) +
        ((V * (k * ((M / U : ℕ) : ℤ) + l * ((M / T : ℕ) : ℤ)) : ℤ) : ℝ) / (R : ℝ) := by
  have hRR : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hUR : (U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hTR : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hMR : ((M / R : ℕ) : ℝ) = (M : ℝ) / R := Nat.cast_div hRM hRR
  have hMU : ((M / U : ℕ) : ℝ) = (M : ℝ) / U := Nat.cast_div hUM hUR
  have hMT : ((M / T : ℕ) : ℝ) = (M : ℝ) / T := Nat.cast_div hTM hTR
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, hMR, hMU, hMT, Nat.cast_add,
    Nat.cast_one]
  field_simp

end GelfondSarnak.AutomaticOrbits
