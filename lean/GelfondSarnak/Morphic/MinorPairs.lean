import GelfondSarnak.Morphic.MinorBands
import GelfondSarnak.Morphic.MinorPrimes
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The pair sum (d:minor-pair-sum)

Paper, proof of Lemma d:short-projected, display (d:minor-short): "Use a reduced Dirichlet
approximation `α = a/q + β₀`, `q ≤ ⌊√H⌋`, `|β₀| ≤ 1/(q⌊√H⌋)`. For `q ∤ (p − p')`, the distance is
at least `1/(2q)` … If `q > W` and `q ≤ √P`, the Brun–Titchmarsh interval bound [RV, Lemma 14] …
If `q > √P`, the trivial bound `1 + P/q` … If `q ≤ W`, then `|β₀| > W/H`. For multiples of `q`
with `|p − p'| ≥ P/√W`, the distance is exactly `|(p − p')β₀|` and the minimum is at most
`W^{−1/2}`. There are `O(P/(√W log P))` closer partners per prime, by the same interval prime bound
at modulus one on an interval of length `2P/√W`."

* `dist_of_not_dvd`, `dist_of_dvd`: the two distance bounds;
* `pairRatio_le_split`: every pair has ratio at most `9PQ/H + 9/(2√W)` or is a bad pair.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Classical

/-- `‖δα‖ ≥ 1/(2q)` when `q ∤ δ`. -/
theorem dist_of_not_dvd (α : ℝ) (a : ℤ) (q Q P : ℕ) (hq : 1 ≤ q) (hcop : IsCoprime (q : ℤ) a)
    (hdir : |α - a / q| ≤ 1 / ((Q + 1) * q)) (hPQ : 2 * P ≤ Q + 1) (δ : ℤ) (hδ : |δ| < P)
    (hnd : ¬ (q : ℤ) ∣ δ) (z : ℤ) : 1 / (2 * q) ≤ |δ * α - z| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ1 : (0 : ℝ) < Q + 1 := by positivity
  have hnz : δ * a - z * q ≠ 0 := by
    intro h
    apply hnd
    have : (q : ℤ) ∣ δ * a := ⟨z, by linarith⟩
    exact hcop.dvd_of_dvd_mul_right this
  have h1 : (1 : ℝ) ≤ |((δ * a - z * q : ℤ) : ℝ)| := by
    have := Int.one_le_abs hnz
    exact_mod_cast this
  have hsplit : δ * α - z = ((δ * a - z * q : ℤ) : ℝ) / q + δ * (α - a / q) := by
    push_cast
    field_simp
    ring
  have hy : |(δ : ℝ) * (α - a / q)| ≤ 1 / (2 * q) := by
    rw [abs_mul]
    have hδ' : |(δ : ℝ)| ≤ P := by
      have : |(δ : ℝ)| = ((|δ| : ℤ) : ℝ) := by push_cast; rfl
      rw [this]; exact_mod_cast hδ.le
    calc |(δ : ℝ)| * |α - a / q| ≤ P * (1 / ((Q + 1) * q)) :=
          mul_le_mul hδ' hdir (abs_nonneg _) (Nat.cast_nonneg _)
      _ ≤ 1 / (2 * q) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 * P : ℝ) ≤ Q + 1 := by exact_mod_cast hPQ
          nlinarith
  have hx : 1 / q ≤ |((δ * a - z * q : ℤ) : ℝ) / q| := by
    rw [abs_div, abs_of_pos hq0]
    exact div_le_div_of_nonneg_right h1 hq0.le
  rw [hsplit]
  have := abs_sub_abs_le_abs_add ((((δ * a - z * q : ℤ) : ℝ)) / q) ((δ : ℝ) * (α - a / q))
  have e : (1 : ℝ) / q - 1 / (2 * q) = 1 / (2 * q) := by field_simp; ring
  calc (1 : ℝ) / (2 * q) = 1 / q - 1 / (2 * q) := e.symm
    _ ≤ |((δ * a - z * q : ℤ) : ℝ) / q| - |(δ : ℝ) * (α - a / q)| := by linarith
    _ ≤ _ := by
      have h2 := abs_sub_abs_le_abs_sub (((δ * a - z * q : ℤ) : ℝ) / q) (-((δ : ℝ) * (α - a / q)))
      rw [abs_neg, sub_neg_eq_add] at h2
      exact h2

/-- `‖δα‖ ≥ |δ||α − a/q|` when `q ∣ δ`. -/
theorem dist_of_dvd (α : ℝ) (a : ℤ) (q Q P : ℕ) (hq : 1 ≤ q)
    (hdir : |α - a / q| ≤ 1 / ((Q + 1) * q)) (hPQ : 2 * P ≤ Q + 1) (δ : ℤ) (hδ : |δ| < P)
    (hd : (q : ℤ) ∣ δ) (z : ℤ) : |(δ : ℝ)| * |α - a / q| ≤ |δ * α - z| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨t, rfl⟩ := hd
  set y : ℝ := ((q * t : ℤ) : ℝ) * (α - a / q) with hy
  have hsplit : ((q * t : ℤ) : ℝ) * α - z = ((t * a - z : ℤ) : ℝ) + y := by
    rw [hy]; push_cast; field_simp; ring
  have hyb : |y| ≤ 1 / 2 := by
    rw [hy, abs_mul]
    have hδ' : |((q * t : ℤ) : ℝ)| ≤ P := by
      have : |((q * t : ℤ) : ℝ)| = ((|q * t| : ℤ) : ℝ) := by push_cast; rfl
      rw [this]; exact_mod_cast hδ.le
    calc |((q * t : ℤ) : ℝ)| * |α - a / q| ≤ P * (1 / ((Q + 1) * q)) :=
          mul_le_mul hδ' hdir (abs_nonneg _) (Nat.cast_nonneg _)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 * P : ℝ) ≤ Q + 1 := by exact_mod_cast hPQ
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
          nlinarith
  rw [hsplit, ← abs_mul, ← hy]
  by_cases hk : t * a - z = 0
  · rw [hk]; simp
  · have h1 : (1 : ℝ) ≤ |((t * a - z : ℤ) : ℝ)| := by
      have := Int.one_le_abs hk
      exact_mod_cast this
    have h2 := abs_sub_abs_le_abs_sub (((t * a - z : ℤ) : ℝ)) (-y)
    rw [abs_neg, sub_neg_eq_add] at h2
    linarith

/-- The bad pairs: `q ∣ p − p'` and (`q > W` or `|p − p'| < P/√W`). -/
def badPair (q P : ℕ) (W : ℝ) (p p' : ℕ) : Prop :=
  (q : ℤ) ∣ ((p : ℤ) - p') ∧ (W < q ∨ |((p : ℝ) - p')| < P / Real.sqrt W)

/-- Paper: d:short-projected (d:minor-short). Every pair of a band has ratio at most
`9PQ/H + 9/(2√W)`, unless it is a bad pair. -/
theorem pairRatio_le_split (α : ℝ) (a : ℤ) (q Q P H : ℕ) (W : ℝ) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hH : 1 ≤ H) (hW : 1 ≤ W) (hcop : IsCoprime (q : ℤ) a)
    (hdir : |α - a / q| ≤ 1 / ((Q + 1) * q)) (hPQ : 2 * P ≤ Q + 1) (hP : 1 ≤ P)
    (hminor : ∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ W → ∀ a' : ℤ, W / H < |α - a' / q'|)
    (p p' : ℕ) (hp : P < p ∧ p ≤ 2 * P) (hp' : P < p' ∧ p' ≤ 2 * P) :
    pairRatio α H P p p' ≤
      9 * P * Q / H + 9 / (2 * Real.sqrt W) +
        (if badPair q P W p p' then 1 else 0) := by
  classical
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hsW : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by linarith)
  set δ : ℤ := (p : ℤ) - p' with hδdef
  have hδ : |δ| < P := by rw [abs_lt]; constructor <;> omega
  have hδR : ((δ : ℤ) : ℝ) = (p : ℝ) - p' := by rw [hδdef]; push_cast; ring
  have hr0 := pairRatio_nonneg α H P p p'
  have hT0 : 0 ≤ 9 * (P : ℝ) * Q / H + 9 / (2 * Real.sqrt W) := by positivity
  split_ifs with hbad
  · linarith [pairRatio_le_one α H P p p']
  · rw [add_zero]
    by_cases hnd : (q : ℤ) ∣ δ
    · -- `q ∣ δ`, `q ≤ W` and `|δ| ≥ P/√W`
      have hqW : (q : ℝ) ≤ W := by
        by_contra h
        exact hbad ⟨hnd, Or.inl (lt_of_not_ge h)⟩
      have hfar : (P : ℝ) / Real.sqrt W ≤ |(p : ℝ) - p'| := by
        by_contra h
        exact hbad ⟨hnd, Or.inr (lt_of_not_ge h)⟩
      have hβ := hminor q hq hqW a
      set c : ℝ := P * Real.sqrt W / H with hc
      have hcpos : 0 < c := by positivity
      have hdist : ∀ z : ℤ, c ≤ |α * ((p : ℝ) - p') - z| := by
        intro z
        have h1 := dist_of_dvd α a q Q P hq hdir hPQ δ hδ hnd z
        rw [hδR] at h1
        have h2 : c ≤ |(p : ℝ) - p'| * |α - a / q| := by
          have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt (by linarith)
          have hsW' : Real.sqrt W ≠ 0 := hsW.ne'
          calc c = P / Real.sqrt W * (Real.sqrt W * Real.sqrt W / H) := by
                rw [hc]; field_simp
            _ = P / Real.sqrt W * (W / H) := by rw [hsq]
            _ ≤ |(p : ℝ) - p'| * |α - a / q| :=
                mul_le_mul hfar hβ.le (by positivity) (abs_nonneg _)
        rw [mul_comm α]
        linarith
      have := pairRatio_le_of_dist α H P p p' hH c hcpos hdist
      have e : 9 * (P : ℝ) / (2 * c * H) = 9 / (2 * Real.sqrt W) := by
        rw [hc]; field_simp
      rw [e] at this
      have h0 : 0 ≤ 9 * (P : ℝ) * Q / H := by positivity
      linarith
    · -- `q ∤ δ`
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hdist : ∀ z : ℤ, 1 / (2 * q) ≤ |α * ((p : ℝ) - p') - z| := by
        intro z
        have h1 := dist_of_not_dvd α a q Q P hq hcop hdir hPQ δ hδ hnd z
        rw [hδR] at h1
        rw [mul_comm α]
        exact h1
      have := pairRatio_le_of_dist α H P p p' hH (1 / (2 * q)) (by positivity) hdist
      have e : 9 * (P : ℝ) / (2 * (1 / (2 * q)) * H) = 9 * P * q / H := by
        field_simp
      rw [e] at this
      have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
      have : 9 * (P : ℝ) * q / H ≤ 9 * P * Q / H := by
        apply div_le_div_of_nonneg_right _ hH0.le
        exact mul_le_mul_of_nonneg_left hqQ' (by positivity)
      have h0 : 0 ≤ 9 / (2 * Real.sqrt W) := by positivity
      linarith

/-- The primes of a band. -/
def bandPrimes (P : ℕ) : Finset ℕ := (Finset.Ioc P (2 * P)).filter Nat.Prime

theorem mem_bandPrimes {P p : ℕ} (h : p ∈ bandPrimes P) : P < p ∧ p ≤ 2 * P ∧ p.Prime := by
  simp only [bandPrimes, Finset.mem_filter, Finset.mem_Ioc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem floor_band (P : ℕ) : ⌊(P : ℝ)⌋₊ = P ∧ ⌊(P : ℝ) + P⌋₊ = 2 * P := by
  constructor
  · exact Nat.floor_natCast P
  · have : (P : ℝ) + P = ((2 * P : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]

/-- `#B ≤ s · 2P/log P` (the prime count `RVPrimeCount s` at modulus one). -/
theorem card_bandPrimes_le_s {s : ℝ} (hRV : RVPrimeCount s) (P : ℕ) (hP : 2 ≤ P) :
    ((bandPrimes P).card : ℝ) ≤ s * (2 * P / Real.log P) := by
  have h := hRV 1 0 P P le_rfl (Nat.coprime_zero_left 1 |>.mpr rfl)
    (by have : (2 : ℝ) ≤ P := by exact_mod_cast hP
        push_cast; linarith) le_rfl
  obtain ⟨h1, h2⟩ := floor_band P
  rw [h1, h2] at h
  simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one] at h
  refine le_trans ?_ h
  have : bandPrimes P = (Finset.Ioc P (2 * P)).filter (fun m => m.Prime ∧ m % 1 = 0 % 1) := by
    ext m; simp [bandPrimes, Nat.mod_one]
  rw [this]

end

end GelfondSarnak.Morphic
