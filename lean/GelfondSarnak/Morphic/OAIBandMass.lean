import GelfondSarnak.Morphic.OAIWeights
import GelfondSarnak.MorphicInputs.OAIMassProof

/-!
# Mertens-type lower bounds for the band masses `v_C` and `v_Z`

OAI, Section 10, after (10.2): "Mertens' prime harmonic estimate gives
`v_C = (η + o(1)) log B`, `v_Z = (ε − η + o(1)) log B`."

Section 16 uses the lower halves of these asymptotics. Lemma 16.5: "Both bracketed coefficients
exceed `100 log B` for large `B`: `v_C = (η + o(1)) log B`, `κη = 400`, and `β_C(e^κ − 1) < 1`."
Lemma 16.6: "the remaining exponential is
`exp(−(θ/2) v_Z |G| + θ v_Z |E(T) \ G|) ≤ B^{−(ε/10)|G| + ε|E(T) \ G|}` for large `B`, since
`(θ/2)(ε − η) > ε/10` and `θ(ε − η) < ε`."

## Lean form

* `sum_inv_block_ge`: primes in a squaring block,
  `∑_{p ≤ ⌊e^{2y}⌋, y < log p} 1/p ≥ 1/2 − 3/y` for `y ≥ 1`. Proof: by Mertens' first theorem
  in both directions (`log_sub_one_le_sum`, `sum_log_div_le_of_le` of `MertensBounds.lean`) and
  the telescoping bound `∑_{p ≤ N} log p/(p(p − 1)) ≤ 1 + log 2` (`bms_sum_primes_log_div_le`),
  `∑_{e^y < p ≤ N} log p/p ≥ y − 2 − 4 log 2` for `N = ⌊e^{2y}⌋`; there `log p ≤ 2y`.
* `coreMass_ge_log`: `v_C ≥ (η/2) log B` for large `B`.
* `centerMass_ge_log`: `v_Z ≥ ((ε − η)/2) log B` for large `B`.
* `coreMass_le_bandMass`: `v_C ≤ ∑_{p∈S} 1/p`.

For the two band bounds, the range `(B^{1−η}, B]` (resp. `(B^{1−ε}, B^{1−η}]`) of `log p` is
covered by `K = ⌊η log B / log 2⌋` (resp. `⌊(ε − η) log B / log 2⌋`) consecutive squaring blocks
`(2^k a, 2^{k+1} a]`, `a = B^{1−η}` (resp. `a = B^{1−ε}`), each of mass `≥ 1/2 − 3/a`
(`bms_sum_blocks`); since `1/(2 log 2) > 1/2`, this gives the factor `1/2` in front of
`η log B` (resp. `(ε − η) log B`) for large `B` (`bms_mass_ge_log`). Only these lower bounds
(`v_C, v_Z ≫ log B` with the stated constants) are proved, not the full asymptotics.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-! ### `∑_{p ≤ N} log p / (p (p − 1)) ≤ 1 + log 2` -/

/-- Telescoping: `∑_{2 ≤ k ≤ N} log k/(k(k − 1)) + (log(N + 1) + 1)/N ≤ 1 + log 2` for
`N ≥ 1`. -/
theorem bms_sum_Icc_log_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 2 N, Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) +
      (Real.log ((N : ℝ) + 1) + 1) / N ≤ 1 + Real.log 2 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [add_comm]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set m : ℝ := (n : ℝ) with hm
    have hL : Real.log (m + 1 + 1) - Real.log (m + 1) ≤ 1 / (m + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m + 1 + 1) / (m + 1) by positivity)
      have e : (m + 1 + 1) / (m + 1) - 1 = 1 / (m + 1) := by field_simp; ring
      linarith
    have key : Real.log (m + 1) / ((m + 1) * (m + 1 - 1)) +
        (Real.log (m + 1 + 1) + 1) / (m + 1) ≤ (Real.log (m + 1) + 1) / m := by
      have e : (Real.log (m + 1) + 1) / m -
          (Real.log (m + 1) / ((m + 1) * (m + 1 - 1)) + (Real.log (m + 1 + 1) + 1) / (m + 1)) =
          (1 - m * (Real.log (m + 1 + 1) - Real.log (m + 1))) / (m * (m + 1)) := by
        have hm0 : m ≠ 0 := hn0.ne'
        have hm1 : m + 1 ≠ 0 := by positivity
        rw [show m + 1 - 1 = m by ring]
        field_simp
        ring
      have h2 : m * (Real.log (m + 1 + 1) - Real.log (m + 1)) ≤ 1 := by
        calc m * (Real.log (m + 1 + 1) - Real.log (m + 1)) ≤ m * (1 / (m + 1)) :=
              mul_le_mul_of_nonneg_left hL hn0.le
          _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
      have h3 : 0 ≤ (1 - m * (Real.log (m + 1 + 1) - Real.log (m + 1))) / (m * (m + 1)) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    push_cast
    linarith

/-- `∑_{p ≤ N} log p/(p(p − 1)) ≤ 1 + log 2`. -/
theorem bms_sum_primes_log_div_le (N : ℕ) :
    ∑ p ∈ primesUpTo' N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 + Real.log 2 := by
  have hsub : primesUpTo' N ⊆ Finset.Icc 2 (N + 1) := by
    intro p hp
    obtain ⟨hpp, hpN⟩ := mem_primesUpTo'.1 hp
    rw [Finset.mem_Icc]
    exact ⟨hpp.two_le, by omega⟩
  have hnn : ∀ k ∈ Finset.Icc 2 (N + 1), k ∉ primesUpTo' N →
      0 ≤ Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk _
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have h2 := bms_sum_Icc_log_div_le (N + 1) (by omega)
  have h3 : 0 ≤ (Real.log (((N + 1 : ℕ) : ℝ) + 1) + 1) / ((N + 1 : ℕ) : ℝ) := by
    have : 0 ≤ Real.log (((N + 1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by push_cast; linarith)
    positivity
  linarith

/-! ### Primes in a squaring block -/

/-- Primes in a squaring block: `∑_{y < log p ≤ 2y} 1/p ≥ 1/2 − 3/y` for `y ≥ 1`
(stated for the primes `p ≤ ⌊e^{2y}⌋` with `y < log p`). -/
theorem sum_inv_block_ge {y : ℝ} (hy : 1 ≤ y) :
    1 / 2 - 3 / y ≤ ∑ p ∈ (primesUpTo' ⌊Real.exp (2 * y)⌋₊).filter (fun p : ℕ => y < Real.log p),
      (1 : ℝ) / p := by
  set N := ⌊Real.exp (2 * y)⌋₊ with hN
  have hy0 : 0 < y := by linarith
  have hexp2 : 2 ≤ Real.exp (2 * y) := by have := Real.add_one_le_exp (2 * y); linarith
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff _ |>.2 (by linarith)
  have hNlog : 2 * y - Real.log 2 ≤ Real.log N := by
    have h1 : Real.exp (2 * y) / 2 ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp (2 * y)); linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h2
    exact h2
  have hlow := log_sub_one_le_sum hN1
  have hsplit1 : ∑ p ∈ primesUpTo' N, Real.log p / ((p : ℝ) - 1) =
      ∑ p ∈ primesUpTo' N, Real.log p / p +
        ∑ p ∈ primesUpTo' N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (mem_primesUpTo'.1 hp).1
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have htail := bms_sum_primes_log_div_le N
  set hiS := (primesUpTo' N).filter (fun p : ℕ => y < Real.log p) with hhiS
  set loS := (primesUpTo' N).filter (fun p : ℕ => ¬ y < Real.log p) with hloS
  have hsplit2 : ∑ p ∈ primesUpTo' N, Real.log p / p =
      ∑ p ∈ hiS, Real.log p / p + ∑ p ∈ loS, Real.log p / p :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlo : ∑ p ∈ loS, Real.log p / p ≤ y + Real.log 4 := by
    have hx1 : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy0.le
    have hm := sum_log_div_le_of_le hx1 loS (by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        have hpp := (mem_primesUpTo'.1 hp1).1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        refine ⟨hpp, ?_⟩
        calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
          _ ≤ Real.exp y := Real.exp_le_exp.2 (not_lt.1 hp2))
    rwa [Real.log_exp] at hm
  have hhi : ∑ p ∈ hiS, Real.log p / p ≤ 2 * y * ∑ p ∈ hiS, (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp1, _⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpp, hpn⟩ := mem_primesUpTo'.1 hp1
    have hlog := log_le_of_le_floor_exp hpp.pos hpn
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hlog hp0.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog2 := Real.log_two_lt_d9
  have hS : 2 * y * (1 / 2 - 3 / y) ≤ 2 * y * ∑ p ∈ hiS, (1 : ℝ) / p := by
    have e : 2 * y * (1 / 2 - 3 / y) = y - 6 := by field_simp; ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left hS (by positivity)

/-! ### Covering a range of `log p` by squaring blocks -/

/-- `K` consecutive squaring blocks `(2^k a, 2^{k+1} a]`, `0 ≤ k < K`, of `log p`: if `s`
contains every prime `p ≤ ⌊e^{2^K a}⌋` with `a < log p`, then `∑_{p∈s} 1/p ≥ K (1/2 − 3/a)`. -/
theorem bms_sum_blocks {a : ℝ} (ha : 1 ≤ a) (K : ℕ) (s : Finset ℕ)
    (hs : ∀ p : ℕ, p.Prime → p ≤ ⌊Real.exp (2 ^ K * a)⌋₊ → a < Real.log p → p ∈ s) :
    (K : ℝ) * (1 / 2 - 3 / a) ≤ ∑ p ∈ s, (1 : ℝ) / p := by
  induction K generalizing s with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul]
    exact Finset.sum_nonneg fun p _ => by positivity
  | succ K ih =>
    set y : ℝ := 2 ^ K * a with hy
    have ha0 : 0 < a := by linarith
    have hay : a ≤ y := le_mul_of_one_le_left ha0.le (one_le_pow₀ (by norm_num))
    have hy2 : (2 : ℝ) ^ (K + 1) * a = 2 * y := by rw [hy, pow_succ]; ring
    set s₁ := s.filter (fun p : ℕ => Real.log p ≤ y) with hs₁
    set s₂ := s.filter (fun p : ℕ => ¬ Real.log p ≤ y) with hs₂
    have h1 := ih s₁ (by
      intro p hpp hpn hap
      have hlog := log_le_of_le_floor_exp hpp.pos hpn
      refine Finset.mem_filter.2 ⟨hs p hpp (le_trans hpn (Nat.floor_le_floor ?_)) hap, hlog⟩
      rw [hy2]
      exact Real.exp_le_exp.2 (by linarith))
    have hblock := sum_inv_block_ge (le_trans ha hay)
    have h2 : ∑ p ∈ (primesUpTo' ⌊Real.exp (2 * y)⌋₊).filter (fun p : ℕ => y < Real.log p),
        (1 : ℝ) / p ≤ ∑ p ∈ s₂, (1 : ℝ) / p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity
      intro p hp
      obtain ⟨hp1, hyp⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, hpn⟩ := mem_primesUpTo'.1 hp1
      refine Finset.mem_filter.2 ⟨hs p hpp ?_ (lt_of_le_of_lt hay hyp), not_le.2 hyp⟩
      rw [hy2]
      exact hpn
    have hsplit : ∑ p ∈ s, (1 : ℝ) / p = ∑ p ∈ s₁, (1 : ℝ) / p + ∑ p ∈ s₂, (1 : ℝ) / p :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h3 : 3 / y ≤ 3 / a := div_le_div_of_nonneg_left (by norm_num) ha0 hay
    push_cast
    rw [add_mul, one_mul]
    linarith

/-- The band-mass bound: if `s B` contains every prime `p ≤ ⌊e^{B^{α+d}}⌋` with
`B^α < log p` (`α, d > 0`), then `∑_{p ∈ s B} 1/p ≥ (d/2) log B` for large `B`. -/
theorem bms_mass_ge_log {α d : ℝ} (hα : 0 < α) (hd : 0 < d) (s : ℝ → Finset ℕ)
    (hs : ∀ B : ℝ, 1 ≤ B → ∀ p : ℕ, p.Prime → p ≤ ⌊Real.exp (B ^ (α + d))⌋₊ →
      B ^ α < Real.log p → p ∈ s B) :
    ∀ᶠ B : ℝ in atTop, d / 2 * Real.log B ≤ ∑ p ∈ s B, (1 : ℝ) / p := by
  filter_upwards [(tendsto_rpow_atTop hα).eventually_ge_atTop 60,
    Real.tendsto_log_atTop.eventually_ge_atTop (4 / d), eventually_ge_atTop (1 : ℝ)]
    with B hBα hlogB hB1
  have hB0 : 0 < B := by linarith
  set a := B ^ α with ha
  set L := Real.log B with hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' := Real.log_two_lt_d9
  have hdL : 4 ≤ d * L := by rw [div_le_iff₀ hd] at hlogB; linarith
  set M := d * L with hM
  set K := ⌊M / Real.log 2⌋₊ with hK
  have hKle : (K : ℝ) ≤ M / Real.log 2 := Nat.floor_le (by positivity)
  have hKge : M / Real.log 2 - 1 ≤ K := by
    have := Nat.lt_floor_add_one (M / Real.log 2); linarith
  have h2K : (2 : ℝ) ^ K ≤ B ^ d := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hB0]
    apply Real.exp_le_exp.2
    rw [le_div_iff₀ hlog2] at hKle
    linarith
  have hup : (2 : ℝ) ^ K * a ≤ B ^ (α + d) := by
    rw [Real.rpow_add hB0, mul_comm (B ^ α)]
    exact mul_le_mul_of_nonneg_right h2K (by positivity)
  have hmass := bms_sum_blocks (a := a) (by linarith) K (s B) (fun p hpp hpn hap =>
    hs B hB1 p hpp (le_trans hpn (Nat.floor_le_floor (Real.exp_le_exp.2 hup))) hap)
  have h3a : 3 / a ≤ 1 / 20 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hq : 1.4 * M ≤ M / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    nlinarith
  have e : d / 2 * L = M / 2 := by rw [hM]; ring
  rw [e]
  calc M / 2 ≤ (1.4 * M - 1) * (9 / 20) := by linarith
    _ ≤ (K : ℝ) * (1 / 2 - 3 / a) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (Nat.cast_nonneg K)
    _ ≤ _ := hmass

/-! ### The targets -/

/-- OAI, after (10.2), lower half of `v_C = (η + o(1)) log B`: `v_C ≥ (η/2) log B` for large
`B`. -/
theorem coreMass_ge_log : ∀ᶠ B : ℝ in atTop, oaiEta / 2 * Real.log B ≤ coreMass B := by
  have hη := oai_params
  have h := bms_mass_ge_log (α := 1 - oaiEta) (d := oaiEta) (by linarith) hη.2.1 coreBand (by
    intro B _ p hpp hpn hap
    rw [show 1 - oaiEta + oaiEta = 1 by ring, Real.rpow_one] at hpn
    simp only [coreBand, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpp, hap, log_le_of_le_floor_exp hpp.pos hpn⟩)
  filter_upwards [h] with B hB
  exact hB

/-- OAI, after (10.2), lower half of `v_Z = (ε − η + o(1)) log B`: `v_Z ≥ ((ε − η)/2) log B`
for large `B`. -/
theorem centerMass_ge_log :
    ∀ᶠ B : ℝ in atTop, (oaiEps - oaiEta) / 2 * Real.log B ≤ centerMass B := by
  have hη := oai_params
  have h := bms_mass_ge_log (α := 1 - oaiEps) (d := oaiEps - oaiEta) (by linarith)
    (by linarith) centerBand (by
    intro B hB p hpp hpn hap
    rw [show 1 - oaiEps + (oaiEps - oaiEta) = 1 - oaiEta by ring] at hpn
    have hmono : B ^ (1 - oaiEta) ≤ B := by
      calc B ^ (1 - oaiEta) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
        _ = B := Real.rpow_one B
    have hpB := le_trans hpn (Nat.floor_le_floor (Real.exp_le_exp.2 hmono))
    simp only [centerBand, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpp, hap, log_le_of_le_floor_exp hpp.pos hpn⟩)
  filter_upwards [h] with B hB
  exact hB

/-- `v_C ≤ ∑_{p∈S} 1/p`. -/
theorem coreMass_le_bandMass (B : ℝ) : coreMass B ≤ bandMass B :=
  Finset.sum_le_sum_of_subset_of_nonneg (coreBand_sub B) fun _ _ _ => by positivity

end

end GelfondSarnak.Morphic
