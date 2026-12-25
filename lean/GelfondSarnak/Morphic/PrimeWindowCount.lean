import GelfondSarnak.Morphic.MinorShortProof
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.Jacobsthal.Primes.ProgressionPrimeUpper

/-!
# The prime count of (d:minor-short) from `LambertDigits`

Paper, proof of Lemma d:short-projected, display (d:minor-short), uses "the Brun–Titchmarsh
interval bound [RV, Lemma 14], with interval length `P` and modulus `q`" and the same bound at
modulus one. Only counts of primes enter (`RVPrimeCount`); prime powers, which RV Lemma 14 weights by
`Λ(m)/log m`, are dropped there. The constant `2` of RV Lemma 14 is not needed either: the
estimate (d:minor-short) has an unspecified constant.

`LambertDigits` proves the prime count with an unspecified constant, `progression_prime_upper`
(`LambertDigits.ThirdParty.Arithmetic.Erdos970.ErdosPrimeInputs.ProgressionPrimeUpper`): the
number of `i < N` with `a + qi` prime is at most `C J (q/φ(q)) / log J` for `J ≥ J₀`,
`|N − J| ≤ 1`.

* `card_ap_primes_le_primeIndices`: the primes of `(A, A+B]` congruent to `a` modulo `d` are
  `m₀ + d i` with `i < N` for any `N ≥ B/d` (`m₀` the least of them);
* `exists_rvPrimeCount`: `RVPrimeCount s` for some `s ≥ 1` (for `B/d ≥ J₀` from `LambertDigits` with
  `J = N = ⌈B/d⌉`, for `B/d < J₀` from the trivial bound `N ≤ 2B/d` and `log(B/d) < log J₀`);
* `minorShort_holds`: display (d:minor-short), from `minorShort_of_count`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open LambertDigits.ThirdParty.Arithmetic.Erdos970.ErdosPrimeInputs

/-- The primes of `(A, A+B]` congruent to `a` modulo `d` inject into the indices `i < N` of a
progression `m₀ + d i` with prime value, as soon as `B/d ≤ N`. -/
theorem card_ap_primes_le_primeIndices (d a : ℕ) (A B : ℝ) (hd : 1 ≤ d) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (N : ℕ) (hN : B / d ≤ N) :
    ∃ a₀ : ℤ, ((Finset.Ioc ⌊A⌋₊ ⌊A + B⌋₊).filter (fun m => m.Prime ∧ m % d = a % d)).card ≤
      (AffinePrimeSieve.primeIndices N a₀ d).card := by
  set S := (Finset.Ioc ⌊A⌋₊ ⌊A + B⌋₊).filter (fun m => m.Prime ∧ m % d = a % d) with hSdef
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨0, by rw [hS]; simp⟩
  set m₀ := S.min' hS with hm₀def
  have hm₀ : m₀ ∈ S := S.min'_mem hS
  have hmem : ∀ m ∈ S, ⌊A⌋₊ < m ∧ m ≤ ⌊A + B⌋₊ ∧ m.Prime ∧ m % d = a % d := by
    intro m hm
    rw [hSdef, Finset.mem_filter, Finset.mem_Ioc] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- every element is `m₀ + d * ((m - m₀) / d)`
  have hkey : ∀ m ∈ S, m₀ + d * ((m - m₀) / d) = m := by
    intro m hm
    have hle : m₀ ≤ m := S.min'_le m hm
    have hmod : m % d = m₀ % d := by rw [(hmem m hm).2.2.2, (hmem m₀ hm₀).2.2.2]
    have hdvd : d ∣ m - m₀ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    rw [Nat.mul_div_cancel' hdvd, Nat.add_sub_of_le hle]
  refine ⟨(m₀ : ℤ), Finset.card_le_card_of_injOn (fun m => (m - m₀) / d) ?_ ?_⟩
  · intro m hm
    have hm' : m ∈ S := by simpa using hm
    obtain ⟨h1, h2, h3, -⟩ := hmem m hm'
    have hk := hkey m hm'
    have hm₀A : A < m₀ := by
      have := Nat.lt_floor_add_one A
      have h := (hmem m₀ hm₀).1
      have : ((⌊A⌋₊ : ℕ) : ℝ) + 1 ≤ m₀ := by exact_mod_cast h
      linarith
    have hmAB : (m : ℝ) ≤ A + B := by
      have := Nat.floor_le (show 0 ≤ A + B by linarith)
      have : (m : ℝ) ≤ ⌊A + B⌋₊ := by exact_mod_cast h2
      linarith
    show (m - m₀) / d ∈ (↑(AffinePrimeSieve.primeIndices N (m₀ : ℤ) d) : Set ℕ)
    rw [Finset.mem_coe]
    unfold AffinePrimeSieve.primeIndices AffinePrimeSieve.value
    rw [Finset.mem_filter, Finset.mem_range]
    have hval : (m₀ : ℤ) + (d : ℤ) * (((m - m₀) / d : ℕ) : ℤ) = (m : ℤ) := by
      exact_mod_cast hk
    refine ⟨?_, ?_, ?_⟩
    · -- the index is below `N`
      have hlt : (d : ℝ) * (((m - m₀) / d : ℕ) : ℝ) < B := by
        have : (m₀ : ℝ) + d * (((m - m₀) / d : ℕ) : ℝ) = m := by exact_mod_cast hk
        linarith
      have hi : (((m - m₀) / d : ℕ) : ℝ) < N := by
        refine lt_of_lt_of_le ?_ hN
        rw [lt_div_iff₀ hd0]
        linarith
      exact_mod_cast hi
    · rw [hval, Int.natAbs_natCast]; exact h3
    · rw [hval]; exact Int.natCast_nonneg m
  · intro m hm m' hm' h
    have hm1 : m ∈ S := by simpa using hm
    have hm2 : m' ∈ S := by simpa using hm'
    have e1 := hkey m hm1
    have e2 := hkey m' hm2
    simp only at h
    rw [← e1, ← e2, h]

/-- Proof of the prime count of (d:minor-short) with some constant, from
`progression_prime_upper` of `LambertDigits`. -/
theorem exists_rvPrimeCount : ∃ s : ℝ, 1 ≤ s ∧ RVPrimeCount s := by
  obtain ⟨C, J₀, hC, hJ₀, hPU⟩ := ProgressionPrimeUpper.progression_prime_upper
  refine ⟨max 1 (max C (Real.log J₀)), le_max_left _ _, ?_⟩
  intro d a A B hd _ha hB hBA
  set s := max 1 (max C (Real.log J₀)) with hs
  have hsC : C ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hsJ : Real.log J₀ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ A := by linarith
  set R := B / d with hRdef
  have hR1 : 1 < R := (one_lt_div hd0).mpr hB
  set L := Real.log R with hLdef
  have hL : 0 < L := Real.log_pos hR1
  set N := ⌈R⌉₊ with hNdef
  have hRN : R ≤ N := Nat.le_ceil R
  have hNR : (N : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨a₀, hcard⟩ := card_ap_primes_le_primeIndices d a A B hd hA (by linarith) N hRN
  have htot0 : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hratio : 1 ≤ (d : ℝ) / Nat.totient d := (one_le_div htot0).mpr htot
  have hrhs : 2 * B / ((Nat.totient d : ℝ) * Real.log (B / d)) =
      2 * R * ((d : ℝ) / Nat.totient d) / L := by
    rw [hLdef, hRdef]; field_simp
  rw [hrhs]
  have hcard' : ((((Finset.Ioc ⌊A⌋₊ ⌊A + B⌋₊).filter
      (fun m => m.Prime ∧ m % d = a % d)).card : ℕ) : ℝ) ≤
      ((AffinePrimeSieve.primeIndices N a₀ d).card : ℝ) := by exact_mod_cast hcard
  refine hcard'.trans ?_
  have hpos : 0 ≤ 2 * R * ((d : ℝ) / Nat.totient d) / L := by positivity
  by_cases hbig : J₀ ≤ R
  · have h := hPU N a₀ d N (hbig.trans hRN) (by omega) (by simp)
    have hlogN : L ≤ Real.log N := Real.log_le_log (by linarith) hRN
    calc ((AffinePrimeSieve.primeIndices N a₀ d).card : ℝ)
        ≤ C * N * ((d : ℝ) / Nat.totient d) / Real.log N := h
      _ ≤ C * (2 * R) * ((d : ℝ) / Nat.totient d) / L := by
          apply div_le_div₀ (by positivity) _ hL hlogN
          gcongr
          linarith
      _ = C * (2 * R * ((d : ℝ) / Nat.totient d) / L) := by ring
      _ ≤ s * (2 * R * ((d : ℝ) / Nat.totient d) / L) := mul_le_mul_of_nonneg_right hsC hpos
  · push Not at hbig
    have hcardN : ((AffinePrimeSieve.primeIndices N a₀ d).card : ℝ) ≤ N := by
      have : (AffinePrimeSieve.primeIndices N a₀ d).card ≤ N := by
        unfold AffinePrimeSieve.primeIndices
        exact (Finset.card_filter_le _ _).trans (Finset.card_range N).le
      exact_mod_cast this
    have hLJ : L ≤ Real.log J₀ := Real.log_le_log (by linarith) hbig.le
    have h2 : 2 * R ≤ s * (2 * R * ((d : ℝ) / Nat.totient d) / L) := by
      rw [show s * (2 * R * ((d : ℝ) / Nat.totient d) / L) =
          s * (2 * R * ((d : ℝ) / Nat.totient d)) / L by ring, le_div_iff₀ hL]
      have h3 : L * (2 * R * 1) ≤ s * (2 * R * ((d : ℝ) / Nat.totient d)) :=
        mul_le_mul (hLJ.trans hsJ) (mul_le_mul_of_nonneg_left hratio (by linarith)) (by linarith)
          (by linarith [le_max_left 1 (max C (Real.log J₀))])
      linarith
    linarith

/-- Proof of display (d:minor-short) (Paper, proof of Lemma d:short-projected) from the
`LambertDigits` prime count in progressions, `progression_prime_upper`, through
`exists_rvPrimeCount`. -/
theorem minorShort_holds : MinorShort := by
  obtain ⟨κ, hκ, h⟩ := exists_rvPrimeCount
  exact minorShort_of_count hκ h

end

end GelfondSarnak.Morphic
