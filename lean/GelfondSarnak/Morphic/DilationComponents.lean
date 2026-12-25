import GelfondSarnak.Morphic.ProofInputs
import GelfondSarnak.Morphic.CommonModelAssembly

/-!
# The normalized multiplicative summands of the residue expansion

Paper, proof of Lemma d:short-projected, major arcs: "For a class `r`, put `d = (r,q)`; the
character expansion in [OAI, Lemmas 18.2–18.3], with modulus `q/d` and dilation `d`, has absolute
coefficient mass at most `2^{ω(d)} ≤ q`. Its normalized multiplicative summands are one-bounded
and agree with a character outside the primes of `q`. They are periodic modulo `q²`: at a prime
of `d`, the displayed local factors in [OAI, (18.3)–(18.5)] only impose zero, exact, or
lower-bounded valuations, with the remaining character, on each of the finitely many valuation
classes, evaluated after removal of a fixed divisor of `d`."

The summands are `LambertDigits`'s `dilationComponent d (naturalCharacter χ) E` (`χ` modulo
`m = q/d`, `E ⊆` primes of `d`), as in `ResidueIndicatorComponentsStatement`.

* `dilationComponent_eq`: for `n ≥ 1` the component is `χ(n/(d,n))` if every prime `p ∣ d` that
  divides `n` lies outside `E` and divides `n` at least to its order in `d`, and `0` otherwise
  (the valuation classes and the removal of the divisor `(d,n)` of `d`);
* `dilationComponent_modEq`: periodicity modulo `d·m` (so modulo `q`, finer than `q²`);
* `isCharLike_dilationComponent`: one-bounded, multiplicative, equal to `χ` at the primes not
  dividing `d`;
* `two_pow_card_primeFactors_le`: `2^{ω(d)} ≤ d`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped BigOperators ComplexConjugate

/-! ### The natural character -/

section Natural

variable {m : ℕ} (χ : DirichletCharacter ℂ m)

theorem naturalCharacter_mul (x y : ℕ) :
    naturalCharacter χ (x * y) = naturalCharacter χ x * naturalCharacter χ y := by
  simp [naturalCharacter]

theorem naturalCharacter_one : naturalCharacter χ 1 = 1 := by
  simp [naturalCharacter]

theorem naturalCharacter_prod {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    naturalCharacter χ (∏ i ∈ s, g i) = ∏ i ∈ s, naturalCharacter χ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [naturalCharacter_one]
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, naturalCharacter_mul, ih]

theorem norm_naturalCharacter_le (x : ℕ) : ‖naturalCharacter χ x‖ ≤ 1 :=
  DirichletCharacter.norm_le_one χ _

theorem naturalCharacter_modEq {x y : ℕ} (h : x ≡ y [MOD m]) :
    naturalCharacter χ x = naturalCharacter χ y := by
  unfold naturalCharacter
  rw [(ZMod.natCast_eq_natCast_iff x y m).mpr h]

end Natural

/-! ### Functions given by their prime-power values -/

theorem fromPrimePowers_eq_prod (F : ℕ → ℕ → ℂ) (n : ℕ) :
    fromPrimePowers F n = ∏ p ∈ n.primeFactors, F p (n.factorization p) := by
  rw [fromPrimePowers, Finsupp.prod, Nat.support_factorization]

theorem fromPrimePowers_mul (F : ℕ → ℕ → ℂ) {x y : ℕ} (hxy : x.Coprime y) :
    fromPrimePowers F (x * y) = fromPrimePowers F x * fromPrimePowers F y := by
  unfold fromPrimePowers
  rw [Nat.factorization_mul_of_coprime hxy]
  refine Finsupp.prod_add_index_of_disjoint ?_ F
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hxy.disjoint_primeFactors

theorem norm_fromPrimePowers_le (F : ℕ → ℕ → ℂ) (hF : ∀ p k, ‖F p k‖ ≤ 1) (n : ℕ) :
    ‖fromPrimePowers F n‖ ≤ 1 := by
  rw [fromPrimePowers_eq_prod]
  refine (Finset.norm_prod_le _ _).trans ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => hF p _

theorem fromPrimePowers_prime (F : ℕ → ℕ → ℂ) {p : ℕ} (hp : p.Prime) (h0 : F p 0 = 1) :
    fromPrimePowers F p = F p 1 := by
  rw [fromPrimePowers, hp.factorization, Finsupp.prod_single_index h0]

/-! ### The dilation components -/

section Dilation

variable {m : ℕ} (χ : DirichletCharacter ℂ m) (a : ℕ) (E : Finset ℕ)

/-- The local factor of `dilationComponent a (naturalCharacter χ) E` at `p^k`. -/
def dilFactor (p k : ℕ) : ℂ :=
  if p ∈ a.primeFactors then
    if p ∈ E then dilationC a (naturalCharacter χ) p k else dilationB a (naturalCharacter χ) p k
  else naturalCharacter χ (p ^ k)

theorem dilationComponent_eq_from :
    dilationComponent a (naturalCharacter χ) E = fromPrimePowers (dilFactor χ a E) := rfl

theorem norm_dilFactor_le (p k : ℕ) : ‖dilFactor χ a E p k‖ ≤ 1 := by
  unfold dilFactor dilationC dilationB dilationLocal
  split_ifs <;> simp [norm_naturalCharacter_le]

/-- Closed form of the dilation component for `n ≥ 1`: the valuation classes at the primes of
`a` and the character after removal of the divisor `(a, n)` of `a`. -/
theorem dilationComponent_eq {n : ℕ} (hn : n ≠ 0) (ha : a ≠ 0) :
    dilationComponent a (naturalCharacter χ) E n =
      if ∀ p ∈ a.primeFactors, p ∣ n → p ∉ E ∧ a.factorization p ≤ n.factorization p then
        naturalCharacter χ (n / Nat.gcd a n) else 0 := by
  rw [dilationComponent_eq_from, fromPrimePowers_eq_prod]
  have hg : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
  have hfac : ∀ p, (n / Nat.gcd a n).factorization p =
      n.factorization p - min (a.factorization p) (n.factorization p) := by
    intro p
    rw [Nat.factorization_div hg, Nat.factorization_gcd ha hn]
    rfl
  split_ifs with hc
  · have key : ∀ p ∈ n.primeFactors, dilFactor χ a E p (n.factorization p) =
        naturalCharacter χ (p ^ (n / Nat.gcd a n).factorization p) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hk : n.factorization p ≠ 0 := (hpp.factorization_pos_of_dvd hn hpn).ne'
      by_cases hpa : p ∈ a.primeFactors
      · obtain ⟨hE, hle⟩ := hc p hpa hpn
        rw [dilFactor, if_pos hpa, if_neg hE, dilationB, if_neg hk, dilationLocal,
          if_neg (not_lt.mpr hle), hfac, min_eq_left hle]
      · have ha0 : a.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hpa
        rw [dilFactor, if_neg hpa, hfac, ha0, Nat.zero_min, Nat.sub_zero]
    rw [Finset.prod_congr rfl key, ← naturalCharacter_prod]
    congr 1
    have hd0 : n / Nat.gcd a n ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hg)
        (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hn))).ne'
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    rw [Finsupp.prod, Nat.support_factorization]
    symm
    refine Finset.prod_subset (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg) hn) ?_
    intro p _ hp
    have : (n / Nat.gcd a n).factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    rw [this, pow_zero]
  · push Not at hc
    obtain ⟨p, hpa, hpn, hp⟩ := hc
    have hpp := Nat.prime_of_mem_primeFactors hpa
    have hpn' : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn⟩
    have hk : n.factorization p ≠ 0 := (hpp.factorization_pos_of_dvd hn hpn).ne'
    refine Finset.prod_eq_zero hpn' ?_
    rw [dilFactor, if_pos hpa]
    by_cases hE : p ∈ E
    · rw [if_pos hE, dilationC, if_neg hk]
    · rw [if_neg hE, dilationB, if_neg hk, dilationLocal, if_pos (hp hE)]

/-- Periodicity of the dilation components modulo `a·m` (`χ` modulo `m`). -/
theorem dilationComponent_modEq (ha : a ≠ 0) {n n' : ℕ} (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : n ≡ n' [MOD a * m]) :
    dilationComponent a (naturalCharacter χ) E n =
      dilationComponent a (naturalCharacter χ) E n' := by
  rw [dilationComponent_eq χ a E hn ha, dilationComponent_eq χ a E hn' ha]
  have ha' : n ≡ n' [MOD a] := Nat.ModEq.of_mul_right m h
  have hdvd : ∀ d, d ∣ a → (d ∣ n ↔ d ∣ n') := fun d hd => ha'.dvd_iff hd
  have hp : ∀ p ∈ a.primeFactors, (p ∣ n ↔ p ∣ n') ∧
      (a.factorization p ≤ n.factorization p ↔ a.factorization p ≤ n'.factorization p) := by
    intro p hpa
    have hpp := Nat.prime_of_mem_primeFactors hpa
    refine ⟨hdvd p (Nat.dvd_of_mem_primeFactors hpa), ?_⟩
    rw [← hpp.pow_dvd_iff_le_factorization hn, ← hpp.pow_dvd_iff_le_factorization hn']
    exact hdvd _ (Nat.ordProj_dvd a p)
  have hcond : (∀ p ∈ a.primeFactors, p ∣ n → p ∉ E ∧ a.factorization p ≤ n.factorization p) ↔
      (∀ p ∈ a.primeFactors, p ∣ n' → p ∉ E ∧ a.factorization p ≤ n'.factorization p) := by
    constructor
    · intro H p hpa hpn
      obtain ⟨h1, h2⟩ := hp p hpa
      obtain ⟨hE, hle⟩ := H p hpa (h1.mpr hpn)
      exact ⟨hE, h2.mp hle⟩
    · intro H p hpa hpn
      obtain ⟨h1, h2⟩ := hp p hpa
      obtain ⟨hE, hle⟩ := H p hpa (h1.mp hpn)
      exact ⟨hE, h2.mpr hle⟩
  have hgcd : Nat.gcd a n = Nat.gcd a n' := by
    rw [Nat.gcd_comm, Nat.gcd_comm a n']
    exact ha'.gcd_eq
  split_ifs with h1 h2 h2
  · apply naturalCharacter_modEq
    set g := Nat.gcd a n with hgdef
    have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)).ne'
    have hgn : g ∣ n := Nat.gcd_dvd_right a n
    have hgn' : g ∣ n' := by rw [hgcd]; exact Nat.gcd_dvd_right a n'
    have hga : g ∣ a := Nat.gcd_dvd_left a n
    rw [← hgcd]
    have e1 : n = g * (n / g) := (Nat.mul_div_cancel' hgn).symm
    have e2 : n' = g * (n' / g) := (Nat.mul_div_cancel' hgn').symm
    have e3 : a * m = g * (a / g * m) := by
      rw [← mul_assoc, Nat.mul_div_cancel' hga]
    have h' : g * (n / g) ≡ g * (n' / g) [MOD g * (a / g * m)] := by
      rw [← e1, ← e2, ← e3]; exact h
    exact (Nat.ModEq.mul_left_cancel' hg0 h').of_mul_left _
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · rfl

/-- The dilation components are one-bounded, multiplicative and agree with `χ` at the primes not
dividing `a`. -/
theorem isCharLike_dilationComponent (hm : 1 ≤ m) :
    IsCharLike (dilationComponent a (naturalCharacter χ) E) := by
  rw [dilationComponent_eq_from]
  refine ⟨fun n => norm_fromPrimePowers_le _ (norm_dilFactor_le χ a E) n,
    fun x y _ _ hxy => fromPrimePowers_mul _ hxy, m, hm, χ, a.primeFactors, ?_⟩
  intro p hp hpa
  have h0 : dilFactor χ a E p 0 = 1 := by
    rw [dilFactor, if_neg hpa, pow_zero, naturalCharacter_one]
  rw [fromPrimePowers_prime _ hp h0, dilFactor, if_neg hpa, pow_one]
  rfl

theorem norm_dilationComponent_le (n : ℕ) :
    ‖dilationComponent a (naturalCharacter χ) E n‖ ≤ 1 :=
  norm_fromPrimePowers_le _ (norm_dilFactor_le χ a E) n

end Dilation

/-- `2^{ω(a)} ≤ a` for `a ≥ 1`. -/
theorem two_pow_card_primeFactors_le {a : ℕ} (ha : a ≠ 0) : 2 ^ a.primeFactors.card ≤ a :=
  calc 2 ^ a.primeFactors.card ≤ ∏ p ∈ a.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.prod_primeFactors_dvd a)

end

end GelfondSarnak.Morphic
