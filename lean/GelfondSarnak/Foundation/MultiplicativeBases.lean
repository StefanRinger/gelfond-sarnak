module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.GCDMonoid.Finset
public import GelfondSarnak.Foundation.Tactics

@[expose] public section

/-!
# Multiplicative dependence of integer bases

Positive powers define an equivalence relation. Every finite family in one
class is represented by positive powers of a common integer base. This part
uses the natural-number factorization theorem in Mathlib and does not assume
that the bases are prime or pairwise coprime.
-/

set_option autoImplicit false

namespace GelfondSarnak

/-- Paper: b:mb-class. Two bases have equal positive powers. -/
def MultiplicativelyDependent (a b : ℕ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ a ^ m = b ^ n

/-- Paper: b:mb-class. Dependence is reflexive. -/
theorem MultiplicativelyDependent.refl (a : ℕ) : MultiplicativelyDependent a a :=
  ⟨1, 1, by omega, by omega, rfl⟩

/-- Paper: b:mb-class. Dependence is symmetric. -/
theorem MultiplicativelyDependent.symm {a b : ℕ}
    (h : MultiplicativelyDependent a b) : MultiplicativelyDependent b a := by
  obtain ⟨m, n, hm, hn, h⟩ := h
  exact ⟨n, m, hn, hm, h.symm⟩

/-- Paper: b:mb-class. Dependence is transitive. -/
theorem MultiplicativelyDependent.trans {a b c : ℕ}
    (hab : MultiplicativelyDependent a b) (hbc : MultiplicativelyDependent b c) :
    MultiplicativelyDependent a c := by
  obtain ⟨m, n, hm, hn, hab⟩ := hab
  obtain ⟨p, q, hp, hq, hbc⟩ := hbc
  refine ⟨m * p, q * n, Nat.mul_pos hm hp, Nat.mul_pos hq hn, ?_⟩
  calc
    a ^ (m * p) = (a ^ m) ^ p := pow_mul _ _ _
    _ = (b ^ n) ^ p := by rw [hab]
    _ = (b ^ p) ^ n := by simp only [← pow_mul, Nat.mul_comm]
    _ = (c ^ q) ^ n := by rw [hbc]
    _ = c ^ (q * n) := (pow_mul _ _ _).symm

/-- Paper: b:mb-class. Positive powers of the same base are dependent. -/
theorem common_power_dependent (u k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    MultiplicativelyDependent (u ^ k) (u ^ l) := by
  exact ⟨l, k, hl, hk, by simp only [← pow_mul, Nat.mul_comm]⟩

/-- Paper: b:mb-class. A pair of dependent valid bases has a common root. -/
theorem exists_common_base_pair {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : MultiplicativelyDependent a b) :
    ∃ u k l : ℕ, 2 ≤ u ∧ 0 < k ∧ 0 < l ∧ a = u ^ k ∧ b = u ^ l := by
  obtain ⟨m, n, hm, hn, hpow⟩ := h
  obtain ⟨u, hau, hbu⟩ :=
    Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (Nat.ne_of_gt hm)) hpow
  have hk : 0 < n / Nat.gcd m n := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp only [hz, pow_zero] at hau
    omega
  have hl : 0 < m / Nat.gcd m n := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp only [hz, pow_zero] at hbu
    omega
  have hu : 2 ≤ u := by
    by_contra hu
    have hu01 : u = 0 ∨ u = 1 := by omega
    rcases hu01 with rfl | rfl
    · simp only [zero_pow (Nat.ne_of_gt hk)] at hau
      omega
    · simp only [one_pow] at hau
      omega
  exact ⟨u, n / Nat.gcd m n, m / Nat.gcd m n, hu, hk, hl, hau, hbu⟩

/-- Paper: b:mb-class. Dependence is equivalent to a common integer base. -/
theorem dependent_iff_common_base {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    MultiplicativelyDependent a b ↔
      ∃ u k l : ℕ, 2 ≤ u ∧ 0 < k ∧ 0 < l ∧ a = u ^ k ∧ b = u ^ l := by
  constructor
  · exact exists_common_base_pair ha hb
  · rintro ⟨u, k, l, _, hk, hl, rfl, rfl⟩
    exact common_power_dependent u k l hk hl

/-- Paper: b:mb-class. The common-root construction extends to finite families. -/
theorem exists_common_base_finset {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (r : ℕ) (hr : 2 ≤ r) (hq : ∀ i ∈ s, 2 ≤ q i)
    (hdep : ∀ i ∈ s, MultiplicativelyDependent r (q i)) :
    ∃ u a : ℕ, 2 ≤ u ∧ 0 < a ∧ r = u ^ a ∧
      ∀ i ∈ s, ∃ k : ℕ, 0 < k ∧ q i = u ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r, 1, hr, by omega, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, a, hu, ha, hra, hrest⟩ := ih
      (fun j hj => hq j (Finset.mem_insert_of_mem hj))
      (fun j hj => hdep j (Finset.mem_insert_of_mem hj))
    obtain ⟨m, n, hm, hn, hmn⟩ := hdep i (Finset.mem_insert_self _ _)
    have hudep : MultiplicativelyDependent u (q i) := by
      refine ⟨a * m, n, Nat.mul_pos ha hm, hn, ?_⟩
      rw [pow_mul, ← hra]
      exact hmn
    obtain ⟨v, b, c, hv, hb, hc, huv, hqv⟩ :=
      exists_common_base_pair hu (hq i (Finset.mem_insert_self _ _)) hudep
    refine ⟨v, b * a, hv, Nat.mul_pos hb ha, ?_, ?_⟩
    · rw [hra, huv, pow_mul]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨c, hc, hqv⟩
      · obtain ⟨k, hk, hqk⟩ := hrest j hj
        exact ⟨b * k, Nat.mul_pos hb hk, by rw [hqk, huv, pow_mul]⟩

/-- Paper: b:mb-class. Any finite nonempty dependence class has a common base. -/
theorem exists_common_base_family {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hdep : ∀ i j, MultiplicativelyDependent (q i) (q j)) :
    ∃ u : ℕ, 2 ≤ u ∧ ∃ k : ι → ℕ, (∀ i, 0 < k i) ∧ (∀ i, q i = u ^ k i) := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  obtain ⟨u, a, hu, _, _, h⟩ := exists_common_base_finset Finset.univ q (q i₀)
    (hq i₀) (by simpa using hq) (by simpa using hdep i₀)
  have h' : ∀ i, ∃ k : ℕ, 0 < k ∧ q i = u ^ k := fun i => h i (Finset.mem_univ _)
  choose k hk hqk using h'
  exact ⟨u, hu, k, hk, hqk⟩

/-- Paper: b:mb-class. The least common exponent of a finite family. -/
def commonExponent {ι : Type*} [Fintype ι] (k : ι → ℕ) : ℕ :=
  Finset.univ.lcm k

/-- Paper: b:mb-class. Every component exponent divides the common exponent. -/
theorem dvd_commonExponent {ι : Type*} [Fintype ι] (k : ι → ℕ) (i : ι) :
    k i ∣ commonExponent k := Finset.dvd_lcm (Finset.mem_univ i)

/-- Paper: b:mb-class. Positive exponents give a positive common exponent. -/
theorem commonExponent_pos {ι : Type*} [Fintype ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) : 0 < commonExponent k := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr fun i _ => Nat.ne_of_gt (hk i)

/-- Paper: b:mb-class. The common radix is an integral power of every base. -/
theorem common_radix_eq_power {ι : Type*} [Fintype ι] (u : ℕ) (k : ι → ℕ) (i : ι) :
    u ^ commonExponent k = (u ^ k i) ^ (commonExponent k / k i) := by
  rw [← pow_mul, Nat.mul_div_cancel' (dvd_commonExponent k i)]

/-- Paper: b:mb-class. Passing to positive powers preserves dependence. -/
theorem dependent_powers_iff {a b k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    MultiplicativelyDependent (a ^ k) (b ^ l) ↔ MultiplicativelyDependent a b := by
  constructor
  · rintro ⟨m, n, hm, hn, h⟩
    exact ⟨k * m, l * n, Nat.mul_pos hk hm, Nat.mul_pos hl hn, by simpa [pow_mul] using h⟩
  · intro h
    have h₁ : MultiplicativelyDependent (a ^ k) a := by
      simpa using common_power_dependent a k 1 hk (by omega)
    have h₂ : MultiplicativelyDependent b (b ^ l) := by
      simpa using common_power_dependent b 1 l (by omega) hl
    exact h₁.trans (h.trans h₂)

end GelfondSarnak
