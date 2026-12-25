module

public import GelfondSarnak.Foundation.MultiplicativeBases
public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # Exact arithmetic of the common lower modulus -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open scoped BigOperators

/-- Paper: b:mb-commonmodulus. The common lower modulus before the inverse multiplier. -/
def bottomLCM {ι : Type*} [Fintype ι] (M : ι → ℕ) : ℕ := Finset.univ.lcm M

/-- Paper: b:mb-commonmodulus. -/
theorem bottom_dvd_lcm {ι : Type*} [Fintype ι] (M : ι → ℕ) (i : ι) : M i ∣ bottomLCM M :=
  Finset.dvd_lcm (Finset.mem_univ _)

/-- Paper: b:mb-commonmodulus. -/
theorem bottomLCM_pos {ι : Type*} [Fintype ι] (M : ι → ℕ)
    (hM : ∀ i, 0 < M i) : 0 < bottomLCM M := by
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => (hM i).ne'))

/-- Paper: b:mb-commonmodulus. A selected maximal prime exponent is unchanged in the least common
multiple. -/
theorem bottomLCM_factorization_eq {ι : Type*} [Fintype ι] (M : ι → ℕ)
    (hM : ∀ i, 0 < M i) (star : ι) (p : ℕ)
    (hmax : ∀ i, (M i).factorization p ≤ (M star).factorization p) :
    (bottomLCM M).factorization p = (M star).factorization p := by
  unfold bottomLCM
  rw [Finset.factorization_lcm (fun i _ => (hM i).ne')]
  exact le_antisymm (Finset.sup_le (fun i _ => hmax i))
    (Finset.le_sup (f := fun a => (M a).factorization p) (Finset.mem_univ star))

/-- Paper: b:mb-commonmodulus. Removing the selected lower modulus leaves no factor of the
distinguished prime. -/
theorem prime_not_dvd_lcm_quotient {ι : Type*} [Fintype ι] (M : ι → ℕ)
    (hM : ∀ i, 0 < M i) (star : ι) {p : ℕ} (hp : p.Prime)
    (hmax : ∀ i, (M i).factorization p ≤ (M star).factorization p) :
    ¬ p ∣ bottomLCM M / M star := by
  have hquot : 0 < bottomLCM M / M star :=
    Nat.div_pos (Nat.le_of_dvd (bottomLCM_pos M hM) (bottom_dvd_lcm M star)) (hM star)
  have hz : (bottomLCM M / M star).factorization p = 0 := by
    rw [Nat.factorization_div (bottom_dvd_lcm M star)]
    simp [bottomLCM_factorization_eq M hM star p hmax]
  intro hdiv
  have hpos := hp.factorization_pos_of_dvd hquot.ne' hdiv
  omega

/-- Paper: b:mb-commonmodulus. The complementary factor is invertible modulo every power of the
distinguished prime. -/
theorem lcm_quotient_coprime_prime_power {ι : Type*} [Fintype ι] (M : ι → ℕ)
    (hM : ∀ i, 0 < M i) (star : ι) {p : ℕ} (hp : p.Prime)
    (hmax : ∀ i, (M i).factorization p ≤ (M star).factorization p) (r : ℕ) :
    Nat.Coprime (bottomLCM M / M star) (p ^ r) :=
  ((hp.coprime_iff_not_dvd.mpr (prime_not_dvd_lcm_quotient M hM star hp hmax)).symm).pow_right r

/-- Paper: b:mb-commonmodulus. A gap of `r` prime factors makes every foreign lower modulus divide
the later step. -/
theorem prime_power_mul_bottom_dvd_lcm {ι : Type*} [Fintype ι] (M : ι → ℕ)
    (hM : ∀ i, 0 < M i) (star i : ι) {p r : ℕ} (hp : p.Prime)
    (hgap : r + (M i).factorization p ≤ (M star).factorization p) :
    p ^ r * M i ∣ bottomLCM M := by
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (hM i).ne')
    (bottomLCM_pos M hM).ne').mp
  intro ell
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (hM i).ne', hp.factorization_pow]
  have hmi := (Nat.factorization_le_iff_dvd (hM i).ne' (bottomLCM_pos M hM).ne').mpr
    (bottom_dvd_lcm M i)
  have hstar := (Nat.factorization_le_iff_dvd (hM star).ne' (bottomLCM_pos M hM).ne').mpr
    (bottom_dvd_lcm M star)
  by_cases he : ell = p
  · subst ell
    simpa using hgap.trans (hstar p)
  · simpa [he] using hmi ell

/-- Paper: b:mb-commonmodulus. The selected prime part supplies the required square divisibility. -/
theorem prime_power_square_dvd_lcm {ι : Type*} [Fintype ι] (M : ι → ℕ)
    (hM : ∀ i, 0 < M i) (star : ι) {p r : ℕ} (hp : p.Prime)
    (hsquare : 2 * r ≤ (M star).factorization p) : (p ^ r) ^ 2 ∣ bottomLCM M := by
  have h := (hp.pow_dvd_iff_le_factorization (hM star).ne').mpr hsquare
  simpa only [pow_mul, mul_comm 2 r] using h.trans (bottom_dvd_lcm M star)

/-- Paper: b:mb-commonmodulus. An inverse residue has a positive representative no larger than the
modulus. -/
theorem exists_positive_inverse {f R : ℕ} (hR : 0 < R) (hcoprime : Nat.Coprime f R) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ R ∧ Nat.ModEq R (L * f) 1 := by
  by_cases hRone : R = 1
  · subst R
    exact ⟨1, le_rfl, le_rfl, by simp [Nat.ModEq, Nat.mod_one]⟩
  letI : NeZero R := ⟨hR.ne'⟩
  let L : ℕ := ((f : ZMod R)⁻¹).val
  have hmod : Nat.ModEq R (L * f) 1 := by
    apply (ZMod.natCast_eq_natCast_iff (L * f) 1 R).mp
    simpa only [L, Nat.cast_mul, Nat.cast_one] using ZMod.val_inv_mul hcoprime
  have hL : 0 < L := by
    by_contra h
    have hzero : L = 0 := by omega
    have hRtwo : 1 < R := by omega
    simp [hzero, Nat.ModEq, Nat.mod_eq_of_lt hRtwo] at hmod
  exact ⟨L, hL, (ZMod.val_lt _).le, hmod⟩

/-- Paper: b:mb-commonmodulus. The chosen inverse identity has an integral quotient. -/
theorem inverse_multiplier_eq {f R L : ℕ} (hf : 0 < f) (hL : 0 < L)
    (hmod : Nat.ModEq R (L * f) 1) : ∃ k : ℕ, L * f = 1 + R * k := by
  exact (Nat.modEq_iff_exists_eq_add (Nat.mul_pos hL hf)).mp hmod.symm

/-- Paper: b:mb-commonmodulus. Dividing by `R` retains a multiple of `R` when `R²` divides the
modulus. -/
theorem step_divisibilities {R M0 : ℕ} (hR : 0 < R) (hsquare : R ^ 2 ∣ M0) :
    R ∣ M0 / R ∧ M0 ∣ (M0 / R) ^ 2 := by
  obtain ⟨k, hk⟩ := hsquare
  have hstep : M0 / R = R * k := by
    rw [hk, pow_two, mul_assoc, Nat.mul_div_right _ hR]
  constructor
  · rw [hstep]
    exact dvd_mul_right R k
  · refine ⟨k, ?_⟩
    rw [hstep, hk]
    ring

/-- Paper: b:mb-commonmodulus. Exact construction of the multiplier and the common step from the
finite arithmetic data. -/
theorem exists_prepared_common_modulus {ι : Type*} [Fintype ι]
    (M : ι → ℕ) (hM : ∀ i, 0 < M i) (star : ι) {p r : ℕ} (hp : p.Prime)
    (hmax : ∀ i, (M i).factorization p ≤ (M star).factorization p)
    (hsquare : 2 * r ≤ (M star).factorization p)
    (hgap : ∀ i, i ≠ star → r + (M i).factorization p ≤ (M star).factorization p) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ p ^ r ∧
      Nat.ModEq (p ^ r) (L * (bottomLCM M / M star)) 1 ∧
      (∀ i, M i ∣ L * bottomLCM M) ∧
      p ^ r ∣ (L * bottomLCM M) / p ^ r ∧
      L * bottomLCM M ∣ ((L * bottomLCM M) / p ^ r) ^ 2 ∧
      (∀ i, i ≠ star → M i ∣ (L * bottomLCM M) / p ^ r) := by
  have hR : 0 < p ^ r := pow_pos hp.pos _
  obtain ⟨L, hL, hLbound, hmod⟩ := exists_positive_inverse hR
    (lcm_quotient_coprime_prime_power M hM star hp hmax r)
  have hsquare' : (p ^ r) ^ 2 ∣ L * bottomLCM M :=
    (prime_power_square_dvd_lcm M hM star hp hsquare).trans (dvd_mul_left _ _)
  obtain ⟨hstep, hdiv⟩ := step_divisibilities hR hsquare'
  refine ⟨L, hL, hLbound, hmod, ?_, hstep, hdiv, ?_⟩
  · intro i
    exact (bottom_dvd_lcm M i).trans (dvd_mul_left _ _)
  · intro i hi
    have hMi : p ^ r * M i ∣ L * bottomLCM M :=
      (prime_power_mul_bottom_dvd_lcm M hM star i hp (hgap i hi)).trans (dvd_mul_left _ _)
    obtain ⟨k, hk⟩ := hMi
    rw [hk, mul_assoc, Nat.mul_div_right _ hR]
    exact dvd_mul_right _ _

end GelfondSarnak.TestGeometry
