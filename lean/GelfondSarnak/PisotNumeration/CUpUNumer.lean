import GelfondSarnak.PisotNumeration.CUpUDatum
import GelfondSarnak.PisotNumeration.CUpUNum

/-!
# Numerical lemmas for the tree branch of c:upper-tree

Paper: c:upper-tree, the choice of `ε` and of `N₀`. Powers of `Q ≍ N^ε` are absorbed into
powers of `N` once `ε` is small; properties holding for all large `Q` hold for all large `N`;
the number of directions is monotone in the number of labels.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

/-- Absorbing a power of `Q ≤ K_q N^ε` into a power of `N`. -/
theorem cupU_absorb {ε a b Kq : ℝ} (ha : 0 ≤ a) (hab : ε * a < b) (hKq : 1 ≤ Kq) (M : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, 0 ≤ Q → Q ≤ Kq * N ^ ε → M * Q ^ a ≤ N ^ b := by
  filter_upwards [cupU_eventually_le_rpow (sub_pos.2 hab) (max M 0 * Kq ^ a),
    eventually_ge_atTop (1 : ℝ)] with N hN hN1 Q hQ0 hQ
  have hN0 : 0 < N := by linarith
  have h1 : Q ^ a ≤ (Kq * N ^ ε) ^ a := Real.rpow_le_rpow hQ0 hQ ha
  have h2 : (Kq * N ^ ε) ^ a = Kq ^ a * N ^ (ε * a) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hN0.le]
  have h3 : N ^ b = N ^ (b - ε * a) * N ^ (ε * a) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hM : M ≤ max M 0 := le_max_left _ _
  have hQa : 0 ≤ Q ^ a := Real.rpow_nonneg hQ0 _
  calc M * Q ^ a ≤ max M 0 * Q ^ a := mul_le_mul_of_nonneg_right hM hQa
    _ ≤ max M 0 * (Kq ^ a * N ^ (ε * a)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = (max M 0 * Kq ^ a) * N ^ (ε * a) := by ring
    _ ≤ N ^ (b - ε * a) * N ^ (ε * a) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = N ^ b := h3.symm

/-- Properties of all large `Q` hold for all large `N` when `N^ε ≤ K_q Q`. -/
theorem cupU_Qev {ε Kq : ℝ} (hε : 0 < ε) (hKq : 0 < Kq) {P : ℝ → Prop}
    (h : ∀ᶠ Q : ℝ in atTop, P Q) : ∀ᶠ N : ℝ in atTop, ∀ Q, N ^ ε ≤ Kq * Q → P Q := by
  obtain ⟨Q₁, hQ₁⟩ := Filter.eventually_atTop.1 h
  filter_upwards [cupU_eventually_le_rpow hε (Kq * Q₁)] with N hN Q hQ
  apply hQ₁
  have : Kq * Q₁ ≤ Kq * Q := hN.trans hQ
  exact le_of_mul_le_mul_left this hKq

theorem cupTOff_mono_c {c c' : ℕ} (h : c ≤ c') (d₀ : ℕ) :
    ∀ e, cupTOff c d₀ e ≤ cupTOff c' d₀ e := by
  intro e
  induction e with
  | zero => exact le_rfl
  | succ e ih =>
    rw [cupTOff_succ, cupTOff_succ]
    unfold cupTA
    have : c * 2 ^ cupTOff c d₀ e ≤ c' * 2 ^ cupTOff c' d₀ e :=
      Nat.mul_le_mul h (Nat.pow_le_pow_right (by norm_num) ih)
    omega

theorem cupTOff_mono_e (c d₀ : ℕ) {e e' : ℕ} (h : e ≤ e') : cupTOff c d₀ e ≤ cupTOff c d₀ e' := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by rw [cupTOff_succ]; omega)

theorem cupU_leafF_ge (d s K E : ℕ) (hs : 1 ≤ s) : 10 ^ 10 ≤ cupLeafF d s K E := by
  unfold cupLeafF
  have h1 : 1 ≤ (d + 1) ^ 2 * s ^ 2 * 2 ^ s * (K + s + 5) ^ s * (E + 100) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc 10 ^ 10 = 10 ^ 10 * 1 := (mul_one _).symm
    _ ≤ 10 ^ 10 * ((d + 1) ^ 2 * s ^ 2 * 2 ^ s * (K + s + 5) ^ s * (E + 100)) :=
        Nat.mul_le_mul_left _ h1
    _ = _ := by ring

/-- A large power beats a smaller one times a constant. -/
theorem cupU_pow_gap {Q M : ℝ} {a b : ℕ} (hab : a + 1 ≤ b) (hQ : 1 ≤ Q) (hM : M ≤ Q) :
    M * Q ^ a ≤ Q ^ b := by
  calc M * Q ^ a ≤ Q * Q ^ a := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = Q ^ (a + 1) := by ring
    _ ≤ Q ^ b := pow_le_pow_right₀ hQ hab

end GelfondSarnak.PisotNumeration
