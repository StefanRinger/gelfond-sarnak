module

public import GelfondSarnak.Recurrence.Elimination

@[expose] public section

/-! # Constructing a simultaneous return from a short relation -/

set_option autoImplicit false

noncomputable section

open Finset
open scoped BigOperators

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. A return in one fewer coordinate and a short
integer relation produce a return in all coordinates, with explicit errors. -/
theorem construct_return_from_relation {m k : ℕ} (hk : 1 ≤ k)
    (α : Fin (m + 1) → ℝ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1))
    (ha₀ : a i₀ ≠ 0) (A T δ ε : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (ha : ∀ i, ((a i).natAbs : ℝ) ≤ A)
    (hrelation : circleNorm (∑ i, (a i : ℝ) * α i) ≤ δ)
    (hreturn : ∀ β : Fin m → ℝ, ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ T ∧
      ∀ i, circleNorm (β i * (t : ℝ) ^ k) ≤ ε) :
    ∃ z : ℕ, 1 ≤ z ∧ (z : ℝ) ≤ A * T ∧
      circleNorm (α i₀ * (z : ℝ) ^ k) ≤ A ^ (k - 1) * T ^ k * δ + (m : ℝ) * A * ε ∧
      ∀ i, i ≠ i₀ → circleNorm (α i * (z : ℝ) ^ k) ≤ A * ε := by
  classical
  obtain ⟨t, htpos, htbound, hterror⟩ := hreturn
    (fun i => (a i₀ : ℝ) ^ (k - 1) * α (i₀.succAbove i))
  have hother (i : Fin (m + 1)) (hi : i ≠ i₀) :
      circleNorm ((a i₀ : ℝ) ^ (k - 1) * (t : ℝ) ^ k * α i) ≤ ε := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    convert hterror j using 1
    congr 1
    ring
  have hsum : (∑ i ∈ (univ : Finset (Fin (m + 1))).erase i₀, ((a i).natAbs : ℝ)) ≤
      (m : ℝ) * A := by
    calc
      _ ≤ ∑ _i ∈ (univ : Finset (Fin (m + 1))).erase i₀, A :=
        Finset.sum_le_sum (fun i _ => ha i)
      _ = _ := by simp
  refine ⟨(a i₀).natAbs * t, ?_, ?_, ?_, ?_⟩
  · have hapos : 0 < (a i₀).natAbs := Int.natAbs_pos.mpr ha₀
    exact Nat.succ_le_of_lt (Nat.mul_pos hapos (by omega))
  · rw [Nat.cast_mul]
    exact mul_le_mul (ha i₀) htbound (Nat.cast_nonneg _) hA
  · apply (selected_coordinate_substitution_bound a α i₀ t k hk δ ε hrelation hother).trans
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ hδ
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (ha i₀) _)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) htbound _) (by positivity) (pow_nonneg hA _)
    · exact mul_le_mul_of_nonneg_right hsum hε
  · intro i hi
    exact (other_coordinate_substitution_bound (a i₀) t k hk (α i) ε (hother i hi)).trans
      (mul_le_mul_of_nonneg_right (ha i₀) hε)

/-- Paper: a:weyl-inverse. With the prescribed scale margins every
coordinate error is at most `(m+1)/U³`, and the return stays inside `Uˢ`. -/
theorem construct_return_on_power_scales {m k D T h S : ℕ} (hk : 1 ≤ k)
    (U : ℝ) (hU : 1 ≤ U)
    (hsize : D + T ≤ S) (hmargin : D * (k - 1) + T * k + h + 3 ≤ S)
    (α : Fin (m + 1) → ℝ) (a : Fin (m + 1) → ℤ)
    (hnonzero : ∃ i, a i ≠ 0)
    (ha : ∀ i, ((a i).natAbs : ℝ) ≤ U ^ D)
    (hrelation : circleNorm (∑ i, (a i : ℝ) * α i) ≤ U ^ h / U ^ S)
    (hreturn : ∀ β : Fin m → ℝ, ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ U ^ T ∧
      ∀ i, circleNorm (β i * (t : ℝ) ^ k) ≤ 1 / U ^ (D + 3)) :
    ∃ z : ℕ, 1 ≤ z ∧ (z : ℝ) ≤ U ^ S ∧
      ∀ i, circleNorm (α i * (z : ℝ) ^ k) ≤ (m + 1 : ℝ) / U ^ 3 := by
  have hUpos : 0 < U := by linarith
  obtain ⟨i₀, hi₀⟩ := hnonzero
  obtain ⟨z, hzpos, hzbound, hz₀, hzother⟩ := construct_return_from_relation hk α a i₀ hi₀
    (U ^ D) (U ^ T) (U ^ h / U ^ S) (1 / U ^ (D + 3))
    (by positivity) (by positivity) (by positivity) (by positivity) ha hrelation hreturn
  have hmain : (U ^ D) ^ (k - 1) * (U ^ T) ^ k * (U ^ h / U ^ S) ≤ 1 / U ^ 3 := by
    apply (le_div_iff₀ (by positivity : 0 < U ^ 3)).mpr
    have heq : ((U ^ D) ^ (k - 1) * (U ^ T) ^ k * (U ^ h / U ^ S)) * U ^ 3 =
        U ^ (D * (k - 1) + T * k + h + 3) / U ^ S := by
      simp only [pow_add, pow_mul]
      ring
    rw [heq]
    exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hU hmargin)
  have hother : U ^ D * (1 / U ^ (D + 3)) = 1 / U ^ 3 := by
    rw [pow_add]
    field_simp
  refine ⟨z, hzpos, hzbound.trans ?_, ?_⟩
  · rw [← pow_add]
    exact pow_le_pow_right₀ hU hsize
  · intro i
    by_cases hi : i = i₀
    · subst i
      have h := add_le_add hmain (le_refl ((m : ℝ) * U ^ D * (1 / U ^ (D + 3))))
      have heq : (m : ℝ) * U ^ D * (1 / U ^ (D + 3)) = (m : ℝ) / U ^ 3 := by
        rw [mul_assoc, hother]
        ring
      rw [heq] at h
      rw [heq] at hz₀
      exact hz₀.trans (by convert h using 1 <;> ring)
    · have h := hzother i hi
      rw [hother] at h
      apply h.trans
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact div_le_div_of_nonneg_right
        (by linarith : (1 : ℝ) ≤ m + 1) (by positivity)

end GelfondSarnak.Recurrence
