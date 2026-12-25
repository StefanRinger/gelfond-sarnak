import Mathlib

/-!
# The signed average at a good singleton edge (OAI Lemma 16.4)

OAI, proof of Lemma 16.4: "Let `a₀` be its lit residue, and for `a ∈ ℤ/pℤ` define
`ν_p(a) = #{0 ≤ i < ℓ : a + b_i ≡ 0 (mod p)}`. ... We have `ν_p(a₀) = 2`. On every other residue
the entire prime multiplier is exactly `−θβ_Z^{ν_p(a)}/p`. Consequently its signed average is
exactly `(θ/p)(1 − θ/p) − (θ/p²) ∑_{a≠a₀} β_Z^{ν_p(a)} = (θ/p²)(1 − θ + ∑_{a≠a₀, ν_p(a)>0}
(1 − β_Z^{ν_p(a)}))`. There are at most `r_p − 1` terms in the last sum, where `r_p ≤ ℓ + 1` is
the number of residue classes represented by tree vertices. The displayed quantity is nonnegative
and at most `θ r_p/p² ≤ θ(ℓ+1)/p²`."

`good_singleton_avg`: the identity and the two bounds, for any `ν : Fin p → ℕ` with `ν a₀ = 2`,
`0 ≤ β ≤ 1` and `θ = β²`; `r` is the number of residues with `ν > 0`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Classical

/-- OAI, proof of Lemma 16.4 (good singleton): the exact signed average and its bounds. -/
theorem good_singleton_avg {p : ℕ} (hp : 0 < p) (ν : Fin p → ℕ) (a₀ : Fin p) (hν : ν a₀ = 2)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    let θ := β ^ 2
    let avg := (p : ℝ)⁻¹ * (θ * (1 - θ / p) +
      ∑ a ∈ Finset.univ.erase a₀, (-(θ * β ^ ν a / p)))
    avg = θ / (p : ℝ) ^ 2 * (1 - θ + ∑ a ∈ (Finset.univ.erase a₀).filter (fun a => 0 < ν a),
        (1 - β ^ ν a)) ∧
      0 ≤ avg ∧
      avg ≤ θ * ((Finset.univ.filter fun a => 0 < ν a).card : ℝ) / (p : ℝ) ^ 2 := by
  intro θ avg
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    show β ^ 2 ≤ 1
    nlinarith
  have hpow : ∀ k : ℕ, 0 ≤ β ^ k ∧ β ^ k ≤ 1 := fun k =>
    ⟨pow_nonneg hβ0 k, pow_le_one₀ hβ0 hβ1⟩
  set U := Finset.univ.erase a₀ with hU
  set X := ∑ a ∈ U.filter (fun a => 0 < ν a), (1 - β ^ ν a) with hX
  -- `∑_{a≠a₀} β^ν = (p − 1) − X`
  have hsum : ∑ a ∈ U, β ^ ν a = ((p : ℝ) - 1) - X := by
    have hcard : (U.card : ℝ) = (p : ℝ) - 1 := by
      rw [hU, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have : 1 ≤ p := hp
      push_cast [this]; ring
    have h1 : ∑ a ∈ U, β ^ ν a = ∑ a ∈ U, (1 : ℝ) - ∑ a ∈ U, (1 - β ^ ν a) := by
      rw [← Finset.sum_sub_distrib]; congr 1; ext a; ring
    have h2 : ∑ a ∈ U, (1 - β ^ ν a) = X := by
      rw [hX, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with hpos
      · rfl
      · have : ν a = 0 := by omega
        rw [this, pow_zero, sub_self]
    rw [h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => by linarith [(hpow (ν a)).2]
  have hXle : X ≤ ((U.filter fun a => 0 < ν a).card : ℝ) := by
    calc X ≤ ∑ _a ∈ U.filter (fun a => 0 < ν a), (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => by linarith [(hpow (ν a)).1]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcardr : ((U.filter fun a => 0 < ν a).card : ℝ) + 1 =
      ((Finset.univ.filter fun a => 0 < ν a).card : ℝ) := by
    have hmem : a₀ ∈ Finset.univ.filter (fun a => 0 < ν a) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    have : U.filter (fun a => 0 < ν a) = (Finset.univ.filter fun a => 0 < ν a).erase a₀ := by
      ext a; simp [hU, Finset.mem_erase, and_comm]
    rw [this, Finset.card_erase_of_mem hmem]
    have h1 : 1 ≤ (Finset.univ.filter fun a => 0 < ν a).card := Finset.card_pos.2 ⟨a₀, hmem⟩
    push_cast [h1]; ring
  have hident : avg = θ / (p : ℝ) ^ 2 * (1 - θ + X) := by
    show (p : ℝ)⁻¹ * (θ * (1 - θ / p) + ∑ a ∈ U, (-(θ * β ^ ν a / p))) = _
    have : ∑ a ∈ U, (-(θ * β ^ ν a / p)) = -(θ / p) * ∑ a ∈ U, β ^ ν a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; ring
    rw [this, hsum]
    field_simp
    ring
  refine ⟨hident, ?_, ?_⟩
  · rw [hident]
    have : 0 ≤ 1 - θ + X := by linarith
    positivity
  · rw [hident]
    have h1 : 1 - θ + X ≤ ((Finset.univ.filter fun a => 0 < ν a).card : ℝ) := by linarith
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp2]
    exact mul_le_mul_of_nonneg_left h1 hθ0

end GelfondSarnak.Morphic
