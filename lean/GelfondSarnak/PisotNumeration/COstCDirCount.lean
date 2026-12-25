import GelfondSarnak.PisotNumeration.COstCBox
import GelfondSarnak.PisotNumeration.COstCStatement

/-!
# Counting tools for c:ostrowski-directions

* `costc_box_Q`: the box count `costc_box_count` for samples `p ∈ [N]`, `N ≥ Q^b`, frequencies
  up to `Q^a` and resonance gap `Q^{-3000}`: error `(18|X| + 4^{|X|}) Q^{-a/2}` when
  `2|X|a + 3000 − b ≤ −a/2` ("every tested geometric sum is `O(Q^{-4000})`; Fejér approximation
  gives discrepancy `O(Q^{-300})` … using cutoff `Q^{600}`", resp. `O(Q^{-15})` with cutoff
  `Q^{30}`);
* `costc_dirLaw_of_counts`: conditioning the uniform `p ∈ [P]` on the centred box
  `‖p w‖ ≤ Δ/2` gives a direction law as soon as the box has mass `≥ c₁` and each arc of length
  `Δ` for `pv` has mass `≤ c₂` inside the box ("Condition uniform `p` on this box … Fixing `p'`
  and translating the arc proves the difference assertion. Its support follows from the two
  points in the box").
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

theorem costc_distZ_eq (x : ℝ) : distZ x = dZ x := rfl

/-- Samples `p ∈ [N]` are `n + 1`, `n < N`. -/
theorem costc_card_Icc_eq (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Icc 1 N).filter P).card = ((range N).filter (fun n => P (n + 1))).card := by
  refine Finset.card_bij' (fun p _ => p - 1) (fun n _ => n + 1) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    rw [Finset.mem_Icc] at hp1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    rwa [show p - 1 + 1 = p by omega]
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    rw [Finset.mem_range] at hn1
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn2⟩
  · intro p hp
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1
    omega
  · intro n _; simp

/-- The error of the box count for `K = ⌊Q^a⌋`, `δ = Q^{-3000}`, `N ≥ Q^b`. -/
theorem costc_err_le {Q a bx : ℝ} (hQ : 1 ≤ Q) (ha : 0 ≤ a) (m : ℕ)
    (hab : 2 * m * a + 3000 - bx ≤ -(a / 2)) {N : ℕ} (hN : Q ^ bx ≤ N) :
    18 * m / Real.sqrt ((⌊Q ^ a⌋₊ : ℝ) + 1) +
        ((⌊Q ^ a⌋₊ : ℝ) + 1) ^ (2 * m) / (Q ^ (-3000 : ℝ) * N) ≤
      (18 * m + 4 ^ m) * Q ^ (-(a / 2)) := by
  have hQ0 : 0 < Q := by linarith
  set K := ⌊Q ^ a⌋₊ with hK
  have hQa : 1 ≤ Q ^ a := Real.one_le_rpow hQ ha
  have hK1 : Q ^ a ≤ (K : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hK2 : (K : ℝ) + 1 ≤ 2 * Q ^ a := by
    have := Nat.floor_le (show 0 ≤ Q ^ a by linarith); linarith
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hQ0 _) hN
  -- first term
  have hsq : Q ^ (a / 2) ≤ Real.sqrt ((K : ℝ) + 1) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← Real.rpow_natCast (Q ^ (a / 2)) 2,
      ← Real.rpow_mul hQ0.le, show a / 2 * ((2 : ℕ) : ℝ) = a by push_cast; ring]
    exact hK1
  have h1 : 18 * (m : ℝ) / Real.sqrt ((K : ℝ) + 1) ≤ 18 * m * Q ^ (-(a / 2)) := by
    rw [Real.rpow_neg hQ0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  -- second term
  have h2 : ((K : ℝ) + 1) ^ (2 * m) / (Q ^ (-3000 : ℝ) * N) ≤ 4 ^ m * Q ^ (-(a / 2)) := by
    have hp : ((K : ℝ) + 1) ^ (2 * m) ≤ 4 ^ m * Q ^ (2 * m * a) := by
      calc ((K : ℝ) + 1) ^ (2 * m) ≤ (2 * Q ^ a) ^ (2 * m) :=
            pow_le_pow_left₀ (by positivity) hK2 _
        _ = 4 ^ m * Q ^ (2 * m * a) := by
          rw [mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
            ← Real.rpow_natCast (Q ^ a) (2 * m), ← Real.rpow_mul hQ0.le]
          push_cast; ring_nf
    have hd : Q ^ (-3000 : ℝ) * Q ^ bx ≤ Q ^ (-3000 : ℝ) * N :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    have hpos : 0 < Q ^ (-3000 : ℝ) * Q ^ bx := by positivity
    calc ((K : ℝ) + 1) ^ (2 * m) / (Q ^ (-3000 : ℝ) * N)
        ≤ 4 ^ m * Q ^ (2 * m * a) / (Q ^ (-3000 : ℝ) * Q ^ bx) :=
          div_le_div₀ (by positivity) hp hpos hd
      _ = 4 ^ m * Q ^ (2 * m * a + 3000 - bx) := by
          rw [show 2 * m * a + 3000 - bx = 2 * m * a - (-3000 + bx) by ring,
            Real.rpow_sub hQ0, Real.rpow_add hQ0]
          ring
      _ ≤ 4 ^ m * Q ^ (-(a / 2)) := by
          gcongr
  calc _ ≤ 18 * m * Q ^ (-(a / 2)) + 4 ^ m * Q ^ (-(a / 2)) := add_le_add h1 h2
    _ = _ := by ring

open Classical in
/-- Paper: c:ostrowski-directions. Box counts for samples `p ∈ [N]`, `N ≥ Q^b`, cutoff `Q^a`,
resonance gap `Q^{-3000}`. -/
theorem costc_box_Q {X : Type} [Fintype X] [DecidableEq X] {Q a bx : ℝ} (hQ : 1 ≤ Q)
    (ha : 0 ≤ a) (hab : 2 * Fintype.card X * a + 3000 - bx ≤ -(a / 2)) {N : ℕ}
    (hN : Q ^ bx ≤ N) (θ : X → ℝ)
    (hres : ∀ k : X → ℤ, k ≠ 0 → (∀ i, |(k i : ℝ)| ≤ Q ^ a) → Q ^ (-3000 : ℝ) ≤ dZ (dotR k θ))
    (b ℓ : X → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    |(((Finset.Icc 1 N).filter (fun p : ℕ => ∀ i, Int.fract ((p : ℝ) * θ i - b i) < ℓ i)).card :
        ℝ) / N - ∏ i, ℓ i| ≤ (18 * Fintype.card X + 4 ^ Fintype.card X) * Q ^ (-(a / 2)) := by
  have hQ0 : 0 < Q := by linarith
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hQ0 _) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hres' : ∀ k : X → ℤ, k ≠ 0 → (∀ i, |k i| ≤ ((⌊Q ^ a⌋₊ : ℕ) : ℤ)) →
      Q ^ (-3000 : ℝ) ≤ dZ (dotR k θ) := by
    intro k hk hb
    refine hres k hk fun i => ?_
    have h1 : (|k i| : ℝ) ≤ ((⌊Q ^ a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hb i
    exact h1.trans (Nat.floor_le (by positivity))
  have hbox := costc_box_count (K := ⌊Q ^ a⌋₊) hN0 (Real.rpow_pos_of_pos hQ0 _) θ θ b ℓ hℓ0 hℓ1
    hres'
  rw [costc_card_Icc_eq]
  have e : ((range N).filter (fun n : ℕ => ∀ i, Int.fract (((n + 1 : ℕ) : ℝ) * θ i - b i) < ℓ i)) =
      (range N).filter (fun n : ℕ => ∀ i, Int.fract ((n : ℝ) * θ i + θ i - b i) < ℓ i) := by
    refine Finset.filter_congr fun n _ => ?_
    push_cast
    simp only [add_mul, one_mul]
  rw [e]
  exact hbox.trans (costc_err_le hQ ha _ hab hN)

/-- `dZ(x − y) ≤ dZ x + dZ y`. -/
theorem costc_dZ_sub_le (x y : ℝ) : dZ (x - y) ≤ dZ x + dZ y := by
  have := dZ_add_le x (-y)
  rwa [dZ_neg, ← sub_eq_add_neg] at this

/-- Conditioning on the centred box `‖p w‖ ≤ Δ/2` gives a direction law. -/
theorem costc_dirLaw_of_counts {κ : Type} {P : ℕ} (hP : 0 < P) (w : κ → ℝ) (v Δ c₁ c₂ : ℝ)
    [DecidablePred (fun p : ℕ => ∀ k, dZ ((p : ℝ) * w k) ≤ Δ / 2)] (hc₁ : 0 < c₁)
    (h1 : c₁ * P ≤ (((Finset.Icc 1 P).filter
      (fun p : ℕ => ∀ k, dZ ((p : ℝ) * w k) ≤ Δ / 2)).card : ℝ))
    (h2 : ∀ b' : ℝ, ((((Finset.Icc 1 P).filter
      (fun p : ℕ => ∀ k, dZ ((p : ℝ) * w k) ≤ Δ / 2)).filter
        (fun p : ℕ => Int.fract ((p : ℝ) * v - b') < Δ)).card : ℝ) ≤ c₂ * P) :
    DirLaw P w v Δ (c₂ / c₁) := by
  classical
  set E := (Finset.Icc 1 P).filter (fun p : ℕ => ∀ k, dZ ((p : ℝ) * w k) ≤ Δ / 2) with hE
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hE0 : (0 : ℝ) < E.card := lt_of_lt_of_le (by positivity) h1
  have hEne : E.Nonempty := Finset.card_pos.1 (by exact_mod_cast hE0)
  refine ⟨E, hEne, Finset.filter_subset _ _, ?_, ?_⟩
  · intro p hp p' hp' k
    rw [costc_distZ_eq]
    have hp1 := (Finset.mem_filter.1 hp).2 k
    have hp2 := (Finset.mem_filter.1 hp').2 k
    rw [sub_mul]
    linarith [costc_dZ_sub_le ((p : ℝ) * w k) ((p' : ℝ) * w k)]
  · intro b
    unfold pairProb
    rw [div_le_iff₀ (by positivity)]
    have hsplit : (((E ×ˢ E).filter (fun pp : ℕ × ℕ =>
        Int.fract (((pp.1 : ℝ) - pp.2) * v - b) < Δ)).card : ℝ) =
        ∑ p' ∈ E, ((E.filter (fun p : ℕ =>
          Int.fract ((p : ℝ) * v - ((p' : ℝ) * v + b)) < Δ)).card : ℝ) := by
      rw [Finset.card_filter, Finset.sum_product_right]
      push_cast
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ((p : ℝ) - p') * v - b = (p : ℝ) * v - ((p' : ℝ) * v + b) := by ring
      rw [this]
    rw [hsplit]
    calc ∑ p' ∈ E, ((E.filter (fun p : ℕ =>
          Int.fract ((p : ℝ) * v - ((p' : ℝ) * v + b)) < Δ)).card : ℝ)
        ≤ ∑ _p' ∈ E, c₂ * P := Finset.sum_le_sum fun p' _ => h2 _
      _ = E.card * (c₂ * P) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ c₂ / c₁ * (E.card : ℝ) ^ 2 := by
          have hc2 : 0 ≤ c₂ := by
            have := h2 0
            have hnn : (0 : ℝ) ≤ _ := Nat.cast_nonneg ((E.filter (fun p : ℕ =>
              Int.fract ((p : ℝ) * v - 0) < Δ)).card)
            nlinarith
          rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
          have : c₁ * (P : ℝ) * (c₂ * E.card) ≤ E.card * (c₂ * E.card) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          nlinarith

end

end GelfondSarnak.PisotNumeration.COst
