import GelfondSarnak.PisotNumeration.COstCDirNum

/-!
# Box counts in dimensions one, two and three (for c:ostrowski-directions)

Explicit forms of `costc_box_Q` for the flows `p v_i` (cutoff `Q^{600}`), `(p v_i, p v)`
(cutoff `Q^{600}`, `i ≠ g`), `(p L_h v_i, p v)` (cutoff `Q^{30}`) and `t L_h v_i`
(cutoff `Q^{30}`), and the elementary conversions between centred boxes `‖x‖ ≤ Δ/2` and arcs.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

/-- An arc of length `Δ` centred at `0` lies in `‖x‖ ≤ Δ/2`. -/
theorem costc_dZ_of_fract {x Δ : ℝ} (h : Int.fract (x - -(Δ / 2)) < Δ) : dZ x ≤ Δ / 2 := by
  have h0 := Int.fract_nonneg (x - -(Δ / 2))
  have e : x = (Int.fract (x - -(Δ / 2)) - Δ / 2) + ((⌊x - -(Δ / 2)⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; ring
  rw [e, dZ_add_int]
  refine (dZ_le _ 0).trans ?_
  simp only [Int.cast_zero, sub_zero]
  rw [abs_le]; constructor <;> linarith

/-- `‖x‖ ≤ Δ/2` lies in the arc `[−Δ, Δ)` for `Δ ≤ 1/2`. -/
theorem costc_fract_of_dZ {x Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 2) (h : dZ x ≤ Δ / 2) :
    Int.fract (x - -Δ) < 2 * Δ := by
  have h' : |x - round x| ≤ Δ / 2 := h
  have hfr : Int.fract (x - -Δ) = (x - round x) + Δ := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [(abs_le.1 h').1], by linarith [(abs_le.1 h').2], round x, by ring⟩
  rw [hfr]; linarith [(abs_le.1 h').2]

theorem costc_card_fin (n : ℕ) : Fintype.card (Fin n) = n := Fintype.card_fin n

/-- One-dimensional counts, cutoff `Q^{600}`. -/
theorem costc_count1 {Q bx : ℝ} (hQ : 1 ≤ Q) (hbx : 4500 ≤ bx) {N : ℕ} (hN : Q ^ bx ≤ N)
    (θ : ℝ) (hres : ∀ k : ℤ, k ≠ 0 → |(k : ℝ)| ≤ Q ^ (600 : ℝ) → Q ^ (-3000 : ℝ) ≤ dZ (k * θ))
    (b ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    |(((Finset.Icc 1 N).filter (fun p : ℕ => Int.fract ((p : ℝ) * θ - b) < ℓ)).card : ℝ) / N - ℓ|
      ≤ 22 * Q ^ (-300 : ℝ) := by
  classical
  have h := costc_box_Q (X := Fin 1) (a := 600) (bx := bx) hQ (by norm_num)
    (by rw [costc_card_fin]; push_cast; linarith) hN (fun _ => θ) ?_ (fun _ => b) (fun _ => ℓ)
    (fun _ => hℓ0) (fun _ => hℓ1)
  · simp only [Fin.forall_fin_one, Finset.prod_const, Finset.card_univ, costc_card_fin,
      pow_one] at h
    refine h.trans (le_of_eq ?_)
    norm_num
  · intro k hk hb
    have hk0 : k 0 ≠ 0 := by
      intro h0; apply hk; funext j; rw [Fin.fin_one_eq_zero j]; exact h0
    have := hres (k 0) hk0 (hb 0)
    simpa [dotR] using this

/-- Two-dimensional counts, cutoff `Q^a`. -/
theorem costc_count2 {Q a bx : ℝ} (hQ : 1 ≤ Q) (ha : 0 ≤ a) (hab : 4 * a + 3000 - bx ≤ -(a / 2))
    {N : ℕ} (hN : Q ^ bx ≤ N) (θ₀ θ₁ : ℝ)
    (hres : ∀ k₀ k₁ : ℤ, (k₀ ≠ 0 ∨ k₁ ≠ 0) → |(k₀ : ℝ)| ≤ Q ^ a → |(k₁ : ℝ)| ≤ Q ^ a →
      Q ^ (-3000 : ℝ) ≤ dZ (k₀ * θ₀ + k₁ * θ₁))
    (b₀ b₁ ℓ₀ ℓ₁ : ℝ) (hℓ₀ : 0 ≤ ℓ₀) (hℓ₀' : ℓ₀ ≤ 1) (hℓ₁ : 0 ≤ ℓ₁) (hℓ₁' : ℓ₁ ≤ 1) :
    |(((Finset.Icc 1 N).filter (fun p : ℕ => Int.fract ((p : ℝ) * θ₀ - b₀) < ℓ₀ ∧
        Int.fract ((p : ℝ) * θ₁ - b₁) < ℓ₁)).card : ℝ) / N - ℓ₀ * ℓ₁| ≤
      52 * Q ^ (-(a / 2)) := by
  classical
  have h := costc_box_Q (X := Fin 2) (a := a) (bx := bx) hQ ha
    (by rw [costc_card_fin]; push_cast; linarith) hN ![θ₀, θ₁] ?_ ![b₀, b₁] ![ℓ₀, ℓ₁]
    (fun j => by fin_cases j <;> simpa) (fun j => by fin_cases j <;> simpa)
  · simp only [Fin.forall_fin_two, Fin.prod_univ_two, costc_card_fin] at h
    norm_num at h
    exact h
  · intro k hk hb
    have hk' : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
      by_contra hc; push Not at hc; apply hk; funext j; fin_cases j <;> simp [hc.1, hc.2]
    have := hres (k 0) (k 1) hk' (hb 0) (hb 1)
    simpa [dotR, Fin.sum_univ_two] using this

/-- Three-dimensional counts, cutoff `Q^a`. -/
theorem costc_count3 {Q a bx : ℝ} (hQ : 1 ≤ Q) (ha : 0 ≤ a) (hab : 6 * a + 3000 - bx ≤ -(a / 2))
    {N : ℕ} (hN : Q ^ bx ≤ N) (θ₀ θ₁ θ₂ : ℝ)
    (hres : ∀ k₀ k₁ k₂ : ℤ, (k₀ ≠ 0 ∨ k₁ ≠ 0 ∨ k₂ ≠ 0) → |(k₀ : ℝ)| ≤ Q ^ a →
      |(k₁ : ℝ)| ≤ Q ^ a → |(k₂ : ℝ)| ≤ Q ^ a →
      Q ^ (-3000 : ℝ) ≤ dZ (k₀ * θ₀ + k₁ * θ₁ + k₂ * θ₂))
    (b₀ b₁ b₂ ℓ₀ ℓ₁ ℓ₂ : ℝ) (hℓ₀ : 0 ≤ ℓ₀) (hℓ₀' : ℓ₀ ≤ 1) (hℓ₁ : 0 ≤ ℓ₁) (hℓ₁' : ℓ₁ ≤ 1)
    (hℓ₂ : 0 ≤ ℓ₂) (hℓ₂' : ℓ₂ ≤ 1) :
    |(((Finset.Icc 1 N).filter (fun p : ℕ => Int.fract ((p : ℝ) * θ₀ - b₀) < ℓ₀ ∧
        Int.fract ((p : ℝ) * θ₁ - b₁) < ℓ₁ ∧ Int.fract ((p : ℝ) * θ₂ - b₂) < ℓ₂)).card : ℝ) / N -
        ℓ₀ * ℓ₁ * ℓ₂| ≤ 118 * Q ^ (-(a / 2)) := by
  classical
  have h := costc_box_Q (X := Fin 3) (a := a) (bx := bx) hQ ha
    (by rw [costc_card_fin]; push_cast; linarith) hN ![θ₀, θ₁, θ₂] ?_ ![b₀, b₁, b₂] ![ℓ₀, ℓ₁, ℓ₂]
    (fun j => by fin_cases j <;> simpa) (fun j => by fin_cases j <;> simpa)
  · simp only [Fin.forall_fin_succ, Fin.prod_univ_three, costc_card_fin,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff] at h
    norm_num at h
    simpa [mul_assoc] using h
  · intro k hk hb
    have hk' : k 0 ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0 := by
      by_contra hc; push Not at hc; apply hk; funext j; fin_cases j <;> simp [hc.1, hc.2.1, hc.2.2]
    have := hres (k 0) (k 1) (k 2) hk' (hb 0) (hb 1) (hb 2)
    simpa [dotR, Fin.sum_univ_three] using this

end

end GelfondSarnak.PisotNumeration.COst
