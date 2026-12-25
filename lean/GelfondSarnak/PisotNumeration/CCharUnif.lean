import GelfondSarnak.PisotNumeration.CCharNum
import GelfondSarnak.Transfer.BilinearExceptions

/-!
# Uniform Type I and Type II box bounds

Paper, proof of Theorem `c:pisot-character`: "Writing `Θ = max_j ‖Dθ_j‖²`, and taking the
minimum of the fixed exponents for both group counts, we obtain some `σ > 0` with
`sup_J |∑_{y ∈ J} f(m_1 y)| ≪ Y N^{-σΘ}` and
`∑_{m_1, m_2} sup_J |∑_{y ∈ J} f(m_1 y) conj f(m_2 y)| ≪ M² Y N^{-σΘ}`."

We fix the distinguished copy `j_*` instead of the maximum (the final bound is asserted for
every `j₀ ∈ S` separately), and express both savings at the dyadic scale `Z` of the transfer:
`Y ≥ Z^{b/2}` in both box types.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Transfer

open scoped ComplexConjugate

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- The uniform box bounds at the dyadic scale `Z`, with the saving `Z^{-κ ‖Dθ_{j_*}‖²}`. -/
def CCharBoxBounds (c : ℝ) (P : Polynomial ℚ) (S : Finset ℕ) (k : ℕ) (bexp κ Cb Z₀ : ℝ) :
    Prop :=
  ∀ Z : ℝ, Z₀ ≤ Z → ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
  ∀ jstar : Fin S.card,
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Z ^ (2 * bexp) → ∀ J : SummationInterval (Z / m),
      ‖∑ y ∈ J.indices, ccharF β c P S b θ Q₀ (m * y)‖ ≤
        Cb * (Z / m) * Z ^ (-(κ * distZ ((resonanceD β : ℝ) * θ (ccharEnum S jstar)) ^ 2))) ∧
    (∀ (interval : SummationInterval Z) (M Y : ℕ), 1 ≤ M → 1 ≤ Y →
      Z ^ bexp / 2 < (M : ℝ) → Z ^ bexp / 2 < (Y : ℝ) → Z / 4 < (M : ℝ) * Y →
      (M : ℝ) * Y < 2 * Z →
      ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
          ccharF β c P S b θ Q₀ (m₁ * n) * conj (ccharF β c P S b θ Q₀ (m₂ * n))‖ ≤
        Cb * (M : ℝ) ^ 2 * Y *
          Z ^ (-(κ * distZ ((resonanceD β : ℝ) * θ (ccharEnum S jstar)) ^ 2)))

variable {β}

omit [Fact (IsIntegral ℤ β)] in
theorem cchar_norm_ccharF (c : ℝ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q : Polynomial ℝ) (n : ℕ) : ‖ccharF β c P S b θ Q n‖ = 1 :=
  cchar_norm_eR _

/-- A trivial bound for sums of unimodular terms over `[Y, 2Y)`. -/
theorem cchar_pair_trivial (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) {Y : ℕ} (J : Finset ℕ)
    (hJ : J ⊆ Finset.Ico Y (2 * Y)) : ‖∑ n ∈ J, g n‖ ≤ Y := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ J, ‖g n‖ ≤ ∑ _n ∈ J, (1 : ℝ) := Finset.sum_le_sum fun n _ => hg n
    _ = J.card := by simp
    _ ≤ (Finset.Ico Y (2 * Y)).card := by exact_mod_cast Finset.card_le_card hJ
    _ = Y := by simp; omega

/-- `Y ≥ Z^{b/2}` for the Type I length `Y = Z/m`, `m ≤ Z^{2b}`, `b ≤ 1/4`. -/
theorem cchar_typeI_length {Z bexp : ℝ} (hZ : 1 ≤ Z) (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ Z ^ (2 * bexp)) : Z ^ (bexp / 2) ≤ Z / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  rw [le_div_iff₀ hm0]
  calc Z ^ (bexp / 2) * m ≤ Z ^ (bexp / 2) * Z ^ (2 * bexp) :=
        mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by linarith) _)
    _ = Z ^ (bexp / 2 + 2 * bexp) := (Real.rpow_add (by linarith) _ _).symm
    _ ≤ Z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
    _ = Z := Real.rpow_one Z

/-- `Y > Z^b/2` gives `Y ≥ Z^{b/2}` once `Z^{b/2} ≥ 2`. -/
theorem cchar_typeII_length {Z bexp Y : ℝ} (hZ : 1 ≤ Z) (hb0 : 0 < bexp)
    (h2 : (2 : ℝ) ≤ Z ^ (bexp / 2)) (hY : Z ^ bexp / 2 < Y) : Z ^ (bexp / 2) ≤ Y := by
  have hsplit : Z ^ bexp = Z ^ (bexp / 2) * Z ^ (bexp / 2) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have h0 : 0 ≤ Z ^ (bexp / 2) := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- `N = Y^ζ ≥ max(1, N_l)` from `Y ≥ Z^{b/2}` and `Z ≥ max(1, N_l)^{1/t}`, `t ≤ bζ/2`. -/
theorem cchar_N_large {Z Y bexp ζ t Nl : ℝ} (hZ : 1 ≤ Z) (hb0 : 0 < bexp) (hζ : 0 < ζ)
    (ht : 0 < t) (htb : t ≤ bexp / 2 * ζ) (hY : Z ^ (bexp / 2) ≤ Y)
    (hZN : max 1 Nl ^ (1 / t) ≤ Z) : max 1 Nl ≤ Y ^ ζ := by
  have hM : 0 < max 1 Nl := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : (Z ^ (bexp / 2)) ^ ζ ≤ Y ^ ζ :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hY hζ.le
  rw [← Real.rpow_mul (by linarith)] at h1
  have h2 : Z ^ t ≤ Z ^ (bexp / 2 * ζ) := Real.rpow_le_rpow_of_exponent_le hZ htb
  have h3 : (max 1 Nl ^ (1 / t)) ^ t ≤ Z ^ t :=
    Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hZN ht.le
  rw [← Real.rpow_mul hM.le, one_div_mul_cancel ht.ne', Real.rpow_one] at h3
  linarith

/-- The bad-pair contribution: `∑_{m_1, m_2 ∈ A} 1_{(m_1,m_2) ∈ bad} Y ≤ Y |bad|`. -/
theorem cchar_bad_sum (A : Finset ℕ) (bad : Finset (ℕ × ℕ)) (Y : ℝ) (hY : 0 ≤ Y) :
    ∑ m₁ ∈ A, ∑ m₂ ∈ A, (if (m₁, m₂) ∈ bad then Y else 0) ≤ Y * bad.card := by
  classical
  rw [← Finset.sum_product' (f := fun m₁ m₂ => if (m₁, m₂) ∈ bad then Y else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hY
  exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)

end GelfondSarnak.PisotNumeration
