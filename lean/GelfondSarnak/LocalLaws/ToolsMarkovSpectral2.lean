import GelfondSarnak.LocalLaws.ToolsMarkovSpectral

/-!
# Lemma `a:markov-moments`, the spectral expansion of `ν(P + E(z))^n 1`

Paper, proof of Lemma `a:markov-moments`: for a matrix `P` with
`P1 = 1`, `πP = π`, `π1 = 1`, invertible `I − P + 1π` and geometrically decaying powers of
`P − 1π`, and a perturbation `E(z) = O(|z|)`, we get
`ν(P + E(z))^n 1 = c_ν(z)λ(z)^n + O(|z|ρ^n)` with `c_ν(z) = 1 + O(|z|)` uniformly in initial rows
of total mass at most one, and the eigenvalue `λ(z) = 1 + π·E(z)(1 + u(z))` with
`u(z) = S(E(z)1 − (π·E(z)1)1) + O(|z|²)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Matrix Filter Topology
open scoped BigOperators

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The rank one spectral projection and the powers of a matrix with a simple eigenvalue. -/
theorem rankOne_power (P' : Matrix V V ℂ) (b ℓ : V → ℂ) (lam κ : ℂ) (hκ : ℓ ⬝ᵥ b = κ)
    (hκ0 : κ ≠ 0) (hb : P' *ᵥ b = lam • b) (hℓ : ℓ ᵥ* P' = lam • ℓ) :
    ∀ n : ℕ, 1 ≤ n → P' ^ n = lam ^ n • vecMulVec (κ⁻¹ • b) ℓ +
      (P' - lam • vecMulVec (κ⁻¹ • b) ℓ) ^ n := by
  set Pr := vecMulVec (κ⁻¹ • b) ℓ with hPr
  have h1 : P' * Pr = lam • Pr := by
    rw [hPr, Matrix.mul_vecMulVec, Matrix.mulVec_smul, hb, smul_comm, vecMulVec_smul_left]
  have h2 : Pr * P' = lam • Pr := by
    rw [hPr, Matrix.vecMulVec_mul, hℓ]
    ext i j; simp [vecMulVec_apply]; ring
  have h3 : Pr * Pr = Pr := by
    rw [hPr, vecMulVec_mul_vecMulVec, dotProduct_smul, hκ, smul_eq_mul, inv_mul_cancel₀ hκ0,
      one_smul]
  set Q := P' - lam • Pr with hQ
  have hQPr : Q * Pr = 0 := by rw [hQ, sub_mul, h1, smul_mul_assoc, h3, sub_self]
  have hPrQ : Pr * Q = 0 := by rw [hQ, mul_sub, h2, mul_smul_comm, h3, sub_self]
  have hP : P' = lam • Pr + Q := by rw [hQ]; abel
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [zero_add, pow_one]; exact hP
    · have hQn : Q ^ n * Pr = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [pow_succ, mul_assoc, hQPr, mul_zero]
      calc P' ^ (n + 1) = P' ^ n * P' := pow_succ _ _
        _ = (lam ^ n • Pr + Q ^ n) * (lam • Pr + Q) := by rw [ih hpos, ← hP]
        _ = (lam ^ n * lam) • (Pr * Pr) + lam ^ n • (Pr * Q) + lam • (Q ^ n * Pr) + Q ^ n * Q := by
            rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
              mul_smul_comm, smul_smul]; abel
        _ = lam ^ (n + 1) • Pr + Q ^ (n + 1) := by
            rw [h3, hPrQ, hQn, smul_zero, smul_zero, add_zero, add_zero, ← pow_succ, ← pow_succ]

/-- The perturbation of the rank one projection `1π`. -/
theorem vmv_perturb_le [Nonempty V] (s : ℂ) (u u' π : V → ℂ) :
    ‖vecMulVec (s • (1 + u)) (π + u') - vecMulVec 1 π‖ ≤
      (‖s - 1‖ + ‖s‖ * ‖u‖) * (Fintype.card V * (‖π‖ + ‖u'‖)) + Fintype.card V * ‖u'‖ := by
  have hsplit : vecMulVec (s • (1 + u)) (π + u') - vecMulVec 1 π =
      vecMulVec ((s - 1) • (1 : V → ℂ) + s • u) (π + u') + vecMulVec 1 u' := by
    ext i j; simp [vecMulVec_apply]; ring
  rw [hsplit]
  have hx : ‖(s - 1) • (1 : V → ℂ) + s • u‖ ≤ ‖s - 1‖ + ‖s‖ * ‖u‖ := by
    calc _ ≤ ‖(s - 1) • (1 : V → ℂ)‖ + ‖s • u‖ := norm_add_le _ _
      _ = ‖s - 1‖ + ‖s‖ * ‖u‖ := by rw [norm_smul, norm_smul, norm_one_vec, mul_one]
  have hy : ∑ j, ‖(π + u') j‖ ≤ Fintype.card V * (‖π‖ + ‖u'‖) :=
    (sum_norm_le_card _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
  calc _ ≤ ‖vecMulVec ((s - 1) • (1 : V → ℂ) + s • u) (π + u')‖ + ‖vecMulVec (1 : V → ℂ) u'‖ :=
        norm_add_le _ _
    _ ≤ ‖(s - 1) • (1 : V → ℂ) + s • u‖ * ∑ j, ‖(π + u') j‖ + ‖(1 : V → ℂ)‖ * ∑ j, ‖u' j‖ :=
        add_le_add (mnorm_vecMulVec_le _ _) (mnorm_vecMulVec_le _ _)
    _ ≤ (‖s - 1‖ + ‖s‖ * ‖u‖) * (Fintype.card V * (‖π‖ + ‖u'‖)) +
          1 * (Fintype.card V * ‖u'‖) := by
        rw [norm_one_vec]
        exact add_le_add (mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (by positivity)) (mul_le_mul_of_nonneg_left (sum_norm_le_card _) zero_le_one)
    _ = _ := by ring

theorem norm_dot_le_of_mass {ν : V → ℂ} (hν : ∑ i, ‖ν i‖ ≤ 1) (x : V → ℂ) : ‖ν ⬝ᵥ x‖ ≤ ‖x‖ :=
  (norm_dotProduct_le' ν x).trans (by
    calc (∑ i, ‖ν i‖) * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hν (norm_nonneg _)
      _ = ‖x‖ := one_mul _)

set_option maxHeartbeats 4000000 in
/-- The spectral expansion of `ν(P + E(z))^n 1`. -/
theorem spectral_expansion [Nonempty V] (P S : Matrix V V ℂ) (π : V → ℂ)
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ1 : π ⬝ᵥ 1 = 1)
    (hS1 : S * (1 - P + vecMulVec 1 π) = 1) (hS2 : (1 - P + vecMulVec 1 π) * S = 1)
    {C₀ ρ₀ : ℝ} (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ < 1)
    (hgap : ∀ m : ℕ, ‖(P - vecMulVec 1 π) ^ m‖ ≤ C₀ * ρ₀ ^ m)
    (Ez : ℂ → Matrix V V ℂ) {δ₀ c₁ : ℝ} (hδ₀ : 0 < δ₀) (hc₁ : 0 ≤ c₁)
    (hE : ∀ z : ℂ, ‖z‖ ≤ δ₀ → ‖Ez z‖ ≤ c₁ * ‖z‖) :
    ∃ δ > 0, ∃ K ≥ 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ (u : ℂ → V → ℂ) (Pr : ℂ → Matrix V V ℂ),
      ∀ z : ℂ, ‖z‖ ≤ δ →
      ‖u z‖ ≤ K * ‖z‖ ∧
      ‖u z - S *ᵥ (Ez z *ᵥ 1 - (π ⬝ᵥ (Ez z *ᵥ 1)) • 1)‖ ≤ K * ‖z‖ ^ 2 ∧
      (1 + π ⬝ᵥ (Ez z *ᵥ (1 + u z))) ≠ 0 ∧
      ∀ ν : V → ℂ, ∑ i, ‖ν i‖ ≤ 1 → ν ⬝ᵥ 1 = 1 →
        ‖ν ⬝ᵥ (Pr z *ᵥ 1) - 1‖ ≤ K * ‖z‖ ∧
        ∀ n : ℕ, ‖ν ⬝ᵥ ((P + Ez z) ^ n *ᵥ 1) -
          ν ⬝ᵥ (Pr z *ᵥ 1) * (1 + π ⬝ᵥ (Ez z *ᵥ (1 + u z))) ^ n‖ ≤ K * ‖z‖ * ρ ^ n := by
  obtain ⟨ε₀, hε₀, K₁, hK₁, U, hU⟩ := perturbed_eigvec P S 1 π hP1 hπP hπ1 hS2
  have hT1 : Pᵀ *ᵥ π = π := by rw [Matrix.mulVec_transpose]; exact hπP
  have hT2 : (1 : V → ℂ) ᵥ* Pᵀ = 1 := by rw [Matrix.vecMul_transpose]; exact hP1
  have hT3 : (1 : V → ℂ) ⬝ᵥ π = 1 := by rw [dotProduct_comm]; exact hπ1
  have hT4 : (1 - Pᵀ + vecMulVec π 1) * Sᵀ = 1 := by
    have : (1 - Pᵀ + vecMulVec π 1) = (1 - P + vecMulVec 1 π)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_vecMulVec]
    rw [this, ← Matrix.transpose_mul, hS1, Matrix.transpose_one]
  obtain ⟨ε₀', hε₀', K₁', hK₁', U', hU'⟩ := perturbed_eigvec Pᵀ Sᵀ π 1 hT1 hT2 hT3 hT4
  obtain ⟨η, hη, Cq, ρ, hCq, hρ0, hρ1, hQ⟩ := pow_perturb hρ₀0 hρ₀1 hgap
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hN : 1 ≤ N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  set Λ : ℝ := ∑ i, ‖π i‖ with hΛdef
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set ku : ℝ := K₁ * c₁ with hku
  set ku' : ℝ := K₁' * (N * c₁) with hku'
  set kl : ℝ := 2 * Λ * c₁ with hkl
  set kk : ℝ := N * ku' * ku with hkk
  set kQ : ℝ := c₁ + (2 * (kl + kk) + 3 * ku) * (N * (‖π‖ + 1)) + N * ku' with hkQ
  set kP : ℝ := (2 * kk + 2 * ku) * (N * (‖π‖ + 1)) + N * ku' with hkP
  have hku0 : 0 ≤ ku := by positivity
  have hku'0 : 0 ≤ ku' := by positivity
  have hkl0 : 0 ≤ kl := by positivity
  have hkk0 : 0 ≤ kk := by positivity
  have hkQ0 : 0 ≤ kQ := by positivity
  have hkP0 : 0 ≤ kP := by positivity
  set δ : ℝ := min δ₀ (min 1 (min (ε₀ / (c₁ + 1)) (min (ε₀' / (N * (c₁ + 1)))
    (min (1 / (ku + 1)) (min (1 / (ku' + 1)) (min (1 / (2 * (kk + 1)))
    (min (1 / (2 * (kl + 1))) (η / (kQ + 1))))))))) with hδdef
  have hδpos : 0 < δ := by
    simp only [hδdef, lt_min_iff]
    refine ⟨hδ₀, one_pos, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity⟩
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδ2 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε₀ / (c₁ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ ε₀' / (N * (c₁ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hδ5 : δ ≤ 1 / (ku + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ6 : δ ≤ 1 / (ku' + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδ7 : δ ≤ 1 / (2 * (kk + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))))
  have hδ8 : δ ≤ 1 / (2 * (kl + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hδ9 : δ ≤ η / (kQ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))))
  -- the functions
  set u : ℂ → V → ℂ := fun z => U (Ez z) with hudef
  set u' : ℂ → V → ℂ := fun z => U' (Ez z)ᵀ with hu'def
  set κf : ℂ → ℂ := fun z => (π + u' z) ⬝ᵥ (1 + u z) with hκdef
  set Pr : ℂ → Matrix V V ℂ := fun z => vecMulVec ((κf z)⁻¹ • (1 + u z)) (π + u' z) with hPrdef
  set K : ℝ := ku + K₁ * c₁ ^ 2 + kP + Cq * kQ / ρ with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨δ, hδpos, K, hK0, ρ, hρ0, hρ1, u, Pr, fun z hz => ?_⟩
  set t : ℝ := ‖z‖ with htdef
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t ≤ 1 := hz.trans hδ2
  have hEz : ‖Ez z‖ ≤ c₁ * t := hE z (hz.trans hδ1)
  have hc1t : c₁ * t ≤ (c₁ + 1) * t := by nlinarith
  have hEsmall : ‖Ez z‖ ≤ ε₀ := by
    have : (c₁ + 1) * t ≤ ε₀ := by
      have h := hz.trans hδ3
      rw [le_div_iff₀ (by positivity)] at h; linarith
    linarith
  have hEt : ‖(Ez z)ᵀ‖ ≤ N * c₁ * t :=
    (mnorm_transpose_le _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hEz (by positivity))
  have hEtsmall : ‖(Ez z)ᵀ‖ ≤ ε₀' := by
    have : N * (c₁ + 1) * t ≤ ε₀' := by
      have h := hz.trans hδ4
      rw [le_div_iff₀ (by positivity)] at h; linarith
    have : N * c₁ * t ≤ N * (c₁ + 1) * t := by
      have := mul_le_mul_of_nonneg_left hc1t (by positivity : (0:ℝ) ≤ N)
      linarith
    linarith
  obtain ⟨hlu, hu, heig, hu2⟩ := hU (Ez z) hEsmall
  obtain ⟨hlu', hu', heig', -⟩ := hU' (Ez z)ᵀ hEtsmall
  have hun : ‖u z‖ ≤ ku * t := by
    calc ‖u z‖ ≤ K₁ * ‖Ez z‖ := hu
      _ ≤ K₁ * (c₁ * t) := mul_le_mul_of_nonneg_left hEz hK₁
      _ = ku * t := by rw [hku]; ring
  have hu'n : ‖u' z‖ ≤ ku' * t := by
    calc ‖u' z‖ ≤ K₁' * ‖(Ez z)ᵀ‖ := hu'
      _ ≤ K₁' * (N * c₁ * t) := mul_le_mul_of_nonneg_left hEt hK₁'
      _ = ku' * t := by rw [hku']; ring
  have hkut : ku * t ≤ 1 := by
    have h := hz.trans hδ5
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hku't : ku' * t ≤ 1 := by
    have h := hz.trans hδ6
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hkkt : kk * t ≤ 1 / 2 := by
    have h := hz.trans hδ7
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hklt : kl * t ≤ 1 / 2 := by
    have h := hz.trans hδ8
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hkQt : kQ * t ≤ η := by
    have h := hz.trans hδ9
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hu1 : ‖u z‖ ≤ 1 := hun.trans hkut
  have hu'1 : ‖u' z‖ ≤ 1 := hu'n.trans hku't
  -- `κ = 1 + u'⬝u`
  have hκeq : κf z = 1 + u' z ⬝ᵥ u z := by
    simp only [hκdef]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hπ1, hlu, dotProduct_comm (u' z) 1, hlu']
    ring
  have hκ1 : ‖κf z - 1‖ ≤ kk * t := by
    rw [hκeq, add_sub_cancel_left]
    calc ‖u' z ⬝ᵥ u z‖ ≤ (∑ i, ‖u' z i‖) * ‖u z‖ := norm_dotProduct_le' _ _
      _ ≤ (N * ‖u' z‖) * ‖u z‖ :=
          mul_le_mul_of_nonneg_right (sum_norm_le_card _) (norm_nonneg _)
      _ ≤ (N * (ku' * t)) * (ku * t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu'n (by positivity)) hun (norm_nonneg _)
            (by positivity)
      _ = kk * t * t := by rw [hkk]; ring
      _ ≤ kk * t * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = kk * t := mul_one _
  have hκhalf : ‖κf z - 1‖ ≤ 1 / 2 := hκ1.trans hkkt
  have hκnorm : 1 / 2 ≤ ‖κf z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (κf z)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hκ0 : κf z ≠ 0 := by
    intro h; rw [h, norm_zero] at hκnorm; norm_num at hκnorm
  have hκinv : ‖(κf z)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    calc ‖κf z‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hκnorm
      _ = 2 := by norm_num
  -- the eigenvalue
  set lam : ℂ := 1 + π ⬝ᵥ (Ez z *ᵥ (1 + u z)) with hlamdef
  have hlam1 : ‖lam - 1‖ ≤ kl * t := by
    rw [hlamdef, add_sub_cancel_left]
    have h1 : ‖(1 : V → ℂ) + u z‖ ≤ 2 := by
      calc _ ≤ ‖(1 : V → ℂ)‖ + ‖u z‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one_vec]; linarith
    calc ‖π ⬝ᵥ (Ez z *ᵥ (1 + u z))‖ ≤ Λ * ‖Ez z *ᵥ (1 + u z)‖ := norm_dotProduct_le' _ _
      _ ≤ Λ * (‖Ez z‖ * ‖(1 : V → ℂ) + u z‖) :=
          mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) hΛ
      _ ≤ Λ * ((c₁ * t) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hEz h1 (norm_nonneg _) (by positivity)) hΛ
      _ = kl * t := by rw [hkl]; ring
  have hlamhalf : ‖lam - 1‖ ≤ 1 / 2 := hlam1.trans hklt
  have hlamnorm : ‖lam‖ ≤ 3 / 2 := by
    calc ‖lam‖ = ‖(lam - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖lam - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hlamhalf
    norm_num at hlamhalf
  -- the left eigenvector
  set lam' : ℂ := 1 + (1 : V → ℂ) ⬝ᵥ ((Ez z)ᵀ *ᵥ (π + u' z)) with hlam'def
  have hb : (P + Ez z) *ᵥ (1 + u z) = lam • (1 + u z) := heig
  have hℓ' : (π + u' z) ᵥ* (P + Ez z) = lam' • (π + u' z) := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_add]
    exact heig'
  have hlam'eq : lam' = lam := by
    have h1 : (π + u' z) ⬝ᵥ ((P + Ez z) *ᵥ (1 + u z)) = lam * κf z := by
      rw [hb, dotProduct_smul, smul_eq_mul]
    have h2 : (π + u' z) ⬝ᵥ ((P + Ez z) *ᵥ (1 + u z)) = lam' * κf z := by
      rw [Matrix.dotProduct_mulVec, hℓ', smul_dotProduct, smul_eq_mul]
    have h3 : (lam' - lam) * κf z = 0 := by linear_combination h1 - h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hκ0)
  have hℓ : (π + u' z) ᵥ* (P + Ez z) = lam • (π + u' z) := by rw [hℓ', hlam'eq]
  -- powers
  have hpow := rankOne_power (P + Ez z) (1 + u z) (π + u' z) lam (κf z) rfl hκ0 hb hℓ
  set Q : Matrix V V ℂ := P + Ez z - lam • Pr z with hQdef
  set Q₀ : Matrix V V ℂ := P - vecMulVec 1 π with hQ₀def
  have hQ₀1 : Q₀ *ᵥ 1 = 0 := by
    rw [hQ₀def, Matrix.sub_mulVec, hP1, vecMulVec_mulVec', hπ1, one_smul, sub_self]
  -- the projection is close to `1π`
  have hPrclose : ‖Pr z - vecMulVec 1 π‖ ≤ kP * t := by
    have h := vmv_perturb_le (κf z)⁻¹ (u z) (u' z) π
    have hs1 : ‖(κf z)⁻¹ - 1‖ ≤ 2 * (kk * t) := by
      have : (κf z)⁻¹ - 1 = (1 - κf z) * (κf z)⁻¹ := by field_simp
      rw [this, norm_mul, ← norm_neg, neg_sub]
      calc ‖κf z - 1‖ * ‖(κf z)⁻¹‖ ≤ (kk * t) * 2 :=
            mul_le_mul hκ1 hκinv (norm_nonneg _) (by positivity)
        _ = 2 * (kk * t) := by ring
    calc ‖Pr z - vecMulVec 1 π‖ ≤ (‖(κf z)⁻¹ - 1‖ + ‖(κf z)⁻¹‖ * ‖u z‖) *
          (N * (‖π‖ + ‖u' z‖)) + N * ‖u' z‖ := h
      _ ≤ (2 * (kk * t) + 2 * (ku * t)) * (N * (‖π‖ + 1)) + N * (ku' * t) := by
          gcongr
      _ = kP * t := by rw [hkP]; ring
  have hlamPr : ‖lam • Pr z - vecMulVec 1 π‖ ≤
      ((2 * (kl + kk) + 3 * ku) * (N * (‖π‖ + 1)) + N * ku') * t := by
    have hs : lam • Pr z = vecMulVec ((lam * (κf z)⁻¹) • (1 + u z)) (π + u' z) := by
      rw [hPrdef]; simp only; rw [← vecMulVec_smul_left, smul_smul]
    rw [hs]
    have h := vmv_perturb_le (lam * (κf z)⁻¹) (u z) (u' z) π
    have hs1 : ‖lam * (κf z)⁻¹ - 1‖ ≤ 2 * (kl + kk) * t := by
      have : lam * (κf z)⁻¹ - 1 = ((lam - 1) - (κf z - 1)) * (κf z)⁻¹ := by
        rw [sub_sub_sub_cancel_right, sub_mul, mul_inv_cancel₀ hκ0]
      rw [this, norm_mul]
      calc ‖(lam - 1) - (κf z - 1)‖ * ‖(κf z)⁻¹‖ ≤ (kl * t + kk * t) * 2 :=
            mul_le_mul ((norm_sub_le _ _).trans (add_le_add hlam1 hκ1)) hκinv (norm_nonneg _)
              (by positivity)
        _ = 2 * (kl + kk) * t := by ring
    have hs2 : ‖lam * (κf z)⁻¹‖ ≤ 3 := by
      rw [norm_mul]
      calc ‖lam‖ * ‖(κf z)⁻¹‖ ≤ 3 / 2 * 2 :=
            mul_le_mul hlamnorm hκinv (norm_nonneg _) (by norm_num)
        _ = 3 := by norm_num
    calc _ ≤ (‖lam * (κf z)⁻¹ - 1‖ + ‖lam * (κf z)⁻¹‖ * ‖u z‖) *
          (N * (‖π‖ + ‖u' z‖)) + N * ‖u' z‖ := h
      _ ≤ (2 * (kl + kk) * t + 3 * (ku * t)) * (N * (‖π‖ + 1)) + N * (ku' * t) := by
          gcongr
      _ = _ := by ring
  have hQclose : ‖Q - Q₀‖ ≤ kQ * t := by
    have : Q - Q₀ = Ez z - (lam • Pr z - vecMulVec 1 π) := by
      rw [hQdef, hQ₀def]; abel
    rw [this]
    calc _ ≤ ‖Ez z‖ + ‖lam • Pr z - vecMulVec 1 π‖ := norm_sub_le _ _
      _ ≤ c₁ * t + ((2 * (kl + kk) + 3 * ku) * (N * (‖π‖ + 1)) + N * ku') * t :=
          add_le_add hEz hlamPr
      _ = kQ * t := by rw [hkQ]; ring
  have hQpow := hQ Q (hQclose.trans hkQt)
  have hQ1 : ‖Q *ᵥ 1‖ ≤ kQ * t := by
    have : Q *ᵥ 1 = (Q - Q₀) *ᵥ 1 := by rw [Matrix.sub_mulVec Q Q₀ 1, hQ₀1, sub_zero]
    rw [this]
    calc ‖(Q - Q₀) *ᵥ 1‖ ≤ ‖Q - Q₀‖ * ‖(1 : V → ℂ)‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ kQ * t := by rw [norm_one_vec, mul_one]; exact hQclose
  -- the conclusions
  refine ⟨?_, ?_, hlam0, fun ν hνm hν1 => ?_⟩
  · calc ‖u z‖ ≤ ku * t := hun
      _ ≤ K * t := mul_le_mul_of_nonneg_right (by rw [hKdef]; linarith [mul_nonneg hK₁ (sq_nonneg c₁), hkP0, div_nonneg (mul_nonneg hCq hkQ0) hρ0.le]) ht0
  · calc ‖u z - S *ᵥ (Ez z *ᵥ 1 - (π ⬝ᵥ (Ez z *ᵥ 1)) • 1)‖ ≤ K₁ * ‖Ez z‖ ^ 2 := hu2
      _ ≤ K₁ * (c₁ * t) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hEz 2) hK₁
      _ = (K₁ * c₁ ^ 2) * t ^ 2 := by ring
      _ ≤ K * t ^ 2 := mul_le_mul_of_nonneg_right (by rw [hKdef]; linarith [hkP0, div_nonneg (mul_nonneg hCq hkQ0) hρ0.le]) (by positivity)
  have hcν : ‖ν ⬝ᵥ (Pr z *ᵥ 1) - 1‖ ≤ kP * t := by
    have h1 : ν ⬝ᵥ (vecMulVec 1 π *ᵥ 1) = 1 := by
      rw [vecMulVec_mulVec', hπ1, one_smul, hν1]
    have h2 : ν ⬝ᵥ (Pr z *ᵥ 1) - 1 = ν ⬝ᵥ ((Pr z - vecMulVec 1 π) *ᵥ 1) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, h1]
    rw [h2]
    calc _ ≤ ‖(Pr z - vecMulVec 1 π) *ᵥ 1‖ := norm_dot_le_of_mass hνm _
      _ ≤ ‖Pr z - vecMulVec 1 π‖ * ‖(1 : V → ℂ)‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ kP * t := by rw [norm_one_vec, mul_one]; exact hPrclose
  have hKP : kP ≤ K := by
    rw [hKdef]; linarith [mul_nonneg hK₁ (sq_nonneg c₁), div_nonneg (mul_nonneg hCq hkQ0) hρ0.le]
  refine ⟨hcν.trans (mul_le_mul_of_nonneg_right hKP ht0), fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ‖ν ⬝ᵥ ((P + Ez z) ^ 0 *ᵥ 1) - ν ⬝ᵥ (Pr z *ᵥ 1) * lam ^ 0‖ =
        ‖ν ⬝ᵥ (Pr z *ᵥ 1) - 1‖ := by
      rw [pow_zero, pow_zero, Matrix.one_mulVec, hν1, mul_one, ← norm_neg, neg_sub]
    rw [h0, pow_zero, mul_one]
    exact hcν.trans (mul_le_mul_of_nonneg_right hKP ht0)
  · have hPn := hpow n hn
    have hdiff : ν ⬝ᵥ ((P + Ez z) ^ n *ᵥ 1) - ν ⬝ᵥ (Pr z *ᵥ 1) * lam ^ n =
        ν ⬝ᵥ (Q ^ n *ᵥ 1) := by
      rw [hPn, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [hdiff]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hQk := hQpow k
    calc ‖ν ⬝ᵥ (Q ^ (k + 1) *ᵥ 1)‖ ≤ ‖Q ^ (k + 1) *ᵥ 1‖ := norm_dot_le_of_mass hνm _
      _ = ‖Q ^ k *ᵥ (Q *ᵥ 1)‖ := by rw [pow_succ, ← Matrix.mulVec_mulVec]
      _ ≤ ‖Q ^ k‖ * ‖Q *ᵥ 1‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ (Cq * ρ ^ k) * (kQ * t) := mul_le_mul hQk hQ1 (norm_nonneg _) (by positivity)
      _ = (Cq * kQ / ρ) * t * ρ ^ (k + 1) := by field_simp; ring
      _ ≤ K * t * ρ ^ (k + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ ht0
          rw [hKdef]; linarith [mul_nonneg hK₁ (sq_nonneg c₁)]

end GelfondSarnak.LocalLaws
