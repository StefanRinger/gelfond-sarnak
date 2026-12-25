import GelfondSarnak.PisotNumeration.CQLowMir

/-!
# Paired lower elimination: the mirror images of the ladder displacements

Paper, proof of Proposition `c:quadratic-local`: the mirror map
`T = (−1)^{e+n} M^{−n} 𝓡` (`n = 2u_0 + W + 1`) swaps the components of a displacement: the
physical coordinate of `T z` is `∓ z'/β^n` and the conjugate coordinate of `A^j T z` is
`∓ β^{n−j} phys(z)`. Hence a ladder displacement (`|(A^j z)_m| ≤ 2c₀`, `j ≤ J = W + 2u_0`)
has a mirror image with marker margin `O(c₀)` and strip width `O(β^{−u_0})` at depth `u_0 + W`
(`CQuadData.cqlow_mir_small`), and the resonances of the reflected flow are the individual rows
`kT` (`|kT| ≪ Q^{6/5} |k|`), covered by test (b) through `Q^{200d}`
(`CQuadData.cqlow_mir_res`).

* `CQuadData.cqlow_cqnC_le`, `CQuadData.cqlow_Tm_phys`, `CQuadData.cqlow_Tm_margin`,
  `CQuadData.cqlow_mir_res`, `CQuadData.cqlow_mir_small`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Matrix Finset

namespace CQuadData

variable (q : CQuadData)

theorem cqlow_cqnC_le (h : q.σ = -1) {l : Fin (dimP q.β) → ℝ} {c : ℝ} (hl : ∀ m, |l m| ≤ c) :
    |cqnC q l| ≤ 2 * c := by
  obtain ⟨-, -, -, hg1, hg0⟩ := q.neg_range h
  have hga : |q.γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  unfold cqnC
  have h0 := hl (cqnI0 q)
  have h1 := hl (cqnI1 q)
  have hc : 0 ≤ c := (abs_nonneg _).trans h0
  calc |l (cqnI0 q) + l (cqnI1 q) * q.γ| ≤ |l (cqnI0 q)| + |l (cqnI1 q)| * |q.γ| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
    _ ≤ c + c * 1 := by gcongr
    _ = 2 * c := by ring

theorem cqlow_Tm_phys (r W u₀ : ℕ) (u : Fin (dimP q.β) → ℝ) :
    |phys q.β (cqnAct q (q.cqlowTm r W u₀) u)| = |cqnC q u| / q.β ^ (2 * u₀ + W + 1) := by
  unfold cqlowTm
  rw [q.cqloc_phys_T, abs_div, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos q.beta_pos _)]

/-- The marker margin of the iterates of a mirror image. -/
theorem cqlow_Tm_margin (h : q.σ = -1) (r W u₀ j : ℕ) (hj : j ≤ 2 * u₀ + W + 1)
    (u : Fin (dimP q.β) → ℝ) (i : Fin (dimP q.β)) :
    |(Amul^[j] (cqnAct q (q.cqlowTm r W u₀) u)) i| ≤
      (q.β ^ (2 * u₀ + W + 2) * |phys q.β u| + |cqnC q u|) / (q.β - q.γ) := by
  have hb := q.one_lt
  have hb0 := q.beta_pos
  have hbg := q.cqloc_beta_sub_gamma h
  set n := 2 * u₀ + W + 1 with hn
  set l := Amul^[j] (cqnAct q (q.cqlowTm r W u₀) u)
  refine (q.cqlow_coord_le h l i).trans ?_
  refine div_le_div_of_nonneg_right ?_ hbg.le
  have hp : |phys q.β l| ≤ |cqnC q u| := by
    simp only [l]
    rw [cqn_phys_Amul_iter, abs_mul, abs_of_pos (pow_pos hb0 _), cqlow_Tm_phys]
    rw [mul_div_assoc']
    rw [div_le_iff₀ (pow_pos hb0 _)]
    have : q.β ^ j ≤ q.β ^ n := pow_le_pow_right₀ hb.le hj
    nlinarith [abs_nonneg (cqnC q u)]
  have hcl : |cqnC q l| = |phys q.β u| * q.β ^ n / q.β ^ j := by
    simp only [l]
    unfold cqlowTm
    rw [cqnC_Amul_iter, q.cqloc_cqnC_T, abs_mul, abs_div, abs_mul, abs_neg, abs_pow q.γ j,
      abs_pow q.γ n, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow, one_mul, q.cqloc_abs_gamma]
    simp only [_root_.one_div_pow]
    field_simp
  have hc : q.β * |cqnC q l| ≤ q.β ^ (2 * u₀ + W + 2) * |phys q.β u| := by
    calc q.β * |cqnC q l| = |phys q.β u| * q.β ^ (n + 1) / q.β ^ j := by
          rw [hcl, pow_succ]; ring
      _ ≤ |phys q.β u| * q.β ^ (n + 1) :=
          div_le_self (by positivity) (one_le_pow₀ hb.le)
      _ = q.β ^ (2 * u₀ + W + 2) * |phys q.β u| := by
          rw [show n + 1 = 2 * u₀ + W + 2 by omega]; ring
  linarith

/-- The resonances of the reflected flow from the individual test (b) at `rW + u_0`. -/
theorem cqlow_mir_res (h : q.σ = -1) (r W u₀ : ℕ) {Q : ℝ} (hQ1 : 1 ≤ Q)
    (hd2 : (2 : ℝ) ≤ dimP q.β)
    (hbn : q.β ^ (2 * u₀ + W + 1) ≤ q.β * Q ^ (6 / 5 : ℝ))
    (hab : (dimP q.β : ℝ) * q.cqlocLip * q.β ≤ Q)
    {α : Fin (dimP q.β) → ℝ} {δr : ℝ}
    (htest : ∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP q.β) →
      δr ≤ dZ (dotR k α))
    {K : ℕ} (hKQ : (K : ℝ) ≤ Q ^ (190 * dimP q.β)) :
    ∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k (cqnAct q (q.cqlowTm r W u₀) α)) := by
  have hQ0 : 0 < Q := by linarith
  have hβ0 := q.beta_pos
  intro k hk hki
  rw [cqlow_dotR_act]
  refine htest _ (q.cqlow_vecMul_ne_zero (q.cqloc_T_det _ _) hk) ?_
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg hQ0.le _)).2 fun j => ?_
  rw [Int.norm_eq_abs]
  have hk' : ∀ i, |((k i : ℤ) : ℝ)| ≤ K := fun i => by
    rw [← Int.cast_abs]; exact_mod_cast hki i
  have h1 := q.cqlow_vecMul_le (q.cqlowTm r W u₀) (C := q.cqlocLip * q.β ^ (2 * u₀ + W + 1))
    (fun i j => q.cqlow_T_entry h _ _ i j) k hk' j
  refine h1.trans ?_
  have hLip0 : 0 < q.cqlocLip := q.cqloc_Lip_pos h
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hexp : Q * (Q ^ (190 * dimP q.β) * Q ^ (6 / 5 : ℝ)) ≤ Q ^ (200 * dimP q.β) := by
    rw [← Real.rpow_natCast Q (190 * dimP q.β), ← Real.rpow_natCast Q (200 * dimP q.β)]
    have e1 : Q * (Q ^ (((190 * dimP q.β : ℕ) : ℝ)) * Q ^ (6 / 5 : ℝ)) =
        Q ^ ((1 : ℝ) + ((190 * dimP q.β : ℕ) : ℝ) + 6 / 5) := by
      rw [Real.rpow_add hQ0, Real.rpow_add hQ0, Real.rpow_one]; ring
    rw [e1]
    exact clowF_rpow_mono hQ1 (by push_cast; linarith)
  calc (dimP q.β : ℝ) * (K * (q.cqlocLip * q.β ^ (2 * u₀ + W + 1)))
      ≤ dimP q.β * (Q ^ (190 * dimP q.β) * (q.cqlocLip * (q.β * Q ^ (6 / 5 : ℝ)))) := by
        gcongr
    _ = (dimP q.β * q.cqlocLip * q.β) * (Q ^ (190 * dimP q.β) * Q ^ (6 / 5 : ℝ)) := by ring
    _ ≤ Q * (Q ^ (190 * dimP q.β) * Q ^ (6 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hab (by positivity)
    _ ≤ _ := hexp

/-- The mirror images of the admissible displacements: marker margin and strip width. -/
theorem cqlow_mir_small (h : q.σ = -1) (r W u₀ J : ℕ) (hJu : J = u₀ + W + u₀)
    {ε' c₀ Sβ t : ℝ} (hSβ : (∑ k : Fin (dimP q.β), q.β ^ (k : ℕ)) = Sβ)
    (hc1 : c₀ ≤ 1)
    (hc₀K : (2 * q.β ^ 2 * Sβ + 4) * c₀ / (q.β - q.γ) ≤ ε' / 16)
    (ht1 : t ≤ 1)
    (ht : (q.β ^ 2 * Sβ * q.β ^ J + 2) * t / (q.β - q.γ) ≤ ε' / 16) (hε' : 0 < ε')
    {L : ℕ} (e : Fin L → ℕ) (hen : ∀ j, e j ≤ 2 * u₀ + W + 1)
    (w : Fin (dimP q.β) → ℝ) (hwp : |phys q.β w| ≤ 2 * c₀ * Sβ / q.β ^ J)
    (hwC : |cqnC q w| ≤ 4 * c₀) (ν : Fin (dimP q.β) → ℝ) (hν : ∀ m, |ν m| ≤ t) :
    (∀ j i, |(Amul^[e j] (cqnAct q (q.cqlowTm r W u₀) (w + ν))) i| < ε' / 4) ∧
      q.β ^ (u₀ + W) * |phys q.β (cqnAct q (q.cqlowTm r W u₀) (w + ν))| ≤ 6 / q.β ^ u₀ := by
  have hβ0 := q.beta_pos
  have hbg := q.cqloc_beta_sub_gamma h
  have hνp : |phys q.β ν| ≤ t * Sβ := by
    have := abs_phys_le hβ0 hν; rwa [hSβ] at this
  have hνC : |cqnC q ν| ≤ 2 * t := q.cqlow_cqnC_le h hν
  have hup : |phys q.β (w + ν)| ≤ 2 * c₀ * Sβ / q.β ^ J + t * Sβ := by
    rw [phys_add]; exact (abs_add_le _ _).trans (add_le_add hwp hνp)
  have huC : |cqnC q (w + ν)| ≤ 4 * c₀ + 2 * t := by
    rw [cqnC_add]; exact (abs_add_le _ _).trans (add_le_add hwC hνC)
  have hSβ0 : 0 ≤ Sβ := hSβ ▸ Finset.sum_nonneg (fun k _ => (pow_pos hβ0 _).le)
  refine ⟨fun j i => ?_, ?_⟩
  · refine lt_of_le_of_lt (q.cqlow_Tm_margin h r W u₀ (e j) (hen j) (w + ν) i) ?_
    have hbn : q.β ^ (2 * u₀ + W + 2) = q.β ^ 2 * q.β ^ J := by
      rw [hJu, ← pow_add]; ring_nf
    have hbJ0 : 0 < q.β ^ J := pow_pos hβ0 _
    have hnum : q.β ^ (2 * u₀ + W + 2) * |phys q.β (w + ν)| + |cqnC q (w + ν)| ≤
        (2 * q.β ^ 2 * Sβ + 4) * c₀ + (q.β ^ 2 * Sβ * q.β ^ J + 2) * t := by
      rw [hbn]
      have e1 : q.β ^ 2 * q.β ^ J * (2 * c₀ * Sβ / q.β ^ J + t * Sβ) =
          2 * q.β ^ 2 * Sβ * c₀ + q.β ^ 2 * Sβ * q.β ^ J * t := by
        field_simp
      have h1 := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ q.β ^ 2 * q.β ^ J)
      rw [e1] at h1
      linarith
    calc (q.β ^ (2 * u₀ + W + 2) * |phys q.β (w + ν)| + |cqnC q (w + ν)|) / (q.β - q.γ)
        ≤ ((2 * q.β ^ 2 * Sβ + 4) * c₀ + (q.β ^ 2 * Sβ * q.β ^ J + 2) * t) / (q.β - q.γ) :=
          div_le_div_of_nonneg_right hnum hbg.le
      _ = (2 * q.β ^ 2 * Sβ + 4) * c₀ / (q.β - q.γ) +
          (q.β ^ 2 * Sβ * q.β ^ J + 2) * t / (q.β - q.γ) := by ring
      _ ≤ ε' / 16 + ε' / 16 := add_le_add hc₀K ht
      _ < ε' / 4 := by linarith
  · rw [cqlow_Tm_phys]
    have h1 : |cqnC q (w + ν)| ≤ 6 := by linarith
    have e1 : q.β ^ (u₀ + W) * (|cqnC q (w + ν)| / q.β ^ (2 * u₀ + W + 1)) =
        |cqnC q (w + ν)| / (q.β ^ u₀ * q.β) := by
      rw [show 2 * u₀ + W + 1 = (u₀ + W) + u₀ + 1 by ring, pow_add, pow_add, pow_one]
      field_simp
      ring
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < q.β ^ u₀ := pow_pos hβ0 _
    have hb := q.one_lt
    nlinarith

end CQuadData

end GelfondSarnak.PisotNumeration
