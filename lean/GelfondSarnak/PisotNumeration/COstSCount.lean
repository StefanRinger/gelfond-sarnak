import GelfondSarnak.PisotNumeration.COstSWin
import GelfondSarnak.PisotNumeration.COstSHigh

/-!
# Ostrowski sampling: the bad grid points of one copy

Paper, proof of Proposition `c:ostrowski-sampling`: "The upper words below `J_0` are read on a
grid of mesh `Q^{-5}`; the points within `Q^{-5}` of a cell boundary are counted by Weyl's
inequality with the frequencies `k · b_{h_r}` of `c:ostrowski-dual`."

* `costs_norm_le_of_comp`, `costs_one_le_norm`: sup norms of integer vectors;
* `costs_copy_count`: for one copy `V` of degree `≤ s` with leading coefficient
  `1/B_p ≤ |V_s| ≤ Λ`, one upper window `r > H` and the mesh `R ≤ 2Q^5`, the points of a box of
  length `L` with `V(z) b_{h_r}` within `1/R` of a frontier number at most
  `C_A (A+1) Q (L/R + R L^{1−κ})`, provided `R Λ ≤ 4 Q^r L^{−η}` and
  `(A+1)² Q^r R B_p ≤ L^{s−η}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset Polynomial

variable {a : ℕ → ℕ} {A : ℕ}

theorem costs_norm_le_of_comp (k : Fin 2 → ℤ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m, ((|k m| : ℤ) : ℝ) ≤ c) : ‖k‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun m => ?_
  rw [Int.norm_eq_abs]
  exact_mod_cast h m

theorem costs_one_le_norm (k : Fin 2 → ℤ) (hk : k ≠ 0) : (1 : ℝ) ≤ ‖k‖ := by
  obtain ⟨m, hm⟩ : ∃ m, k m ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have h1 : (1 : ℝ) ≤ |(k m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  refine h1.trans ?_
  have := norm_le_pi_norm k m
  rwa [Int.norm_eq_abs] at this

open Classical in
/-- Paper: c:ostrowski-sampling, the bad grid points of one copy in one upper window. -/
theorem costs_copy_count (hb : Bounded a A) {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ (ε N : ℝ), (A : ℝ) + 1 < costlQ ε N → 4 ≤ costlH ε →
      ∀ r : ℕ, costlH ε < r → ∀ R : ℕ, 16 ≤ R → (R : ℝ) ≤ 2 * costlQ ε N ^ (5 : ℕ) →
      ∀ L : ℕ, L₀ ≤ L → ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ s → ∀ (Bp : ℕ) (Λ : ℝ), 0 < Bp →
      1 / (Bp : ℝ) ≤ |V.coeff s| → |V.coeff s| ≤ Λ →
      (R : ℝ) * Λ ≤ 4 * costlQ ε N ^ r * (L : ℝ) ^ (-η) →
      ((A : ℝ) + 1) ^ 2 * costlQ ε N ^ r * R * Bp ≤ (L : ℝ) ^ ((s : ℝ) - η) →
      (((range L).filter (fun x : ℕ => V.eval ((A₀ + (x : ℤ) : ℤ) : ℝ) •
          bvec a (costlh a ε N r) ∈
            costlNearB a (costlh a ε N (r - 1)) (costlh a ε N r) (1 / R))).card : ℝ) ≤
        costsCA A * (((A : ℝ) + 1) * costlQ ε N) * (L / R + R * (L : ℝ) ^ (1 - κ)) := by
  obtain ⟨κ, L₀, hκ, hwc⟩ := costs_window_count hb hs hη hη1
  refine ⟨κ, max L₀ 1, hκ, fun ε N hQ hH4 r hr R hR16 hR2 L hL A₀ V hV Bp Λ hBp hlo hΛ hup hlow
    => ?_⟩
  set Q := costlQ ε N with hQd
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hQ1 : 1 < Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hr1 : 1 ≤ r := by omega
  obtain ⟨hlt, hratio⟩ := costl_h_lt hb hQ hr1
  have hlo1 : 1 ≤ costlh a ε N (r - 1) :=
    (costl_first_bounds hb (one_lt_pow₀ hQ1 (by omega : r - 1 ≠ 0))).1
  obtain ⟨-, hqge0, hqle0⟩ := costl_first_bounds hb (X := Q ^ r) (one_lt_pow₀ hQ1 (by omega))
  have hqge : Q ^ r ≤ q a (costlh a ε N r) := hqge0
  have hqle : (q a (costlh a ε N r) : ℝ) ≤ (A + 1) * Q ^ r := hqle0
  have hL1 : (1 : ℝ) ≤ L := le_of_max_le_right hL
  have hRpos : (0 : ℝ) < R := by have : (16 : ℝ) ≤ R := by exact_mod_cast hR16
                                 linarith
  have hqpos : (0 : ℝ) < q a (costlh a ε N r) := cost_q_pos_real hb _
  have hqlo : (0 : ℝ) < q a (costlh a ε N (r - 1)) := cost_q_pos_real hb _
  have hQ5 : Q ^ (5 : ℕ) ≤ Q ^ r := pow_le_pow_right₀ hQ1.le (by omega)
  have hcond : ∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ m, |k m| ≤ (R / 8 - 1 : ℕ)) →
      (L : ℝ) ^ (η - s) ≤ |cupRow k (bvec a (costlh a ε N r)) * V.coeff s| ∧
      |cupRow k (bvec a (costlh a ε N r)) * V.coeff s| ≤ (L : ℝ) ^ (-η) := by
    intro k hk hkm
    have hR8 : ((R / 8 - 1 : ℕ) : ℝ) ≤ (R : ℝ) / 8 := by
      have h1 : ((R / 8 - 1 : ℕ) : ℝ) ≤ ((R / 8 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      exact h1.trans Nat.cast_div_le
    have hkn : ‖k‖ ≤ (R : ℝ) / 8 := costs_norm_le_of_comp k (by positivity) fun m =>
      (by exact_mod_cast hkm m : ((|k m| : ℤ) : ℝ) ≤ ((R / 8 - 1 : ℕ) : ℝ)).trans hR8
    have hk1 := costs_one_le_norm k hk
    have hkq : ‖k‖ < q a (costlh a ε N r) := by
      have : (R : ℝ) / 8 < Q ^ (5 : ℕ) := by
        have : 0 < Q ^ (5 : ℕ) := by positivity
        linarith
      linarith
    obtain ⟨hd1, hd2⟩ := costs_dual_cupRow hb _ k hk hkq
    rw [abs_mul]
    constructor
    · -- lower bound
      have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
      have e1 : (1 : ℝ) / (((A : ℝ) + 1) ^ 2 * Q ^ r * R * Bp) ≤
          |cupRow k (bvec a (costlh a ε N r))| * |V.coeff s| := by
        have h1 : (1 : ℝ) / (8 * ((A : ℝ) + 1)) / (((A : ℝ) + 1) * Q ^ r * ((R : ℝ) / 8)) ≤
            1 / (8 * ((A : ℝ) + 1)) / (q a (costlh a ε N r) * ‖k‖) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul hqle hkn (norm_nonneg _) (by positivity)
        have h2 : (1 : ℝ) / (((A : ℝ) + 1) ^ 2 * Q ^ r * R * Bp) =
            1 / (8 * ((A : ℝ) + 1)) / (((A : ℝ) + 1) * Q ^ r * ((R : ℝ) / 8)) * (1 / Bp) := by
          field_simp
        rw [h2]
        exact mul_le_mul (h1.trans hd1) hlo (by positivity) (abs_nonneg _)
      refine le_trans ?_ e1
      have hLs : (0 : ℝ) < (L : ℝ) ^ ((s : ℝ) - η) := by positivity
      rw [show (η - s : ℝ) = -((s : ℝ) - η) by ring, Real.rpow_neg (by positivity),
        ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hlow
    · -- upper bound
      calc |cupRow k (bvec a (costlh a ε N r))| * |V.coeff s|
          ≤ (2 * ‖k‖ / q a (costlh a ε N r)) * Λ :=
            mul_le_mul hd2 hΛ (abs_nonneg _) (by positivity)
        _ ≤ (2 * ((R : ℝ) / 8) / Q ^ r) * Λ := by
            have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
            refine mul_le_mul_of_nonneg_right ?_ hΛ0
            exact div_le_div₀ (by positivity) (by linarith) (by positivity) hqge
        _ = (R : ℝ) * Λ / (4 * Q ^ r) := by ring
        _ ≤ (L : ℝ) ^ (-η) := by
            rw [div_le_iff₀ (by positivity)]
            linarith
  have hcount := hwc (costlh a ε N (r - 1)) (costlh a ε N r) R hlo1 hlt hR16 L
    (le_of_max_le_left hL) A₀ V hV (bvec a (costlh a ε N r)) hcond
  refine hcount.trans ?_
  have hrat : (q a (costlh a ε N r) : ℝ) / q a (costlh a ε N (r - 1)) ≤ ((A : ℝ) + 1) * Q := by
    rw [div_le_iff₀ hqlo]; exact hratio
  have hCA : 0 ≤ costsCA A := by unfold costsCA; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hCA) (by positivity)

end GelfondSarnak.PisotNumeration.COst
