import GelfondSarnak.PisotNumeration.CLowDir
import GelfondSarnak.PisotNumeration.CTorWindowAux

/-!
# Localization along the dynamical ladder

Paper, c:pisot-lower-elimination (proof): "After normalization, independent `p, p'` satisfy
`(p − p') w_{h+u_0} v_i = (x, y) (mod 𝓛)`, `|x| ≤ Q^{-5/4}`, `|y| ≪ Q^{-η_*}`."

Our direction weights test the rows `e_m A^j` (`j ≤ J`, `m < d`) of the level point. If a real
vector `y` has `‖(A^j y)_m‖ ≤ c₁` for all `j ≤ J`, `m`, with `c₁` small, then its rounding
`z = y − round(y)` stays in the `c₁`-box along the whole ladder (`clow_ladder`): the integer
part cannot jump because one step of `A` moves the box by less than `1/2`. Consequently
`|phys z| ≤ c₁ (∑_m β^m) β^{-J}` (`clow_ladder_phys`).

* `clowRowA j m = e_m A^j`, `clow_dotR_rowA`: `(e_m A^j)·α = (A^j α)_m`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The ladder row `e_m A^j`. -/
def clowRowA (j : ℕ) (m : Fin (dimP β)) : Fin (dimP β) → ℤ :=
  (Pi.single m 1 : Fin (dimP β) → ℤ) ᵥ* (calgA β ^ j)

theorem clow_dotR_rowA (j : ℕ) (m : Fin (dimP β)) (α : Fin (dimP β) → ℝ) :
    dotR (clowRowA j m) α = (Amul^[j] α) m := by
  rw [ctorTor_Amul_iter_mat]
  unfold clowRowA dotR
  simp only [mulVec, dotProduct, Matrix.map_apply, vecMul, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem clow_Amul_iter_smul (j : ℕ) (b : ℝ) (y : Fin (dimP β) → ℝ) :
    Amul^[j] (b • y) = b • Amul^[j] y := by
  rw [ctorTor_Amul_iter_mat, ctorTor_Amul_iter_mat, Matrix.mulVec_smul]

theorem clow_Amul_iter_sub (j : ℕ) (y z : Fin (dimP β) → ℝ) :
    Amul^[j] (y - z) = Amul^[j] y - Amul^[j] z := by
  rw [ctorTor_Amul_iter_mat, ctorTor_Amul_iter_mat, ctorTor_Amul_iter_mat, Matrix.mulVec_sub]

theorem clow_Amul_iter_int (j : ℕ) (c : Fin (dimP β) → ℤ) :
    ∃ c' : Fin (dimP β) → ℤ, Amul^[j] (fun k => (c k : ℝ)) = fun k => (c' k : ℝ) := by
  induction j generalizing c with
  | zero => exact ⟨c, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply, Amul_intCast]
    exact ih _

theorem clow_dZ_eq_abs {x : ℝ} (h : |x| < 1 / 2) : dZ x = |x| := by
  unfold dZ
  have hr : round x = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    have := abs_lt.1 h
    constructor <;> push_cast <;> linarith
  rw [hr]; simp

/-- Paper, c:pisot-lower-elimination (proof): the localization along the ladder. -/
theorem clow_ladder (hP : IsPisot β) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (c₁ : ℝ), 0 ≤ c₁ → C₁ * c₁ < 1 / 2 → c₁ < 1 / 2 →
      ∀ (J : ℕ) (y : Fin (dimP β) → ℝ), (∀ j ≤ J, ∀ m, dZ ((Amul^[j] y) m) ≤ c₁) →
        ∃ n : Fin (dimP β) → ℤ, ∀ j ≤ J, ∀ m,
          |(Amul^[j] (y - fun k => (n k : ℝ))) m| ≤ c₁ := by
  obtain ⟨C, hC, hCb⟩ := ctorTor_Amul_iter_bound hP
  have hd : 0 < dimP β := calg_dimP_pos
  have hβ0 : 0 < β := by linarith [hP.2.1]
  refine ⟨dimP β * (C * β ^ 1), by positivity, fun c₁ hc₁ hC₁ hc₁2 J y hy => ?_⟩
  refine ⟨fun k => round (y k), fun j => ?_⟩
  induction j with
  | zero =>
    intro _ m
    simp only [Function.iterate_zero, id, Pi.sub_apply]
    have := hy 0 (Nat.zero_le _) m
    simpa [dZ] using this
  | succ j ih =>
    intro hj m
    have hprev := ih (by omega)
    set z := y - fun k => ((round (y k) : ℤ) : ℝ)
    -- one step of `A` from the box stays below `1/2`
    have hstep : |(Amul^[1] (Amul^[j] z)) m| ≤ dimP β * (C * β ^ 1) * c₁ :=
      hCb 1 _ c₁ hprev m
    have hlt : |(Amul^[j + 1] z) m| < 1 / 2 := by
      rw [Function.iterate_succ_apply', ← Function.iterate_one Amul]
      exact lt_of_le_of_lt hstep hC₁
    -- the integer part of `A^{j+1} y` is that of `A^{j+1} round(y)`
    obtain ⟨c', hc'⟩ := clow_Amul_iter_int (j + 1) (fun k => round (y k))
    have hsplit : (Amul^[j + 1] z) m = (Amul^[j + 1] y) m - (c' m : ℝ) := by
      rw [clow_Amul_iter_sub, hc']; rfl
    have hdZ : dZ ((Amul^[j + 1] z) m) = dZ ((Amul^[j + 1] y) m) := by
      rw [hsplit, sub_eq_add_neg, ← Int.cast_neg, dZ_add_int]
    rw [← clow_dZ_eq_abs hlt, hdZ]
    exact hy (j + 1) hj m

/-- The physical coordinate along the ladder: `|phys z| ≤ c₁ (∑_m β^m) β^{-J}`. -/
theorem clow_ladder_phys (hβ : 1 < β) {J : ℕ} {z : Fin (dimP β) → ℝ} {c₁ : ℝ}
    (hz : ∀ m, |(Amul^[J] z) m| ≤ c₁) :
    |phys β z| ≤ c₁ * (∑ k : Fin (dimP β), β ^ (k : ℕ)) / β ^ J := by
  have hβ0 : 0 < β := by linarith
  have h1 := abs_phys_le hβ0 hz
  rw [ctorTor_phys_Amul_iter, abs_mul, abs_of_pos (pow_pos hβ0 _)] at h1
  rw [le_div_iff₀ (pow_pos hβ0 _), mul_comm]
  exact h1

end GelfondSarnak.PisotNumeration
