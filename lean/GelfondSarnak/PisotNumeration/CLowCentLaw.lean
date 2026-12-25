import GelfondSarnak.PisotNumeration.CLowOrdLaw

/-!
# The central direction law

Paper, c:pisot-lower-elimination (proof): "For the central factor use instead coordinate
widths `Q^{-B_1}`. Its Fourier mass is `O(Q^{(d−1)B_1})` and its tail beyond `Q^{F_1}` is
`O(Q^{-20})`. … `‖(p − p') w_c v_i‖ ≤ Q^{-B_1}` for a central factor. … For the central word,
use `w_{b_0} = N_β^{b_0} A^{-b_0} B w_c`."

The central weight uses the coordinate rows `e_m` of `ℤ^{d−1}` at the central velocity
`ω = n_c v_i`, `n_c = N_β^{M_0 − b_0}` (`clowCentRow`).

* `clow_csampWv_eq`: `w_b v = G (n_c v)` with the integral matrix `G = calgW c b b`;
* `clow_dotR_smul_cupRow`: `k · (n_c v) = (n_c k) · v` (test (a) is a resonance bound for `ω`);
* `clow_cent_pair_loc`: on the central box the pair displacement has a representative of size
  `≤ 2c₀`;
* `clow_cent_freq_bound`: the frequencies of the central weight have coefficients `≤ rD`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The coordinate rows of `ℤ^{d−1}`. -/
def clowCentRow (n : ℕ) (m : Fin n) : Fin n → ℤ := Pi.single m 1

theorem clow_dotR_centRow {n : ℕ} (m : Fin n) (ω : Fin n → ℝ) : dotR (clowCentRow n m) ω = ω m := by
  unfold dotR clowCentRow
  simp [Pi.single_apply]

theorem clow_csampWv_eq (c : Fld β) {M₀ b : ℕ} (v : Fin (dimP β - 1) → ℝ) :
    csampWv β c M₀ b v = ((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ
      (((calgNβ β : ℤ) ^ (M₀ - b) : ℤ) : ℝ) • v := by
  unfold csampWv calgW
  rw [Nat.sub_self, pow_zero, one_smul, Matrix.mulVec_smul]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem clow_dotR_smul_cupRow {n : ℕ} (nc : ℤ) (k : Fin n → ℤ) (v : Fin n → ℝ) :
    dotR k ((nc : ℝ) • v) = cupRow (nc • k) v := by
  unfold dotR cupRow
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Paper, c:pisot-lower-elimination (proof): on the central box the pair displacement has a
representative of size at most `2c₀`. -/
theorem clow_cent_pair_loc {n M : ℕ} (ω : Fin n → ℝ) (x : Fin M × Fin M) {c₀ : ℝ}
    (h1 : ∀ m, dZ ((drawStep x.1 : ℝ) * dotR (clowCentRow n m) ω) ≤ c₀)
    (h2 : ∀ m, dZ ((drawStep x.2 : ℝ) * dotR (clowCentRow n m) ω) ≤ c₀) :
    ∃ kz : Fin n → ℤ, ∀ m, |((drawDifference x : ℤ) : ℝ) * ω m - kz m| ≤ 2 * c₀ := by
  refine ⟨fun m => round (((drawDifference x : ℤ) : ℝ) * ω m), fun m => ?_⟩
  have e1 := h1 m
  have e2 := h2 m
  rw [clow_dotR_centRow] at e1 e2
  have := clow_dZ_sub_le ((drawStep x.1 : ℝ) * ω m) ((drawStep x.2 : ℝ) * ω m)
  have hd : ((drawDifference x : ℤ) : ℝ) * ω m =
      (drawStep x.1 : ℝ) * ω m - (drawStep x.2 : ℝ) * ω m := by
    unfold drawDifference; push_cast; ring
  show dZ _ ≤ _
  rw [hd]
  linarith

/-- The coefficients of the central frequencies are at most `rD`. -/
theorem clow_cent_freq_bound {n D r : ℕ} (a : Fin n × Fin r → Fin D) (i : Fin n) :
    |(clowFreq (clowCentRow n) a i : ℝ)| ≤ r * D := by
  unfold clowFreq
  rw [Finset.sum_apply]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : Fin n × Fin r, |(((((a q : ℕ) : ℤ) • clowCentRow n q.1) i : ℤ) : ℝ)|
      ≤ ∑ q : Fin n × Fin r, if q.1 = i then (D : ℝ) else 0 := by
        refine Finset.sum_le_sum fun q _ => ?_
        simp only [clowCentRow, Pi.smul_apply, smul_eq_mul]
        by_cases h : q.1 = i
        · subst h
          simp only [Pi.single_eq_same, if_true, mul_one, Int.cast_natCast]
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (a q).2.le
        · rw [Pi.single_eq_of_ne' h, if_neg h]; simp
    _ = r * D := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [Finset.sum_ite_eq']

end GelfondSarnak.PisotNumeration
