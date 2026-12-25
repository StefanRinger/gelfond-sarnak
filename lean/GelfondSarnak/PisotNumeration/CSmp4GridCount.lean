import GelfondSarnak.PisotNumeration.CSmp4Grid
import GelfondSarnak.PisotNumeration.CSmp4Fejer
import GelfondSarnak.PisotNumeration.CSmp4Weyl

/-!
# Few sample points fall into bad grid cells

Paper, proof of Proposition `c:arithmetic-sampling`: "Before translating, the coordinate
`p_{b'}(R_{1j}(y)/c)` has box discrepancy `O(X^{−2χ})` … For a row `0 < |k| ≤ X^{6χ}` its
leading coefficient is `a = A_0 m'^s (−β^{−b'} ξ(k)/c)` … Fejér approximation through `X^{6χ}`
proves the discrepancy claim … The union of bad grid boxes therefore has sample proportion
`O(Q^{−δ_3} + Q^{10d} X^{−2χ})`."

`csmp4_grid_count`: for a real polynomial `V` of degree `≤ s` such that every phase
`k · p_B(V(y)/c) = V(y) · (−β^{−B} ξ(k)/c)`, `0 < |k| ≤ K`, has an intermediate leading
coefficient, the number of `y ∈ [A₀, A₀ + L)` whose coordinate `p_B(V(y)/c)` falls into a
set `B` of grid cells of denominator `R ≥ 8(K+1)` is at most
`(4/(K+1))^d #B (L + (K+1)^d L^{1−κ})` (Fejér majorant plus the intermediate Weyl bound).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csmp4_ePhase_eq_e (x : ℝ) : ePhase x = e x := by
  rw [← eR_eq_e]; rfl

theorem csmp4_dotR_physPoint (k : Fin (dimP β) → ℤ) (t : ℝ) :
    dotR k (physPoint β t) = t * xiF β k := by
  unfold dotR physPoint xiF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

open Classical in
/-- Paper: c:arithmetic-sampling (the discrepancy of the upper coordinates). -/
theorem csmp4_grid_count {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ (R K : ℕ), 0 < R → 8 * (K + 1) ≤ R →
      ∀ (Bset : Finset (Fin (dimP β) → Fin R)) (L : ℕ), L₀ ≤ L →
      ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ s → ∀ (c : ℝ) (B : ℕ),
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ m, |k m| ≤ K) →
        (L : ℝ) ^ (η - s) ≤ |(-(1 / c) / β ^ B) * xiF β k * V.coeff s| ∧
        |(-(1 / c) / β ^ B) * xiF β k * V.coeff s| ≤ (L : ℝ) ^ (-η)) →
      (((range L).filter (fun n : ℕ => ∃ g ∈ Bset,
          ctorProj (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈
            ctorCell R g)).card : ℝ) ≤
        (4 / ((K : ℝ) + 1)) ^ dimP β * Bset.card *
          (L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by
  classical
  obtain ⟨κ, L₀, hκ, hW⟩ := csmp4_weyl_mid hs hη hη1
  refine ⟨κ, max L₀ 1, hκ, fun R K hR hK Bset L hL A₀ V hV c B hlead => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hfej := csmp4_fejer_count hR hK Bset L
    (fun n : ℕ => physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B)))
    (E := (L : ℝ) ^ (1 - κ)) (Real.rpow_nonneg hL0.le _) ?_
  · convert hfej using 3
  intro k hk hkK
  set γ : ℝ := (-(1 / c) / β ^ B) * xiF β k with hγ
  set φ : ℝ[X] := C γ * V with hφ
  have hφdeg : φ.natDegree ≤ s := (natDegree_C_mul_le γ V).trans hV
  have hφc : φ.coeff s = γ * V.coeff s := by rw [hφ, coeff_C_mul]
  obtain ⟨hlo, hhi⟩ := hlead k hk hkK
  have hlo' : (L : ℝ) ^ (η - s) ≤ |φ.coeff s| := by rw [hφc]; exact hlo
  have hhi' : |φ.coeff s| ≤ (L : ℝ) ^ (-η) := by rw [hφc]; exact hhi
  have hmean := hW L (le_trans (le_max_left _ _) hL) A₀ φ hφdeg hlo' hhi'
  have hsum : ∑ n ∈ range L, ePhase (dotR k
      (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B)))) =
      (L : ℂ) * intervalMean A₀ L (fun y => e (φ.eval (y : ℝ))) := by
    unfold intervalMean intervalSum
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL0.ne'), one_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [csmp4_ePhase_eq_e, csmp4_dotR_physPoint]
    show _ = e (eval _ (C γ * V))
    rw [eval_mul, eval_C, hγ]
    congr 1
    ring
  rw [hsum, norm_mul, Complex.norm_natCast]
  calc (L : ℝ) * ‖intervalMean A₀ L (fun y => e (φ.eval (y : ℝ)))‖ ≤ L * (L : ℝ) ^ (-κ) :=
        mul_le_mul_of_nonneg_left hmean hL0.le
    _ = (L : ℝ) ^ (1 - κ) := by
        rw [Real.rpow_sub hL0, Real.rpow_one, Real.rpow_neg hL0.le]; field_simp

end GelfondSarnak.PisotNumeration
