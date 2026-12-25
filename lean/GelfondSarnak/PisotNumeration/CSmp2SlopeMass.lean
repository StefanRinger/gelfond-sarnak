import GelfondSarnak.PisotNumeration.CSmp2Data

/-!
# The mass of the failing slope tests

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests":
"Each slope test is `u ∑_i a_iR_i^*(y)` for a nonzero integral array … Equation
`c:reserved-row-law` gives means `O(N^{−20K_0})` and discrepancy … The forbidden arcs have
length `2Q^{−10dF_1}` and there are `O(Q^{2dF_1})` tests. Their union has mass `O(Q^{−1})`."

`csmp2_slope_mass`: for a finite family `𝒯` of nonzero reserved arrays whose multiples through
`H` stay within `N^B`, and points `y ∈ J_g` satisfying `c:row-independence`,
`∑_{y ∈ J_g} 𝔼_u 𝒲(y,u) 1[∃ t ∈ 𝒯, ‖u θ_t(y)‖ < γ] ≤ |J_g| |𝒯| · 4(2γ + 2N^{−20K} + 1/(γH))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer

theorem csmp2_cupRealMean_mono {U : ℕ} {f f' : ℤ → ℝ} (h : ∀ n, f n ≤ f' n) :
    cupRealMean U f ≤ cupRealMean U f' := by
  unfold cupRealMean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h n) (by positivity)

theorem csmp2_cupRealMean_sum {τ : Type*} (U : ℕ) (T : Finset τ) (f : τ → ℤ → ℝ) :
    cupRealMean U (fun n => ∑ t ∈ T, f t n) = ∑ t ∈ T, cupRealMean U (f t) := by
  unfold cupRealMean
  rw [Finset.sum_comm, Finset.mul_sum]

open Classical in
/-- Paper: c:arithmetic-sampling (the slope tests): the weighted mass of the union of the
forbidden arcs. -/
theorem csmp2_slope_mass (r A B K s : ℕ) (hA : 20 ≤ A) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin r → ℝ)
      (mm : Fin g → ℤ) (Jg : Finset ℤ), (∀ y ∈ Jg, CSampRowIndep g r s lset α mm N K y) →
      ∀ U : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → ∀ {τ : Type} (T : Finset τ)
      (arr : τ → CSampResv g r s lset → ℤ), (∀ t ∈ T, arr t ≠ 0) →
      ∀ Hn : ℕ, 1 ≤ Hn → (∀ t ∈ T, ∀ h : ℤ, |h| ≤ Hn → ∀ R, |((h * arr t R : ℤ) : ℝ)| ≤
        N ^ (B : ℝ)) →
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
        ∑ y ∈ Jg, cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm (y : ℝ) u *
          (if ∃ t ∈ T, circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < γ then 1 else 0)) ≤
          Jg.card * (T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn)))) := by
  obtain ⟨N₁, hsm⟩ := csmp2_weighted_small r A B K s hA hs hK
  refine ⟨max N₁ 1, fun N hN g hg lset α mm Jg hind U hU τ T arr harr Hn hH hbd γ hγ hγ4 => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  have hw0 : ∀ u, 0 ≤ csampRowWeight g r s lset 1 N A α mm (y : ℝ) u := fun u =>
    csampWeight_nonneg (by norm_num) (by linarith) _ _ _ _
  calc cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm (y : ℝ) u *
        (if ∃ t ∈ T, circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < γ then 1 else 0))
      ≤ cupRealMean U (fun u => ∑ t ∈ T, csampRowWeight g r s lset 1 N A α mm (y : ℝ) u *
          (if circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < (2 * γ) / 2 then 1 else 0)) := by
        refine csmp2_cupRealMean_mono fun u => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 u)
        split_ifs with hex
        · obtain ⟨t, ht, hlt⟩ := hex
          rw [← Finset.add_sum_erase _ _ ht]
          have : (2 * γ) / 2 = γ := by ring
          rw [this, if_pos hlt]
          have := Finset.sum_nonneg (s := T.erase t) (f := fun t =>
            (if circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < γ then (1 : ℝ) else 0))
            (fun t _ => by split_ifs <;> norm_num)
          linarith
        · exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
    _ = ∑ t ∈ T, cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm (y : ℝ) u *
          (if circleNorm (u * csmp2ResVal α mm (arr t) (y : ℝ)) < (2 * γ) / 2 then 1 else 0)) :=
        csmp2_cupRealMean_sum U T _
    _ ≤ ∑ _t ∈ T, 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 2 / (2 * γ * Hn)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        exact hsm N (le_trans (le_max_left _ _) hN) g hg lset α mm (y : ℝ) (hind y hy) U hU
          (arr t) (harr t ht) Hn hH (hbd t ht) (2 * γ) (by positivity) (by linarith)
    _ = T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 2
        field_simp

end GelfondSarnak.PisotNumeration
