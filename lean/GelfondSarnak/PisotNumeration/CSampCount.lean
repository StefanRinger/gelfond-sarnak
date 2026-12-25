import GelfondSarnak.PisotNumeration.CSampTransAux

/-!
# Counting small values by one tent

For the proof of `c:row-independence` ("… means `O(N^{−4K_0^3})` and discrepancy
`O(N^{−K_0^3/2})`"): if the character means `|𝔼_{n∈[A₀,A₀+L)} e(k P(n))|` are at most `C` for
`0 < |k| ≤ H`, then the number of `n` with `‖P(A₀+n)‖ < ρ/2` is at most
`2L(ρ + C + 2/(ρH))` (one normalized tent of radius `ρ`, expanded through `H`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer

/-- Paper: c:row-independence (discrepancy step). Counting small values of `P` on an
interval through one tent. -/
theorem csamp_count_small {L : ℕ} (hL : 0 < L) (A₀ : ℤ) (P : ℤ → ℝ) {ρt C : ℝ}
    (hρ : 0 < ρt) (hρ2 : ρt ≤ 1 / 2) (Hn : ℕ) (hH : 1 ≤ Hn) (hC : 0 ≤ C)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn →
      ‖intervalMean A₀ L (fun n => e ((k : ℝ) * P n))‖ ≤ C) :
    (((Finset.range L).filter (fun n : ℕ => circleNorm (P (A₀ + n)) < ρt / 2)).card : ℝ) ≤
      2 * L * (ρt + C + 2 / (ρt * Hn)) := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  set p := FiniteLaw.uniform (Fin L)
  let coord : Fin L → Unit → UnitAddCircle := fun u _ => ((P (A₀ + u.val) : ℝ) : UnitAddCircle)
  have hmode' : ∀ k ∈ frequencyBox Unit Hn, k ≠ 0 →
      ‖p.complex (fun u => productCirclePhase k (coord u))‖ ≤ C := by
    intro k hk hk0
    have hk0' : k () ≠ 0 := fun h => hk0 (funext fun i => by cases i; exact h)
    have hkb : |k ()| ≤ (Hn : ℤ) := (mem_frequencyBox Hn k).mp hk ()
    have hphase : ∀ u : Fin L, productCirclePhase k (coord u) = e ((k () : ℝ) * P (A₀ + u.val)) := by
      intro u
      have := productCirclePhase_real k (fun _ => P (A₀ + u.val))
      simpa [Fintype.sum_unique] using this
    simp_rw [hphase]
    rw [← intervalMean_eq_uniform A₀ hL (fun n => e ((k () : ℝ) * P n))]
    exact hmode (k ()) hk0' hkb
  have hmean := productTent_mean_one p (fun _ : Unit => ρt) (fun _ => hρ) (fun _ => hρ2) Hn hH
    coord hC hmode'
  simp only [inverseRadiusProduct, Finset.univ_unique, Finset.prod_singleton,
    Finset.sum_singleton] at hmean
  -- the mean of the tent
  have hreal : p.real (fun u => productTentWeight (fun _ : Unit => ρt) (coord u)) =
      (L : ℝ)⁻¹ * ∑ n ∈ Finset.range L, Fourier.circleTent ρt (P (A₀ + n)) / ρt := by
    rw [FiniteLaw.uniform_real, Fintype.card_fin]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun n => Fourier.circleTent ρt (P (A₀ + n)) / ρt) L]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [productTentWeight, normalizedTent, coord]
  rw [hreal] at hmean
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum : ∑ n ∈ Finset.range L, Fourier.circleTent ρt (P (A₀ + n)) ≤
      L * (ρt + C + 2 / (ρt * Hn)) := by
    have h1 := (abs_le.mp hmean).2
    have h2 : (L : ℝ)⁻¹ * ∑ n ∈ Finset.range L, Fourier.circleTent ρt (P (A₀ + n)) / ρt ≤
        1 + (ρt⁻¹ * C + ρt⁻¹ * (2 / (ρt * Hn))) := by linarith
    rw [← Finset.sum_div, inv_mul_le_iff₀ hLpos, div_le_iff₀ hρ] at h2
    calc ∑ n ∈ Finset.range L, Fourier.circleTent ρt (P (A₀ + n))
        ≤ L * (1 + (ρt⁻¹ * C + ρt⁻¹ * (2 / (ρt * Hn)))) * ρt := h2
      _ = L * (ρt + C + 2 / (ρt * Hn)) := by field_simp; ring
  -- each small value contributes at least one half
  have hhalf : ((Finset.range L).filter (fun n : ℕ => circleNorm (P (A₀ + n)) < ρt / 2)).card * (1 / 2 : ℝ) ≤
      ∑ n ∈ Finset.range L, Fourier.circleTent ρt (P (A₀ + n)) := by
    calc (((Finset.range L).filter (fun n : ℕ => circleNorm (P (A₀ + n)) < ρt / 2)).card : ℝ) * (1 / 2)
        = ∑ _n ∈ (Finset.range L).filter (fun n : ℕ => circleNorm (P (A₀ + n)) < ρt / 2),
            (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.range L).filter (fun n : ℕ => circleNorm (P (A₀ + n)) < ρt / 2),
            Fourier.circleTent ρt (P (A₀ + n)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hsmall := (Finset.mem_filter.mp hn).2
          unfold Fourier.circleTent
          refine le_trans ?_ (le_max_right _ _)
          have : ‖((P (A₀ + n) : ℝ) : UnitAddCircle)‖ / ρt ≤ 1 / 2 := by
            rw [div_le_iff₀ hρ]
            have : ‖((P (A₀ + n) : ℝ) : UnitAddCircle)‖ = circleNorm (P (A₀ + n)) := rfl
            linarith
          linarith
      _ ≤ ∑ n ∈ Finset.range L, Fourier.circleTent ρt (P (A₀ + n)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n _ _ => Fourier.circleTent_nonneg _ _
  linarith

end GelfondSarnak.PisotNumeration
