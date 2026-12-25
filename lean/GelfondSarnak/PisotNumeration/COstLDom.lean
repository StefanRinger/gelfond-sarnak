import GelfondSarnak.PisotNumeration.COstLHaar

/-!
# Ostrowski local estimate: domination of the increment laws by Haar measure

Paper, c:ostrowski-local (proof): "Independently perturb each increment by a uniform point of
`[0,Δ)`. The Haar base bounds the new boundary error by the same `O(QΔ)`. The increment laws
now have densities `O(σ^{-2})`. Taking absolute values after integration over the base gives
c:ostrowski-lower-bound with cube dimension `J + 1`."

We use a grid of mesh `1/n ∈ [Δ, 2Δ]` on `𝕋^J` instead of the perturbation: if `Ψ ≥ 0` is
`1`-periodic and varies by at most `L` inside a grid cube, and every increment `(p − p') w_j`
has probability at most `B` on every arc of length `1/n`, then
`𝔼 Ψ((p_j − p'_j) w_j)_j ≤ (B n)^J ∫_{[0,1)^J} Ψ + L` (`costl_dom`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

lemma costl_cube_volume_real {J n : ℕ} (hn : 0 < n) (k : Fin J → Fin n) :
    (volume : Measure (Fin J → ℝ)).real (costlCube n k) = (1 / (n : ℝ)) ^ J := by
  rw [Measure.real, costl_cube_volume hn k, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (by positivity), Fintype.card_fin]

open Classical in
/-- Paper, c:ostrowski-local (proof): the increment laws are dominated by Haar measure on a
grid of mesh `1/n`. -/
lemma costl_dom {J P : ℕ} (p : Fin J → FiniteLaw (Fin P)) (w : Fin J → ℝ) {n : ℕ} (hn : 0 < n)
    {B L : ℝ} (hB : 0 ≤ B)
    (harc : ∀ (j : Fin J) (b : ℝ), ((p j).prod (p j)).real (fun pp =>
      if Int.fract (((drawDifference pp : ℤ) : ℝ) * w j - b) < 1 / (n : ℝ) then 1 else 0) ≤ B)
    (Ψ : (Fin J → ℝ) → ℝ) (hΨm : Measurable Ψ) (hΨ0 : ∀ z, 0 ≤ Ψ z) (hΨ1 : ∀ z, Ψ z ≤ 1)
    (hΨper : ∀ z, Ψ (fun l => Int.fract (z l)) = Ψ z)
    (hΨlip : ∀ z z' : Fin J → ℝ, (∀ l, |z l - z' l| < 1 / (n : ℝ)) → Ψ z' ≤ Ψ z + L) :
    (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => Ψ (fun j => ((drawDifference (v j) : ℤ) : ℝ) * w j)) ≤
      (B * n) ^ J * (∫ z in costlUnit, Ψ z) + L := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c : (Fin J → Fin n) → ℝ := fun k => (n : ℝ) ^ J * ∫ y in costlCube n k, Ψ y with hc
  have hint : ∀ k : Fin J → Fin n, IntegrableOn Ψ (costlCube n k) :=
    fun k => Measure.integrableOn_of_bounded (M := 1)
      (by rw [costl_cube_volume hn k]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      hΨm.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (hΨ0 z)]; exact hΨ1 z)
  have hc0 : ∀ k, 0 ≤ c k := fun k =>
    mul_nonneg (by positivity) (setIntegral_nonneg (costl_cube_measurable n k) fun z _ => hΨ0 z)
  -- the pointwise bound
  have hpt : ∀ z : Fin J → ℝ, Ψ z ≤ ∑ k : Fin J → Fin n,
      (if (fun l => Int.fract (z l)) ∈ costlCube n k then c k else 0) + L := by
    intro z
    set zf : Fin J → ℝ := fun l => Int.fract (z l)
    obtain ⟨k, hk⟩ := costl_mem_cube hn (costl_fract_mem_unit z)
    have hle : Ψ zf - L ≤ c k := by
      have h1 : ∫ y in costlCube n k, (Ψ zf - L) ≤ ∫ y in costlCube n k, Ψ y :=
        setIntegral_mono_on (integrableOn_const (C := Ψ zf - L) (by
          rw [costl_cube_volume hn k]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (hint k)
          (costl_cube_measurable n k) fun y hy => by
            have := hΨlip y zf fun l => costl_cube_close hy hk l
            linarith
      rw [setIntegral_const, costl_cube_volume_real hn, smul_eq_mul] at h1
      have hnJ : (n : ℝ) ^ J * (1 / (n : ℝ)) ^ J = 1 := by
        rw [← mul_pow]; field_simp; simp
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ J)
      rw [← mul_assoc, hnJ, one_mul] at this
      exact this
    have hsum : c k ≤ ∑ k' : Fin J → Fin n,
        (if (fun l => Int.fract (z l)) ∈ costlCube n k' then c k' else 0) := by
      have := single_le_sum (s := univ) (f := fun k' : Fin J → Fin n =>
        if (fun l => Int.fract (z l)) ∈ costlCube n k' then c k' else 0)
        (fun k' _ => by split_ifs <;> simp [hc0 k']) (mem_univ k)
      simpa [hk] using this
    rw [← hΨper z]
    linarith
  -- the expectation of the indicator of a grid cube
  have hprob : ∀ k : Fin J → Fin n, (FiniteLaw.independent (fun j => (p j).prod (p j))).real
      (fun v => if (fun l => Int.fract (((drawDifference (v l) : ℤ) : ℝ) * w l)) ∈
        costlCube n k then 1 else 0) ≤ B ^ J := by
    intro k
    set f : Fin J → Fin P × Fin P → ℝ := fun j pp => if Int.fract
      (((drawDifference pp : ℤ) : ℝ) * w j) ∈ Set.Ico (((k j : ℕ) : ℝ) / n)
        ((((k j : ℕ) : ℝ) + 1) / n) then (1 : ℝ) else 0 with hf
    have e : (fun v : Fin J → Fin P × Fin P =>
        (if (fun l => Int.fract (((drawDifference (v l) : ℤ) : ℝ) * w l)) ∈ costlCube n k
          then (1 : ℝ) else 0)) = fun v => ∏ j, f j (v j) := by
      funext v
      unfold costlCube
      simp only [Set.mem_pi, Set.mem_univ, true_imp_iff]
      by_cases h : ∀ i, Int.fract (((drawDifference (v i) : ℤ) : ℝ) * w i) ∈
          Set.Ico (((k i : ℕ) : ℝ) / n) ((((k i : ℕ) : ℝ) + 1) / n)
      · rw [if_pos h, eq_comm]
        exact prod_eq_one fun j _ => by simp only [hf]; rw [if_pos (h j)]
      · rw [if_neg h, eq_comm]
        push Not at h
        obtain ⟨j, hj⟩ := h
        exact prod_eq_zero (mem_univ j) (by simp only [hf]; rw [if_neg hj])
    rw [e, FiniteLaw.independent_real_product]
    calc ∏ j, ((p j).prod (p j)).real (f j) ≤ ∏ _j : Fin J, B := by
          refine prod_le_prod₀ (fun j _ => FiniteLaw.real_nonneg _ fun pp => by
            simp only [hf]; split_ifs <;> norm_num) fun j _ => ?_
          refine le_trans (FiniteLaw.real_mono _ fun pp => ?_) (harc j (((k j : ℕ) : ℝ) / n))
          simp only [hf]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd (costl_fract_mem (by positivity)
              (by rw [show ((k j : ℕ) : ℝ) / n + 1 / n = (((k j : ℕ) : ℝ) + 1) / n by ring];
                  exact h1)) h2
          · norm_num
          · exact le_rfl
      _ = B ^ J := by rw [prod_const, card_univ, Fintype.card_fin]
  -- assembly
  refine (FiniteLaw.real_mono _ fun v => hpt _).trans ?_
  rw [FiniteLaw.real_add, FiniteLaw.real_const, FiniteLaw.real_sum]
  have hstep : ∀ k : Fin J → Fin n, (FiniteLaw.independent (fun j => (p j).prod (p j))).real
      (fun v => if (fun l => Int.fract (((drawDifference (v l) : ℤ) : ℝ) * w l)) ∈ costlCube n k
        then c k else 0) ≤ B ^ J * c k := by
    intro k
    have e : (fun v : Fin J → Fin P × Fin P => if (fun l => Int.fract
        (((drawDifference (v l) : ℤ) : ℝ) * w l)) ∈ costlCube n k then c k else 0) =
        fun v => (if (fun l => Int.fract (((drawDifference (v l) : ℤ) : ℝ) * w l)) ∈
          costlCube n k then 1 else 0) * c k := by
      funext v; split_ifs <;> simp
    rw [e, FiniteLaw.real_mul_const]
    exact mul_le_mul_of_nonneg_right (hprob k) (hc0 k)
  refine add_le_add ((sum_le_sum fun k _ => hstep k).trans (le_of_eq ?_)) le_rfl
  rw [← mul_sum, costl_integral_cubes hn Ψ (Measure.integrableOn_of_bounded (M := 1)
    (by
      unfold costlUnit
      rw [Real.volume_pi_Ico]
      exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    hΨm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hΨ0 z)]; exact hΨ1 z)), mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [hc, mul_pow]
  ring

end GelfondSarnak.PisotNumeration.COst
