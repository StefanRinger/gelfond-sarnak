import GelfondSarnak.Subspace.Vanishing
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lemma `c:small-coefficients` from the fixed-form Subspace Theorem

Paper, proof of Lemma `c:small-coefficients`, last paragraph: "With coordinate forms alone in
`r` coordinates, the proximity is `r h([x]) + o(H)`. At the selected archimedean place replace a
coordinate of largest modulus by the sum. Failure of the proposed lower bound adds at least
`δH/[K:ℚ]`. The sum cannot vanish infinitely often, by the preceding paragraph. A sufficiently
small fixed slack in the Subspace Theorem again produces a forbidden fixed relation."

With the non-normalised heights used here (as in Grieve–Wang) the failure adds at least `δH`.
The thresholds are ineffective (proof by contradiction along a sequence `η_m = 1/(m+1)`,
`H₀ = m + 1`).

Main result: `smallCoefficients_of : FixedFormSubspaceTheorem → SmallCoefficientsStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Subspace

open NumberField Real Height Filter SmallData

/-- The selected archimedean place contributes more than `δH` when the lower bound fails. -/
theorem log_ratio_gt_of_fail {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {n : ℕ}
    (x : Fin (n + 1) → K) {s : K} (hs : s ≠ 0) {δH : ℝ} (hδH : 0 ≤ δH)
    (hfail : ‖σ s‖ < rexp (-δH) * ⨆ i, ‖σ (x i)‖) :
    δH < log (placeNorm (.inl (InfinitePlace.mk σ)) x /
      placeAbs (.inl (InfinitePlace.mk σ)) s) := by
  set w := InfinitePlace.mk σ
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖σ (x i)‖)
  set M := ⨆ i, ‖σ (x i)‖
  have hσs : 0 < ‖σ s‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hs)
  have hM : rexp δH < M / ‖σ s‖ := by
    rw [lt_div_iff₀ hσs]
    have h := mul_lt_mul_of_pos_left hfail (exp_pos δH)
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h
    linarith [mul_comm (rexp δH) ‖σ s‖]
  have hM1 : 1 ≤ M / ‖σ s‖ := (one_le_exp hδH).trans hM.le
  have hMpos : 0 < M := by
    have := (le_div_iff₀ hσs).1 hM1
    linarith
  have hnum : M ^ w.mult ≤ placeNorm (.inl w) x := by
    have := le_placeNorm (.inl w) x i₀
    simpa [placeAbs, w, InfinitePlace.apply, hi₀] using this
  have hden : placeAbs (.inl w) s = ‖σ s‖ ^ w.mult := by
    simp [placeAbs, w, InfinitePlace.apply]
  have hdenpos : 0 < placeAbs (.inl w) s := by rw [hden]; positivity
  rw [lt_log_iff_exp_lt (div_pos (lt_of_lt_of_le (pow_pos hMpos _) hnum) hdenpos)]
  calc rexp δH < M / ‖σ s‖ := hM
    _ ≤ (M / ‖σ s‖) ^ w.mult := le_self_pow₀ hM1 InfinitePlace.mult_ne_zero
    _ = M ^ w.mult / placeAbs (.inl w) s := by rw [hden, div_pow]
    _ ≤ placeNorm (.inl w) x / placeAbs (.inl w) s := by gcongr

open Classical in
/-- Paper, Lemma `c:small-coefficients` (first assertion), derived from the fixed-form
Subspace Theorem (Grieve–Wang, Theorem 2.1). -/
theorem smallCoefficients_of (hSub : FixedFormSubspaceTheorem) : SmallCoefficientsStatement := by
  intro K _ _ S σ r hr c₀ C₀ δ hc₀ hC₀ hδ
  rcases Nat.lt_or_ge r 2 with hr1 | hr2
  · -- `r = 1`: the assertion is immediate.
    obtain rfl : r = 1 := by omega
    refine ⟨1, one_pos, 0, fun H hH u a _ _ _ _ _ => ?_⟩
    simp only [Fin.sum_univ_one, ciSup_unique]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (by nlinarith))
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  by_contra hcon
  push Not at hcon
  choose H hH u a hu hC hrat ha hsmall hfail using
    fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (by positivity) ((m : ℝ) + 1)
  have hHpos : ∀ m, 0 < H m := fun m => lt_of_lt_of_le (by positivity) (hH m)
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr hr2
  have hu0 : ∀ m i, u m i ≠ 0 := by
    intro m i hi
    obtain ⟨j, hj⟩ := exists_ne i
    have := hrat m i j hj.symm
    rw [hi, zero_div, logHeight₁_zero] at this
    nlinarith [hHpos m]
  let D : SmallData S (n + 1) c₀ :=
    { H := H, u := u, a := a
      tendsto_H := tendsto_atTop_mono (fun m => (by linarith [hH m] : (m : ℝ) ≤ H m))
        tendsto_natCast_atTop_atTop
      sUnit := hu
      u_ne := hu0
      a_ne := ha
      ratio := hrat
      small := fun ε hε => by
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds hε)] with m hm i
        exact (hsmall m i).trans (mul_le_mul_of_nonneg_right hm.le (hHpos m).le) }
  have hs : ∀ᶠ m in atTop, ∑ i, D.x m i ≠ 0 := by
    have := eventually_sum_ne_zero hSub hc₀ (n + 1) Finset.univ (by simp) Finset.univ_nonempty D
    simpa using this
  -- the slack and the smallness threshold
  set ε := δ / (4 * ((n + 1) * C₀ + 1)) with hεdef
  have hε : 0 < ε := by positivity
  set η' := δ / (4 * (n + 2 + ε)) with hη'def
  have hη' : 0 < η' := by positivity
  obtain ⟨b, hb0, hfr⟩ := frequently_relation hSub (sPlaces S) hn D.x D.x_ne hs hε (by
    filter_upwards [hs, D.small_A hη'] with m hsm hA
    set x := D.x m
    set v₀ : Place K := .inl (InfinitePlace.mk σ)
    have hv₀ : v₀ ∈ sPlaces S := by simp [v₀, sPlaces]
    have hxi : ∀ i, x i ≠ 0 := D.x_ne m
    set f : Place K → ℝ := fun v =>
      ((n : ℝ) + 1) * log (placeNorm v x) - ∑ i, log (placeAbs v (x i))
    set E := log (placeNorm v₀ x / placeAbs v₀ (∑ i, x i))
    have hE : δ * H m < E := log_ratio_gt_of_fail σ x hsm (by nlinarith [hHpos m]) (by
      simpa [x, SmallData.x, D] using hfail m)
    have hlow : ∑ v ∈ sPlaces S, f v + E ≤
        ∑ v ∈ sPlaces S, ⨆ J : {J : Finset (Fin (n + 2)) // GeneralPosition (csForm K n) J},
          ∑ j ∈ J.1, weil v (csForm K n j) x := by
      rw [← Finset.add_sum_erase _ _ hv₀, ← Finset.add_sum_erase _ _ hv₀]
      have h1 := prox_replace v₀ n x hxi hsm
      have h2 := Finset.sum_le_sum fun v (_ : v ∈ (sPlaces S).erase v₀) =>
        prox_coord v n x hxi
      linarith
    have hP : logHeight x - D.A m ≤ ∑ v ∈ sPlaces S, log (placeNorm v x) := by
      have h1 := logHeight_le_sum_log_placeNorm_add (S := S) (a m) (u m) (ha m) (hu m) (hu0 m)
      change logHeight x ≤ ∑ v ∈ sPlaces S, log (placeNorm v x) + D.A m at h1
      linarith
    have hQ : ∑ i, ∑ v ∈ sPlaces S, log (placeAbs v (x i)) ≤ D.A m :=
      Finset.sum_le_sum fun i _ =>
        (abs_le.1 (abs_sum_log_placeAbs_mul_le (ha m i) (hu m i) (hu0 m i))).2
    have hf : ∑ v ∈ sPlaces S, f v =
        ((n : ℝ) + 1) * ∑ v ∈ sPlaces S, log (placeNorm v x) -
          ∑ i, ∑ v ∈ sPlaces S, log (placeAbs v (x i)) := by
      simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    have hX : logHeight x ≤ D.A m + (n + 1) * (C₀ * H m) := by
      calc logHeight x ≤ ∑ i, logHeight₁ (x i) := logHeight_le_sum_logHeight₁ x
        _ ≤ ∑ i, (logHeight₁ (a m i) + C₀ * H m) := Finset.sum_le_sum fun i _ =>
            (logHeight₁_mul_le _ _).trans (add_le_add le_rfl (hC m i))
        _ = D.A m + (n + 1) * (C₀ * H m) := by
            rw [Finset.sum_add_distrib]; simp [SmallData.A, D]
    have hXnn : 0 ≤ logHeight x := logHeight_nonneg x
    have hAnn := D.A_nonneg m
    have hHm := hHpos m
    -- `ε · (n + 1) C₀ H ≤ δH/4` and `(n + 2 + ε) A ≤ δH/4`
    have k1 : ε * ((n + 1) * (C₀ * H m)) ≤ δ * H m / 4 := by
      rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ (n + 1 : ℝ) * C₀ * H m := by positivity
      nlinarith
    have k2 : (n + 2 + ε) * D.A m ≤ δ * H m / 4 := by
      calc (n + 2 + ε) * D.A m ≤ (n + 2 + ε) * (η' * H m) :=
            mul_le_mul_of_nonneg_left hA (by positivity)
        _ = δ * H m / 4 := by rw [hη'def]; field_simp
    have k3 : ε * logHeight x ≤ ε * D.A m + ε * ((n + 1) * (C₀ * H m)) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hX hε.le
    nlinarith)
  obtain ⟨D'', hne, hfr''⟩ := absorb D b hb0 (hfr.mono fun m hm => by simpa [dotProduct] using hm)
  obtain ⟨m, h1, h2⟩ := ((eventually_sum_ne_zero hSub hc₀ _ _ rfl hne D'').and_frequently
    hfr'').exists
  exact h1 h2

end GelfondSarnak.Subspace
