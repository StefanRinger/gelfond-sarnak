import GelfondSarnak.Effective.WordBoundLevel

/-!
# Effective savings: the second moment of the maximal word sums with explicit constants

Paper: e:effective (word estimates), following `wo_second_moment` (e:maximal-second): the level
`κ` and the length constant `D` are explicit, the number of windows of length at most `l` is at
most `(b+1)^l`, and `log 2 ≥ 1/2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d b : ℕ}

/-- There are at most `(b+1)^l` windows of length at most `l`. -/
theorem effWd_windows_card (b l : ℕ) : (woWindows b l).card ≤ (b + 1) ^ l := by
  have h := Finset.card_le_card_of_injOn (s := woWindows b l)
    (t := (Finset.univ : Finset (Fin l → Option (Fin b))))
    (fun L i => L[i.val]?) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro L₁ h₁ L₂ h₂ h12
      simp only [woWindows, Set.Finite.coe_toFinset] at h₁ h₂
      change L₁.length ≤ l at h₁
      change L₂.length ≤ l at h₂
      refine List.ext_getElem? fun n => ?_
      by_cases hn : n < l
      · exact congrFun h12 ⟨n, hn⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
  simpa using h

/-- Paper: e:effective. `wo_second_moment` for an explicit level `κ` with length constant `D`,
with the explicit constant `N (4 / (η log 2))² (4D)^(1+η)`. -/
theorem effWd_second_moment {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ}
    (hB0 : 0 < B) (hB : ∀ c i, i ∈ iterateSubstitution σ B c) {κ : ℕ → ℕ} {D : ℝ} (hD1 : 1 ≤ D)
    (hκ : ∀ H : ℕ, 1 ≤ H → (∀ c, H ≤ (outputWord σ π (B + κ H) c).length) ∧
      (∀ c, ((outputWord σ π (B + κ H) c).length : ℝ) ≤ D * H))
    {η : ℝ} (hη : 0 < η) (l : ℕ) (S : Set (ℕ → ℂ))
    (hS : ∀ c ∈ S, WoAdmissible (outputLanguage σ π) l c) (H : ℕ) (hH : 1 ≤ H) :
    (∫ t, woMax S H t ^ 2 ∂circleHaar) ≤
      (8 * (d ^ 2 * (woWindows b l).card ^ 2) + 128 * l ^ 2) * (4 / (η * Real.log 2)) ^ 2 *
        (4 * D) ^ (1 + η) * (H : ℝ) ^ (1 + η) := by
  have hD0 : 0 < D := by linarith
  set N : ℝ := 8 * (d ^ 2 * (woWindows b l).card ^ 2) + 128 * l ^ 2 with hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨h2, h3⟩ := hκ H hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hDH : (1 : ℝ) ≤ D * H := by nlinarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (D * H) by linarith)
    one_lt_two
  set W := outputWord σ π (B + κ H) with hW
  have hlen : ∀ c c', (W c ++ W c').length ≤ 2 ^ (n + 1) := fun c c' => by
    have : ((W c ++ W c').length : ℝ) ≤ 2 ^ (n + 1) := by
      rw [List.length_append]; push_cast
      linarith [h3 c, h3 c']
    exact_mod_cast this
  set R : FrequencyCircle → ℝ := fun t =>
    ∑ c, ∑ c', woWordMaj l (n + 1) (W c ++ W c') (fourier 1 t) with hR
  have hR0 : ∀ t, 0 ≤ R t := fun t =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => woWordMaj_nonneg _ _ _ _
  have hRc : Continuous R := continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_woWordMaj _ _ _
  have hpt : ∀ t, woMax S H t ≤ 2 * Real.sqrt (R t) + 8 * l := by
    intro t
    refine woMax_le (by positivity) fun c hc => ?_
    have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
    obtain ⟨V, hV, hVH, g, hg, hcomp⟩ := (hS c hc).2 H
    have hne : V ≠ [] := by rintro rfl; simp at hVH; omega
    obtain ⟨k, k', hk⟩ := wo_language_pair hB0 hB hV hne (N := B + κ H)
      (fun c => by rw [hVH]; exact h2 c)
    have h4 : woWordMaj l (n + 1) (W k ++ W k') (fourier 1 t) ≤ R t := by
      refine (Finset.single_le_sum (f := fun c' => woWordMaj l (n + 1) (W k ++ W c') (fourier 1 t))
        (fun _ _ => woWordMaj_nonneg _ _ _ _) (Finset.mem_univ k')).trans ?_
      exact Finset.single_le_sum
        (f := fun c => ∑ c', woWordMaj l (n + 1) (W c ++ W c') (fourier 1 t))
        (fun _ _ => Finset.sum_nonneg fun _ _ => woWordMaj_nonneg _ _ _ _) (Finset.mem_univ k)
    have h5 := woSum_infix hg hz (fun P hP => (woSum_prefix_le_maj hg hz (hlen k k') hP).trans
      (add_le_add (Real.sqrt_le_sqrt h4) le_rfl)) hk
    have h6 := norm_add_le (∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j -
      woSum g (fourier 1 t) V) (woSum g (fourier 1 t) V)
    rw [sub_add_cancel] at h6
    have h7 := hcomp _ hz
    linarith
  have hsq : ∀ t, woMax S H t ^ 2 ≤ 8 * R t + 128 * l ^ 2 := fun t => by
    have h4 := pow_le_pow_left₀ (woMax_nonneg S H t) (hpt t) 2
    have h5 := Real.sq_sqrt (hR0 t)
    nlinarith [sq_nonneg (2 * Real.sqrt (R t) - 8 * l)]
  have hcont := continuous_woMax (fun c hc => (hS c hc).1) H
  have hRint : (∫ t, R t ∂circleHaar) ≤
      d ^ 2 * ((woWindows b l).card ^ 2 * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1))) := by
    simp only [hR]
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
      wo_integrable (continuous_woWordMaj _ _ _)]
    simp_rw [integral_finsetSum _ fun c' _ => wo_integrable (continuous_woWordMaj _ _ _)]
    refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ =>
      integral_woWordMaj_le l (n + 1) _).trans (le_of_eq ?_)
    simp
    ring
  have hmain : (∫ t, woMax S H t ^ 2 ∂circleHaar) ≤
      N * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1)) := by
    have hc2 : Continuous fun t => 8 * R t + 128 * (l : ℝ) ^ 2 :=
      (continuous_const.mul hRc).add continuous_const
    refine (integral_mono (wo_integrable (hcont.pow 2)) (wo_integrable hc2) hsq).trans ?_
    have hc3 : Continuous fun t => 8 * R t := continuous_const.mul hRc
    rw [integral_add (wo_integrable hc3) (integrable_const _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    have hX : (1 : ℝ) ≤ ((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1) := by
      have a1 : (1 : ℝ) ≤ ((n : ℝ) + 1 + 1) ^ 2 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      exact one_le_mul_of_one_le_of_one_le a1 (one_le_pow₀ one_le_two)
    calc _ ≤ 8 * (d ^ 2 * ((woWindows b l).card ^ 2 * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1)))) +
          128 * l ^ 2 * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1)) := by
          have hh := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 128 * l ^ 2 by positivity)
          linarith
      _ = _ := by rw [hN]; ring
  refine hmain.trans ?_
  have hx0 : 0 < 4 * D * H := by positivity
  have h2n : (2 : ℝ) ^ (n + 1) ≤ 4 * D * H := by rw [pow_succ]; linarith
  have hnb : (n : ℝ) + 1 + 1 ≤ 4 / (η * Real.log 2) * (4 * D * H) ^ (η / 2) := by
    have h4 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (4 * D * H) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2n
    have h5 := Real.log_le_rpow_div hx0.le (half_pos hη)
    have h6 : (n : ℝ) + 1 + 1 ≤ 2 * ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine h6.trans ?_
    push_cast at h4
    have h7 : (n : ℝ) + 1 ≤ ((4 * D * H) ^ (η / 2) / (η / 2)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith
    refine (mul_le_mul_of_nonneg_left h7 zero_le_two).trans (le_of_eq ?_)
    field_simp
    norm_num
  calc N * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1))
      ≤ N * ((4 / (η * Real.log 2) * (4 * D * H) ^ (η / 2)) ^ 2 * (4 * D * H)) := by gcongr
    _ = N * (4 / (η * Real.log 2)) ^ 2 * ((4 * D * H) ^ (1 : ℝ) * (4 * D * H) ^ η) := by
        rw [mul_pow, ← Real.rpow_natCast ((4 * D * H) ^ (η / 2)), ← Real.rpow_mul hx0.le,
          Real.rpow_one, show η / 2 * ((2 : ℕ) : ℝ) = η by push_cast; ring]
        ring
    _ = _ := by
        rw [← Real.rpow_add hx0, Real.mul_rpow (by positivity) hH0.le]
        ring

/-- The explicit second-moment constant is at most the rational constant of `effWdSecond`. -/
theorem effWd_second_const_le (l : ℕ) {D η : ℝ} (hD1 : 1 ≤ D) (hη : 0 < η) (hη1 : η ≤ 1) :
    (8 * (d ^ 2 * ((woWindows b l).card : ℝ) ^ 2) + 128 * l ^ 2) * (4 / (η * Real.log 2)) ^ 2 *
        (4 * D) ^ (1 + η) ≤
      (8 * ((d : ℝ) ^ 2 * (((b + 1) ^ l : ℕ) : ℝ) ^ 2) + 128 * (l : ℝ) ^ 2) * (8 / η) ^ 2 *
        (4 * D) ^ 2 := by
  have hcard : ((woWindows b l).card : ℝ) ≤ (((b + 1) ^ l : ℕ) : ℝ) := by
    exact_mod_cast effWd_windows_card b l
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this
    linarith
  have hlog0 : 0 < Real.log 2 := by linarith
  have h1 : 4 / (η * Real.log 2) ≤ 8 / η := by
    rw [div_le_div_iff₀ (by positivity) hη]
    nlinarith
  have h4D : (1 : ℝ) ≤ 4 * D := by linarith
  have h2 : (4 * D) ^ (1 + η) ≤ (4 * D) ^ 2 := by
    calc (4 * D) ^ (1 + η) ≤ (4 * D) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h4D (by push_cast; linarith)
      _ = (4 * D) ^ 2 := Real.rpow_natCast _ 2
  gcongr

end GelfondSarnak.Spectral
