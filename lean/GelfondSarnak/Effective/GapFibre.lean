import GelfondSarnak.Effective.Interface

/-!
# Effective savings: the uniform estimate on all fibres

Paper: e:effective. Let `W` be an integral column on which all iterated image words have bounded
weight. The weights of the prefixes of `σ^h(i)` then grow at most linearly in `h`, so every entry
of `B_h` is a trigonometric polynomial of degree `O(h)` in the direction `W`. Convolution with the
Dirichlet kernel bounds its first moment on every circle `z + V t`, uniformly in `z`, by `O(h)`
times its first moment on the full torus.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

variable {d : ℕ}

/-! ### Weights of prefixes -/

/-- All prefix weights of a word, started from the offset `c`, lie in `[-N, N]`. -/
def EffGapBand (W : Fin d → ℤ) (N : ℤ) : ℤ → List (Fin d) → Prop
  | c, [] => |c| ≤ N
  | c, a :: w => |c| ≤ N ∧ EffGapBand W N (c + W a) w

theorem EffGapBand.start {W : Fin d → ℤ} {N c : ℤ} {w : List (Fin d)}
    (h : EffGapBand W N c w) : |c| ≤ N := by
  cases w with
  | nil => exact h
  | cons a w => exact h.1

theorem EffGapBand.append {W : Fin d → ℤ} {N : ℤ} {u v : List (Fin d)} :
    ∀ {c : ℤ}, EffGapBand W N c u → EffGapBand W N (c + (u.map W).sum) v →
      EffGapBand W N c (u ++ v) := by
  induction u with
  | nil => intro c _ hv; simpa using hv
  | cons a u ih =>
      intro c hu hv
      refine ⟨hu.1, ih hu.2 ?_⟩
      simpa [add_assoc] using hv

theorem EffGapBand.shift {W : Fin d → ℤ} {N N' e : ℤ} (hN : |e| + N ≤ N') {w : List (Fin d)} :
    ∀ {c : ℤ}, EffGapBand W N c w → EffGapBand W N' (e + c) w := by
  induction w with
  | nil =>
      intro c h
      exact ((abs_add_le e c).trans (by have : |c| ≤ N := h; linarith))
  | cons a w ih =>
      intro c h
      refine ⟨(abs_add_le e c).trans (by have := h.1; linarith), ?_⟩
      have := ih h.2
      rwa [← add_assoc] at this

/-- Concatenation of words of bounded weight. -/
theorem effGapBand_flatMap (W : Fin d → ℤ) (g : Fin d → List (Fin d)) (Q w : ℤ)
    (hQ : ∀ a, EffGapBand W Q 0 (g a)) (hw0 : 0 ≤ w)
    (hw : ∀ a, |((g a).map W).sum| ≤ w) (hQ0 : 0 ≤ Q) (u : List (Fin d)) :
    ∀ c : ℤ, EffGapBand W (Q + |c| + u.length * w) c (u.flatMap g) := by
  induction u with
  | nil =>
      intro c
      change |c| ≤ _
      simp only [List.length_nil, Nat.cast_zero, zero_mul]; linarith
  | cons a u ih =>
      intro c
      have hlen : (0 : ℤ) ≤ u.length * w := mul_nonneg (Int.natCast_nonneg _) hw0
      rw [List.flatMap_cons]
      apply EffGapBand.append
      · have h := (hQ a).shift (e := c)
          (N' := Q + |c| + ((a :: u).length : ℤ) * w) (by
            simp only [List.length_cons]; push_cast; linarith)
        rwa [add_zero] at h
      · have h := (ih (c + ((g a).map W).sum)).shift (e := 0)
          (N' := Q + |c| + ((a :: u).length : ℤ) * w) (by
            have h1 := abs_add_le c ((g a).map W).sum
            have h2 := hw a
            simp only [List.length_cons, abs_zero]; push_cast; linarith)
        rwa [zero_add] at h

/-- Paper: e:effective. If all iterated images have bounded weight, then the prefix weights of
`σ^h(i)` are bounded linearly in `h`. -/
theorem effGapBand_iterate (σ : Substitution (Fin d)) (W : Fin d → ℤ) (w : ℤ) (hw0 : 0 ≤ w)
    (hw : ∀ h a, |((iterateSubstitution σ h a).map W).sum| ≤ w) :
    ∃ K : ℕ, ∀ h i, EffGapBand W (((h + 1) * K : ℕ) : ℤ) 0 (iterateSubstitution σ h i) := by
  set L : ℕ := ∑ i, (σ i).length with hL
  have hLi : ∀ i, (σ i).length ≤ L := fun i =>
    Finset.single_le_sum (f := fun i => (σ i).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  refine ⟨m + L * m, fun h => ?_⟩
  induction h with
  | zero =>
      intro i
      have h1 := hw 0 i
      simp only [iterateSubstitution_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at h1
      have h2 : (0 : ℤ) ≤ L * m := by positivity
      refine ⟨?_, ?_⟩
      · rw [abs_zero]; positivity
      · change |0 + W i| ≤ _
        rw [zero_add]; push_cast; linarith
  | succ h ih =>
      intro i
      rw [iterateSubstitution_succ]
      have h1 := effGapBand_flatMap W (iterateSubstitution σ h) _ m ih hw0 (hw h)
        (Int.natCast_nonneg _) (σ i) 0
      have h2 := h1.shift (e := 0) (N' := (((h + 1 + 1) * (m + L * m) : ℕ) : ℤ)) (by
        have h3 : ((σ i).length : ℤ) * m ≤ L * m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hLi i) hw0
        simp only [abs_zero]; push_cast; nlinarith)
      rwa [add_zero] at h2

/-! ### The Dirichlet kernel -/

/-- The Dirichlet kernel of degree `N`. -/
def effGapKernel (N : ℕ) (s : FrequencyCircle) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) N, fourier m s

theorem effGapKernel_continuous (N : ℕ) : Continuous (effGapKernel N) :=
  continuous_finsetSum _ fun m _ => (fourier m).continuous

theorem effGapKernel_norm (N : ℕ) (s : FrequencyCircle) : ‖effGapKernel N s‖ ≤ 2 * N + 1 := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ m : ℤ, ‖(fourier m s : ℂ)‖ = 1 := fun m => Circle.norm_coe _
  simp only [h1, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this]; push_cast; exact le_rfl

theorem effGapKernel_integral (N : ℕ) (c : ℤ) (hc : |c| ≤ N) :
    ∫ s, fourier c s * effGapKernel N s ∂circleHaar = 1 := by
  simp only [effGapKernel, Finset.mul_sum]
  have hint : ∀ m : ℤ, Integrable (fun s : FrequencyCircle => (fourier c s * fourier m s : ℂ))
      circleHaar := fun m =>
    ampIntegrable_of_continuous _ ((fourier c).continuous.mul (fourier m).continuous)
  rw [integral_finsetSum _ fun m _ => hint m]
  simp only [← fourier_add, integral_fourier_circleHaar]
  rw [Finset.sum_eq_single (-c)]
  · simp
  · intro m _ hm
    rw [ite_eq_right]
    intro h; exact hm (by omega)
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨by have := (abs_le.mp hc).2; omega,
      by have := (abs_le.mp hc).1; omega⟩) h

theorem effGap_fourier_line (x : FrequencyCircle) (a : ℤ) (s : FrequencyCircle) :
    (fourier 1 (x + a • s) : ℂ) = fourier 1 x * fourier a s := by
  simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

theorem effGap_word_continuous (W : Fin d → ℤ) (z : Fin d → FrequencyCircle)
    (w : List (Fin d)) (j : Fin d) :
    Continuous fun s : FrequencyCircle =>
      wordFourier (fun a => (fourier 1 (torusAffineLine W z s a) : ℂ)) w j :=
  continuous_wordFourier (fun (s : FrequencyCircle) a =>
      (fourier 1 (torusAffineLine W z s a) : ℂ))
    (fun a => (fourier (T := (1 : ℝ)) 1).continuous.comp
      (continuous_const.add (continuous_id.zsmul (W a)))) w j

/-- Paper: e:effective. The Dirichlet kernel reproduces the prefix sums of a word whose prefix
weights lie in the band. -/
theorem effGap_reproduce (W : Fin d → ℤ) (N : ℕ) (z : Fin d → FrequencyCircle) (j : Fin d)
    (w : List (Fin d)) : ∀ c : ℤ, EffGapBand W N c w →
    ∫ s, fourier c s * wordFourier (fun a => (fourier 1 (torusAffineLine W z s a) : ℂ)) w j *
      effGapKernel N s ∂circleHaar = wordFourier (fun a => (fourier 1 (z a) : ℂ)) w j := by
  induction w with
  | nil => intro c _; simp [wordFourier]
  | cons a w ih =>
      intro c h
      have e : ∀ s : FrequencyCircle, fourier c s *
          wordFourier (fun a => (fourier 1 (torusAffineLine W z s a) : ℂ)) (a :: w) j *
            effGapKernel N s =
          (if a = j then 1 else 0) * (fourier c s * effGapKernel N s) +
          fourier 1 (z a) * (fourier (c + W a) s *
            wordFourier (fun a => (fourier 1 (torusAffineLine W z s a) : ℂ)) w j *
              effGapKernel N s) := by
        intro s
        rw [wordFourier, fourier_add]
        simp only [torusAffineLine, effGap_fourier_line]
        ring
      simp only [e]
      rw [integral_add, integral_const_mul, integral_const_mul, ih _ h.2,
        effGapKernel_integral N c h.1, mul_one]
      · rfl
      · exact ampIntegrable_of_continuous _ (continuous_const.mul
          ((fourier c).continuous.mul (effGapKernel_continuous N)))
      · exact ampIntegrable_of_continuous _ (continuous_const.mul
          (((fourier (c + W a)).continuous.mul (effGap_word_continuous W z w j)).mul
            (effGapKernel_continuous N)))

/-- Paper: e:effective. Pointwise bound by the mean in the direction `W`. -/
theorem effGap_word_le_mean (W : Fin d → ℤ) (N : ℕ) (z : Fin d → FrequencyCircle) (j : Fin d)
    (w : List (Fin d)) (h : EffGapBand W N 0 w) :
    ‖wordFourier (fun a => (fourier 1 (z a) : ℂ)) w j‖ ≤ (2 * N + 1) *
      ∫ s, ‖wordFourier (fun a => (fourier 1 (torusAffineLine W z s a) : ℂ)) w j‖ ∂circleHaar := by
  have hc := effGap_word_continuous W z w j
  rw [← effGap_reproduce W N z j w 0 h, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ fun s => ?_)
  · exact ampIntegrable_of_continuous _ (((fourier 0).continuous.mul hc).mul
      (effGapKernel_continuous N)).norm
  · exact ampIntegrable_of_continuous _ (continuous_const.mul hc.norm)
  · simp only [fourier_zero, one_mul, norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (effGapKernel_norm N s) (norm_nonneg _)

/-! ### From fibres to the full torus -/

/-- The matrix with columns `V` and `W`. -/
def effGapFrame (V W : Fin 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ := fun i => ![V i, W i]

/-- Paper: e:effective. Two independent integral directions through any point sweep out the
full torus with its Haar measure. -/
theorem effGap_sweep (V W : Fin 2 → ℤ) (hdet : V 0 * W 1 - W 0 * V 1 ≠ 0)
    (z : Fin 2 → FrequencyCircle) :
    MeasurePreserving (fun p : FrequencyCircle × FrequencyCircle =>
      torusAffineLine W (torusAffineLine V z p.1) p.2)
      (circleHaar.prod circleHaar) (letterTorusHaar 2) := by
  let _ : Measure.IsAddHaarMeasure circleHaar := by unfold circleHaar; infer_instance
  let _ : Measure.IsAddHaarMeasure (letterTorusHaar 2) := by
    unfold letterTorusHaar; infer_instance
  have hd : (effGapFrame V W).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simpa [effGapFrame] using hdet
  have h1 := (measurePreserving_finTwoArrow circleHaar).symm
  have h2 := integerTorusHom_measurePreserving (effGapFrame V W) hd
  have h3 := measurePreserving_add_left (letterTorusHaar 2) z
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext p i
  simp [torusAffineLine, integerTorusHom, effGapFrame, Fin.sum_univ_two, add_assoc,
    MeasurableEquiv.finTwoArrow]

theorem effGap_line_continuous (V : Fin d → ℤ) (z : Fin d → FrequencyCircle) :
    Continuous (torusAffineLine V z) :=
  continuous_pi fun i => continuous_const.add (continuous_id.zsmul (V i))

/-- Paper: e:effective. The first moment of an entry on any fibre is at most `2N + 1` times its
first moment on the full torus. -/
theorem effGap_entry_fibre (σ : Substitution (Fin 2)) (h N : ℕ) (V W : Fin 2 → ℤ)
    (hdet : V 0 * W 1 - W 0 * V 1 ≠ 0) (i j : Fin 2)
    (hband : EffGapBand W N 0 (iterateSubstitution σ h i)) (z : Fin 2 → FrequencyCircle) :
    ∫ t, ‖additiveFourierProduct σ h (torusAffineLine V z t) i j‖ ∂circleHaar ≤
      (2 * N + 1) * ∫ y, ‖additiveFourierProduct σ h y i j‖ ∂letterTorusHaar 2 := by
  have hf : Continuous fun y => ‖additiveFourierProduct σ h y i j‖ :=
    ((ampContinuous_product σ h).matrix_elem i j).norm
  have hsw := effGap_sweep V W hdet z
  have hmap : Continuous (fun p : FrequencyCircle × FrequencyCircle =>
      torusAffineLine W (torusAffineLine V z p.1) p.2) :=
    continuous_pi fun i => ((continuous_const.add (continuous_fst.zsmul (V i))).add
      (continuous_snd.zsmul (W i)))
  have hprod : ∫ y, ‖additiveFourierProduct σ h y i j‖ ∂letterTorusHaar 2 =
      ∫ t, ∫ s, ‖additiveFourierProduct σ h
        (torusAffineLine W (torusAffineLine V z t) s) i j‖ ∂circleHaar ∂circleHaar := by
    rw [← hsw.map_eq, integral_map hsw.measurable.aemeasurable
      hf.aestronglyMeasurable, integral_prod]
    exact ampIntegrable_of_continuous _ (hf.comp hmap)
  rw [hprod, ← integral_const_mul]
  refine integral_mono (ampIntegrable_of_continuous _ (hf.comp (effGap_line_continuous V z))) ?_
    fun t => effGap_word_le_mean W N _ j _ hband
  exact ((ampIntegrable_of_continuous (circleHaar.prod circleHaar)
    (hf.comp hmap)).integral_prod_left).const_mul _

/-- Paper: e:effective. The first moment of `‖B_h‖_F` on any fibre is at most `4 (2N + 1)` times
its first moment on the full torus. -/
theorem effGap_norm_fibre (σ : Substitution (Fin 2)) (h N : ℕ) (V W : Fin 2 → ℤ)
    (hdet : V 0 * W 1 - W 0 * V 1 ≠ 0)
    (hband : ∀ i, EffGapBand W N 0 (iterateSubstitution σ h i)) (z : Fin 2 → FrequencyCircle) :
    ∫ t, frobeniusNorm (additiveFourierProduct σ h (torusAffineLine V z t)) ∂circleHaar ≤
      4 * (2 * N + 1) * ∫ y, frobeniusNorm (additiveFourierProduct σ h y) ∂letterTorusHaar 2 := by
  have hf : ∀ i j, Continuous fun y => ‖additiveFourierProduct σ h y i j‖ := fun i j =>
    ((ampContinuous_product σ h).matrix_elem i j).norm
  have hl : ∀ i j, Integrable (fun t =>
      ‖additiveFourierProduct σ h (torusAffineLine V z t) i j‖) circleHaar := fun i j =>
    ampIntegrable_of_continuous _ ((hf i j).comp (effGap_line_continuous V z))
  have hentry : ∀ i j,
      ∫ t, ‖additiveFourierProduct σ h (torusAffineLine V z t) i j‖ ∂circleHaar ≤
        (2 * N + 1) *
          ∫ y, frobeniusNorm (additiveFourierProduct σ h y) ∂letterTorusHaar 2 := by
    intro i j
    refine (effGap_entry_fibre σ h N V W hdet i j (hband i) z).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : IsProbabilityMeasure (letterTorusHaar 2) := by
      unfold letterTorusHaar; infer_instance
    exact integral_mono (ampIntegrable_of_continuous _ (hf i j))
      (ampIntegrable_of_continuous _ (ampContinuous_norm σ h))
      fun y => bin_entry_le_frobeniusNorm _ i j
  calc ∫ t, frobeniusNorm (additiveFourierProduct σ h (torusAffineLine V z t)) ∂circleHaar
      ≤ ∫ t, (‖additiveFourierProduct σ h (torusAffineLine V z t) 0 0‖ +
          ‖additiveFourierProduct σ h (torusAffineLine V z t) 0 1‖ +
          (‖additiveFourierProduct σ h (torusAffineLine V z t) 1 0‖ +
            ‖additiveFourierProduct σ h (torusAffineLine V z t) 1 1‖)) ∂circleHaar :=
        integral_mono (ampIntegrable_of_continuous _
          ((ampContinuous_norm σ h).comp (effGap_line_continuous V z)))
          (((hl 0 0).add (hl 0 1)).add ((hl 1 0).add (hl 1 1)))
          fun t => bin_frobeniusNorm_le_entries _
    _ ≤ _ := by
        have hadd : ∀ f g : FrequencyCircle → ℝ, Integrable f circleHaar →
            Integrable g circleHaar → ∫ t, (f t + g t) ∂circleHaar =
              ∫ t, f t ∂circleHaar + ∫ t, g t ∂circleHaar := fun f g hf hg => integral_add hf hg
        have e1 := hadd _ _ ((hl 0 0).add (hl 0 1)) ((hl 1 0).add (hl 1 1))
        have e2 := hadd _ _ (hl 0 0) (hl 0 1)
        have e3 := hadd _ _ (hl 1 0) (hl 1 1)
        simp only [Pi.add_apply] at e1
        have h1 := hentry 0 0
        have h2 := hentry 0 1
        have h3 := hentry 1 0
        have h4 := hentry 1 1
        linarith

end GelfondSarnak.Spectral
