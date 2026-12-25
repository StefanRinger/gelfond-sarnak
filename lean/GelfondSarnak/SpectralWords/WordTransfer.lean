import GelfondSarnak.SpectralWords.Statements
import GelfondSarnak.SpectralGap.WordMain
import GelfondSarnak.SpectralGap.WordPointwise

/-!
# Paper: e:word-transfer with the stated savings

`wordTransferStatement_holds`: from simultaneous subproduct bounds in the operator norm on the
length line `t u`, `u = (|π(i)|)_i`, (eq:main-word-exception) holds for every `0 < ε < ½ - (a+ω)/log θ` and every
`0 < δ < c / log θ`.

Steps.
* `wt_frobenius_le`: `‖A‖_F ≤ √d ‖A‖_op`.
* `wt_line_iterate`, `wt_outputWord_length`: the length line of `π σ^B` is `M^B (t u)`, so the
  hypothesis at level `K + B` gives the subproduct bounds on that line at level `K`
  (`wt_transfer`), with the same `c, a, ω` and a measurable exceptional set.
* `wt_pointwise`: a copy of `Spectral.wo_pointwise` (SpectralGap/WordPointwise.lean) in which the
  savings are the given `ε, δ` instead of `(½ - ρ)/2` and `min(½, c / log θ)`, and in which
  positivity of the output lengths replaces nontriviality.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SpectralWords

open MeasureTheory
open scoped BigOperators Matrix
open GelfondSarnak.Spectral

variable {d b : ℕ}

/-- The Frobenius norm is at most `√d` times the Euclidean operator norm. -/
theorem wt_frobenius_le (A : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm A ≤ Real.sqrt d * euclideanOperatorNorm A := by
  classical
  have hbdd : BddAbove {r | ∃ v : Fin d → ℂ, (∑ i, ‖v i‖ ^ 2) = 1 ∧
      r = Real.sqrt (∑ i, ‖(A *ᵥ v) i‖ ^ 2)} := by
    refine ⟨frobeniusNorm A, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    unfold frobeniusNorm
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have h1 : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
    rw [hv, mul_one] at h2
    have h0 : 0 ≤ ‖(A *ᵥ v) i‖ := norm_nonneg _
    nlinarith
  have hop0 : 0 ≤ euclideanOperatorNorm A :=
    Real.sSup_nonneg (by rintro r ⟨v, -, rfl⟩; exact Real.sqrt_nonneg _)
  have hcol : ∀ j, ∑ i, ‖A i j‖ ^ 2 ≤ euclideanOperatorNorm A ^ 2 := by
    intro j
    have h1 : Real.sqrt (∑ i, ‖A i j‖ ^ 2) ≤ euclideanOperatorNorm A := by
      refine le_csSup hbdd ⟨Pi.single j 1, ?_, ?_⟩
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [Matrix.mulVec_single_one]
        rfl
    have h0 : 0 ≤ ∑ i, ‖A i j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ i, ‖A i j‖ ^ 2 = Real.sqrt (∑ i, ‖A i j‖ ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  unfold frobeniusNorm
  rw [Finset.sum_comm]
  calc Real.sqrt (∑ j, ∑ i, ‖A i j‖ ^ 2) ≤ Real.sqrt (d * euclideanOperatorNorm A ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        calc _ ≤ ∑ _j : Fin d, euclideanOperatorNorm A ^ 2 := Finset.sum_le_sum fun j _ => hcol j
          _ = _ := by simp
    _ = Real.sqrt d * euclideanOperatorNorm A := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hop0]

/-- Iterates of the torus action on an integral line. -/
theorem wt_line_iterate (σ : Substitution (Fin d)) (u : Fin d → ℕ) (n : ℕ) (t : FrequencyCircle) :
    (incidenceTorusAction σ)^[n] (fun k => u k • t) =
      fun k => ((incidenceMatrix σ ^ n) *ᵥ u) k • t := by
  induction n with
  | zero => funext k; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    simp only [incidenceTorusAction, pow_succ', ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

/-- Length of a flattened word. -/
theorem wt_length_flatMap {A β : Type*} [Fintype A] [DecidableEq A] (W : A → List β) (w : List A) :
    (w.flatMap W).length = ∑ k, w.count k * (W k).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [List.count_cons, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp

/-- The length column of `π σ^B` is `M^B` applied to the length column of `π`. -/
theorem wt_outputWord_length (σ : Substitution (Fin d)) (π : WordOutput d b) (B : ℕ) (k : Fin d) :
    (outputWord σ π B k).length = ((incidenceMatrix σ ^ B) *ᵥ (fun j => (π j).length)) k := by
  classical
  unfold outputWord
  rw [wt_length_flatMap, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [wo_count_iterate]

/-- Paper: e:word-transfer, first step. The hypothesis of e:word-transfer at level `K + B`
gives simultaneous Frobenius subproduct bounds on the length line of `π σ^B` at level `K`, with
the same `c, a, ω` and a measurable exceptional set. -/
theorem wt_transfer (σ : Substitution (Fin d)) (π : WordOutput d b) (B : ℕ) (C c a ω : ℝ)
    (hc : 0 < c) (ha : 0 ≤ a)
    (hK : ∀ K : ℕ, 1 ≤ K → ∃ E : Set FrequencyCircle,
      circleHaar E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
      ∀ t, t ∉ E → ∀ i m : ℕ, i + m ≤ K →
        euclideanOperatorNorm (additiveFourierProduct σ m
            ((incidenceTorusAction σ)^[i] (fun k => (π k).length • t))) ≤
          C * Real.exp (a * K) * Real.exp (ω * m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ K : ℕ, 1 ≤ K → ∃ E : Set FrequencyCircle, MeasurableSet E ∧
      circleHaar E ≤ ENNReal.ofReal (C' * Real.exp (-c * K)) ∧
      ∀ t ∉ E, ∀ i m : ℕ, i + m ≤ K →
        frobeniusNorm (additiveFourierProduct σ m
            ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤
          C' * Real.exp (a * K) * Real.exp (ω * m) := by
  set Cp : ℝ := max C 1 with hCp
  have hCp1 : 1 ≤ Cp := le_max_right _ _
  have heB : 1 ≤ Real.exp (a * B) := Real.one_le_exp (by positivity)
  refine ⟨(Real.sqrt d + 1) * Cp * Real.exp (a * B), by positivity, fun K hK1 => ?_⟩
  obtain ⟨E, hEμ, hE⟩ := hK (K + B) (by omega)
  refine ⟨toMeasurable circleHaar E, measurableSet_toMeasurable _ _, ?_, fun t ht i m him => ?_⟩
  · rw [measure_toMeasurable]
    refine hEμ.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : C * Real.exp (-c * (K + B : ℕ)) ≤ Cp * Real.exp (-c * K) := by
      calc C * Real.exp (-c * (K + B : ℕ)) ≤ Cp * Real.exp (-c * (K + B : ℕ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cp * Real.exp (-c * K) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            push_cast
            nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : Cp ≤ (Real.sqrt d + 1) * Cp := by
      have := Real.sqrt_nonneg (d : ℝ)
      nlinarith
    calc Cp ≤ (Real.sqrt d + 1) * Cp := this
      _ = (Real.sqrt d + 1) * Cp * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left heB (by positivity)
  · have ht' : t ∉ E := fun h => ht (subset_toMeasurable _ _ h)
    have hline : (fun k => (outputWord σ π B k).length • t) =
        (incidenceTorusAction σ)^[B] (fun k => (π k).length • t) := by
      rw [wt_line_iterate]
      funext k
      rw [wt_outputWord_length]
    have hop := hE t ht' (i + B) m (by omega)
    rw [hline, ← Function.iterate_add_apply]
    refine (wt_frobenius_le _).trans ?_
    have hop' : euclideanOperatorNorm (additiveFourierProduct σ m
        ((incidenceTorusAction σ)^[i + B] (fun k => (π k).length • t))) ≤
          Cp * Real.exp (a * B) * Real.exp (a * K) * Real.exp (ω * m) := by
      have e : C * Real.exp (a * (K + B : ℕ)) * Real.exp (ω * m) =
          C * Real.exp (a * B) * Real.exp (a * K) * Real.exp (ω * m) := by
        rw [mul_assoc C (Real.exp (a * B)), ← Real.exp_add]
        push_cast
        ring_nf
      refine hop.trans (le_of_eq_of_le e ?_)
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          (Real.exp_pos _).le) (Real.exp_pos _).le
    have hop0 : 0 ≤ euclideanOperatorNorm (additiveFourierProduct σ m
        ((incidenceTorusAction σ)^[i + B] (fun k => (π k).length • t))) :=
      Real.sSup_nonneg (by rintro r ⟨v, -, rfl⟩; exact Real.sqrt_nonneg _)
    calc Real.sqrt d * euclideanOperatorNorm (additiveFourierProduct σ m
          ((incidenceTorusAction σ)^[i + B] (fun k => (π k).length • t)))
        ≤ (Real.sqrt d + 1) * euclideanOperatorNorm (additiveFourierProduct σ m
          ((incidenceTorusAction σ)^[i + B] (fun k => (π k).length • t))) :=
          mul_le_mul_of_nonneg_right (by linarith) hop0
      _ ≤ (Real.sqrt d + 1) * (Cp * Real.exp (a * B) * Real.exp (a * K) * Real.exp (ω * m)) :=
          mul_le_mul_of_nonneg_left hop' (by positivity)
      _ = _ := by ring

/-- Copy of `Spectral.wo_pointwise` (SpectralGap/WordPointwise.lean) with prescribed savings: for
every `0 < ε < ½ - (a+ω)/log θ` and `0 < δ ≤ c / log θ`. Positivity of the output lengths of
`π σ^B` replaces the nontriviality of `π`. -/
theorem wt_pointwise {σ : Substitution (Fin d)} {θ : ℝ} (hθ : IsPositivePerronValue σ θ)
    {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B) (hB : ∀ c i, i ∈ iterateSubstitution σ B c)
    (hpos : ∀ c, 0 < (outputWord σ π B c).length) (C c a ω : ℝ) (hC : 0 < C) (hc : 0 < c)
    (ha : 0 ≤ a) (hω : 0 < ω)
    (hK : ∀ K : ℕ, 1 ≤ K → ∃ E : Set FrequencyCircle, MeasurableSet E ∧
      circleHaar E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
      ∀ t ∉ E, ∀ i m : ℕ, i + m ≤ K →
        frobeniusNorm (additiveFourierProduct σ m
            ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤
          C * Real.exp (a * K) * Real.exp (ω * m))
    (ε δ : ℝ) (hε : 0 < ε) (hερ : ε < 1 / 2 - (a + ω) / Real.log θ) (hδ : δ ≤ c / Real.log θ) :
    ∃ (Ce M : ℝ) (E : ℕ → Set FrequencyCircle), 0 ≤ Ce ∧ 0 ≤ M ∧
      (∀ H, MeasurableSet (E H)) ∧
      (∀ H : ℕ, 1 ≤ H → circleHaar (E H) ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ))) ∧
      ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E H, ∀ c, WoAdmissible (outputLanguage σ π) l c →
        ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖ ≤ M * l * (H : ℝ) ^ (1 / 2 - ε) := by
  obtain ⟨κ, D, hD1, hκ⟩ := wo_level hθ hpos
  obtain ⟨M, hM0, hM⟩ := wo_factor_bound (π := π) hB0 hB
  have hθ1 := hθ.1
  have hθ0 : 0 < θ := one_pos.trans hθ1
  have hlog : 0 < Real.log θ := Real.log_pos hθ1
  have hexp : ∀ (s : ℝ) (n : ℕ), Real.exp (s * n) = (θ ^ n) ^ (s / Real.log θ) := fun s n => by
    rw [Real.rpow_def_of_pos (pow_pos hθ0 n), Real.log_pow]
    congr 1
    field_simp
  have hD0 : 0 < D := by linarith
  choose! E hEm hEb hEt using hK
  set ρ : ℝ := (a + ω) / Real.log θ with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hlog
  set η : ℝ := 1 / 2 - ρ - ε with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set q : ℝ := c / Real.log θ with hq
  have hq0 : 0 < q := div_pos hc hlog
  set C' : ℝ := max C 1 with hC'
  set N : ℝ := M * C' * (2 / (η * Real.log θ)) ^ 2 * D ^ (η + ρ) with hN
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hN0 : 0 ≤ N := by positivity
  refine ⟨C * D ^ q, N + 2, fun H => if 1 ≤ H then E (κ H) else ∅, by positivity,
    by positivity, ?_, ?_, ?_⟩
  · intro H
    by_cases hH : 1 ≤ H
    · simp only [hH, ite_true]; exact hEm _ (hκ H hH).1
    · simp only [hH, ite_false]; exact MeasurableSet.empty
  · intro H hH
    simp only [hH, ite_true]
    obtain ⟨h1, -, -, -, h5⟩ := hκ H hH
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hH0 : (0 : ℝ) < H := by linarith
    refine (hEb _ h1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [hexp, neg_div, ← hq]
    have h6 : (H : ℝ) / D ≤ θ ^ κ H := by rw [div_le_iff₀ hD0]; linarith
    calc (θ ^ κ H) ^ (-q) ≤ ((H : ℝ) / D) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h6 (by linarith)
      _ = D ^ q * (H : ℝ) ^ (-q) := by
          rw [Real.div_rpow hH0.le hD0.le, Real.rpow_neg hD0.le, div_inv_eq_mul, mul_comm]
      _ ≤ _ := by gcongr
  · intro H l hH hl t ht c hcad
    simp only [hH, ite_true] at ht
    obtain ⟨h1, h2, -, h4, -⟩ := hκ H hH
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hH0 : (0 : ℝ) < H := by linarith
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
    obtain ⟨V, hV, hVH, g, hg, hcomp⟩ := hcad.2 H
    set Γ : ℝ := C' * Real.exp ((a + ω) * κ H) with hΓ
    have hΓ1 : 1 ≤ Γ := by
      have : 1 ≤ Real.exp ((a + ω) * κ H) := Real.one_le_exp (by positivity)
      rw [hΓ]; nlinarith
    have hfac := hM (κ H) l Γ t g h1 hl hΓ1 hg (fun i m him => by
      refine (hEt _ h1 t ht i m him).trans ?_
      have hm : (m : ℝ) ≤ κ H := by exact_mod_cast (by omega : m ≤ κ H)
      calc C * Real.exp (a * κ H) * Real.exp (ω * m)
          ≤ C' * Real.exp (a * κ H) * Real.exp (ω * κ H) := by gcongr; exact le_max_left _ _
        _ = Γ := by rw [hΓ, mul_assoc, ← Real.exp_add]; ring_nf) V hV
      (fun c => by rw [hVH]; exact h2 c)
    have hDH : 0 < D * H := by positivity
    have hκb : (κ H : ℝ) ≤ 2 / (η * Real.log θ) * (D * H) ^ (η / 2) := by
      have h6 : (κ H : ℝ) * Real.log θ ≤ Real.log (D * H) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hθ0 _) h4
      have h7 := Real.log_le_rpow_div hDH.le (half_pos hη0)
      have h8 : (κ H : ℝ) ≤ ((D * H) ^ (η / 2) / (η / 2)) / Real.log θ := by
        rw [le_div_iff₀ hlog]; linarith
      refine h8.trans (le_of_eq ?_)
      field_simp
    have hκ2 : (κ H : ℝ) ^ 2 ≤ (2 / (η * Real.log θ)) ^ 2 * (D * H) ^ η := by
      calc (κ H : ℝ) ^ 2 ≤ (2 / (η * Real.log θ) * (D * H) ^ (η / 2)) ^ 2 := by gcongr
        _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast ((D * H) ^ (η / 2)), ← Real.rpow_mul hDH.le]
          congr 2
          push_cast
          ring
    have hΓb : Γ ≤ C' * (D * H) ^ ρ := by
      rw [hΓ, hexp]
      gcongr
    have hfin : ‖woSum g (fourier 1 t) V‖ ≤ N * l * (H : ℝ) ^ (1 / 2 - ε) := by
      calc _ ≤ M * l * κ H ^ 2 * Γ := hfac
        _ ≤ M * l * ((2 / (η * Real.log θ)) ^ 2 * (D * H) ^ η) * (C' * (D * H) ^ ρ) := by gcongr
        _ = M * C' * (2 / (η * Real.log θ)) ^ 2 * l * ((D * H) ^ η * (D * H) ^ ρ) := by ring
        _ = M * C' * (2 / (η * Real.log θ)) ^ 2 * l * (D ^ (η + ρ) * (H : ℝ) ^ (1 / 2 - ε)) := by
            rw [← Real.rpow_add hDH, Real.mul_rpow hD0.le hH0.le,
              show 1 / 2 - ε = η + ρ by rw [hη]; ring]
        _ = _ := by rw [hN]; ring
    have h9 : 1 ≤ (H : ℝ) ^ (1 / 2 - ε) := Real.one_le_rpow hH1 (by linarith)
    have h10 := norm_add_le (∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j -
      woSum g (fourier 1 t) V) (woSum g (fourier 1 t) V)
    rw [sub_add_cancel] at h10
    have h11 := hcomp (fourier 1 t) hz
    calc _ ≤ 2 * l + N * l * (H : ℝ) ^ (1 / 2 - ε) := by linarith
      _ ≤ 2 * l * (H : ℝ) ^ (1 / 2 - ε) + N * l * (H : ℝ) ^ (1 / 2 - ε) := by
          have h12 : (2 : ℝ) * l * 1 ≤ 2 * l * (H : ℝ) ^ (1 / 2 - ε) := by gcongr
          linarith
      _ = _ := by ring

/-- Paper: eq:main-word-exception from the pointwise bound for admissible coefficient sequences: both maximal
functions and every single cylinder sum. -/
theorem wt_wordEstimate {σ : Substitution (Fin d)} {π : WordOutput d b} {ε δ Ce M : ℝ}
    {E : ℕ → Set FrequencyCircle} (hCe : 0 ≤ Ce) (hM : 0 ≤ M) (hEm : ∀ H, MeasurableSet (E H))
    (hEb : ∀ H : ℕ, 1 ≤ H → circleHaar (E H) ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ)))
    (hbound : ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E H, ∀ c, WoAdmissible (outputLanguage σ π) l c →
        ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖ ≤ M * l * (H : ℝ) ^ (1 / 2 - ε)) :
    WordEstimate σ π ε δ := by
  refine ⟨Ce, fun l => M * l, E, hCe, fun l => by positivity, hEm,
    fun H hH => hEb H (by omega), fun H l hH hl t ht => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [maximalWordSumTwo_eq]
    exact woMax_le (by positivity) fun c hc =>
      hbound H l (by omega) hl t ht c (woFamilyTwo_admissible c hc)
  · rw [maximalWordSumOne_eq]
    exact woMax_le (by positivity) fun c hc =>
      hbound H l (by omega) hl t ht c (woFamilyOne_admissible c hc)
  · intro x hx a F hF
    rw [norm_cylinderSumTwo]
    exact hbound H l (by omega) hl t ht _ (woCoeffTwo_admissible hx a hF)
  · intro x hx a F hF
    rw [norm_cylinderSumOne]
    exact hbound H l (by omega) hl t ht _ (woCoeffOne_admissible hx a hF)

/-- Paper: e:word-transfer, parametric core: from Frobenius subproduct bounds on the length line
of `π σ^B` for a primitivity level `B`, (eq:main-word-exception) holds with the given savings. -/
theorem wt_wordEstimate_of_line {σ : Substitution (Fin d)} {θ : ℝ}
    (hθ : IsPositivePerronValue σ θ) {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B)
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c)
    (hpos : ∀ c, 0 < (outputWord σ π B c).length) (C c a ω : ℝ) (hC : 0 < C) (hc : 0 < c)
    (ha : 0 ≤ a) (hω : 0 < ω)
    (hK : ∀ K : ℕ, 1 ≤ K → ∃ E : Set FrequencyCircle, MeasurableSet E ∧
      circleHaar E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
      ∀ t ∉ E, ∀ i m : ℕ, i + m ≤ K →
        frobeniusNorm (additiveFourierProduct σ m
            ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤
          C * Real.exp (a * K) * Real.exp (ω * m))
    (ε δ : ℝ) (hε : 0 < ε) (hερ : ε < 1 / 2 - (a + ω) / Real.log θ) (hδ : δ ≤ c / Real.log θ) :
    WordEstimate σ π ε δ := by
  obtain ⟨Ce, M, E, hCe, hM, hEm, hEb, hbound⟩ :=
    wt_pointwise hθ hB0 hB hpos C c a ω hC hc ha hω hK ε δ hε hερ hδ
  exact wt_wordEstimate hCe hM hEm hEb hbound

/-- Paper: e:word-transfer. -/
theorem wordTransferStatement_holds : WordTransferStatement := by
  intro d b σ θ hprim hθ π hπ C c a ω hc ha hω _ hK ε δ hε hερ _ hδ
  obtain ⟨B, hB0, hB⟩ := wo_primitive_mem hprim
  have hpos : ∀ k, 0 < (outputWord σ π B k).length := by
    intro k
    rw [wt_outputWord_length, Matrix.mulVec, dotProduct]
    refine lt_of_lt_of_le (Nat.mul_pos ?_ (hπ k)) (Finset.single_le_sum
      (f := fun j => (incidenceMatrix σ ^ B) k j * (π j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k))
    rw [← wo_count_iterate]
    exact List.count_pos_iff.mpr (hB k k)
  obtain ⟨C', hC', hK'⟩ := wt_transfer σ π B C c a ω hc ha hK
  exact wt_wordEstimate_of_line hθ hB0 hB hpos C' c a ω hC' hc ha hω hK' ε δ hε hερ hδ.le

end GelfondSarnak.SpectralWords
