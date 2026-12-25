import GelfondSarnak.Effective.WordBoundPointwise
import GelfondSarnak.Effective.WordBoundSecond

/-!
# Effective savings: word outputs, maximal moments and the common carrier

Paper: e:effective (word estimates), following `wordSpectralConclusion_of_lineSubproducts`
(e:word-transfer, e:maximal-strict, e:carrier). The explicit product bounds on the line of the
output lengths of level `B` give the full `WordSpectralConclusion` with the computable rational
data `effWord σ π c`, and the rational moment constants `(effWord σ π c).moment s₀ l` for all
orders `0 < s ≤ s₀ < 2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d : ℕ}

/-- Paper: e:maximal-strict, with an explicit second-moment constant for an auxiliary saving
`η ≤ (1 - s/2) δ / 2`. -/
theorem effWd_moments {S : Set (ℕ → ℂ)} {b l : ℕ} {σ : Substitution (Fin d)} {π : WordOutput d b}
    (hS : ∀ c ∈ S, WoAdmissible (outputLanguage σ π) l c) {B : ℕ} (hB0 : 0 < B)
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) {κ : ℕ → ℕ} {D : ℝ} (hD1 : 1 ≤ D)
    (hκ : ∀ H : ℕ, 1 ≤ H → (∀ c, H ≤ (outputWord σ π (B + κ H) c).length) ∧
      (∀ c, ((outputWord σ π (B + κ H) c).length : ℝ) ≤ D * H))
    {ε δ Ce W s η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hCe : 0 ≤ Ce) (hW : 0 ≤ W) (hs : 0 < s)
    (hs2 : s < 2) (hη : 0 < η) (hηs : η ≤ (1 - s / 2) * δ / 2)
    {H : ℕ} (hH : 1 ≤ H) {E : Set FrequencyCircle} (hE : MeasurableSet E)
    (hEb : circleHaar E ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ)))
    (hpt : ∀ t ∉ E, woMax S H t ≤ W * (H : ℝ) ^ (1 / 2 - ε)) :
    (∫ t, woMax S H t ^ s ∂circleHaar) ≤
      (W ^ s + Ce + (8 * (d ^ 2 * (woWindows b l).card ^ 2) + 128 * l ^ 2) *
        (4 / (η * Real.log 2)) ^ 2 * (4 * D) ^ (1 + η)) *
        (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h2 := effWd_second_moment hB0 hB hD1 hκ hη l S hS H hH
  have hC₂ : 0 ≤ (8 * (d ^ 2 * ((woWindows b l).card : ℝ) ^ 2) + 128 * (l : ℝ) ^ 2) *
      (4 / (η * Real.log 2)) ^ 2 * (4 * D) ^ (1 + η) := by
    have : (0 : ℝ) ≤ 4 * D := by linarith
    positivity
  refine wo_moments (fun c hc => (hS c hc).1) hε hδ hCe hW hC₂ hs hs2 hH hE hEb hpt
    (h2.trans ?_)
  gcongr

/-- `W^s ≤ (1 + W)²` for `0 ≤ W` and `0 < s ≤ 2`. -/
theorem effWd_rpow_le_sq {W s : ℝ} (hW : 0 ≤ W) (hs : 0 < s) (hs2 : s ≤ 2) :
    W ^ s ≤ (1 + W) ^ 2 := by
  calc W ^ s ≤ (1 + W) ^ s := Real.rpow_le_rpow hW (by linarith) hs.le
    _ ≤ (1 + W) ^ ((2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hs2)
    _ = (1 + W) ^ 2 := Real.rpow_natCast _ 2

/-- Paper: e:effective. The word conclusion from explicit real data: the pointwise estimate
with the width constants `N l`, `N = M max(C,1) (8/γ)² D + 2`, and the moments for every
auxiliary saving `η ≤ (1 - s/2) δ / 2` with the explicit second-moment constant. -/
theorem effWd_main {b : ℕ} {σ : Substitution (Fin d)} {θ : ℝ} (hθ1 : 1 < θ)
    {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B) (hB : ∀ c i, i ∈ iterateSubstitution σ B c)
    {κ : ℕ → ℕ} {D : ℝ} (hD1 : 1 ≤ D)
    (hκ : ∀ H : ℕ, 1 ≤ H → 1 ≤ κ H ∧ (∀ c, H ≤ (outputWord σ π (B + κ H) c).length) ∧
      (∀ c, ((outputWord σ π (B + κ H) c).length : ℝ) ≤ D * H) ∧
      θ ^ κ H ≤ D * H ∧ (H : ℝ) ≤ θ ^ κ H)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (K l : ℕ) (Γ : ℝ) (t : FrequencyCircle) (g : List (Fin b) → ℂ), 1 ≤ K →
      1 ≤ l → 1 ≤ Γ → WoLocal l g →
      (∀ i m : ℕ, i + m ≤ K → frobeniusNorm (additiveFourierProduct σ m
        ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤ Γ) →
      ∀ V ∈ outputLanguage σ π, (∀ c, V.length ≤ (outputWord σ π (B + K) c).length) →
        ‖woSum g (fourier 1 t) V‖ ≤ M * l * K ^ 2 * Γ)
    {C r γ : ℝ} (hP : EffProducts circleHaar (fun (t : FrequencyCircle) i =>
      (outputWord σ π B i).length • t) σ θ C r γ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ γ / (4 * Real.log θ)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : δ ≤ r / Real.log θ) :
    ∃ W : WordSpectralConclusion σ θ π, W.epsilon = ε ∧ W.delta = δ ∧
      W.exceptionalConstant = C ∧
      (∀ l, W.widthConstant l = (M * max C 1 * (8 / γ) ^ 2 * D + 2) * l) ∧
      ∀ (s : ℝ), 0 < s → s < 2 → ∀ l : ℕ, 1 ≤ l → ∀ η : ℝ, 0 < η →
        η ≤ (1 - s / 2) * δ / 2 → ∀ H : ℕ, 2 ≤ H →
        (∫ t, (maximalWordSumTwo σ π H l t) ^ s ∂circleHaar) ≤
          (((M * max C 1 * (8 / γ) ^ 2 * D + 2) * l) ^ s + C +
            (8 * (d ^ 2 * (woWindows b l).card ^ 2) + 128 * l ^ 2) *
            (4 / (η * Real.log 2)) ^ 2 * (4 * D) ^ (1 + η)) *
            (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) ∧
        (∫ t, (maximalWordSumOne σ π H l t) ^ s ∂circleHaar) ≤
          (((M * max C 1 * (8 / γ) ^ 2 * D + 2) * l) ^ s + C +
            (8 * (d ^ 2 * (woWindows b l).card ^ 2) + 128 * l ^ 2) *
            (4 / (η * Real.log 2)) ^ 2 * (4 * D) ^ (1 + η)) *
            (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := by
  have hCpos : 0 < C := hP.1
  have hγ : 0 < γ := hP.2.2.1
  obtain ⟨E, hEm, hEb, hbound⟩ := effWd_pointwise hθ1 hD1
    (fun H hH => ⟨(hκ H hH).1, (hκ H hH).2.1, (hκ H hH).2.2.2.1, (hκ H hH).2.2.2.2⟩) hM0 hM
    hP hε0 hε hδ
  obtain ⟨Nr, hNr⟩ : ∃ x : ℝ, x = M * max C 1 * (8 / γ) ^ 2 * D + 2 := ⟨_, rfl⟩
  rw [← hNr] at hbound ⊢
  have hNr0 : 0 ≤ Nr := by
    have : 0 ≤ M * max C 1 * (8 / γ) ^ 2 * D := by
      have : (0 : ℝ) ≤ D := by linarith
      positivity
    rw [hNr]; linarith
  have hκ2 : ∀ H : ℕ, 1 ≤ H → (∀ c', H ≤ (outputWord σ π (B + κ H) c').length) ∧
      (∀ c', ((outputWord σ π (B + κ H) c').length : ℝ) ≤ D * H) := fun H hH =>
    ⟨(hκ H hH).2.1, (hκ H hH).2.2.1⟩
  have hCe : (0 : ℝ) ≤ C := hCpos.le
  have hmaxTwo : ∀ (H l : ℕ), 1 ≤ H → 1 ≤ l → ∀ t ∉ E H,
      maximalWordSumTwo σ π H l t ≤ Nr * l * (H : ℝ) ^ (1 / 2 - ε) := fun H l hH hl t ht => by
    rw [maximalWordSumTwo_eq]
    exact woMax_le (by positivity) fun a ha =>
      hbound H l hH hl t ht a (woFamilyTwo_admissible a ha)
  have hmaxOne : ∀ (H l : ℕ), 1 ≤ H → 1 ≤ l → ∀ t ∉ E H,
      maximalWordSumOne σ π H l t ≤ Nr * l * (H : ℝ) ^ (1 / 2 - ε) := fun H l hH hl t ht => by
    rw [maximalWordSumOne_eq]
    exact woMax_le (by positivity) fun a ha =>
      hbound H l hH hl t ht a (woFamilyOne_admissible a ha)
  have hTwo : ∀ l, ∀ a ∈ woFamilyTwo σ π l, ∀ j, ‖a j‖ ≤ 1 := fun l a ha =>
    (woFamilyTwo_admissible a ha).1
  have hOne : ∀ l, ∀ a ∈ woFamilyOne σ π l, ∀ j, ‖a j‖ ≤ 1 := fun l a ha =>
    (woFamilyOne_admissible a ha).1
  have hmom : ∀ (s : ℝ), 0 < s → s < 2 → ∀ l : ℕ, 1 ≤ l → ∀ η : ℝ, 0 < η →
      η ≤ (1 - s / 2) * δ / 2 → ∀ H : ℕ, 2 ≤ H →
      (∫ t, (maximalWordSumTwo σ π H l t) ^ s ∂circleHaar) ≤
        ((Nr * l) ^ s + C + (8 * (d ^ 2 * (woWindows b l).card ^ 2) + 128 * l ^ 2) *
          (4 / (η * Real.log 2)) ^ 2 * (4 * D) ^ (1 + η)) *
          (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) ∧
      (∫ t, (maximalWordSumOne σ π H l t) ^ s ∂circleHaar) ≤
        ((Nr * l) ^ s + C + (8 * (d ^ 2 * (woWindows b l).card ^ 2) + 128 * l ^ 2) *
          (4 / (η * Real.log 2)) ^ 2 * (4 * D) ^ (1 + η)) *
          (H : ℝ) ^ (s / 2 - maximalMomentSaving ε δ s) := by
    intro s hs hs2 l hl η hη hηs H hH
    have hH1 : 1 ≤ H := by omega
    rw [maximalWordSumTwo_eq, maximalWordSumOne_eq]
    exact ⟨effWd_moments woFamilyTwo_admissible hB0 hB hD1 hκ2 hε0 hδ0 hCe (by positivity)
        hs hs2 hη hηs hH1 (hEm H) (hEb H hH1)
        (fun t ht => by rw [← maximalWordSumTwo_eq]; exact hmaxTwo H l hH1 hl t ht),
      effWd_moments woFamilyOne_admissible hB0 hB hD1 hκ2 hε0 hδ0 hCe (by positivity)
        hs hs2 hη hηs hH1 (hEm H) (hEb H hH1)
        (fun t ht => by rw [← maximalWordSumOne_eq]; exact hmaxOne H l hH1 hl t ht)⟩
  refine ⟨{
    epsilon := ε
    delta := δ
    exceptionalConstant := C
    widthConstant := fun l => Nr * l
    exceptionalSet := E
    epsilon_pos := hε0
    delta_pos := hδ0
    delta_lt_one := hδ1
    exceptionalConstant_nonneg := hCe
    widthConstant_nonneg := fun l => by positivity
    maximal_continuous_two := fun H l => by
      rw [maximalWordSumTwo_eq]; exact continuous_woMax (hTwo l) H
    maximal_continuous_one := fun H l => by
      rw [maximalWordSumOne_eq]; exact continuous_woMax (hOne l) H
    exceptional_measurable := hEm
    exceptional_bound := fun H hH => hEb H (by omega)
    maximal_bound_two := fun H l hH hl t ht => hmaxTwo H l (by omega) hl t ht
    maximal_bound_one := fun H l hH hl t ht => hmaxOne H l (by omega) hl t ht
    interval_bound_two := fun H l hH hl t ht x hx a F hF => by
      rw [norm_cylinderSumTwo]
      exact hbound H l (by omega) hl t ht _ (woCoeffTwo_admissible hx a hF)
    interval_bound_one := fun H l hH hl t ht x hx a F hF => by
      rw [norm_cylinderSumOne]
      exact hbound H l (by omega) hl t ht _ (woCoeffOne_admissible hx a hF)
    moments := fun s hs hs2 l hl => by
      have hη : 0 < (1 - s / 2) * δ / 2 := by
        have : 0 < 1 - s / 2 := by linarith
        positivity
      refine ⟨_, ?_, fun H hH => ⟨?_, ?_, hmom s hs hs2 l hl _ hη le_rfl H hH⟩⟩
      · have : (0 : ℝ) ≤ 4 * D := by linarith
        positivity
      · rw [maximalWordSumTwo_eq]; exact woMax_rpow_integrable (hTwo l) H hs
      · rw [maximalWordSumOne_eq]; exact woMax_rpow_integrable (hOne l) H hs
    carrier := woCarrier E
    carrier_measurable := measurableSet_woCarrier E
    carrier_dimension := dimH_woCarrier hEm hCe hδ1 hEb
    carrier_null := circleHaar_woCarrier hEm hCe hδ0 hEb
    carrier_two := wo_carrier_two hε0 hNr0 hbound
    carrier_one := wo_carrier_one hε0 hNr0 hbound }, rfl, rfl, rfl, fun l => rfl, hmom⟩

/-! ### The rational data -/

section Casts

variable {b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (c : EffCert d)

theorem effWd_eps_cast : (((effWord σ π c).epsilon : ℚ) : ℝ) =
    (c.gamma : ℝ) / (4 * (effLen σ 1 : ℝ)) := by
  simp only [effWord]; push_cast; rfl

theorem effWd_delta_cast : (((effWord σ π c).delta : ℚ) : ℝ) =
    min (1 / 2) ((c.rate : ℝ) / (effLen σ 1 : ℝ)) := by
  simp only [effWord, effWdDelta]; push_cast; rfl

theorem effWd_D_cast : ((effWdD σ π c : ℚ) : ℝ) =
    (effWdOut σ π c.B : ℝ) * (effLen σ c.B : ℝ) ^ 2 * (effLen σ 1 : ℝ) ^ 2 := by
  simp only [effWdD]; push_cast; rfl

theorem effWd_M_cast : ((effWdM σ π c : ℚ) : ℝ) =
    6 * ((effLen σ 1 : ℝ) * d * (effWdOut σ π c.B : ℝ) + 2 * d * (effLen σ 1 : ℝ) ^ 2 +
      2 * (effLen σ 1 : ℝ) + (effWdOut σ π c.B : ℝ)) + 10 := by
  simp only [effWdM]; push_cast; rfl

theorem effWd_width_cast (l : ℕ) : (((effWord σ π c).width l : ℚ) : ℝ) =
    ((effWdM σ π c : ℝ) * max (c.const σ : ℝ) 1 * (8 / (c.gamma : ℝ)) ^ 2 * (effWdD σ π c : ℝ) +
      2) * l := by
  simp only [effWord, effWdN]; push_cast; rfl

theorem effWd_moment_cast (s₀ : ℚ) (l : ℕ) : (((effWord σ π c).moment s₀ l : ℚ) : ℝ) =
    (1 + (((effWord σ π c).width l : ℚ) : ℝ)) ^ 2 + (c.const σ : ℝ) +
      (8 * ((d : ℝ) ^ 2 * (((b + 1) ^ l : ℕ) : ℝ) ^ 2) + 128 * (l : ℝ) ^ 2) *
        (8 / ((1 - (s₀ : ℝ) / 2) * (((effWord σ π c).delta : ℚ) : ℝ) / 2)) ^ 2 *
        (4 * (effWdD σ π c : ℝ)) ^ 2 := by
  simp only [effWord, effWdSecond]; push_cast; rfl

end Casts

set_option linter.unusedVariables false in
/-- Paper: e:effective. The word estimates, the strict maximal moments and the common carrier
for a nontrivial word output, with the computable rational data `effWord σ π c`. -/
theorem effWord_sound {b : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (π : WordOutput d b) (hπ : NontrivialOutput π)
    (c : EffCert d) (hB : effAux σ c.B = true)
    (h : (EffBase.line fun k => (outputWord σ π c.B k).length).Products σ θ (c.const σ) c.rate
      c.gamma) :
    EffWordBound σ θ π (effWord σ π c) := by
  obtain ⟨hd, hB1, hBmem, -⟩ := effMom_aux hB
  have hB0 : 0 < c.B := hB1
  obtain ⟨hθ1, v, hv, heig⟩ := hθ
  have hθ0 : 0 < θ := by linarith
  have hlog : 0 < Real.log θ := Real.log_pos hθ1
  have hP : EffProducts circleHaar (fun (t : FrequencyCircle) i =>
      (outputWord σ π c.B i).length • t) σ θ (c.const σ) c.rate c.gamma := h
  have hγ : (0 : ℝ) < c.gamma := hP.2.2.1
  have hr : (0 : ℝ) < c.rate := hP.2.1
  have hθΛ : θ ≤ (effLen σ 1 : ℝ) := by simpa using effMom_pow_le_effLen hv heig hd 1
  have hR1 : (1 : ℝ) ≤ effLen σ c.B := effMom_one_le_effLen hBmem hd
  have hL₀1 : (1 : ℝ) ≤ effWdOut σ π c.B := effWd_one_le_out hBmem hπ hd
  have hlogΛ : Real.log θ ≤ effLen σ 1 := by
    have := Real.log_le_sub_one_of_pos hθ0; linarith
  obtain ⟨κ, hκ⟩ := effWd_level hθ1 hR1 hL₀1 hθΛ
    (fun j k => effWd_length_bounds hv heig hBmem hπ j k)
  rw [← effWd_D_cast] at hκ
  have hD1 : (1 : ℝ) ≤ (effWdD σ π c : ℝ) := by
    rw [effWd_D_cast]
    have h1 : (1 : ℝ) ≤ (effLen σ c.B : ℝ) ^ 2 := one_le_pow₀ hR1
    have h2 : (1 : ℝ) ≤ (effLen σ 1 : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hM0 : (0 : ℝ) ≤ (effWdM σ π c : ℝ) := by rw [effWd_M_cast]; positivity
  have hMb : ∀ (K l : ℕ) (Γ : ℝ) (t : FrequencyCircle) (g : List (Fin b) → ℂ), 1 ≤ K →
      1 ≤ l → 1 ≤ Γ → WoLocal l g →
      (∀ i m : ℕ, i + m ≤ K → frobeniusNorm (additiveFourierProduct σ m
        ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π c.B k).length • t))) ≤ Γ) →
      ∀ V ∈ outputLanguage σ π, (∀ c', V.length ≤ (outputWord σ π (c.B + K) c').length) →
        ‖woSum g (fourier 1 t) V‖ ≤ (effWdM σ π c : ℝ) * l * K ^ 2 * Γ := by
    intro K l Γ t g hK hl hΓ1 hg hΓ V hV hlen
    have := effWd_factor_bound hB0 hBmem K l Γ t g hK hl hΓ1 hg hΓ V hV hlen
    rwa [effWd_effLen_one, effWd_out_eq, ← effWd_M_cast] at this
  have hΛ0 : (0 : ℝ) < effLen σ 1 := by linarith
  have hε0 : (0 : ℝ) < (effWord σ π c).epsilon := by
    rw [effWd_eps_cast]; exact div_pos hγ (by linarith)
  have hε1 : (((effWord σ π c).epsilon : ℚ) : ℝ) ≤ (c.gamma : ℝ) / (4 * Real.log θ) := by
    rw [effWd_eps_cast]; gcongr
  have hδ0 : (0 : ℝ) < (effWord σ π c).delta := by
    rw [effWd_delta_cast]; exact lt_min (by norm_num) (div_pos hr hΛ0)
  have hδ1 : (((effWord σ π c).delta : ℚ) : ℝ) < 1 := by
    rw [effWd_delta_cast]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hδ2 : (((effWord σ π c).delta : ℚ) : ℝ) ≤ 1 / 2 := by
    rw [effWd_delta_cast]; exact min_le_left _ _
  have hδr : (((effWord σ π c).delta : ℚ) : ℝ) ≤ (c.rate : ℝ) / Real.log θ := by
    rw [effWd_delta_cast]; refine (min_le_right _ _).trans ?_; gcongr
  obtain ⟨W, hWε, hWδ, hWC, hWw, hmom⟩ := effWd_main hθ1 hB0 hBmem hD1 hκ hM0 hMb hP hε0 hε1
    hδ0 hδ1 hδr
  refine ⟨W, hWε, hWδ, hWC, fun l => by rw [hWw, effWd_width_cast], ?_⟩
  intro s₀ hs₀ s hs hss₀ l hl
  have hs₀2 : (s₀ : ℝ) < 2 := by exact_mod_cast hs₀
  have hs2 : s < 2 := by linarith
  set δ : ℝ := (((effWord σ π c).delta : ℚ) : ℝ) with hδdef
  set η₀ : ℝ := (1 - (s₀ : ℝ) / 2) * δ / 2 with hη₀
  have hη₀0 : 0 < η₀ := by
    have : 0 < 1 - (s₀ : ℝ) / 2 := by linarith
    positivity
  have hη₀1 : η₀ ≤ 1 := by
    have h0 : 0 ≤ 1 - (s₀ : ℝ) / 2 := by linarith
    have h1 : 1 - (s₀ : ℝ) / 2 ≤ 1 := by linarith
    have : (1 - (s₀ : ℝ) / 2) * δ ≤ 1 * 1 := by
      gcongr
    rw [hη₀]; linarith
  have hη₀s : η₀ ≤ (1 - s / 2) * δ / 2 := by
    rw [hη₀]; gcongr
  have hC₂ := effWd_second_const_le (d := d) (b := b) l hD1 hη₀0 hη₀1
  have hW0 : (0 : ℝ) ≤ (((effWord σ π c).width l : ℚ) : ℝ) := by
    rw [effWd_width_cast, ← hWw]; exact W.widthConstant_nonneg l
  have hWs := effWd_rpow_le_sq hW0 hs hs2.le
  have hC : (0 : ℝ) < c.const σ := hP.1
  have hmom0 : (0 : ℝ) ≤ (((effWord σ π c).moment s₀ l : ℚ) : ℝ) := by
    rw [effWd_moment_cast]
    have h4 : (0 : ℝ) ≤ 4 * (effWdD σ π c : ℝ) := by linarith
    have h5 : (0 : ℝ) ≤ (8 * ((d : ℝ) ^ 2 * (((b + 1) ^ l : ℕ) : ℝ) ^ 2) + 128 * (l : ℝ) ^ 2) *
        (8 / ((1 - (s₀ : ℝ) / 2) * (((effWord σ π c).delta : ℚ) : ℝ) / 2)) ^ 2 *
        (4 * (effWdD σ π c : ℝ)) ^ 2 := by positivity
    have h6 := sq_nonneg (1 + (((effWord σ π c).width l : ℚ) : ℝ))
    linarith
  refine ⟨hmom0, fun H hH => ?_⟩
  obtain ⟨h1, h2⟩ := hmom s hs hs2 l hl η₀ hη₀0 hη₀s H hH
  rw [← effWd_width_cast, ← hWε, ← hWδ] at h1 h2
  rw [← hWε, ← hWδ]
  have hle : ((((effWord σ π c).width l : ℚ) : ℝ)) ^ s + (c.const σ : ℝ) +
      (8 * (d ^ 2 * ((woWindows b l).card : ℝ) ^ 2) + 128 * (l : ℝ) ^ 2) *
        (4 / (η₀ * Real.log 2)) ^ 2 * (4 * (effWdD σ π c : ℝ)) ^ (1 + η₀) ≤
      (((effWord σ π c).moment s₀ l : ℚ) : ℝ) := by
    rw [effWd_moment_cast, ← hδdef, ← hη₀]; linarith
  have hHp : (0 : ℝ) ≤ (H : ℝ) ^ (s / 2 - maximalMomentSaving W.epsilon W.delta s) := by
    positivity
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle hHp),
    h2.trans (mul_le_mul_of_nonneg_right hle hHp)⟩

end GelfondSarnak.Spectral
