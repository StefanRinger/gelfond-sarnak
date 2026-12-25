import GelfondSarnak.Effective.WordBoundLevel

/-!
# Effective savings: the pointwise word estimate with explicit constants

Paper: e:effective (word estimates), following `wo_pointwise` (e:word-transfer). From the explicit
product bounds on the line of the output lengths, one exceptional set for every length `H`, of
measure at most `C H^{-δ}`, outside of which all admissible exponential sums of length `H` are at
most `(M max(C,1) (8/γ)² D + 2) l H^{1/2 - ε}`, for all `0 < ε ≤ γ / (4 log θ)` and
`δ ≤ rate / log θ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d b : ℕ}

/-- Paper: e:effective. The pointwise word estimate outside one exceptional set, with explicit
constants. -/
theorem effWd_pointwise {σ : Substitution (Fin d)} {θ : ℝ} (hθ1 : 1 < θ) {π : WordOutput d b}
    {B : ℕ} {κ : ℕ → ℕ} {D : ℝ} (hD1 : 1 ≤ D)
    (hκ : ∀ H : ℕ, 1 ≤ H → 1 ≤ κ H ∧ (∀ c, H ≤ (outputWord σ π (B + κ H) c).length) ∧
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
    {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ γ / (4 * Real.log θ)) (hδ : δ ≤ r / Real.log θ) :
    ∃ E : ℕ → Set FrequencyCircle, (∀ H, MeasurableSet (E H)) ∧
      (∀ H : ℕ, 1 ≤ H → circleHaar (E H) ≤ ENNReal.ofReal (C * (H : ℝ) ^ (-δ))) ∧
      ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E H, ∀ a, WoAdmissible (outputLanguage σ π) l a →
        ‖∑ j ∈ Finset.range H, a j * (fourier 1 t : ℂ) ^ j‖ ≤
          (M * max C 1 * (8 / γ) ^ 2 * D + 2) * l * (H : ℝ) ^ (1 / 2 - ε) := by
  obtain ⟨hC, hr, hγ, hγθ, hK⟩ := hP
  have hθ0 : 0 < θ := one_pos.trans hθ1
  have hlog : 0 < Real.log θ := Real.log_pos hθ1
  have hexp : ∀ (s : ℝ) (n : ℕ), Real.exp (s * n) = (θ ^ n) ^ (s / Real.log θ) := fun s n => by
    rw [Real.rpow_def_of_pos (pow_pos hθ0 n), Real.log_pow]
    congr 1
    field_simp
  have hD0 : 0 < D := by linarith
  set ω : ℝ := Real.log θ / 2 - γ with hωdef
  have hω : 0 ≤ ω := by rw [hωdef]; linarith
  choose! E hEm hEb hEt using hK
  set η : ℝ := γ / (4 * Real.log θ) with hη
  set ρ : ℝ := 1 / 2 - 2 * η with hρ
  have hη0 : 0 < η := by positivity
  have hηlog : η * Real.log θ = γ / 4 := by rw [hη]; field_simp
  have hη16 : η ≤ 1 / 16 := by
    rw [hη, div_le_iff₀ (by positivity)]; linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hρlog : (γ / 2 + ω) / Real.log θ = ρ := by
    rw [div_eq_iff hlog.ne', hρ, hωdef, sub_mul, mul_assoc, hηlog]; ring
  set C' : ℝ := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set N : ℝ := M * C' * (8 / γ) ^ 2 * D with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨fun H => if 1 ≤ H then E (κ H) else ∅, ?_, ?_, ?_⟩
  · intro H
    by_cases hH : 1 ≤ H
    · simp only [hH, ite_true]; exact hEm _ (hκ H hH).1
    · simp only [hH, ite_false]; exact MeasurableSet.empty
  · intro H hH
    simp only [hH, ite_true]
    obtain ⟨h1, -, -, h5⟩ := hκ H hH
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hH0 : (0 : ℝ) < H := by linarith
    refine (hEb _ h1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [hexp, neg_div]
    have hq : 0 < r / Real.log θ := div_pos hr hlog
    calc (θ ^ κ H) ^ (-(r / Real.log θ)) ≤ (H : ℝ) ^ (-(r / Real.log θ)) :=
          Real.rpow_le_rpow_of_nonpos hH0 h5 (by linarith)
      _ ≤ (H : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  · intro H l hH hl t ht a hcad
    simp only [hH, ite_true] at ht
    obtain ⟨h1, h2, h4, -⟩ := hκ H hH
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hH0 : (0 : ℝ) < H := by linarith
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
    obtain ⟨V, hV, hVH, g, hg, hcomp⟩ := hcad.2 H
    set Γ : ℝ := C' * Real.exp ((γ / 2 + ω) * κ H) with hΓ
    have hΓ1 : 1 ≤ Γ := by
      have : 1 ≤ Real.exp ((γ / 2 + ω) * κ H) := Real.one_le_exp (by positivity)
      rw [hΓ]; nlinarith
    have hfac := hM (κ H) l Γ t g h1 hl hΓ1 hg (fun i m him => by
      refine (hEt _ h1 t ht i m him).trans ?_
      have hm : (m : ℝ) ≤ κ H := by exact_mod_cast (by omega : m ≤ κ H)
      calc C * Real.exp (γ / 2 * κ H) * Real.exp (ω * m)
          ≤ C' * Real.exp (γ / 2 * κ H) * Real.exp (ω * κ H) := by
            gcongr; exact le_max_left _ _
        _ = Γ := by rw [hΓ, mul_assoc, ← Real.exp_add]; ring_nf) V hV
      (fun c => by rw [hVH]; exact h2 c)
    have hDH : 0 < D * H := by positivity
    have hκb : (κ H : ℝ) ≤ 8 / γ * (D * H) ^ (η / 2) := by
      have h6 : (κ H : ℝ) * Real.log θ ≤ Real.log (D * H) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hθ0 _) h4
      have h7 := Real.log_le_rpow_div hDH.le (half_pos hη0)
      have h8 : (κ H : ℝ) ≤ ((D * H) ^ (η / 2) / (η / 2)) / Real.log θ := by
        rw [le_div_iff₀ hlog]; linarith
      refine h8.trans (le_of_eq ?_)
      rw [div_div, show η / 2 * Real.log θ = γ / 8 by linarith]
      field_simp
    have hκ2 : (κ H : ℝ) ^ 2 ≤ (8 / γ) ^ 2 * (D * H) ^ η := by
      calc (κ H : ℝ) ^ 2 ≤ (8 / γ * (D * H) ^ (η / 2)) ^ 2 := by gcongr
        _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast ((D * H) ^ (η / 2)), ← Real.rpow_mul hDH.le]
          congr 2
          push_cast
          ring
    have hΓb : Γ ≤ C' * (D * H) ^ ρ := by
      rw [hΓ, hexp, hρlog]
      gcongr
    have hDρ : D ^ (η + ρ) ≤ D := by
      calc D ^ (η + ρ) ≤ D ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD1 (by rw [hρ]; linarith)
        _ = D := Real.rpow_one D
    have hHρ : (H : ℝ) ^ (η + ρ) ≤ (H : ℝ) ^ (1 / 2 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by rw [hρ]; linarith)
    have hfin : ‖woSum g (fourier 1 t) V‖ ≤ N * l * (H : ℝ) ^ (1 / 2 - ε) := by
      calc _ ≤ M * l * κ H ^ 2 * Γ := hfac
        _ ≤ M * l * ((8 / γ) ^ 2 * (D * H) ^ η) * (C' * (D * H) ^ ρ) := by gcongr
        _ = M * C' * (8 / γ) ^ 2 * l * ((D * H) ^ η * (D * H) ^ ρ) := by ring
        _ = M * C' * (8 / γ) ^ 2 * l * (D ^ (η + ρ) * (H : ℝ) ^ (η + ρ)) := by
            rw [← Real.rpow_add hDH, Real.mul_rpow hD0.le hH0.le]
        _ ≤ M * C' * (8 / γ) ^ 2 * l * (D * (H : ℝ) ^ (1 / 2 - ε)) := by gcongr
        _ = _ := by rw [hN]; ring
    have h9 : 1 ≤ (H : ℝ) ^ (1 / 2 - ε) := Real.one_le_rpow hH1 (by linarith)
    have h10 := norm_add_le (∑ j ∈ Finset.range H, a j * (fourier 1 t : ℂ) ^ j -
      woSum g (fourier 1 t) V) (woSum g (fourier 1 t) V)
    rw [sub_add_cancel] at h10
    have h11 := hcomp (fourier 1 t) hz
    calc _ ≤ 2 * l + N * l * (H : ℝ) ^ (1 / 2 - ε) := by linarith
      _ ≤ 2 * l * (H : ℝ) ^ (1 / 2 - ε) + N * l * (H : ℝ) ^ (1 / 2 - ε) := by
          have h12 : (2 : ℝ) * l * 1 ≤ 2 * l * (H : ℝ) ^ (1 / 2 - ε) := by gcongr
          linarith
      _ = _ := by rw [hN]; ring

end GelfondSarnak.Spectral
