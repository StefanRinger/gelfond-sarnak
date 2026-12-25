import GelfondSarnak.SpectralGap.WordRecurrence
import GelfondSarnak.SpectralGap.WordFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The pointwise word estimate outside one exceptional set

Paper: e:word-transfer. The level `κ H` is chosen so that all words of level `B + κ H` have
length between `H` and `C H`; the exceptional set for `H` is the one of `LineSubproducts` for
`K = κ H`. It does not depend on the cylinder width.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d b : ℕ}

/-- Choice of the level for a given length. -/
theorem wo_level {σ : Substitution (Fin d)} {θ : ℝ} (hθ : IsPositivePerronValue σ θ)
    {π : WordOutput d b} {B : ℕ} (hpos : ∀ c, 0 < (outputWord σ π B c).length) :
    ∃ (κ : ℕ → ℕ) (D : ℝ), 1 ≤ D ∧ ∀ H : ℕ, 1 ≤ H → 1 ≤ κ H ∧
      (∀ c, H ≤ (outputWord σ π (B + κ H) c).length) ∧
      (∀ c, ((outputWord σ π (B + κ H) c).length : ℝ) ≤ D * H) ∧
      θ ^ κ H ≤ D * H ∧ (H : ℝ) ≤ D * θ ^ κ H := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hlen⟩ := wo_length_bounds hθ hpos
  have hθ1 := hθ.1
  have hθ0 : 0 < θ := one_pos.trans hθ1
  have hlog : 0 < Real.log θ := Real.log_pos hθ1
  set C₁ : ℝ := max 1 c₀⁻¹ with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_left _ _
  have hθpow : ∀ n : ℕ, θ ^ n = Real.exp (n * Real.log θ) := fun n => by
    rw [← Real.log_pow, Real.exp_log (pow_pos hθ0 n)]
  refine ⟨fun H => ⌈Real.log (C₁ * H) / Real.log θ⌉₊ + 1,
    max 1 (max (C₁ * θ ^ 2) (C₀ * (C₁ * θ ^ 2))), le_max_left _ _, fun H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hCH : 1 ≤ C₁ * H := by nlinarith
  have hCH0 : 0 < C₁ * H := by linarith
  set κ : ℕ := ⌈Real.log (C₁ * H) / Real.log θ⌉₊ + 1 with hκ
  have hq : 0 ≤ Real.log (C₁ * H) / Real.log θ := div_nonneg (Real.log_nonneg hCH) hlog.le
  have hlow : C₁ * H ≤ θ ^ κ := by
    rw [hθpow, ← Real.log_le_iff_le_exp hCH0, ← div_le_iff₀ hlog, hκ]
    push_cast
    linarith [Nat.le_ceil (Real.log (C₁ * H) / Real.log θ)]
  have hup : θ ^ κ ≤ C₁ * θ ^ 2 * H := by
    have h1 : (κ : ℝ) * Real.log θ ≤ Real.log (C₁ * H) + 2 * Real.log θ := by
      have h2 := Nat.ceil_lt_add_one hq
      have h3 : (κ : ℝ) ≤ Real.log (C₁ * H) / Real.log θ + 2 := by
        rw [hκ]; push_cast; linarith
      calc (κ : ℝ) * Real.log θ ≤ (Real.log (C₁ * H) / Real.log θ + 2) * Real.log θ := by gcongr
        _ = _ := by field_simp
    calc θ ^ κ = Real.exp (κ * Real.log θ) := hθpow κ
      _ ≤ Real.exp (Real.log (C₁ * H) + 2 * Real.log θ) := Real.exp_le_exp.mpr h1
      _ = C₁ * H * θ ^ 2 := by
          rw [Real.exp_add, Real.exp_log hCH0, hθpow 2]; norm_num
      _ = _ := by ring
  have hHle : (H : ℝ) ≤ c₀ * θ ^ κ := by
    have h1 : 1 ≤ c₀ * C₁ := by
      calc (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀.ne').symm
        _ ≤ c₀ * C₁ := by gcongr; exact le_max_right _ _
    calc (H : ℝ) = 1 * H := (one_mul _).symm
      _ ≤ c₀ * C₁ * H := by gcongr
      _ = c₀ * (C₁ * H) := by ring
      _ ≤ _ := by gcongr
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), fun c => ?_, fun c => ?_, ?_, ?_⟩
  · have := hHle.trans (hlen κ c).1
    exact_mod_cast this
  · refine (hlen κ c).2.trans ?_
    calc C₀ * θ ^ κ ≤ C₀ * (C₁ * θ ^ 2 * H) := by gcongr
      _ = C₀ * (C₁ * θ ^ 2) * H := by ring
      _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  · refine hup.trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · calc (H : ℝ) = 1 * H := (one_mul _).symm
      _ ≤ C₁ * H := by gcongr
      _ ≤ θ ^ κ := hlow
      _ = 1 * θ ^ κ := (one_mul _).symm
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- Paper: e:word-transfer. One exceptional set for every width, point, table and position. -/
theorem wo_pointwise {σ : Substitution (Fin d)} {θ : ℝ} (hθ : IsPositivePerronValue σ θ)
    {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B) (hB : ∀ c i, i ∈ iterateSubstitution σ B c)
    (hπ : NontrivialOutput π)
    (hline : LineSubproducts σ θ (fun k => (outputWord σ π B k).length)) :
    ∃ (ε δ Ce M : ℝ) (E : ℕ → Set FrequencyCircle), 0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ Ce ∧
      0 ≤ M ∧ (∀ H, MeasurableSet (E H)) ∧
      (∀ H : ℕ, 1 ≤ H → circleHaar (E H) ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ))) ∧
      ∀ H l : ℕ, 1 ≤ H → 1 ≤ l → ∀ t ∉ E H, ∀ c, WoAdmissible (outputLanguage σ π) l c →
        ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖ ≤ M * l * (H : ℝ) ^ (1 / 2 - ε) := by
  have hpos := wo_output_pos (σ := σ) (π := π) hB hπ
  obtain ⟨κ, D, hD1, hκ⟩ := wo_level hθ hpos
  obtain ⟨M, hM0, hM⟩ := wo_factor_bound (π := π) hB0 hB
  obtain ⟨C, c, a, ω, hC, hc, ha, hω, hsum, hK⟩ := hline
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
  have hρ2 : ρ < 1 / 2 := by rw [hρ, div_lt_iff₀ hlog]; linarith
  set η : ℝ := (1 / 2 - ρ) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set q : ℝ := c / Real.log θ with hq
  have hq0 : 0 < q := div_pos hc hlog
  set C' : ℝ := max C 1 with hC'
  set N : ℝ := M * C' * (2 / (η * Real.log θ)) ^ 2 * D ^ (η + ρ) with hN
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hN0 : 0 ≤ N := by positivity
  refine ⟨η, min (1 / 2) q, C * D ^ q, N + 2, fun H => if 1 ≤ H then E (κ H) else ∅, hη0, ?_,
    lt_min (by norm_num) hq0, (min_le_left _ _).trans_lt (by norm_num), by positivity,
    by positivity, ?_, ?_, ?_⟩
  · rw [hη]; linarith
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
      _ ≤ _ := by
          gcongr
          exact min_le_right _ _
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
    have hfin : ‖woSum g (fourier 1 t) V‖ ≤ N * l * (H : ℝ) ^ (1 / 2 - η) := by
      calc _ ≤ M * l * κ H ^ 2 * Γ := hfac
        _ ≤ M * l * ((2 / (η * Real.log θ)) ^ 2 * (D * H) ^ η) * (C' * (D * H) ^ ρ) := by gcongr
        _ = M * C' * (2 / (η * Real.log θ)) ^ 2 * l * ((D * H) ^ η * (D * H) ^ ρ) := by ring
        _ = M * C' * (2 / (η * Real.log θ)) ^ 2 * l * (D ^ (η + ρ) * (H : ℝ) ^ (1 / 2 - η)) := by
            rw [← Real.rpow_add hDH, Real.mul_rpow hD0.le hH0.le,
              show 1 / 2 - η = η + ρ by rw [hη]; ring]
        _ = _ := by rw [hN]; ring
    have h9 : 1 ≤ (H : ℝ) ^ (1 / 2 - η) := Real.one_le_rpow hH1 (by rw [hη]; linarith)
    have h10 := norm_add_le (∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j -
      woSum g (fourier 1 t) V) (woSum g (fourier 1 t) V)
    rw [sub_add_cancel] at h10
    have h11 := hcomp (fourier 1 t) hz
    calc _ ≤ 2 * l + N * l * (H : ℝ) ^ (1 / 2 - η) := by linarith
      _ ≤ 2 * l * (H : ℝ) ^ (1 / 2 - η) + N * l * (H : ℝ) ^ (1 / 2 - η) := by
          have h12 : (2 : ℝ) * l * 1 ≤ 2 * l * (H : ℝ) ^ (1 / 2 - η) := by gcongr
          linarith
      _ = _ := by ring

end GelfondSarnak.Spectral
