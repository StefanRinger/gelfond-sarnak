import GelfondSarnak.Effective.MomentBound

/-!
# Effective savings: lengths, levels and factors of the output words

Paper: e:effective (word estimates). `wo_length_bounds`, `wo_level` and `wo_factor_bound` with
explicit constants: with `R = effLen σ B`, `L₀` the total length of the output words of level `B`
and `Λ = effLen σ 1 ≥ θ`, the output words of level `B + j` have lengths between `θ^j / R` and
`L₀ R θ^j`, and the level `κ H` can be chosen with the length constant `D = L₀ R² Λ²`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {d b : ℕ}

theorem effWd_weighted_const {A : Type*} (x : ℝ) (w : List A) :
    weightedWordLength (fun _ => x) w = x * w.length := by
  induction w with
  | nil => simp [weightedWordLength]
  | cons a w ih => rw [weightedWordLength, ih, List.length_cons]; push_cast; ring

theorem effWd_out_le (σ : Substitution (Fin d)) (π : WordOutput d b) (B : ℕ) (k : Fin d) :
    ((outputWord σ π B k).length : ℝ) ≤ effWdOut σ π B := by
  unfold effWdOut
  push_cast
  exact Finset.single_le_sum (f := fun k => ((outputWord σ π B k).length : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ k)

theorem effWd_one_le_out {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ}
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) (hπ : NontrivialOutput π) (hd : 0 < d) :
    (1 : ℝ) ≤ effWdOut σ π B := by
  have h1 := wo_output_pos (σ := σ) (π := π) hB hπ ⟨0, hd⟩
  have h2 : (1 : ℝ) ≤ ((outputWord σ π B ⟨0, hd⟩).length : ℝ) := by exact_mod_cast h1
  exact h2.trans (effWd_out_le σ π B _)

/-- Paper: e:effective. Two-sided bounds of the output lengths with explicit constants. -/
theorem effWd_length_bounds {σ : Substitution (Fin d)} {θ : ℝ} {v : Fin d → ℝ}
    (hv : ∀ i, 0 < v i) (heig : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v)
    {π : WordOutput d b} {B : ℕ} (hB : ∀ c i, i ∈ iterateSubstitution σ B c)
    (hπ : NontrivialOutput π) (j : ℕ) (c : Fin d) :
    θ ^ j ≤ (effLen σ B : ℝ) * ((outputWord σ π (B + j) c).length : ℝ) ∧
      ((outputWord σ π (B + j) c).length : ℝ) ≤
        (effWdOut σ π B : ℝ) * (effLen σ B : ℝ) * θ ^ j := by
  have hlen : ((outputWord σ π (B + j) c).length : ℝ) =
      weightedWordLength (fun k => ((outputWord σ π B k).length : ℝ))
        (iterateSubstitution σ j c) := by
    rw [outputWord_add, wo_length_flatMap]
  have hR : (1 : ℝ) ≤ effLen σ B := effMom_one_le_effLen hB c.pos
  have hlow : ((iterateSubstitution σ j c).length : ℝ) ≤
      ((outputWord σ π (B + j) c).length : ℝ) := by
    rw [hlen]
    have := wo_weighted_mono (v := fun _ => (1 : ℝ))
      (v' := fun k => ((outputWord σ π B k).length : ℝ)) (fun k => by
        have h1 := wo_output_pos (σ := σ) (π := π) hB hπ k
        show (1 : ℝ) ≤ _
        exact_mod_cast h1) (iterateSubstitution σ j c)
    rw [effWd_weighted_const] at this
    linarith
  have hup : ((outputWord σ π (B + j) c).length : ℝ) ≤
      (effWdOut σ π B : ℝ) * ((iterateSubstitution σ j c).length : ℝ) := by
    rw [hlen]
    have := wo_weighted_mono (v := fun k => ((outputWord σ π B k).length : ℝ))
      (v' := fun _ => (effWdOut σ π B : ℝ)) (fun k => effWd_out_le σ π B k)
      (iterateSubstitution σ j c)
    rwa [effWd_weighted_const] at this
  constructor
  · calc θ ^ j ≤ (effLen σ B : ℝ) * ((iterateSubstitution σ j c).length : ℝ) :=
          effMom_pow_le hv heig hB j c
      _ ≤ _ := by gcongr
  · calc _ ≤ _ := hup
      _ ≤ (effWdOut σ π B : ℝ) * ((effLen σ B : ℝ) * θ ^ j) := by
          gcongr; exact effMom_len_le hv heig hB j c
      _ = _ := by ring

/-- Paper: e:effective. The level of a length, with the explicit length constant
`D = L₀ R² Λ²`. -/
theorem effWd_level {σ : Substitution (Fin d)} {θ : ℝ} (hθ1 : 1 < θ) {π : WordOutput d b}
    {B : ℕ} {R L₀ Λ : ℝ} (hR : 1 ≤ R) (hL₀ : 1 ≤ L₀) (hΛ : θ ≤ Λ)
    (hlen : ∀ j c, θ ^ j ≤ R * ((outputWord σ π (B + j) c).length : ℝ) ∧
      ((outputWord σ π (B + j) c).length : ℝ) ≤ L₀ * R * θ ^ j) :
    ∃ κ : ℕ → ℕ, ∀ H : ℕ, 1 ≤ H → 1 ≤ κ H ∧
      (∀ c, H ≤ (outputWord σ π (B + κ H) c).length) ∧
      (∀ c, ((outputWord σ π (B + κ H) c).length : ℝ) ≤ L₀ * R ^ 2 * Λ ^ 2 * H) ∧
      θ ^ κ H ≤ L₀ * R ^ 2 * Λ ^ 2 * H ∧ (H : ℝ) ≤ θ ^ κ H := by
  have hθ0 : 0 < θ := one_pos.trans hθ1
  have hlog : 0 < Real.log θ := Real.log_pos hθ1
  have hθpow : ∀ n : ℕ, θ ^ n = Real.exp (n * Real.log θ) := fun n => by
    rw [← Real.log_pow, Real.exp_log (pow_pos hθ0 n)]
  have hR0 : 0 < R := by linarith
  refine ⟨fun H => ⌈Real.log (R * H) / Real.log θ⌉₊ + 1, fun H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hCH : 1 ≤ R * H := by nlinarith
  have hCH0 : 0 < R * H := by linarith
  set κ : ℕ := ⌈Real.log (R * H) / Real.log θ⌉₊ + 1 with hκ
  have hq : 0 ≤ Real.log (R * H) / Real.log θ := div_nonneg (Real.log_nonneg hCH) hlog.le
  have hlow : R * H ≤ θ ^ κ := by
    rw [hθpow, ← Real.log_le_iff_le_exp hCH0, ← div_le_iff₀ hlog, hκ]
    push_cast
    linarith [Nat.le_ceil (Real.log (R * H) / Real.log θ)]
  have hup : θ ^ κ ≤ R * θ ^ 2 * H := by
    have h1 : (κ : ℝ) * Real.log θ ≤ Real.log (R * H) + 2 * Real.log θ := by
      have h2 := Nat.ceil_lt_add_one hq
      have h3 : (κ : ℝ) ≤ Real.log (R * H) / Real.log θ + 2 := by
        rw [hκ]; push_cast; linarith
      calc (κ : ℝ) * Real.log θ ≤ (Real.log (R * H) / Real.log θ + 2) * Real.log θ := by gcongr
        _ = _ := by field_simp
    calc θ ^ κ = Real.exp (κ * Real.log θ) := hθpow κ
      _ ≤ Real.exp (Real.log (R * H) + 2 * Real.log θ) := Real.exp_le_exp.mpr h1
      _ = R * H * θ ^ 2 := by
          rw [Real.exp_add, Real.exp_log hCH0, hθpow 2]; norm_num
      _ = _ := by ring
  have hRR : R ≤ R ^ 2 := by nlinarith
  have hθΛ : θ ^ 2 ≤ Λ ^ 2 := by gcongr
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hkey : R * θ ^ 2 * H ≤ L₀ * R ^ 2 * Λ ^ 2 * H := by
    have : R * θ ^ 2 ≤ L₀ * R ^ 2 * Λ ^ 2 := by
      calc R * θ ^ 2 ≤ 1 * R ^ 2 * Λ ^ 2 := by rw [one_mul]; gcongr
        _ ≤ _ := by gcongr
    gcongr
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), fun c => ?_, fun c => ?_, hup.trans hkey, ?_⟩
  · have h1 := (hlen κ c).1
    have h2 : R * H ≤ R * ((outputWord σ π (B + κ) c).length : ℝ) := hlow.trans h1
    have h3 : (H : ℝ) ≤ ((outputWord σ π (B + κ) c).length : ℝ) := le_of_mul_le_mul_left h2 hR0
    exact_mod_cast h3
  · refine (hlen κ c).2.trans ?_
    calc L₀ * R * θ ^ κ ≤ L₀ * R * (R * θ ^ 2 * H) := by gcongr
      _ = L₀ * R ^ 2 * θ ^ 2 * H := by ring
      _ ≤ _ := by gcongr
  · calc (H : ℝ) = 1 * H := (one_mul _).symm
      _ ≤ R * H := by gcongr
      _ ≤ θ ^ κ := hlow

/-- Paper: e:effective. `wo_factor_bound` with the explicit constant
`M = 6 (L d L₀ + 2 d L² + 2 L + L₀) + 10`, `L = Σ |σ(c)|`, `L₀ = Σ |π σ^B(c)|`. -/
theorem effWd_factor_bound {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B)
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) (K l : ℕ) (Γ : ℝ) (t : FrequencyCircle)
    (g : List (Fin b) → ℂ) (hK : 1 ≤ K) (hl : 1 ≤ l) (hΓ1 : 1 ≤ Γ) (hg : WoLocal l g)
    (hΓ : ∀ i m : ℕ, i + m ≤ K → frobeniusNorm (additiveFourierProduct σ m
        ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤ Γ)
    (V : List (Fin b)) (hV : V ∈ outputLanguage σ π)
    (hlen : ∀ c, V.length ≤ (outputWord σ π (B + K) c).length) :
    ‖woSum g (fourier 1 t) V‖ ≤
      (6 * ((∑ c, ((σ c).length : ℝ)) * d * (∑ c, ((outputWord σ π B c).length : ℝ)) +
        2 * d * (∑ c, ((σ c).length : ℝ)) ^ 2 + 2 * (∑ c, ((σ c).length : ℝ)) +
        (∑ c, ((outputWord σ π B c).length : ℝ))) + 10) * l * K ^ 2 * Γ := by
  set L : ℝ := ∑ c, ((σ c).length : ℝ) with hLdef
  set L₀ : ℝ := ∑ c, ((outputWord σ π B c).length : ℝ) with hL₀def
  have hL : ∀ c, ((σ c).length : ℝ) ≤ L := fun c =>
    Finset.single_le_sum (f := fun c => ((σ c).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  have hL₀ : ∀ c, ((outputWord σ π B c).length : ℝ) ≤ L₀ := fun c =>
    Finset.single_le_sum (f := fun c => ((outputWord σ π B c).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hL₀0 : 0 ≤ L₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set Q : ℝ := K * (L * (d * (Γ * (L₀ + K * (2 * l * L))) + 2 * l)) + L₀ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set X : ℝ := l * K ^ 2 * Γ with hX
  have hKK : (K : ℝ) ≤ K ^ 2 := by nlinarith
  have hK2 : (1 : ℝ) ≤ K ^ 2 := by nlinarith
  have hXl : (l : ℝ) ≤ X := by
    calc (l : ℝ) = l * 1 * 1 := by ring
      _ ≤ X := by rw [hX]; gcongr
  have hX1 : 1 ≤ X := hl'.trans hXl
  have hQX : Q ≤ (L * d * L₀ + 2 * d * L ^ 2 + 2 * L + L₀) * X := by
    have e1 : (K : ℝ) * Γ ≤ X := by
      calc (K : ℝ) * Γ = 1 * K * Γ := by ring
        _ ≤ X := by rw [hX]; gcongr
    have e2 : (K : ℝ) * l ≤ X := by
      calc (K : ℝ) * l = l * K * 1 := by ring
        _ ≤ X := by rw [hX]; gcongr
    calc Q = L * d * L₀ * (K * Γ) + 2 * d * L ^ 2 * X + 2 * L * (K * l) + L₀ * 1 := by
          rw [hQ, hX]; ring
      _ ≤ L * d * L₀ * X + 2 * d * L ^ 2 * X + 2 * L * X + L₀ * X := by gcongr
      _ = _ := by ring
  have hfin : ‖woSum g (fourier 1 t) V‖ ≤ 6 * Q + 10 * l := by
    by_cases hne : V = []
    · subst hne
      simp only [woSum, norm_zero]
      positivity
    obtain ⟨c, c', hcc⟩ := wo_language_pair hB0 hB hV hne hlen
    have hpre : ∀ k P, P <+: outputWord σ π (B + K) k → ‖woSum g (fourier 1 t) P‖ ≤ Q :=
      fun k P hP => wo_prefix_word hg hL hL₀ hΓ K le_rfl k P hP
    have hpair : ∀ P, P <+: outputWord σ π (B + K) c ++ outputWord σ π (B + K) c' →
        ‖woSum g (fourier 1 t) P‖ ≤ 3 * Q + 4 * l := fun P hP => by
      have := woSum_prefix_flatMap hg hz (outputWord σ π (B + K))
        (fun k => hpre k _ (List.prefix_refl _)) hQ0 hpre [c, c'] P (by simpa using hP)
      simp only [List.length_cons, List.length_nil] at this
      push_cast at this
      linarith
    have := woSum_infix hg hz hpair hcc
    linarith
  calc ‖woSum g (fourier 1 t) V‖ ≤ 6 * Q + 10 * l := hfin
    _ ≤ 6 * ((L * d * L₀ + 2 * d * L ^ 2 + 2 * L + L₀) * X) + 10 * X := by gcongr
    _ = _ := by rw [hX]; ring

/-- The sum of the image lengths is `effLen σ 1`. -/
theorem effWd_effLen_one (σ : Substitution (Fin d)) :
    (∑ c, ((σ c).length : ℝ)) = effLen σ 1 := by
  rw [effMom_effLen, iterateSubstitution_one]

theorem effWd_out_eq (σ : Substitution (Fin d)) (π : WordOutput d b) (B : ℕ) :
    (∑ c, ((outputWord σ π B c).length : ℝ)) = effWdOut σ π B := by
  unfold effWdOut; push_cast; rfl

end GelfondSarnak.Spectral
