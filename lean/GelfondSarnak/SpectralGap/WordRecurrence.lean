import GelfondSarnak.SpectralGap.WordTower
import GelfondSarnak.Spectral.FrobeniusNormBounds

/-!
# The word recurrence and the bound of all factors

Paper: e:word-recurrence and the two-tile covering of e:word-transfer. If all subproducts of
the Fourier cocycle up to level `K` on the line of the output lengths are at most `Γ`, then every
local sum over a factor of the output language which is not longer than the words of level `K` is
at most `M l K² Γ`, with `M` independent of `l`, of the factor and of the local function.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

variable {d b : ℕ}

theorem wo_mulVec_le (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) {X : ℝ}
    (hX : ∀ k, ‖v k‖ ≤ X) (c : Fin d) : ‖(M *ᵥ v) c‖ ≤ d * (frobeniusNorm M * X) := by
  have he : ∀ k, ‖M c k‖ ≤ frobeniusNorm M := fun k => by
    refine Real.le_sqrt_of_sq_le ?_
    refine (Finset.single_le_sum (f := fun k => ‖M c k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ k, ‖M i k‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  rw [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖M c k * v k‖ ≤ ∑ _k : Fin d, frobeniusNorm M * X :=
        Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (he k) (hX k) (norm_nonneg _) (frobeniusNorm_nonneg M)
    _ = d * (frobeniusNorm M * X) := by simp

section Fixed

variable {σ : Substitution (Fin d)} {π : WordOutput d b} {B K l : ℕ} {g : List (Fin b) → ℂ}
  {t : FrequencyCircle} {Γ L L₀ : ℝ}

/-- Paper: e:word-recurrence, one step. -/
theorem wo_recurrence_step (hg : WoLocal l g) (hL : ∀ c, ((σ c).length : ℝ) ≤ L) (j : ℕ)
    (c : Fin d) :
    ‖woSum g (fourier 1 t) (outputWord σ π (B + (j + 1)) c) -
      (additiveFourierProduct σ 1 ((incidenceTorusAction σ)^[j]
        (fun k => (outputWord σ π B k).length • t)) *ᵥ
        (fun k => woSum g (fourier 1 t) (outputWord σ π (B + j) k))) c‖ ≤ 2 * l * L := by
  have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
  have h := woSum_flatMap hg hz (outputWord σ π (B + j)) (σ c)
  rw [← add_assoc, outputWord_succ]
  have he : (additiveFourierProduct σ 1 ((incidenceTorusAction σ)^[j]
        (fun k => (outputWord σ π B k).length • t)) *ᵥ
        (fun k => woSum g (fourier 1 t) (outputWord σ π (B + j) k))) c =
      ∑ k, wordFourier (fun k => (fourier 1 t : ℂ) ^ (outputWord σ π (B + j) k).length) (σ c) k *
        woSum g (fourier 1 t) (outputWord σ π (B + j) k) := by
    simp only [Matrix.mulVec, dotProduct, additiveFourierProduct, iterateSubstitution_one,
      fourierMatrix, wo_phase]
  rw [he]
  refine h.trans ?_
  gcongr
  exact hL c

/-- Paper: e:word-recurrence, iterated with all subproducts. -/
theorem wo_recurrence (hg : WoLocal l g) (hL : ∀ c, ((σ c).length : ℝ) ≤ L)
    (hL₀ : ∀ c, ((outputWord σ π B c).length : ℝ) ≤ L₀)
    (hΓ : ∀ i m : ℕ, i + m ≤ K → frobeniusNorm (additiveFourierProduct σ m
      ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤ Γ)
    (J m : ℕ) (hJ : J + m ≤ K) (c : Fin d) :
    ‖(additiveFourierProduct σ m ((incidenceTorusAction σ)^[J]
        (fun k => (outputWord σ π B k).length • t)) *ᵥ
        (fun k => woSum g (fourier 1 t) (outputWord σ π (B + J) k))) c‖ ≤
      d * (Γ * (L₀ + J * (2 * l * L))) := by
  have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
  have hL₀0 : 0 ≤ L₀ := (Nat.cast_nonneg _).trans (hL₀ c)
  have hL0 : 0 ≤ L := (Nat.cast_nonneg _).trans (hL c)
  induction J generalizing m with
  | zero =>
    refine (wo_mulVec_le _ _ (X := L₀) (fun k => ?_) c).trans ?_
    · exact (norm_woSum_le hg hz _).trans (hL₀ k)
    · have := hΓ 0 m (by omega)
      simp only [Nat.cast_zero, zero_mul, add_zero]
      gcongr
  | succ J ih =>
    set z₀ : Fin d → FrequencyCircle := fun k => (outputWord σ π B k).length • t with hz₀
    set Y : Fin d → ℂ := fun k => woSum g (fourier 1 t) (outputWord σ π (B + J) k) with hY
    set Y' : Fin d → ℂ := fun k => woSum g (fourier 1 t) (outputWord σ π (B + (J + 1)) k) with hY'
    set D : Fin d → ℂ := Y' - additiveFourierProduct σ 1 ((incidenceTorusAction σ)^[J] z₀) *ᵥ Y
      with hD
    have hDb : ∀ k, ‖D k‖ ≤ 2 * l * L := fun k => wo_recurrence_step hg hL J k
    have hsplit : additiveFourierProduct σ m ((incidenceTorusAction σ)^[J + 1] z₀) *ᵥ Y' =
        additiveFourierProduct σ (1 + m) ((incidenceTorusAction σ)^[J] z₀) *ᵥ Y +
          additiveFourierProduct σ m ((incidenceTorusAction σ)^[J + 1] z₀) *ᵥ D := by
      rw [additiveFourierProduct_add σ 1 m, ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_sub,
        Function.iterate_succ_apply', Function.iterate_one]
      abel
    rw [hsplit, Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    have h1 := ih (1 + m) (by omega)
    have h2 := wo_mulVec_le (additiveFourierProduct σ m ((incidenceTorusAction σ)^[J + 1] z₀)) D
      hDb c
    have h3 : (d : ℝ) * (frobeniusNorm (additiveFourierProduct σ m
        ((incidenceTorusAction σ)^[J + 1] z₀)) * (2 * l * L)) ≤ d * (Γ * (2 * l * L)) := by
      have := hΓ (J + 1) m (by omega)
      gcongr
    push_cast
    calc _ ≤ d * (Γ * (L₀ + J * (2 * l * L))) + d * (Γ * (2 * l * L)) := add_le_add h1 (h2.trans h3)
      _ = _ := by ring

theorem wo_complete_word (hg : WoLocal l g) (hL : ∀ c, ((σ c).length : ℝ) ≤ L)
    (hL₀ : ∀ c, ((outputWord σ π B c).length : ℝ) ≤ L₀)
    (hΓ : ∀ i m : ℕ, i + m ≤ K → frobeniusNorm (additiveFourierProduct σ m
      ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤ Γ)
    (J : ℕ) (hJ : J ≤ K) (c : Fin d) :
    ‖woSum g (fourier 1 t) (outputWord σ π (B + J) c)‖ ≤ d * (Γ * (L₀ + K * (2 * l * L))) := by
  have h := wo_recurrence hg hL hL₀ hΓ J 0 (by omega) c
  rw [additiveFourierProduct_zero, Matrix.one_mulVec] at h
  refine h.trans ?_
  have hL0 : 0 ≤ L := (Nat.cast_nonneg _).trans (hL c)
  have hΓ0 : 0 ≤ Γ := (frobeniusNorm_nonneg _).trans (hΓ 0 0 (by omega))
  gcongr

/-- Paper: e:two-tile-cover. Prefixes of the words of level `J ≤ K`. -/
theorem wo_prefix_word (hg : WoLocal l g) (hL : ∀ c, ((σ c).length : ℝ) ≤ L)
    (hL₀ : ∀ c, ((outputWord σ π B c).length : ℝ) ≤ L₀)
    (hΓ : ∀ i m : ℕ, i + m ≤ K → frobeniusNorm (additiveFourierProduct σ m
      ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤ Γ)
    (J : ℕ) (hJ : J ≤ K) (c : Fin d) (P : List (Fin b)) (hP : P <+: outputWord σ π (B + J) c) :
    ‖woSum g (fourier 1 t) P‖ ≤
      J * (L * (d * (Γ * (L₀ + K * (2 * l * L))) + 2 * l)) + L₀ := by
  have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
  have hL₀0 : 0 ≤ L₀ := (Nat.cast_nonneg _).trans (hL₀ c)
  have hL0 : 0 ≤ L := (Nat.cast_nonneg _).trans (hL c)
  have hΓ0 : 0 ≤ Γ := (frobeniusNorm_nonneg _).trans (hΓ 0 0 (by omega))
  induction J generalizing c P with
  | zero =>
    refine (norm_woSum_le hg hz P).trans ?_
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact (Nat.cast_le.mpr hP.length_le).trans (hL₀ c)
  | succ J ih =>
    rw [← add_assoc, outputWord_succ] at hP
    refine (woSum_prefix_flatMap hg hz _
      (fun k => wo_complete_word hg hL hL₀ hΓ J (by omega) k) (by positivity)
      (fun k P hP => ih (by omega) k P hP) (σ c) P hP).trans ?_
    push_cast
    have h1 : ((σ c).length : ℝ) * (d * (Γ * (L₀ + K * (2 * l * L))) + 2 * l) ≤
        L * (d * (Γ * (L₀ + K * (2 * l * L))) + 2 * l) := by gcongr; exact hL c
    linarith

end Fixed

/-- Paper: e:word-transfer. Uniform bound of all local sums over all factors. -/
theorem wo_factor_bound {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B)
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) :
    ∃ M : ℝ, 0 < M ∧ ∀ (K l : ℕ) (Γ : ℝ) (t : FrequencyCircle) (g : List (Fin b) → ℂ), 1 ≤ K →
      1 ≤ l → 1 ≤ Γ → WoLocal l g →
      (∀ i m : ℕ, i + m ≤ K → frobeniusNorm (additiveFourierProduct σ m
        ((incidenceTorusAction σ)^[i] (fun k => (outputWord σ π B k).length • t))) ≤ Γ) →
      ∀ V ∈ outputLanguage σ π, (∀ c, V.length ≤ (outputWord σ π (B + K) c).length) →
        ‖woSum g (fourier 1 t) V‖ ≤ M * l * K ^ 2 * Γ := by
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
  refine ⟨6 * (L * d * L₀ + 2 * d * L ^ 2 + 2 * L + L₀) + 10, by positivity, ?_⟩
  intro K l Γ t g hK hl hΓ1 hg hΓ V hV hlen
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

end GelfondSarnak.Spectral
