import GelfondSarnak.MorphicInputs.PerronPositiveProof
import GelfondSarnak.SpectralGap.WordTower

/-!
# Positive Perron data of a primitive substitution

Paper: e:conventions ("Let `σ` be a primitive substitution on `d ≥ 2` letters ... Its Perron root
is `θ > 1`"). Corollary e:maximal-second-sharp is stated for every primitive substitution; its
proof uses a positive Perron eigenvector. It is obtained from Perron's theorem for the positive
matrix `M ^ n` (`MorphicInputs.perronPositive_holds`) and the uniqueness of the positive
eigenvector, which forces `M r = θ r`. On one letter, a primitive substitution either has an image
of length at least two or is the identity.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SharpMaximal

open GelfondSarnak.Spectral Matrix
open scoped BigOperators Matrix

variable {d : ℕ}

/-- The incidence matrix with real entries. -/
def chReal (σ : Substitution (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (incidenceMatrix σ i j : ℝ)

theorem chReal_pow (σ : Substitution (Fin d)) (n : ℕ) (i j : Fin d) :
    (chReal σ ^ n) i j = ((incidenceMatrix σ ^ n) i j : ℝ) := by
  have h : chReal σ = (incidenceMatrix σ).map (Nat.castRingHom ℝ) := rfl
  rw [h, ← Matrix.map_pow]
  rfl

/-- Paper: e:conventions. A primitive substitution on at least two letters has a positive
Perron value `θ > 1` with a positive eigenvector. -/
theorem ch_perron_of_primitive {σ : Substitution (Fin d)} (hprim : IsPrimitive σ) (hd : 2 ≤ d) :
    ∃ θ : ℝ, IsPositivePerronValue σ θ := by
  obtain ⟨n, hn, hpos⟩ := hprim
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set M := chReal σ with hM
  have hA : ∀ i j, 0 < (M ^ n) i j := fun i j => by
    rw [hM, chReal_pow]
    exact_mod_cast hpos i j
  obtain ⟨Λ, hΛ, ⟨r, hr, hAr, huniq⟩, -, -⟩ :=
    MorphicInputs.perronPositive_holds (Fin d) (M ^ n) hA
  -- `M r` is again an eigenvector of `M ^ n` for `Λ`.
  have hcomm : M ^ n *ᵥ (M *ᵥ r) = Λ • (M *ᵥ r) := by
    rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ', ← Matrix.mulVec_mulVec, hAr,
      Matrix.mulVec_smul]
  obtain ⟨θ, hθ⟩ := huniq _ hcomm
  -- Every row of `M` has a positive entry.
  have hrow : ∀ i, ∃ k, 0 < M i k := fun i => by
    have h := hA i i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', Matrix.mul_apply] at h
    by_contra hcon
    push Not at hcon
    have h0 : ∀ k ∈ Finset.univ, M i k * (M ^ m) k i ≤ 0 := fun k _ => by
      have h1 : M i k = 0 := le_antisymm (hcon k) (by rw [hM, chReal]; positivity)
      rw [h1, zero_mul]
    linarith [Finset.sum_nonpos h0]
  have hMr : ∀ i, 0 < (M *ᵥ r) i := fun i => by
    obtain ⟨k, hk⟩ := hrow i
    rw [Matrix.mulVec, dotProduct]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ M i j * r j := fun j _ =>
      mul_nonneg (by rw [hM, chReal]; positivity) (hr j).le
    exact lt_of_lt_of_le (mul_pos hk (hr k))
      (Finset.single_le_sum (f := fun j => M i j * r j) hnn (Finset.mem_univ k))
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin d))
  have hθ0 : 0 < θ := by
    have h := hMr i₀
    rw [hθ, Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_left h (hr i₀).le
  -- `M ^ n r = θ ^ n r`, hence `Λ = θ ^ n`.
  have hpow : ∀ m : ℕ, M ^ m *ᵥ r = θ ^ m • r := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hθ, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have hΛθ : Λ = θ ^ n := by
    have h1 := congrFun hAr i₀
    rw [hpow n] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_right_cancel₀ (hr i₀).ne' h1).symm
  -- `Λ > 1` because every entry of `M ^ n` is at least one and there are two letters.
  have hΛ1 : 1 < Λ := by
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin d, i₁ ≠ i₀ := by
      by_cases h : i₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
    have h1 := congrFun hAr i₀
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h1
    have hge : ∀ j, r j ≤ (M ^ n) i₀ j * r j := fun j => by
      have h2 : (1 : ℝ) ≤ (M ^ n) i₀ j := by
        rw [hM, chReal_pow]
        exact_mod_cast hpos i₀ j
      nlinarith [hr j]
    have h3 : r i₀ + r i₁ ≤ ∑ j, (M ^ n) i₀ j * r j := by
      have h4 : r i₀ + r i₁ = ∑ j ∈ {i₀, i₁}, r j := by
        rw [Finset.sum_pair (Ne.symm hi₁)]
      rw [h4]
      refine (Finset.sum_le_sum fun j _ => hge j).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (hA i₀ j).le (hr j).le)
    have h5 : r i₀ < Λ * r i₀ := by linarith [hr i₁]
    by_contra hcon
    push Not at hcon
    nlinarith [hr i₀]
  have hθ1 : 1 < θ := by
    by_contra hcon
    push Not at hcon
    have := pow_le_one₀ hθ0.le hcon (n := n)
    linarith
  refine ⟨θ, hθ1, r, hr, ?_⟩
  exact hθ

/-- On one letter a primitive substitution is the identity or has a Perron value `θ ≥ 2`; on
zero letters every statement is vacuous. -/
theorem ch_perron_or_identity {σ : Substitution (Fin d)} (hprim : IsPrimitive σ) :
    (∃ θ : ℝ, IsPositivePerronValue σ θ) ∨ ∀ c, σ c = [c] := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rcases Nat.lt_or_ge d 1 with hd0 | hd1
    · exact Or.inr fun c => absurd c.2 (by omega)
    obtain rfl : d = 1 := by omega
    have hall : ∀ w : List (Fin 1), w.count 0 = w.length := fun w =>
      List.count_eq_length.mpr fun x _ => Subsingleton.elim 0 x
    by_cases h2 : 2 ≤ (σ 0).length
    · left
      refine ⟨(σ 0).length, by exact_mod_cast h2, fun _ => 1, fun _ => one_pos, ?_⟩
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_one, Pi.smul_apply,
        smul_eq_mul, incidenceMatrix, hall]
    · right
      obtain ⟨n, hn, hpos⟩ := hprim
      have h1 : 1 ≤ (σ 0).length := by
        by_contra hcon
        have he : σ 0 = [] := List.length_eq_zero_iff.mp (by omega)
        have h := hpos 0 0
        rw [← wo_count_iterate] at h
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp [iterateSubstitution_succ, he] at h
      intro c
      have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by omega : (σ 0).length = 1)
      rw [ha, Subsingleton.elim a 0]
  · exact Or.inl (ch_perron_of_primitive hprim hd)

end GelfondSarnak.SharpMaximal
