import GelfondSarnak.SpectralGap.GapPos
import GelfondSarnak.SpectralGap.GapMulti

/-!
# Gram vectors of a positive kernel

Paper: e:gram. A positive semidefinite kernel with square-root summable diagonal is the Gram
kernel of a family of vectors in `ℓ²`: take the square root of the (transposed) kernel operator
and apply it to the standard basis. We also record the weighted square-root summability that
follows from summability of the diagonal against all exponential weights `ρ ^ |b|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

section Vectors

variable {ι : Type*} {κ : ι → ι → ℂ}

/-- The transpose of a positive semidefinite kernel is positive semidefinite. -/
theorem gapGram_psd_swap (h : GapPSD κ) : GapPSD (fun p q => κ q p) := by
  intro s c
  have h0 := Complex.nonneg_iff.1 (h s (fun i => conj (c i)))
  have e : ∑ i ∈ s, ∑ j ∈ s, conj (c i) * κ j i * c j =
      conj (∑ i ∈ s, ∑ j ∈ s, conj (conj (c i)) * κ i j * conj (c j)) := by
    simp only [map_sum, map_mul, Complex.conj_conj]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.herm i j]
  rw [e]
  apply Complex.nonneg_iff.2
  simp only [Complex.conj_re, Complex.conj_im]
  exact ⟨h0.1, by linarith [h0.2]⟩

/-- Paper: e:gram. Gram vectors of a positive kernel with square-root summable diagonal. -/
theorem gapGram_vectors [DecidableEq ι] (h : GapPSD κ)
    (hs : Summable fun i => Real.sqrt (κ i i).re) :
    ∃ γ : ι → GapL2 ι, (∀ p q, ⟪γ q, γ p⟫_ℂ = κ p q) ∧
      ∀ p, ‖γ p‖ = Real.sqrt (κ p p).re := by
  have h' := gapGram_psd_swap h
  have hs' : Summable fun i => Real.sqrt ((fun p q => κ q p) i i).re := hs
  obtain ⟨Q, hQ, -⟩ := gap_exists_sqrt _ (h'.isPositive hs')
  have key : ∀ p q, ⟪Q (gapE q), Q (gapE p)⟫_ℂ = κ p q := fun p q => by
    rw [hQ, gap_inner_gapE_left, gapSchur_op_inner_gapE]
  refine ⟨fun p => Q (gapE p), key, fun p => ?_⟩
  have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Q (gapE p))
  rw [key] at hn
  have hre : (κ p p).re = ‖Q (gapE p)‖ ^ 2 := by
    rw [hn]; norm_cast
  rw [hre, Real.sqrt_sq (norm_nonneg _)]

end Vectors

section Weighted

variable {κ : Type} [Fintype κ]

private theorem gapGram_amgm {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : x ^ 2 = u * v) : x ≤ u + v := by
  nlinarith [sq_nonneg (u - v), mul_nonneg hu hv]

/-- Summability of `M ^ |b| * √(T b)` from summability of `ρ ^ |b| * T b` for all `ρ`. -/
theorem gapGram_summable_pow_sqrt (T : (κ → ℕ) → ℝ) (hT : ∀ b, 0 ≤ T b)
    (hD : ∀ ρ : ℕ, Summable fun b => (ρ : ℝ) ^ gapDeg b * T b) (M : ℝ) (hM : 0 ≤ M) :
    Summable fun b => M ^ gapDeg b * Real.sqrt (T b) := by
  set ρ : ℕ := ⌈2 * M ^ 2⌉₊ + 1 with hρdef
  have hρ : (0 : ℝ) < ρ := by positivity
  have hρ2 : 2 * M ^ 2 < ρ := by
    have := Nat.le_ceil (2 * M ^ 2)
    rw [hρdef]; push_cast; linarith
  have hq0 : 0 ≤ M ^ 2 / ρ := by positivity
  have hq1 : M ^ 2 / ρ < 1 := by
    rw [div_lt_one hρ]; nlinarith [sq_nonneg M]
  have hg := gap_summable_mono (fun _ : κ => M ^ 2 / ρ) (fun _ => hq0) (fun _ => hq1)
  simp only [gapMono_const] at hg
  refine Summable.of_nonneg_of_le (fun b => by positivity) (fun b => ?_) ((hD ρ).add hg)
  apply gapGram_amgm (by positivity) (by have := hT b; positivity) (by positivity)
  rw [mul_pow, Real.sq_sqrt (hT b), div_pow, ← pow_mul, ← pow_mul]
  have hρn : (ρ : ℝ) ^ gapDeg b ≠ 0 := by positivity
  field_simp
  ring

end Weighted

end GelfondSarnak.Spectral
