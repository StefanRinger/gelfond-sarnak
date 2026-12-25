import GelfondSarnak.SpectralGap.GapFamH3

/-!
# The Taylor kernel family of `K_n`

Paper: e:gram, e:invariant. `K_n = θ^{-n} B_n^* B_n`. Along a stable leaf `B_n` is an
exponential Taylor family with bounded velocities `λ_α`, so
`K_n(z + y) = Σ conj(ζ^a) ζ^{a'} k^n_{aa'}(z)` with `k^n_{aa'} = θ^{-n} Y_{n,a}^* Y_{n,a'}`.
The coordinates are bounded in `L¹`, and `θ K_{n+1} = B^* (K_n ∘ M) B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d))

/-- Stable velocities. -/
def gapVelK (n : ℕ) : Fin d → ℕ → GapS σ → ℂ := fun i r α =>
  gapLam (gapEigvec σ α.1) ((iterateSubstitution σ n i).take r)

/-- The velocity bound of the stable family. -/
def gapRK : ℝ := ∑ α : GapS σ, 2 * Real.pi * (gapPreC σ α.1 / (1 - ‖(α.1 : ℂ)‖))

theorem gapRK_nonneg : 0 ≤ gapRK σ :=
  Finset.sum_nonneg fun α _ => mul_nonneg (by positivity)
    (div_nonneg (gapPreC_nonneg σ α.1) (by linarith [α.2]))

theorem gapVelK_le (n : ℕ) (i : Fin d) (r : ℕ) (α : GapS σ)
    (hr : r < (iterateSubstitution σ n i).length) :
    ‖2 * Real.pi * Complex.I * gapVelK σ n i r α‖ ≤ gapRK σ := by
  have h1 : ‖2 * Real.pi * Complex.I * gapVelK σ n i r α‖ =
      2 * Real.pi * ‖gapLam (gapEigvec σ α.1) ((iterateSubstitution σ n i).take r)‖ := by
    simp [gapVelK, norm_mul, abs_of_pos Real.pi_pos]
  rw [h1]
  refine le_trans ?_ (Finset.single_le_sum (f := fun α : GapS σ =>
    2 * Real.pi * (gapPreC σ α.1 / (1 - ‖(α.1 : ℂ)‖)))
    (fun α _ => mul_nonneg (by positivity)
      (div_nonneg (gapPreC_nonneg σ α.1) (by linarith [α.2]))) (Finset.mem_univ α))
  exact mul_le_mul_of_nonneg_left (gap_stable_bound σ α.1 α.2 n i r hr) (by positivity)

/-- The stable Taylor coefficients. -/
def gapYK (n : ℕ) (a : GapS σ → ℕ) (u : GapT d) : Matrix (Fin d) (Fin d) ℂ :=
  gapTay σ n (gapVelK σ n) a u

/-- The coefficient kernel of `K_n`. -/
def gapCK (θ : ℝ) (n : ℕ) (a a' : GapS σ → ℕ) (z : GapT d) : Matrix (Fin d) (Fin d) ℂ :=
  (θ ^ n)⁻¹ • ((gapYK σ n a z)ᴴ * gapYK σ n a' z)

/-- The kernel family of `K_n`. -/
def gapEK (θ : ℝ) (n : ℕ) : GapV (GapT d) d (GapS σ) :=
  (gapCK σ θ n, fun ρ z => ∑' a, (ρ : ℝ) ^ gapDeg a * (Matrix.trace (gapCK σ θ n a a z)).re)

theorem gapCK_trace (θ : ℝ) (n : ℕ) (a : GapS σ → ℕ) (z : GapT d) :
    (Matrix.trace (gapCK σ θ n a a z)).re = (θ ^ n)⁻¹ * gapF2 (gapYK σ n a z) := by
  rw [gapCK, Matrix.trace_smul, Complex.smul_re, gapF2_eq_trace', smul_eq_mul]

theorem gapCK_psd (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (z : GapT d) :
    GapPSD (gapKz (gapEK σ θ n) z) := by
  have : gapKz (gapEK σ θ n) z = fun p q => ((θ ^ n)⁻¹ : ℝ) •
      ∑ l, conj (gapYK σ n p.1 z l p.2) * conj (conj (gapYK σ n q.1 z l q.2)) := by
    funext p q
    simp only [gapKz, gapEK, gapCK, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_conj]
  rw [this]
  exact gapPSD_smul' (gapPSD_gram (fun (p : (GapS σ → ℕ) × Fin d) l =>
    conj (gapYK σ n p.1 z l p.2))) (by positivity)

theorem gapCK_trace_nonneg (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (a : GapS σ → ℕ) (z : GapT d) :
    0 ≤ (Matrix.trace (gapCK σ θ n a a z)).re := by
  rw [gapCK_trace]; exact mul_nonneg (by positivity) (gapF2_nonneg _)

theorem gapCK_trace_le (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (a : GapS σ → ℕ) (z : GapT d) :
    (Matrix.trace (gapCK σ θ n a a z)).re ≤
      (θ ^ n)⁻¹ * ((d : ℝ) ^ 2 * (gapLen σ n * gapWt (gapRK σ) a) ^ 2) := by
  rw [gapCK_trace]
  exact mul_le_mul_of_nonneg_left (gapF2_gapTay_le _ (gapRK_nonneg σ)
    (fun i r α hr => gapVelK_le σ n i r α hr) a z) (by positivity)

theorem gapEK_delta (θ : ℝ) (hθ : 0 < θ) (n : ℕ) : gapEK σ θ n ∈ gapSetDelta := by
  intro ρ z
  apply Summable.hasSum
  have hs := (summable_gapWt (ι := GapS σ) (gapRK σ) (gapRK_nonneg σ) ρ (by positivity)).mul_left
    ((θ ^ n)⁻¹ * ((d : ℝ) ^ 2 * gapLen σ n ^ 2))
  refine Summable.of_nonneg_of_le (fun a => mul_nonneg (by positivity)
    (gapCK_trace_nonneg σ θ hθ n a z)) (fun a => ?_) hs
  calc (ρ : ℝ) ^ gapDeg a * (Matrix.trace (gapCK σ θ n a a z)).re
      ≤ (ρ : ℝ) ^ gapDeg a * ((θ ^ n)⁻¹ * ((d : ℝ) ^ 2 * (gapLen σ n * gapWt (gapRK σ) a) ^ 2)) :=
        mul_le_mul_of_nonneg_left (gapCK_trace_le σ θ hθ n a z) (by positivity)
    _ = _ := by ring

variable (hirr : IrreducibleIncidence σ)

/-- Real vectors in the stable space. -/
def GapYS : Type := {y : Fin d → ℝ // ∀ α : GapRoot σ, ¬ (‖(α : ℂ)‖ < 1) →
  gapXi hirr α (gapOfReal y) = 0}

/-- Stable eigencoordinates. -/
def gapZetaS (y : GapYS σ hirr) : GapS σ → ℂ := fun α => gapXi hirr α.1 (gapOfReal y.1)

/-- Weights of the stable expansion. -/
def gapWtK (y : GapYS σ hirr) (p : (GapS σ → ℕ) × (GapS σ → ℕ)) : ℂ :=
  conj (gapMono (gapZetaS σ hirr y) p.1) * gapMono (gapZetaS σ hirr y) p.2

/-- Translation along a stable leaf. -/
def gapPtK (z : GapT d) (y : GapYS σ hirr) : GapT d := z + gapPi y.1

theorem gapWtK_le (y : GapYS σ hirr) (p : (GapS σ → ℕ) × (GapS σ → ℕ)) :
    ‖gapWtK σ hirr y p‖ ≤ ‖gapMono (gapZetaS σ hirr y) p.1‖ * ‖gapMono (gapZetaS σ hirr y) p.2‖ := by
  simp [gapWtK]

/-- Paper: e:gram. Along a stable leaf, `B_n` is a Taylor family. -/
theorem gap_product_stable (n : ℕ) (u : GapT d) (y : GapYS σ hirr) :
    additiveFourierProduct σ n (u + gapPi y.1) = gapTaySum σ n (gapVelK σ n) u (gapZetaS σ hirr y) := by
  classical
  apply gap_product_leaf σ hirr (fun α => ‖(α : ℂ)‖ < 1) n u _
    (fun α => gapXi hirr α.1 (gapOfReal y.1))
  · intro α i r _; rfl
  · exact y.2
  · intro i r α; simp only [gapVelK, gapZetaS]; ring

/-- Paper: e:gram. The expansion identity of `K_n` along stable leaves. -/
theorem gapEK_id (θ : ℝ) (n : ℕ) : gapEK σ θ n ∈ gapSetId (gapPtK σ hirr) (gapWtK σ hirr) := by
  intro z y i j
  set ζ := gapZetaS σ hirr y
  have hent : ∀ l, HasSum (fun p : (GapS σ → ℕ) × (GapS σ → ℕ) =>
      (conj (gapMono ζ p.1) * conj (gapYK σ n p.1 z l i)) * (gapMono ζ p.2 * gapYK σ n p.2 z l j))
      (conj (additiveFourierProduct σ n (z + gapPi y.1) l i) *
        additiveFourierProduct σ n (z + gapPi y.1) l j) := by
    intro l
    rw [gap_product_stable σ hirr]
    have h1 := (gapTay_hasSum (σ := σ) (n := n) (gapVelK σ n) z ζ l i).map
      (starRingEnd ℂ) Complex.continuous_conj
    have h2 := gapTay_hasSum (σ := σ) (n := n) (gapVelK σ n) z ζ l j
    have n1 := gapTay_summable_norm (σ := σ) (n := n) (gapVelK σ n) z ζ l i
    have n2 := gapTay_summable_norm (σ := σ) (n := n) (gapVelK σ n) z ζ l j
    have := gap_hasSum_mul_pair h1 h2 (by simpa using n1) n2
    refine this.congr_fun fun p => ?_
    simp [gapYK, map_mul]
  have hsum := (hasSum_sum fun l (_ : l ∈ Finset.univ) => hent l).mul_left (((θ ^ n)⁻¹ : ℝ) : ℂ)
  convert hsum using 1
  · funext p
    simp only [gapWtK, gapEK, gapCK, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.real_smul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    ring
  · simp only [gapPtK, gapEK, gapCK, Matrix.smul_apply, Complex.real_smul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, gapYK, gapTay_zero]

/-- Paper: e:invariant. One more level for `K_n`. -/
theorem gapCK_succ (θ : ℝ) (n : ℕ) (z : GapT d) :
    gapCK σ θ (n + 1) 0 0 z = θ⁻¹ • ((additiveFourierProduct σ 1 z)ᴴ *
      gapCK σ θ n 0 0 (incidenceTorusAction σ z) * additiveFourierProduct σ 1 z) := by
  simp only [gapCK, gapYK, gapTay_zero]
  rw [add_comm n 1, additiveFourierProduct_add σ 1 n, Function.iterate_one,
    Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_add, pow_one,
    mul_inv]
  simp only [Matrix.mul_assoc]

end GelfondSarnak.Spectral
