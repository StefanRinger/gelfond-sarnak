import GelfondSarnak.SpectralGap.GapFamBase

/-!
# The Taylor kernel family of `H_n`

Paper: e:gram. `H_n = θ^{-n} P^n(B_n B_n^*)`. Along an unstable leaf, translation of an
inverse point by `M^{-n} y` identifies the inverse fibres, and `B_n` is an exponential Taylor
family with bounded velocities `α^{-n} λ_α`. The coefficient kernels
`h^n_{bb'} = θ^{-n} P^n(X_{n,b} X_{n,b'}^*)` are positive, their weighted traces converge, and
`H_n(z + y) = Σ ζ^b conj(ζ^{b'}) h^n_{bb'}(z)` for every real `y` in the unstable space.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d))

/-- Unstable roots. -/
abbrev GapU := {α : GapRoot σ // 1 < ‖(α : ℂ)‖}

/-- Stable roots. -/
abbrev GapS := {α : GapRoot σ // ‖(α : ℂ)‖ < 1}

/-- Unstable velocities at level `n`. -/
def gapVelH (n : ℕ) : Fin d → ℕ → GapU σ → ℂ := fun i r α =>
  ((α.1 : ℂ) ^ n)⁻¹ * gapLam (gapEigvec σ α.1) ((iterateSubstitution σ n i).take r)

/-- The velocity bound for the unstable family. -/
def gapRH : ℝ := ∑ α : GapU σ, 2 * Real.pi * (gapPreC σ α.1 / (‖(α.1 : ℂ)‖ - 1))

theorem gapRH_nonneg : 0 ≤ gapRH σ :=
  Finset.sum_nonneg fun α _ => mul_nonneg (by positivity)
    (div_nonneg (gapPreC_nonneg σ α.1) (by linarith [α.2]))

theorem gapVelH_le (n : ℕ) (i : Fin d) (r : ℕ) (α : GapU σ)
    (hr : r < (iterateSubstitution σ n i).length) :
    ‖2 * Real.pi * Complex.I * gapVelH σ n i r α‖ ≤ gapRH σ := by
  have h1 : ‖2 * Real.pi * Complex.I * gapVelH σ n i r α‖ =
      2 * Real.pi * (‖(α.1 : ℂ) ^ n‖⁻¹ *
        ‖gapLam (gapEigvec σ α.1) ((iterateSubstitution σ n i).take r)‖) := by
    simp [gapVelH, norm_mul, Real.pi_pos.le, abs_of_pos Real.pi_pos]
  rw [h1]
  refine le_trans ?_ (Finset.single_le_sum (f := fun α : GapU σ =>
    2 * Real.pi * (gapPreC σ α.1 / (‖(α.1 : ℂ)‖ - 1)))
    (fun α _ => mul_nonneg (by positivity)
      (div_nonneg (gapPreC_nonneg σ α.1) (by linarith [α.2]))) (Finset.mem_univ α))
  exact mul_le_mul_of_nonneg_left (gap_unstable_bound σ α.1 α.2 n i r hr) (by positivity)

variable (hirr : IrreducibleIncidence σ) (hd : 2 ≤ d)

/-- Inverse-fibre averaging for `M^n`. -/
def gapPn {W : Type*} [AddCommGroup W] [Module ℝ W] (n : ℕ) (f : GapT d → W) (w : GapT d) : W :=
  gapFib (gapM σ ^ n) (gap_det_pow_ne_zero σ hirr hd n) f w

/-- The unstable Taylor coefficients. -/
def gapXH (n : ℕ) (b : GapU σ → ℕ) (u : GapT d) : Matrix (Fin d) (Fin d) ℂ :=
  gapTay σ n (gapVelH σ n) b u

/-- The coefficient kernel of `H_n`. -/
def gapCH (θ : ℝ) (n : ℕ) (b b' : GapU σ → ℕ) (z : GapT d) : Matrix (Fin d) (Fin d) ℂ :=
  (θ ^ n)⁻¹ • gapPn σ hirr hd n (fun u => gapXH σ n b u * (gapXH σ n b' u)ᴴ) z

/-- The kernel family of `H_n`. -/
def gapEH (θ : ℝ) (n : ℕ) : GapV (GapT d) d (GapU σ) :=
  (gapCH σ hirr hd θ n, fun ρ z => ∑' b, (ρ : ℝ) ^ gapDeg b *
    (Matrix.trace (gapCH σ hirr hd θ n b b z)).re)

/-- Entries of a fibre average. -/
theorem gapFib_entry {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0}
    (f : GapT d → Matrix (Fin d) (Fin d) ℂ) (w : GapT d) (i j : Fin d) :
    gapFib A hA f w i j = (((gapKer A hA).card : ℝ)⁻¹ : ℂ) *
      ∑ k ∈ gapKer A hA, f (gapSec A w + k) i j := by
  simp [gapFib, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]

/-- The real trace of a fibre average. -/
theorem gapFib_trace {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0}
    (f : GapT d → Matrix (Fin d) (Fin d) ℂ) (w : GapT d) :
    (Matrix.trace (gapFib A hA f w)).re = gapFib A hA (fun u => (Matrix.trace (f u)).re) w := by
  let ℓ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (Matrix.trace M).re
      map_add' := fun M N => by simp [Matrix.trace_add]
      map_smul' := fun c M => by simp [Matrix.trace_smul] }
  exact gapFib_linear A hA ℓ f w

theorem gapCH_trace (θ : ℝ) (n : ℕ) (b : GapU σ → ℕ) (z : GapT d) :
    (Matrix.trace (gapCH σ hirr hd θ n b b z)).re =
      (θ ^ n)⁻¹ * gapPn σ hirr hd n (fun u => gapF2 (gapXH σ n b u)) z := by
  rw [gapCH, Matrix.trace_smul, Complex.smul_re, gapPn, gapFib_trace, smul_eq_mul]
  simp only [gapF2_eq_trace]
  rfl

theorem gapCH_psd (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (z : GapT d) :
    GapPSD (gapKz (gapEH σ hirr hd θ n) z) := by
  have : gapKz (gapEH σ hirr hd θ n) z = fun p q =>
      ((θ ^ n)⁻¹ * ((gapKer (gapM σ ^ n) (gap_det_pow_ne_zero σ hirr hd n)).card : ℝ)⁻¹) •
        ∑ k ∈ gapKer (gapM σ ^ n) (gap_det_pow_ne_zero σ hirr hd n),
          ∑ l, gapXH σ n p.1 (gapSec (gapM σ ^ n) z + k) p.2 l *
            conj (gapXH σ n q.1 (gapSec (gapM σ ^ n) z + k) q.2 l) := by
    funext p q
    simp only [gapKz, gapEH, gapCH, gapPn, Matrix.smul_apply, gapFib_entry, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.real_smul]
    push_cast; ring
  rw [this]
  refine gapPSD_smul' (gapPSD_sum _ fun k _ => gapPSD_gram _) (by positivity)

theorem gapCH_trace_le (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (b : GapU σ → ℕ) (z : GapT d) :
    (Matrix.trace (gapCH σ hirr hd θ n b b z)).re ≤
      (θ ^ n)⁻¹ * ((d : ℝ) ^ 2 * (gapLen σ n * gapWt (gapRH σ) b) ^ 2) := by
  rw [gapCH_trace]
  exact mul_le_mul_of_nonneg_left (gapFib_le_sup _ _ (fun u => gapF2_gapTay_le _
    (gapRH_nonneg σ) (fun i r α hr => gapVelH_le σ n i r α hr) b u) z) (by positivity)

theorem gapCH_trace_nonneg (θ : ℝ) (n : ℕ) (b : GapU σ → ℕ) (z : GapT d) (hθ : 0 < θ) :
    0 ≤ (Matrix.trace (gapCH σ hirr hd θ n b b z)).re := by
  rw [gapCH_trace]
  exact mul_nonneg (by positivity) (gapFib_nonneg _ _ (fun u => gapF2_nonneg _) z)

theorem gapEH_delta (θ : ℝ) (hθ : 0 < θ) (n : ℕ) : gapEH σ hirr hd θ n ∈ gapSetDelta := by
  intro ρ z
  apply Summable.hasSum
  have hs := (summable_gapWt (ι := GapU σ) (gapRH σ) (gapRH_nonneg σ) ρ (by positivity)).mul_left
    ((θ ^ n)⁻¹ * ((d : ℝ) ^ 2 * gapLen σ n ^ 2))
  refine Summable.of_nonneg_of_le (fun b => mul_nonneg (by positivity)
    (gapCH_trace_nonneg σ hirr hd θ n b z hθ)) (fun b => ?_) hs
  calc (ρ : ℝ) ^ gapDeg b * (Matrix.trace (gapCH σ hirr hd θ n b b z)).re
      ≤ (ρ : ℝ) ^ gapDeg b * ((θ ^ n)⁻¹ * ((d : ℝ) ^ 2 * (gapLen σ n * gapWt (gapRH σ) b) ^ 2)) :=
        mul_le_mul_of_nonneg_left (gapCH_trace_le σ hirr hd θ hθ n b z) (by positivity)
    _ = _ := by ring

/-! ### The expansion along unstable leaves -/

/-- Real vectors in the unstable space. -/
def GapYU : Type := {y : Fin d → ℝ // ∀ α : GapRoot σ, ¬ (1 < ‖(α : ℂ)‖) →
  gapXi hirr α (gapOfReal y) = 0}

/-- Unstable eigencoordinates. -/
def gapZetaU (y : GapYU σ hirr) : GapU σ → ℂ := fun α => gapXi hirr α.1 (gapOfReal y.1)

/-- Weights of the unstable expansion. -/
def gapWtH (y : GapYU σ hirr) (p : (GapU σ → ℕ) × (GapU σ → ℕ)) : ℂ :=
  gapMono (gapZetaU σ hirr y) p.1 * conj (gapMono (gapZetaU σ hirr y) p.2)

/-- Translation along an unstable leaf. -/
def gapPtH (z : GapT d) (y : GapYU σ hirr) : GapT d := z + gapPi y.1

theorem gapWtH_le (y : GapYU σ hirr) (p : (GapU σ → ℕ) × (GapU σ → ℕ)) :
    ‖gapWtH σ hirr y p‖ ≤ ‖gapMono (gapZetaU σ hirr y) p.1‖ * ‖gapMono (gapZetaU σ hirr y) p.2‖ := by
  simp [gapWtH]

/-- The real matrix `M^{-n}`. -/
def gapMinv (n : ℕ) : Matrix (Fin d) (Fin d) ℝ := gapRealOp hirr (fun α => ((α : ℂ) ^ n)⁻¹)

theorem gapMinv_conj (n : ℕ) (α : GapRoot σ) :
    (fun α : GapRoot σ => ((α : ℂ) ^ n)⁻¹) (gapConjRoot α) = conj (((α : ℂ) ^ n)⁻¹) := by
  simp [map_inv₀, map_pow]

theorem gapXi_gapMinv (n : ℕ) (α : GapRoot σ) (y : Fin d → ℝ) :
    gapXi hirr α (gapOfReal (gapMinv σ hirr n *ᵥ y)) = ((α : ℂ) ^ n)⁻¹ * gapXi hirr α (gapOfReal y) :=
  gapXi_gapRealOp hirr _ (gapMinv_conj σ n) α y

theorem gapRealMat_gapM_pow (n : ℕ) : gapRealMat (gapM σ ^ n) = gapRealIncidence σ ^ n := by
  have h : gapRealMat (gapM σ) = gapRealIncidence σ := by
    ext i j; simp [gapRealMat, gapM, gapRealIncidence]
  rw [← h]
  exact RingHom.map_pow ((Int.castRingHom ℝ).mapMatrix) (gapM σ) n

include hd in
theorem gap_mulVec_gapMinv (n : ℕ) (y : Fin d → ℝ) :
    gapRealIncidence σ ^ n *ᵥ (gapMinv σ hirr n *ᵥ y) = y := by
  apply gapOfReal_injective
  apply gap_eq_of_xi hirr
  intro α
  rw [gapXi_incidence_pow, gapXi_gapMinv]
  have h0 : (α : ℂ) ≠ 0 := fun h => gap_zero_not_mem σ hd hirr (h ▸ α.2)
  field_simp

include hd in
/-- The torus action of `M^n` on translates. -/
theorem gap_torus_translate (n : ℕ) (u : GapT d) (y : Fin d → ℝ) :
    integerTorusHom (gapM σ ^ n) (u + gapPi (gapMinv σ hirr n *ᵥ y)) =
      integerTorusHom (gapM σ ^ n) u + gapPi y := by
  rw [map_add, integerTorusHom_gapPi, gapRealMat_gapM_pow, gap_mulVec_gapMinv σ hirr hd]

/-- Paper: e:gram. Along an unstable leaf, `B_n` of a translated inverse point is a Taylor
family. -/
theorem gap_product_unstable (n : ℕ) (u : GapT d) (y : GapYU σ hirr) :
    additiveFourierProduct σ n (u + gapPi (gapMinv σ hirr n *ᵥ y.1)) =
      gapTaySum σ n (gapVelH σ n) u (gapZetaU σ hirr y) := by
  classical
  apply gap_product_leaf σ hirr (fun α => 1 < ‖(α : ℂ)‖) n u _
    (fun α => gapXi hirr α.1 (gapOfReal (gapMinv σ hirr n *ᵥ y.1)))
  · intro α i r _; rfl
  · intro α hα; rw [gapXi_gapMinv, y.2 α hα, mul_zero]
  · intro i r α
    simp only [gapVelH, gapZetaU, gapXi_gapMinv]; ring

/-- Paper: e:gram. The expansion identity of `H_n` along unstable leaves. -/
theorem gapEH_id (θ : ℝ) (n : ℕ) : gapEH σ hirr hd θ n ∈
    gapSetId (gapPtH σ hirr) (gapWtH σ hirr) := by
  intro z y i j
  let A := gapM σ ^ n
  have hA : A.det ≠ 0 := gap_det_pow_ne_zero σ hirr hd n
  set K := gapKer A hA
  set u0 := gapSec A z + gapPi (gapMinv σ hirr n *ᵥ y.1)
  have hpt : gapPtH σ hirr z y = integerTorusHom A u0 := by
    rw [gap_torus_translate σ hirr hd n, integerTorusHom_gapSec A hA]; rfl
  set ζ := gapZetaU σ hirr y
  set X := fun (b : GapU σ → ℕ) (k : GapT d) => gapXH σ n b (gapSec A z + k)
  -- the expansion of one entry of `B_n B_n^*` at one fibre point
  have hent : ∀ k l, HasSum (fun p : (GapU σ → ℕ) × (GapU σ → ℕ) =>
      (gapMono ζ p.1 * X p.1 k i l) * (conj (gapMono ζ p.2) * conj (X p.2 k j l)))
      (additiveFourierProduct σ n (u0 + k) i l *
        conj (additiveFourierProduct σ n (u0 + k) j l)) := by
    intro k l
    have hB : additiveFourierProduct σ n (u0 + k) =
        gapTaySum σ n (gapVelH σ n) (gapSec A z + k) ζ := by
      rw [← gap_product_unstable σ hirr n]; congr 1; simp only [u0]; abel
    rw [hB]
    have h1 := gapTay_hasSum (σ := σ) (n := n) (gapVelH σ n) (gapSec A z + k) ζ i l
    have h2 := (gapTay_hasSum (σ := σ) (n := n) (gapVelH σ n) (gapSec A z + k) ζ j l).map
      (starRingEnd ℂ) Complex.continuous_conj
    have n1 := gapTay_summable_norm (σ := σ) (n := n) (gapVelH σ n) (gapSec A z + k) ζ i l
    have n2 := gapTay_summable_norm (σ := σ) (n := n) (gapVelH σ n) (gapSec A z + k) ζ j l
    have := gap_hasSum_mul_pair h1 h2 n1 (by simpa using n2)
    refine this.congr_fun fun p => ?_
    simp [X, gapXH, map_mul]
  have hsum := (hasSum_sum fun k (_ : k ∈ K) => hasSum_sum fun l (_ : l ∈ Finset.univ) =>
    hent k l).mul_left ((((θ ^ n)⁻¹ * (K.card : ℝ)⁻¹ : ℝ) : ℂ))
  convert hsum using 1
  · funext p
    simp only [gapWtH, gapEH, gapCH, gapPn, Matrix.smul_apply, gapFib_entry, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.real_smul, X, gapXH, K, A, hA]
    push_cast
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  · rw [hpt]
    simp only [gapEH, gapCH, gapPn, Matrix.smul_apply, Complex.real_smul]
    rw [gapFib_cover A hA]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, gapXH, gapTay_zero]
    push_cast
    rw [mul_assoc]

end GelfondSarnak.Spectral
