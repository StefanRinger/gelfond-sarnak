import GelfondSarnak.LocalLaws.ToolsMarkovPath

/-!
# Lemma `a:markov-moments`, the Perron eigenvalue to second order

Paper, proof of Lemma `a:markov-moments`: "Differentiating the
eigenvector equation with normalization `πb(z) = 1` gives `λ'(0) = 0` and `b'(0) = h`.
Consequently `λ''(0) = ∑_i π_i ∑_{e:i→j} p(e)((g(e) − μ)² + 2(g(e) − μ)h_j) = v`. For the last
equality expand (a:markov-variance), use stationarity and `(I − P)h = a − μ1`. Thus
`log λ(z) = vz²/2 + O(|z|³)`."

Here the second-order expansion is done with the explicit eigenvector of `perturbed_eigvec`:
`λ(z) − 1 = π·E(z)(1 + u(z))` with `u(z) = S(E(z)1 − (π·E(z)1)1) + O(|z|²)` and `S1 = 1`,
`S(a − μ1) = h`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Matrix Filter Topology
open scoped BigOperators

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace MarkovGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MarkovGraph V E)

/-- The complex row of a real row. -/
def cvec (x : V → ℝ) : V → ℂ := fun i => (x i : ℂ)

theorem matC_mulVec_cvec (x : V → ℝ) : G.matC *ᵥ cvec x = cvec (G.mat *ᵥ x) := by
  funext i
  rw [matC_eq]
  have := RingHom.map_mulVec Complex.ofRealHom G.mat x i
  simp only [Complex.ofRealHom_eq_coe, Function.comp_def] at this
  simp only [cvec]
  exact this.symm

theorem matC_mulVec_one : G.matC *ᵥ 1 = 1 := by
  funext i
  rw [matC, edgeMat_mulVec]
  simp only [Pi.one_apply, mul_one]
  rw [← Complex.ofReal_sum, G.row_sum i, Complex.ofReal_one]

theorem cvec_vecMul_matC (π : V → ℝ) (hπP : ∀ j, ∑ i, π i * G.mat i j = π j) :
    cvec π ᵥ* G.matC = cvec π := by
  funext j
  rw [matC_eq]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, cvec]
  rw [← hπP j]; push_cast; rfl

theorem cvec_dot_one (π : V → ℝ) (hπ1 : ∑ i, π i = 1) : cvec π ⬝ᵥ 1 = 1 := by
  rw [dotProduct_one]; simp only [cvec]; rw [← Complex.ofReal_sum, hπ1, Complex.ofReal_one]

theorem cvec_dot_cvec (x y : V → ℝ) : cvec x ⬝ᵥ cvec y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [cvec, dotProduct]

theorem norm_cvec_le (x : V → ℝ) : ‖cvec x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [cvec, Complex.norm_real]; exact norm_le_pi_norm x i

/-- The rank one matrices `1π` are compatible with the complexification. -/
theorem map_vecMulVec_one (π : V → ℝ) :
    (vecMulVec (fun _ : V => (1 : ℝ)) π).map (fun x : ℝ => (x : ℂ)) =
      vecMulVec (1 : V → ℂ) (cvec π) := by
  ext i j; simp [vecMulVec_apply, cvec]

/-- The spectral data of a primitive chain over `ℂ`: the inverse `S` of `I − P + 1π` and a
geometric bound for the powers of `P − 1π`. -/
theorem exists_fundamental_inverse [Nonempty V] (hprim : G.Primitive) {g : E → ℝ}
    {π h : V → ℝ} {μ v : ℝ} (hd : G.IsPoissonData g π h μ v) :
    ∃ S : Matrix V V ℂ, ∃ C₀ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧
      S * (1 - G.matC + vecMulVec 1 (cvec π)) = 1 ∧
      (1 - G.matC + vecMulVec 1 (cvec π)) * S = 1 ∧
      ∀ m : ℕ, ‖(G.matC - vecMulVec 1 (cvec π)) ^ m‖ ≤ C₀ * ρ₀ ^ m := by
  obtain ⟨hπ0, hπ1, hπP, -, -, -, -⟩ := hd
  have hP := G.isStochMat_mat
  obtain ⟨c, θ, hc, hθ0, hθ1, hosc⟩ := primitive_osc hP hprim
  have hconv := stationary_conv hπ0 hπ1 hπP hosc
  have hdet := det_fundamental_ne_zero hP hπ1 hπP hθ0.le hθ1 hconv
  set X : Matrix V V ℝ := 1 - G.mat + vecMulVec (fun _ => (1 : ℝ)) π with hX
  have hXu : IsUnit X.det := isUnit_iff_ne_zero.2 hdet
  set f := (Complex.ofRealHom).mapMatrix (m := V) with hf
  have hfX : f X = 1 - G.matC + vecMulVec 1 (cvec π) := by
    rw [hX, map_add, map_sub, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      matC_eq]
    congr 1
    exact map_vecMulVec_one π
  refine ⟨f X⁻¹, max 1 (Fintype.card V * c), θ, hθ0.le, hθ1, ?_, ?_, ?_⟩
  · rw [← hfX, ← map_mul, Matrix.nonsing_inv_mul X hXu, map_one]
  · rw [← hfX, ← map_mul, Matrix.mul_nonsing_inv X hXu, map_one]
  · -- the real powers
    set Pr : Matrix V V ℝ := vecMulVec (fun _ => (1 : ℝ)) π with hPr
    have h1 : G.mat * Pr = Pr := by
      rw [hPr, Matrix.mul_vecMulVec]
      congr 1; funext i; simp [Matrix.mulVec, dotProduct, hP.2 i]
    have h2 : Pr * G.mat = Pr := by
      rw [hPr, Matrix.vecMulVec_mul]
      congr 1; funext j; simp only [Matrix.vecMul, dotProduct]; exact hπP j
    have h3 : Pr * Pr = Pr := by
      rw [hPr, vecMulVec_mul_vecMulVec]
      congr 1
      rw [dotProduct_comm]; simp [dotProduct, hπ1]
    have hPm : ∀ m : ℕ, G.mat ^ m * Pr = Pr := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_assoc, ih, h1]
    have hpow : ∀ m : ℕ, 1 ≤ m → (G.mat - Pr) ^ m = G.mat ^ m - Pr := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp
        · rw [pow_succ, ih hpos, sub_mul, mul_sub, mul_sub, ← pow_succ, hPm, h2, h3]; abel
    have hfP : f (G.mat - Pr) = G.matC - vecMulVec 1 (cvec π) := by
      rw [map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hPr]
      congr 1
      · rw [matC_eq]; rfl
      · exact map_vecMulVec_one π
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [← hfP, ← map_pow, hpow m hm]
      have hb : ∀ i j, ‖(f (G.mat ^ m - Pr)) i j‖ ≤ c * θ ^ m := by
        intro i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
          Complex.norm_real, Real.norm_eq_abs, Matrix.sub_apply, hPr, vecMulVec_apply, one_mul]
        exact hconv m i j
      calc ‖f (G.mat ^ m - Pr)‖ ≤ Fintype.card V * (c * θ ^ m) :=
            mnorm_le_card_mul _ (by positivity) hb
        _ = (Fintype.card V * c) * θ ^ m := by ring
        _ ≤ max 1 (Fintype.card V * c) * θ ^ m :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

variable (g : E → ℝ) (μ : ℝ)

/-- `A₁1 = a − μ1`. -/
theorem driftMat_mulVec_one : G.driftMat g μ *ᵥ 1 = cvec fun i => G.rowMean g i - μ := by
  funext i
  rw [driftMat, edgeMat_mulVec]
  simp only [Pi.one_apply, mul_one, cvec, rowMean]
  push_cast
  rw [Finset.sum_congr rfl fun e _ => mul_sub (G.prob e : ℂ) _ _, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Complex.ofReal_sum, G.row_sum i]
  simp

theorem driftMat_mulVec_cvec (x : V → ℝ) : G.driftMat g μ *ᵥ cvec x =
    cvec fun i => ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
      G.prob e * (g e - μ) * x (G.tgt e) := by
  funext i
  rw [driftMat, edgeMat_mulVec]
  simp [cvec]

theorem driftMat2_mulVec_one : G.driftMat2 g μ *ᵥ 1 =
    cvec fun i => ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), G.prob e * (g e - μ) ^ 2 := by
  funext i
  rw [driftMat2, edgeMat_mulVec]
  simp [cvec]

/-- The variance identity `∑π_i∑_e p(e)((g(e) − μ)² + 2(g(e) − μ)h_j) = v`. -/
theorem variance_identity {π h : V → ℝ} {v : ℝ} (hd : G.IsPoissonData g π h μ v) :
    (∑ i, π i * ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), G.prob e * (g e - μ) ^ 2) +
      2 * ∑ i, π i * ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
        G.prob e * (g e - μ) * h (G.tgt e) = v := by
  obtain ⟨hπ0, hπ1, hπP, hμ, hpois, hπh, hv⟩ := hd
  have hfib : ∀ (i : V) (f : V → ℝ), ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
      G.prob e * f (G.tgt e) = ∑ j, G.mat i j * f j := by
    intro i f
    rw [← G.sum_edges_fiber' i fun e j => G.prob e * f j]
    simp only [mat, Finset.sum_mul]
  have hrow : ∀ i, ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), G.prob e * (g e - μ) =
      G.rowMean g i - μ := by
    intro i
    rw [Finset.sum_congr rfl fun e _ => mul_sub (G.prob e) _ _, Finset.sum_sub_distrib,
      ← Finset.sum_mul, G.row_sum i, one_mul]
    rfl
  set A : V → ℝ := fun i => ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
    G.prob e * (g e - μ) ^ 2 with hA
  set B : V → ℝ := fun i => ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
    G.prob e * (g e - μ) * h (G.tgt e) with hB
  set C : V → ℝ := fun i => ∑ j, G.mat i j * h j ^ 2 with hC
  have hT : ∀ i, ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
      G.prob e * (g e - μ + h (G.tgt e) - h i) ^ 2 = A i + 2 * B i + (C i - h i ^ 2) := by
    intro i
    have e1 : ∀ e, G.prob e * (g e - μ + h (G.tgt e) - h i) ^ 2 =
        G.prob e * (g e - μ) ^ 2 + 2 * (G.prob e * (g e - μ) * h (G.tgt e)) -
        2 * h i * (G.prob e * (g e - μ)) + G.prob e * h (G.tgt e) ^ 2 -
        2 * h i * (G.prob e * h (G.tgt e)) + h i ^ 2 * G.prob e := fun e => by ring
    rw [Finset.sum_congr rfl fun e _ => e1 e]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hrow i, hfib i (fun j => h j ^ 2), hfib i h, G.row_sum i]
    have hp := hpois i
    have : ∑ j, G.mat i j * h j = h i - (G.rowMean g i - μ) := by linarith
    rw [this]
    simp only [hA, hB, hC]
    ring
  have hv' : v = ∑ i, π i * (A i + 2 * B i + (C i - h i ^ 2)) := by
    rw [hv]; exact Finset.sum_congr rfl fun i _ => by rw [hT i]
  have hstat : ∑ i, π i * C i = ∑ i, π i * h i ^ 2 := by
    simp only [hC, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← hπP j, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv', show (∑ i, π i * (A i + 2 * B i + (C i - h i ^ 2))) =
      ∑ i, (π i * A i + 2 * (π i * B i) + (π i * C i - π i * h i ^ 2)) from
      Finset.sum_congr rfl fun i _ => by ring, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hstat]
  ring

end MarkovGraph

end GelfondSarnak.LocalLaws
