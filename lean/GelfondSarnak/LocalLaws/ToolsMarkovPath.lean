import GelfondSarnak.LocalLaws.ToolsMarkovSpectral2

/-!
# Lemma `a:markov-moments`, the twisted transition matrix

Paper, proof of Lemma `a:markov-moments`:
"Let `P(z)_{ij} = ∑_{e:i→j} p(e)exp(z(g(e) − μ))`." We show `E_ν exp(zZ_n) = νP(z)^n 1` for the
path expectation of `MarkovGraph`, and the Taylor bounds `P(z) − P = O(|z|)`,
`P(z) − P − zA₁ = O(|z|²)` and `P(z) − P − zA₁ − (z²/2)A₂ = O(|z|³)` in the `L∞` operator norm.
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

/-- The matrix with entries `∑_{e : i → j} φ(e)`. -/
def edgeMat (φ : E → ℂ) : Matrix V V ℂ := fun i j =>
  ∑ e ∈ Finset.univ.filter (fun e => G.src e = i ∧ G.tgt e = j), φ e

theorem edgeMat_mulVec (φ : E → ℂ) (x : V → ℂ) (i : V) :
    (G.edgeMat φ *ᵥ x) i = ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), φ e * x (G.tgt e) := by
  simp only [Matrix.mulVec, dotProduct, edgeMat, Finset.sum_mul]
  exact G.sum_edges_fiber' i fun e j => φ e * x j

theorem edgeMat_sub (φ ψ : E → ℂ) : G.edgeMat φ - G.edgeMat ψ = G.edgeMat fun e => φ e - ψ e := by
  ext i j; simp [edgeMat, Finset.sum_sub_distrib]

theorem smul_edgeMat (c : ℂ) (φ : E → ℂ) : c • G.edgeMat φ = G.edgeMat fun e => c * φ e := by
  ext i j; simp [edgeMat, Finset.mul_sum]

/-- `‖edgeMat φ‖ ≤ b` if `|φ(e)| ≤ p(e)b`. -/
theorem norm_edgeMat_le (φ : E → ℂ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ e, ‖φ e‖ ≤ G.prob e * b) :
    ‖G.edgeMat φ‖ ≤ b := by
  refine mnorm_le_of_rows _ hb fun i => ?_
  calc ∑ j, ‖G.edgeMat φ i j‖
      ≤ ∑ j, ∑ e ∈ Finset.univ.filter (fun e => G.src e = i ∧ G.tgt e = j), G.prob e * b :=
        Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => h e)
    _ = ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), G.prob e * b :=
        G.sum_edges_fiber i _
    _ = b := by rw [← Finset.sum_mul, G.row_sum i, one_mul]

/-- The complexified transition matrix. -/
def matC : Matrix V V ℂ := G.edgeMat fun e => (G.prob e : ℂ)

theorem matC_eq : G.matC = (G.mat).map (fun x : ℝ => (x : ℂ)) := by
  ext i j; simp [matC, edgeMat, mat]

/-- `P(z)_{ij} = ∑_{e:i→j} p(e)exp(z(g(e) − μ))`. -/
def twistMat (g : E → ℝ) (μ : ℝ) (z : ℂ) : Matrix V V ℂ :=
  G.edgeMat fun e => (G.prob e : ℂ) * Complex.exp (z * ((g e - μ : ℝ) : ℂ))

/-- `∑_w p(w)exp(zZ(w)) = (P(z)^n 1)_i` over the paths of length `n` from `i`. -/
theorem sum_chain_exp (g : E → ℝ) (μ : ℝ) (z : ℂ) (n : ℕ) : ∀ i : V,
    ∑ w : Fin n → E, (G.chainWeight i (List.ofFn w) : ℂ) *
        Complex.exp (z * (markovCentredSum g μ (List.ofFn w) : ℂ)) =
      ((G.twistMat g μ z) ^ n *ᵥ 1) i := by
  induction n with
  | zero => intro i; simp [chainWeight, markovCentredSum]
  | succ n ih =>
      intro i
      rw [sum_fin_succ n (fun l => (G.chainWeight i l : ℂ) *
        Complex.exp (z * (markovCentredSum g μ l : ℂ)))]
      have h1 : ∀ e : E, ∑ w : Fin n → E, (G.chainWeight i (e :: List.ofFn w) : ℂ) *
          Complex.exp (z * (markovCentredSum g μ (e :: List.ofFn w) : ℂ)) =
          if G.src e = i then (G.prob e : ℂ) * Complex.exp (z * ((g e - μ : ℝ) : ℂ)) *
            ((G.twistMat g μ z) ^ n *ᵥ 1) (G.tgt e) else 0 := by
        intro e
        simp only [chainWeight]
        split_ifs with he
        · rw [← ih (G.tgt e), Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [markovCentredSum, List.map_cons, List.sum_cons]
          push_cast
          rw [mul_add, Complex.exp_add]
          ring
        · simp
      rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.sum_filter, pow_succ',
        ← Matrix.mulVec_mulVec, twistMat, edgeMat_mulVec]

theorem pathExpectC_exp (g : E → ℝ) (μ : ℝ) (z : ℂ) (n : ℕ) (ν : V → ℝ) :
    G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))) =
      (fun i => (ν i : ℂ)) ⬝ᵥ ((G.twistMat g μ z) ^ n *ᵥ 1) := by
  unfold pathExpectC dotProduct
  exact Finset.sum_congr rfl fun i _ => by rw [G.sum_chain_exp g μ z n i]

/-! ### Taylor bounds -/

theorem norm_exp_sub_one_le' {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖Complex.exp x - 1‖ ≤ 2 * ‖x‖ := by
  have := Complex.exp_bound hx (n := 1) one_pos
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one] at this
  have h2 : ((Nat.succ 1 : ℝ) * ((Nat.factorial 1 : ℝ) * 1)⁻¹) = 2 := by norm_num [Nat.factorial]
  rw [h2] at this
  linarith

theorem norm_exp_sub_one_sub_le {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖Complex.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by
  have := Complex.exp_bound hx (n := 2) (by norm_num)
  have hs : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℂ) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hs, ← sub_sub] at this
  calc _ ≤ ‖x‖ ^ 2 * ((Nat.succ 2 : ℝ) * ((Nat.factorial 2 : ℝ) * 2)⁻¹) := this
    _ ≤ ‖x‖ ^ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        norm_num [Nat.factorial]
    _ = ‖x‖ ^ 2 := mul_one _

theorem norm_exp_sub_taylor2_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - 1 - x - x ^ 2 / 2‖ ≤ ‖x‖ ^ 3 := by
  have := Complex.exp_bound hx (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs, ← sub_sub, ← sub_sub] at this
  calc _ ≤ ‖x‖ ^ 3 * ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹) := this
    _ ≤ ‖x‖ ^ 3 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        norm_num [Nat.factorial]
    _ = ‖x‖ ^ 3 := mul_one _

/-- `A₁ = (∑_{e:i→j} p(e)(g(e) − μ))_{ij}`. -/
def driftMat (g : E → ℝ) (μ : ℝ) : Matrix V V ℂ :=
  G.edgeMat fun e => (G.prob e : ℂ) * ((g e - μ : ℝ) : ℂ)

/-- `A₂ = (∑_{e:i→j} p(e)(g(e) − μ)²)_{ij}`. -/
def driftMat2 (g : E → ℝ) (μ : ℝ) : Matrix V V ℂ :=
  G.edgeMat fun e => (G.prob e : ℂ) * ((g e - μ : ℝ) : ℂ) ^ 2

variable (g : E → ℝ) (μ : ℝ)

/-- A bound `D ≥ 1` for the centred rewards. -/
def rewardBound : ℝ := 1 + ∑ e, |g e - μ|

theorem one_le_rewardBound : 1 ≤ rewardBound g μ := by
  unfold rewardBound; linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) => abs_nonneg (g e - μ)]

theorem abs_le_rewardBound (e : E) : |g e - μ| ≤ rewardBound g μ := by
  unfold rewardBound
  have := Finset.single_le_sum (fun e (_ : e ∈ Finset.univ) => abs_nonneg (g e - μ))
    (Finset.mem_univ e)
  linarith

theorem norm_zd_le {z : ℂ} (hz : ‖z‖ ≤ 1 / rewardBound g μ) (e : E) :
    ‖z * ((g e - μ : ℝ) : ℂ)‖ ≤ rewardBound g μ * ‖z‖ ∧ ‖z * ((g e - μ : ℝ) : ℂ)‖ ≤ 1 := by
  have hD := one_le_rewardBound g μ
  have h1 : ‖z * ((g e - μ : ℝ) : ℂ)‖ ≤ rewardBound g μ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le_rewardBound g μ e) (norm_nonneg _)
  refine ⟨h1, h1.trans ?_⟩
  rw [le_div_iff₀ (by linarith)] at hz
  linarith

theorem twist_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / rewardBound g μ) :
    ‖G.twistMat g μ z - G.matC‖ ≤ 2 * rewardBound g μ * ‖z‖ := by
  rw [twistMat, matC, edgeMat_sub]
  refine G.norm_edgeMat_le _ (by have := one_le_rewardBound g μ; positivity) fun e => ?_
  obtain ⟨h1, h2⟩ := norm_zd_le g μ hz e
  have : (G.prob e : ℂ) * Complex.exp (z * ((g e - μ : ℝ) : ℂ)) - (G.prob e : ℂ) =
      (G.prob e : ℂ) * (Complex.exp (z * ((g e - μ : ℝ) : ℂ)) - 1) := by ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (G.prob_pos e)]
  refine mul_le_mul_of_nonneg_left ?_ (G.prob_pos e).le
  calc _ ≤ 2 * ‖z * ((g e - μ : ℝ) : ℂ)‖ := norm_exp_sub_one_le' h2
    _ ≤ 2 * (rewardBound g μ * ‖z‖) := by linarith
    _ = 2 * rewardBound g μ * ‖z‖ := by ring

theorem twist_sub_drift_le {z : ℂ} (hz : ‖z‖ ≤ 1 / rewardBound g μ) :
    ‖G.twistMat g μ z - G.matC - z • G.driftMat g μ‖ ≤ (rewardBound g μ * ‖z‖) ^ 2 := by
  rw [twistMat, matC, driftMat, edgeMat_sub, smul_edgeMat, edgeMat_sub]
  refine G.norm_edgeMat_le _ (by positivity) fun e => ?_
  obtain ⟨h1, h2⟩ := norm_zd_le g μ hz e
  have : (G.prob e : ℂ) * Complex.exp (z * ((g e - μ : ℝ) : ℂ)) - (G.prob e : ℂ) -
      z * ((G.prob e : ℂ) * ((g e - μ : ℝ) : ℂ)) =
      (G.prob e : ℂ) * (Complex.exp (z * ((g e - μ : ℝ) : ℂ)) - 1 - z * ((g e - μ : ℝ) : ℂ)) := by
    ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (G.prob_pos e)]
  refine mul_le_mul_of_nonneg_left ?_ (G.prob_pos e).le
  calc _ ≤ ‖z * ((g e - μ : ℝ) : ℂ)‖ ^ 2 := norm_exp_sub_one_sub_le h2
    _ ≤ (rewardBound g μ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem twist_sub_drift2_le {z : ℂ} (hz : ‖z‖ ≤ 1 / rewardBound g μ) :
    ‖G.twistMat g μ z - G.matC - z • G.driftMat g μ - (z ^ 2 / 2) • G.driftMat2 g μ‖ ≤
      (rewardBound g μ * ‖z‖) ^ 3 := by
  rw [twistMat, matC, driftMat, driftMat2, edgeMat_sub, smul_edgeMat, edgeMat_sub, smul_edgeMat,
    edgeMat_sub]
  refine G.norm_edgeMat_le _
    (pow_nonneg (mul_nonneg (by linarith [one_le_rewardBound g μ]) (norm_nonneg _)) 3) fun e => ?_
  obtain ⟨h1, h2⟩ := norm_zd_le g μ hz e
  have : (G.prob e : ℂ) * Complex.exp (z * ((g e - μ : ℝ) : ℂ)) - (G.prob e : ℂ) -
      z * ((G.prob e : ℂ) * ((g e - μ : ℝ) : ℂ)) -
      z ^ 2 / 2 * ((G.prob e : ℂ) * ((g e - μ : ℝ) : ℂ) ^ 2) =
      (G.prob e : ℂ) * (Complex.exp (z * ((g e - μ : ℝ) : ℂ)) - 1 - z * ((g e - μ : ℝ) : ℂ) -
        (z * ((g e - μ : ℝ) : ℂ)) ^ 2 / 2) := by
    ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (G.prob_pos e)]
  refine mul_le_mul_of_nonneg_left ?_ (G.prob_pos e).le
  calc _ ≤ ‖z * ((g e - μ : ℝ) : ℂ)‖ ^ 3 := norm_exp_sub_taylor2_le h2
    _ ≤ (rewardBound g μ * ‖z‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1 3

end MarkovGraph

end GelfondSarnak.LocalLaws
