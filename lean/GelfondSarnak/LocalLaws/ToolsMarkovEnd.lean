import GelfondSarnak.LocalLaws.ToolsMarkovMain

/-!
# Lemma `a:markov-moments`, end theorem

Paper, `sections/local-limit-tools.tex`, Lemma `a:markov-moments`
("One finite Markov estimate"): `markovMomentsNonempty_holds : MarkovMomentsNonemptyStatement`.
The data `π, h, μ, v` exist (`exists_poissonData`); "Positivity of every `π_i p(e)` proves the
last assertion directly from (a:markov-variance)" (`variance_eq_zero_iff`).

The lemma is `markovMomentsNonempty_holds`; `markovMoments_of_nonempty` is the form for one graph.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Matrix Filter Topology
open scoped BigOperators

namespace MarkovGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MarkovGraph V E)

/-- The data `π, h, μ, v` of Lemma `a:markov-moments` exist. -/
theorem exists_poissonData [Nonempty V] (hprim : G.Primitive) (g : E → ℝ) :
    ∃ (π h : V → ℝ) (μ v : ℝ), G.IsPoissonData g π h μ v := by
  have hP := G.isStochMat_mat
  obtain ⟨c, θ, hc, hθ0, hθ1, hosc⟩ := primitive_osc hP hprim
  obtain ⟨π, hπ0, hπ1, hπP⟩ := exists_stationary hP hθ0 hθ1 hosc
  have hconv := stationary_conv hπ0 hπ1 hπP hosc
  have hdet := det_fundamental_ne_zero hP hπ1 hπP hθ0.le hθ1 hconv
  set X : Matrix V V ℝ := 1 - G.mat + vecMulVec (fun _ => (1 : ℝ)) π with hX
  set μ : ℝ := ∑ i, π i * G.rowMean g i with hμ
  set b : V → ℝ := fun i => G.rowMean g i - μ with hb
  set h : V → ℝ := X⁻¹ *ᵥ b with hh
  have hXh : X *ᵥ h = b := by
    rw [hh, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have hXv : ∀ (x : V → ℝ) (i : V), (X *ᵥ x) i = x i - ∑ j, G.mat i j * x j + π ⬝ᵥ x := by
    intro x i
    simp only [hX, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.sub_apply]
    simp [Matrix.mulVec, dotProduct, vecMulVec_apply]
  have hπh : π ⬝ᵥ h = 0 := by
    have h1 : π ⬝ᵥ (X *ᵥ h) = π ⬝ᵥ h := by
      have e : ∀ i, (X *ᵥ h) i = h i - ∑ j, G.mat i j * h j + π ⬝ᵥ h := fun i => hXv h i
      simp only [dotProduct, e, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hπ1, one_mul]
      have hs : ∑ i, π i * ∑ j, G.mat i j * h j = ∑ j, π j * h j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← hπP j, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]; ring
    rw [← h1, hXh]
    simp only [hb, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rw [hμ]; ring
  refine ⟨π, h, μ, _, hπ0, hπ1, hπP, rfl, fun i => ?_, hπh, rfl⟩
  have hi := congrFun hXh i
  rw [hXv h i, hπh, add_zero] at hi
  exact hi

/-- `v = 0` exactly when `g(e) − μ = h_i − h_j` on every edge `e : i → j`. -/
theorem variance_eq_zero_iff (hprim : G.Primitive) {g : E → ℝ} {π h : V → ℝ} {μ v : ℝ}
    (hd : G.IsPoissonData g π h μ v) : v = 0 ↔ ∀ e, g e - μ = h (G.src e) - h (G.tgt e) := by
  obtain ⟨hπ0, hπ1, hπP, -, -, -, hv⟩ := hd
  obtain ⟨N, hN⟩ := hprim
  have hpos := stationary_pos G.isStochMat_mat hπ0 hπ1 hπP hN
  constructor
  · intro hv0 e
    rw [hv0] at hv
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ π i * ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
        G.prob e * (g e - μ + h (G.tgt e) - h i) ^ 2 := fun i _ =>
      mul_nonneg (hπ0 i) (Finset.sum_nonneg fun e _ =>
        mul_nonneg (G.prob_pos e).le (sq_nonneg _))
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hv.symm (G.src e) (Finset.mem_univ _)
    have h2 : ∑ e' ∈ Finset.univ.filter (fun e' => G.src e' = G.src e),
        G.prob e' * (g e' - μ + h (G.tgt e') - h (G.src e)) ^ 2 = 0 :=
      (mul_eq_zero.1 h1).resolve_left (hpos _).ne'
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
      mul_nonneg (G.prob_pos e').le (sq_nonneg _)).1 h2 e (by simp)
    have h4 : (g e - μ + h (G.tgt e) - h (G.src e)) ^ 2 = 0 :=
      (mul_eq_zero.1 h3).resolve_left (G.prob_pos e).ne'
    have h5 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
    linarith
  · intro hall
    rw [hv]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_eq_zero fun e he => ?_, mul_zero]
    have hsrc : G.src e = i := (Finset.mem_filter.1 he).2
    have := hall e
    rw [hsrc] at this
    rw [show g e - μ + h (G.tgt e) - h i = 0 by linarith]
    ring

end MarkovGraph

/-- Paper: Lemma `a:markov-moments` ("One finite Markov estimate"), for a graph with at least
one vertex. -/
theorem markovMomentsNonempty_holds : MarkovMomentsNonemptyStatement := by
  intro V E _ _ _ _ G hprim g
  refine ⟨G.exists_poissonData hprim g, fun π h μ v hd => ⟨?_, G.variance_eq_zero_iff hprim hd⟩⟩
  obtain ⟨ρ, δ, K, hρ0, hρ1, hδ, hδ1, hK, F, hF, hν⟩ := G.markov_mgf g μ hprim hd
  refine ⟨max 1 (max (2 * Real.exp 1 * (|v| / 2 + K * δ + 1) * (1 + 2 * K * δ))
      (Real.exp 1 * MarkovGraph.rewardBound g μ ^ 2 / ((|v| / 2 + K * δ + 1) * δ ^ 2))),
    ρ, δ, K, le_max_left _ _, hρ0, hρ1, hδ, hK, F, hF, fun ν hν0 hν1 => ?_⟩
  obtain ⟨cν, hc, hmgf⟩ := hν ν hν0 hν1
  exact ⟨G.markov_even_of_mgf g μ hν0 hν1 hρ0 hρ1 hδ hδ1 hK F cν hF hc hmgf, cν, hc, hmgf⟩

/-- Lemma `a:markov-moments` for one graph with at least one vertex. This is the form used by the
applications. -/
theorem markovMoments_of_nonempty (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [Nonempty V] (G : MarkovGraph V E) (hprim : G.Primitive) (g : E → ℝ) :
    (∃ (π h : V → ℝ) (μ v : ℝ), G.IsPoissonData g π h μ v) ∧
    ∀ (π h : V → ℝ) (μ v : ℝ), G.IsPoissonData g π h μ v →
      (∃ C ρ δ K : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < δ ∧ 0 ≤ K ∧ ∃ F : ℂ → ℂ,
        (∀ z : ℂ, ‖z‖ ≤ δ → ‖F z - (v : ℂ) * z ^ 2 / 2‖ ≤ K * ‖z‖ ^ 3) ∧
        ∀ ν : V → ℝ, (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 →
          (∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
            G.pathExpect ν n (fun w => |markovCentredSum g μ w| ^ (2 * r)) ≤
              4 * (C * n) ^ r * (r.factorial : ℝ)) ∧
          ∃ cν : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ δ → ‖cν z - 1‖ ≤ K * ‖z‖) ∧
            ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ δ →
              ‖G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))) -
                  cν z * Complex.exp ((n : ℂ) * F z)‖ ≤ K * ‖z‖ * ρ ^ n) ∧
      (v = 0 ↔ ∀ e, g e - μ = h (G.src e) - h (G.tgt e)) :=
  markovMomentsNonempty_holds V E G hprim g

end GelfondSarnak.LocalLaws
