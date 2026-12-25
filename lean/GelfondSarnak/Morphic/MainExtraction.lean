import GelfondSarnak.Morphic.Extraction
import GelfondSarnak.Morphic.ProofInputs

/-!
# Extraction for `d:main` (Appendix E, proof of `d:main`, first paragraph)

If the uniform bound `master:D` fails, there are `ε > 0`, scales `N_j → ∞`, points
`x_j`, shifts `s_j` and intervals `[a_j, b_j] ⊆ [1, N_j]` with
`‖∑_{a_j ≤ n ≤ b_j} g(n) F(T^{Dn+s_j} x_j)‖ > ε N_j`. Then `b_j - a_j ≫ N_j`, and a
joint empirical limit along a subsequence (Prokhorov) has pairing of absolute
value at least `ε`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

/-- Paper, proof of `d:main` (extraction step): a failure of `master:D` yields
a joint empirical limit with nonzero pairing `⟪B, F⟫`. -/
theorem mainExtraction : MainExtraction := by
  intro P D F g hD hg hnot
  obtain ⟨C, hC⟩ := hg
  unfold UniformLinearOrthogonality at hnot
  push_neg at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose x s a b ha hb hbig using hφP
  set C' : ℝ := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hgC : ∀ n, ‖g n‖ ≤ C' := fun n => (hC n).trans (le_max_left _ _)
  set M : ℝ := ‖F‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  set K : ℝ := C' * M + 1 with hK
  have hK0 : 0 < K := by positivity
  -- the sums are bounded by the length of the interval
  have hsum_le : ∀ j, ‖∑ n ∈ Finset.Icc (a j) (b j),
      g n * F (P.orbitShift^[D * n + s j] (x j))‖ ≤ (Finset.Icc (a j) (b j)).card * K := by
    intro j
    refine (norm_sum_le_card_mul (B := C' * M) fun n _ => ?_).trans ?_
    · rw [norm_mul]
      exact mul_le_mul (hgC n) (F.norm_coe_le_norm _) (norm_nonneg _) hC0
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hlarge : ∀ j, ε / K * φ j ≤ (Finset.Icc (a j) (b j)).card := by
    intro j
    have h1 := (hbig j).le.trans (hsum_le j)
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    exact h1
  have hcard_pos : ∀ j, 0 < (Finset.Icc (a j) (b j)).card := by
    intro j
    have h1 := lt_of_lt_of_le (hbig j) (hsum_le j)
    have h2 : (0 : ℝ) ≤ ε * φ j := by positivity
    have h3 : (0 : ℝ) < (Finset.Icc (a j) (b j)).card * K := lt_of_le_of_lt h2 h1
    have h4 : (0 : ℝ) < (Finset.Icc (a j) (b j)).card := pos_of_mul_pos_left h3 hK0.le
    exact_mod_cast h4
  have hcard_le : ∀ j, ((Finset.Icc (a j) (b j)).card : ℝ) ≤ φ j := by
    intro j
    rw [Nat.card_Icc]
    have := ha j
    have := hb j
    exact_mod_cast (by omega : b j + 1 - a j ≤ φ j)
  -- the empirical data
  let base : ℕ → P.OrbitClosure := fun j => P.orbitShift^[s j] (x j)
  let d : EmpiricalData P :=
    { N := φ, lo := a, hi := b
      point := fun j n => (P.orbitShift^[D * n] (base j), 0)
      weight := fun _ n => conj (g n) }
  have hne : ∀ j, (d.window j).Nonempty := fun j => Finset.card_pos.mp (hcard_pos j)
  have hwC : ∀ j n, ‖d.weight j n‖ ≤ C' := fun j n => by
    show ‖conj (g n)‖ ≤ C'
    rw [Complex.norm_conj]
    exact hgC n
  obtain ⟨ψ, hψ, ξ, hξ⟩ :=
    exists_jointLimit_of_bounded d hwC (T := {0}) isCompact_singleton (fun _ _ => rfl) hne
  haveI := hξ.1
  have hae : ∀ᵐ z ∂ξ, z.2 ∈ weightBall C' :=
    ae_of_ae_map measurable_snd.aemeasurable
      (hξ.ae_weightBall_of hC0 (fun j n => hwC (ψ j) n)
        (Eventually.of_forall fun j => hne (ψ j)))
  have hF : MemLp (fun p : P.SysPoint => F p.1) 2 (ξ.map Prod.fst) :=
    MemLp.of_bound (F.continuous.comp continuous_fst).aestronglyMeasurable M
      (ae_of_all _ fun p => F.norm_coe_le_norm _)
  have hB : MemLp coord0 2 (ξ.map Prod.snd) :=
    MemLp.of_bound continuous_coord0.aestronglyMeasurable C'
      ((hξ.ae_weightBall_of hC0 (fun j n => hwC (ψ j) n)
        (Eventually.of_forall fun j => hne (ψ j))).mono fun y hy => hy 0)
  refine ⟨d.reindex ψ, base ∘ ψ, (hφ.comp hψ).tendsto_atTop, fun j => ha (ψ j),
    fun j => hb (ψ j), ⟨ε / K, by positivity, Eventually.of_forall fun j => hlarge (ψ j)⟩,
    fun j n => rfl, fun j n => rfl, ξ, hξ, hF, hB, ?_⟩
  -- the pairing is the limit of the normalized sums
  let Φ : P.JointPoint →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => conj (clampC C' (z.2 0)) * F z.1.1)
    ((Complex.continuous_conj.comp ((continuous_clampC C').comp
      ((continuous_apply 0).comp continuous_snd))).mul
      (F.continuous.comp (continuous_fst.comp continuous_fst)))
    (2 * C' * M) (fun z => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_clampC_le hC0 _) (F.norm_coe_le_norm _) (norm_nonneg _)
        (by positivity))
  have hint : ∫ z, Φ z ∂ξ = ∫ z, conj (z.2 0) * F z.1.1 ∂ξ := by
    refine integral_congr_ae (hae.mono fun z hz => ?_)
    show conj (clampC C' (z.2 0)) * F z.1.1 = _
    rw [clampC_of_norm_le (hz 0)]
  have havg : ∀ j, (d.reindex ψ).average Φ j = ((Finset.Icc (a (ψ j)) (b (ψ j))).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc (a (ψ j)) (b (ψ j)),
        g n * F (P.orbitShift^[D * n + s (ψ j)] (x (ψ j))) := by
    intro j
    rw [EmpiricalData.reindex_average]
    show ((Finset.Icc (a (ψ j)) (b (ψ j))).card : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (a (ψ j)) (b (ψ j)),
        Φ ((P.orbitShift^[D * n] (base (ψ j)), 0), weightPoint (fun n => conj (g n)) n) = _
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (ha (ψ j)).trans (Finset.mem_Icc.mp hn).1
    have hw : weightPoint (fun m => conj (g m)) n 0 = conj (g n) :=
      coord0_weightPoint (fun m => conj (g m)) hn1
    show conj (clampC C' (weightPoint (fun m => conj (g m)) n 0)) *
      F (P.orbitShift^[D * n] (P.orbitShift^[s (ψ j)] (x (ψ j)))) = _
    rw [hw, clampC_of_norm_le (by rw [Complex.norm_conj]; exact hgC n), Complex.conj_conj,
      ← Function.iterate_add_apply]
  have hbound : ∀ j, ε ≤ ‖(d.reindex ψ).average Φ j‖ := by
    intro j
    rw [havg, norm_mul, norm_inv, Complex.norm_natCast]
    have hc := hcard_pos (ψ j)
    rw [le_inv_mul_iff₀ (by exact_mod_cast hc)]
    have h1 := (mul_le_mul_of_nonneg_left (hcard_le (ψ j)) hε.le).trans (hbig (ψ j)).le
    rw [mul_comm] at h1
    exact h1
  have hlim : ε ≤ ‖∫ z, Φ z ∂ξ‖ :=
    ge_of_tendsto' ((continuous_norm.tendsto _).comp (hξ.2 Φ)) hbound
  rw [inner_pullSnd_pullFst hB hF]
  change ∫ z, conj (z.2 0) * F z.1.1 ∂ξ ≠ 0
  rw [← hint]
  intro h0
  rw [h0, norm_zero] at hlim
  linarith

end

end GelfondSarnak.Morphic
