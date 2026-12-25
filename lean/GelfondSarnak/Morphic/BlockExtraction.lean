import GelfondSarnak.Morphic.Extraction
import GelfondSarnak.Morphic.Blocks
import GelfondSarnak.Morphic.ProofInputs

/-!
# Extraction for `d:block` (Appendix E, proof of `d:block`, second paragraph)

If `d:block-eq` fails along partitions with `o(N)` blocks, choose on every block
a point `x_I` and a tag `τ_I ∈ {±1, ±i}` with `Re(τ_I s_I) ≥ |s_I|/2` for the block
sum `s_I`. Following the point with step `D` and keeping the tag on the block
gives an array with at most `J_N = o(N)` resets and finitely many tags; a joint
empirical limit along a subsequence has pairing with real part at least `ε/2`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

variable {P : MorphicPresentation}

/-- Joint limits give full measure to closed sets containing all sample points. -/
theorem IsJointLimit.ae_mem_of_closed {d : EmpiricalData P} {ξ : Measure P.JointPoint}
    (h : IsJointLimit d ξ) {S : Set P.JointPoint} (hS : IsClosed S)
    (hmem : ∀ j n, n ∈ d.window j → d.sample j n ∈ S)
    (hne : ∀ᶠ j in atTop, (d.window j).Nonempty) : ∀ᵐ z ∂ξ, z ∈ S := by
  haveI := h.1
  have h1 := h.measure_closed_eq_one hS hmem hne
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hS.measurableSet).mpr h1

/-- Paper, proof of `d:block` (extraction step): a failure of `d:block-eq` yields
a tagged joint empirical limit with few resets and nonzero pairing. -/
theorem blockExtraction : BlockExtraction := by
  intro P D F b C hD hbC hnot
  unfold BlockOrthogonality at hnot
  push_neg at hnot
  obtain ⟨starts, hpart, hsparse, ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose x hbig using hφP
  set C' : ℝ := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hbC' : ∀ N n, ‖b N n‖ ≤ C' := fun N n => (hbC N n).trans (le_max_left _ _)
  set M : ℝ := ‖F‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  -- the scales are positive
  have hN1 : ∀ j, 1 ≤ φ j := by
    intro j
    by_contra h0
    push_neg at h0
    have hsub := (hpart (φ j)).1
    have hI : Finset.Icc 1 (φ j) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hI] at hsub
    have hemp : starts (φ j) = ∅ := Finset.subset_empty.mp hsub
    have h1 := hbig j
    rw [hemp, Finset.sum_empty] at h1
    have h2 : (0 : ℝ) ≤ ε * φ j := by positivity
    linarith
  -- block sums, tags, block starts and the tagged array
  let S : ℕ → Finset ℕ := fun j => starts (φ j)
  let bsum : ℕ → ℕ → ℂ := fun j a =>
    ∑ n ∈ block (S j) (φ j) a, b (φ j) n * F (P.orbitShift^[D * (n - a)] (x j a))
  let tag : ℕ → ℕ → ℂ := fun j a => tagOf (bsum j a)
  let bs : ℕ → ℕ → ℕ := fun j n => blockStart (S j) n
  let d : EmpiricalData P :=
    { N := φ, lo := fun _ => 1, hi := φ
      point := fun j n => (P.orbitShift^[D * (n - bs j n)] (x j (bs j n)), tag j (bs j n))
      weight := fun j n => conj (b (φ j) n) }
  have hne : ∀ j, (d.window j).Nonempty := fun j =>
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1 j⟩⟩
  have hwC : ∀ j n, ‖d.weight j n‖ ≤ C' := fun j n => by
    show ‖conj (b (φ j) n)‖ ≤ C'
    rw [Complex.norm_conj]
    exact hbC' _ _
  obtain ⟨ψ, hψ, ξ, hξ⟩ := exists_jointLimit_of_bounded d hwC tagSet_finite.isCompact
    (fun j n => tagOf_mem _) hne
  haveI := hξ.1
  -- support of the limit
  let Sset : Set P.JointPoint := {z | ‖z.1.2‖ ≤ 1 ∧ z.2 ∈ weightBall C'}
  have hSset : IsClosed Sset :=
    (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_fst))
      continuous_const).inter ((isClosed_weightBall C').preimage continuous_snd)
  have hae : ∀ᵐ z ∂ξ, z ∈ Sset :=
    hξ.ae_mem_of_closed hSset
      (fun j n _ => ⟨norm_le_one_of_mem_tagSet (tagOf_mem _),
        weightPoint_mem_weightBall hC0 (fun m => hwC (ψ j) m) n⟩)
      (Eventually.of_forall fun j => hne (ψ j))
  have hΦ : MemLp (fun p : P.SysPoint => p.2 * F p.1) 2 (ξ.map Prod.fst) := by
    refine MemLp.of_bound
      (continuous_snd.mul (F.continuous.comp continuous_fst)).aestronglyMeasurable M ?_
    have hmeas : MeasurableSet {p : P.SysPoint | ‖p.2 * F p.1‖ ≤ M} :=
      (isClosed_le (continuous_norm.comp (continuous_snd.mul (F.continuous.comp continuous_fst)))
        continuous_const).measurableSet
    rw [ae_map_iff measurable_fst.aemeasurable hmeas]
    filter_upwards [hae] with z hz
    rw [norm_mul]
    calc ‖z.1.2‖ * ‖F z.1.1‖ ≤ 1 * M :=
          mul_le_mul hz.1 (F.norm_coe_le_norm _) (norm_nonneg _) zero_le_one
      _ = M := one_mul _
  have hB : MemLp coord0 2 (ξ.map Prod.snd) :=
    MemLp.of_bound continuous_coord0.aestronglyMeasurable C'
      ((hξ.ae_weightBall_of hC0 (fun j n => hwC (ψ j) n)
        (Eventually.of_forall fun j => hne (ψ j))).mono fun y hy => hy 0)
  -- few resets
  have hfew : (d.reindex ψ).FewResets D := by
    unfold EmpiricalData.FewResets
    refine squeeze_zero (fun j => by positivity) (fun j => ?_)
      (hsparse.comp (hφ.comp hψ).tendsto_atTop)
    show _ ≤ ((starts (φ (ψ j))).card : ℝ) / (φ (ψ j) : ℝ)
    have hN : (0 : ℝ) < φ (ψ j) := by exact_mod_cast hN1 _
    have hNeq : ((d.reindex ψ).N j : ℝ) = φ (ψ j) := rfl
    rw [hNeq, div_le_div_iff_of_pos_right hN]
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => n + 1) (fun n hn => ?_)
      (fun n _ m _ h => by simpa using h))
    simp only [Finset.mem_coe, Finset.mem_filter] at hn
    show n + 1 ∈ starts (φ (ψ j))
    by_contra hns
    apply hn.2
    have heq : bs (ψ j) (n + 1) = bs (ψ j) n := blockStart_succ hns
    have hle : bs (ψ j) n ≤ n := blockStart_le _ _
    show (P.orbitShift^[D * (n + 1 - bs (ψ j) (n + 1))] (x (ψ j) (bs (ψ j) (n + 1))),
        tag (ψ j) (bs (ψ j) (n + 1))) =
      (P.orbitShift^[D] (P.orbitShift^[D * (n - bs (ψ j) n)] (x (ψ j) (bs (ψ j) n))),
        tag (ψ j) (bs (ψ j) n))
    rw [heq, ← Function.iterate_add_apply,
      show D * (n + 1 - bs (ψ j) n) = D + D * (n - bs (ψ j) n) by
        rw [show n + 1 - bs (ψ j) n = (n - bs (ψ j) n) + 1 by omega, mul_add, mul_one,
          add_comm]]
  have hfin : (d.reindex ψ).FiniteTags :=
    tagSet_finite.subset (by rintro _ ⟨⟨j, n⟩, rfl⟩; exact tagOf_mem _)
  refine ⟨d.reindex ψ, φ ∘ ψ, hφ.comp hψ, fun j => rfl, fun j => rfl, fun j => rfl,
    fun j n => rfl, hfew, hfin, ξ, hξ, hΦ, hB, ?_⟩
  -- the pairing is the limit of the tagged block averages
  let Φ : P.JointPoint →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => conj (clampC C' (z.2 0)) * (clampC 1 z.1.2 * F z.1.1))
    ((Complex.continuous_conj.comp ((continuous_clampC C').comp
      ((continuous_apply 0).comp continuous_snd))).mul
      (((continuous_clampC 1).comp (continuous_snd.comp continuous_fst)).mul
        (F.continuous.comp (continuous_fst.comp continuous_fst))))
    (2 * C' * (2 * 1 * M)) (fun z => by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_clampC_le hC0 _)
        (mul_le_mul (norm_clampC_le zero_le_one _) (F.norm_coe_le_norm _) (norm_nonneg _)
          (by positivity)) (by positivity) (by positivity))
  have hint : ∫ z, Φ z ∂ξ = ∫ z, conj (z.2 0) * (z.1.2 * F z.1.1) ∂ξ := by
    refine integral_congr_ae (hae.mono fun z hz => ?_)
    show conj (clampC C' (z.2 0)) * (clampC 1 z.1.2 * F z.1.1) = _
    rw [clampC_of_norm_le (hz.2 0), clampC_of_norm_le hz.1]
  have havg : ∀ j, (d.reindex ψ).average Φ j =
      ((φ (ψ j) : ℂ))⁻¹ * ∑ a ∈ S (ψ j), tag (ψ j) a * bsum (ψ j) a := by
    intro j
    rw [EmpiricalData.reindex_average, EmpiricalData.average_eq]
    have hw : d.window (ψ j) = Finset.Icc 1 (φ (ψ j)) := rfl
    rw [hw, Nat.card_Icc, Nat.add_sub_cancel]
    congr 1
    rw [sum_Icc_eq_sum_blocks (hpart _) (hN1 _)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hbs : bs (ψ j) n = a := blockStart_of_mem_block (hpart _) (hN1 _) ha hn
    have hn1 : 1 ≤ n := one_le_of_mem_block (hpart _) ha hn
    have hw0 : weightPoint (fun m => conj (b (φ (ψ j)) m)) n 0 = conj (b (φ (ψ j)) n) :=
      coord0_weightPoint _ hn1
    show conj (clampC C' (weightPoint (fun m => conj (b (φ (ψ j)) m)) n 0)) *
        (clampC 1 (tag (ψ j) (bs (ψ j) n)) *
          F (P.orbitShift^[D * (n - bs (ψ j) n)] (x (ψ j) (bs (ψ j) n)))) =
      tag (ψ j) a * (b (φ (ψ j)) n * F (P.orbitShift^[D * (n - a)] (x (ψ j) a)))
    rw [hw0, hbs, clampC_of_norm_le (by rw [Complex.norm_conj]; exact hbC' _ _),
      Complex.conj_conj, clampC_of_norm_le (norm_le_one_of_mem_tagSet (tagOf_mem _))]
    ring
  have hre : ∀ j, ε / 2 ≤ ((d.reindex ψ).average Φ j).re := by
    intro j
    rw [havg j, show ((φ (ψ j) : ℂ))⁻¹ = (((φ (ψ j) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    have hN : (0 : ℝ) < φ (ψ j) := by exact_mod_cast hN1 _
    rw [le_inv_mul_iff₀ hN]
    have h1 := hbig (ψ j)
    calc (φ (ψ j) : ℝ) * (ε / 2) = (ε * φ (ψ j)) / 2 := by ring
      _ ≤ (∑ a ∈ S (ψ j), ‖bsum (ψ j) a‖) / 2 := by
          have : ε * φ (ψ j) ≤ ∑ a ∈ S (ψ j), ‖bsum (ψ j) a‖ := h1.le
          linarith
      _ = ∑ a ∈ S (ψ j), ‖bsum (ψ j) a‖ / 2 := by rw [Finset.sum_div]
      _ ≤ ∑ a ∈ S (ψ j), (tag (ψ j) a * bsum (ψ j) a).re :=
          Finset.sum_le_sum fun a _ => re_tagOf_mul _
  have hlim : ε / 2 ≤ (∫ z, Φ z ∂ξ).re :=
    ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (hξ.2 Φ)) hre
  rw [inner_pullSnd_pullFst hB hΦ]
  change ∫ z, conj (z.2 0) * (z.1.2 * F z.1.1) ∂ξ ≠ 0
  rw [← hint]
  intro h0
  rw [h0, Complex.zero_re] at hlim
  linarith

end

end GelfondSarnak.Morphic
