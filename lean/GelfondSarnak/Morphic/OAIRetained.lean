import GelfondSarnak.Morphic.OAIRetainedZero
import GelfondSarnak.Morphic.OAIRetainedBlocks
import GelfondSarnak.Morphic.OAIDisconn
import GelfondSarnak.Morphic.OAICorrupt
import GelfondSarnak.Morphic.OAIRetainedCongr

/-!
# OAI Proposition 14.1: the retained predicate and (14.2)

OAI, Proposition 14.1 (Retained configurations): "For each closed line there is a predicate
`R_d(n_F) ∈ {0, 1}` with the following properties. Whenever it equals one: 1. all core line
occurrences are lit; no primitive specification with support contained in `F` qualifies at a trace
vertex; and fewer than `t₀` repeated center occurrences are unlit; 2. every fixed tree prime has
`O(B^ρ)` active components; fewer than `B^{1−2ρ}` fixed tree primes have more than one active
component; 3. fewer than `B^{1−2ρ}` nonfixed tree primes are corrupted. ... Moreover
`∑_d E |K_d(n)| ∏_j 1_Y(n + b_j)(1 − R_d(n_F)) ≪ exp(−B^{1+ε/2})`." and its proof: "Define `R_d`
by retaining the conditions obtained in Lemmas 14.3, 14.5 and 14.6. ... The zero exclusions
vanish with `K_d ∏_j 1_Y`. The other excluded classes have the stated absolute contribution by the
three lemmas, yielding (14.2)."

* `Retained`: the predicate `R_d` (core occurrences lit, no fixed qualification, fewer than `t₀`
  unlit repeated center occurrences, no `K` edge-disjoint gaps, fewer than `B^{1−2ρ}` fixed primes
  with several components, fewer than `B^{1−2ρ}` corrupted nonfixed primes);
* `retained_pointwise`: the pointwise inequality behind (14.2);
* `retained_complement_small`: (14.2), with the constant `4`;
* `nComp_le_of_retained`: property 2 (component bound) for retained configurations;
* `retained_congr`: `R_d` depends only on the residues modulo the fixed primes.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter

/-- The retained predicate `R_d` of OAI Proposition 14.1. -/
def Retained (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ} (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) :
    Prop :=
  CoreLit h B n (extSgn ε) (extLab e) x ∧ NoFixedQual h B D ε e x ∧
    unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e)) (repCenter B n (extLab e)) x <
      oaiT0 B ∧
    ¬ ManyGaps h B (oaiK B) ε e x ∧
    ((multiCompSet h B ε e x).card : ℝ) < B ^ (1 - 2 * oaiRho) ∧
    ((corruptSet h B n (extSgn ε) (extLab e)).card : ℝ) < B ^ (1 - 2 * oaiRho)

theorem tInd_nonneg' (P : Prop) : 0 ≤ tInd P := by unfold tInd; split_ifs <;> norm_num

theorem tInd_le_one' (P : Prop) : tInd P ≤ 1 := by unfold tInd; split_ifs <;> norm_num

theorem tInd_of_true {P : Prop} (hP : P) : tInd P = 1 := by unfold tInd; simp [hP]

theorem prod_indicator_mem_Icc (Y : Set ℤ) (s : Finset ℕ) (f : ℕ → ℤ) :
    0 ≤ ∏ j ∈ s, Y.indicator (fun _ => (1 : ℝ)) (f j) ∧
      ∏ j ∈ s, Y.indicator (fun _ => (1 : ℝ)) (f j) ≤ 1 := by
  have h0 : ∀ j ∈ s, 0 ≤ Y.indicator (fun _ => (1 : ℝ)) (f j) := fun j _ => by
    unfold Set.indicator; split_ifs <;> norm_num
  have h1 : ∀ j ∈ s, Y.indicator (fun _ => (1 : ℝ)) (f j) ≤ 1 := fun j _ => by
    unfold Set.indicator; split_ifs <;> norm_num
  exact ⟨Finset.prod_nonneg h0, Finset.prod_le_one₀ h0 h1⟩

/-- The pointwise inequality behind (14.2). -/
theorem retained_pointwise (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ}
    (hlab0 : ∀ d ∈ D, d ≠ 0) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (ht0 : (oaiT0 B : ℝ) ≤ B ^ oaiRho)
    (w : ℕ → ℤ → ℝ) (hw : ∀ d x, 0 ≤ w d x ∧ w d x ≤ 1)
    (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) :
    |lineKernel B h w ε e x| *
        (∏ j ∈ Finset.range (n + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
          (x + lineOffset h ε e j)) * tInd (¬ Retained h B D ε e x) ≤
      kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
          tInd (oaiT0 B ≤ unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e))
            (repCenter B n (extLab e)) x) +
        (tInd (GapClass h B ε e) + tInd (DisconnClass h B ε e) + tInd (CorruptClass h B ε e)) *
          kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x := by
  set K := |lineKernel B h w ε e x| with hK
  set P := ∏ j ∈ Finset.range (n + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
    (x + lineOffset h ε e j) with hP
  set km := kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x with hkm
  have hK0 : 0 ≤ K := abs_nonneg _
  have hKkm : K ≤ km := abs_lineKernel_le_kerMaj B h w hw ε e x
  have hkm0 : 0 ≤ km := kerMaj_nonneg _ _ _ _ _
  obtain ⟨hP0, hP1⟩ := prod_indicator_mem_Icc (oaiY B h D) (Finset.range (n + 1))
    (fun j => x + lineOffset h ε e j)
  have hKP : K * P ≤ km := by nlinarith
  have hrhs0 : 0 ≤ km * tInd (oaiT0 B ≤ unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e))
      (repCenter B n (extLab e)) x) := mul_nonneg hkm0 (tInd_nonneg' _)
  have hcls0 : 0 ≤ tInd (GapClass h B ε e) + tInd (DisconnClass h B ε e) +
      tInd (CorruptClass h B ε e) := by
    have := tInd_nonneg' (GapClass h B ε e)
    have := tInd_nonneg' (DisconnClass h B ε e)
    have := tInd_nonneg' (CorruptClass h B ε e)
    linarith
  have hrhs1 : 0 ≤ (tInd (GapClass h B ε e) + tInd (DisconnClass h B ε e) +
      tInd (CorruptClass h B ε e)) * km := mul_nonneg hcls0 hkm0
  -- the class terms bound `km` as soon as one indicator is one
  have hcls : ∀ (Q : Prop), (Q = GapClass h B ε e ∨ Q = DisconnClass h B ε e ∨
      Q = CorruptClass h B ε e) → Q → km ≤ (tInd (GapClass h B ε e) +
        tInd (DisconnClass h B ε e) + tInd (CorruptClass h B ε e)) * km := by
    intro Q hQ hq
    have hg := tInd_nonneg' (GapClass h B ε e)
    have hd := tInd_nonneg' (DisconnClass h B ε e)
    have hc := tInd_nonneg' (CorruptClass h B ε e)
    have hone : 1 ≤ tInd (GapClass h B ε e) + tInd (DisconnClass h B ε e) +
        tInd (CorruptClass h B ε e) := by
      rcases hQ with rfl | rfl | rfl
      · rw [tInd_of_true hq]; linarith
      · rw [tInd_of_true hq]; linarith
      · rw [tInd_of_true hq]; linarith
    nlinarith
  by_cases hR : Retained h B D ε e x
  · have h0 : tInd (¬ Retained h B D ε e x) = 0 := by unfold tInd; simp [hR]
    rw [h0, mul_zero]
    linarith
  rw [tInd_of_true hR, mul_one]
  by_cases hc : CoreLit h B n (extSgn ε) (extLab e) x
  swap
  · rw [hK, lineKernel_eq_zero_of_not_coreLit B h w ε e x hc]; simp; linarith
  by_cases hq : NoFixedQual h B D ε e x
  swap
  · rw [hP, prod_oaiY_eq_zero_of_not_noFixedQual h B D ε e x hq]; simp; linarith
  by_cases hu : unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e))
      (repCenter B n (extLab e)) x < oaiT0 B
  swap
  · rw [tInd_of_true (not_lt.1 hu), mul_one]; linarith
  by_cases hg : ManyGaps h B (oaiK B) ε e x
  · have := hcls _ (Or.inl rfl) ⟨x, hq, hg⟩; linarith
  have hlab0' : ∀ i < n, extLab e i ≠ 0 := fun i hi => by
    rw [extLab_of_lt e hi]; exact hlab0 _ (e ⟨i, hi⟩).2
  have hband' : ∀ i < n, (extLab e i).primeFactors ⊆ bandSet B := fun i hi => by
    rw [extLab_of_lt e hi]; exact hband _ (e ⟨i, hi⟩).2
  have hcut : ((cutEdges h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) x).card : ℝ) ≤
      B ^ oaiRho := by
    have h1 := card_cutEdges_le_unlit h B hlab0' hband' hc
    have h2 : ((cutEdges h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) x).card : ℝ) ≤
        (oaiT0 B : ℝ) := by exact_mod_cast (h1.trans hu.le)
    linarith
  by_cases hm : ((multiCompSet h B ε e x).card : ℝ) < B ^ (1 - 2 * oaiRho)
  swap
  · have := hcls _ (Or.inr (Or.inl rfl)) ⟨x, hg, hcut, not_lt.1 hm⟩; linarith
  by_cases hcor : ((corruptSet h B n (extSgn ε) (extLab e)).card : ℝ) < B ^ (1 - 2 * oaiRho)
  swap
  · have := hcls _ (Or.inr (Or.inr rfl)) (not_lt.1 hcor); linarith
  exact absurd ⟨hc, hq, hu, hg, hm, hcor⟩ hR

/-- `t₀ = ⌈B^{4ε}⌉ ≤ B^ρ` for large `B`. -/
theorem oaiT0_le_rpow_rho : ∀ᶠ B : ℝ in atTop, (oaiT0 B : ℝ) ≤ B ^ oaiRho := by
  have hpos : 0 < oaiRho - 4 * oaiEps := by unfold oaiRho oaiEps; norm_num
  filter_upwards [(tendsto_rpow_atTop hpos).eventually_ge_atTop 2, eventually_ge_atTop (1 : ℝ)]
    with B hB2 hB1
  have hB0 : 0 < B := by linarith
  have h1 : 1 ≤ B ^ (4 * oaiEps) := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
  have hsplit : B ^ oaiRho = B ^ (4 * oaiEps) * B ^ (oaiRho - 4 * oaiEps) := by
    rw [← Real.rpow_add hB0]; ring_nf
  have hceil : (oaiT0 B : ℝ) ≤ B ^ (4 * oaiEps) + 1 := by
    unfold oaiT0
    exact (Nat.ceil_lt_add_one (by positivity)).le
  rw [hsplit]
  nlinarith

/-- OAI (14.2): the discarded configurations have total absolute contribution at most
`4 exp(−B^{1+ε/2})`. -/
theorem retained_complement_small (h : ℕ) (τ C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∀ w : ℕ → ℤ → ℝ, (∀ d x, 0 ≤ w d x ∧ w d x ≤ 1) →
      ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D,
        resAvg B (fun x => |lineKernel B h w ε e x| *
          (∏ j ∈ Finset.range (oaiEll B + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
            (x + lineOffset h ε e j)) * tInd (¬ Retained h B D ε e x)) ≤
        4 * Real.exp (-B ^ (1 + oaiEps / 2)) := by
  filter_upwards [unlitClass_small h τ C₀ hC₀, gapClass_small h τ C₀ hC₀,
    disconnClass_small h τ C₀ hC₀, corruptClass_small h τ C₀ hC₀, oaiT0_le_rpow_rho]
    with B hU hG hDc hC hT
  intro H D hadm w hw
  have hlab0 : ∀ d ∈ D, d ≠ 0 := fun d hd => by
    have := (hadm.2.2 d hd).2.2.1; omega
  have hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B := fun d hd p hp => (hadm.2.2 d hd).2.1 p hp
  set n := oaiEll B
  have hstep : ∀ (ε : Fin n → Bool) (e : Fin n → D),
      resAvg B (fun x => |lineKernel B h w ε e x| *
          (∏ j ∈ Finset.range (n + 1), (oaiY B h D).indicator (fun _ => (1 : ℝ))
            (x + lineOffset h ε e j)) * tInd (¬ Retained h B D ε e x)) ≤
        resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
          tInd (oaiT0 B ≤ unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e))
            (repCenter B n (extLab e)) x)) +
        (tInd (GapClass h B ε e) * resAvg B (kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e))) +
          tInd (DisconnClass h B ε e) *
            resAvg B (kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e))) +
          tInd (CorruptClass h B ε e) *
            resAvg B (kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)))) := by
    intro ε e
    refine (resAvg_mono B fun x => retained_pointwise h B D hlab0 hband hT w hw ε e x).trans
      (le_of_eq ?_)
    unfold resAvg
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  set km : (Fin n → Bool) → (Fin n → D) → ℝ := fun ε e =>
    resAvg B (kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e))) with hkm
  set U : (Fin n → Bool) → (Fin n → D) → ℝ := fun ε e =>
    resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
      tInd (oaiT0 B ≤ unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e))
        (repCenter B n (extLab e)) x)) with hUdef
  have hsum := Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) =>
    Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hstep ε e
  have hsplit : ∑ ε : Fin n → Bool, ∑ e : Fin n → D, (U ε e +
      (tInd (GapClass h B ε e) * km ε e + tInd (DisconnClass h B ε e) * km ε e +
        tInd (CorruptClass h B ε e) * km ε e)) =
      ∑ ε : Fin n → Bool, ∑ e : Fin n → D, U ε e +
        ∑ ε : Fin n → Bool, ∑ e : Fin n → D, tInd (GapClass h B ε e) * km ε e +
        ∑ ε : Fin n → Bool, ∑ e : Fin n → D, tInd (DisconnClass h B ε e) * km ε e +
        ∑ ε : Fin n → Bool, ∑ e : Fin n → D, tInd (CorruptClass h B ε e) * km ε e := by
    simp only [Finset.sum_add_distrib]; ring
  have h1 := hU H D hadm
  have h2 := hG H D hadm
  have h3 := hDc H D hadm
  have h4 := hC H D hadm
  simp only [hkm, hUdef] at hsplit
  linarith

/-- Property 2 of OAI Proposition 14.1 (component bound): for a retained configuration every fixed
prime of `S` has `M · #components ≤ |V| + M (1 + t₀ + 2K)` whenever `2M ≤ L + 2`. -/
theorem nComp_le_of_retained (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ}
    (hlab0 : ∀ d ∈ D, d ≠ 0) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) (hR : Retained h B D ε e x) {M : ℕ}
    (hM : 0 < M) (hML : 2 * M ≤ oaiSpecLen B + 2) :
    ∀ p ∈ fixedSet B n (extLab e), p ∈ bandSet B →
      M * (lineTree n (pathOff h (extSgn ε) (extLab e))).nComp
          (actSet h n (extSgn ε) (extLab e) p x) ≤
        (lineTree n (pathOff h (extSgn ε) (extLab e))).V.card +
          M * (1 + oaiT0 B + 2 * oaiK B) := by
  obtain ⟨hc, -, hu, hg, -, -⟩ := hR
  have hlab0' : ∀ i < n, extLab e i ≠ 0 := fun i hi => by
    rw [extLab_of_lt e hi]; exact hlab0 _ (e ⟨i, hi⟩).2
  have hband' : ∀ i < n, (extLab e i).primeFactors ⊆ bandSet B := fun i hi => by
    rw [extLab_of_lt e hi]; exact hband _ (e ⟨i, hi⟩).2
  have hcut := (card_cutEdges_le_unlit h B hlab0' hband' hc).trans hu.le
  intro p hpF hpS
  have key := nComp_le_of_not_manyGaps h B (oaiK B) ε e x hg hM hML p hpF hpS
  have := Nat.mul_le_mul_left M (Nat.add_le_add_right (Nat.add_le_add_left hcut 1) (2 * oaiK B))
  omega

/-- `R_d` depends only on the residues modulo the fixed primes: OAI, Proposition 14.1, "a predicate
`R_d(n_F)`". -/
theorem retained_congr (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ} (hsq : ∀ d ∈ D, Squarefree d)
    (ε : Fin n → Bool) (e : Fin n → D) {x x' : ℤ}
    (hx : FixedEq (fixedSet B n (extLab e)) x x') :
    Retained h B D ε e x ↔ Retained h B D ε e x' := by
  unfold Retained
  have hm : multiCompSet h B ε e x = multiCompSet h B ε e x' := by
    unfold multiCompSet
    refine Finset.filter_congr fun p hp => ?_
    rw [actSet_congr hp hx]
  rw [coreLit_congr hx, noFixedQual_congr h B D ε e hsq hx,
    unlitCount_congr B _ hx, manyGaps_congr h B (oaiK B) ε e hx, hm]

end

end GelfondSarnak.Morphic
