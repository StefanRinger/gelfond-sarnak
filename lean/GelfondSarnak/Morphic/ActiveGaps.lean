import GelfondSarnak.Morphic.PisotSequences
import GelfondSarnak.Morphic.DominantGrowth

/-!
# Lemma d:active-gaps

Paper, subsection d:returns, case `ρ < 1`, Lemma d:active-gaps: "The distance between
consecutive active occurrences in a legal word is bounded by a fixed constant." The paper's proof
uses the trace form (d:return-trace) of the lengths; here the same conclusion is reached without
traces. Two legal segments with the same active endpoints and only passive letters between them
differ by a return row `W` (Lemma d:return-space, second assertion) without active entries. The
integer sequence `W L_m` satisfies the recurrence `X^{i₀} f_Λ` (the trace relation on `𝓡`) and
is `o(Λ^m)` (d:dominant-component in growth form, `dominantDescendantGrowth_of`), so it vanishes
(`eq_zero_of_pisot_recurrence`). Hence `V L_{i₀}` depends only on the endpoints, and every entry
of `L_{i₀}` is at least one.

* `activeGaps_of`.
* `returnRecoding_of : ReturnRecodingGaps → ReturnRecoding`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Polynomial
open scoped Matrix

namespace MorphicPresentation

variable (D : MorphicPresentation)

theorem pow_mulVec_lenColQ (m : ℕ) (c : D.Letter) :
    (D.incidenceQ ^ m *ᵥ D.lenColQ) c = (D.tileLen m c : ℚ) := by
  induction m generalizing c with
  | zero => simp [lenColQ]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have h1 : (D.incidenceQ *ᵥ (D.incidenceQ ^ m *ᵥ D.lenColQ)) c =
        ∑ j, D.incidenceQ c j * (D.incidenceQ ^ m *ᵥ D.lenColQ) j := rfl
    rw [h1]
    simp only [ih]
    rw [D.tileLen_succ]
    simp only [incidenceQ, Matrix.map_apply, Matrix.mulVec, dotProduct]
    push_cast
    rfl

theorem dotProduct_pow_mulVec_lenColQ (w : D.Letter → ℤ) (m : ℕ) :
    (fun x => (w x : ℚ)) ⬝ᵥ (D.incidenceQ ^ m *ᵥ D.lenColQ) =
      ((∑ x, w x * D.tileLen m x : ℤ) : ℚ) := by
  simp only [dotProduct, D.pow_mulVec_lenColQ]
  push_cast
  rfl

theorem aeval_shift_rowSeq (w : D.Letter → ℤ) (p : ℚ[X]) (j : ℕ) :
    aeval seqShiftOp (p.map (algebraMap ℚ ℂ))
        (fun m => ((∑ x, w x * D.tileLen m x : ℤ) : ℂ)) j =
      (((fun x => (w x : ℚ)) ⬝ᵥ ((D.incidenceQ ^ j * aeval D.incidenceQ p) *ᵥ D.lenColQ) : ℚ) :
        ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, map_add, mul_add,
      Matrix.add_mulVec, dotProduct_add, Rat.cast_add]
  | monomial k a =>
    have hR : D.incidenceQ ^ j * aeval D.incidenceQ (monomial k a) =
        a • D.incidenceQ ^ (j + k) := by
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_smul_comm, ← pow_add]
    rw [hR, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, D.dotProduct_pow_mulVec_lenColQ,
      Polynomial.map_monomial, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      Pi.smul_apply, seqShiftOp_pow_apply, smul_eq_mul]
    push_cast
    simp

/-- In the case `ρ < 1`: an integer row of `𝓡` without active entries kills `L_{i₀}`. The
sequence `W L_m` is an integer sequence, annihilated by `X^{i₀} f_Λ` (the trace relation on `𝓡`)
and of growth `o(Λ^m)` (its support consists of strict descendants of `a₀`). -/
theorem rowSeq_eq_zero (hD : D.Decorated) (ν : Measure D.OrbitClosure)
    (hprob : IsProbabilityMeasure ν) (herg : Ergodic D.orbitShift ν) {a₀ : D.Letter}
    (hgr : D.Growing a₀) (hmass : 0 < D.letterMass ν a₀)
    (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) {Λ : ℝ}
    (hCP : D.ComponentPerron a₀ Λ) (hP : IsPisot Λ) {i0 : ℕ}
    (hann : D.ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ)))
    (w : D.Letter → ℤ) (hw : (fun x => (w x : ℚ)) ∈ D.returnSpace a₀)
    (hwact : ∀ x, D.Active a₀ x → w x = 0) :
    ∑ x, w x * D.tileLen i0 x = 0 := by
  obtain ⟨hΛ1, r, hrpos, hr0, heig⟩ := hCP
  have hΛ : 0 < Λ := by linarith
  set n : ℕ → ℤ := fun m => ∑ x, w x * D.tileLen m x with hn
  set G : ℕ → ℂ := fun m => (n m : ℂ) with hG
  set H : ℕ → ℂ := fun m => G (m + i0) with hH
  set fC : ℂ[X] := (minpoly ℤ Λ).map (algebraMap ℤ ℂ) with hfC
  have hrecG : aeval seqShiftOp (X ^ i0 * fC) G = 0 := by
    have hmap : (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) =
        X ^ i0 * fC := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_map, hfC]
      congr 2
    rw [← hmap]
    funext j
    rw [D.aeval_shift_rowSeq w _ j, hann _ hw j, Rat.cast_zero]
    rfl
  have hrecH : aeval seqShiftOp fC H = 0 := by
    rw [mul_comm, map_mul, Module.End.mul_apply, map_pow, aeval_X] at hrecG
    have hSG : (seqShiftOp ^ i0) G = H := by
      funext m
      rw [seqShiftOp_pow_apply]
    rwa [hSG] at hrecG
  -- growth `o(Λ^m)`
  have hDDG : ∀ x, w x ≠ 0 → Tendsto (fun m => (D.tileLen m x : ℝ) / Λ ^ m) atTop (𝓝 0) := by
    intro x hx
    have hreach : D.Reaches a₀ x := by
      by_contra h
      apply hx
      have := D.returnSpace_support hw x h
      exact_mod_cast this
    have hnact : ¬ D.Active a₀ x := fun h => hx (hwact x h)
    exact dominantDescendantGrowth_of D hD ν hprob herg a₀ hgr hmass hpred Λ r hrpos hr0 heig x
      hreach fun h => hnact ⟨hreach, h⟩
  have hterm : ∀ x, Tendsto (fun m => |(w x : ℝ)| * ((D.tileLen m x : ℝ) / Λ ^ m)) atTop
      (𝓝 0) := by
    intro x
    by_cases hx : w x = 0
    · simp [hx]
    · simpa using (hDDG x hx).const_mul |(w x : ℝ)|
  have hsum := tendsto_finsetSum Finset.univ fun x _ => hterm x
  rw [Finset.sum_const_zero] at hsum
  have htl : ∀ m x, (0 : ℝ) ≤ (D.tileLen m x : ℝ) := fun m x => by
    simp [tileLen]
  have hT : Tendsto (fun m => |(n m : ℝ)| / Λ ^ m) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => by positivity) (fun m => ?_) hsum
    rw [div_le_iff₀ (pow_pos hΛ m), Finset.sum_mul]
    calc |(n m : ℝ)| = |∑ x, (w x : ℝ) * (D.tileLen m x : ℝ)| := by
          rw [hn]
          push_cast
          rfl
      _ ≤ ∑ x, |(w x : ℝ) * (D.tileLen m x : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |(w x : ℝ)| * ((D.tileLen m x : ℝ) / Λ ^ m) * Λ ^ m := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (htl m x)]
          field_simp
  have hgrowth : Tendsto (fun m => ‖H m‖ / Λ ^ m) atTop (𝓝 0) := by
    have := (hT.comp (tendsto_add_atTop_nat i0)).mul_const (Λ ^ i0)
    rw [zero_mul] at this
    refine this.congr fun m => ?_
    simp only [Function.comp_apply, hH, hG, Complex.norm_intCast, pow_add]
    field_simp
  have hzero := eq_zero_of_pisot_recurrence hP (fun m => ⟨n (m + i0), rfl⟩) hrecH hgrowth
  have h0 := congrFun hzero 0
  simp only [hH, hG, zero_add, Pi.zero_apply, Int.cast_eq_zero] at h0
  exact h0

/-- Paper, Lemma d:active-gaps: in the case `ρ < 1` (`Λ` Pisot and the trace relation
`𝓡 M^{i₀} f_Λ(M) u = 0`), the distance between consecutive active occurrences in a legal word is
bounded by a fixed constant: a legal word `a s b` with active `a, b` and only passive letters in
`s` has `|s| ≤ K`. -/
theorem activeGaps_of (hD : D.Decorated) (ν : Measure D.OrbitClosure)
    (hprob : IsProbabilityMeasure ν) (herg : Ergodic D.orbitShift ν) {a₀ : D.Letter}
    (hgr : D.Growing a₀) (hmass : 0 < D.letterMass ν a₀)
    (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) {Λ : ℝ}
    (hCP : D.ComponentPerron a₀ Λ) (hP : IsPisot Λ) {i0 : ℕ}
    (hann : D.ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ))) :
    ∃ K : ℕ, ∀ (a b : D.Letter) (s : List D.Letter), D.Active a₀ a → D.Active a₀ b →
      (∀ x ∈ s, ¬ D.Active a₀ x) → D.Legal a₀ (a :: s ++ [b]) → s.length ≤ K := by
  classical
  set ref : D.Letter → D.Letter → ℤ := fun a b =>
    if h : ∃ s : List D.Letter, (∀ x ∈ s, ¬ D.Active a₀ x) ∧ D.Legal a₀ (a :: s ++ [b]) then
      ((a :: h.choose).map (D.tileLen i0)).sum else 0 with href
  set K : ℤ := ∑ a, ∑ b, |ref a b| with hK
  refine ⟨K.toNat, fun a b s ha hb hs hleg => ?_⟩
  have hex : ∃ s : List D.Letter, (∀ x ∈ s, ¬ D.Active a₀ x) ∧ D.Legal a₀ (a :: s ++ [b]) :=
    ⟨s, hs, hleg⟩
  obtain ⟨s₀, hs₀p, hs₀l, hrefab⟩ : ∃ s₀ : List D.Letter, (∀ x ∈ s₀, ¬ D.Active a₀ x) ∧
      D.Legal a₀ (a :: s₀ ++ [b]) ∧ ref a b = ((a :: s₀).map (D.tileLen i0)).sum :=
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by simp only [href, dif_pos hex]⟩
  -- the difference row
  set w : D.Letter → ℤ := fun x => ((a :: s).count x : ℤ) - ((a :: s₀).count x : ℤ) with hw
  have hwR : (fun x => (w x : ℚ)) ∈ D.returnSpace a₀ := by
    have := D.wordRow_sub_mem_returnSpace hD.2.1 ha hb hleg hs₀l
    convert this using 1
    funext x
    simp [hw, wordRow]
  have hwact : ∀ x, D.Active a₀ x → w x = 0 := by
    intro x hx
    have h1 : x ∉ s := fun h => hs x h hx
    have h2 : x ∉ s₀ := fun h => hs₀p x h hx
    simp only [hw, List.count_cons, List.count_eq_zero_of_not_mem h1,
      List.count_eq_zero_of_not_mem h2, sub_self]
  have hzero := D.rowSeq_eq_zero hD ν hprob herg hgr hmass hpred hCP hP hann w hwR hwact
  have hsum_eq : ((a :: s).map (D.tileLen i0)).sum = ((a :: s₀).map (D.tileLen i0)).sum := by
    rw [D.sum_map_eq_sum_count, D.sum_map_eq_sum_count]
    have : ∑ x, w x * D.tileLen i0 x =
        ∑ c, ((a :: s).count c : ℤ) * D.tileLen i0 c - ∑ c, ((a :: s₀).count c : ℤ) * D.tileLen i0 c := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hw]
      ring
    linarith
  have hlen : ((a :: s).length : ℤ) ≤ ((a :: s).map (D.tileLen i0)).sum := by
    have h1 : ∀ y, (1 : ℤ) ≤ D.tileLen i0 y := fun y => by
      have := List.length_pos_of_ne_nil (D.tile_ne_nil hD.1 i0 y)
      simp only [tileLen]
      omega
    clear hsum_eq hzero hwact hwR
    induction (a :: s) with
    | nil => simp
    | cons y l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith [h1 y]
  have hKab : |ref a b| ≤ K := by
    rw [hK]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, |ref a b|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => |ref a b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)
  have hfin : (s.length : ℤ) ≤ K := by
    have := le_abs_self (ref a b)
    rw [List.length_cons] at hlen
    push_cast at hlen
    linarith
  omega

end MorphicPresentation

/-- Statement, proved by `returnRecodingGaps_of` (`RecodingMeasure.lean`) from the combinatorial
part `ReturnWordSystem`. Paper, Proposition d:return-recoding and the closing paragraph of
subsection d:returns, with the conclusion of Lemma d:active-gaps as an additional hypothesis (`K`
bounds the number of passive letters between consecutive active occurrences in legal words; proved
in `activeGaps_of`). Otherwise identical to `ReturnRecoding`: the return-word recoding `τ₀`, its
primitivity, (d:return-conjugacy), (d:recoded-length) for a power `Λ^k`, and the identification of
the invariant probability with `μ` through an embedding into `X_w`. -/
def ReturnRecodingGaps : Prop :=
  ∀ (P : MorphicPresentation) (μ : Measure P.OrbitClosure) [IsProbabilityMeasure μ]
    (_hμ : Ergodic P.orbitShift μ) (D : MorphicPresentation) (π : D.OrbitClosure → P.OrbitClosure),
    D.Decorated → Continuous π → Function.Surjective π →
    (∀ x, π (D.orbitShift x) = P.orbitShift (π x)) →
    ∀ φ : ℂ → ℂ, (∀ (x : D.OrbitClosure) (n : ℕ), (π x).1 n = φ (x.1 n)) →
    ∀ ν : Measure D.OrbitClosure, IsProbabilityMeasure ν → Ergodic D.orbitShift ν →
    ν.map π = μ →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → IsPisot Λ → ∀ i0 : ℕ,
    D.ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ)) →
    ∀ K : ℕ, (∀ (a b : D.Letter) (s : List D.Letter), D.Active a₀ a → D.Active a₀ b →
      (∀ x ∈ s, ¬ D.Active a₀ x) → D.Legal a₀ (a :: s ++ [b]) → s.length ≤ K) →
    ∃ (P' : MorphicPresentation) (e : P'.OrbitClosure → P.OrbitClosure)
      (ν' : Measure P'.OrbitClosure),
      P'.Nonerasing ∧ P'.Primitive ∧ Continuous e ∧ Function.Injective e ∧
      (∀ x, e (P'.orbitShift x) = P.orbitShift (e x)) ∧ IsProbabilityMeasure ν' ∧
      MeasurePreserving P'.orbitShift ν' ν' ∧ ν'.map e = μ ∧
      ∃ k : ℕ, 1 ≤ k ∧ IsPisot (Λ ^ k) ∧ P'.PerronRoot (Λ ^ k) ∧
        ∃ i0' : ℕ, P'.LengthRelation (minpoly ℤ (Λ ^ k)) i0'

/-- `ReturnRecoding`, proved from Lemma d:active-gaps (`activeGaps_of`) and the
recoding proper (`ReturnRecodingGaps`). -/
theorem returnRecoding_of (h : ReturnRecodingGaps) : ReturnRecoding := by
  intro P μ _ hμ D π hD hπc hπs hπe φ hπφ ν hprob herg hνμ a₀ hgr hmass hpred Λ hCP hP i0 hann
  obtain ⟨K, hK⟩ := D.activeGaps_of hD ν hprob herg hgr hmass hpred hCP hP hann
  exact h P μ hμ D π hD hπc hπs hπe φ hπφ ν hprob herg hνμ a₀ hgr hmass hpred Λ hCP hP i0 hann K
    hK

end

end GelfondSarnak.Morphic
