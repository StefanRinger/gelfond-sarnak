import GelfondSarnak.PisotNumeration.COstKAux

/-!
# Marked Ostrowski cube: good offsets and the exceptional set

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "Outside an event of
probability `O(Q^{-κ})` every external offset has at most `n/(2r)` bad centers; then at least
`n/2` centers are good."

* `costkGoodSet`: the good offsets;
* `costk_goodSet_measurable`;
* `costk_goodSet_bound`: `𝒜(c) ≤ (1 - (1-γ)ρ²)^{n - R(L-1)}` on the good set;
* `costk_goodSet_exc`: the exceptional set under an arc-bounded law.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

open Classical in
/-- The good offsets: `c_{i₀} = 0` and every external offset has fewer than `L` bad centers. -/
def costkGoodSet {ι : Type*} (a : ℕ → ℕ) (i₀ : ι) (T : Finset ℕ) (U D B s L : ℕ) :
    Set (ι → ℝ) :=
  {c | c i₀ = 0 ∧ ∀ i, i ≠ i₀ →
    (T.filter fun k => cellIndex a (k + B) (c i) ∈ costkBad a k U D B s).card < L}

open Classical in
lemma costk_badcount_measurable (hb : Bounded a A) (T : Finset ℕ) (U D B s : ℕ) :
    Measurable fun x : ℝ =>
      (T.filter fun k => cellIndex a (k + B) x ∈ costkBad a k U D B s).card := by
  have : (fun x : ℝ => (T.filter fun k => cellIndex a (k + B) x ∈ costkBad a k U D B s).card) =
      fun x => ∑ k ∈ T, if x ∈ {x | cellIndex a (k + B) x ∈ costkBad a k U D B s} then 1 else 0 := by
    funext x; rw [card_filter]; rfl
  rw [this]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite
    ((costk_cellIndex_measurable hb _) (Set.to_countable _).measurableSet)
    measurable_const measurable_const

open Classical in
lemma costk_goodSet_measurable (hb : Bounded a A) {ι : Type*} [Fintype ι] (i₀ : ι)
    (T : Finset ℕ) (U D B s L : ℕ) : MeasurableSet (costkGoodSet a i₀ T U D B s L) := by
  have : costkGoodSet a i₀ T U D B s L = (fun c : ι → ℝ => c i₀) ⁻¹' {0} ∩
      ⋂ i, {c : ι → ℝ | i ≠ i₀ →
        (T.filter fun k => cellIndex a (k + B) (c i) ∈ costkBad a k U D B s).card < L} := by
    ext c; simp [costkGoodSet]
  rw [this]
  refine ((measurable_pi_apply i₀) (measurableSet_singleton 0)).inter
    (MeasurableSet.iInter fun i => ?_)
  by_cases hi : i = i₀
  · simp [hi]
  · have : {c : ι → ℝ | i ≠ i₀ →
        (T.filter fun k => cellIndex a (k + B) (c i) ∈ costkBad a k U D B s).card < L} =
        (fun c : ι → ℝ => c i) ⁻¹' ((fun x : ℝ =>
          (T.filter fun k => cellIndex a (k + B) x ∈ costkBad a k U D B s).card) ⁻¹'
            {m | m < L}) := by
      ext c; simp [hi]
    rw [this]
    exact (measurable_pi_apply i) ((costk_badcount_measurable hb T U D B s)
      (Set.to_countable _).measurableSet)

open Classical in
/-- Paper: c:ostrowski-cube. The bound on the good set. -/
theorem costk_goodSet_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (hb : Bounded a A)
    {h s U D B L R : ℕ} (hU : 3 ≤ U) (hUB : U ≤ B) (hD1 : 1 ≤ D) (hD : D % 2 = 1)
    (hDB : D + 1 ≤ B) (hB : 10 ≤ B) (hs1 : 1 ≤ s) (hcard : Fintype.card ι ≤ R + 1)
    (T : Finset ℕ) (hT : ∀ k ∈ T, a (k + 1) = s ∧ B + 2 ≤ k ∧ k + B < h)
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k < k' → k + 2 * B + 1 ≤ k') (i₀ : ι) (θ : ι → ℝ) {c : ι → ℝ}
    (hc : c ∈ costkGoodSet a i₀ T U D B s L) :
    costkA1 a h θ c ≤ (1 - (1 - Real.exp (-2 * distZ (s * θ i₀) ^ 2)) * costkRho A B ^ 2) ^
      (T.card - R * (L - 1)) := by
  obtain ⟨hc0, hcL⟩ := hc
  set Tg := T.filter fun k => ∀ i, i ≠ i₀ → cellIndex a (k + B) (c i) ∉ costkBad a k U D B s
  have hcore := costk_core_point hb hU hUB hD1 hD hDB hB hs1 Tg
    (fun k hk => hT k (mem_filter.mp hk).1)
    (fun k hk k' hk' hl => hsep k (mem_filter.mp hk).1 k' (mem_filter.mp hk').1 hl) i₀ θ c hc0
    (fun k hk i hi => costk_good_reg hb ((mem_filter.mp hk).2 i hi))
  refine hcore.trans (pow_le_pow_of_le_one ?_ ?_ ?_)
  · have hγ := Real.exp_pos (-2 * distZ (s * θ i₀) ^ 2)
    have hγ1 : Real.exp (-2 * distZ (s * θ i₀) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (distZ (s * θ i₀))])
    have hρ := costk_rho_pos A B
    have hρ1 : costkRho A B ≤ 1 := by
      unfold costkRho
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ (2 * B + 1) :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)])
      linarith
    have : costkRho A B ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have hγ := Real.exp_pos (-2 * distZ (s * θ i₀) ^ 2)
    have hγ1 : Real.exp (-2 * distZ (s * θ i₀) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (distZ (s * θ i₀))])
    have hρ := costk_rho_pos A B
    nlinarith [sq_nonneg (costkRho A B), mul_nonneg (sub_nonneg.mpr hγ1) (sq_nonneg (costkRho A B))]
  · -- at most `R (L - 1)` centers are bad for some external offset
    have hsub : T.filter (fun k => ¬ ∀ i, i ≠ i₀ → cellIndex a (k + B) (c i) ∉
        costkBad a k U D B s) ⊆ (univ.erase i₀).biUnion fun i =>
          T.filter fun k => cellIndex a (k + B) (c i) ∈ costkBad a k U D B s := by
      intro k hk
      simp only [mem_filter, not_forall, not_not] at hk
      obtain ⟨hkT, i, hi, hbad⟩ := hk
      exact mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, mem_filter.mpr ⟨hkT, hbad⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ i ∈ univ.erase i₀, (T.filter fun k =>
        cellIndex a (k + B) (c i) ∈ costkBad a k U D B s).card ≤
        ∑ i ∈ univ.erase i₀, (L - 1) :=
      sum_le_sum fun i hi => by have := hcL i (mem_erase.mp hi).1; omega
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul] at h2
    have hTg : T.card ≤ Tg.card + R * (L - 1) := by
      rw [← card_filter_add_card_filter_not (s := T)
        (fun k => ∀ i, i ≠ i₀ → cellIndex a (k + B) (c i) ∉ costkBad a k U D B s)]
      exact Nat.add_le_add_left (h1.trans (h2.trans (Nat.mul_le_mul_right _ (by omega)))) _
    omega

open Classical in
/-- Paper: c:ostrowski-cube. The exceptional set under an arc-bounded law. -/
theorem costk_goodSet_exc {ι : Type*} [Fintype ι] [DecidableEq ι] (hb : Bounded a A)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Ω → ι → ℝ} {i₀ : ι}
    (hΦ0 : ∀ᵐ ω ∂ν, Φ ω i₀ = 0) {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (harc : ∀ i, i ≠ i₀ → CostkArc ν (fun ω => Φ ω i) C Q) {U D B s e R N : ℕ}
    (hU : U = 2 * e + 4) (hD : D = 2 * U + 1) (hB : B = 4 * U) (hcard : Fintype.card ι ≤ R + 1)
    (T : Finset ℕ) (hT : ∀ k ∈ T, B + 2 ≤ k ∧ k + B ≤ N)
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k < k' → k + 2 * B ≤ k') (L : ℕ) :
    ν (Φ ⁻¹' (costkGoodSet a i₀ T U D B s L)ᶜ) ≤
      R * ENNReal.ofReal (C * (2 ^ T.card * (8 * (A + 1) * (34 / 2 ^ e)) ^ L +
        q a N * Q ^ (-3 : ℝ))) := by
  set X := ENNReal.ofReal (C * (2 ^ T.card * (8 * (A + 1) * (34 / 2 ^ e)) ^ L +
    q a N * Q ^ (-3 : ℝ)))
  have hsub : Φ ⁻¹' (costkGoodSet a i₀ T U D B s L)ᶜ ⊆ {ω | Φ ω i₀ ≠ 0} ∪
      ⋃ i ∈ univ.erase i₀, {ω | L ≤ (T.filter fun k =>
        cellIndex a (k + B) (Φ ω i) ∈ costkBad a k U D B s).card} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, costkGoodSet, Set.mem_ofPred_eq, not_and,
      not_forall, not_lt] at hω
    by_cases h0 : Φ ω i₀ = 0
    · obtain ⟨i, hi, hL⟩ := hω h0
      exact Or.inr (Set.mem_biUnion (mem_erase.mpr ⟨hi, mem_univ _⟩) hL)
    · exact Or.inl h0
  have hτ : (0 : ℝ) ≤ 34 / 2 ^ e := by positivity
  have hdev : ∀ i, i ≠ i₀ → ν {ω | L ≤ (T.filter fun k =>
      cellIndex a (k + B) (Φ ω i) ∈ costkBad a k U D B s).card} ≤ X := fun i hi =>
    costk_dev_law hb hC hQ (harc i hi) (fun k => k - B) (fun k => k + B)
      (fun k => costkBad a k U D B s) hτ T N (fun k hk => ⟨by have := (hT k hk).1; omega,
        by omega, (hT k hk).2, costk_bad_closed k U D B s,
        (costk_bad_vol hb (by omega) (by have := (hT k hk).1; omega)
          (costk_q_four hb (by have := (hT k hk).1; omega))).trans
          (ENNReal.ofReal_le_ofReal (costk_tau_le2 hb hU hD hB (hT k hk).1))⟩)
      (fun k hk k' hk' hl => by have := hsep k hk k' hk' hl; omega) L
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h0 : ν {ω | Φ ω i₀ ≠ 0} = 0 := by
    rw [← ae_iff]; exact hΦ0
  rw [h0, zero_add]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ i ∈ univ.erase i₀, ν {ω | L ≤ (T.filter fun k =>
        cellIndex a (k + B) (Φ ω i) ∈ costkBad a k U D B s).card}
      ≤ ∑ i ∈ univ.erase i₀, X := sum_le_sum fun i hi => hdev i (mem_erase.mp hi).1
    _ = ((Fintype.card ι - 1 : ℕ) : ENNReal) * X := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    _ ≤ R * X := by
        gcongr
        exact_mod_cast (show Fintype.card ι - 1 ≤ R by omega)

end GelfondSarnak.PisotNumeration.COst
