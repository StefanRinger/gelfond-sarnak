import GelfondSarnak.Pisot.Blocks

/-!
# Averaging over exact changes (Appendix E, proof of `d:pisot-integer-change`)

Two abstract steps of the proof of Proposition `d:pisot-integer-change`:

* `norm_sum_le_avg_changes`: "For any fixed vector of cycle powers the map `n ↦ n'` is injective
  on `𝒢_N` … Thus for a summand bounded by two, its full sum differs from its sum at these image
  points by at most `2(N − |𝒢_N|)`. Average independently over uniform cycle powers."
* `avg_chainOp`: "the resulting matrix coefficient … is a product of independent class averages,
  with fixed intermediate permutations": the average over independent choices of an ordered
  product `A_m T_{m−1}(ω_{m−1}) ⋯ T_0(ω_0) A_0` is the ordered product of the averages, and on an
  invariant subspace where the fixed factors are contractions its norm is at most the product of
  the norms of the class averages (`norm_avg_chainOp_le`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : ℕ}

/-- The ordered product `A_m T_{m−1}(ω_{m−1}) A_{m−1} ⋯ A_1 T_0(ω_0) A_0`. -/
def chainOp (A : ℕ → E →L[ℂ] E) (T : ℕ → Fin P → E →L[ℂ] E) :
    (m : ℕ) → (Fin m → Fin P) → E →L[ℂ] E
  | 0, _ => A 0
  | m + 1, ω => (A (m + 1)).comp ((T m (ω (Fin.last m))).comp (chainOp A T m (Fin.init ω)))

theorem sum_fin_succ_pi {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M] (m : ℕ)
    (F : (Fin (m + 1) → α) → M) :
    ∑ ω, F ω = ∑ c, ∑ ω' : Fin m → α, F (Fin.snoc ω' c) := by
  rw [← (Fin.snocEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The sum over independent choices of the ordered product is the ordered product of the
sums. -/
theorem sum_chainOp_succ (A : ℕ → E →L[ℂ] E) (T : ℕ → Fin P → E →L[ℂ] E) (m : ℕ) (v : E) :
    ∑ ω : Fin (m + 1) → Fin P, chainOp A T (m + 1) ω v =
      A (m + 1) (∑ c, T m c (∑ ω' : Fin m → Fin P, chainOp A T m ω' v)) := by
  rw [sum_fin_succ_pi, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  simp [chainOp, Fin.init_snoc, Fin.snoc_last]

/-- Paper, Appendix E, proof of `d:pisot-integer-change` ("a product of independent class
averages, with fixed intermediate permutations … On `c₀m/2` successes its norm is
`O((1 − ε₁)^{c₀m/2})`"): on an invariant subspace on which the fixed factors are contractions
and the class average at step `j` has norm at most `κ_j`, the average over all choices has norm
at most `∏ κ_j`. -/
theorem norm_avg_chainOp_le (A : ℕ → E →L[ℂ] E) (T : ℕ → Fin P → E →L[ℂ] E) (hP : 0 < P)
    (W : Submodule ℂ E) (hA : ∀ j, ∀ v ∈ W, A j v ∈ W ∧ ‖A j v‖ ≤ ‖v‖)
    (hT : ∀ j c, ∀ v ∈ W, T j c v ∈ W) (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j)
    (hκ : ∀ j, ∀ v ∈ W, ‖((P : ℂ))⁻¹ • ∑ c, T j c v‖ ≤ κ j * ‖v‖) :
    ∀ m, ∀ v ∈ W, (((P : ℂ) ^ m)⁻¹ • ∑ ω : Fin m → Fin P, chainOp A T m ω v) ∈ W ∧
      ‖((P : ℂ) ^ m)⁻¹ • ∑ ω : Fin m → Fin P, chainOp A T m ω v‖ ≤
        (∏ j ∈ range m, κ j) * ‖v‖ := by
  intro m
  induction m with
  | zero =>
    intro v hv
    simp only [pow_zero, inv_one, one_smul, prod_range_zero, one_mul]
    rw [Fintype.sum_unique]
    exact hA 0 v hv
  | succ m ih =>
    intro v hv
    obtain ⟨hu, hun⟩ := ih v hv
    set u := ((P : ℂ) ^ m)⁻¹ • ∑ ω : Fin m → Fin P, chainOp A T m ω v with hu_def
    have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have e : ((P : ℂ) ^ (m + 1))⁻¹ • ∑ ω : Fin (m + 1) → Fin P, chainOp A T (m + 1) ω v =
        A (m + 1) (((P : ℂ))⁻¹ • ∑ c, T m c u) := by
      rw [sum_chainOp_succ, hu_def, ← map_smul]
      congr 1
      have h1 : ∀ c, T m c (((P : ℂ) ^ m)⁻¹ • ∑ ω : Fin m → Fin P, chainOp A T m ω v) =
          ((P : ℂ) ^ m)⁻¹ • T m c (∑ ω : Fin m → Fin P, chainOp A T m ω v) := fun c => map_smul _ _ _
      simp only [h1]
      rw [← Finset.smul_sum, smul_smul, pow_succ, mul_inv, mul_comm]
    rw [e]
    have hw : ((P : ℂ))⁻¹ • ∑ c, T m c u ∈ W :=
      W.smul_mem _ (W.sum_mem fun c _ => hT m c u hu)
    obtain ⟨h1, h2⟩ := hA (m + 1) _ hw
    refine ⟨h1, h2.trans ?_⟩
    refine (hκ m u hu).trans ?_
    rw [prod_range_succ]
    calc κ m * ‖u‖ ≤ κ m * ((∏ j ∈ range m, κ j) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hun (hκ0 m)
      _ = (∏ j ∈ range m, κ j) * κ m * ‖v‖ := by ring

end Chain

/-- Paper, Appendix E, proof of `d:pisot-integer-change` ("For any fixed vector of cycle powers
the map `n ↦ n'` is injective on `𝒢_N` … its full sum differs from its sum at these image points
by at most `2(N − |𝒢_N|)`. Average independently over uniform cycle powers"). -/
theorem norm_sum_le_avg_changes {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : ℕ → ℂ) {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) (N : ℕ) (G : Finset ℕ) (hG : G ⊆ range N) (φ : Ω → ℕ → ℕ)
    (hinj : ∀ ω, Set.InjOn (φ ω) G) (hmap : ∀ ω, ∀ n ∈ G, φ ω n < N) :
    ‖∑ n ∈ range N, f n‖ ≤
      ∑ n ∈ G, ‖((Fintype.card Ω : ℂ))⁻¹ * ∑ ω, f (φ ω n)‖ + M * ((N : ℝ) - G.card) := by
  classical
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0)
  -- for each choice, split the full sum at the image points
  have hsplit : ∀ ω, ∑ n ∈ range N, f n =
      ∑ n ∈ G, f (φ ω n) + ∑ n ∈ range N \ G.image (φ ω), f n := by
    intro ω
    have hsub : G.image (φ ω) ⊆ range N := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hmap ω n hn)
    rw [← Finset.sum_sdiff hsub, add_comm, Finset.sum_image (fun x hx y hy h => hinj ω hx hy h)]
  have hrest : ∀ ω, ‖∑ n ∈ range N \ G.image (φ ω), f n‖ ≤ M * ((N : ℝ) - G.card) := by
    intro ω
    have hsub : G.image (φ ω) ⊆ range N := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hmap ω n hn)
    have hcard : ((range N \ G.image (φ ω)).card : ℝ) = (N : ℝ) - G.card := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range,
        Finset.card_image_of_injOn (hinj ω), Nat.cast_sub (by
          have := Finset.card_le_card hG; rwa [Finset.card_range] at this)]
    calc ‖∑ n ∈ range N \ G.image (φ ω), f n‖ ≤ ∑ n ∈ range N \ G.image (φ ω), ‖f n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ range N \ G.image (φ ω), M := Finset.sum_le_sum fun n _ => hf n
      _ = M * ((N : ℝ) - G.card) := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hΩc : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
  -- average the split over all choices
  have havg : ∑ n ∈ range N, f n = ∑ n ∈ G, ((Fintype.card Ω : ℂ))⁻¹ * ∑ ω, f (φ ω n) +
      ((Fintype.card Ω : ℂ))⁻¹ * ∑ ω, ∑ n ∈ range N \ G.image (φ ω), f n := by
    have h1 : (Fintype.card Ω : ℂ) * ∑ n ∈ range N, f n =
        ∑ ω, (∑ n ∈ G, f (φ ω n) + ∑ n ∈ range N \ G.image (φ ω), f n) := by
      rw [← Finset.sum_congr rfl fun ω _ => hsplit ω, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_comm] at h1
    rw [← Finset.mul_sum, ← mul_add, ← h1, ← mul_assoc, inv_mul_cancel₀ hΩc, one_mul]
  rw [havg]
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
  rw [norm_mul, norm_inv]
  have hc : ‖(Fintype.card Ω : ℂ)‖ = Fintype.card Ω := by
    rw [Complex.norm_natCast]
  rw [hc]
  calc (Fintype.card Ω : ℝ)⁻¹ * ‖∑ ω, ∑ n ∈ range N \ G.image (φ ω), f n‖
      ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _ω : Ω, M * ((N : ℝ) - G.card) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ =>
          hrest ω)) (inv_nonneg.2 hΩ.le)
    _ = M * ((N : ℝ) - G.card) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hΩ.ne', one_mul]

end

end GelfondSarnak.Pisot
