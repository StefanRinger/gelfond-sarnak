import GelfondSarnak.PisotNumeration.CQNegKElem
import GelfondSarnak.PisotNumeration.CCubeLFinal

/-!
# `c:quadratic-cube` for the canonical digit sum

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "The endpoint difference `a`
therefore belongs to that span. Hence `‖aθ₀‖ ≤ K max_j ‖L_j θ₀‖`", and the bound of each window
(`cqnk_elem`) gives `C Q^{−c ‖aθ₀‖²}`.

`cqnk_statementZs`: the statement of `c:quadratic-cube` with the selection `Z` replaced by the
canonical digit sum `ccubeZs W` (paired: `ccubeZs W + ccubeZs W ∘ Φ`). The external changes come
from one call of `ccubeL_ext` (`Δ = 1`), the progression from `cqnk_progression`, the span
statement from `cqn_span_endpoint_of_diff`, and the assembly over the finitely many windows is
the one of `ccubeL_statementZs`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

variable (q : CQuadData)

/-- `c:quadratic-cube` for the canonical digit sum `ccubeZs W`. -/
def CQNegKStatementZs : Prop :=
  ∀ (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ Cdom C₁ CF M : ℝ, ∃ c C : ℝ, 0 < c ∧
      ∀ (W : ℕ) (s : ℤ), (s = 1 ∨ s = -1) →
      ∀ (θ : Fin r → ℝ) (μ : Measure (Fin r → CTorV q.β))
        (ν : Fin J → Kernel (Fin r → CTorV q.β) (CTorV q.β)),
        CCubeOffsetLaw q.β r W η Cdom C₁ CF M μ → CCubeDirectionLaw q.β r J W η CF ν →
        ∫ c, ∫ y, ‖∫ x, ccubeProd (cqnPair q W s (ccubeZs W)) θ c y x‖
            ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((q.β : ℝ) ^ W) ^ (-(c * distZ ((q.a : ℝ) * θ ⟨0, hr⟩) ^ 2))

/-- The trivial bound, for any integer function. -/
theorem cqnk_trivial {r J : ℕ} (Z : CTorV q.β → ℤ) (θ : Fin r → ℝ)
    (μ : Measure (Fin r → CTorV q.β)) [IsFiniteMeasure μ]
    (ν : Fin J → Kernel (Fin r → CTorV q.β) (CTorV q.β))
    [∀ i, IsMarkovKernel (ν i)] {M : ℝ} (hμM : μ Set.univ ≤ ENNReal.ofReal M) :
    ∫ c, ∫ y, ‖∫ x, ccubeProd Z θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤ max M 0 := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun c => ?_)).trans
    ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (ccube_outer_bounds (Z := Z) θ ν c).1]
    exact (ccube_outer_bounds (Z := Z) θ ν c).2
  · rw [one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hμM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

set_option maxHeartbeats 4000000 in
/-- Paper: c:quadratic-cube, for the canonical digit sum. -/
theorem cqnk_statementZs (hW : WeakFiniteness) (hq : q.σ = -1) : CQNegKStatementZs q := by
  classical
  intro r J hr hJ η hη _hη' Cdom C₁ CF M
  have hP := q.isPisot
  have hβ : 1 < q.β := hP.2.1
  have hβ0 : 0 < q.β := by linarith
  obtain ⟨J₀, am, ε, c₀, -, hε, hε4, hUpos, hmark⟩ := ccubeK_marker_of (ctor_marker hW hP)
  have hκ : 0 < η / 2 := by positivity
  have hκη : η / 2 < η := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨a₀, ha₀, hbad⟩ := ctorTor_trials_bad_gen hβ (calgA q.β) (ctorTor_domHyp_V hP)
    (ctorTor_growthHyp_V hP) hκ hκη (δ := 1 / (2 * r)) (by positivity)
  -- the external changes
  obtain ⟨k₀, n₀, E₀, O, σ, hσ, hOo, hOc, hE₀, hOp⟩ :=
    ccubeL_ext hW hP (Δ := 1) one_pos (one_mem _) (a₀ := a₀ / 2) (by positivity)
  set ρ : ℝ := σ / (2 * (J + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hJρ : (J : ℝ) * ρ ≤ σ / 2 := by
    rw [hρ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the progression and the span
  obtain ⟨N, Z₀, S, Cc, hJN, hpt, hfirst, hlast, hS₁, hS₂⟩ :=
    cqnk_progression q hW hq hmark hε hJ k₀ hρ0
  have hspan : (q.a : ℤ) ∈ Ideal.span (cqnDiffSet J N Cc) := by
    have := (Ideal.span (cqnDiffSet J N Cc)).neg_mem (cqn_span_endpoint_of_diff hJ Cc hfirst hlast)
    simpa using this
  set L' : List ℕ := (List.range (N + 1)).filter (fun j => decide (j + J ≤ N)) with hL'
  have hL'mem : ∀ j, j ∈ L' ↔ j + J ≤ N := by
    intro j
    simp only [hL', List.mem_filter, List.mem_range, decide_eq_true_eq]
    omega
  set F : ℕ → ℤ := fun j => cqnOrderDiff J Cc j with hF
  have hset : {m | ∃ j ∈ L', m = F j} = cqnDiffSet J N Cc := by
    ext m
    simp only [cqnDiffSet, Set.mem_ofPred_eq, hL'mem, hF]
  -- the bound for each window
  have helem : ∀ j ∈ L', ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ s : ℤ,
      (s = 1 ∨ s = -1) → ∀ (θ : Fin r → ℝ) (μ : Measure (Fin r → CTorV q.β))
      (ν : Fin J → Kernel (Fin r → CTorV q.β) (CTorV q.β)),
      CCubeOffsetLaw q.β r W η Cdom C₁ CF M μ → CCubeDirectionLaw q.β r J W η CF ν →
      ∫ c, ∫ y, ‖∫ x, ccubeProd (cqnPair q W s (ccubeZs W)) θ c y x‖
          ∂(Measure.pi fun i => ν i c) ∂μ ≤
        C * ((q.β : ℝ) ^ W) ^ (-(c * distZ (θ ⟨0, hr⟩ * (F j : ℝ)) ^ 2)) := by
    intro j hj
    have hjN := (hL'mem j).1 hj
    have hpair : ∀ i : Fin (J + 1),
        CQNegKPair q (ctorProj ((Z₀ + j • S) + (i : ℕ) • S)) (Cc (j + i)) := by
      intro i
      have := hpt (j + i) (by omega)
      rwa [add_nsmul, ← add_assoc] at this
    have h := cqnk_elem q hq hmark hε hε4 hUpos hr hJ hη Cdom C₁ CF M hbad hσ hOo hOc hE₀ hOp
      hJρ (Z₀ := Z₀ + j • S) (Cf := fun i => Cc (j + i)) hpair (fun k => (hS₁ k).le) (fun k => (hS₂ k).le)
    have e : cqnOrderDiff J (fun i => Cc (j + i)) 0 = F j := by
      simp only [cqnOrderDiff, hF, zero_add]
    rw [e] at h
    exact h
  choose! cf Cf hcf W₀f hW₀f using helem
  -- the uniform constants
  obtain ⟨cmin, hcmin, hcminl⟩ := ccubeL_list_pos L' cf hcf
  set Cmax : ℝ := (L'.map fun j => max (Cf j) 0).sum with hCmax
  have hCmaxl : ∀ j ∈ L', max (Cf j) 0 ≤ Cmax := fun j hj => List.single_le_sum (fun x hx => by
      obtain ⟨j', -, rfl⟩ := List.mem_map.1 hx; exact le_max_right _ _) _
      (List.mem_map_of_mem hj)
  have hCmax0 : 0 ≤ Cmax := List.sum_nonneg fun x hx => by
    obtain ⟨j', -, rfl⟩ := List.mem_map.1 hx; exact le_max_right _ _
  set Wmax : ℕ := (L'.map W₀f).sum with hWmax
  have hWmaxl : ∀ j ∈ L', W₀f j ≤ Wmax := fun j hj => List.le_sum_of_mem (List.mem_map_of_mem hj)
  -- `‖aθ₀‖ ≤ K · max_j ‖L_j θ₀‖`
  set Mx : ℝ → ℝ := fun θ₀ => (L'.map fun j => distZ (θ₀ * (F j : ℝ))).foldr max 0 with hMx
  have hMxspec : ∀ θ₀, 0 ≤ Mx θ₀ ∧ (∀ j ∈ L', distZ (θ₀ * (F j : ℝ)) ≤ Mx θ₀) ∧
      (Mx θ₀ = 0 ∨ ∃ j ∈ L', Mx θ₀ = distZ (θ₀ * (F j : ℝ))) := by
    intro θ₀
    obtain ⟨h0, h1, h2⟩ := ccubeL_foldr_max (L'.map fun j => distZ (θ₀ * (F j : ℝ)))
      (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact ccubeL_distZ_nonneg _)
    refine ⟨h0, fun j hj => h1 _ (List.mem_map_of_mem hj), ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · obtain ⟨j, hj, hje⟩ := List.mem_map.1 h2
      exact Or.inr ⟨j, hj, hje.symm⟩
  have hDmem : (q.a : ℤ) ∈ Ideal.span {m | ∃ j ∈ L', m = F j} := by
    rw [hset]; exact hspan
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ θ₀ : ℝ, distZ (((q.a : ℤ) : ℝ) * θ₀) ≤ K * Mx θ₀ := by
    refine Submodule.span_induction (x := (q.a : ℤ)) (p := fun (x : ℤ) _ => ∃ K : ℕ, ∀ θ₀ : ℝ,
      distZ ((x : ℝ) * θ₀) ≤ K * Mx θ₀) ?_ ?_ ?_ ?_ hDmem
    · rintro x ⟨j, hj, rfl⟩
      refine ⟨1, fun θ₀ => ?_⟩
      rw [Nat.cast_one, one_mul, mul_comm]
      exact (hMxspec θ₀).2.1 j hj
    · exact ⟨0, fun θ₀ => by simp [distZ]⟩
    · rintro x y - - ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
      refine ⟨K₁ + K₂, fun θ₀ => ?_⟩
      push_cast
      rw [add_mul]
      refine (ccubeL_distZ_add _ _).trans ?_
      have := hK₁ θ₀; have := hK₂ θ₀
      linarith
    · rintro n x - ⟨K₁, hK₁⟩
      refine ⟨n.natAbs * K₁, fun θ₀ => ?_⟩
      rw [smul_eq_mul, Int.cast_mul, mul_assoc]
      refine (ccubeL_distZ_zmul n _).trans ?_
      have h1 := hK₁ θ₀
      have h2 : (0 : ℝ) ≤ |(n : ℝ)| := abs_nonneg _
      have h3 : ((n.natAbs * K₁ : ℕ) : ℝ) = |(n : ℝ)| * K₁ := by
        push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
      rw [h3, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 h2
  -- the constants of the statement
  set c : ℝ := cmin / ((K : ℝ) + 1) ^ 2 with hcdef
  have hc0 : 0 < c := by positivity
  set Mp := max M 0 with hMp
  set C : ℝ := Cmax + Mp * ((q.β : ℝ) ^ Wmax) ^ c + Mp with hCdef
  refine ⟨c, C, hc0, fun W s hs θ μ ν hμ hν => ?_⟩
  have hμ' := hμ
  obtain ⟨hμfin, hμM, -, -⟩ := hμ'
  have := hμfin
  have : ∀ i, IsMarkovKernel (ν i) := hν.1
  set Q : ℝ := (q.β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ.le
  set θ₀ := θ ⟨0, hr⟩ with hθ₀
  set tD : ℝ := distZ ((q.a : ℝ) * θ₀) ^ 2 with htD
  have htD0 : 0 ≤ tD := sq_nonneg _
  have htD1 : tD ≤ 1 := ccube_distZ_sq_le _
  set X : ℝ := Q ^ (-(c * tD)) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hMp0 : 0 ≤ Mp := le_max_right _ _
  have htriv := cqnk_trivial q (cqnPair q W s (ccubeZs W)) θ μ ν hμM
  have hpWc : 0 ≤ ((q.β : ℝ) ^ Wmax) ^ c := Real.rpow_nonneg (by positivity) _
  by_cases hWW : Wmax ≤ W
  · rcases (hMxspec θ₀).2.2 with h0 | ⟨j, hj, hje⟩
    · -- `‖aθ₀‖ = 0`
      have hD0 : distZ ((q.a : ℝ) * θ₀) = 0 := by
        have := hK θ₀
        rw [h0, mul_zero] at this
        exact le_antisymm this (ccubeL_distZ_nonneg _)
      have hX1 : X = 1 := by rw [hX, htD, hD0]; simp
      rw [hX1, mul_one]
      have : 0 ≤ Mp * ((q.β : ℝ) ^ Wmax) ^ c := mul_nonneg hMp0 hpWc
      linarith
    · have h1 := hW₀f j hj W ((hWmaxl j hj).trans hWW) s hs θ μ ν hμ hν
      have hcq : cmin ≤ cf j := hcminl j hj
      set mx := Mx θ₀ with hmx
      have htle : c * tD ≤ cf j * distZ (θ₀ * (F j : ℝ)) ^ 2 := by
        rw [← hje]
        have hKD : distZ ((q.a : ℝ) * θ₀) ≤ K * mx := hK θ₀
        have hD0 : 0 ≤ distZ ((q.a : ℝ) * θ₀) := ccubeL_distZ_nonneg _
        have hmx0 : 0 ≤ mx := (hMxspec θ₀).1
        have h2 : tD ≤ ((K : ℝ) + 1) ^ 2 * mx ^ 2 := by
          rw [htD]
          have : distZ ((q.a : ℝ) * θ₀) ≤ ((K : ℝ) + 1) * mx := by nlinarith
          nlinarith
        have h3 : c * tD ≤ cmin * mx ^ 2 := by
          rw [hcdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg mx]
        exact h3.trans (mul_le_mul_of_nonneg_right hcq (sq_nonneg _))
      have h2 : ((q.β : ℝ) ^ W) ^ (-(cf j * distZ (θ₀ * (F j : ℝ)) ^ 2)) ≤ X :=
        ccube_rpow_neg_mono hQ1 htle
      have h3 : ∫ c, ∫ y, ‖∫ x, ccubeProd (cqnPair q W s (ccubeZs W)) θ c y x‖
          ∂(Measure.pi fun i => ν i c) ∂μ ≤ max (Cf j) 0 * X := by
        refine h1.trans ?_
        calc Cf j * ((q.β : ℝ) ^ W) ^ (-(cf j * distZ (θ₀ * (F j : ℝ)) ^ 2))
            ≤ max (Cf j) 0 * ((q.β : ℝ) ^ W) ^ (-(cf j * distZ (θ₀ * (F j : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
          _ ≤ max (Cf j) 0 * X := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      have h4 : max (Cf j) 0 * X ≤ C * X := by
        refine mul_le_mul_of_nonneg_right ?_ hX0
        have := hCmaxl j hj
        have : 0 ≤ Mp * ((q.β : ℝ) ^ Wmax) ^ c := mul_nonneg hMp0 hpWc
        simp only [hCdef]; linarith
      exact h3.trans h4
  · -- small `W`: the trivial bound
    push Not at hWW
    have h1 : ((q.β : ℝ) ^ Wmax) ^ (-c) ≤ X := by
      have h2 : ((q.β : ℝ) ^ Wmax) ^ (-c) ≤ Q ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ hβ.le hWW.le)
          (by linarith)
      exact h2.trans (ccube_rpow_neg_mono hQ1 (mul_le_of_le_one_right hc0.le htD1))
    have h2 : Mp ≤ Mp * ((q.β : ℝ) ^ Wmax) ^ c * X := by
      have h3 : ((q.β : ℝ) ^ Wmax) ^ c * ((q.β : ℝ) ^ Wmax) ^ (-c) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      calc Mp = Mp * (((q.β : ℝ) ^ Wmax) ^ c * ((q.β : ℝ) ^ Wmax) ^ (-c)) := by rw [h3, mul_one]
        _ ≤ Mp * (((q.β : ℝ) ^ Wmax) ^ c * X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hpWc) hMp0
        _ = Mp * ((q.β : ℝ) ^ Wmax) ^ c * X := by ring
    refine htriv.trans (h2.trans ?_)
    show _ ≤ (Cmax + Mp * ((q.β : ℝ) ^ Wmax) ^ c + Mp) * X
    rw [add_mul, add_mul]
    linarith [mul_nonneg hCmax0 hX0, mul_nonneg hMp0 hX0]

end GelfondSarnak.PisotNumeration
