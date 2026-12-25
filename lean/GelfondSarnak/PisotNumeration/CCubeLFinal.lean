import GelfondSarnak.PisotNumeration.CCubeLElem
import GelfondSarnak.PisotNumeration.CCarryChain
import GelfondSarnak.PisotNumeration.CCarryIdealOne

/-!
# Lemma `c:cube` with `c:cube-bound` (Theorem C, case (P))

Paper, Appendix `pisot.tex`, Theorem `c:cube`, the final assembly: the finite list `L'` of
order-`J` colour differences `m_q` generating `Dℤ` (`c:carry-ideal`, `c:colour-difference`); for
each element the bound `𝔼|∫G| ≤ C_q Q^{−c_q ‖m_q θ₀‖²}` (`ccubeL_elem`, with the external success
sets of `ccubeL_ext`); the element maximizing `‖m_q θ₀‖` controls `‖Dθ₀‖ ≤ K max_q ‖m_q θ₀‖`;
small `W` by the trivial bound. Hence `CCubeStatementZs β` and, by `ccube_theorem_of_zs`,
`CCubeTheorem`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

theorem ccubeL_list_pos {α : Type*} (l : List α) (g : α → ℝ) (hg : ∀ x ∈ l, 0 < g x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ l, m ≤ g x := by
  induction l with
  | nil => exact ⟨1, one_pos, fun x hx => by simp at hx⟩
  | cons y l ih =>
    obtain ⟨m, hm, hml⟩ := ih fun x hx => hg x (List.mem_cons_of_mem _ hx)
    refine ⟨min m (g y), lt_min hm (hg y (by simp)), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hml x hx)

theorem ccubeL_foldr_max (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) :
    0 ≤ l.foldr max 0 ∧ (∀ x ∈ l, x ≤ l.foldr max 0) ∧ (l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l) := by
  induction l with
  | nil => exact ⟨le_rfl, fun x hx => by simp at hx, Or.inl rfl⟩
  | cons y l ih =>
    obtain ⟨h0, h1, h2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.foldr_cons]
    refine ⟨h0.trans (le_max_right _ _), fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (h1 x hx).trans (le_max_right _ _)
    · rcases le_total y (l.foldr max 0) with hy | hy
      · rw [max_eq_right hy]
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rw [max_eq_left hy]; exact Or.inr (by simp)

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The trivial bound `𝔼|∫G| ≤ M`. -/
theorem ccubeL_trivial {r J W : ℕ} (θ : Fin r → ℝ) (μ : Measure (Fin r → CTorV β))
    [IsFiniteMeasure μ] (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β))
    [∀ i, IsMarkovKernel (ν i)] {M : ℝ} (hμM : μ Set.univ ≤ ENNReal.ofReal M) :
    ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
      max M 0 := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun c => ?_)).trans
    ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (ccube_outer_bounds (Z := ccubeZs W) θ ν c).1]
    exact (ccube_outer_bounds (Z := ccubeZs W) θ ν c).2
  · rw [one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hμM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- Paper: c:cube with c:cube-bound, for the canonical digit sum. -/
theorem ccubeL_statementZs (hW : WeakFiniteness) (hP : IsPisot β) : CCubeStatementZs β := by
  classical
  intro r J hr hJ η hη _hη' Cdom C₁ CF M
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set Ss : ℝ := ∑ k, |eta β k| with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨J₀, a, ε, c₀, -, hε, hε4, hUpos, hmark⟩ := ccubeK_marker_of (ctor_marker hW hP)
  have hκ : 0 < η / 2 := by positivity
  have hκη : η / 2 < η := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨a₀, ha₀, hbad⟩ := ctorTor_trials_bad_gen hβ (calgA β) (ctorTor_domHyp_V hP)
    (ctorTor_growthHyp_V hP) hκ hκη (δ := 1 / (2 * r)) (by positivity)
  -- the carry list and the external structures
  obtain ⟨L, hL, hspan⟩ := ccarry_colour_list hW hP
  have hΔ : ∀ Δ ∈ L.map Prod.fst, 0 < Δ ∧ Δ ∈ ZInv β := by
    intro Δ hΔ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hΔ
    exact ⟨(hL p hp).1.1, ccarry_pair_zinv hP (hL p hp).1⟩
  have hext : ∀ Δ ∈ L.map Prod.fst, ∃ (k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ))
      (O : Set (CTorV β)) (σ : ℝ), 0 < σ ∧ IsOpen O ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧
      (∀ e ∈ E₀, CCubeKChange β n₀ e ∧ ccubeKDelta β e = Δ / β ^ k₀) ∧
      ∀ p ∈ O, ∃ e ∈ E₀, ∀ p' : CTorV β, (∀ i, dist (p' i) (p i) < σ) →
        ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w :=
    fun Δ hΔm => ccubeL_ext hW hP (hΔ Δ hΔm).1 (hΔ Δ hΔm).2 ha₀
  choose! k₀f n₀f E₀f Of σf hσf hOof hOcf hE₀f hOpf using hext
  obtain ⟨m₁, hm₁, hm₁l⟩ := ccubeL_list_pos (L.map Prod.fst) (fun Δ => σf Δ / 2 * β ^ k₀f Δ)
    (fun Δ hΔm => by have := hσf Δ hΔm; positivity)
  set η₁ : ℝ := m₁ / (Ss + 1) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have hη₁S : η₁ * Ss ≤ m₁ := by
    rw [hη₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- the list of order-`J` differences
  have hdiff := ccarry_span_diffSet hW hP L hL hspan hJ hη₁0
  obtain ⟨L', hL'P, hL'span⟩ := ccarry_finite_list
    (fun q : ℝ × ℝ × ℝ => q.1 ∈ L.map Prod.fst ∧ CCarryProgression β q.1 J η₁ q.2.1 q.2.2)
    (fun q => ccarryOrderDiff (ccarryR β q.1) J q.2.1 q.2.2) (n := (resonanceD β : ℤ)) (by
      rw [← hdiff]
      congr 1
      ext m
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        exact ⟨q.1, hq1, q.2.1, q.2.2, hq2, rfl⟩
      · rintro ⟨Δ, hΔm, y₀, u, hpr, rfl⟩
        exact ⟨(Δ, y₀, u), ⟨hΔm, hpr⟩, rfl⟩)
  -- the bound for each element
  have helem : ∀ q ∈ L', ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ (θ : Fin r → ℝ)
      (μ : Measure (Fin r → CTorV β)) (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)),
      CCubeOffsetLaw β r W η Cdom C₁ CF M μ → CCubeDirectionLaw β r J W η CF ν →
      ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
        C * ((β : ℝ) ^ W) ^ (-(c * distZ (θ ⟨0, hr⟩ *
          (ccarryOrderDiff (ccarryR β q.1) J q.2.1 q.2.2 : ℝ)) ^ 2)) := by
    intro q hq
    obtain ⟨hq1, hy₀, hu, hJu, hJu', hdomq⟩ := hL'P q hq
    have hu' : (J : ℝ) * |q.2.2| * (∑ k, |eta β k|) ≤ σf q.1 / 2 * β ^ k₀f q.1 := by
      have h1 : (J : ℝ) * |q.2.2| * Ss ≤ η₁ * Ss :=
        mul_le_mul_of_nonneg_right hJu'.le hSs0
      exact h1.trans (hη₁S.trans (hm₁l q.1 hq1))
    exact ccubeL_elem hP hmark hε hε4 hUpos hr hJ hη Cdom C₁ CF M hbad (hΔ q.1 hq1).1
      (fun i => hdomq i (Nat.lt_succ_iff.1 i.2)) (hσf q.1 hq1) (hOof q.1 hq1) (hOcf q.1 hq1)
      (hE₀f q.1 hq1) (hOpf q.1 hq1) hu'
  choose! cf Cf hcf W₀f hW₀f using helem
  -- the uniform constants
  obtain ⟨cmin, hcmin, hcminl⟩ := ccubeL_list_pos L' cf hcf
  set Cmax : ℝ := (L'.map fun q => max (Cf q) 0).sum with hCmax
  have hCmaxl : ∀ q ∈ L', max (Cf q) 0 ≤ Cmax := fun q hq =>
    List.single_le_sum (fun x hx => by
      obtain ⟨q', -, rfl⟩ := List.mem_map.1 hx; exact le_max_right _ _) _
      (List.mem_map_of_mem hq)
  have hCmax0 : 0 ≤ Cmax := List.sum_nonneg fun x hx => by
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hx; exact le_max_right _ _
  set Wmax : ℕ := (L'.map W₀f).sum with hWmax
  have hWmaxl : ∀ q ∈ L', W₀f q ≤ Wmax := fun q hq => List.le_sum_of_mem (List.mem_map_of_mem hq)
  -- `‖Dθ₀‖ ≤ K · max_q ‖m_q θ₀‖`
  set F : ℝ × ℝ × ℝ → ℤ := fun q => ccarryOrderDiff (ccarryR β q.1) J q.2.1 q.2.2 with hF
  set Mx : ℝ → ℝ := fun θ₀ => (L'.map fun q => distZ (θ₀ * (F q : ℝ))).foldr max 0 with hMx
  have hMxspec : ∀ θ₀, 0 ≤ Mx θ₀ ∧ (∀ q ∈ L', distZ (θ₀ * (F q : ℝ)) ≤ Mx θ₀) ∧
      (Mx θ₀ = 0 ∨ ∃ q ∈ L', Mx θ₀ = distZ (θ₀ * (F q : ℝ))) := by
    intro θ₀
    obtain ⟨h0, h1, h2⟩ := ccubeL_foldr_max (L'.map fun q => distZ (θ₀ * (F q : ℝ)))
      (fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact ccubeL_distZ_nonneg _)
    refine ⟨h0, fun q hq => h1 _ (List.mem_map_of_mem hq), ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h2
      exact Or.inr ⟨q, hq, hqe.symm⟩
  have hDmem : (resonanceD β : ℤ) ∈ Ideal.span {m | ∃ q ∈ L', m = F q} := by
    rw [hL'span]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ θ₀ : ℝ, distZ (((resonanceD β : ℤ) : ℝ) * θ₀) ≤ K * Mx θ₀ := by
    refine Submodule.span_induction (x := (resonanceD β : ℤ)) (p := fun (x : ℤ) _ => ∃ K : ℕ, ∀ θ₀ : ℝ,
      distZ ((x : ℝ) * θ₀) ≤ K * Mx θ₀) ?_ ?_ ?_ ?_ hDmem
    · rintro x ⟨q, hq, rfl⟩
      refine ⟨1, fun θ₀ => ?_⟩
      rw [Nat.cast_one, one_mul, mul_comm]
      exact (hMxspec θ₀).2.1 q hq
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
  set C : ℝ := Cmax + Mp * ((β : ℝ) ^ Wmax) ^ c + Mp with hCdef
  refine ⟨c, C, hc0, fun W θ μ ν hμ hν => ?_⟩
  have hμ' := hμ
  obtain ⟨hμfin, hμM, -, -⟩ := hμ'
  have := hμfin
  have : ∀ i, IsMarkovKernel (ν i) := hν.1
  set Q : ℝ := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ.le
  set θ₀ := θ ⟨0, hr⟩ with hθ₀
  set tD : ℝ := distZ ((resonanceD β : ℝ) * θ₀) ^ 2 with htD
  have htD0 : 0 ≤ tD := sq_nonneg _
  have htD1 : tD ≤ 1 := ccube_distZ_sq_le _
  set X : ℝ := Q ^ (-(c * tD)) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hMp0 : 0 ≤ Mp := le_max_right _ _
  have htriv := ccubeL_trivial (W := W) θ μ ν hμM
  have hpWc : 0 ≤ ((β : ℝ) ^ Wmax) ^ c := Real.rpow_nonneg (by positivity) _
  by_cases hWW : Wmax ≤ W
  · rcases (hMxspec θ₀).2.2 with h0 | ⟨q, hq, hqe⟩
    · -- `‖Dθ₀‖ = 0`
      have hD0 : distZ ((resonanceD β : ℝ) * θ₀) = 0 := by
        have := hK θ₀
        rw [h0, mul_zero] at this
        push_cast at this
        exact le_antisymm this (ccubeL_distZ_nonneg _)
      have hX1 : X = 1 := by rw [hX, htD, hD0]; simp
      rw [hX1, mul_one]
      have : 0 ≤ Mp * ((β : ℝ) ^ Wmax) ^ c := mul_nonneg hMp0 hpWc
      linarith
    · have h1 := hW₀f q hq W ((hWmaxl q hq).trans hWW) θ μ ν hμ hν
      have hcq : cmin ≤ cf q := hcminl q hq
      set mx := Mx θ₀ with hmx
      have htle : c * tD ≤ cf q * distZ (θ₀ * (F q : ℝ)) ^ 2 := by
        rw [← hqe]
        have hKD : distZ ((resonanceD β : ℝ) * θ₀) ≤ K * mx := by
          have := hK θ₀; push_cast at this; exact this
        have hD0 : 0 ≤ distZ ((resonanceD β : ℝ) * θ₀) := ccubeL_distZ_nonneg _
        have hmx0 : 0 ≤ mx := (hMxspec θ₀).1
        have h2 : tD ≤ ((K : ℝ) + 1) ^ 2 * mx ^ 2 := by
          rw [htD]
          have : distZ ((resonanceD β : ℝ) * θ₀) ≤ ((K : ℝ) + 1) * mx := by nlinarith
          nlinarith
        have h3 : c * tD ≤ cmin * mx ^ 2 := by
          rw [hcdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg mx]
        exact h3.trans (mul_le_mul_of_nonneg_right hcq (sq_nonneg _))
      have h2 : ((β : ℝ) ^ W) ^ (-(cf q * distZ (θ₀ * (F q : ℝ)) ^ 2)) ≤ X :=
        ccube_rpow_neg_mono hQ1 htle
      have h3 : ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          max (Cf q) 0 * X := by
        refine h1.trans ?_
        calc Cf q * ((β : ℝ) ^ W) ^ (-(cf q * distZ (θ₀ * (F q : ℝ)) ^ 2))
            ≤ max (Cf q) 0 * ((β : ℝ) ^ W) ^ (-(cf q * distZ (θ₀ * (F q : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
          _ ≤ max (Cf q) 0 * X := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      have h4 : max (Cf q) 0 * X ≤ C * X := by
        refine mul_le_mul_of_nonneg_right ?_ hX0
        have := hCmaxl q hq
        have : 0 ≤ Mp * ((β : ℝ) ^ Wmax) ^ c := mul_nonneg hMp0 hpWc
        simp only [hCdef]; linarith
      exact h3.trans h4
  · -- small `W`: the trivial bound
    push Not at hWW
    have h1 : ((β : ℝ) ^ Wmax) ^ (-c) ≤ X := by
      have h2 : ((β : ℝ) ^ Wmax) ^ (-c) ≤ Q ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ hβ.le hWW.le)
          (by linarith)
      exact h2.trans (ccube_rpow_neg_mono hQ1 (mul_le_of_le_one_right hc0.le htD1))
    have h2 : Mp ≤ Mp * ((β : ℝ) ^ Wmax) ^ c * X := by
      have h3 : ((β : ℝ) ^ Wmax) ^ c * ((β : ℝ) ^ Wmax) ^ (-c) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      calc Mp = Mp * (((β : ℝ) ^ Wmax) ^ c * ((β : ℝ) ^ Wmax) ^ (-c)) := by rw [h3, mul_one]
        _ ≤ Mp * (((β : ℝ) ^ Wmax) ^ c * X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hpWc) hMp0
        _ = Mp * ((β : ℝ) ^ Wmax) ^ c * X := by ring
    refine htriv.trans (h2.trans ?_)
    show _ ≤ (Cmax + Mp * ((β : ℝ) ^ Wmax) ^ c + Mp) * X
    rw [add_mul, add_mul]
    linarith [mul_nonneg hCmax0 hX0, mul_nonneg hMp0 hX0]

/-- Paper: c:cube with c:cube-bound (Theorem C, case (P)). -/
theorem ccube_theorem : CCubeTheorem :=
  ccube_theorem_of_zs fun hW _β _ hP _ => ccubeL_statementZs hW hP

end GelfondSarnak.PisotNumeration
