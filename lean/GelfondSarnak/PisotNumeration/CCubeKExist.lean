import GelfondSarnak.PisotNumeration.CCubeMeas
import GelfondSarnak.PisotNumeration.CTermEquid
import GelfondSarnak.PisotNumeration.CTorLegal
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Every point of the torus has codings of every depth (`c:solenoid-code`, finite level)

Paper, Appendix `pisot.tex`, Lemma `c:solenoid-code`: every solenoid point has a legal coding;
at a finite level this says that every point `q ∈ V` has a coding of every depth `n`
(`ccubeK_codings_exist`).

Proof. The set of points with a coding of depth `n` is the finite union over the legal words `w`
of length `n` of the projections of the closed lift sets `ccubeLiftSet n w`, which are bounded
(`coord_eq_sum_conjF`), hence it is compact and closed. It contains the actual inputs
`p_n(x) = π(physPoint(−x/β^n))`, `x ≥ 0` (`ctorTor_coding_input`). For a generic step `τ > 0`
the sequence `p_n(mτ)`, `m ∈ ℕ`, is a nonresonant Kronecker sequence (`ξ(k) ≠ 0` for `k ≠ 0`),
so by Weyl (`cterm_weyl_torus`) the averages of the continuous function `dist(·, codeable set)`
along it converge to its Haar integral; all averages vanish, so the integral vanishes and the
distance is identically zero.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Filter Topology

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The lift sets are bounded. -/
theorem ccubeK_lift_bound : ∃ C : ℝ, ∀ (n : ℕ) (w : List ℕ), ∀ l ∈ ccubeLiftSet (β := β) n w,
    ∀ k, |l k| ≤ C := by
  classical
  set B : Emb β → ℝ := fun σ => if σ = realEmb β then 1 else
    |(⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹| with hB
  refine ⟨∑ k : Fin (dimP β), ∑ σ : Emb β, B σ * ‖σ (dualB β k)‖, fun n w l hl k => ?_⟩
  obtain ⟨h1, h2, h3, -, -⟩ := hl
  have hc : ∀ σ : Emb β, ‖conjF β σ l‖ ≤ B σ := by
    intro σ
    by_cases hσ : σ = realEmb β
    · subst hσ
      simp only [hB, ↓reduceIte, conjF_realEmb, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> linarith
    · simp only [hB, hσ, ↓reduceIte]
      exact (h3 σ hσ).trans (le_abs_self _)
  have hB0 : ∀ σ, 0 ≤ B σ := fun σ => by
    simp only [hB]; split_ifs <;> positivity
  have h := coord_eq_sum_conjF l k
  have hk : |l k| ≤ ∑ σ : Emb β, B σ * ‖σ (dualB β k)‖ := by
    have : ‖((l k : ℝ) : ℂ)‖ = |l k| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← this, h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc σ) (norm_nonneg _)
  refine hk.trans ?_
  exact Finset.single_le_sum (f := fun k => ∑ σ : Emb β, B σ * ‖σ (dualB β k)‖)
    (fun k _ => Finset.sum_nonneg fun σ _ => mul_nonneg (hB0 σ) (norm_nonneg _))
    (Finset.mem_univ k)

/-- The codeable points of depth `n` form a closed set. -/
theorem ccubeK_codeable_closed (hP : IsPisot β) (n : ℕ) :
    IsClosed {q : CTorV β | (ccubeWords n q).Nonempty} := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨C, hC⟩ := ccubeK_lift_bound (β := β)
  have e : {q : CTorV β | (ccubeWords n q).Nonempty} =
      ⋃ w ∈ ctorLegalSet β n, ctorProj '' ccubeLiftSet n w := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨⟨hlen, hleg⟩, hq⟩ := ccube_mem_words_iff.1 hw
      exact ⟨w, (ctorTor_mem_legalSet hβ0).2 ⟨hlen, hleg⟩, hq⟩
    · rintro ⟨w, hw, hq⟩
      exact ⟨w, ccube_mem_words_iff.2 ⟨(ctorTor_mem_legalSet hβ0).1 hw, hq⟩⟩
  rw [e]
  refine Set.Finite.isClosed_biUnion (ctorLegalSet β n).finite_toSet fun w _ => ?_
  have hcpt : IsCompact (ccubeLiftSet (β := β) n w) := by
    refine Metric.isCompact_of_isClosed_isBounded (ccube_liftSet_closed n w) ?_
    refine (Metric.isBounded_Icc (fun _ : Fin (dimP β) => -C) fun _ => C).subset fun l hl => ?_
    exact ⟨fun k => (abs_le.1 (hC n w l hl k)).1, fun k => (abs_le.1 (hC n w l hl k)).2⟩
  exact (hcpt.image ctorProj_continuous).isClosed

/-- A positive continuous function has a positive integral over the unit cube. -/
theorem ccubeK_cube_integral_pos {f : (Fin (dimP β) → ℝ) → ℝ} (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ f t) {t₀ : Fin (dimP β) → ℝ} (ht₀ : t₀ ∈ cTermCube (Fin (dimP β)))
    (hpos : 0 < f t₀) : 0 < ∫ t in cTermCube (Fin (dimP β)), f t := by
  set c := f t₀ / 2 with hc
  have hc0 : 0 < c := by linarith
  have hU : IsOpen {t | c < f t} := isOpen_lt continuous_const hf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU t₀ (by show c < f t₀; linarith)
  have ht₀' : ∀ i, 0 ≤ t₀ i ∧ t₀ i < 1 := fun i => ht₀ i (Set.mem_univ i)
  set b : Fin (dimP β) → ℝ := fun i => t₀ i + min (δ / 2) (1 - t₀ i) with hb
  have hbpos : ∀ i, t₀ i < b i := fun i => by
    have := ht₀' i
    simp only [hb]; have : 0 < min (δ / 2) (1 - t₀ i) := lt_min (by linarith) (by linarith)
    linarith
  set Bx := Set.univ.pi fun i => Set.Ico (t₀ i) (b i) with hBx
  have hBsub : Bx ⊆ cTermCube (Fin (dimP β)) := by
    intro t ht i _
    have h := ht i (Set.mem_univ i)
    have := ht₀' i
    have : b i ≤ 1 := by simp only [hb]; linarith [min_le_right (δ / 2) (1 - t₀ i)]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hBc : ∀ t ∈ Bx, c ≤ f t := by
    intro t ht
    have : t ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      have h := ht i (Set.mem_univ i)
      rw [Real.dist_eq, abs_lt]
      have : b i ≤ t₀ i + δ / 2 := by simp only [hb]; linarith [min_le_left (δ / 2) (1 - t₀ i)]
      constructor <;> linarith [h.1, h.2]
    exact (hball this).le
  have hBvol : 0 < volume.real Bx := by
    rw [Measure.real, hBx, Real.volume_pi_Ico, ENNReal.toReal_prod]
    refine Finset.prod_pos fun i _ => ?_
    rw [ENNReal.toReal_ofReal (by linarith [hbpos i])]
    linarith [hbpos i]
  have hint : IntegrableOn f (cTermCube (Fin (dimP β))) := by
    refine (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ =>
      isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set ?_
    intro t ht i _
    exact Set.Ico_subset_Icc_self (ht i (Set.mem_univ i))
  have hmeasB : MeasurableSet Bx := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  calc (0 : ℝ) < c * volume.real Bx := mul_pos hc0 hBvol
    _ = ∫ _ in Bx, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ t in Bx, f t :=
        setIntegral_mono_on (integrableOn_const (by
          rw [hBx, Real.volume_pi_Ico]; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top))
          (hint.mono_set hBsub) hmeasB hBc
    _ ≤ ∫ t in cTermCube (Fin (dimP β)), f t :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall hf0)
          (Filter.Eventually.of_forall hBsub)

/-- A generic step `τ > 0`: `τ ξ(k)/β^n ∉ ℤ` for all `k ≠ 0`. -/
theorem ccubeK_generic_step (hP : IsPisot β) (n : ℕ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → ∀ z : ℤ, τ * (xiF β k / β ^ n) ≠ z := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  set B : Set ℝ := ⋃ k : Fin (dimP β) → ℤ, ⋃ z : ℤ, {(z : ℝ) / (xiF β k / β ^ n)} with hB
  have hBc : B.Countable := Set.countable_iUnion fun k => Set.countable_iUnion fun z =>
    Set.countable_singleton _
  have hBc' : (B ∪ Neg.neg ⁻¹' B).Countable := by
    refine hBc.union ?_
    have : Neg.neg ⁻¹' B = Neg.neg '' B := by
      ext t; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨-t, h, neg_neg t⟩, by rintro ⟨s, hs, rfl⟩; rwa [neg_neg]⟩
    rw [this]; exact hBc.image _
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ∉ B ∪ Neg.neg ⁻¹' B := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hBc'.mono fun t _ => h t)
  have hmem : ∀ s : ℝ, (∃ k : Fin (dimP β) → ℤ, k ≠ 0 ∧ ∃ z : ℤ, s * (xiF β k / β ^ n) = z) →
      s ∈ B := by
    rintro s ⟨k, hk, z, hz⟩
    have hne : xiF β k / β ^ n ≠ 0 := div_ne_zero (xiF_ne_zero hk) (pow_pos hβ0 n).ne'
    refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨z, ?_⟩⟩
    rw [Set.mem_singleton_iff, ← hz, mul_div_cancel_right₀ s hne]
  refine ⟨|τ|, abs_nonneg τ, fun k hk z hz => ?_⟩
  rcases abs_choice τ with h | h
  · rw [h] at hz; exact hτ (Or.inl (hmem τ ⟨k, hk, z, hz⟩))
  · rw [h] at hz; exact hτ (Or.inr (hmem (-τ) ⟨k, hk, z, hz⟩))

/-- Paper: c:solenoid-code (finite level). Every point of `V` has a coding of every depth. -/
theorem ccubeK_codings_exist (hP : IsPisot β) (n : ℕ) (q : CTorV β) :
    (ccubeWords n q).Nonempty := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  set S := {q : CTorV β | (ccubeWords n q).Nonempty} with hS
  have hSc : IsClosed S := ccubeK_codeable_closed hP n
  by_contra hq
  obtain ⟨τ, hτ0, hτ⟩ := ccubeK_generic_step hP n
  set α : Fin (dimP β) → ℝ := physPoint β (-(τ / β ^ n)) with hα
  have hres : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → ePhase (∑ i, (k i : ℝ) * α i) ≠ 1 := by
    intro k hk h1
    obtain ⟨z, hz⟩ := (ePhase_eq_one_iff _).1 h1
    have hdot : ∑ i, (k i : ℝ) * α i = -(τ / β ^ n) * xiF β k := by
      rw [← calg_dot_physPoint]; rfl
    apply hτ k hk (-z)
    rw [hdot] at hz
    push_cast
    rw [← hz]; ring
  set f : (Fin (dimP β) → ℝ) → ℝ := fun t => Metric.infDist (ctorProj t) S with hf
  have hfc : Continuous f := (Metric.continuous_infDist_pt S).comp ctorProj_continuous
  set g : (Fin (dimP β) → ℝ) → ℂ := fun t => (f t : ℂ) with hg
  have hgc : Continuous g := Complex.continuous_ofReal.comp hfc
  have hper : ∀ (t : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ),
      g (t + fun i => (z i : ℝ)) = g t := by
    intro t z
    simp only [hg, hf, ctorProj_add, ctorProj_intVec, add_zero]
  have hlim := cterm_weyl_torus α 0 hres g hgc hper
  -- every average vanishes
  have hzero : ∀ m : ℕ, g (fun i => (0 : Fin (dimP β) → ℝ) i + m * α i) = 0 := by
    intro m
    have hpt : (fun i => (0 : Fin (dimP β) → ℝ) i + m * α i) =
        physPoint β (-((m * τ) / β ^ n)) := by
      funext i; simp only [hα, physPoint, Pi.zero_apply, zero_add]; ring
    obtain ⟨κ, -⟩ := ctorTor_coding_input hP (x := m * τ) (by positivity) (le_refl n)
    have hmem : ctorProj (physPoint β (-((m * τ) / β ^ n))) ∈ S := ⟨κ.word, κ, rfl⟩
    simp only [hg, hf, hpt, Metric.infDist_zero_of_mem hmem, Complex.ofReal_zero]
  have hav : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
      g (fun i => (0 : Fin (dimP β) → ℝ) i + m * α i) = 0 := by
    intro N; rw [Finset.sum_eq_zero (fun m _ => hzero m), mul_zero]
  simp_rw [hav] at hlim
  have h0 := tendsto_nhds_unique tendsto_const_nhds hlim
  -- but the integral is positive
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin (dimP β) → ℝ, ctorProj t₀ = q := ctorProj_surjective q
  set t₁ : Fin (dimP β) → ℝ := fun i => Int.fract (t₀ i) with ht₁
  have ht₁q : ctorProj t₁ = q := by
    rw [← ht₀]
    have : t₁ = t₀ + fun i => ((-⌊t₀ i⌋ : ℤ) : ℝ) := by
      funext i; simp [ht₁, Int.fract, sub_eq_add_neg]
    rw [this, ctorProj_add, ctorProj_intVec, add_zero]
  have ht₁c : t₁ ∈ cTermCube (Fin (dimP β)) := fun i _ =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hSne : S.Nonempty := by
    obtain ⟨κ, -⟩ := ctorTor_coding_input hP (x := 0) le_rfl (le_refl n)
    exact ⟨_, κ.word, κ, rfl⟩
  have hpos : 0 < f t₁ := by
    simp only [hf, ht₁q]
    exact (hSc.notMem_iff_infDist_pos hSne).1 hq
  have hI := ccubeK_cube_integral_pos hfc (fun t => Metric.infDist_nonneg) ht₁c hpos
  have hgI : ∫ t in cTermCube (Fin (dimP β)), g t =
      ((∫ t in cTermCube (Fin (dimP β)), f t : ℝ) : ℂ) := integral_ofReal
  rw [hgI] at h0
  have : (∫ t in cTermCube (Fin (dimP β)), f t) = 0 := by exact_mod_cast h0.symm
  linarith

end GelfondSarnak.PisotNumeration
