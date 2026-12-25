import GelfondSarnak.SpectralGap.GapHS
import GelfondSarnak.SpectralGap.GapTr

/-!
# The output operator on tensors

Paper: e:operator. The output map `O` is the Hilbert–Schmidt synthesis map of the family
`w (a, (b, j)) = x0 ^ b • ∑ i, J i j • D_a i`. On a tensor `τ(t) ⊗ h` it evaluates to the finite
sum `∑ i (∑ j J i j ⟨x0, h_j⟩) • ∑ a t ^ a • D_a i`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

section Out

variable {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U] {d : ℕ}

private theorem gapOut_norm_mono_le {ι : Type} [Fintype ι] (ξ : ι → ℂ) (h : ∀ α, ‖ξ α‖ < 1)
    (b : ι → ℕ) : ‖gapMono ξ b‖ ≤ 1 :=
  gapTr_norm_mono_le_one ξ (fun α => (h α).le) b

private theorem gapOut_entry_le (Jm : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ‖Jm i j‖ ≤ ∑ i, ∑ j, ‖Jm i j‖ :=
  (Finset.single_le_sum (f := fun j => ‖Jm i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖Jm i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

/-- The vector family of the output map. -/
private def gapOutW {ιK : Type*} (DK : (S → ℕ) → Fin d → GapL2 ιK) (x0 : U → ℂ)
    (Jm : Matrix (Fin d) (Fin d) ℂ) (p : GapTrIdx S U d) : GapL2 ιK :=
  gapMono x0 p.2.1 • ∑ i, Jm i p.2.2 • DK p.1 i

omit [Fintype S] [DecidableEq S] [DecidableEq U] in
private theorem gapOutW_sq_summable {ιK : Type*} (DK : (S → ℕ) → Fin d → GapL2 ιK)
    (hDK : Summable fun a => ∑ i, ‖DK a i‖) (x0 : U → ℂ) (hx0 : ∀ α, ‖x0 α‖ < 1)
    (Jm : Matrix (Fin d) (Fin d) ℂ) :
    Summable fun p => ‖gapOutW DK x0 Jm p‖ ^ 2 := by
  set M : ℝ := ∑ i, ∑ j, ‖Jm i j‖ with hM
  set T : ℝ := ∑' a, ∑ i, ‖DK a i‖ with hT
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs0 : ∀ a, 0 ≤ ∑ i, ‖DK a i‖ := fun a => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT0 : 0 ≤ T := tsum_nonneg hs0
  have hB : Summable fun q : (U → ℕ) × Fin d => ‖gapMono x0 q.1‖ ^ 2 * (1 : ℝ) :=
    (gap_summable_norm_mono_sq x0 hx0).mul_of_nonneg (Summable.of_finite)
      (fun _ => by positivity) (fun _ => zero_le_one)
  have hP := ((hDK.mul_of_nonneg hB hs0 (fun _ => by positivity)).mul_left (M ^ 2 * T))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) hP
  obtain ⟨a, b, j⟩ := p
  simp only [gapOutW, mul_one]
  have h1 : ‖∑ i, Jm i j • DK a i‖ ≤ M * ∑ i, ‖DK a i‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (gapOut_entry_le Jm i j) (norm_nonneg _)
  have h2 : (∑ i, ‖DK a i‖) ^ 2 ≤ T * ∑ i, ‖DK a i‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hDK.le_tsum a fun c _ => hs0 c) (hs0 a)
  rw [norm_smul, mul_pow]
  have h3 : ‖∑ i, Jm i j • DK a i‖ ^ 2 ≤ M ^ 2 * (T * ∑ i, ‖DK a i‖) := by
    calc ‖∑ i, Jm i j • DK a i‖ ^ 2 ≤ (M * ∑ i, ‖DK a i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = M ^ 2 * (∑ i, ‖DK a i‖) ^ 2 := by ring
      _ ≤ M ^ 2 * (T * ∑ i, ‖DK a i‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ‖gapMono x0 b‖ ^ 2 * ‖∑ i, Jm i j • DK a i‖ ^ 2
      ≤ ‖gapMono x0 b‖ ^ 2 * (M ^ 2 * (T * ∑ i, ‖DK a i‖)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = M ^ 2 * T * ((∑ i, ‖DK a i‖) * ‖gapMono x0 b‖ ^ 2) := by ring

omit [DecidableEq U] in
private theorem gapOut_summable_b (x0 : U → ℂ) (hx0 : ∀ α, ‖x0 α‖ < 1)
    (h : GapL2 ((U → ℕ) × Fin d)) (j : Fin d) :
    Summable fun b => gapMono x0 b * h (b, j) := by
  refine Summable.of_norm_bounded ((gap_summable_norm_mono x0 hx0).mul_right ‖h‖) fun b => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (gapL2_norm_apply_le h _) (norm_nonneg _)

omit [DecidableEq U] in
private theorem gapOut_coef_hasSum (x0 : U → ℂ) (hx0 : ∀ α, ‖x0 α‖ < 1)
    (Jm : Matrix (Fin d) (Fin d) ℂ) (h : GapL2 ((U → ℕ) × Fin d)) (i : Fin d) :
    Summable (fun q : (U → ℕ) × Fin d => ‖Jm i q.2 * (gapMono x0 q.1 * h q)‖) ∧
      HasSum (fun q : (U → ℕ) × Fin d => Jm i q.2 * (gapMono x0 q.1 * h q))
        (∑ j, Jm i j * ∑' b, gapMono x0 b * h (b, j)) := by
  set M : ℝ := ∑ i, ∑ j, ‖Jm i j‖
  have hn : Summable (fun q : (U → ℕ) × Fin d => ‖Jm i q.2 * (gapMono x0 q.1 * h q)‖) := by
    have hB : Summable fun q : (U → ℕ) × Fin d => ‖gapMono x0 q.1‖ * (1 : ℝ) :=
      (gap_summable_norm_mono x0 hx0).mul_of_nonneg (Summable.of_finite)
        (fun _ => norm_nonneg _) (fun _ => zero_le_one)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (hB.mul_left (M * ‖h‖))
    rw [norm_mul, norm_mul, mul_one]
    have := gapOut_entry_le Jm i q.2
    have := gapL2_norm_apply_le h q
    have : 0 ≤ ‖gapMono x0 q.1‖ := norm_nonneg _
    have : 0 ≤ ‖h q‖ := norm_nonneg _
    have : 0 ≤ ‖Jm i q.2‖ := norm_nonneg _
    calc ‖Jm i q.2‖ * (‖gapMono x0 q.1‖ * ‖h q‖) ≤ M * (‖gapMono x0 q.1‖ * ‖h‖) := by
          gcongr
      _ = M * ‖h‖ * ‖gapMono x0 q.1‖ := by ring
  refine ⟨hn, ?_⟩
  have hsum := hn.of_norm
  convert hsum.hasSum using 1
  rw [hsum.tsum_prod' fun _ => Summable.of_finite]
  simp_rw [tsum_fintype]
  rw [Summable.tsum_finsetSum fun j _ => ((gapOut_summable_b x0 hx0 h j).mul_left (Jm i j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tsum_mul_left]

/-- Paper: e:operator. The output operator: a bounded (Hilbert–Schmidt) map `O` with
`O (τ(t) ⊗ h) = ∑ i (∑ j J i j ∑ b x0 ^ b h_{b j}) • ∑ a t ^ a • D_a i` for every point `t` of
the open unit polydisc. -/
theorem gap_output {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U] {d : ℕ}
    {ιK : Type*} (DK : (S → ℕ) → Fin d → GapL2 ιK) (hDK : Summable fun a => ∑ i, ‖DK a i‖)
    (x0 : U → ℂ) (hx0 : ∀ α, ‖x0 α‖ < 1) (Jm : Matrix (Fin d) (Fin d) ℂ) :
    ∃ O : GapL2 (GapTrIdx S U d) →L[ℂ] GapL2 ιK, ∀ t : S → ℂ, (∀ α, ‖t α‖ < 1) →
      ∀ h : GapL2 ((U → ℕ) × Fin d),
        O (gapTensor (gapTau t) h) =
          ∑ i, (∑ j, Jm i j * ∑' b, gapMono x0 b * h (b, j)) • ∑' a, gapMono t a • DK a i := by
  obtain ⟨O, hO⟩ := gap_synthesis (gapOutW DK x0 Jm) (gapOutW_sq_summable DK hDK x0 hx0 Jm)
  refine ⟨O, fun t ht h => ?_⟩
  refine (hO (gapTensor (gapTau t) h)).unique ?_
  -- the coefficient and vector series
  have hv : ∀ i, Summable fun a => ‖gapMono t a • DK a i‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => by
      rw [norm_smul]
      calc ‖gapMono t a‖ * ‖DK a i‖ ≤ 1 * ‖DK a i‖ :=
            mul_le_mul_of_nonneg_right (gapOut_norm_mono_le t ht a) (norm_nonneg _)
        _ = ‖DK a i‖ := one_mul _
        _ ≤ ∑ i, ‖DK a i‖ :=
            Finset.single_le_sum (f := fun i => ‖DK a i‖) (fun _ _ => norm_nonneg _)
              (Finset.mem_univ i)) hDK
  have hi : ∀ i, HasSum (fun p : GapTrIdx S U d =>
      (Jm i p.2.2 * (gapMono x0 p.2.1 * h p.2)) • (gapMono t p.1 • DK p.1 i))
      ((∑ j, Jm i j * ∑' b, gapMono x0 b * h (b, j)) • ∑' a, gapMono t a • DK a i) := by
    intro i
    obtain ⟨hcn, hc⟩ := gapOut_coef_hasSum x0 hx0 Jm h i
    have hprod : Summable fun x : ((U → ℕ) × Fin d) × (S → ℕ) =>
        (Jm i x.1.2 * (gapMono x0 x.1.1 * h x.1)) • (gapMono t x.2 • DK x.2 i) := by
      refine Summable.of_norm ((hcn.mul_of_nonneg (hv i) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun x => (norm_smul _ _).symm)
    have h1 : HasSum (fun x : ((U → ℕ) × Fin d) × (S → ℕ) =>
        (Jm i x.1.2 * (gapMono x0 x.1.1 * h x.1)) • (gapMono t x.2 • DK x.2 i))
        ((∑ j, Jm i j * ∑' b, gapMono x0 b * h (b, j)) • ∑' a, gapMono t a • DK a i) :=
      HasSum.smul (f := fun q : (U → ℕ) × Fin d => Jm i q.2 * (gapMono x0 q.1 * h q))
        (g := fun a => gapMono t a • DK a i) hc (hv i).of_norm.hasSum hprod
    have h2 := (Equiv.prodComm (S → ℕ) ((U → ℕ) × Fin d)).hasSum_iff.2 h1
    exact h2
  have key : (fun p : GapTrIdx S U d => gapTensor (gapTau t) h p • gapOutW DK x0 Jm p) =
      fun p => ∑ i, (Jm i p.2.2 * (gapMono x0 p.2.1 * h p.2)) • (gapMono t p.1 • DK p.1 i) := by
    funext p
    obtain ⟨a, b, j⟩ := p
    simp only [gapTensor_apply, gapTau_apply ht, gapOutW, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  rw [key]
  exact hasSum_sum fun i _ => hi i

end Out

end GelfondSarnak.Spectral
