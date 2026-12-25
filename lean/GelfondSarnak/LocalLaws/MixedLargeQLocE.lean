import GelfondSarnak.LocalLaws.MixedLargeQLocD

/-!
# Mixed character bounds, case Q: the lower selection on the upper tree

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree`, case Q: "Retain the ordinary height
`h_*` in group `g` at its sole position and every copy. … In case Q, Lemma `b:sp-lowerdraw` uses
`B_* = 50`; the reference test at `h_*` gives its first condition and the slopes at
`|h − h_*| ≤ 8` in group `g` satisfy the relation and the additional test of its second
condition. … Lemma `a:grid-stability` and Lemma `b:lem-randomoffsets` give `≪ Q^{-c Γ}`."

* `mixedQ_tests_of`: the slope tests `MixedQSlopeTests` of case Q give the tests of the lower
  datum (`b:sp-lowerdraw`, first and second condition);
* `mixedQΩ`, `mixedQΩmass`: the data measure on (datum, base, pair sequence);
* `mixedQ_tree_lower`: for histories with the properties 1, 3, 4, 6 of `c:upper-tree`, the
  integrated lower means are `≤ K Q^{-c ‖(q−1)α‖²} + M 2^A n_g 2 N^{-A_*}`
  (pointwise comparison `mixedQ_lowerMean_le`, offset marginals from the draw characters
  `mixedQ_vertex_char` and Fejér `mixedQ_arc_mass`, and the lower contraction
  `mixedQ_lower_contraction`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Polynomial

/-! ## 1. The slope tests -/

/-- `distZ = circleNorm` (copy of `mixed_distZ_eq_circleNorm` of `MixedBasic`). -/
theorem mixedQ_distZ_eq (t : ℝ) : distZ t = GelfondSarnak.circleNorm t := by
  rw [distZ, GelfondSarnak.circleNorm_eq_abs_sub_round]

theorem mixedQ_rpow_neg50_le {Q : ℕ} (hQ : 1 ≤ Q) {a : ℕ} (ha : a ≤ 50) :
    (Q : ℝ) ^ (-(50 : ℝ)) ≤ ((Q : ℝ) ^ a)⁻¹ := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
  have : (a : ℝ) ≤ 50 := by exact_mod_cast ha
  linarith

/-- Paper: `cllt:jointtree`, case Q, "the reference test at `h_*` gives its first condition and
the slopes at `|h − h_*| ≤ 8` in group `g` satisfy the relation and the additional test of its
second condition": the tests `MixedQSlopeTests` give the tests of the lower datum. -/
theorem mixedQ_tests_of (sh : MixedQShape) (ε N : ℝ) (D : MixedQDatum sh) {A : ℕ}
    (z : (Fin A → Bool) → ℤ) (x : ℤ) (hQ : 1 ≤ mixedQRadix sh.q ε N)
    (hstar1 : 1 ≤ mixedQHstar sh.q sh.s ε N)
    (hstarH : mixedQHstar sh.q sh.s ε N ≤ mixedQH1 sh.q sh.s ε N)
    (h : MixedQSlopeTests sh ε N (D.slope x)) :
    (mixedQLowOf sh ε N D z x).Tests (mixedQRadix sh.q ε N) := by
  set Q := mixedQRadix sh.q ε N with hQdef
  set hs := mixedQHstar sh.q sh.s ε N with hhs
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hTs : ((mixedQTstar sh.q sh.s ε N : ℕ) : ℝ) = (Q : ℝ) ^ hs := by
    simp [mixedQTstar, hQdef, hhs]
  have hk1 : ∀ k : ℤ, 1 ≤ |k| → 1 ≤ |(k : ℝ)| := fun k hk => by
    rw [← Int.cast_abs]; exact_mod_cast hk
  have hkQ : ∀ (k : ℤ) (n : ℕ), |k| ≤ (Q : ℤ) ^ n → |(k : ℝ)| ≤ (Q : ℝ) ^ n := fun k n hk => by
    rw [← Int.cast_abs]; exact_mod_cast hk
  have hv₀ : (mixedQLowOf sh ε N D z x).slope = (D.slope x sh.g₀ : ℝ) / (Q : ℝ) ^ hs := by
    simp only [mixedQLowOf, hTs]
  have href : Drawing.SlopeNonresonance Q 50 (mixedQLowOf sh ε N D z x).slope 30 := by
    intro k hk hkQ'
    have h0 : sh.g₀ = sh.g₀ ∧ |(hs : ℤ) - (mixedQHstar sh.q sh.s ε N : ℤ)| ≤ 8 :=
      ⟨rfl, by rw [← hhs, sub_self, abs_zero]; norm_num⟩
    have := (h sh.g₀ hs hstar1 hstarH).1 h0 k (hk1 k hk) (hkQ k 30 hkQ')
    refine (mixedQ_rpow_neg50_le hQ (by norm_num)).trans (this.trans (le_of_eq ?_))
    rw [mixedQ_distZ_eq, hv₀]
    congr 1
    ring
  refine ⟨href, ?_⟩
  rintro ⟨σ, ⟨⟨i, u⟩, hmem⟩⟩
  obtain ⟨hne, hmem2⟩ := Finset.mem_erase.1 hmem
  rw [Finset.mem_product, Finset.mem_Icc] at hmem2
  obtain ⟨-, hu1, huH⟩ := hmem2
  have hv : (mixedQLowOf sh ε N D z x).discSlope (σ, ⟨(i, u), hmem⟩) =
      (D.slope x i : ℝ) / (Q : ℝ) ^ u := rfl
  rw [hv, hv₀]
  by_cases hnear : i = sh.g₀ ∧ |(u : ℤ) - (hs : ℤ)| ≤ 8
  · left
    obtain ⟨hi, hd⟩ := hnear
    subst hi
    have hu : u ≠ hs := fun e => hne (by rw [e])
    have hnr : Drawing.SlopeNonresonance Q 50 ((D.slope x sh.g₀ : ℝ) / (Q : ℝ) ^ u) 30 := by
      intro k hk hkQ'
      have := (h sh.g₀ u hu1 huH).1 ⟨rfl, hd⟩ k (hk1 k hk) (hkQ k 30 hkQ')
      refine (mixedQ_rpow_neg50_le hQ (by norm_num)).trans (this.trans (le_of_eq ?_))
      rw [mixedQ_distZ_eq]
      congr 1
      ring
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · obtain ⟨d, hd'⟩ : ∃ d, hs = u + d := ⟨hs - u, by omega⟩
      have hd8 : d ≤ 8 := by
        have : |(u : ℤ) - (hs : ℤ)| = (d : ℤ) := by
          rw [hd']; push_cast; rw [show (u : ℤ) - (u + d) = -(d : ℤ) by ring, abs_neg]
          exact abs_of_nonneg (by positivity)
        omega
      refine ⟨d, by omega, hd8, Or.inl ?_, hnr⟩
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      congr 1
      rw [hd', pow_add]
      push_cast
      field_simp
    · obtain ⟨d, hd'⟩ : ∃ d, u = hs + d := ⟨u - hs, by omega⟩
      have hd8 : d ≤ 8 := by
        have : |(u : ℤ) - (hs : ℤ)| = (d : ℤ) := by
          rw [hd']; push_cast; rw [show (hs : ℤ) + d - hs = (d : ℤ) by ring]
          exact abs_of_nonneg (by positivity)
        omega
      refine ⟨d, by omega, hd8, Or.inr ?_, hnr⟩
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      congr 1
      rw [hd', pow_add]
      push_cast
      field_simp
  · right
    intro k l hk hkQ' hl hlQ
    have := (h i u hu1 huH).2 hnear k l (hk1 k hk) (hkQ k 8 hkQ') (hk1 l hl) (hkQ l 8 hlQ)
    refine (mixedQ_rpow_neg50_le hQ le_rfl).trans (this.trans (le_of_eq ?_))
    rw [mixedQ_distZ_eq, hTs]
    congr 1
    ring

/-! ## 2. The data measure -/

section Omega

variable {sh : MixedQShape} (data : MixedQData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι))

/-- The configurations: a datum, a base of its history and a pair sequence. -/
abbrev mixedQΩ : Type := Σ ι : Fin data.count, (hist ι).Base × (Fin A → Fin (B ι) × Fin (B ι))

variable (p : Fin data.count → Prop) [DecidablePred p]

/-- The mass `m(ι) w(b) W(s)` (zero off the selected data `p`). -/
def mixedQΩmass (ω : mixedQΩ data B hist) : ℝ :=
  (if p ω.1 then data.mass ω.1 else 0) * (hist ω.1).base.weight ω.2.1 *
    clocSeqW A ((hist ω.1).law ω.2.1) ω.2.2

theorem mixedQΩmass_nonneg (ω : mixedQΩ data B hist) : 0 ≤ mixedQΩmass data B hist p ω := by
  unfold mixedQΩmass
  refine mul_nonneg (mul_nonneg ?_ ((hist ω.1).base.nonneg _)) (clocSeqW_nonneg _ _ _)
  split_ifs
  · exact data.mass_nonneg _
  · exact le_rfl

theorem mixedQΩmass_pos {ω : mixedQΩ data B hist} (h : 0 < mixedQΩmass data B hist p ω) :
    p ω.1 ∧ 0 < (hist ω.1).base.weight ω.2.1 * clocSeqW A ((hist ω.1).law ω.2.1) ω.2.2 ∧
      (hist ω.1).base.weight ω.2.1 ≠ 0 := by
  unfold mixedQΩmass at h
  by_cases hp : p ω.1
  · rw [if_pos hp, mul_assoc] at h
    have h2 := pos_of_mul_pos_right h (data.mass_nonneg _)
    refine ⟨hp, h2, fun h0 => ?_⟩
    rw [h0, zero_mul] at h2
    exact lt_irrefl _ h2
  · rw [if_neg hp] at h
    simp at h

theorem mixedQΩmass_sum_inner (ι : Fin data.count)
    (g : (hist ι).Base → List (Fin (B ι) × Fin (B ι)) → ℝ) :
    ∑ x : (hist ι).Base × (Fin A → Fin (B ι) × Fin (B ι)),
        mixedQΩmass data B hist p ⟨ι, x⟩ * g x.1 (List.ofFn x.2) =
      (if p ι then data.mass ι else 0) * (hist ι).mean g := by
  rw [CUpHistory.cloc_mean_eq_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mixedQΩmass]
  ring

theorem mixedQΩmass_sum_eq (g : ∀ ι, (hist ι).Base → List (Fin (B ι) × Fin (B ι)) → ℝ) :
    ∑ ω : mixedQΩ data B hist, mixedQΩmass data B hist p ω * g ω.1 ω.2.1 (List.ofFn ω.2.2) =
      ∑ ι, (if p ι then data.mass ι else 0) * (hist ι).mean (g ι) := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun ι _ => mixedQΩmass_sum_inner data B hist p ι (g ι)

theorem mixedQΩmass_sum :
    ∑ ω, mixedQΩmass data B hist p ω = ∑ ι, (if p ι then data.mass ι else 0) := by
  have h := mixedQΩmass_sum_eq data B hist p (fun _ _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have : (hist ι).mean (fun _ _ => 1) = 1 := by
    rw [CUpHistory.cloc_mean_eq_sum]
    simp_rw [mul_one, ← Finset.mul_sum, clocSeqW_sum, mul_one]
    exact (hist ι).base.total
  rw [this, mul_one]

end Omega

/-! ## 3. Small estimates -/

theorem mixedQ_arc_const {Q : ℝ} (hQ : 1 ≤ Q) {CU : ℝ} (hCU : 0 ≤ CU) :
    1 / Q + 2 / Real.sqrt (Q ^ 6) + Q ^ 6 * (CU * Q ^ (-20 : ℝ)) ≤ (3 + CU) / Q := by
  have hQ0 : 0 < Q := by linarith
  have hs : Real.sqrt (Q ^ 6) = Q ^ 3 := by
    rw [show Q ^ 6 = (Q ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hs]
  have h1 : 2 / Q ^ 3 ≤ 2 / Q := by
    refine div_le_div_of_nonneg_left (by norm_num) hQ0 ?_
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 3 := pow_le_pow_right₀ hQ (by norm_num)
  have h2 : Q ^ 6 * (CU * Q ^ (-20 : ℝ)) ≤ CU / Q := by
    have e : Q ^ 6 * (CU * Q ^ (-20 : ℝ)) = CU * Q ^ (-14 : ℝ) := by
      rw [show Q ^ 6 = Q ^ ((6 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
      rw [mul_left_comm, ← Real.rpow_add hQ0]
      norm_num
    rw [e, div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)) hCU
  have : (3 + CU) / Q = 1 / Q + 2 / Q + CU / Q := by ring
  rw [this]
  linarith

theorem mixedQ_cupRealMean_nonneg (M : ℕ) {f : ℤ → ℝ} (hf : ∀ y, 0 ≤ f y) :
    0 ≤ cupRealMean M f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => hf _)

theorem mixedQSgn_zero (A : ℕ) : mixedQSgn (fun _ : Fin A => false) = 1 := by
  simp [mixedQSgn]

/-- The defect of the retained weight: `Γ ≥ 4 ‖(q−1)α‖²`. -/
theorem mixedQ_carryDefect_ge (sh : MixedQShape) (α : ℝ) (A : ℕ) :
    4 * distZ (((sh.q : ℝ) - 1) * α) ^ 2 ≤
      carryDefect sh.q (mixedQRetW sh α (fun _ : Fin A => false)) := by
  have h := four_mul_sq_digitDefect_le_carryDefect sh.q (mixedQRetW sh α (fun _ : Fin A => false))
  refine le_trans (le_of_eq ?_) h
  have hw : mixedQRetW sh α (fun _ : Fin A => false) =
      fun n : ℕ => (n : ℝ) * (ccharSign sh.g₀ * α) := by
    funext n; simp [mixedQRetW, mixedQSgn_zero]
  rw [hw, digitDefect_scalar sh.q_ge, mixedQ_distZ_eq]
  have hq : ((sh.q - 1 : ℕ) : ℝ) = (sh.q : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := sh.q_ge; omega)]; simp
  rw [hq]
  unfold ccharSign
  split_ifs
  · rw [one_mul]
  · rw [show ((sh.q : ℝ) - 1) * (-1 * α) = -(((sh.q : ℝ) - 1) * α) by ring, circleNorm_neg]

end GelfondSarnak.LocalLaws
