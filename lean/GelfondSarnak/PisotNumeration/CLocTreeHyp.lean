import GelfondSarnak.PisotNumeration.CLocTreeOff

/-!
# The hypotheses of the lower elimination after the upper tree

Paper, c:pisot-local (proof): "Its nonzero-copy marginals supply test 4 for those copies;
the original copies retain test 4 by undoing its insertion. Its enlarged arguments are all
inside test 2. Pay the mass `O(Q^{-1})` of failed slope tests without conditioning the offset
laws, and apply Lemma c:pisot-lower-elimination."

For a selection `p` of data of positive mass outside the slope-failure set, each with a
history of `A` directions satisfying the conclusions of `c:upper-tree`, the data measure on
`clocΩ` satisfies `CLocLowerHyp` (`cloc_tree_lowerHyp`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The slope tests are the slope tests of the lower elimination. -/
theorem csampSlopeTests_iff (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ)
    (D : CSampLocalDatum sh) : CSampSlopeTests c sh ε N D ↔ CLocSlopeTests c sh.g₀ ε N D.vel :=
  Iff.rfl

/-- The mean over a history of a function of the base only. -/
theorem CUpHistory.cloc_mean_base {A B : ℕ} (h : CUpHistory A B) (g : h.Base → ℝ) :
    h.mean (fun b _ => g b) = h.base.real g := by
  rw [CUpHistory.cloc_mean_eq_sum]
  unfold FiniteLaw.real
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, clocSeqW_sum, mul_one]

section Hyp

variable (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ) (data : CSampLocalData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι)) (p : Fin data.count → Prop)
  [DecidablePred p]

/-- The distinguished copy `(0, g, j_*)`. -/
def clocκ₀ : clocCp A sh := (fun _ => false, sh.g₀, sh.jstar)

/-- Paper, c:pisot-local (proof): the data produced by the upper tree satisfy the hypotheses
of the lower elimination, with `C_dom' = max(|C_dom|, mass bound)`, `C₁' = |C₁| + 1`,
`C_F' = max(C_F, 1)`. -/
theorem cloc_tree_lowerHyp (hyp : PisotLocalHypotheses c sh ε N data)
    (bad : Finset (Fin data.count))
    (hbad : ∀ ι, 0 < data.mass ι → ι ∉ bad → CSampSlopeTests c sh ε N (data.datum ι))
    (hp : ∀ ι, p ι → 0 < data.mass ι ∧ ι ∉ bad)
    {CU : ℝ} (hCU : 0 ≤ CU) (hQ : 0 ≤ csampQ β ε N)
    (hQ20 : CU * csampQ β ε N ^ (-20 : ℝ) ≤ csampQ β ε N ^ (-5 : ℝ))
    (hQ5 : sh.massBound * (CU * csampQ β ε N ^ (-5 : ℝ)) ≤ csampQ β ε N ^ (-1 : ℝ))
    (hQη : csampQ β ε N ^ csampEtaStar β ≤ csampQ β ε N ^ 6)
    (h2 : ∀ ι, p ι → ∀ E : Set ℤ, |(hist ι).base.real (fun b => E.indicator 1 ((hist ι).X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ CU * csampQ β ε N ^ (-5 : ℝ))
    (h4 : ∀ ι, p ι → (hist ι).AlmostSurely
      (fun b pairs => ∀ σ, |((hist ι).point b pairs σ : ℝ)| ≤ 2 * N ^ 2))
    (h6 : ∀ ι, p ι → ∀ b, (hist ι).base.weight b ≠ 0 → ∀ k : Fin A,
      ∀ pre : List (Fin (B ι) × Fin (B ι)),
      pre.length = k.val → ∀ a' : Fin (dimP β) → ℤ, a' ≠ 0 →
      (∀ m, |(a' m : ℝ)| ≤ csampQ β ε N ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ sh.s →
        H.coeff sh.s = cupRow a' (fun m => (data.datum ι).lead sh.g₀ *
          csampPt β (c : ℝ) (csampRstar β ε N) 1 m) * ((hist ι).D b k : ℝ) ^ sh.s →
        ‖((hist ι).law b pre).complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤
          CU * csampQ β ε N ^ (-20 : ℝ)) :
    CLocLowerHyp c sh.g₀ (fun κ : clocCp A sh => κ.2.1) (clocκ₀ sh) sh.massBound
      (max |sh.Cdom| sh.massBound) (|sh.C₁| + 1) (max sh.CF 1) ε N
      (clocΩmass data B hist p) (clocΩvel data B hist) (clocΩarg data B hist) := by
  classical
  have hmass_pos : ∀ ω : clocΩ data B hist, 0 < clocΩmass data B hist p ω →
      p ω.1 ∧ 0 < (hist ω.1).base.weight ω.2.1 * clocSeqW A ((hist ω.1).law ω.2.1) ω.2.2 := by
    intro ω hω
    unfold clocΩmass at hω
    by_cases hpω : p ω.1
    · rw [if_pos hpω, mul_assoc] at hω
      exact ⟨hpω, pos_of_mul_pos_right hω (data.mass_nonneg _)⟩
    · rw [if_neg hpω] at hω; simp at hω
  have hsum_le : ∑ ω, clocΩmass data B hist p ω ≤ sh.massBound := by
    rw [clocΩmass_sum]
    refine le_trans (Finset.sum_le_sum fun ι _ => ?_) hyp.mass_le
    split_ifs
    · exact le_rfl
    · exact data.mass_nonneg ι
  have hMB : 0 ≤ sh.massBound :=
    le_trans (Finset.sum_nonneg fun ω _ => clocΩmass_nonneg data B hist p ω) hsum_le
  have hQ1 : 0 ≤ csampQ β ε N ^ (-1 : ℝ) := Real.rpow_nonneg hQ _
  have hQ5' : 0 ≤ csampQ β ε N ^ (-5 : ℝ) := Real.rpow_nonneg hQ _
  refine ⟨clocΩmass_nonneg data B hist p, hsum_le, ?_, ?_, ?_⟩
  · -- slope tests
    intro ω hω
    obtain ⟨hpω, _⟩ := hmass_pos ω hω
    obtain ⟨hm, hnb⟩ := hp ω.1 hpω
    exact (csampSlopeTests_iff c sh ε N _).1 (hbad ω.1 hm hnb)
  · -- integrality and `c:pisot-affine`
    intro ω hω κ t ht
    obtain ⟨hpω, hw⟩ := hmass_pos ω hω
    obtain ⟨hm, _⟩ := hp ω.1 hpω
    have hz := (hist ω.1).cloc_of_almostSurely (h4 ω.1 hpω) ω.2.1 ω.2.2 hw κ.1
    have hT := hyp.affine ω.1 hm κ.2.1 κ.2.2 ((hist ω.1).point ω.2.1 (List.ofFn ω.2.2) κ.1) t
      hz ht
    refine ⟨hT.1, fun b hb m => ?_⟩
    have := hT.2 b hb m
    simpa [clocΩarg, clocΩvel] using this
  · -- the offsets
    rintro ⟨σ, i, j⟩ hi hκ
    simp only at hi
    subst hi
    by_cases hσ : ∃ k, σ k = true
    · -- a nonzero vertex: the empirical law
      have hchar : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
          (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
          ‖∑ ω, (clocΩmass data B hist p ω : ℂ) * mFourier k (ctorProj (csampPt β (c : ℝ)
            (csampRstar β ε N) (clocΩarg data B hist ω (σ, sh.g₀, j) 0 -
              clocΩarg data B hist ω (clocκ₀ sh) 0)))‖ ≤
            max sh.CF 1 * csampQ β ε N ^ (-5 : ℝ) * ∑ ω, clocΩmass data B hist p ω := by
        intro k hk hkQ
        have hkm : ∀ m, |(k m : ℝ)| ≤ csampQ β ε N ^ 6 := fun m =>
          ((Int.cast_abs (R := ℝ)).symm.le.trans (by
            have := norm_le_pi_norm k m
            simpa [Int.norm_eq_abs] using this)).trans (hkQ.trans hQη)
        rw [Fintype.sum_sigma]
        have hι : ∀ ι : Fin data.count, ‖∑ x : (hist ι).Base × (Fin A → Fin (B ι) × Fin (B ι)),
            (clocΩmass data B hist p ⟨ι, x⟩ : ℂ) * mFourier k (ctorProj (csampPt β (c : ℝ)
              (csampRstar β ε N) (clocΩarg data B hist ⟨ι, x⟩ (σ, sh.g₀, j) 0 -
                clocΩarg data B hist ⟨ι, x⟩ (clocκ₀ sh) 0)))‖ ≤
            (if p ι then data.mass ι else 0) * (CU * csampQ β ε N ^ (-20 : ℝ)) := by
          intro ι
          rw [Fintype.sum_prod_type]
          have e : ∀ (b : (hist ι).Base) (sq : Fin A → Fin (B ι) × Fin (B ι)),
              (clocΩmass data B hist p ⟨ι, (b, sq)⟩ : ℂ) * mFourier k (ctorProj (csampPt β (c : ℝ)
                (csampRstar β ε N) (clocΩarg data B hist ⟨ι, (b, sq)⟩ (σ, sh.g₀, j) 0 -
                  clocΩarg data B hist ⟨ι, (b, sq)⟩ (clocκ₀ sh) 0))) =
              (((if p ι then data.mass ι else 0) * (hist ι).base.weight b : ℝ) : ℂ) *
                ((clocSeqW A ((hist ι).law b) sq : ℂ) * mFourier k (ctorProj (csampPt β (c : ℝ)
                  (csampRstar β ε N) (((data.datum ι).P sh.g₀ j).eval
                    ((hist ι).point b (List.ofFn sq) σ : ℝ) -
                  ((data.datum ι).P sh.g₀ sh.jstar).eval ((hist ι).X b : ℝ))))) := by
            intro b sq
            simp only [clocΩmass, clocΩarg, clocκ₀, CUpHistory.cloc_point_zero, Int.cast_zero,
              mul_zero, add_zero]
            push_cast
            ring
          simp_rw [e, ← Finset.mul_sum]
          refine (norm_sum_le _ _).trans ?_
          have hb : ∀ b : (hist ι).Base, ‖(((if p ι then data.mass ι else 0) *
              (hist ι).base.weight b : ℝ) : ℂ) * ∑ sq, (clocSeqW A ((hist ι).law b) sq : ℂ) *
                mFourier k (ctorProj (csampPt β (c : ℝ) (csampRstar β ε N)
                  (((data.datum ι).P sh.g₀ j).eval ((hist ι).point b (List.ofFn sq) σ : ℝ) -
                  ((data.datum ι).P sh.g₀ sh.jstar).eval ((hist ι).X b : ℝ))))‖ ≤
              (if p ι then data.mass ι else 0) * (hist ι).base.weight b *
                (CU * csampQ β ε N ^ (-20 : ℝ)) := by
            intro b
            have hnn : 0 ≤ (if p ι then data.mass ι else 0) * (hist ι).base.weight b := by
              refine mul_nonneg ?_ ((hist ι).base.nonneg _)
              split_ifs
              · exact data.mass_nonneg _
              · exact le_rfl
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
            by_cases hpι : p ι
            · by_cases hwb : (hist ι).base.weight b = 0
              · simp [hwb]
              · refine mul_le_mul_of_nonneg_left ?_ hnn
                refine cloc_vertex_char sh.s_pos (hist ι) (csampQ β ε N) CU _ (h6 ι hpι) (c : ℝ)
                  (csampRstar β ε N) _ _ ((data.datum ι).degree_eq _ _) ?_ b hwb σ hσ k hk hkm
                rw [(data.datum ι).lead_eq]
            · simp [hpι]
          refine (Finset.sum_le_sum fun b _ => hb b).trans (le_of_eq ?_)
          rw [← Finset.sum_mul, ← Finset.mul_sum, (hist ι).base.total, mul_one]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ι _ => hι ι).trans ?_)
        rw [← Finset.sum_mul, ← clocΩmass_sum data B hist p]
        have hS0 : 0 ≤ ∑ ω, clocΩmass data B hist p ω :=
          Finset.sum_nonneg fun ω _ => clocΩmass_nonneg data B hist p ω
        calc (∑ ω, clocΩmass data B hist p ω) * (CU * csampQ β ε N ^ (-20 : ℝ))
            ≤ (∑ ω, clocΩmass data B hist p ω) * (max sh.CF 1 * csampQ β ε N ^ (-5 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (hQ20.trans ?_) hS0
              exact le_mul_of_one_le_left hQ5' (le_max_right _ _)
          _ = _ := by ring
      obtain ⟨ν, hν, hdom⟩ := cloc_emp_domination (β := β) (ε := ε) (N := N)
        (clocΩmass_nonneg data B hist p)
        (fun ω => ctorProj (csampPt β (c : ℝ) (csampRstar β ε N)
          (clocΩarg data B hist ω (σ, sh.g₀, j) 0 - clocΩarg data B hist ω (clocκ₀ sh) 0)))
        (le_trans zero_le_one (le_max_right _ _)) hQ (hsum_le.trans (le_max_right _ _)) hchar
      refine ⟨ν, hν, fun S hS => ?_⟩
      have := hdom S hS
      have h0 : 0 ≤ (|sh.C₁| + 1) * csampQ β ε N ^ (-1 : ℝ) := by positivity
      linarith
    · -- the vertex `σ = 0`: test 4 and the law of `X'`
      push Not at hσ
      have hσ0 : σ = fun _ => false := funext fun k => by simpa using hσ k
      subst hσ0
      have hj : j ≠ sh.jstar := fun h => hκ (by subst h; rfl)
      obtain ⟨ν, hν, hdom⟩ := hyp.offset j hj
      refine ⟨ν, ⟨hν.1, fun k hk hkQ => (hν.2 k hk hkQ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ5')⟩, fun S hS => ?_⟩
      set φ : Fin data.count → ℤ → ℝ := fun ι x => S.indicator 1 (ctorProj (csampPt β (c : ℝ)
        (csampRstar β ε N) (((data.datum ι).P sh.g₀ j).eval (x : ℝ) -
          ((data.datum ι).P sh.g₀ sh.jstar).eval (x : ℝ)))) with hφ
      have hφ01' : ∀ ι x, φ ι x = 0 ∨ φ ι x = 1 := fun ι x => by
        simp only [hφ, Set.indicator]; split_ifs <;> simp
      have hφ01 : ∀ ι x, 0 ≤ φ ι x := fun ι x => by
        rcases hφ01' ι x with h | h <;> rw [h] <;> norm_num
      have e1 : ∑ ω, clocΩmass data B hist p ω * S.indicator 1 (ctorProj (csampPt β (c : ℝ)
            (csampRstar β ε N) (clocΩarg data B hist ω ((fun _ => false), sh.g₀, j) 0 -
              clocΩarg data B hist ω (clocκ₀ sh) 0))) =
          ∑ ι, (if p ι then data.mass ι else 0) *
            (hist ι).base.real (fun b => φ ι ((hist ι).X b)) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun ι _ => ?_
        rw [← CUpHistory.cloc_mean_base, ← clocΩmass_sum_inner]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [clocΩarg, clocκ₀, CUpHistory.cloc_point_zero, Int.cast_zero, mul_zero,
          add_zero, hφ]
      rw [e1]
      have hE : ∀ ι, (hist ι).base.real (fun b => φ ι ((hist ι).X b)) =
          (hist ι).base.real (fun b => {x : ℤ | φ ι x = 1}.indicator 1 ((hist ι).X b)) ∧
          cupRealMean ⌊N ^ 2⌋₊ (φ ι) =
            cupRealMean ⌊N ^ 2⌋₊ ({x : ℤ | φ ι x = 1}.indicator 1) := by
        have hφ' : ∀ ι, φ ι = {x : ℤ | φ ι x = 1}.indicator 1 := by
          intro ι; funext x
          rcases hφ01' ι x with h | h
          · rw [h, Set.indicator_of_notMem (by simp [h])]
          · rw [h, Set.indicator_of_mem (by simp [h])]; rfl
        intro ι
        exact ⟨congrArg _ (funext fun b => congrFun (hφ' ι) _), congrArg _ (hφ' ι)⟩
      have hstep : ∀ ι, (if p ι then data.mass ι else 0) *
          (hist ι).base.real (fun b => φ ι ((hist ι).X b)) ≤
          data.mass ι * cupRealMean ⌊N ^ 2⌋₊ (φ ι) +
            data.mass ι * (CU * csampQ β ε N ^ (-5 : ℝ)) := by
        intro ι
        have hmean0 : 0 ≤ cupRealMean ⌊N ^ 2⌋₊ (φ ι) := by
          unfold cupRealMean
          exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun x _ => hφ01 ι x)
        by_cases hpι : p ι
        · rw [if_pos hpι, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (data.mass_nonneg _)
          have := h2 ι hpι {x : ℤ | φ ι x = 1}
          rw [← (hE ι).1, ← (hE ι).2] at this
          linarith [(abs_le.1 this).2]
        · rw [if_neg hpι, zero_mul]
          exact add_nonneg (mul_nonneg (data.mass_nonneg _) hmean0)
            (mul_nonneg (data.mass_nonneg _) (mul_nonneg hCU hQ5'))
      refine (Finset.sum_le_sum fun ι _ => hstep ι).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hoff := hdom S hS
      have hoffeq : ∑ ι, data.mass ι * cupRealMean ⌊N ^ 2⌋₊ (φ ι) =
          csampOffsetMass c sh ε N data j S := rfl
      rw [hoffeq]
      have hm2 : (∑ ι, data.mass ι) * (CU * csampQ β ε N ^ (-5 : ℝ)) ≤
          csampQ β ε N ^ (-1 : ℝ) :=
        (mul_le_mul_of_nonneg_right hyp.mass_le (mul_nonneg hCU hQ5')).trans hQ5
      have hνS : 0 ≤ (ν S).toReal := ENNReal.toReal_nonneg
      have h1 : sh.Cdom * (ν S).toReal ≤ max |sh.Cdom| sh.massBound * (ν S).toReal :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) hνS
      have h3 : sh.C₁ * csampQ β ε N ^ (-1 : ℝ) ≤ |sh.C₁| * csampQ β ε N ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hQ1
      nlinarith

end Hyp

end GelfondSarnak.PisotNumeration
