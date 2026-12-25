import GelfondSarnak.PisotNumeration.CMatKElem
import GelfondSarnak.PisotNumeration.CCubeLFinal

/-!
# Theorem `c:matrix-cube` (Theorem C (ii)/(iii))

Paper, Appendix `pisot.tex`, Theorem `c:matrix-cube`, the final assembly: the marker data
(`ctor_marker`), the trial constant `a₀` of the bad offsets (`ctorTor_trials_bad_gen`), the
class construction (`cmatK_setup`) with robust families of mass defect `≤ a₀`, the joint
success set `O_g` with a direction `υ` (`cmatK_haar_dir`) and a box radius with margin
(`cmatK_margin`); then `cmatK_elem` for large `W` and the trivial bound for small `W`.
Hence `CMatCubeStatementCan β` and, by `cmat_theorem_of_can`, `CMatCubeTheorem`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory ProbabilityTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cmatK_card_cond (ne : ℕ) : Fintype.card (Option (Fin ne × Fin 3)) = 1 + 3 * ne := by
  simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; ring

/-- Paper: c:matrix-cube (for the canonical window word). -/
theorem cmatK_statementCan (hW : WeakFiniteness) (hP : IsPisot β) (hβi : ∀ m : ℤ, β ≠ m) :
    CMatCubeStatementCan β := by
  classical
  intro Q _ _ Nm F r J hr hJ η hη _hη' Cdom C₁ CF M
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨J₀, a, ε, c₀, -, hε, hε4, hUpos, hmark⟩ := ccubeK_marker_of (ctor_marker hW hP)
  have hκ : 0 < η / 2 := by positivity
  have hκη : η / 2 < η := by linarith
  obtain ⟨a₀b, ha₀b, hbad⟩ := ctorTor_trials_bad_gen hβ (calgA β) (ctorTor_domHyp_V hP)
    (ctorTor_growthHyp_V hP) hκ hκη (δ := 1 / (2 * ((r : ℝ) * ((J : ℝ) + 1)))) (by positivity)
  set Kmax : ℕ := 1 + 3 * Nat.card (Equiv.Perm F.V0) with hKmax
  have hK1 : (1 : ℝ) ≤ Kmax := by
    have : 1 ≤ Kmax := by omega
    exact_mod_cast this
  set a₀ : ℝ := min (a₀b / (Kmax + 1)) (1 / (2 * (J + 1) * (Kmax + 1))) with ha₀d
  have ha₀ : 0 < a₀ := lt_min (by positivity) (by positivity)
  have ha₀1 : a₀ < 1 := by
    have h1 : 1 / (2 * ((J : ℝ) + 1) * (Kmax + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ J := Nat.cast_nonneg _
      nlinarith
    exact (min_le_right _ _).trans_lt h1
  obtain ⟨ne, hne, L, Y, t, Zg, Zk, ξr, rr, hL, hY, hK, ht, hcomp, hrw, hR, hrr, hbox, hfam⟩ :=
    cmatK_setup F hW hP hβi ha₀ ha₀1 hmark hε
  have hfam' : ∀ k : Option (Fin ne × Fin 3), ∃ (h n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ))
      (O : Set (CTorV β)) (σ d : ℝ), CMatKRob β n₀ E₀ O σ d ∧
      volume Oᶜ ≤ ENNReal.ofReal a₀ ∧ h + n₀ ≤ L.len ∧
      ∀ e ∈ E₀, ∃ a ∈ (cmatKExtC L k).alts, a.1 = h + e.1 ∧
        a.2 (fun _ => (false, false)) = e.2.1 := hfam
  choose hk nk Ek Ok σk dk hRk hvolk hlenk haltk using hfam'
  -- the joint success set
  obtain ⟨hOgo, hOgv⟩ := cmatK_Og hP hk Ok (fun k => (hRk k).2.1) hvolk
  set Og : Set (CTorV β) := ⋂ k, ((ctorA β)^[hk k]) ⁻¹' Ok k with hOg
  have hcardK : (Fintype.card (Option (Fin ne × Fin 3)) : ℝ) ≤ Kmax := by
    rw [cmatK_card_cond]
    have : 1 + 3 * ne ≤ Kmax := by omega
    exact_mod_cast this
  have hOgv' : volume Ogᶜ ≤
      ENNReal.ofReal ((Fintype.card (Option (Fin ne × Fin 3)) : ℝ) * a₀) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact hOgv
  have hOgb : volume Ogᶜ ≤ ENNReal.ofReal a₀b := by
    refine hOgv'.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : a₀ ≤ a₀b / (Kmax + 1) := min_le_left _ _
    have h2 : (Fintype.card (Option (Fin ne × Fin 3)) : ℝ) * a₀ ≤ Kmax * (a₀b / (Kmax + 1)) :=
      mul_le_mul hcardK h1 ha₀.le (by positivity)
    have h3 : (Kmax : ℝ) * (a₀b / (Kmax + 1)) ≤ a₀b := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hJO : (J : ENNReal) * volume Ogᶜ < 1 := by
    have h1 : (J : ℝ) * ((Fintype.card (Option (Fin ne × Fin 3)) : ℝ) * a₀) < 1 := by
      have h2 : a₀ ≤ 1 / (2 * (J + 1) * (Kmax + 1)) := min_le_right _ _
      have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
      have h3 : (J : ℝ) * ((Fintype.card (Option (Fin ne × Fin 3)) : ℝ) * a₀) ≤
          J * (Kmax * (1 / (2 * (J + 1) * (Kmax + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcardK h2 ha₀.le (by positivity)) hJ0
      have h4 : (J : ℝ) * (Kmax * (1 / (2 * (J + 1) * (Kmax + 1)))) < 1 := by
        rw [show (J : ℝ) * (Kmax * (1 / (2 * (J + 1) * (Kmax + 1)))) =
          (J * Kmax) / (2 * (J + 1) * (Kmax + 1)) by ring, div_lt_one (by positivity)]
        nlinarith
      linarith
    calc (J : ENNReal) * volume Ogᶜ ≤
          (J : ENNReal) * ENNReal.ofReal ((Fintype.card (Option (Fin ne × Fin 3)) : ℝ) * a₀) :=
          mul_le_mul' le_rfl hOgv'
      _ = ENNReal.ofReal ((J : ℝ) * ((Fintype.card (Option (Fin ne × Fin 3)) : ℝ) * a₀)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg J)]
          congr 1
          exact (ENNReal.ofReal_natCast J).symm
      _ < 1 := by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h1
  have hOpos : 0 < volume (Ok none) := by
    by_contra h0
    push Not at h0
    have h1 : volume (Set.univ : Set (CTorV β)) ≤ volume (Ok none) + volume (Ok none)ᶜ := by
      rw [← Set.union_compl_self (Ok none)]
      exact measure_union_le _ _
    rw [measure_univ, nonpos_iff_eq_zero.1 h0, zero_add] at h1
    have h2 := h1.trans (hvolk none)
    have h3 : ENNReal.ofReal a₀ < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ha₀1
    exact absurd (h2.trans_lt h3) (lt_irrefl _)
  -- the direction and the box radius
  obtain ⟨υ, hυ'⟩ := cmatK_haar_dir hOgo.measurableSet hJO ξr
  have hυ : ∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ k, (ctorA β)^[hk k] (ctorProj (ξr + n • υ)) ∈ Ok k :=
    fun n h1 h2 k => Set.mem_iInter.1 (hυ' n h1 h2) k
  obtain ⟨r₀, hr₀0, hr₀, hmargin⟩ := cmatK_margin hP hk σk (fun k => (hRk k).1) J hrr
  obtain ⟨Gd, hGd⟩ := hbad Ogᶜ hOgo.isClosed_compl hOgb
  obtain ⟨c, C, hc, W₀, hW₀⟩ := cmatK_elem F hP hmark hε hε4 hUpos hr hJ hη Cdom C₁ CF M hL Y
    hY hK t ht hcomp hrw hR hk nk Ek Ok σk dk hRk hlenk haltk hOpos hbox hr₀0 hr₀ hυ hmargin hGd
  -- small `W`: the trivial bound
  set Mp := max M 0 with hMp
  have hMp0 : 0 ≤ Mp := le_max_right _ _
  have hpWc : 0 ≤ ((β : ℝ) ^ W₀) ^ c := Real.rpow_nonneg (by positivity) _
  refine ⟨c, max C 0 + Mp * ((β : ℝ) ^ W₀) ^ c, hc, fun W E E₀ μ ν hE₀ h₀ hEok hμ hν => ?_⟩
  set X : ℝ := ((β : ℝ) ^ W) ^ (-c) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  by_cases hWW : W₀ ≤ W
  · have h1 := hW₀ W hWW E E₀ μ ν hE₀ h₀ hEok hμ hν
    refine h1.trans ?_
    have : C * X ≤ max C 0 * X := mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
    nlinarith [mul_nonneg (mul_nonneg hMp0 hpWc) hX0]
  · push Not at hWW
    obtain ⟨hμfin, hμM, -, -⟩ := hμ
    have := hμfin
    have : ∀ i, IsMarkovKernel (ν i) := hν.1
    have htriv := cmatK_trivial (W := W) F E μ ν hμM
    have h1 : ((β : ℝ) ^ W₀) ^ (-c) ≤ X :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ hβ.le hWW.le)
        (by linarith)
    have h2 : Mp ≤ Mp * ((β : ℝ) ^ W₀) ^ c * X := by
      have h3 : ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W₀) ^ (-c) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      calc Mp = Mp * (((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W₀) ^ (-c)) := by rw [h3, mul_one]
        _ ≤ Mp * (((β : ℝ) ^ W₀) ^ c * X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hpWc) hMp0
        _ = Mp * ((β : ℝ) ^ W₀) ^ c * X := by ring
    refine htriv.trans (h2.trans ?_)
    rw [add_mul]
    nlinarith [mul_nonneg (le_max_right C 0) hX0]

/-- Paper: c:matrix-cube (Theorem C (ii)/(iii)). -/
theorem cmat_cube_theorem : CMatCubeTheorem :=
  cmat_theorem_of_can fun hW _β _ hP hβ => cmatK_statementCan hW hP hβ

end GelfondSarnak.PisotNumeration
