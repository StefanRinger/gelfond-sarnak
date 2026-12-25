import GelfondSarnak.LocalLaws.OstStatements
import GelfondSarnak.PisotNumeration.COstMain
import GelfondSarnak.PisotNumeration.COstUMain

/-!
# The introductory notions of Section `cllt:ostrowski-laws`

Paper, Appendix `pisot-laws.tex`, Section `cllt:ostrowski-laws`, first paragraphs: the
Ostrowski expansion, the choice of `j₀, r_*, s_*`, the arc functions `C` and `G_c`, the identity
(cllt:o-identity), `G_c(x + 1/d) = G_c(x) + s_*`, Haar uniformity for `(s_*, d) = 1`, the purely
periodic choice, the preperiod example `[0; 1, 2, 2, …]`, (cllt:o-bad) and the coordinate
relations. Most parts are the proved statements of `PisotNumeration.COstMain`.

* `ostIntro_holds : OstIntroStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- Paper: `cllt:ostrowski-laws`. `G_c` depends only on `c (mod d)`. -/
theorem ostGClass_holds : OstGClassStatement := by
  intro a A _ j₀ rS sS c c' hc x
  unfold Gres
  exact ((hc.mul_left rS).add_right _).add_right _

/-- Paper: `cllt:ostrowski-laws`. `G_c(x + 1/d) = G_c(x) + s_* (mod d)`. -/
theorem ostGShift_holds : OstGShiftStatement := by
  intro a A hb j₀ rS sS c x
  exact costu_gres_shift hb (cost_dAlpha_pos hb) j₀ rS sS c x

/-- The Haar probability `Pr_x(G_c(x) ≡ k)` as the measure used in `costu_single`. -/
theorem ostGLaw_eq (a : ℕ → ℕ) (d j₀ : ℕ) (rS sS c k : ℤ) :
    ostGLaw a d j₀ rS sS c k = (volume (costuB a d j₀ rS sS c d k ∩ Set.Ico (0 : ℝ) 1)).toReal := by
  unfold ostGLaw costuB
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact and_comm

/-- Paper: `cllt:ostrowski-laws`. Haar uniformity of `G_c (mod d)` for `(s_*, d) = 1`. -/
theorem ostGUniform_holds : OstGUniformStatement := by
  intro a A hb j₀ rS sS hcop c k
  have hd := cost_dAlpha_pos hb
  rw [ostGLaw_eq, costu_single hb hd j₀ rS sS c hcop hd dvd_rfl k, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have : (dAlpha a A : ℝ) ≠ 0 := by exact_mod_cast (show dAlpha a A ≠ 0 by omega)
  field_simp

/-- Paper: `cllt:ostrowski-laws`. All partial quotients divisible by `d` allow `j₀ = 0`,
`r_* = s_* = 1`. -/
theorem ostAllDivisibleChoice_holds : OstAllDivisibleChoiceStatement := by
  intro a A _ hdiv
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · exact_mod_cast hdiv (j + 1) (by omega)
  · simp
  · have h1 := hdiv 1 le_rfl
    simp only [zero_add, q_one, p_one, one_mul, Nat.cast_one]
    rw [Int.modEq_iff_dvd]
    have : (1 : ℤ) - ((a 1 : ℤ) + 1) = -(a 1 : ℤ) := by ring
    rw [this, dvd_neg]
    exact_mod_cast h1

/-! ### The preperiod example `[0; 1, 2, 2, …]` -/

theorem ostPreperiodExample_bounded : Bounded ostPreperiodExample 2 :=
  ⟨fun i _ => by unfold ostPreperiodExample; split_ifs <;> norm_num,
    fun i _ => by unfold ostPreperiodExample; split_ifs <;> norm_num⟩

theorem ostPreperiodExample_dAlpha : dAlpha ostPreperiodExample 2 = 2 := by
  classical
  have hfil : (Finset.Icc 1 2).filter
      (fun x => ∀ N, ∃ i, N ≤ i ∧ ostPreperiodExample i = x) = {2} := by
    ext x
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      obtain ⟨i, hi, hix⟩ := h 2
      unfold ostPreperiodExample at hix
      split_ifs at hix with h' <;> omega
    · rintro rfl
      refine ⟨by norm_num, fun N => ⟨N + 2, by omega, ?_⟩⟩
      unfold ostPreperiodExample
      simp [show N + 2 ≠ 1 by omega]
  unfold dAlpha
  rw [show ((Finset.Icc 1 2).filter
      (fun x => ∀ N, ∃ i, N ≤ i ∧ ostPreperiodExample i = x)) = {2} from hfil]
  simp

theorem ostPreperiodExample_q_odd : ∀ j, Odd (q ostPreperiodExample j) ∧
    Odd (q ostPreperiodExample (j + 1))
  | 0 => ⟨by simp, by simp [ostPreperiodExample]⟩
  | j + 1 => by
    refine ⟨(ostPreperiodExample_q_odd j).2, ?_⟩
    rw [show j + 1 + 1 = j + 2 from rfl, q_add_two]
    have h2 : ostPreperiodExample (j + 2) = 2 := by
      unfold ostPreperiodExample; simp [show j + 2 ≠ 1 by omega]
    rw [h2]
    exact (even_two_mul _).add_odd (ostPreperiodExample_q_odd j).1

theorem ostPreperiodExample_z (v : ℕ) : z ostPreperiodExample v ≡ v [MOD 2] := by
  have hb := ostPreperiodExample_bounded
  have hv := cost_lt_q_succ hb v
  have hz := cost_z_eq hb hv
  have hval := cost_value_digit hb hv
  rw [← ZMod.natCast_eq_natCast_iff]
  conv_rhs => rw [← hval]
  rw [hz]
  unfold value
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq : ((q ostPreperiodExample j : ℕ) : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod, Nat.odd_iff.mp (ostPreperiodExample_q_odd j).1, Nat.cast_one]
  rw [hq, mul_one]

/-- Paper: `cllt:ostrowski-laws`. The preperiod example. -/
theorem ostPreperiodExample_holds : OstPreperiodExampleStatement :=
  ⟨ostPreperiodExample_bounded, ostPreperiodExample_dAlpha,
    fun j => (ostPreperiodExample_q_odd j).1, ostPreperiodExample_z⟩

/-! ### Coordinate relations -/

theorem ost_dot_bvec (a : ℕ → ℕ) (h : ℕ) (k : Fin 2 → ℤ) :
    castZ2 k ⬝ᵥ bvec a h = (k 0 : ℝ) * ePrev a h + (k 1 : ℝ) * COst.e a h := by
  simp [dotProduct, Fin.sum_univ_two, castZ2, bvec]

theorem ost_dot_lInt (a : ℕ → ℕ) (h : ℕ) (k : Fin 2 → ℤ) :
    k ⬝ᵥ lInt a h = k 0 * (qPrev a h : ℤ) + k 1 * (q a h : ℤ) := by
  simp [dotProduct, Fin.sum_univ_two, lInt]

/-- Paper: `cllt:ostrowski-laws`. The coordinate relations of `b_h` and `l_h`. -/
theorem ostCoordRelations_holds : OstCoordRelationsStatement := by
  intro a A hb h k
  have hdet := cost_det_prev (a := a) h
  have hsq : ((-1 : ℤ) ^ h) * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  constructor
  · intro hk
    rw [ost_dot_bvec, cost_ePrev_eq] at hk
    unfold COst.e at hk
    have hmu : ((k 0 * qPrev a h + k 1 * q a h : ℤ) : ℝ) * alpha a -
        ((k 0 * pPrev a h + k 1 * p a h : ℤ) : ℝ) = 0 := by
      push_cast; linear_combination hk
    have hm0 : (k 0 * qPrev a h + k 1 * q a h : ℤ) = 0 := by
      by_contra hm0
      have := cost_dioph hb _ hm0 (k 0 * pPrev a h + k 1 * p a h)
      rw [hmu, abs_zero] at this
      have hpos : 0 < 1 / (4 * ((A : ℝ) + 1) *
          |((k 0 * qPrev a h + k 1 * q a h : ℤ) : ℝ)|) := by
        have : (0 : ℝ) < |((k 0 * qPrev a h + k 1 * q a h : ℤ) : ℝ)| :=
          abs_pos.mpr (by exact_mod_cast hm0)
        positivity
      linarith
    have hu0 : (k 0 * pPrev a h + k 1 * p a h : ℤ) = 0 := by
      rw [hm0] at hmu
      have : ((k 0 * pPrev a h + k 1 * p a h : ℤ) : ℝ) = 0 := by
        rw [Int.cast_zero, zero_mul, zero_sub, neg_eq_zero] at hmu; exact hmu
      exact_mod_cast this
    have hk0 : k 0 = 0 := by
      have : k 0 * (-(-1) ^ h) = 0 := by
        linear_combination (p a h : ℤ) * hm0 - (q a h : ℤ) * hu0 - k 0 * hdet
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exfalso; have := neg_eq_zero.mp h0; exact pow_ne_zero h (by norm_num) this
    have hk1 : k 1 = 0 := by
      have : k 1 * (-(-1) ^ h) = 0 := by
        linear_combination (-(pPrev a h : ℤ)) * hm0 + (qPrev a h : ℤ) * hu0 - k 1 * hdet
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exfalso; have := neg_eq_zero.mp h0; exact pow_ne_zero h (by norm_num) this
    ext i; fin_cases i
    · exact hk0
    · exact hk1
  · rw [ost_dot_lInt]
    constructor
    · intro hk
      set ε : ℤ := -(-1) ^ h with hε
      have hε2 : ε * ε = 1 := by rw [hε]; linear_combination hsq
      refine ⟨-ε * (k 1 * p a h + k 0 * pPrev a h), ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
        linear_combination (ε * (p a h : ℤ)) * hk - k 0 * hε2 - (ε * k 0) * hdet
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul]
        linear_combination (-ε * (pPrev a h : ℤ)) * hk - k 1 * hε2 - (ε * k 1) * hdet
    · rintro ⟨m, rfl⟩
      simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring

/-- Paper: Section `cllt:ostrowski-laws`, the introductory notions. -/
theorem ostIntro_holds : OstIntroStatement :=
  ⟨cost_expansion_thm, cost_residue_choice_thm, cost_residue_arcs_thm,
    cost_residue_identity_thm, ostGClass_holds, ostGShift_holds, ostGUniform_holds,
    ostAllDivisibleChoice_holds, ostPreperiodExample_holds, cost_det_recurrence,
    cost_det_cell_shape, cost_det_cell_boundary, ostCoordRelations_holds⟩

end GelfondSarnak.LocalLaws
