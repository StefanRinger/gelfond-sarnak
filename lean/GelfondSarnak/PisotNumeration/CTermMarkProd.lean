import GelfondSarnak.PisotNumeration.CTermMarkTrial

/-!
# The product of separated box trials

Paper, Lemma `c:marker-failure` (proof): the failure of `T` box trials at the levels
`h_0, …, h_{T−1}` is majorized by `∏_i g(p_{h_i}(x))`; expanding the product,

`∑_{fail} w(n) ≤ ĝ(0)^T ∑ w(n) + 3^T max_{F ≠ 0} |∑ w(n) e(x_n ∑_i ξ(F_i)β^{−h_i})|`,

the maximum over the nonzero frequency families `F` of height at most `m`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The test point `p_h(x) = physPoint(−x/β^h)`. -/
def ctermY (x : ℝ) (h : ℕ) : Fin (dimP β) → ℝ := physPoint β (-(x / β ^ h))

/-- The mean `ĝ(0)` bound `q = 1 + u₀^m − (m + 1)^{−2d}` of the box majorant. -/
def ctermQ (d m : ℕ) (ε : ℝ) : ℝ := 1 + ctermU0 ε ^ m - (1 / ((m : ℝ) + 1) ^ 2) ^ d

theorem cterm_dotR_physPoint (F : Fin (dimP β) → ℤ) (t : ℝ) :
    dotR F (physPoint β t) = t * xiF β F := by
  unfold dotR physPoint xiF
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The joint frequency `λ_F = ∑_i ξ(F_i)β^{−h_i}` of a frequency family. -/
def ctermLam (β : ℝ) [Fact (IsIntegral ℤ β)] {T : ℕ} (h : Fin T → ℕ)
    (F : Fin T → Fin (dimP β) → ℤ) : ℝ :=
  ∑ i, xiF β (F i) / β ^ h i

theorem cterm_e_neg_conj (y : ℝ) : e (-y) = (starRingEnd ℂ) (e y) := e_neg y

/-- Paper: c:marker-failure (proof). The separated trial count with an abstract bound on the
nonzero modes. -/
theorem cterm_trial_count {ι : Type*} (S : Finset ι) (w : ι → ℝ) (hw : ∀ n ∈ S, 0 ≤ w n)
    (x : ι → ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (p : Fin (dimP β) → ℝ)
    {T : ℕ} (h : Fin T → ℕ) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ F : Fin T → Fin (dimP β) → ℤ, (∀ i k, |F i k| ≤ m) → F ≠ 0 →
      ‖∑ n ∈ S, (w n : ℂ) * e (x n * ctermLam β h F)‖ ≤ E) :
    ∑ n ∈ S.filter (fun n => ∀ i, ¬ ∀ k, dZ (ctermY β (x n) (h i) k - p k) < ε), w n ≤
      ctermQ (dimP β) m ε ^ T * ∑ n ∈ S, w n + 3 ^ T * E := by
  classical
  set Opt := Option (Fin (dimP β) → Fin (m + 1) × Fin (m + 1))
  set Gp : ι → ℝ := fun n => ∏ i, ctermG m ε p (ctermY β (x n) (h i)) with hGp
  -- the pointwise majorant
  have h1 : ∑ n ∈ S.filter (fun n => ∀ i, ¬ ∀ k, dZ (ctermY β (x n) (h i) k - p k) < ε), w n ≤
      ∑ n ∈ S, w n * Gp n := by
    rw [sum_filter]
    refine sum_le_sum fun n hn => ?_
    have hG0 : 0 ≤ Gp n := prod_nonneg fun i _ => cterm_G_nonneg m ε p _
    split_ifs with hf
    · have : 1 ≤ Gp n := one_le_prod₀ fun i _ =>
        cterm_G_ge_one_of_fail m hε.le p _ fun hk => hf i fun k => hk k
      nlinarith [hw n hn]
    · exact mul_nonneg (hw n hn) hG0
  -- the expansion of the product
  set F : (Fin T → Opt) → Fin T → Fin (dimP β) → ℤ := fun ι i => ctermGF (ι i) with hF
  set c : (Fin T → Opt) → ℂ := fun ι =>
    (∏ i, (ctermGB m ε (ι i) : ℂ)) * e (-(∑ i, dotR (F ι i) p)) with hc
  set A : (Fin T → Opt) → ℂ := fun ι =>
    ∑ n ∈ S, (w n : ℂ) * e (-(x n * ctermLam β h (F ι))) with hA
  have hexp : ∀ n, (Gp n : ℂ) = ∑ ι : Fin T → Opt, c ι * e (-(x n * ctermLam β h (F ι))) := by
    intro n
    simp only [hGp]
    push_cast
    simp_rw [cterm_G_expand]
    rw [Finset.prod_univ_sum]
    refine sum_congr rfl fun ι _ => ?_
    rw [Finset.prod_mul_distrib, ← e_sum]
    simp only [hc, mul_assoc]
    congr 1
    rw [← e_add]
    congr 1
    have key : ∀ i, dotR (ctermGF (ι i)) (ctermY β (x n) (h i) - p) =
        -(dotR (F ι i) p) + -(x n * (xiF β (F ι i) / β ^ h i)) := by
      intro i
      rw [dotR_sub, ctermY, cterm_dotR_physPoint]
      simp only [hF]
      ring
    rw [sum_congr rfl fun i _ => key i, sum_add_distrib]
    congr 1
    · exact sum_neg_distrib _
    · unfold ctermLam
      rw [Finset.mul_sum, ← sum_neg_distrib]
  have htot : ((∑ n ∈ S, w n * Gp n : ℝ) : ℂ) = ∑ ι : Fin T → Opt, c ι * A ι := by
    push_cast
    simp_rw [hexp, hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun ι _ => sum_congr rfl fun n _ => by ring
  -- the zero modes
  set Z : (Fin T → Opt) → Prop := fun ι => ∀ i, ctermGF (ι i) = 0 with hZ
  have hzero : ∀ ι, Z ι → c ι * A ι =
      ((∏ i, ctermGB m ε (ι i)) * ∑ n ∈ S, w n : ℝ) := by
    intro ι hι
    have hF0 : ∀ i, F ι i = 0 := hι
    have hlam : ctermLam β h (F ι) = 0 := by
      simp only [ctermLam, hF0]
      simp [xiF]
    simp only [hc, hA, hlam, hF0, dotR_zero_left, sum_const_zero, neg_zero, mul_zero, e_zero,
      mul_one]
    push_cast
    rfl
  have hZsum : ∑ ι ∈ univ.filter Z, ∏ i, ctermGB m ε (ι i) =
      (∑ a ∈ univ.filter (fun a : Opt => ctermGF a = 0), ctermGB m ε a) ^ T := by
    rw [sum_filter]
    have : ∀ ι : Fin T → Opt, (if Z ι then ∏ i, ctermGB m ε (ι i) else 0) =
        ∏ i, (if ctermGF (ι i) = 0 then ctermGB m ε (ι i) else 0) := by
      intro ι
      rw [Finset.prod_ite_zero]
      by_cases hz : Z ι
      · rw [if_pos hz, if_pos (fun i _ => hz i)]
      · rw [if_neg hz, if_neg (fun h' => hz fun i => h' i (mem_univ i))]
    rw [sum_congr rfl fun ι _ => this ι]
    rw [← Fintype.prod_sum (fun (_ : Fin T) a => if ctermGF a = 0 then ctermGB m ε a else 0),
      prod_const, card_univ, Fintype.card_fin, sum_filter]
  have hq0 := cterm_GB_zero_nonneg (d := dimP β) m ε
  have hq1 := cterm_GB_zero (d := dimP β) m ε
  have hZle : ∑ ι ∈ univ.filter Z, ∏ i, ctermGB m ε (ι i) ≤ ctermQ (dimP β) m ε ^ T := by
    rw [hZsum]; exact pow_le_pow_left₀ hq0 hq1 T
  -- the nonzero modes
  have hnz : ∀ ι, ¬ Z ι → ‖A ι‖ ≤ E := by
    intro ι hι
    have hne : F ι ≠ 0 := by
      intro h0; exact hι fun i => congrFun h0 i
    have hb : ∀ i k, |F ι i k| ≤ m := fun i k => cterm_GF_abs_le (ι i) k
    have hconj : A ι = (starRingEnd ℂ) (∑ n ∈ S, (w n : ℂ) * e (x n * ctermLam β h (F ι))) := by
      simp only [hA, map_sum, map_mul, Complex.conj_ofReal, cterm_e_neg_conj]
    rw [hconj, Complex.norm_conj]
    exact hE _ hb hne
  have hmass : ∑ ι : Fin T → Opt, ‖c ι‖ ≤ 3 ^ T := by
    have : ∀ ι, ‖c ι‖ = ∏ i, ‖(ctermGB m ε (ι i) : ℂ)‖ := by
      intro ι
      simp only [hc, norm_mul, norm_e, mul_one, norm_prod]
    rw [sum_congr rfl fun ι _ => this ι]
    rw [← Fintype.prod_sum (fun (_ : Fin T) a => ‖(ctermGB m ε a : ℂ)‖), prod_const, card_univ,
      Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
      (cterm_GB_mass (d := dimP β) m hε hε2) T
  -- assemble
  have hsplit : ∑ ι : Fin T → Opt, c ι * A ι =
      ((∑ ι ∈ univ.filter Z, ∏ i, ctermGB m ε (ι i)) * ∑ n ∈ S, w n : ℝ) +
        ∑ ι ∈ univ.filter (fun ι => ¬ Z ι), c ι * A ι := by
    rw [← sum_filter_add_sum_filter_not univ Z]
    congr 1
    rw [sum_mul]
    push_cast
    refine sum_congr rfl fun ι hι => ?_
    rw [hzero ι (mem_filter.1 hι).2]
    push_cast; rfl
  have hrest : ‖∑ ι ∈ univ.filter (fun ι => ¬ Z ι), c ι * A ι‖ ≤ 3 ^ T * E := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ι ∈ univ.filter (fun ι => ¬ Z ι), ‖c ι * A ι‖ ≤
        ∑ ι ∈ univ.filter (fun ι => ¬ Z ι), ‖c ι‖ * E := by
          refine sum_le_sum fun ι hι => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hnz ι (mem_filter.1 hι).2) (norm_nonneg _)
      _ ≤ ∑ ι : Fin T → Opt, ‖c ι‖ * E :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun ι _ _ => mul_nonneg (norm_nonneg _) hE0
      _ = (∑ ι : Fin T → Opt, ‖c ι‖) * E := by rw [sum_mul]
      _ ≤ 3 ^ T * E := mul_le_mul_of_nonneg_right hmass hE0
  have hW : 0 ≤ ∑ n ∈ S, w n := sum_nonneg hw
  have hre : (∑ n ∈ S, w n * Gp n) ≤
      (∑ ι ∈ univ.filter Z, ∏ i, ctermGB m ε (ι i)) * ∑ n ∈ S, w n + 3 ^ T * E := by
    have h2 := congrArg Complex.re (htot.trans hsplit)
    rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at h2
    have h3 := Complex.re_le_norm (∑ ι ∈ univ.filter (fun ι => ¬ Z ι), c ι * A ι)
    linarith
  have h4 : (∑ ι ∈ univ.filter Z, ∏ i, ctermGB m ε (ι i)) * ∑ n ∈ S, w n ≤
      ctermQ (dimP β) m ε ^ T * ∑ n ∈ S, w n := mul_le_mul_of_nonneg_right hZle hW
  linarith

end GelfondSarnak.PisotNumeration
