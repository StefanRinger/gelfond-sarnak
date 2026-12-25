import GelfondSarnak.LocalLaws.BergmanCmpSample
import GelfondSarnak.LocalLaws.BergmanCmpChain
import GelfondSarnak.LocalLaws.BlockStatements

/-!
# The sample against the digit law of the chain, for product test functions

Paper, `pisot-laws.tex`, proof of Lemma `cllt:bgcompare`: the windows of half-width `R`
around the central pairs `i_l = i_top − 2 t_l` are read through the lifted Fibonacci cells
(`bgcCell`); the sample means of products of such readouts go to the Haar measure
(`bgcs_sample`, with the nonzero modes bounded by the hypothesis `hmode`, which is
Lemma `cllt:blockmodeslemma` for `D₀ = 5`), the Haar measure is the cell sum of
`bgch_integral`, and the cell areas are the stationary binary chain up to `φ^{−2(lo−1)}`
(`bgcb_haar_chain`). Negative values `P(n) < 0` (finitely many) are counted separately.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration UnitAddTorus
open scoped goldenRatio

/-- The number of sample points with a negative value `P(n) < 0`. -/
def bgcNeg (P : Polynomial ℚ) (primes : Bool) (X : ℝ) : ℕ :=
  ((bgSample primes X).filter fun n => intEval P n < 0).card

/-- Paper: `cllt:bgcompare`, proof: for a product of `j` bounded functions `ψ_l` of the window
of half-width `R` (digits `i_l + R, …, i_l − R + 1`) and the sheet above it, at the central pairs
`i_l = i_top − 2 t_l` (`t_l < m`), the sample mean differs from the mean under the law
`Pr_bin/5` of `2N = 2(m + R − 1)` digits and a uniform sheet by
`j C₀ (B₁ φ^{2R} K^{−1/8} + K² η) + (2K + 1)^{2j} η + φ^{−2(lo−1)} + 2 #\{P(n) < 0\}/B_X`,
provided the nonzero modes `(a + bφ)/5`, `1 ≤ |b| ≤ j K φ^{h₀+1}`, have sample means at most
`η` (`hmode`). -/
theorem bgcm_master : ∃ C₀ B₁ : ℝ, 0 ≤ C₀ ∧ 1 ≤ B₁ ∧
    ∀ (P : Polynomial ℚ) (primes : Bool) (X : ℝ) {j : ℕ} (R m itop K : ℕ) (η : ℝ)
      (t : Fin j → ℕ) (tf : Fin j → List Bool → ZMod 5 → ℝ),
      Even R → 2 ≤ R → 1 ≤ m → 2 * m + R ≤ itop + 1 → (∀ l, t l < m) →
      (∀ l w σ, |tf l w σ| ≤ 1) → (bgSample primes X).Nonempty → 2 ≤ K → 0 ≤ η →
      2 * j * K * φ ^ (-((itop + R + 1 - 2 * (m - 1) : ℕ) : ℤ)) < 1 →
      (∀ a b : ℤ, 1 ≤ |b| → (|b| : ℝ) ≤ j * K * φ ^ (itop + R + 2) →
        ‖blockMean primes X (fun n => eR ((a + b * φ) / 5 * (intEval P n : ℝ)))‖ ≤ η) →
      |(∑ n ∈ bgSample primes X, ∏ l, tf l (bgcZWin (intEval P n).toNat (itop - 2 * t l + R) R)
            (bgcSheetAt (intEval P n).toNat (itop - 2 * t l + R + 1))) / bgSampleSize primes X -
          ∑ ws ∈ bgcLen (2 * (R / 2 + m + (R / 2 - 1))), ∑ σ : ZMod 5,
            bgcPB ws / 5 * ∏ l, tf l ((ws.drop (2 * t l)).take (2 * R))
              (bgSheetRec σ (ws.take (2 * t l)))| ≤
        j * C₀ * (B₁ * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) +
          (2 * (K : ℝ) + 1) ^ (2 * j) * η + (φ ^ 2)⁻¹ ^ (itop + 2 - 2 * m - R) +
          2 * bgcNeg P primes X / bgSampleSize primes X := by
  obtain ⟨C₀, hC₀, hsample⟩ := bgcs_sample
  obtain ⟨B₀, hB₀, hthick⟩ := bgcCell_thick
  refine ⟨C₀, max B₀ 1, hC₀, le_max_right _ _, ?_⟩
  intro P primes X j R m itop K η t tf hR hR2 hm hitop ht htf hS hK hη hsmall hmode
  set S := bgSample primes X with hSdef
  set v : ℕ → ℕ := fun n => (intEval P n).toNat with hv
  set h0 := itop + R + 1 with hh0
  set N := R / 2 + m + (R / 2 - 1) with hN
  obtain ⟨r, hr⟩ := hR
  have h2N : 2 * N = 2 * m + 2 * R - 2 := by omega
  set lo := h0 - 2 * N with hlo_def
  have hlo : 2 ≤ lo := by omega
  have hlolt : lo < h0 := by omega
  have hh0lo : h0 - lo = 2 * N := by omega
  set hp : Fin j → ℕ := fun l => h0 - 2 * t l with hhp
  set lp : Fin j → ℕ := fun l => h0 - 2 * t l - 2 * R with hlp
  set d : Fin j → ℕ := fun l => 2 * t l with hd_def
  have hlp2 : ∀ l, 2 ≤ lp l := fun l => by have := ht l; simp only [hlp]; omega
  have hlplt : ∀ l, lp l < hp l := fun l => by have := ht l; simp only [hlp, hhp]; omega
  have hplp : ∀ l, hp l - lp l = 2 * R := fun l => by have := ht l; simp only [hlp, hhp]; omega
  have hlolp : ∀ l, lo ≤ lp l := fun l => by have := ht l; simp only [hlp]; omega
  have hhph0 : ∀ l, hp l ≤ h0 := fun l => by simp only [hhp]; omega
  have hdh : ∀ l, h0 - hp l = d l := fun l => by have := ht l; simp only [hhp, hd_def]; omega
  have hdle : ∀ l, d l ≤ h0 := fun l => by have := ht l; simp only [hd_def]; omega
  set g : Fin j → (ℕ → ℕ) → ZMod 5 → ℂ := fun l W σ => (tf l (bgcBits W (lp l) (hp l)) σ : ℂ)
    with hg
  have hg1 : ∀ l W σ, ‖g l W σ‖ ≤ 1 := fun l W σ => by
    simp only [hg, Complex.norm_real, Real.norm_eq_abs]; exact htf l _ _
  set F : Fin j → UnitAddTorus (Fin 2) → ℂ := fun l => bgcCell (lp l) (hp l) (g l) with hF
  set pts : ℕ → UnitAddTorus (Fin 2) := fun n => bgcProj fun i => fibP h0 (intEval P n : ℝ) i / 5
    with hpts
  set Ψ : List Bool → ZMod 5 → ℂ := fun ws σ => ((∏ l, tf l ((ws.drop (2 * t l)).take (2 * R))
    (bgSheetRec σ (ws.take (2 * t l))) : ℝ) : ℂ) with hΨ
  have hΨ1 : ∀ ws σ, ‖Ψ ws σ‖ ≤ 1 := fun ws σ => by
    simp only [hΨ, Complex.norm_real, Real.norm_eq_abs]
    exact bgcc_prod_abs_le _ fun l => htf l _ _
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  -- the sample product as complex numbers
  set Atf : ℕ → ℂ := fun n => ((∏ l, tf l (bgcZWin (v n) (itop - 2 * t l + R) R)
    (bgcSheetAt (v n) (itop - 2 * t l + R + 1)) : ℝ) : ℂ) with hAtf
  -- Step A: the cell readouts at the sample points
  have hA : ∀ n, 0 ≤ intEval P n → Atf n = ∏ l, F l (bgcAT^[d l] (pts n)) := by
    intro n hn
    have hcast : (intEval P n : ℝ) = ((v n : ℕ) : ℝ) := by
      simp only [hv]
      have := Int.toNat_of_nonneg hn
      exact_mod_cast this.symm
    simp only [hAtf]
    push_cast
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [hpts, hF]
    rw [bgcl_AT_fibP (hdle l), hcast, ← hdh l, Nat.sub_sub_self (hhph0 l),
      bgcCell_read (hlp2 l) (hlplt l)]
    simp only [hg]
    rw [bgcl_bits_fibWord (hplp l) (hlplt l)]
    have e1 : hp l - 1 = itop - 2 * t l + R := by have := ht l; simp only [hhp]; omega
    have e2 : hp l = itop - 2 * t l + R + 1 := by have := ht l; simp only [hhp]; omega
    rw [e1, e2]
  -- Step B: negative values
  have hB : ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, Atf n -
      (S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, F l (bgcAT^[d l] (pts n))‖ ≤
      2 * bgcNeg P primes X / S.card := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hcard.le
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => intEval P n < 0)]
    have h2 : ∑ n ∈ S.filter (fun n => ¬ intEval P n < 0),
        (Atf n - ∏ l, F l (bgcAT^[d l] (pts n))) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_filter, not_lt] at hn
      rw [hA n hn.2, sub_self]
    rw [h2, add_zero]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ S.filter (fun n => intEval P n < 0), ‖Atf n - ∏ l, F l (bgcAT^[d l] (pts n))‖ ≤
        ∑ _n ∈ S.filter (fun n => intEval P n < 0), (2 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => (norm_sub_le _ _).trans ?_
          have a1 : ‖Atf n‖ ≤ 1 := by
            simp only [hAtf, Complex.norm_real, Real.norm_eq_abs]
            exact bgcc_prod_abs_le _ fun l => htf l _ _
          have a2 : ‖∏ l, F l (bgcAT^[d l] (pts n))‖ ≤ 1 :=
            bgcs_norm_prod_le _ fun l => bgcCell_norm_le (hg1 l) _
          linarith
      _ = 2 * bgcNeg P primes X := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  -- Step C: the sample lemma
  have hBB : 1 ≤ max B₀ 1 * φ ^ (2 * R) :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (one_le_pow₀ Real.one_lt_goldenRatio.le)
  have hC : ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, F l (bgcAT^[d l] (pts n)) -
      ∫ x, ∏ l, F l (bgcAT^[d l] x)‖ ≤
      j * C₀ * (max B₀ 1 * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) +
        (2 * (K : ℝ) + 1) ^ (2 * j) * η := by
    refine hsample F d (max B₀ 1 * φ ^ (2 * R)) K η S pts
      (fun l => bgcCell_meas (hlp2 l) (hlplt l) _) (fun l x => bgcCell_norm_le (hg1 l) x) hBB
      (fun l δ hδ hδ8 => ?_) hS hK hη (fun k hk hκ => ?_)
    · refine (hthick (lp l) (hp l) (hlp2 l) (hlplt l) (g l) δ hδ hδ8).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [hplp l]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) hδ.le
    · have hkR : ∀ l i, |(k l i : ℝ)| ≤ (K : ℝ) := fun l i => by
        have := hk l i; exact_mod_cast this
      have hmin' : ∀ l, itop + R + 1 - 2 * (m - 1) ≤ h0 - d l := fun l => by
        have := ht l; simp only [hd_def]; omega
      have hb := bgcl_b_ne d hdle hmin' k hkR hsmall hκ
      have hbabs := bgcl_b_abs (h0 := h0) d k hkR
      have hmean := hmode (∑ l, bgcFa (h0 - d l) (k l)) (∑ l, bgcFb (h0 - d l) (k l))
        (Int.one_le_abs hb) (by rw [show itop + R + 2 = h0 + 1 by omega]; exact hbabs)
      have e : (S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, mFourier (k l) (bgcAT^[d l] (pts n)) =
          blockMean primes X (fun n => eR (((∑ l, bgcFa (h0 - d l) (k l) : ℤ) +
            (∑ l, bgcFb (h0 - d l) (k l) : ℤ) * φ) / 5 * (intEval P n : ℝ))) := by
        unfold blockMean
        have hsamp : blockSample primes X = S := rfl
        rw [hsamp]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hpts]
        rw [bgcl_phase d hdle k]
        push_cast; rfl
      rw [e]; exact hmean
  -- Step D, E: the Haar integral as a cell sum
  have hD : ∫ x, ∏ l, F l (bgcAT^[d l] x) =
      ∑ W ∈ bgcWords lo h0, ∑ σ : ZMod 5, ((bgcArea W lo h0 / 5 : ℝ) : ℂ) * Ψ (bgcBits W lo h0) σ := by
    have := bgch_integral hlo hlolt lp hp g hlolp hlplt hhph0
    simp only [hdh] at this
    rw [this]
    refine Finset.sum_congr rfl fun W hW => Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    have hleg := (mem_bgcWords hlo hlolt).mp hW
    simp only [bgcPhi, hg, hΨ]
    push_cast
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [bgcl_bits_restr (hlolp l) (hlplt l).le (hhph0 l), hdh l, hplp l,
      bgcl_sheetDown (a := lo) hleg.1 σ (by rw [hh0lo]; have := ht l; simp only [hd_def]; omega)]
  -- Step F: Haar cells against the chain
  have hF' := bgcb_haar_chain hlo hlolt Ψ hΨ1
  rw [hh0lo] at hF'
  -- combination
  have hreal : (((∑ n ∈ S, ∏ l, tf l (bgcZWin (intEval P n).toNat (itop - 2 * t l + R) R)
          (bgcSheetAt (intEval P n).toNat (itop - 2 * t l + R + 1))) / bgSampleSize primes X -
        ∑ ws ∈ bgcLen (2 * N), ∑ σ : ZMod 5, bgcPB ws / 5 * ∏ l, tf l
          ((ws.drop (2 * t l)).take (2 * R)) (bgSheetRec σ (ws.take (2 * t l))) : ℝ) : ℂ) =
      (S.card : ℂ)⁻¹ * ∑ n ∈ S, Atf n -
        ∑ ws ∈ bgcLen (2 * N), ∑ σ : ZMod 5, ((bgcPB ws / 5 : ℝ) : ℂ) * Ψ ws σ := by
    simp only [hAtf, hΨ, hv, bgSampleSize]
    push_cast
    rw [div_eq_inv_mul]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal]
  have hlo1 : lo - 1 = itop + 2 - 2 * m - R := by omega
  rw [hlo1] at hF'
  have hSS : bgSampleSize primes X = S.card := rfl
  rw [hSS]
  calc _ ≤ ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, Atf n -
          (S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, F l (bgcAT^[d l] (pts n))‖ +
        ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, F l (bgcAT^[d l] (pts n)) -
          ∫ x, ∏ l, F l (bgcAT^[d l] x)‖ +
        ‖(∫ x, ∏ l, F l (bgcAT^[d l] x)) -
          ∑ ws ∈ bgcLen (2 * N), ∑ σ : ZMod 5, ((bgcPB ws / 5 : ℝ) : ℂ) * Ψ ws σ‖ := by
        refine (norm_sub_le_norm_sub_add_norm_sub _
          ((S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, F l (bgcAT^[d l] (pts n))) _).trans ?_
        rw [add_assoc]
        exact add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ 2 * bgcNeg P primes X / S.card +
        (j * C₀ * (max B₀ 1 * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) +
          (2 * (K : ℝ) + 1) ^ (2 * j) * η) + (φ ^ 2)⁻¹ ^ (itop + 2 - 2 * m - R) := by
        rw [hD] at hC ⊢
        exact add_le_add (add_le_add hB hC) hF'
    _ = _ := by ring

end GelfondSarnak.LocalLaws
