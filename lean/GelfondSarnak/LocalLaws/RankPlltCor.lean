import GelfondSarnak.LocalLaws.RankPlltMain

/-!
# The resonance replacement of `cllt:pllt` and Corollary `cllt:multinacci`

Paper, Theorem `cllt:pllt`, the sentence "The residue probability may be replaced by its finite
common-torus formula [...] within the displayed error" (`plltResonanceReplacement_of`), and
Corollary `cllt:multinacci` (`clltMultinacci_of`): the residue law `1/m + O(X^{−c_m})` is
`multinacciResidue_holds`; with `m = D = k − 1` it replaces the resonance multiplier by one; prime
attainment holds in every class, hence for all large integers.

Both end theorems take the moment comparison (cllt:pmom), `PlltMomentInputStatement`, as their
single hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter Topology GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- `L = s log_β X ≤ X^{c'}` for large `X`. -/
theorem plawL_le_rpow {β : ℝ} (hβ : 1 < β) {s : ℕ} {c' : ℝ} (hc' : 0 < c') :
    ∃ X₂ : ℝ, 2 ≤ X₂ ∧ ∀ X : ℝ, X₂ ≤ X → plawL β s X ≤ X ^ c' := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  refine ⟨max 2 (Real.exp (2 * s / (c' ^ 2 * Real.log β))), le_max_left _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  set y := Real.log X with hy
  have hy0 : 0 < y := Real.log_pos (by linarith)
  have hyb : 2 * s / (c' ^ 2 * Real.log β) ≤ y := by
    rw [hy, Real.le_log_iff_exp_le hX0]
    exact le_trans (le_max_right _ _) hX
  have hL : plawL β s X = s * y / Real.log β := by
    unfold plawL; rw [Real.logb, hy]; ring
  rw [hL, Real.rpow_def_of_pos hX0, ← hy]
  have h1 : (c' * y) ^ 2 / 2 ≤ Real.exp (y * c') := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ c' * y)
    rw [mul_comm y c']
    nlinarith [mul_pos hc' hy0]
  have h2 : s * y / Real.log β ≤ (c' * y) ^ 2 / 2 := by
    rw [div_le_div_iff₀ hlβ two_pos]
    have h3 : 2 * s ≤ y * (c' ^ 2 * Real.log β) := by
      rw [div_le_iff₀ (by positivity)] at hyb; linarith
    have h4 : 2 * s * y ≤ y * (c' ^ 2 * Real.log β) * y := mul_le_mul_of_nonneg_right h3 hy0.le
    nlinarith
  linarith

/-- Paper: Theorem `cllt:pllt`, the replacement sentence, from (cllt:pmom). -/
theorem plltResonanceReplacement_of (hM : PlltMomentInputStatement) :
    PlltResonanceReplacementStatement := by
  intro β _ hP hnon μ σsq hc z hz P hint hdeg hlead C₀ ps ρ' ⟨C', c', X₁, hc', hρ'⟩
  have hβ : 1 < β := hP.2.1
  have hσ : 0 < σsq := pllt_sigma_pos hP hc
  obtain ⟨C, X₀, hlaw⟩ := pllt_localLaw_of β hM hP hnon hc hz P hint hdeg hlead C₀ ps
  obtain ⟨X₂, hX₂2, hX₂⟩ := plawL_le_rpow hβ (s := P.natDegree) hc'
  set D : ℕ := resonanceD β with hDdef
  set L₁ : ℝ := max (Real.exp 1) (1 / (2 * Real.pi * σsq)) with hL₁
  refine ⟨|C| + D * |C'|, max (max X₀ X₁) (max X₂ (max 2 (β ^ L₁))), fun X hX b hb k => ?_⟩
  have hX0' : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX1' : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX2' : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3' : max 2 (β ^ L₁) ≤ X := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hX
  have hX2 : 2 ≤ X := le_trans hX₂2 hX2'
  have hX0 : 0 < X := by linarith
  have hLL := plawL_ge hβ hdeg L₁ hX3'
  set L := plawL β P.natDegree X with hLdef
  have hLe : Real.exp 1 ≤ L := le_trans (le_max_left _ _) hLL
  have hL1 : 1 ≤ L := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe
  have hL0 : 0 < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have hlog12 : 1 ≤ Real.log L ^ 12 := one_le_pow₀ hlog1
  have hσL : 1 ≤ 2 * Real.pi * σsq * L := by
    have h1 : 1 / (2 * Real.pi * σsq) ≤ L := le_trans (le_max_right _ _) hLL
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hG0 : 0 ≤ plawGauss μ σsq L k := by unfold plawGauss; positivity
  have hG1 : plawGauss μ σsq L k ≤ 1 := by
    unfold plawGauss
    have h1 : Real.exp (-((k : ℝ) - μ * L) ^ 2 / (2 * σsq * L)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ((k : ℝ) - μ * L) ^ 2 / (2 * σsq * L) := by positivity
      rw [neg_div]; linarith
    have h2 : 1 ≤ Real.sqrt (2 * Real.pi * σsq * L) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hσL
    rw [div_le_one (by linarith)]; linarith
  have h1 := hlaw X hX0' b hb k
  have h2 := hρ' X hX1' b hb k
  have hXc : X ^ (-c') ≤ 1 / L := by
    rw [Real.rpow_neg hX0.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le hL0 (hX₂ X hX2')
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h3 : |(D : ℝ) * plawResidue ps D z P X b k * plawGauss μ σsq L k -
      D * ρ' X b k * plawGauss μ σsq L k| ≤ D * |C'| * (Real.log L ^ 12 / L) := by
    have e : (D : ℝ) * plawResidue ps D z P X b k * plawGauss μ σsq L k -
        D * ρ' X b k * plawGauss μ σsq L k =
        D * plawGauss μ σsq L k * (plawResidue ps D z P X b k - ρ' X b k) := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hD0, abs_of_nonneg hG0, abs_sub_comm]
    have hr : |ρ' X b k - plawResidue ps D z P X b k| ≤ |C'| * (1 / L) := by
      refine h2.trans ?_
      have : C' * X ^ (-c') ≤ |C'| * X ^ (-c') :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hX0.le _)
      exact this.trans (mul_le_mul_of_nonneg_left hXc (abs_nonneg _))
    have hr' : |C'| * (1 / L) ≤ |C'| * (Real.log L ^ 12 / L) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog12 hL0.le) (abs_nonneg _)
    calc (D : ℝ) * plawGauss μ σsq L k * |ρ' X b k - plawResidue ps D z P X b k|
        ≤ D * 1 * (|C'| * (Real.log L ^ 12 / L)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG1 hD0) (hr.trans hr') (abs_nonneg _)
            (by positivity)
      _ = D * |C'| * (Real.log L ^ 12 / L) := by ring
  have h4 : C * Real.log L ^ 12 / L ≤ |C| * Real.log L ^ 12 / L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      hL0.le
  have h5 := abs_sub_le (plawProb ps X (fun n => z (intEval P n + b) = k))
    ((D : ℝ) * plawResidue ps D z P X b k * plawGauss μ σsq L k)
    (D * ρ' X b k * plawGauss μ σsq L k)
  calc |plawProb ps X (fun n => z (intEval P n + b) = k) - D * ρ' X b k * plawGauss μ σsq L k|
      ≤ |C| * Real.log L ^ 12 / L + D * |C'| * (Real.log L ^ 12 / L) := by linarith
    _ = (|C| + D * |C'|) * Real.log L ^ 12 / L := by ring

/-- Paper: Corollary `cllt:multinacci` ("Multinacci ranks, including Tribonacci"), from
(cllt:pmom). -/
theorem clltMultinacci_of (hM : PlltMomentInputStatement) : CLLTMultinacciStatement := by
  intro k hk β hβ1 hβ P hint hdeg hlead
  obtain ⟨hF, hP, hnon, c, hc, htr⟩ := mn_rankData hk hβ1 hβ
  have hz : PlltScore β (mnScore β) :=
    Or.inr ⟨fun _ => 1, fun _ _ => 0, c, fun _ _ => Nat.one_pos, hc, ⟨0, fun i _ => htr i⟩, rfl⟩
  have hres := multinacciResidue_holds k hk β hβ1 hβ P hint hdeg hlead
  have hDpos : 0 < resonanceD β := calg_resonanceD_pos hP
  obtain ⟨η, Cη, hη, hbη⟩ := hres (resonanceD β) hDpos
  refine ⟨hres, fun μ σsq hcap C₀ ps => ?_, fun b => ?_⟩
  · obtain ⟨C, X₀, hlaw⟩ := plltResonanceReplacement_of hM β hP hnon μ σsq hcap (mnScore β) hz
      P hint hdeg hlead C₀ ps (fun _ _ _ => 1 / (resonanceD β : ℝ))
      ⟨Cη, η, 2, hη, fun X hX b _ k' => by rw [abs_sub_comm]; exact hbη ps X hX b k'⟩
    refine ⟨C, X₀, fun X hX b hb k' => ?_⟩
    have h := hlaw X hX b hb k'
    have hD0 : (resonanceD β : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
    simp only [mul_one_div_cancel hD0, one_mul] at h
    exact h
  · obtain ⟨μ, σsq, hcap⟩ := pllt_capConstants_exist hP
    have hatt := ((plltStatement_of hM β hP hnon).2 μ σsq hcap).2.2 (mnScore β) hz P hint hdeg
      hlead |>.2
    set D : ℕ := resonanceD β with hDdef
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hclass : ∀ j : Fin D, ∀ᶠ k' : ℤ in atTop, k' ≡ (j : ℤ) [ZMOD (D : ℤ)] →
        ∃ p : ℕ, p.Prime ∧ mnScore β (intEval P p + b) = k' := by
      intro j
      refine hatt b j ⟨1 / (2 * D), by positivity, ?_⟩
      have ht : Tendsto (fun X : ℝ => (|Cη| + 1) * X ^ (-η)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hη).const_mul (|Cη| + 1)
      filter_upwards [ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * D))),
        eventually_ge_atTop (2 : ℝ)] with X hX1 hX2
      have h1 := hbη true X hX2 b j
      have h2 : Cη * X ^ (-η) ≤ (|Cη| + 1) * X ^ (-η) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cη]) (Real.rpow_nonneg (by linarith) _)
      have h3 : 1 / (D : ℝ) - 1 / (2 * D) = 1 / (2 * D) := by field_simp; ring
      unfold plawResidue
      have := (abs_le.1 h1).1
      linarith
    have hall := (Filter.eventually_all (ι := Fin D)).2 hclass
    filter_upwards [hall] with k' hk'
    have hmod0 : 0 ≤ k' % (D : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hDpos.ne')
    have hmodlt : k' % (D : ℤ) < D := Int.emod_lt_of_pos _ (by exact_mod_cast hDpos)
    have hlt : (k' % (D : ℤ)).toNat < D := by omega
    refine hk' ⟨(k' % (D : ℤ)).toNat, hlt⟩ ?_
    have : (((k' % (D : ℤ)).toNat : ℕ) : ℤ) = k' % (D : ℤ) := Int.toNat_of_nonneg hmod0
    simp only [Fin.val_mk, this]
    exact (Int.mod_modEq k' D).symm

end GelfondSarnak.LocalLaws
