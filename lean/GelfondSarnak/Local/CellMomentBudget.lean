module

public import GelfondSarnak.Local.FiniteMoments
public import GelfondSarnak.Local.LowerErrorBudget

@[expose] public section

/-! # Fixed smoothing and original finite-measure roots for cell moments

The finite copy counts are bounded before the scale and every cell table.
The retained Haar saving is the input. All smoothing losses and exceptional
mass are absorbed with one fixed positive exponent, without a digit defect.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- A finite structural bound for every actual lower error constant. -/
def cellLowerErrorCap (A R d : ℕ) (C : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (A + 1), ∑ r ∈ Finset.range (R + 1), lowerErrorConstant a r d C

private theorem cellLowerErrorCap_nonneg (A R d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ cellLowerErrorCap A R d C := by
  unfold cellLowerErrorCap
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg
    (fun r _ => lowerErrorConstant_nonneg a r d hC))

private theorem lowerErrorConstant_le_cellLowerErrorCap {A R a r d : ℕ} {C : ℝ}
    (ha : a ≤ A) (hr : r ≤ R) (hC : 0 ≤ C) :
    lowerErrorConstant a r d C ≤ cellLowerErrorCap A R d C := by
  apply (Finset.single_le_sum (fun j _ => lowerErrorConstant_nonneg a j d hC)
    (Finset.mem_range.mpr (by omega : r < R + 1))).trans
  exact Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg (fun j _ => lowerErrorConstant_nonneg i j d hC))
    (Finset.mem_range.mpr (by omega : a < A + 1))

/-- Paper: lower elimination and b:thm-window-transfer. A fixed retained Haar exponent gives a
single full-measure power saving for every bounded original copy count.
The smoothing choice, constant, and gain precede the measure, event, scale,
observable, and actual counts; the original exceptional mass is included. -/
theorem exists_uniform_cell_moment_contraction (A R d : ℕ)
    (C M B zeta retainedConstant : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hzeta : 0 < zeta) (hretainedConstant : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ (Omega : Type*) [MeasurableSpace Omega]
        (measure : Measure Omega) [IsFiniteMeasure measure],
        measure.real univ ≤ M →
      ∀ (f : Omega → ℝ), Measurable f → (∀ point, 0 ≤ f point) →
        (∀ point, f point ≤ 1) →
      ∀ (event : Set Omega), MeasurableSet event →
      ∀ (Q : ℝ), 1 ≤ Q → ∀ a r : ℕ, a ≤ A → r ≤ R →
        measure.real eventᶜ ≤ B / Q →
        (∀ sigma : ℝ, Q ^ (-1 / 10 : ℝ) ≤ sigma → sigma ≤ 1 →
          (∫ point in event, f point ^ (2 ^ a) ∂measure) ≤
            (24 / sigma) ^ a * (retainedConstant * Q ^ (-zeta)) +
              lowerErrorConstant a r d C * sigma * M) →
        (∫ point, f point ∂measure) ≤ constant * Q ^ (-gain) := by
  let xi : ℝ := min (zeta / ((A : ℝ) + 1)) (1 / 10)
  have hxi : 0 < xi := lt_min (div_pos hzeta (by positivity)) (by norm_num)
  have hcap : xi ≤ 1 / 10 := min_le_right _ _
  have hbudgetMax : ((A : ℝ) + 1) * xi ≤ zeta := by
    have h := (le_div_iff₀ (by positivity : 0 < (A : ℝ) + 1)).mp
      (min_le_left (zeta / ((A : ℝ) + 1)) (1 / 10))
    simpa only [xi, mul_comm] using h
  let E := cellLowerErrorCap A R d C
  have hE : 0 ≤ E := cellLowerErrorCap_nonneg A R d hC
  let K := (24 : ℝ) ^ A * retainedConstant + E * M
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let constant := max M (K + B) + 1
  have hconstant : 0 < constant := by
    have h := le_max_right M (K + B)
    dsimp only [constant]
    linarith
  refine ⟨xi / (2 : ℝ) ^ A, constant, div_pos hxi (by positivity), hconstant, ?_⟩
  intro Omega _ measure _ hmass f hf hnonneg hone event hevent Q hQ a r ha hr hbad hmoment
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hbudget : ((a : ℝ) + 1) * xi ≤ zeta := by
    apply le_trans _ hbudgetMax
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right ha 1) hxi.le
  let sigma := Q ^ (-xi)
  have hsigma : Q ^ (-1 / 10 : ℝ) ≤ sigma :=
    Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hsigmaone : sigma ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith)
  have hm := hmoment sigma hsigma hsigmaone
  have hmain : (24 / sigma) ^ a * (retainedConstant * Q ^ (-zeta)) ≤
      ((24 : ℝ) ^ A * retainedConstant) * Q ^ (-xi) := by
    apply (noise_carry_power_budget hQ hretainedConstant a hbudget).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) ha)
        hretainedConstant) (Real.rpow_nonneg hQpos.le _)
  have herr : lowerErrorConstant a r d C * sigma * M ≤ E * M * Q ^ (-xi) := by
    calc
      _ ≤ E * sigma * M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (lowerErrorConstant_le_cellLowerErrorCap ha hr hC)
          (Real.rpow_nonneg hQpos.le _)) hM
      _ = _ := by dsimp only [sigma]; ring
  have hgood : (∫ point in event, f point ^ (2 ^ a) ∂measure) ≤ K * Q ^ (-xi) := by
    apply (hm.trans (add_le_add hmain herr)).trans_eq
    dsimp only [K]
    ring
  have hsmall : 1 / Q ≤ Q ^ (-xi) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hbad' : measure.real eventᶜ ≤ B * Q ^ (-xi) := by
    apply hbad.trans
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      mul_le_mul_of_nonneg_left hsmall hB
  have hwhole := complete_good_event_moment measure f hf hnonneg hone (2 ^ a)
    event hevent hgood hbad'
  have hroot := finite_measure_power_bound measure f hf hnonneg hone hQpos (add_nonneg hK hB)
    (pow_pos (by decide : 0 < (2 : ℕ)) a) hwhole
  have hconst : max (measure.real univ) (K + B) ≤ constant := by
    have h := max_le_max hmass (le_refl (K + B))
    dsimp only [constant]
    linarith
  have hquotient : xi / (2 : ℝ) ^ A ≤ xi / (2 : ℝ) ^ a :=
    div_le_div_of_nonneg_left hxi.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha)
  have hexponent : -xi / ((2 ^ a : ℕ) : ℝ) ≤ -(xi / (2 : ℝ) ^ A) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, neg_div] using neg_le_neg hquotient
  exact hroot.trans (mul_le_mul hconst
    (Real.rpow_le_rpow_of_exponent_le hQ hexponent)
    (Real.rpow_nonneg hQpos.le _) hconstant.le)

end GelfondSarnak.Local
