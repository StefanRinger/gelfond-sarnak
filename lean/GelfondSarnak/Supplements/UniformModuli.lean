import GelfondSarnak.Supplements.Statements
import GelfondSarnak.Targets.AllModuli
import GelfondSarnak.Power.PowerGlobalConclusion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Paper: `b:cons-uniform-moduli`

The modulus-uniform error of the all-moduli formula. The single-base global configuration
`Targets.allModuliGlobalData` does not depend on the output modulus, so one application of the
proved digital estimate `b:digital-estimate` (`PowerTransfer.allInputs_globalDigitalEstimate`, i.e. `MainTheorems.digitalEstimateTheorem`)
gives constants that are uniform in the modulus. Every active Fourier mode has defect at least
`gcd(m, q-1)/m`, and the finite Fourier projection `Targets.allModuliCount_error_of_modes` turns
the mode bound into the count error.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Filter

namespace GelfondSarnak.Supplements

open Targets

/-- The all-moduli data with an arbitrary output modulus `m`. -/
def restModuliData (input : AdmissibleInput) (q : ℕ) (hq : 2 ≤ q) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (position : Fin ℓ → ℕ) (hposition : Function.Injective position) (m : ℕ) (hm : 2 ≤ m) :
    AllModuliData where
  input := input
  base := q
  base_ge_two := hq
  modulus := m
  modulus_ge_two := hm
  positionCount := ℓ
  positionCount_pos := hℓ
  position := position
  position_injective := hposition

/-- The digit count of `Statements` is the all-moduli digit count. -/
theorem positionDigitCount_eq (input : AdmissibleInput) (q : ℕ) (hq : 2 ≤ q) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) (position : Fin ℓ → ℕ) (hposition : Function.Injective position) (m : ℕ)
    (hm : 2 ≤ m) (word : Fin ℓ → ZMod m) (N : ℕ) (primeStarts : Bool) :
    positionDigitCount input q m ℓ position word N primeStarts =
      allModuliDigitCount (restModuliData input q hq ℓ hℓ position hposition m hm) word N
        primeStarts := by
  classical
  unfold positionDigitCount allModuliDigitCount
  congr 1
  ext n
  simp only [Finset.mem_filter, allModuliNonnegative, allModuliSample, restModuliData,
    funext_iff]

/-- The input count of `Statements` is the all-moduli input count. -/
theorem positionInputCount_eq (input : AdmissibleInput) (q : ℕ) (hq : 2 ≤ q) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) (position : Fin ℓ → ℕ) (hposition : Function.Injective position) (m : ℕ)
    (hm : 2 ≤ m) (word : Fin ℓ → ZMod m) (N : ℕ) (primeStarts : Bool) :
    positionInputCount input q m ℓ position word N primeStarts =
      allModuliInputCount (restModuliData input q hq ℓ hℓ position hposition m hm) word N
        primeStarts := by
  classical
  unfold positionInputCount allModuliInputCount
  congr 1
  ext n
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

/-- A nonzero residue modulo `m` of a multiple of `d ∣ m` is at distance at least `d/m` from the
integers, after division by `m`. -/
theorem div_le_circleNorm_of_dvd {k : ℤ} {m d : ℕ} (hm : 0 < m) (hdm : d ∣ m)
    (hdk : (d : ℤ) ∣ k) (hmk : ¬ (m : ℤ) ∣ k) :
    (d : ℝ) / (m : ℝ) ≤ circleNorm ((k : ℝ) / (m : ℝ)) := by
  rw [circleNorm_eq_abs_sub_round]
  set n : ℤ := round ((k : ℝ) / (m : ℝ))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrewrite : (k : ℝ) / m - n = ((k - n * m : ℤ) : ℝ) / m := by
    push_cast
    field_simp
  rw [hrewrite, abs_div, abs_of_pos hmR]
  apply div_le_div_of_nonneg_right _ hmR.le
  have hne : k - n * m ≠ 0 := by
    intro h
    apply hmk
    exact ⟨n, by linarith⟩
  have hdvd : (d : ℤ) ∣ k - n * m :=
    dvd_sub hdk (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdm) _)
  have hle : (d : ℤ) ≤ |k - n * m| := by
    rw [← Int.natCast_natAbs]
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
    simpa using (by exact_mod_cast this : ((d : ℕ) : ℤ) ≤ ((k - n * m).natAbs : ℤ))
  have : ((d : ℤ) : ℝ) ≤ ((|k - n * m| : ℤ) : ℝ) := by exact_mod_cast hle
  simpa [Int.cast_abs] using this

/-- Every active mode of the all-moduli expansion has defect at least `gcd(m, q-1)/m`. -/
theorem allModuliGlobalDefect_ge_gcd_div (data : AllModuliData) (frequency : AllModuliWord data)
    (active : ¬ InactiveTuple data.modulus (data.base - 1) frequency) :
    ((data.modulus.gcd (data.base - 1) : ℕ) : ℝ) / (data.modulus : ℝ) ≤
      globalDefect (allModuliGlobalData data) (allModuliGlobalFrequency data frequency) := by
  classical
  obtain ⟨t, ht⟩ := not_forall.mp active
  have hm : 0 < data.modulus := by have := data.modulus_ge_two; omega
  have hq := data.base_ge_two
  set k : ℕ := (data.base - 1) * (frequency t).val with hk
  have hcomponent : circleNorm (((data.base : ℝ) - 1) *
      (((frequency t).val : ℝ) / (data.modulus : ℝ))) =
      circleNorm (((k : ℤ) : ℝ) / (data.modulus : ℝ)) := by
    congr 1
    rw [hk]
    push_cast [Nat.cast_sub (by omega : 1 ≤ data.base)]
    ring
  have hlower : ((data.modulus.gcd (data.base - 1) : ℕ) : ℝ) / (data.modulus : ℝ) ≤
      circleNorm (((k : ℤ) : ℝ) / (data.modulus : ℝ)) := by
    apply div_le_circleNorm_of_dvd hm (Nat.gcd_dvd_left _ _)
    · exact Int.natCast_dvd_natCast.mpr
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    · intro hdiv
      apply ht
      have hdiv' : data.modulus ∣ k := Int.natCast_dvd_natCast.mp hdiv
      have hzero : ((k : ℕ) : ZMod data.modulus) = 0 :=
        (ZMod.natCast_eq_zero_iff k data.modulus).mpr hdiv'
      rw [hk, Nat.cast_mul, ZMod.natCast_zmod_val] at hzero
      exact hzero
  calc _ ≤ circleNorm (((k : ℤ) : ℝ) / (data.modulus : ℝ)) := hlower
    _ = circleNorm (((data.base : ℝ) - 1) *
        (((frequency t).val : ℝ) / (data.modulus : ℝ))) := hcomponent.symm
    _ ≤ _ := globalDefect_ge_component (allModuliGlobalData data)
        (allModuliGlobalFrequency data frequency) (0 : Fin 1) t

/-- A filtered subset of `[1, N]` has at most `N` elements. -/
theorem card_filter_Icc_le (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (((Finset.Icc 1 N).filter p).card : ℝ) ≤ N := by
  have h := Finset.card_filter_le (Finset.Icc 1 N) p
  rw [Nat.card_Icc] at h
  exact_mod_cast (by omega : ((Finset.Icc 1 N).filter p).card ≤ N)

/-- Paper: `b:cons-uniform-moduli`. -/
theorem uniformModuliErrorStatement_holds : UniformModuliErrorStatement := by
  classical
  intro input q hq ℓ hℓ position hposition
  set data₂ := restModuliData input q hq ℓ hℓ position hposition 2 le_rfl
  obtain ⟨epsilon, c, C₀, C₁, N₀, hepsilon, hc, hC₀, hC₁, hN₀, hglobal⟩ :=
    PowerTransfer.allInputs_globalDigitalEstimate (allModuliGlobalData data₂) input
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (allModuliPositions_eventually_admissible data₂ epsilon hepsilon)
  set N₂ : ℕ := max (max N₀ N₁) 2 with hN₂
  set C : ℝ := max C₀ ((N₂ : ℝ) ^ c) with hCdef
  have hCpos : 0 < C := lt_max_of_lt_left hC₀
  refine ⟨c, C, C₁, hc, hCpos, hC₁, ?_⟩
  intro N hN m hm word
  set data := restModuliData input q hq ℓ hℓ position hposition m hm with hdata
  set D : ℝ := ((m.gcd (q - 1) : ℕ) : ℝ) / (m : ℝ) with hD
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlog2N : 1 ≤ Real.log (2 * (N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg _) hmR.le
  have hD1 : D ≤ 1 := by
    rw [hD, div_le_one hmR]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hexp0 : 0 < Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) := Real.exp_pos _
  have hlossR : 1 ≤ Real.log (2 * (N : ℝ)) ^ C₁ := Real.one_le_rpow hlog2N hC₁
  rw [positionDigitCount_eq input q hq ℓ hℓ position hposition m hm,
    positionDigitCount_eq input q hq ℓ hℓ position hposition m hm,
    positionInputCount_eq input q hq ℓ hℓ position hposition m hm,
    positionInputCount_eq input q hq ℓ hℓ position hposition m hm]
  -- The error for one sampling weight, in terms of the global log loss.
  have hgeneric : ∀ primeStarts : Bool, N₂ ≤ N →
      |(allModuliDigitCount data word N primeStarts : ℝ) -
        ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
          (allModuliInputCount data word N primeStarts : ℝ)| ≤
        C₀ * (N : ℝ) * globalLogLoss (mainSamplingWeight primeStarts) C₁ N *
          Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) := by
    intro primeStarts hNlarge
    have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hNlarge)
    have hNN₁ : N₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hNlarge)
    have hloss0 : 0 ≤ globalLogLoss (mainSamplingWeight primeStarts) C₁ N := by
      unfold globalLogLoss
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_nonneg (by linarith) _
    apply allModuliCount_error_of_modes data N primeStarts word _ (by positivity)
    intro frequency hfrequency
    have hest : GlobalEstimate (allModuliGlobalData data) data.input.eval epsilon c C₀ C₁ N :=
      hglobal N hNN₀
    have hadm : GlobalPosition.admissible (allModuliGlobalData data)
        (allModuliPositions data) N epsilon := hN₁ N hNN₁
    have h := hest (allModuliPositions data) hadm (allModuliGlobalFrequency data frequency) 0
      (by simp) (fullProgressionCut N) (mainSamplingWeight primeStarts)
    have hgap := allModuliGlobalDefect_ge_gcd_div data frequency hfrequency
    have hsq : D ^ 2 ≤ globalDefect (allModuliGlobalData data)
        (allModuliGlobalFrequency data frequency) ^ 2 :=
      pow_le_pow_left₀ hD0 hgap 2
    have hexp : Real.exp (-c * globalDefect (allModuliGlobalData data)
        (allModuliGlobalFrequency data frequency) ^ 2 * Real.log (N : ℝ)) ≤
        Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hsq hlogN
      nlinarith
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  -- The trivial bound for small `N`.
  have htrivial : ∀ primeStarts : Bool,
      |(allModuliDigitCount data word N primeStarts : ℝ) -
        ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
          (allModuliInputCount data word N primeStarts : ℝ)| ≤ N := by
    intro primeStarts
    have h1 : (allModuliDigitCount data word N primeStarts : ℝ) ≤ N := by
      unfold allModuliDigitCount; exact @card_filter_Icc_le N _ (_)
    have h2 : (allModuliInputCount data word N primeStarts : ℝ) ≤ N := by
      unfold allModuliInputCount; exact @card_filter_Icc_le N _ (_)
    have hfac0 : 0 ≤ ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    have hfac1 : ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount ≤ 1 := by
      apply pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact hD1
    have h3 : 0 ≤ ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
        (allModuliInputCount data word N primeStarts : ℝ) :=
      mul_nonneg hfac0 (Nat.cast_nonneg _)
    have h4 : ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
        (allModuliInputCount data word N primeStarts : ℝ) ≤ N :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hfac1).trans h2
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ allModuliDigitCount data word N
      primeStarts)]
  -- For small `N`, `C exp(-c D² log N) ≥ 1`.
  have hsmall : N < N₂ → 1 ≤ C * Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) := by
    intro hNsmall
    have hN2R : (N : ℝ) ≤ N₂ := by exact_mod_cast hNsmall.le
    have hNpos : (0 : ℝ) < N := by linarith
    have hDsq : D ^ 2 ≤ 1 := pow_le_one₀ hD0 hD1
    have hstep1 : Real.exp (-c * Real.log (N : ℝ)) ≤ Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hDsq hlogN
      nlinarith
    have hstep2 : Real.exp (-c * Real.log (N : ℝ)) = ((N : ℝ) ^ c)⁻¹ := by
      rw [Real.rpow_def_of_pos hNpos, ← Real.exp_neg]
      ring_nf
    have hstep3 : ((N₂ : ℝ) ^ c) * ((N : ℝ) ^ c)⁻¹ ≥ 1 := by
      rw [ge_iff_le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hNpos _)]
      exact Real.rpow_le_rpow hNpos.le hN2R hc.le
    calc (1 : ℝ) ≤ ((N₂ : ℝ) ^ c) * ((N : ℝ) ^ c)⁻¹ := hstep3
      _ ≤ C * Real.exp (-c * Real.log (N : ℝ)) := by
          rw [hstep2]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by positivity))
      _ ≤ C * Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep1 hCpos.le
  have hgcd : (allModuliGcd data : ℝ) / (data.modulus : ℝ) = D := rfl
  have hcount : data.positionCount = ℓ := rfl
  rw [hgcd, hcount] at hgeneric htrivial
  have hNpos : (0 : ℝ) ≤ N := by linarith
  constructor
  · by_cases hNlarge : N₂ ≤ N
    · have h := hgeneric false hNlarge
      simp only [mainSamplingWeight, globalLogLoss, Bool.false_eq_true, ite_false, ite_true,
        mul_one] at h
      refine h.trans ?_
      have : C₀ ≤ C := le_max_left _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hNpos) hexp0.le
    · push Not at hNlarge
      refine (htrivial false).trans ?_
      have := hsmall hNlarge
      nlinarith
  · by_cases hNlarge : N₂ ≤ N
    · have h := hgeneric true hNlarge
      simp only [mainSamplingWeight, globalLogLoss, ite_true, reduceCtorEq, ite_false] at h
      refine h.trans ?_
      have : C₀ ≤ C := le_max_left _ _
      have hl0 : 0 ≤ Real.log (2 * (N : ℝ)) ^ C₁ := by linarith
      calc C₀ * (N : ℝ) * Real.rpow (Real.log (2 * (N : ℝ))) C₁ *
            Real.exp (-c * (D ^ 2 * Real.log (N : ℝ)))
          = C₀ * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ C₁ *
            Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) := rfl
        _ ≤ C * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ C₁ *
            Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) := by gcongr
    · push Not at hNlarge
      refine (htrivial true).trans ?_
      have := hsmall hNlarge
      have hprod : 1 ≤ C * Real.exp (-c * (D ^ 2 * Real.log (N : ℝ))) *
          Real.log (2 * (N : ℝ)) ^ C₁ := by nlinarith
      nlinarith

end GelfondSarnak.Supplements
