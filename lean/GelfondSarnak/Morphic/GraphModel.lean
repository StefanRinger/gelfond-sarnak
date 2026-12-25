import GelfondSarnak.Morphic.ModelScaling
import GelfondSarnak.MorphicInputs.OAIGraph

/-!
# The divisor graph on the common model

Paper, proof of Proposition d:projected-flatness: the graph normalization of
[OAI, (10.1)–(10.6)] (`MorphicInputs/OAIGraph.lean`), and on the model
`k_d(n) = ∑_{p∈C, p∤d} 1_{p∣n}`, `w_d(n) = φ((k_d(n) − v)/√v)`,
`Γ_d(n) = 1_{d_C∣n} ∏_{p∣d, p∈Z} (1_{p∣n} − ϑ/p)`.

All three are continuous functions of the residue coordinates (`divF p` is the continuous
residue test of `1_{p∣n}`). At every sample point they coincide with the integer quantities of
OAI, and `A^{ω_C(d)} Γ_d(n) w_d(n) w_d(n + hd)` is the edge weight `g_d(n, n + hd)` of (10.5)
(`edgeWeight_modelPoint`). The integer cutoff `cutoffZ` is a permitted cutoff in the sense of
(10.4) (`isPermittedCutoff_cutoffZ`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate BoundedContinuousFunction

/-- `1_{p∣n}` on the model. -/
def divF (p : ℕ) (ω : ModelPt) : ℝ := (resFun p (divIndicator p) ω).re

theorem continuous_divF (p : ℕ) : Continuous (divF p) :=
  Complex.continuous_re.comp (continuous_resFun p _)

theorem abs_divF_le (p : ℕ) (ω : ModelPt) : |divF p ω| ≤ 2 :=
  (Complex.abs_re_le_norm _).trans (norm_resFun_le _ _ _)

theorem divF_modelPoint {p : ℕ} (hp : 1 ≤ p) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) : divF p (modelPoint N u t j n) = if p ∣ n then 1 else 0 := by
  rw [divF, resFun_div_modelPoint hp]
  split_ifs <;> simp

/-- The residue coordinates move exactly under the shift. -/
theorem divF_modelShift_iterate {p : ℕ} (hp : 1 ≤ p) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n k : ℕ) : divF p (modelShift^[k] (modelPoint N u t j n)) = if p ∣ n + k then 1 else 0 := by
  have hres : (modelShift^[k] (modelPoint N u t j n)).2.1 (p - 1) = rootQ p ^ (n + k) := by
    rw [modelShift_iterate_res, modelPoint_res hp, Nat.sub_add_cancel hp, pow_add]
  rw [divF, resFun_rootQ_pow hp (norm_divIndicator_le p) hres]
  simp only [divIndicator, ← Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> simp

theorem one_le_of_mem_coreBand {B : ℝ} {p : ℕ} (hp : p ∈ coreBand B) : 1 ≤ p :=
  ((Finset.mem_filter.mp hp).2.1).one_lt.le

theorem one_le_of_mem_centerBand {B : ℝ} {p : ℕ} (hp : p ∈ centerBand B) : 1 ≤ p :=
  ((Finset.mem_filter.mp hp).2.1).one_lt.le

/-- `k_d` on the model. -/
def coreCountF (B : ℝ) (d : ℕ) (ω : ModelPt) : ℝ :=
  ∑ p ∈ (coreBand B).filter (fun p => ¬ p ∣ d), divF p ω

/-- The cutoff `w_d = φ((k_d − v_C)/√v_C)` on the model. -/
def cutoffF (φ : ℝ → ℝ) (B : ℝ) (d : ℕ) (ω : ModelPt) : ℝ :=
  φ ((coreCountF B d ω - coreMass B) / Real.sqrt (coreMass B))

/-- The same cutoff on the integers, as in OAI (11.3). -/
def cutoffZ (φ : ℝ → ℝ) (B : ℝ) (d : ℕ) (x : ℤ) : ℝ :=
  φ (((coreCount B d x : ℝ) - coreMass B) / Real.sqrt (coreMass B))

/-- `Γ_d = 1_{d_C∣n} ∏_{p∣d, p∈Z} (1_{p∣n} − ϑ/p)` on the model. -/
def centerF (B : ℝ) (d : ℕ) (ω : ModelPt) : ℝ :=
  (∏ p ∈ d.primeFactors ∩ coreBand B, divF p ω) *
    ∏ p ∈ d.primeFactors ∩ centerBand B, (divF p ω - oaiTheta / p)

theorem continuous_coreCountF (B : ℝ) (d : ℕ) : Continuous (coreCountF B d) :=
  continuous_finset_sum _ fun p _ => continuous_divF p

theorem continuous_cutoffF {φ : ℝ → ℝ} (hφ : Continuous φ) (B : ℝ) (d : ℕ) :
    Continuous (cutoffF φ B d) :=
  hφ.comp (((continuous_coreCountF B d).sub continuous_const).div_const _)

theorem continuous_centerF (B : ℝ) (d : ℕ) : Continuous (centerF B d) :=
  (continuous_finset_prod _ fun p _ => continuous_divF p).mul
    (continuous_finset_prod _ fun p _ => (continuous_divF p).sub continuous_const)

theorem coreCountF_shift_modelPoint (B : ℝ) (d : ℕ) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n k : ℕ) :
    coreCountF B d (modelShift^[k] (modelPoint N u t j n)) = coreCount B d ((n + k : ℕ) : ℤ) := by
  unfold coreCountF coreCount
  rw [Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [divF_modelShift_iterate (one_le_of_mem_coreBand hp)]
  by_cases hd : p ∣ d
  · rw [if_neg (not_not.mpr hd), if_neg (fun h => h.2 hd)]
    simp
  · rw [if_pos hd]
    by_cases hpn : p ∣ n + k
    · rw [if_pos hpn, if_pos ⟨Int.natCast_dvd_natCast.mpr hpn, hd⟩]
      simp
    · rw [if_neg hpn, if_neg (fun h => hpn (Int.natCast_dvd_natCast.mp h.1))]
      simp

theorem cutoffF_shift_modelPoint (φ : ℝ → ℝ) (B : ℝ) (d : ℕ) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ)
    (t : ℕ → ℝ) (j n k : ℕ) :
    cutoffF φ B d (modelShift^[k] (modelPoint N u t j n)) = cutoffZ φ B d ((n + k : ℕ) : ℤ) := by
  unfold cutoffF cutoffZ
  rw [coreCountF_shift_modelPoint]

theorem cutoffF_modelPoint (φ : ℝ → ℝ) (B : ℝ) (d : ℕ) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ)
    (t : ℕ → ℝ) (j n : ℕ) :
    cutoffF φ B d (modelPoint N u t j n) = cutoffZ φ B d (n : ℤ) := by
  have := cutoffF_shift_modelPoint φ B d N u t j n 0
  simpa using this

theorem prod_divF_modelPoint (B : ℝ) (d : ℕ) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) :
    ∏ p ∈ d.primeFactors ∩ coreBand B, divF p (modelPoint N u t j n) =
      if (coreDivisor B d : ℤ) ∣ (n : ℤ) then 1 else 0 := by
  have hprime : ∀ p ∈ d.primeFactors ∩ coreBand B, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
  rw [Finset.prod_congr rfl fun p hp => divF_modelPoint (hprime p hp).one_lt.le N u t j n]
  by_cases hall : ∀ p ∈ d.primeFactors ∩ coreBand B, p ∣ n
  · have hC : coreDivisor B d ∣ n :=
      Finset.prod_primes_dvd n (fun p hp => (hprime p hp).prime) hall
    rw [Finset.prod_eq_one fun p hp => by rw [if_pos (hall p hp)],
      if_pos (Int.natCast_dvd_natCast.mpr hC)]
  · push Not at hall
    obtain ⟨p, hp, hpn⟩ := hall
    have hpC : p ∣ coreDivisor B d := Finset.dvd_prod_of_mem (fun q => q) hp
    rw [Finset.prod_eq_zero hp (by rw [if_neg hpn]),
      if_neg fun h => hpn (hpC.trans (Int.natCast_dvd_natCast.mp h))]

/-- At the samples, `A^{ω_C(d)} Γ_d(n) w_d(n) w_d(n + hd)` is the OAI edge weight
`g_d(n, n + hd)` of (10.5) with the cutoff `cutoffZ`. -/
theorem edgeWeight_modelPoint (φ : ℝ → ℝ) (B : ℝ) (d h : ℕ) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ)
    (t : ℕ → ℝ) (j n : ℕ) :
    oaiA ^ omegaCore B d * (centerF B d (modelPoint N u t j n) *
        cutoffF φ B d (modelPoint N u t j n)) *
        cutoffF φ B d (modelShift^[h * d] (modelPoint N u t j n)) =
      edgeWeight B d (cutoffZ φ B d) (n : ℤ) ((n + h * d : ℕ) : ℤ) := by
  unfold edgeWeight
  rw [cutoffF_shift_modelPoint, cutoffF_modelPoint]
  unfold centerF
  rw [prod_divF_modelPoint]
  have hZ : ∏ p ∈ d.primeFactors ∩ centerBand B, (divF p (modelPoint N u t j n) - oaiTheta / p) =
      ∏ p ∈ d.primeFactors ∩ centerBand B,
        ((if (p : ℤ) ∣ (n : ℤ) then 1 else 0) - oaiTheta / p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [divF_modelPoint (one_le_of_mem_centerBand (Finset.mem_inter.mp hp).2)]
    by_cases hpn : p ∣ n
    · rw [if_pos hpn, if_pos (Int.natCast_dvd_natCast.mpr hpn)]
    · rw [if_neg hpn, if_neg (fun h => hpn (Int.natCast_dvd_natCast.mp h))]
  rw [hZ]
  ring

/-- `cutoffZ` is a permitted cutoff (10.4) when `0 ≤ φ ≤ 1` and `φ = 0` below `−T`. -/
theorem isPermittedCutoff_cutoffZ {φ : ℝ → ℝ} (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {T : ℝ}
    (hφT : ∀ x, x < -T → φ x = 0) (B : ℝ) (d : ℕ) :
    IsPermittedCutoff B T d (cutoffZ φ B d) := by
  refine ⟨fun x => hφ01 _, fun x y hxy => ?_, fun x hx => ?_⟩
  · have hc : coreCount B d x = coreCount B d y := by
      unfold coreCount
      congr 1
      refine Finset.filter_congr fun p hp => ?_
      have h := hxy p hp
      have : (p : ℤ) ∣ x ↔ (p : ℤ) ∣ y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, h]
      rw [this]
    unfold cutoffZ
    rw [hc]
  · unfold cutoffZ
    apply hφT
    have hv : 0 ≤ coreMass B := Finset.sum_nonneg fun p _ => by positivity
    rcases (Real.sqrt_nonneg (coreMass B)).lt_or_eq with hs | hs
    · rw [div_lt_iff₀ hs]
      linarith
    · exfalso
      have h0 : coreMass B = 0 := by
        have := Real.sqrt_eq_zero'.mp hs.symm
        linarith
      rw [← hs, h0] at hx
      simp at hx
      exact absurd hx (not_lt.mpr (Nat.cast_nonneg _))

end

end GelfondSarnak.Morphic
