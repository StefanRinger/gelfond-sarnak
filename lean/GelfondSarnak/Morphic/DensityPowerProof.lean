import GelfondSarnak.Morphic.MultiplesMarginal
import GelfondSarnak.Morphic.SpectralTransportProof
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Proof of `d:density-power` from `d:rational-primes` (Appendix E)

"Truncate its invariant density. The finite Fourier transform of its first `Dh` translates
splits each truncation into eigenvectors of orders dividing `Dh`. Such orders divide `D`.
Thus the density is already `T^D`-invariant."
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-- Paper: d:rational-primes (second sentence of Lemma "Interior occurrences and rational
primes"), on the tagged system with finitely many tags: for each ergodic invariant
probability only finitely many primes divide the orders of its root-of-unity eigenvalues.
Proved from the statement on `X_w` (`RationalPrimesX`) in `RationalPrimesTagged.lean`. -/
def RationalPrimes : Prop :=
  ∀ (P : MorphicPresentation) (ν : Measure P.SysPoint) [IsProbabilityMeasure ν],
    Ergodic (P.sysStep 1) ν → (∃ T : Set ℂ, T.Finite ∧ ν {p | p.2 ∉ T} = 0) →
    ∃ E : Finset ℕ, ∀ (f : P.SysPoint → ℂ) (ζ : ℂ), MemLp f 2 ν → (∃ q : ℕ, 1 ≤ q ∧ ζ ^ q = 1) →
      (∀ᵐ z ∂ν, f (P.sysStep 1 z) = ζ * f z) → ¬ (f =ᵐ[ν] 0) →
        ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → p ∈ E

variable {Z : Type*} [MeasurableSpace Z]

/-! ### Invariance of a density -/

/-- An `S`-invariant `μ ≪ ν` has an `S`-invariant density. -/
theorem rnDeriv_comp_ae_eq {S : Z → Z} {ν μ : Measure Z} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hSν : MeasurePreserving S ν ν) (hSμ : MeasurePreserving S μ μ)
    (hμν : μ ≪ ν) : ∀ᵐ z ∂ν, μ.rnDeriv ν (S z) = μ.rnDeriv ν z := by
  have hall : ∀ᵐ z ∂ν, ∀ q : ℚ, 0 < q →
      (ENNReal.ofReal q ≤ μ.rnDeriv ν (S z) ↔ ENNReal.ofReal q ≤ μ.rnDeriv ν z) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q
    · have hq0 : ENNReal.ofReal q ≠ 0 := by
        have : (0 : ℝ) < q := by exact_mod_cast hq
        simpa [ENNReal.ofReal_eq_zero] using this
      have hqt : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
      filter_upwards [preimage_levelSet_ae_eq hSν hSμ hμν hq0 hqt] with z hz
      intro _
      exact Iff.of_eq hz
    · exact Eventually.of_forall fun z h => absurd h hq
  filter_upwards [hall] with z hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hq0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    have hqpos : 0 < q := by
      by_contra hle
      have : q = 0 := le_antisymm (not_lt.mp hle) hq0
      rw [this] at h1
      simp at h1
    have := (hz q hqpos).mpr h2.le
    exact absurd h1 (not_lt.mpr this)
  · obtain ⟨q, hq0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    have hqpos : 0 < q := by
      by_contra hle
      have : q = 0 := le_antisymm (not_lt.mp hle) hq0
      rw [this] at h1
      simp at h1
    have := (hz q hqpos).mp h2.le
    exact absurd h1 (not_lt.mpr this)

/-! ### The finite Fourier transform of the translates -/

theorem iterate_eigen_ae {T : Z → Z} {ν : Measure Z} (hT : MeasurePreserving T ν ν)
    {f : Z → ℂ} {ζ : ℂ} (hf : ∀ᵐ z ∂ν, f (T z) = ζ * f z) (j : ℕ) :
    ∀ᵐ z ∂ν, f (T^[j] z) = ζ ^ j * f z := by
  induction j with
  | zero => exact Eventually.of_forall fun z => by simp
  | succ j ih =>
      have h1 := (hT.iterate j).quasiMeasurePreserving.ae hf
      filter_upwards [h1, ih] with z h1 h2
      rw [Function.iterate_succ_apply', h1, h2, pow_succ]
      ring

/-- If every eigenfunction with an `N`-th root of unity `ζ`, `ζ^D ≠ 1`, vanishes, then every
`T^N`-invariant `G ∈ L²` is `T^D`-invariant. -/
theorem invariant_of_eigen_vanish {T : Z → Z} {ν : Measure Z} (hT : MeasurePreserving T ν ν)
    {N D : ℕ} (hN : 0 < N) {G : Z → ℂ} (hG : MemLp G 2 ν)
    (hGN : ∀ᵐ z ∂ν, G (T^[N] z) = G z)
    (hEig : ∀ (f : Z → ℂ) (ζ : ℂ), MemLp f 2 ν → ζ ^ N = 1 →
      (∀ᵐ z ∂ν, f (T z) = ζ * f z) → ¬ ζ ^ D = 1 → f =ᵐ[ν] 0) :
    ∀ᵐ z ∂ν, G (T^[D] z) = G z := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hω
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hprim' : IsPrimitiveRoot ω⁻¹ N := hprim.inv
  have hω0 : ω ≠ 0 := hprim.ne_zero hN.ne'
  -- the Fourier components
  set f : ℕ → Z → ℂ := fun k z =>
    ∑ r ∈ Finset.range N, (ω⁻¹ ^ k) ^ r * G (T^[r] z) with hf
  have hfmem : ∀ k, MemLp (f k) 2 ν := fun k =>
    memLp_finsetSum _ fun r _ => (hG.comp_measurePreserving (hT.iterate r)).const_mul _
  have hfeig : ∀ k, ∀ᵐ z ∂ν, f k (T z) = ω ^ k * f k z := by
    intro k
    filter_upwards [hGN] with z hz
    set c : ℂ := ω⁻¹ ^ k with hc
    have hc0 : c ≠ 0 := pow_ne_zero _ (inv_ne_zero hω0)
    have hcN : c ^ N = 1 := by
      rw [hc, ← pow_mul, mul_comm, pow_mul, hprim'.pow_eq_one, one_pow]
    have hcinv : ω ^ k = c⁻¹ := by rw [hc, inv_pow, inv_inv]
    simp only [hf]
    have e1 : ∑ r ∈ Finset.range N, c ^ r * G (T^[r] (T z)) =
        c⁻¹ * ∑ r ∈ Finset.range N, c ^ (r + 1) * G (T^[r + 1] z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Function.iterate_succ_apply, pow_succ]
      field_simp
    have e2 : ∑ r ∈ Finset.range N, c ^ (r + 1) * G (T^[r + 1] z) =
        ∑ r ∈ Finset.range N, c ^ r * G (T^[r] z) := by
      have h1 := Finset.sum_range_succ' (fun r => c ^ r * G (T^[r] z)) N
      have h2 := Finset.sum_range_succ (fun r => c ^ r * G (T^[r] z)) N
      rw [hcN, hz, one_mul] at h2
      simp only [pow_zero, one_mul, Function.iterate_zero, id] at h1
      rw [h2] at h1
      linear_combination h1.symm
    rw [e1, e2, hcinv]
  -- the components with `ζ^D = 1` are `T^D`-invariant, the others vanish
  have hfD : ∀ k, ∀ᵐ z ∂ν, f k (T^[D] z) = f k z := by
    intro k
    have hζN : (ω ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    by_cases hζD : (ω ^ k) ^ D = 1
    · filter_upwards [iterate_eigen_ae hT (hfeig k) D] with z hz
      rw [hz, hζD, one_mul]
    · have h0 := hEig (f k) (ω ^ k) (hfmem k) hζN (hfeig k) hζD
      have h1 := (hT.iterate D).quasiMeasurePreserving.ae h0
      filter_upwards [h0, h1] with z hz1 hz2
      simp only [Pi.zero_apply] at hz1 hz2
      rw [hz1, hz2]
  -- reconstruction `∑_k f_k = N G`
  have hsum : ∀ z, ∑ k ∈ Finset.range N, f k z = N * G z := by
    intro z
    simp only [hf]
    rw [Finset.sum_comm]
    have hr : ∀ r ∈ Finset.range N, ∑ k ∈ Finset.range N, (ω⁻¹ ^ k) ^ r * G (T^[r] z) =
        if r = 0 then N * G z else 0 := by
      intro r hr
      rw [← Finset.sum_mul]
      split_ifs with h0
      · subst h0
        simp
      · have hne : ω⁻¹ ^ r ≠ 1 :=
          hprim'.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.mp hr)
        have hgeom : ∑ k ∈ Finset.range N, (ω⁻¹ ^ k) ^ r = 0 := by
          have : ∀ k, (ω⁻¹ ^ k) ^ r = (ω⁻¹ ^ r) ^ k := fun k => by
            rw [← pow_mul, ← pow_mul, mul_comm]
          simp_rw [this]
          rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hprim'.pow_eq_one, one_pow,
            sub_self, zero_div]
        rw [hgeom, zero_mul]
    rw [Finset.sum_congr rfl hr, Finset.sum_ite_eq' (Finset.range N) 0]
    simp [Finset.mem_range.mpr hN]
  have hall : ∀ᵐ z ∂ν, ∀ k ∈ Finset.range N, f k (T^[D] z) = f k z :=
    (eventually_all_finset _).mpr fun k _ => hfD k
  filter_upwards [hall] with z hz
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := hsum (T^[D] z)
  rw [Finset.sum_congr rfl hz, hsum z] at h1
  exact (mul_left_cancel₀ hN0 h1).symm

/-- `min(a, M) = min(b, M)` for all `M ∈ ℕ` forces `a = b`. -/
theorem ENNReal.eq_of_forall_min_natCast_eq {a b : ℝ≥0∞}
    (h : ∀ M : ℕ, min a (M : ℝ≥0∞) = min b (M : ℝ≥0∞)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hlt)
    have h1 := h M
    rw [min_eq_left hM.le] at h1
    have : a < min b M := lt_min hlt hM
    rw [← h1] at this
    exact lt_irrefl _ this
  · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hlt)
    have h1 := h M
    rw [min_eq_left hM.le] at h1
    have : b < min a M := lt_min hlt hM
    rw [h1] at this
    exact lt_irrefl _ this

/-- Paper: d:density-power (first assertion), proved from d:rational-primes and the
finite ergodic decomposition. This proves `DensityPower`. -/
theorem densityPower_of (hE : FiniteErgodicDecomposition) (hR : RationalPrimes) :
    DensityPower := by
  classical
  intro P D hD ν _ hν htags
  obtain ⟨k, A, hAm, hAinv, hAdisj, hAcov, hAerg⟩ := hE P ν hν htags
  -- the ergodic pieces and their prime sets
  have hprob : ∀ i, IsProbabilityMeasure ((ν (A i))⁻¹ • ν.restrict (A i)) := by
    intro i
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel (hAerg i).1.ne' (measure_ne_top _ _)]
  have hEi : ∀ i, ∃ E : Finset ℕ, ∀ (f : P.SysPoint → ℂ) (ζ : ℂ),
      MemLp f 2 ((ν (A i))⁻¹ • ν.restrict (A i)) → (∃ q : ℕ, 1 ≤ q ∧ ζ ^ q = 1) →
      (∀ᵐ z ∂((ν (A i))⁻¹ • ν.restrict (A i)), f (P.sysStep 1 z) = ζ * f z) →
      ¬ (f =ᵐ[(ν (A i))⁻¹ • ν.restrict (A i)] 0) →
        ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → p ∈ E := fun i => by
    have := hprob i
    obtain ⟨T, hT, hνT⟩ := htags
    refine hR P _ (hAerg i).2 ⟨T, hT, ?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ (le_antisymm ((Measure.restrict_le_self _).trans_eq hνT)
      bot_le)
  choose E' hE' using hEi
  refine ⟨Finset.univ.biUnion E', ?_⟩
  intro h hh hhE μ hμfin hμinv hμK
  haveI : μ.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  obtain ⟨K, hK, hle⟩ := hμK
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have hN : 0 < D * h := Nat.mul_pos (by omega) (by omega)
  have hiter : ∀ n, P.sysStep n = (P.sysStep 1)^[n] := fun n =>
    funext fun z => (P.sysStep_one_iterate n z).symm
  have hSν : MeasurePreserving (P.sysStep (D * h)) ν ν := by
    rw [hiter]; exact hν.iterate _
  have hDν : MeasurePreserving (P.sysStep D) ν ν := by
    rw [hiter]; exact hν.iterate _
  set ρ' := μ.rnDeriv ν with hρ'
  have hρm : Measurable ρ' := Measure.measurable_rnDeriv μ ν
  have hρS : ∀ᵐ z ∂ν, ρ' (P.sysStep (D * h) z) = ρ' z := rnDeriv_comp_ae_eq hSν hμinv hμν
  -- vanishing of the eigenfunctions with `ζ^D ≠ 1`
  have hEig : ∀ (f : P.SysPoint → ℂ) (ζ : ℂ), MemLp f 2 ν → ζ ^ (D * h) = 1 →
      (∀ᵐ z ∂ν, f (P.sysStep 1 z) = ζ * f z) → ¬ ζ ^ D = 1 → f =ᵐ[ν] 0 := by
    intro f ζ hf hζN heig hζD
    by_contra hf0
    have hpiece : ∃ i, ¬ (f =ᵐ[(ν (A i))⁻¹ • ν.restrict (A i)] 0) := by
      by_contra hall
      push Not at hall
      apply hf0
      have hcov : ∀ᵐ z ∂ν, z ∈ ⋃ i, A i := ae_iff.mpr hAcov
      rw [← Measure.restrict_eq_self_of_ae_mem hcov]
      refine (ae_restrict_iUnion_iff _ _).mpr fun i => ?_
      have := hall i
      rwa [EventuallyEq, Measure.ae_ennreal_smul_measure_iff
        (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))] at this
    obtain ⟨i, hi⟩ := hpiece
    have := hprob i
    have hle_i : (ν (A i))⁻¹ • ν.restrict (A i) ≤ (ν (A i))⁻¹ • ν :=
      fun s => by
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact Measure.restrict_le_self
    have hac_i : (ν (A i))⁻¹ • ν.restrict (A i) ≪ ν :=
      Measure.absolutelyContinuous_of_le_smul hle_i
    have hfi : MemLp f 2 ((ν (A i))⁻¹ • ν.restrict (A i)) :=
      hf.of_measure_le_smul (ENNReal.inv_ne_top.mpr (hAerg i).1.ne') hle_i
    have hprimes := hE' i f ζ hfi ⟨D * h, hN, hζN⟩ (hac_i.ae_le heig) hi
    have hcop : Nat.Coprime (orderOf ζ) h := by
      refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
      have hpE : p ∈ Finset.univ.biUnion E' :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hprimes p hp hp1⟩
      exact hhE p hp hp2 hpE
    have hdvd : orderOf ζ ∣ D * h := orderOf_dvd_of_pow_eq_one hζN
    exact hζD (orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right hdvd))
  -- every truncation of the density is `T^D`-invariant
  have htrunc : ∀ M : ℕ, ∀ᵐ z ∂ν, ((min (ρ' (P.sysStep D z)) M).toReal : ℂ) =
      ((min (ρ' z) M).toReal : ℂ) := by
    intro M
    set G : P.SysPoint → ℂ := fun z => ((min (ρ' z) M).toReal : ℂ) with hG
    have hGm : Measurable G :=
      Complex.measurable_ofReal.comp ((hρm.min measurable_const).ennreal_toReal)
    have hGb : ∀ z, ‖G z‖ ≤ M := by
      intro z
      simp only [hG, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right (ρ' z) (M : ℝ≥0∞))
      simpa using this
    have hGmem : MemLp G 2 ν :=
      MemLp.of_bound hGm.aestronglyMeasurable M (Eventually.of_forall hGb)
    have hGN : ∀ᵐ z ∂ν, G ((P.sysStep 1)^[D * h] z) = G z := by
      filter_upwards [hρS] with z hz
      simp only [hG]
      rw [← hiter, hz]
    have := invariant_of_eigen_vanish hν hN hGmem hGN hEig
    filter_upwards [this] with z hz
    rw [hiter]
    exact hz
  have hρD : ∀ᵐ z ∂ν, ρ' (P.sysStep D z) = ρ' z := by
    rw [← ae_all_iff] at htrunc
    filter_upwards [htrunc] with z hz
    refine ENNReal.eq_of_forall_min_natCast_eq fun M => ?_
    have h1 := hz M
    have h2 : (min (ρ' (P.sysStep D z)) M).toReal = (min (ρ' z) M).toReal := by
      exact_mod_cast h1
    exact (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M)
      (min_le_right _ _)) (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M)
      (min_le_right _ _))).mp h2
  -- invariance of `μ`
  ext B hB
  rw [Measure.map_apply (P.measurable_sysStep D) hB, ← Measure.setLIntegral_rnDeriv hμν,
    ← Measure.setLIntegral_rnDeriv hμν, ← lintegral_indicator (P.measurable_sysStep D hB),
    ← lintegral_indicator hB]
  calc ∫⁻ z, (P.sysStep D ⁻¹' B).indicator ρ' z ∂ν
      = ∫⁻ z, B.indicator ρ' (P.sysStep D z) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hρD] with z hz
        by_cases hzB : P.sysStep D z ∈ B
        · rw [Set.indicator_of_mem (show z ∈ P.sysStep D ⁻¹' B from hzB),
            Set.indicator_of_mem hzB, hz]
        · rw [Set.indicator_of_notMem (show z ∉ P.sysStep D ⁻¹' B from hzB),
            Set.indicator_of_notMem hzB]
    _ = ∫⁻ z, B.indicator ρ' z ∂ν := hDν.lintegral_comp (hρm.indicator hB)

end

end GelfondSarnak.Morphic
