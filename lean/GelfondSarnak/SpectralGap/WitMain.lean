import GelfondSarnak.SpectralGap.WitIncidence
import GelfondSarnak.SpectralGap.WitGalois
import GelfondSarnak.SpectralGap.WitNonunit

/-!
# A periodic witness for the periodic test

Paper: e:pisot-witness, e:radius, e:degree and e:irreducible-nonunit. For an irreducible
incidence polynomial with a Pisot or nonunit Perron value, the incidence matrix is hyperbolic and
the periodic test e:test holds at some periodic torus point.

Deviation from the paper: in the unit case the periodic point is a nonzero `ℓ`-torsion point for
a large prime `ℓ`, chosen by averaging over all nonzero `ℓ`-torsion points (discrete Parseval)
instead of the `p`-adic equidistribution of e:orbits.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Polynomial
open scoped BigOperators Matrix ComplexConjugate

variable {d : ℕ}

theorem witConjFactor_nonneg (α : ℂ) : 0 ≤ conjFactor α :=
  le_min (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))

theorem witConjFactor_le_one (α : ℂ) : conjFactor α ≤ 1 := by
  by_cases h : ‖α‖ ≤ 1
  · exact (min_le_left _ _).trans h
  · push Not at h
    exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h.le)

theorem witConjFactor_lt_one (α : ℂ) (h1 : ‖α‖ ≠ 1) : conjFactor α < 1 := by
  rcases lt_or_gt_of_ne h1 with h | h
  · exact (min_le_left _ _).trans_lt h
  · exact (min_le_right _ _).trans_lt (inv_lt_one_of_one_lt₀ h)

theorem witRho (s : Finset ℂ) (h : ∀ α ∈ s, conjFactor α < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ α ∈ s, conjFactor α ≤ ρ := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨0, le_rfl, one_pos, by simp [hs]⟩
  · obtain ⟨α₀, hα₀, hmax⟩ := Finset.exists_max_image s conjFactor hs
    exact ⟨conjFactor α₀, witConjFactor_nonneg _, h α₀ hα₀, hmax⟩

theorem witProd_le (s : Finset ℂ) (m : ℂ → ℕ) (q : ℕ) (ρ : ℝ)
    (hρ : ∀ α ∈ s, conjFactor α ≤ ρ) (α₀ : ℂ) (hα₀ : α₀ ∈ s) (hm : 1 ≤ m α₀) :
    ∏ α ∈ s, conjFactor α ^ (q * m α) ≤ ρ ^ q := by
  classical
  rw [← Finset.mul_prod_erase s _ hα₀]
  have h1 : ∏ α ∈ s.erase α₀, conjFactor α ^ (q * m α) ≤ 1 :=
    Finset.prod_le_one₀ (fun α _ => pow_nonneg (witConjFactor_nonneg α) _)
      (fun α _ => pow_le_one₀ (witConjFactor_nonneg α) (witConjFactor_le_one α))
  have h2 : conjFactor α₀ ^ (q * m α₀) ≤ conjFactor α₀ ^ q :=
    pow_le_pow_of_le_one (witConjFactor_nonneg _) (witConjFactor_le_one _)
      (Nat.le_mul_of_pos_right q hm)
  have h3 : conjFactor α₀ ^ q ≤ ρ ^ q :=
    pow_le_pow_left₀ (witConjFactor_nonneg _) (hρ α₀ hα₀) q
  have h4 : 0 ≤ conjFactor α₀ ^ (q * m α₀) := pow_nonneg (witConjFactor_nonneg _) _
  calc _ ≤ conjFactor α₀ ^ (q * m α₀) * 1 := mul_le_mul_of_nonneg_left h1 h4
    _ ≤ ρ ^ q := by rw [mul_one]; exact h2.trans h3

theorem witRpow_half (θ : ℝ) (hθ : 0 ≤ θ) (q : ℕ) :
    θ ^ ((q : ℝ) / 2) = Real.sqrt θ ^ q := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθ]
  congr 1
  ring

/-- Paper: e:nonunit-zero-test and e:irreducible-nonunit. -/
theorem witNonunit_case (σ : Substitution (Fin d)) (θ : ℝ)
    (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hdet : 2 ≤ |(rationalIncidence σ).det|) :
    HyperbolicIncidence σ ∧ PeriodTest σ θ 1 0 := by
  have hdet' : 2 ≤ |(witP σ).coeff 0| := by rw [witCoeff_zero]; exact hdet
  have hirr' : Irreducible (witP σ) := hirr
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd (by simpa only [IrreducibleIncidence, Matrix.charpoly_isEmpty] using hirr)
        (not_irreducible_one (M := Polynomial ℚ))
    · exact hd
  refine ⟨fun α hα h1 => witNonunit_hyperbolic (witP σ) hirr' (witP_monic σ) hdet' α
    ((witMem_roots σ α).mp hα) h1, ?_⟩
  intro ν hν m heq
  rw [witB_zero, witSpectrum_iff] at hν
  have hθ0 : 0 ≤ θ := (zero_lt_one.trans hθ.1).le
  rw [witRpow_half θ hθ0, pow_one] at heq
  simp only [one_mul] at heq
  have hsq : ‖ν‖ ^ 2 * ∏ α ∈ incidenceRoots σ, conjFactor α ^ (2 * m α) = θ := by
    have := congrArg (· ^ 2) heq
    simp only [Real.sq_sqrt hθ0] at this
    rw [← this, mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [← pow_mul, mul_comm]
  -- per-root identity
  have hroot : ∀ α : ℂ, conjFactor α ^ (2 * m α) *
      (if ‖α‖ ≤ 1 then 1 else (‖α‖ ^ 2) ^ m α) = (if ‖α‖ ≤ 1 then (‖α‖ ^ 2) ^ m α else 1) := by
    intro α
    by_cases h : ‖α‖ ≤ 1
    · have hc : conjFactor α = ‖α‖ := by
        refine min_eq_left ?_
        rcases (norm_nonneg α).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact h.trans (one_le_inv₀ h0 |>.mpr h)
      rw [ite_eq_left h, ite_eq_left h, hc, mul_one, pow_mul]
    · push Not at h
      have hc : conjFactor α = ‖α‖⁻¹ := min_eq_right ((inv_lt_one_of_one_lt₀ h).le.trans h.le)
      rw [ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h), hc, pow_mul, ← mul_pow, inv_pow,
        inv_mul_cancel₀ (by positivity), one_pow]
  have hreal : ‖ν‖ ^ 2 * ∏ α ∈ incidenceRoots σ, (if ‖α‖ ≤ 1 then (‖α‖ ^ 2) ^ m α else 1) =
      θ * ∏ α ∈ incidenceRoots σ, (if ‖α‖ ≤ 1 then 1 else (‖α‖ ^ 2) ^ m α) := by
    rw [← hsq, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun α _ => (hroot α).symm
  have hcomplex := congrArg (fun x : ℝ => (x : ℂ)) hreal
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow] at hcomplex
  push_cast [apply_ite] at hcomplex
  simp only [← Complex.mul_conj'] at hcomplex
  exact witNonunit_obstruction (witP σ) hirr' (witP_monic σ) hdet' (incidenceRoots σ)
    (fun α hα => (witMem_roots σ α).mp hα) ν θ hν (witPerron_root σ hd θ hθ) m hcomplex

theorem witPoint_ne_zero {ℓ : ℕ} [NeZero ℓ] (a : Fin d → ZMod ℓ) (ha : a ≠ 0) :
    witPoint a ≠ 0 := by
  intro h
  apply ha
  funext i
  have h1 : ZMod.toAddCircle (a i) = ZMod.toAddCircle (0 : ZMod ℓ) := by
    rw [map_zero]
    exact congrFun h i
  exact ZMod.toAddCircle_injective ℓ h1

theorem witNorm_theta (θ : ℝ) (hθ : 0 ≤ θ) : ‖(θ : ℂ)‖ = θ := by
  rw [Complex.norm_real, Real.norm_of_nonneg hθ]

/-- Paper: e:pisot-witness. The unit Pisot case: a nonzero torsion point for a large prime
passes the periodic test. -/
theorem witPisot_case (hd : 2 ≤ d) (σ : Substitution (Fin d)) (θ : ℝ)
    (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hpisot : PisotIncidence σ θ) (hdet : |(rationalIncidence σ).det| = 1) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ z : Fin d → FrequencyCircle,
      (incidenceTorusAction σ)^[q] z = z ∧ PeriodTest σ θ q z := by
  classical
  obtain ⟨hθ1, v, hv, hev⟩ := hθ
  have hθ0 : 0 ≤ θ := (zero_lt_one.trans hθ1).le
  have hirr' : Irreducible (witP σ) := hirr
  have hroot : aeval (θ : ℂ) (witP σ) = 0 := witPerron_root σ (by omega) θ ⟨hθ1, v, hv, hev⟩
  have hpisot' : ∀ α : ℂ, aeval α (witP σ) = 0 → α ≠ (θ : ℂ) → ‖α‖ < 1 :=
    fun α hα hne => hpisot α ((witMem_roots σ α).mpr hα) hne
  have hunit : |(witP σ).coeff 0| = 1 := by rw [witCoeff_zero]; exact hdet
  set C₀ : ℝ := (∑ j : Fin d, (v j)⁻¹) * (∑ i : Fin d, v i) with hC₀
  have hC₀0 : 0 ≤ C₀ := mul_nonneg (Finset.sum_nonneg fun j _ => (inv_pos.mpr (hv j)).le)
    (Finset.sum_nonneg fun i _ => (hv i).le)
  -- the contraction factors are uniformly below one
  have hcf : ∀ α ∈ incidenceRoots σ, conjFactor α < 1 := by
    intro α hα
    refine witConjFactor_lt_one α ?_
    by_cases hαθ : α = (θ : ℂ)
    · rw [hαθ, witNorm_theta θ hθ0]; exact hθ1.ne'
    · exact (hpisot α hα hαθ).ne
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := witRho _ hcf
  have hε : 0 < 1 / (1 + 2 * C₀) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show ρ ^ 2 < 1 by nlinarith)
  set j := n + 1 with hj
  have hρj : (1 + 2 * C₀) * ρ ^ (2 * j) < 1 := by
    have h1 : ρ ^ (2 * j) ≤ (ρ ^ 2) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
    have h2 : ρ ^ (2 * j) < 1 / (1 + 2 * C₀) := h1.trans_lt hn
    rwa [lt_div_iff₀ (by positivity), mul_comm] at h2
  set S : ℝ := ∑ i : Fin d, ((iterateSubstitution σ j i).length : ℝ) with hS
  have hSle : S ≤ C₀ * θ ^ j := total_iterateWordLength_le_perron σ θ v hv hev j
  have hθj : 1 ≤ θ ^ j := one_le_pow₀ hθ1.le
  have hkey : (1 + 2 * S) * ρ ^ (2 * j) < θ ^ j := by
    have hρ2 : 0 ≤ ρ ^ (2 * j) := pow_nonneg hρ0 _
    calc (1 + 2 * S) * ρ ^ (2 * j) ≤ ((1 + 2 * C₀) * θ ^ j) * ρ ^ (2 * j) := by
          refine mul_le_mul_of_nonneg_right ?_ hρ2
          nlinarith
      _ = θ ^ j * ((1 + 2 * C₀) * ρ ^ (2 * j)) := by ring
      _ < θ ^ j * 1 := mul_lt_mul_of_pos_left hρj (by positivity)
      _ = θ ^ j := mul_one _
  -- the prime
  obtain ⟨N, hN⟩ := (witIrreducible_cyclotomic (witP σ) hirr' (θ : ℂ) hroot).bddAbove
  set L : ℕ := ∑ i : Fin d, (iterateSubstitution σ j i).length with hL
  obtain ⟨ℓ, hℓge, hℓp⟩ := Nat.exists_infinite_primes (N + L + 1)
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have : NeZero ℓ := ⟨hℓp.ne_zero⟩
  have hℓ : ∀ i, (iterateSubstitution σ j i).length < ℓ := by
    intro i
    have : (iterateSubstitution σ j i).length ≤ L :=
      Finset.single_le_sum (f := fun i => (iterateSubstitution σ j i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hirrK : ∀ f : ℂ[X], (∀ n, f.coeff n ∈ witCyc ℓ) → f.eval (θ : ℂ) = 0 →
      ∀ α : ℂ, aeval α (witP σ) = 0 → f.eval α = 0 := by
    by_contra hcon
    have : ℓ ≤ N := hN ⟨hℓp, hcon⟩
    omega
  obtain ⟨a, ha, Q, hQ, hper, hrad⟩ := witRadius σ hdet (by omega) ℓ j hℓ
  have hq : 1 ≤ j * Q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨j * Q, hq, witPoint a, hper, ?_⟩
  intro ν hν m heq
  rw [witRpow_half θ hθ0] at heq
  have hsqrt : (Real.sqrt θ ^ (j * Q)) ^ 2 = θ ^ (j * Q) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hθ0]
  have hX : (‖ν‖ * ∏ α ∈ incidenceRoots σ, conjFactor α ^ (j * Q * m α)) ^ 2 =
      θ ^ (j * Q) := by rw [heq, hsqrt]
  by_cases hm : ∃ α ∈ incidenceRoots σ, 1 ≤ m α
  · obtain ⟨α₀, hα₀, hm₀⟩ := hm
    have hprod := witProd_le _ m (j * Q) ρ hρ α₀ hα₀ hm₀
    have hprod0 : 0 ≤ ∏ α ∈ incidenceRoots σ, conjFactor α ^ (j * Q * m α) :=
      Finset.prod_nonneg fun α _ => pow_nonneg (witConjFactor_nonneg α) _
    have hν2 := hrad ν hν
    have h1 : (‖ν‖ * ∏ α ∈ incidenceRoots σ, conjFactor α ^ (j * Q * m α)) ^ 2 ≤
        (1 + 2 * S) ^ Q * (ρ ^ (j * Q)) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hν2 (pow_le_pow_left₀ hprod0 hprod 2) (sq_nonneg _)
        (by have : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _; positivity)
    have h2 : (1 + 2 * S) ^ Q * (ρ ^ (j * Q)) ^ 2 = ((1 + 2 * S) * ρ ^ (2 * j)) ^ Q := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have h3 : ((1 + 2 * S) * ρ ^ (2 * j)) ^ Q < (θ ^ j) ^ Q :=
      pow_lt_pow_left₀ hkey (by
        have : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        positivity) (by omega)
    rw [← pow_mul] at h3
    linarith
  · push Not at hm
    have hprod1 : ∏ α ∈ incidenceRoots σ, conjFactor α ^ (j * Q * m α) = 1 :=
      Finset.prod_eq_one fun α hα => by
        rw [show m α = 0 by have := hm α hα; omega, mul_zero, pow_zero]
    rw [hprod1, mul_one] at heq hX
    have hνθ : ν * conj ν = (θ : ℂ) ^ (j * Q) := by
      rw [Complex.mul_conj']
      exact_mod_cast hX
    have hν1 : ν ≠ 1 := by
      intro h
      rw [h, norm_one, one_pow] at hX
      have : 1 < θ ^ (j * Q) := one_lt_pow₀ hθ1 (by omega)
      linarith
    obtain ⟨w, hw, hBw⟩ := periodicFourierProduct_has_fixed_vector σ (j * Q) (witPoint a)
      (witPoint_ne_zero a ha) hper
    have h1spec := witSpectrum_of_eigen _ 1 w hw (by rw [one_smul]; exact hBw)
    obtain ⟨R, hRK, hR0, hRdeg, hRν⟩ := witCharpoly_factor (witCyc ℓ) _
      (witEntries_mem σ ℓ (j * Q) a) h1spec ν hν hν1 (by omega)
    exact witDegree_obstruction ℓ hℓp (witP σ) hirr' (witP_monic σ) (θ : ℂ) hroot
      (by rw [witNorm_theta θ hθ0]; exact hθ1) hpisot' hunit hirrK R hRK hR0
      (by rw [witP_natDegree]; exact hRdeg) ν hRν (j * Q) hq hνθ

/-- Paper: e:pisot-witness and e:irreducible-nonunit. In the Pisot case and in the nonunit
case the incidence matrix is hyperbolic and some periodic torus point passes the periodic test
e:test. -/
theorem exists_periodTest {d : ℕ} (hd : 2 ≤ d) (σ : Substitution (Fin d)) (θ : ℝ)
    (_hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hcase : PisotIncidence σ θ ∨ 2 ≤ |(rationalIncidence σ).det|) :
    HyperbolicIncidence σ ∧ ∃ q : ℕ, 1 ≤ q ∧ ∃ z : Fin d → FrequencyCircle,
      (incidenceTorusAction σ)^[q] z = z ∧ PeriodTest σ θ q z := by
  by_cases h2 : 2 ≤ |(rationalIncidence σ).det|
  · obtain ⟨hhyp, htest⟩ := witNonunit_case σ θ hθ hirr h2
    refine ⟨hhyp, 1, le_rfl, 0, ?_, htest⟩
    funext i
    simp [incidenceTorusAction]
  · have hpisot := hcase.resolve_right h2
    have hdet : |(rationalIncidence σ).det| = 1 := by
      obtain ⟨k, hk⟩ := witDet_int σ
      have hk0 : k ≠ 0 := by
        intro h
        exact witDet_ne_zero σ hd hirr (by rw [hk, h, Int.cast_zero])
      rw [hk] at h2 ⊢
      have h2' : ¬ 2 ≤ |k| := fun h => h2 (by exact_mod_cast h)
      have : |k| = 1 := by
        rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact_mod_cast this
    have hθ0 : 0 ≤ θ := (zero_lt_one.trans hθ.1).le
    refine ⟨?_, witPisot_case hd σ θ hθ hirr hpisot hdet⟩
    intro α hα h1
    by_cases hαθ : α = (θ : ℂ)
    · rw [hαθ, witNorm_theta θ hθ0] at h1
      linarith [hθ.1]
    · linarith [hpisot α hα hαθ]

end GelfondSarnak.Spectral
