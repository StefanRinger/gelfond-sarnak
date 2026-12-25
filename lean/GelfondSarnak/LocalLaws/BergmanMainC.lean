import GelfondSarnak.LocalLaws.BergmanStatements
import GelfondSarnak.MainTheorems.Main
import GelfondSarnak.Foundation.CharactersCore

/-!
# The parts of Theorem `cllt:bg` that follow from Main Theorem C

Paper, Appendix `pisot-laws.tex`, Theorem `cllt:bg`. The score `S_φ` is the score `S` of
Theorem `c:quadratic-character` for the quadratic unit `φ` (`a = 1`, `σ = −1`, `D_S = 1`). This
file proves, from `PisotNumeration.quadraticCharacter_holds` (with Barge's weak finiteness
`Barge.weakFiniteness_holds`) and `MainTheorems.masterC`:

* `bergmanConstants_holds`: `μ_* > 0`, `v_* > 0`;
* `bergmanLargeFreq_holds`: part (i), first display;
* `bergmanDyadic_holds`: (cllt:bgdyad);
* `bergmanResidue_holds`: part (ii), by finite Fourier inversion;
* `bergmanOrbit_holds`: the last paragraph (readings of the complete expansion, master:C (ii)).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets Real MeasureTheory

/-! ## The constants -/

/-- Paper: `cllt:bg`, `μ_* > 0` and `v_* > 0`. -/
theorem bergmanConstants_holds : BergmanConstantsStatement := by
  have h5 : √5 < 25 / 7 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold BergmanConstantsStatement bgMu bgVar
  constructor <;> linarith

/-! ## The character bound of `c:quadratic-character` for `φ` -/

theorem bg_cquadDF : cquadDF bgQuad .S = 1 := by
  simp [cquadDF, cquadD, bgQuad]

/-- Paper: c:quadratic-character for `β = φ`, `F = S` (`D_S = 1`). -/
theorem bg_charBound (P : Polynomial ℚ) (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (J : Finset ℕ) (hJ : J.Nonempty)
    (hJ1 : P.natDegree = 1 → J.card = 1) (k : ℕ) :
    CCharScoreBound bergmanSum 1 P J k := by
  have h := quadraticCharacter_holds Barge.weakFiniteness_holds bgQuad .S P hP hdeg hlead J hJ
    hJ1 k
  rw [bg_cquadDF] at h
  exact h

/-- The weight of the sample: `1` on the positive integers, the prime indicator on the primes. -/
def bgWeight (primes : Bool) : ArithmeticWeight := if primes then .prime else .unit

/-- The cut `[1, X]` (modulus one). -/
def bgCut (X : ℝ) : ProgressionCut := ⟨1, X, 0, 1, le_rfl⟩

theorem bg_cut_indices (X : ℝ) : (bgCut X).indices ⌊X⌋₊ = Finset.Icc 1 ⌊X⌋₊ := by
  classical
  unfold ProgressionCut.indices bgCut
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_, ?_, Int.modEq_one⟩
    · exact_mod_cast h.1
    · exact (Nat.le_floor_iff' (by omega)).mp h.2

theorem bg_sample_sum (primes : Bool) (X : ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ (bgCut X).indices ⌊X⌋₊, ((bgWeight primes).value n : ℂ) * f n =
      ∑ n ∈ bgSample primes X, f n := by
  rw [bg_cut_indices]
  cases primes
  · simp only [bgWeight, bgSample, Bool.false_eq_true, ite_false]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    simp [ArithmeticWeight.value, this]
  · simp only [bgWeight, bgSample, ite_true]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [ArithmeticWeight.value]
    split_ifs <;> simp

/-- The large-frequency bound in the power form of `c:quadratic-character`. -/
theorem bg_expSum_bound (P : Polynomial ℚ) (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → ∀ (primes : Bool) (θ : ℝ),
      ‖bgExpSum P primes X θ‖ ≤ C * X * Real.log (2 * X) ^ 6 * X ^ (-(c * distZ θ ^ 2)) := by
  obtain ⟨c₂, hc₂, C, hC, hb⟩ := bg_charBound P hP hdeg hlead {0} (Finset.singleton_nonempty 0)
    (fun _ => Finset.card_singleton 0) 0
  refine ⟨c₂, C, hc₂, hC, fun X hX primes θ => ?_⟩
  have h := hb X hX (bgWeight primes) (bgCut X) le_rfl le_rfl (fun _ => 0) (fun _ => θ) 0
    (by simp) 0 (Finset.mem_singleton_self 0)
  simp only [Polynomial.eval_zero, Finset.sum_singleton, add_zero, zero_add, Nat.cast_one,
    one_mul, Nat.cast_zero] at h
  have hs := bg_sample_sum primes X (fun n => eR (θ * (bgScore P n : ℝ)))
  unfold bgExpSum
  rw [← hs]
  exact h

/-! ## Part (i), first display -/

/-- Paper: `cllt:bg` (i), first display. -/
theorem bergmanLargeFreq_holds : BergmanLargeFreqStatement := by
  intro P hP hdeg hlead
  obtain ⟨c, C, hc, hC, hb⟩ := bg_expSum_bound P hP hdeg hlead
  refine ⟨c, C, hc, fun X hX primes θ => ?_⟩
  have h := hb X hX primes θ
  have hX0 : 0 < X := by linarith
  rw [Real.rpow_def_of_pos hX0] at h
  convert h using 3
  ring

/-! ## (cllt:bgdyad) -/

/-- Paper: `cllt:bgtransfer`, (cllt:bgdyad). -/
theorem bergmanDyadic_holds : BergmanDyadicStatement := by
  intro P hP hdeg hlead S hS hS1 K
  have hJ1 : P.natDegree = 1 → S.card = 1 := fun h => by rw [hS1 h]; rfl
  obtain ⟨c₂, hc₂, C, hC, hb⟩ := bg_charBound P hP hdeg hlead S hS hJ1 0
  refine ⟨c₂, 128 * C, hc₂, fun X hX w m₁ m₂ hm₁ hm₂ b' _ θ j₀ hj₀ => ?_⟩
  have hX0 : 0 < X := by linarith
  have h1 : (1 : ℝ) ≤ m₁ := by linarith
  let cut : ProgressionCut := ⟨m₁, m₂, 0, 1, le_rfl⟩
  have h := hb (2 * X) (by linarith) w cut h1 hm₂.le (fun _ => b') θ 0 (by simp) j₀ hj₀
  simp only [Polynomial.eval_zero, zero_add, Nat.cast_one, one_mul] at h
  have hind : cut.indices ⌊2 * X⌋₊ = Finset.Icc m₁ m₂ := by
    classical
    unfold ProgressionCut.indices
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, cut]
    constructor
    · rintro ⟨_, ha, hb', _⟩
      exact ⟨by exact_mod_cast ha, by exact_mod_cast hb'⟩
    · rintro ⟨ha, hb'⟩
      have hn1 : (1 : ℝ) ≤ m₁ := h1
      have hm₁n : (m₁ : ℝ) ≤ n := by exact_mod_cast ha
      have hnm₂ : (n : ℝ) ≤ m₂ := by exact_mod_cast hb'
      refine ⟨⟨?_, ?_⟩, hm₁n, hnm₂, Int.modEq_one⟩
      · have : (1 : ℝ) ≤ n := by linarith
        exact_mod_cast this
      · exact Nat.le_floor (by linarith)
  rw [hind] at h
  refine h.trans ?_
  have hlog4 : Real.log (2 * (2 * X)) ≤ 2 * Real.log (2 * X) := by
    have h2 : Real.log 2 ≤ Real.log (2 * X) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [show 2 * (2 * X) = 2 * (2 * X) from rfl, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hlog0 : 0 ≤ Real.log (2 * (2 * X)) := Real.log_nonneg (by linarith)
  have hlog6 : Real.log (2 * (2 * X)) ^ 6 ≤ 64 * Real.log (2 * X) ^ 6 := by
    calc Real.log (2 * (2 * X)) ^ 6 ≤ (2 * Real.log (2 * X)) ^ 6 :=
          pow_le_pow_left₀ hlog0 hlog4 6
      _ = 64 * Real.log (2 * X) ^ 6 := by ring
  have hexp : (2 * X) ^ (-(c₂ * distZ (θ j₀) ^ 2)) ≤
      Real.exp (-(c₂ * Real.log X * distZ (θ j₀) ^ 2)) := by
    have hneg : -(c₂ * distZ (θ j₀) ^ 2) ≤ 0 := by
      have := sq_nonneg (distZ (θ j₀)); nlinarith
    refine (Real.rpow_le_rpow_of_nonpos hX0 (by linarith) hneg).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hX0]
    ring_nf
  have hE0 : 0 ≤ (2 * X) ^ (-(c₂ * distZ (θ j₀) ^ 2)) := Real.rpow_nonneg (by linarith) _
  have hL0 : 0 ≤ Real.log (2 * X) ^ 6 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); positivity
  calc C * (2 * X) * Real.log (2 * (2 * X)) ^ 6 * (2 * X) ^ (-(c₂ * distZ (θ j₀) ^ 2))
      ≤ C * (2 * X) * (64 * Real.log (2 * X) ^ 6) *
          Real.exp (-(c₂ * Real.log X * distZ (θ j₀) ^ 2)) := by
        gcongr
    _ = 128 * C * X * Real.log (2 * X) ^ 6 *
          Real.exp (-(c₂ * Real.log X * distZ (θ j₀) ^ 2)) := by ring

/-! ## Part (ii): residue classes -/

/-- Finite Fourier expansion of a residue condition (copy of `mixed_residue_indicator`,
`LocalLaws/MixedBasic.lean`). -/
theorem bg_residue_indicator (d : ℕ) (hd : 1 ≤ d) (m b : ℤ) :
    (if m ≡ b [ZMOD (d : ℤ)] then (1 : ℂ) else 0) =
      ((d : ℂ))⁻¹ * ∑ k ∈ Finset.range d, eR ((k : ℝ) * (((m - b : ℤ) : ℝ) / d)) := by
  have heR : ∀ t : ℝ, eR t = GelfondSarnak.e t := by
    intro t
    rw [eR, GelfondSarnak.e_eq_exp]
    congr 1
    push_cast
    ring
  have hnat : ∀ (k : ℕ) (x : ℝ), eR ((k : ℝ) * x) = eR x ^ k := by
    intro k x
    rw [heR, heR, GelfondSarnak.e_nat_mul]
  have hone : ∀ x : ℝ, eR x = 1 ↔ ∃ z : ℤ, x = (z : ℝ) := by
    intro x
    rw [heR, GelfondSarnak.e_eq_one_iff]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp_rw [hnat]
  set ζ := eR (((m - b : ℤ) : ℝ) / d) with hζ
  split_ifs with hmod
  · obtain ⟨c, hc⟩ : (d : ℤ) ∣ m - b := (Int.ModEq.dvd hmod.symm)
    have h1 : ζ = 1 := by
      rw [hζ, hone]
      refine ⟨c, ?_⟩
      rw [hc]; push_cast; field_simp
    simp [h1, hdC]
  · have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, hone] at h1
      obtain ⟨z, hz⟩ := h1
      apply hmod
      have : ((m - b : ℤ) : ℝ) = (d : ℝ) * z := by
        field_simp at hz; linarith
      have hz' : m - b = (d : ℤ) * z := by exact_mod_cast this
      exact (Int.modEq_iff_dvd.mpr ⟨z, by linarith⟩).symm
    have hpow : ζ ^ d = 1 := by
      rw [hζ, ← hnat, hone]
      exact ⟨m - b, by field_simp⟩
    rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

theorem bg_eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  unfold eR
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem bg_eR_zero : eR 0 = 1 := by simp [eR]

theorem bg_norm_eR (x : ℝ) : ‖eR x‖ = 1 := by
  unfold eR
  rw [show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem bg_distZ_ge {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) :
    1 / (m : ℝ) ≤ distZ ((k : ℝ) / m) := by
  unfold distZ
  set r := round ((k : ℝ) / m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (k : ℝ) / m - r = (((k : ℤ) - r * m : ℤ) : ℝ) / m := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hm0]
  have hne : (k : ℤ) - r * m ≠ 0 := by
    intro h
    have hk : (k : ℤ) = r * m := by linarith
    rcases lt_trichotomy r 0 with hr | hr | hr
    · have : r * (m : ℤ) < 0 := mul_neg_of_neg_of_pos hr (by exact_mod_cast hm)
      omega
    · rw [hr, zero_mul] at hk; omega
    · have : (m : ℤ) ≤ r * m := by
        have : (1 : ℤ) ≤ r := hr
        nlinarith
      omega
  have h1 : (1 : ℝ) ≤ |(((k : ℤ) - r * m : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  gcongr

/-- `count = m⁻¹ ∑_{k<m} e(−ka/m) S(k/m)`. -/
theorem bg_residue_fourier (P : Polynomial ℚ) (primes : Bool) (X : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (a : ℤ) :
    (bgResidueCount P primes X m a : ℂ) =
      ((m : ℂ))⁻¹ * ∑ k ∈ Finset.range m,
        eR (-((k : ℝ) * a / m)) * bgExpSum P primes X ((k : ℝ) / m) := by
  classical
  unfold bgResidueCount bgExpSum
  rw [Finset.card_filter, Complex.ofReal_natCast, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [bg_residue_indicator m hm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← bg_eR_add]
  congr 1
  push_cast
  ring

/-- Paper: `cllt:bg` (ii). -/
theorem bergmanResidue_holds : BergmanResidueStatement := by
  intro P hP hdeg hlead m hm
  obtain ⟨c, C, hc, hC, hb⟩ := bg_expSum_bound P hP hdeg hlead
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set ε : ℝ := c / (12 * (m : ℝ) ^ 2) with hε_def
  have hε : 0 < ε := by positivity
  refine ⟨c / (2 * (m : ℝ) ^ 2), C * 2 ^ (6 * ε) / ε ^ 6, by positivity,
    fun X hX primes a => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  -- the uniform bound at the frequencies `k/m`, `1 ≤ k < m`
  set B : ℝ := C * X * Real.log (2 * X) ^ 6 * X ^ (-(c / (m : ℝ) ^ 2)) with hB
  have hk : ∀ k : ℕ, 1 ≤ k → k < m → ‖bgExpSum P primes X ((k : ℝ) / m)‖ ≤ B := by
    intro k hk1 hkm
    refine (hb X hX primes _).trans ?_
    have hd := bg_distZ_ge (by omega) hk1 hkm
    have hd2 : 1 / (m : ℝ) ^ 2 ≤ distZ ((k : ℝ) / m) ^ 2 := by
      have h0 : 0 ≤ 1 / (m : ℝ) := by positivity
      have := pow_le_pow_left₀ h0 hd 2
      rwa [div_pow, one_pow] at this
    have hexp : X ^ (-(c * distZ ((k : ℝ) / m) ^ 2)) ≤ X ^ (-(c / (m : ℝ) ^ 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : c / (m : ℝ) ^ 2 = c * (1 / (m : ℝ) ^ 2) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hd2 hc.le
      linarith
    have hL0 : 0 ≤ Real.log (2 * X) ^ 6 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); positivity
    rw [hB]
    gcongr
  -- the Fourier identity
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hF := bg_residue_fourier P primes X (m' + 1) (by omega) a
  rw [Finset.sum_range_succ'] at hF
  have h0 : eR (-(((0 : ℕ) : ℝ) * a / ((m' + 1 : ℕ) : ℝ))) *
      bgExpSum P primes X (((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) = (bgSampleSize primes X : ℂ) := by
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, bg_eR_zero, one_mul]
    unfold bgExpSum bgSampleSize
    simp only [zero_mul, bg_eR_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  rw [h0] at hF
  have hdiff : (bgResidueCount P primes X (m' + 1) a : ℂ) -
      ((bgSampleSize primes X / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      (((m' + 1 : ℕ) : ℂ))⁻¹ * ∑ k ∈ Finset.range m', eR (-(((k + 1 : ℕ) : ℝ) * a /
        ((m' + 1 : ℕ) : ℝ))) * bgExpSum P primes X (((k + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) := by
    rw [hF]
    push_cast
    ring
  have hnorm : ‖(bgResidueCount P primes X (m' + 1) a : ℂ) -
      ((bgSampleSize primes X / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ B := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ k ∈ Finset.range m', eR (-(((k + 1 : ℕ) : ℝ) * a /
        ((m' + 1 : ℕ) : ℝ))) * bgExpSum P primes X (((k + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖ ≤
        m' * B := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k ∈ Finset.range m', ‖eR (-(((k + 1 : ℕ) : ℝ) * a /
          ((m' + 1 : ℕ) : ℝ))) * bgExpSum P primes X (((k + 1 : ℕ) : ℝ) /
            ((m' + 1 : ℕ) : ℝ))‖ ≤ B := by
        intro k hkm
        rw [norm_mul]
        rw [bg_norm_eR, one_mul]
        exact hk (k + 1) (by omega) (by rw [Finset.mem_range] at hkm; omega)
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      simp
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hk 1 le_rfl (by omega))
    calc (((m' + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ Finset.range m', eR (-(((k + 1 : ℕ) : ℝ) * a /
          ((m' + 1 : ℕ) : ℝ))) * bgExpSum P primes X (((k + 1 : ℕ) : ℝ) /
            ((m' + 1 : ℕ) : ℝ))‖
        ≤ (((m' + 1 : ℕ) : ℝ))⁻¹ * (m' * B) := by gcongr
      _ ≤ B := by
        rw [← mul_assoc]
        have : (((m' + 1 : ℕ) : ℝ))⁻¹ * m' ≤ 1 := by
          rw [inv_mul_le_iff₀ hm0]; push_cast; linarith
        nlinarith
  -- `log⁶(2X) ≤ 2^{6ε} X^{6ε}/ε⁶`
  have hlog : Real.log (2 * X) ^ 6 ≤ 2 ^ (6 * ε) * X ^ (6 * ε) / ε ^ 6 := by
    have h1 := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * X by linarith) hε
    have h0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have h2 := pow_le_pow_left₀ h0 h1 6
    refine h2.trans (le_of_eq ?_)
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      Real.mul_rpow (by norm_num) hX0.le]
    push_cast
    ring_nf
  have hfinal : B ≤ C * 2 ^ (6 * ε) / ε ^ 6 * X ^ (1 - c / (2 * ((m' + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [hB]
    have hXe : X * X ^ (6 * ε) * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2)) =
        X ^ (1 - c / (2 * ((m' + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [← Real.rpow_one_add' hX0.le (by positivity), ← Real.rpow_add hX0]
      congr 1
      rw [hε_def]
      field_simp
      ring
    have hpos : 0 ≤ C * X * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2)) := by positivity
    calc C * X * Real.log (2 * X) ^ 6 * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2))
        = (C * X * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2))) * Real.log (2 * X) ^ 6 := by ring
      _ ≤ (C * X * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2))) *
            (2 ^ (6 * ε) * X ^ (6 * ε) / ε ^ 6) := by gcongr
      _ = C * 2 ^ (6 * ε) / ε ^ 6 *
            (X * X ^ (6 * ε) * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2))) := by ring
      _ = _ := by rw [hXe]
  have habs : |bgResidueCount P primes X (m' + 1) a - bgSampleSize primes X / ((m' + 1 : ℕ) : ℝ)| =
      ‖(bgResidueCount P primes X (m' + 1) a : ℂ) -
        ((bgSampleSize primes X / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  exact hnorm.trans hfinal

/-! ## The last paragraph: readings of the complete expansion -/

/-- The value of a full-word letter (`0` for the radix letter). -/
def bgLetterVal : Option (Fin (⌊goldenRatio⌋₊ + 1)) → ℕ
  | none => 0
  | some d => (d : ℕ)

theorem bg_list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  simp [Finset.sum, Finset.range_val, Multiset.range]

/-- The letters of the full word of `v` sum to `S_φ(v)`. -/
theorem bg_fullWord_sum (v : ℕ) :
    ((((cxstmtFullWord goldenRatio v).map bgLetterVal).sum : ℕ) : ℤ) = bergmanSum v := by
  have hβ : 1 < goldenRatio := Real.one_lt_goldenRatio
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  -- positive part
  have hpos : ((creadWord goldenRatio v).map
      (fun d => some (digitLetter ⌊goldenRatio⌋₊ d))).map bgLetterVal = creadWord goldenRatio v := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (creadWord goldenRatio v)]
    refine List.map_congr_left fun d hd => ?_
    have hle : d ≤ ⌊goldenRatio⌋₊ := by
      unfold creadWord lowerDigits at hd
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hd
      exact digitAt_le hβ hv0 _
    simp [bgLetterVal, digitLetter_val hle]
  -- negative part
  have hneg : ((List.range (ccharEntryIndex goldenRatio v)).map
      (fun i => some (digitLetter ⌊goldenRatio⌋₊ (ccharNegDigit goldenRatio v i)))).map
        bgLetterVal = (List.range (ccharEntryIndex goldenRatio v)).map
          (ccharNegDigit goldenRatio v) := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have hle : ccharNegDigit goldenRatio v i ≤ ⌊goldenRatio⌋₊ := by
      rw [← cqDig_neg_eq hβ hv0]; exact cqDig_le hβ hv0 _
    simp [bgLetterVal, digitLetter_val hle]
  have hfin : (∑ᶠ i : ℕ, ccharNegDigit goldenRatio v i) =
      ∑ i ∈ Finset.range (ccharEntryIndex goldenRatio v), ccharNegDigit goldenRatio v i := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (ccharEntryIndex goldenRatio v))]
    intro i hi
    by_contra hc
    rw [Finset.coe_range, Set.mem_Iio, not_lt] at hc
    apply hi
    have hdep : bgQuad.cxqudDepth v ≤ i := by
      rw [← bgQuad.cxqud_entryIndex_eq v]; exact hc
    have h0 := bgQuad.cxqudDepth_spec v hdep
    unfold CQuadData.cxqudNegDig at h0
    change cqDig goldenRatio (v : ℝ) (-((i : ℤ) + 1)) = 0 at h0
    rw [cqDig_neg_eq hβ hv0] at h0
    exact h0
  unfold cxstmtFullWord bergmanSum cquadS
  rw [if_pos (by positivity), List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    hpos, hneg, creadWord_sum, bg_list_sum_range, ← hfin]
  simp [bgLetterVal]

theorem bg_foldl_add {m : ℕ} (l : List (Option (Fin (⌊goldenRatio⌋₊ + 1)))) (s : ZMod m) :
    l.foldl (fun s e => s + ((bgLetterVal e : ℕ) : ZMod m)) s =
      s + (((l.map bgLetterVal).sum : ℕ) : ZMod m) := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- `S_φ mod m` is a reading of the complete expansion. -/
theorem bg_modSeq_reading (m : ℕ) (hm : 1 ≤ m) : BgFullReading (bgModSeq m) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨ZMod m, inferInstance, inferInstance,
    fun e s => s + ((bgLetterVal e : ℕ) : ZMod m), 0, .highFirst,
    fun s => (((s.val : ℕ) : ℤ) : ℂ), none, ?_⟩
  rw [cxstmtPrescribe_none]
  funext v
  unfold cxstmtQuadSeq
  simp only [cxstmtRead]
  show bgModSeq m v = ((((List.foldl (fun s e => s + ((bgLetterVal e : ℕ) : ZMod m)) 0
    (cxstmtFullWord goldenRatio v)).val : ℕ) : ℤ) : ℂ)
  rw [bg_foldl_add, zero_add, ZMod.val_natCast]
  unfold bgModSeq
  rw [← bg_fullWord_sum v]
  push_cast
  rfl

/-- Paper: `cllt:bg`, last paragraph (reading A: deterministic readings of the complete
expansion in either direction, including `S_φ mod m`), from Main Theorem C (ii). -/
theorem bergmanOrbit_holds : BergmanOrbitStatement := by
  have hQ : ∀ a, BgFullReading a → CXStmtPartTwoConcl a ∧ CXStmtTwoSidedConcl a := by
    rintro a ⟨S, hF, hD, δ, s₀, dir, o, z, ha⟩
    have hq : CXStmtIsQuad a := ⟨bgQuad, S, hF, hD, δ, s₀, dir, o, z, ha⟩
    obtain ⟨_, ⟨_, _, _, _, hQuad, _, _, hTwo, _⟩, _, _⟩ := MainTheorems.masterC
    exact ⟨hQuad a hq, hTwo a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))⟩
  exact ⟨fun m hm => hQ _ (bg_modSeq_reading m hm), hQ⟩

end GelfondSarnak.LocalLaws
