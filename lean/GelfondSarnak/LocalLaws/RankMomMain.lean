import GelfondSarnak.LocalLaws.RankMomCore
import GelfondSarnak.LocalLaws.RankMomEnd
import GelfondSarnak.LocalLaws.RankGridPhase
import GelfondSarnak.LocalLaws.RankPlltMomentStatement

/-!
# The moment comparison (cllt:pmom) from the smoothed digit readouts

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner` and the first display block of
Section "The common local inversion": (cllt:pselected) and its consequence (cllt:pmom),
`E_X(χ_l(v)Y₁(v)^j) = E_Xχ_l(v) E Y₂(U)^j + O(exp(−c_m t⁵))` for `0 ≤ l < D`, `0 ≤ j ≤ J`.

`pllt_moment_input_of : PlltDigitReadoutStatement → PlltMomentInputStatement` derives the
statement from the smoothed digit readouts, the resonance laws `PisotResidues.rpis_law`,
`PisotResidues.rres_law`, the phase bounds `plltInnerPhase_holds` and the files `RankMom*`:

* `rmom_setup`: the resonance reading of the score (genuine or rank);
* `rmom_moment_at`: (cllt:pmom) at one `X` with the explicit error of `rmom_ev_final`;
* `pllt_moment_input_of`: the statement.

Deviations from the paper. The paper's `μ_+` is the cap mean; the comparison holds for every
real `μ` (the cap constants are not used). Negative inputs `v = P(n) + b < 0` (finitely many `n`)
are failures of the resonance readout of weight `O(1/X)` (the statement reads them as `0`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Filter GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotResidues
  GelfondSarnak.Targets

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The resonance reading of a score of `cllt:pllt` (Propositions `c:pisot-resonance` and
`c:rank-resonance`), with the digit bound and the digit system. -/
theorem rmom_setup (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) {z : ℤ → ℤ}
    {a : ℕ → ℕ → ℕ} {c : ℝ} (hsd : PlltScoreDigits β z a c) :
    ∃ Rd : ResReading β, ResonanceLaw Rd z ∧ Rd.c = c ∧ Rd.Dz = resonanceD β ∧
      Rd.D₀ = resonanceD β ∧ 0 < c ∧ (∀ v i, a v i ≤ ⌊β⌋₊) ∧ PlltDigitSystem β a c := by
  have hβ : 1 < β := hP.2.1
  rcases hsd with ⟨hz, ha, hc⟩ | ⟨m, bstar, c', hm, hc', htr, hz, ha, hc⟩
  · obtain ⟨B, t₀, -, -, hRL⟩ := rpis_law hP hβZ
    refine ⟨pisotReading β B t₀, by rw [hz]; exact hRL, hc.symm, rfl, rfl,
      by rw [hc]; norm_num, ?_, Or.inl ⟨ha, hc⟩⟩
    intro v i
    rw [ha]
    exact rmom_digitAt_le hβ _ i
  · obtain ⟨B, t₀, -, -, hRL⟩ := rres_law hP hβZ m hm bstar c' hc' htr
    refine ⟨rankReading β m bstar (c' : ℝ) B t₀, by rw [hz]; exact hRL, hc.symm, rfl, rfl,
      by rw [hc]; exact hc', ?_, Or.inr ⟨m, c', hm, hc', htr, ha, hc⟩⟩
    intro v i
    rw [ha]
    exact rmom_rankDigit_le hβ hm v i

open Classical in
/-- Paper: (cllt:pmom) at one `X`, from the readouts at this `X`, with the error of
`rmom_ev_final`. -/
theorem rmom_moment_at (hP : IsPisot β) {P : Polynomial ℚ} (hPint : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) {a : ℕ → ℕ → ℕ} (ha : ∀ v i, a v i ≤ ⌊β⌋₊) {c : ℝ} (hc : 0 < c)
    (hlc : 0 < (P.leadingCoeff : ℝ)) (X : ℝ) [Fact (2 ≤ X)]
    (hL0 : 0 ≤ plawL β P.natDegree X) (hH2 : 2 ≤ innerH β P.natDegree X)
    (hwh : 2 * innerW β P.natDegree X + 1 ≤ innerLen β P.natDegree X)
    (μ : ℝ) (ps : Bool) (b l j : ℕ) (zz : ℕ → ℤ)
    -- the smoothed resonance
    {T C : ℕ} (hT : 1 ≤ T) (hTH : (T : ℝ) ≤ innerH β P.natDegree X ^ C) (hC1 : 1 ≤ C)
    (Aχ : ℕ → (Fin P.natDegree × Fin (dimP β - 1) →
      Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1) ×
        Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1)) → ℂ)
    (hA1 : ∀ r j, ‖Aχ r j‖ ≤ 1)
    (hχt : ∀ n, ‖rmomCT β P.natDegree T
      (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X)) Aχ n‖ ≤ 1)
    {C' c' : ℝ} (hC' : 0 ≤ C')
    (hεχ : plawMean ps X (fun n => ‖plltChi (resonanceD β) zz l n - rmomCT β P.natDegree T
      (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X)) Aχ n‖) ≤
        C' * innerH β P.natDegree X ^ (-c'))
    -- the digit readouts
    {Ar : ℝ} {Ar' : ℕ} (hAr : Ar ≤ Ar') (coefF : ℕ → (Fin (dimP β) → ℤ) → ℂ)
    (hcoef : ∀ i ∈ Ico (innerW β P.natDegree X)
        (innerLen β P.natDegree X - innerW β P.natDegree X),
      ∑ k ∈ torusBox ⌈innerH β P.natDegree X ^ Ar⌉₊, ‖coefF i k‖ ≤
          innerH β P.natDegree X ^ Ar ∧
      (∀ q, ‖trigEval β ⌈innerH β P.natDegree X ^ Ar⌉₊ (coefF i) q‖ ≤ ⌊β⌋₊) ∧
      plawMean ps X (fun n => ‖((a (intEval P n + b).toNat i : ℕ) : ℂ) -
        trigEval β ⌈innerH β P.natDegree X ^ Ar⌉₊ (coefF i)
          (torPt β (i + 2 * innerU β P.natDegree X) (((intEval P n + b : ℤ) : ℝ) / c))‖) ≤
        C' * innerH β P.natDegree X ^ (-c') ∧
      IntegrableOn (fun x : ℝ => ‖((digitAt β x i : ℕ) : ℂ) -
        trigEval β ⌈innerH β P.natDegree X ^ Ar⌉₊ (coefF i)
          (torPt β (i + 2 * innerU β P.natDegree X) x)‖)
        (Set.Ico 0 (β ^ innerLen β P.natDegree X)) ∧
      modelMean β (innerLen β P.natDegree X) (fun x => ‖((digitAt β x i : ℕ) : ℂ) -
        trigEval β ⌈innerH β P.natDegree X ^ Ar⌉₊ (coefF i)
          (torPt β (i + 2 * innerU β P.natDegree X) x)‖) ≤
        C' * innerH β P.natDegree X ^ (-c'))
    -- the phase bounds
    {Ci : ℝ} (hCi1 : 1 ≤ Ci)
    (hI : ∀ (j K : ℕ) (ℓ : Fin j → ℕ) (k : Fin j → Fin (dimP β) → ℤ) (ℓlo ℓhi : ℕ),
      1 ≤ j → 1 ≤ K → (∀ ν p, |k ν p| ≤ (K : ℤ)) → (∀ ν, ℓlo ≤ ℓ ν ∧ ℓ ν ≤ ℓhi) →
      |∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹| ≤ Ci * j * K * (β ^ ℓlo)⁻¹ ∧
      (∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹ ≠ 0 →
        (β ^ ℓhi)⁻¹ ≤ Ci * ((j : ℝ) * K) ^ (dimP β - 1) *
          |∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹|))
    {N' : ℕ} {C₂ c₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hII : ∀ (T₁ : ℕ) (q : ℤ) (k : Fin (dimP β - 1) → ℤ) (lam : ℝ) (Q : Polynomial ℝ),
      1 ≤ T₁ → (T₁ : ℝ) ≤ innerH β P.natDegree X ^ N' →
      (∀ p, (|k p| : ℝ) ≤ innerH β P.natDegree X ^ N') →
      (β ^ innerLen β P.natDegree X)⁻¹ * β ^ innerW β P.natDegree X *
          (innerH β P.natDegree X ^ N')⁻¹ ≤ |lam| →
      |lam| ≤ (β ^ innerW β P.natDegree X)⁻¹ * innerH β P.natDegree X ^ N' →
      Q.natDegree ≤ P.natDegree →
      Q.coeff P.natDegree = lam + ((∑ p, (k p : ℝ) * β ^ ((p : ℕ) + 1)) + q) / T₁ →
      ‖plawExpect ps X (fun n => e (Q.eval (n : ℝ)))‖ ≤
        C₂ * Real.exp (-c₂ * innerW β P.natDegree X))
    (hN'C : C + (20 * C + P.natDegree * (dimP β - 1) + 1) + (Ar' + 1) + 3 +
      (1 + (Ar' + 1)) * (dimP β - 1) ≤ N')
    (hjH : (j : ℝ) ≤ innerH β P.natDegree X)
    (hc1 : Ci * (P.leadingCoeff : ℝ) / c ≤ innerH β P.natDegree X)
    (hc2 : c * Ci / ((P.leadingCoeff : ℝ) * β) ≤ innerH β P.natDegree X) :
    ‖plawExpect ps X (fun n => plltChi (resonanceD β) zz l n *
        (((plltInnerSum β P.natDegree X a (intEval P n + b) - μ * plawL β P.natDegree X : ℝ) :
          ℂ)) ^ j) -
      plawExpect ps X (plltChi (resonanceD β) zz l) *
        (((β ^ innerLen β P.natDegree X)⁻¹ * ∫ x in Set.Ico 0 (β ^ innerLen β P.natDegree X),
          (innerModelSum β (innerLen β P.natDegree X) (innerW β P.natDegree X) x -
            μ * plawL β P.natDegree X) ^ j : ℝ) : ℂ)‖ ≤
      (plawL β P.natDegree X + 2) ^ j *
          ((β + |μ| * plawL β P.natDegree X + 1) ^ j *
              (2 * (C' * innerH β P.natDegree X ^ (-c')) +
                j * (C' * innerH β P.natDegree X ^ (-c')) +
                j * (C' * innerH β P.natDegree X ^ (-c'))) +
            (innerH β P.natDegree X ^ Ar' + |μ| * plawL β P.natDegree X) ^ j *
              (innerH β P.natDegree X ^ (C + 2 * (20 * C + P.natDegree * (dimP β - 1) + 1) *
                  (P.natDegree * (dimP β - 1))) *
                  (C₂ * Real.exp (-c₂ * innerW β P.natDegree X)) +
                Ci * innerH β P.natDegree X ^ (2 + (1 + (Ar' + 1)) * (dimP β - 1)) *
                  (β ^ innerW β P.natDegree X)⁻¹ / Real.pi)) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set u := innerU β P.natDegree X with hu
  set w := innerW β P.natDegree X with hw
  set h := innerLen β P.natDegree X with hh
  set L := plawL β P.natDegree X with hL
  set K := ⌈innerH β P.natDegree X ^ Ar⌉₊ with hK
  have hH1 : 1 ≤ innerH β P.natDegree X := by linarith
  have hH0 : 0 < innerH β P.natDegree X := by linarith
  have hHu : innerH β P.natDegree X = β ^ u := rfl
  have hHc0 : 0 ≤ innerH β P.natDegree X ^ (-c') := Real.rpow_nonneg hH0.le _
  have hεr0 : 0 ≤ C' * innerH β P.natDegree X ^ (-c') := mul_nonneg hC' hHc0
  have hHAr : innerH β P.natDegree X ^ Ar ≤ innerH β P.natDegree X ^ Ar' := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH1 hAr
  have hHAr0 : 0 < innerH β P.natDegree X ^ Ar := Real.rpow_pos_of_pos hH0 _
  -- the sizes `K`, `K_F`, `T`
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hHAr0).ne'
  have hKH : (K : ℝ) ≤ innerH β P.natDegree X ^ (Ar' + 1) := by
    have h1 : (K : ℝ) ≤ innerH β P.natDegree X ^ Ar + 1 := (Nat.ceil_lt_add_one hHAr0.le).le
    have h2 : 1 ≤ innerH β P.natDegree X ^ Ar' := one_le_pow₀ hH1
    rw [pow_succ]
    nlinarith
  have hKF1 : (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) : ℝ) + 1 ≤
      innerH β P.natDegree X ^ (20 * C + P.natDegree * (dimP β - 1) + 1) := by
    have h1 : (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) : ℝ) ≤
        innerH β P.natDegree X ^ (20 * C + P.natDegree * (dimP β - 1)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : innerH β P.natDegree X ≤
        innerH β P.natDegree X ^ (20 * C + P.natDegree * (dimP β - 1)) := by
      calc innerH β P.natDegree X = innerH β P.natDegree X ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hH1 (by omega)
    rw [pow_succ]
    nlinarith
  have hHN : ∀ e : ℕ, e ≤ N' → innerH β P.natDegree X ^ e ≤ innerH β P.natDegree X ^ N' :=
    fun e he => pow_le_pow_right₀ hH1 he
  have hKFN : (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) : ℝ) ≤
      innerH β P.natDegree X ^ N' := by
    have : (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) : ℝ) ≤
        innerH β P.natDegree X ^ (20 * C + P.natDegree * (dimP β - 1) + 1) := by linarith
    exact this.trans (hHN _ (by omega))
  have hTN : (T : ℝ) ≤ innerH β P.natDegree X ^ N' := hTH.trans (hHN _ (by omega))
  -- the number of table modes
  have hNH : (T : ℝ) * (Fintype.card (Fin P.natDegree × Fin (dimP β - 1) →
      Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1) ×
        Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1)) : ℝ) ≤
      innerH β P.natDegree X ^ (C + 2 * (20 * C + P.natDegree * (dimP β - 1) + 1) *
        (P.natDegree * (dimP β - 1))) := by
    have hNc : (Fintype.card (Fin P.natDegree × Fin (dimP β - 1) →
        Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1) ×
          Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1)) : ℝ) =
        (((rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) : ℝ) + 1) *
          ((rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) : ℝ) + 1)) ^
            (P.natDegree * (dimP β - 1)) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      push_cast
      rfl
    have h1 : (Fintype.card (Fin P.natDegree × Fin (dimP β - 1) →
        Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1) ×
          Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1)) : ℝ) ≤
        innerH β P.natDegree X ^ (2 * (20 * C + P.natDegree * (dimP β - 1) + 1) *
          (P.natDegree * (dimP β - 1))) := by
      rw [hNc]
      calc _ ≤ (innerH β P.natDegree X ^ (20 * C + P.natDegree * (dimP β - 1) + 1) *
            innerH β P.natDegree X ^ (20 * C + P.natDegree * (dimP β - 1) + 1)) ^
              (P.natDegree * (dimP β - 1)) :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul hKF1 hKF1 (by positivity) (by positivity)) _
        _ = _ := by
            rw [← pow_add, ← pow_mul]
            congr 1
            ring
    rw [pow_add]
    exact mul_le_mul hTH h1 (Nat.cast_nonneg _) (by positivity)
  -- the mode bound `η`
  have hHE2 : 0 ≤ innerH β P.natDegree X ^ (2 + (1 + (Ar' + 1)) * (dimP β - 1)) := by
    positivity
  have hη0 : 0 ≤ (T : ℝ) * (Fintype.card (Fin P.natDegree × Fin (dimP β - 1) →
      Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1) ×
        Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1)) : ℝ) *
        (C₂ * Real.exp (-c₂ * w)) +
      Ci * innerH β P.natDegree X ^ (2 + (1 + (Ar' + 1)) * (dimP β - 1)) * (β ^ w)⁻¹ /
        Real.pi := by
    have h1 : 0 ≤ (T : ℝ) * (Fintype.card (Fin P.natDegree × Fin (dimP β - 1) →
      Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1) ×
        Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1)) : ℝ) *
        (C₂ * Real.exp (-c₂ * w)) :=
      mul_nonneg (by positivity) (mul_nonneg hC₂ (Real.exp_pos _).le)
    have h2 : 0 ≤ Ci * innerH β P.natDegree X ^ (2 + (1 + (Ar' + 1)) * (dimP β - 1)) *
        (β ^ w)⁻¹ / Real.pi := by
      have : 0 ≤ Ci := by linarith
      positivity
    linarith
  have hmode := rmom_hmode (β := β) hβ hT hPint hP1 rfl Aχ hA1 b hc hlc ps X hH1 hHu hwh
    hCi1 hI hII hTN hKFN hK1 hjH hKH hc1 hc2 (by omega) (by omega)
  have hcore := rmom_moment_core hP a ha b (c := c) ps X (u := u) (w := w) (h := h) (K := K)
    μ L (resonanceD β) zz l Aχ hχt hεχ hεr0 hHAr0.le hη0 coefF hcoef
    (j := j) (fun ℓ hℓ => hmode ℓ hℓ) hwh
  refine hcore.trans ?_
  -- comparison with the absorbed form
  have hcardI : (((Ico w (h - w)).card : ℝ) + 1) ≤ L + 2 := by
    have h1 : (Ico w (h - w)).card ≤ h := by rw [Nat.card_Ico]; omega
    have h2 : (h : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL0).le
    have : ((Ico w (h - w)).card : ℝ) ≤ h := by exact_mod_cast h1
    linarith
  have hB : max (max (⌊β⌋₊ : ℝ) |μ * L|) 1 ≤ β + |μ| * L + 1 := by
    have h1 : (⌊β⌋₊ : ℝ) ≤ β := Nat.floor_le hβ0.le
    have h2 : |μ * L| = |μ| * L := by rw [abs_mul, abs_of_nonneg hL0]
    have h3 : 0 ≤ |μ| * L := mul_nonneg (abs_nonneg _) hL0
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have hMass : innerH β P.natDegree X ^ Ar + |μ * L| ≤
      innerH β P.natDegree X ^ Ar' + |μ| * L := by
    rw [abs_mul, abs_of_nonneg hL0]; linarith
  have hη' : (T : ℝ) * (Fintype.card (Fin P.natDegree × Fin (dimP β - 1) →
      Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1) ×
        Fin (rmomKF C (P.natDegree * (dimP β - 1)) (innerH β P.natDegree X) + 1)) : ℝ) *
        (C₂ * Real.exp (-c₂ * w)) +
      Ci * innerH β P.natDegree X ^ (2 + (1 + (Ar' + 1)) * (dimP β - 1)) * (β ^ w)⁻¹ /
        Real.pi ≤
      innerH β P.natDegree X ^ (C + 2 * (20 * C + P.natDegree * (dimP β - 1) + 1) *
          (P.natDegree * (dimP β - 1))) * (C₂ * Real.exp (-c₂ * w)) +
        Ci * innerH β P.natDegree X ^ (2 + (1 + (Ar' + 1)) * (dimP β - 1)) * (β ^ w)⁻¹ /
          Real.pi := by
    have : 0 ≤ C₂ * Real.exp (-c₂ * w) := mul_nonneg hC₂ (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right hNH this
    linarith
  have hS0 : 0 ≤ 2 * (C' * innerH β P.natDegree X ^ (-c')) +
      j * (C' * innerH β P.natDegree X ^ (-c')) + j * (C' * innerH β P.natDegree X ^ (-c')) := by
    positivity
  have hB0 : 0 ≤ max (max (⌊β⌋₊ : ℝ) |μ * L|) 1 := le_trans zero_le_one (le_max_right _ _)
  have hM0 : 0 ≤ innerH β P.natDegree X ^ Ar + |μ * L| := by positivity
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hcardI j) (add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB0 hB j) hS0)
    (mul_le_mul (pow_le_pow_left₀ hM0 hMass j) hη' hη0 (by positivity))) (by positivity)
    (by positivity)

end GelfondSarnak.LocalLaws
