import GelfondSarnak.AutomaticOrbits.OrbitPowerInterfaces
import GelfondSarnak.AutomaticOrbits.OrbitPowerGRH

/-!
# The twisted growing-cylinder estimate at fixed levels

The proof of `orbitCoreLevel_of` (module `OrbitCoreLevel`), with the interval `[m₁, m₂]`
replaced by a progression cut of modulus `m` and the weight `u(n)` by `u(n) e(Q₀(n))`,
`deg Q₀ ≤ k`:

1. bad residues (`b:z1-cylinder`, `b:z1-pull`) and 3. two-ends exceptions: unchanged, as
   `|u(n) e(Q₀(n))| ≤ 1`;
2. Proposition `b:z1-comparison` with twist degree `k` on each class modulo `R₀` inside the cut
   (`OrbitPowerG.cmp_cut_sum`, factor `R₀ m`);
4. the progression-interval sums by Lemma `a:polynomial-twist` (`OrbitPowerG.grh_cut_sum`,
   factor `m`).

* `orbitPowerLevel_of (hC : ZOneComparisonStatement) (hTE : TwoEndsShiftStatement) :
  OrbitPowerLevelStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace OrbitPowerL

/-- The final count of constants in `orbitPowerLevel_of`. -/
theorem power_final_bound {t' : ℕ} (Q l : Fin t' → ℕ) (hQ1 : ∀ c, (1 : ℝ) ≤ Q c) {X : ℝ}
    (hX0 : 0 < X) (s : ℕ) (cst Kc KT δT : Fin t' → ℝ) (hcst : ∀ c, 0 < cst c)
    (hKc : ∀ c, 0 ≤ Kc c) (hKT : ∀ c, 0 < KT c) {β : ℝ} (hβδ : ∀ c, β ≤ δT c)
    {PTc d C₀ CG KP PiR mR γ η₀ N Icard Rs R₀ Kmax A : ℝ} (hPTc0 : 0 ≤ PTc) (hd0 : 0 ≤ d)
    (hCG : 0 < CG) (hKP0 : 0 ≤ KP) (hPiR0 : 0 ≤ PiR) (hmR1 : 1 ≤ mR) (hγ1 : γ ≤ 1)
    (hN0 : 0 ≤ N) (hNX : N ≤ X) (_hIcard0 : 0 ≤ Icard) (hIcard : Icard ≤ PTc * (KP * PiR))
    (hRs0 : 0 ≤ Rs) (hRsR : Rs ≤ d * PiR * (KP * PiR)) (hR₀R : R₀ = d * PiR)
    (hKmax : ∀ c, cst c * (Kc c + 1) + 2 + 2 * PTc * KT c ≤ Kmax) (hKmax0 : 0 ≤ Kmax)
    (hAeq : A = Kmax + PTc * d * max C₀ 0 + PTc * KP ^ 2 * d * CG) {a1 a2 a3 a4 : ℝ}
    (h1 : a1 ≤ ∑ c, (cst c * (Kc c + 1) * X * ((Q c : ℝ) ^ l c) ^ (-β) + 2 * (Q c : ℝ) ^ l c))
    (h2 : a2 ≤ PTc * ((R₀ * mR) * (C₀ * X ^ (1 - η₀))))
    (h3 : a3 ≤ PTc * ∑ c, 2 * (KT c * (X * (Q c : ℝ) ^ (-(δT c * l c)) +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹) + (Q c : ℝ) ^ l c)))
    (h4 : a4 ≤ (Icard * (Rs * mR)) * (CG * N ^ (1 - γ))) :
    a1 + a2 + a3 + a4 ≤ A * (mR * (PiR ^ 3 * X ^ (1 - γ) + PiR * X ^ (1 - η₀)) +
      ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹))) := by
  have hNγ : N ^ (1 - γ) ≤ X ^ (1 - γ) := Real.rpow_le_rpow hN0 hNX (by linarith)
  have hB4' : (Icard * Rs) * (CG * N ^ (1 - γ)) ≤
      PTc * KP ^ 2 * d * CG * (PiR ^ 3 * X ^ (1 - γ)) := by
    have h1' : (Icard * Rs) ≤ (PTc * (KP * PiR)) * (d * PiR * (KP * PiR)) :=
      mul_le_mul hIcard hRsR hRs0 (mul_nonneg hPTc0 (mul_nonneg hKP0 hPiR0))
    have h2' : CG * N ^ (1 - γ) ≤ CG * X ^ (1 - γ) := mul_le_mul_of_nonneg_left hNγ hCG.le
    calc (Icard * Rs) * (CG * N ^ (1 - γ))
        ≤ ((PTc * (KP * PiR)) * (d * PiR * (KP * PiR))) * (CG * X ^ (1 - γ)) :=
          mul_le_mul h1' h2' (mul_nonneg hCG.le (Real.rpow_nonneg hN0 _))
            (mul_nonneg (mul_nonneg hPTc0 (mul_nonneg hKP0 hPiR0))
              (mul_nonneg (mul_nonneg hd0 hPiR0) (mul_nonneg hKP0 hPiR0)))
      _ = PTc * KP ^ 2 * d * CG * (PiR ^ 3 * X ^ (1 - γ)) := by ring
  have hB4 : (Icard * (Rs * mR)) * (CG * N ^ (1 - γ)) ≤
      PTc * KP ^ 2 * d * CG * (mR * (PiR ^ 3 * X ^ (1 - γ))) := by
    have e1 : (Icard * (Rs * mR)) * (CG * N ^ (1 - γ)) =
        mR * ((Icard * Rs) * (CG * N ^ (1 - γ))) := by ring
    have e2 : PTc * KP ^ 2 * d * CG * (mR * (PiR ^ 3 * X ^ (1 - γ))) =
        mR * (PTc * KP ^ 2 * d * CG * (PiR ^ 3 * X ^ (1 - γ))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hB4' (by linarith)
  have hB2 : PTc * ((R₀ * mR) * (C₀ * X ^ (1 - η₀))) ≤
      PTc * d * max C₀ 0 * (mR * (PiR * X ^ (1 - η₀))) := by
    rw [hR₀R]
    have : C₀ * X ^ (1 - η₀) ≤ max C₀ 0 * X ^ (1 - η₀) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _)
    have h0 : 0 ≤ PTc * (d * PiR * mR) :=
      mul_nonneg hPTc0 (mul_nonneg (mul_nonneg hd0 hPiR0) (by linarith))
    calc PTc * ((d * PiR * mR) * (C₀ * X ^ (1 - η₀))) =
          PTc * (d * PiR * mR) * (C₀ * X ^ (1 - η₀)) := by ring
      _ ≤ PTc * (d * PiR * mR) * (max C₀ 0 * X ^ (1 - η₀)) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have hE0 : ∀ c, 0 ≤ X * ((Q c : ℝ) ^ l c) ^ (-β) := fun c =>
    mul_nonneg hX0.le (Real.rpow_nonneg (pow_nonneg (by linarith [hQ1 c]) _) _)
  have hF0 : ∀ c, 0 ≤ (Q c : ℝ) ^ l c := fun c => pow_nonneg (by linarith [hQ1 c]) _
  have hG0 : ∀ c, 0 ≤ X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹) := fun c =>
    mul_nonneg hX0.le (Real.rpow_nonneg (div_nonneg (hF0 c) hX0.le) _)
  have hB3 : PTc * ∑ c, 2 * (KT c * (X * (Q c : ℝ) ^ (-(δT c * l c)) +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹) + (Q c : ℝ) ^ l c)) ≤
      ∑ c, 2 * PTc * KT c * (X * ((Q c : ℝ) ^ l c) ^ (-β) +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹) + (Q c : ℝ) ^ l c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1' : X * (Q c : ℝ) ^ (-(δT c * l c)) ≤ X * ((Q c : ℝ) ^ l c) ^ (-β) :=
      mul_le_mul_of_nonneg_left (OrbitCoreL.rpow_neg_le_of_le (hQ1 c) (l c) (hβδ c)) hX0.le
    have hk : 0 ≤ 2 * PTc * KT c := mul_nonneg (mul_nonneg (by norm_num) hPTc0) (hKT c).le
    calc PTc * (2 * (KT c * (X * (Q c : ℝ) ^ (-(δT c * l c)) +
          X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹) + (Q c : ℝ) ^ l c)))
        = 2 * PTc * KT c * (X * (Q c : ℝ) ^ (-(δT c * l c)) +
          X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹) + (Q c : ℝ) ^ l c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hk
  have hper : ∀ c, (cst c * (Kc c + 1) * X * ((Q c : ℝ) ^ l c) ^ (-β) + 2 * (Q c : ℝ) ^ l c) +
      2 * PTc * KT c * (X * ((Q c : ℝ) ^ l c) ^ (-β) +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹) + (Q c : ℝ) ^ l c) ≤
      Kmax * (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹)) := fun c => by
    have hk := hKmax c
    have h0 : 0 ≤ cst c * (Kc c + 1) := mul_nonneg (hcst c).le (by linarith [hKc c])
    have h1' : 0 ≤ 2 * PTc * KT c := mul_nonneg (mul_nonneg (by norm_num) hPTc0) (hKT c).le
    have e1 : cst c * (Kc c + 1) + 2 * PTc * KT c ≤ Kmax := by linarith
    have e2 : 2 + 2 * PTc * KT c ≤ Kmax := by linarith
    have e3 : 2 * PTc * KT c ≤ Kmax := by linarith
    have f1 := mul_le_mul_of_nonneg_right e1 (hE0 c)
    have f2 := mul_le_mul_of_nonneg_right e2 (hF0 c)
    have f3 := mul_le_mul_of_nonneg_right e3 (hG0 c)
    have hEX : cst c * (Kc c + 1) * X * ((Q c : ℝ) ^ l c) ^ (-β) =
        cst c * (Kc c + 1) * (X * ((Q c : ℝ) ^ l c) ^ (-β)) := by ring
    rw [hEX]
    linarith
  have hsumc : ∑ c, (cst c * (Kc c + 1) * X * ((Q c : ℝ) ^ l c) ^ (-β) + 2 * (Q c : ℝ) ^ l c) +
      ∑ c, 2 * PTc * KT c * (X * ((Q c : ℝ) ^ l c) ^ (-β) +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹) + (Q c : ℝ) ^ l c) ≤
      Kmax * ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hper c
  have hS0 : 0 ≤ ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
      X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹)) :=
    Finset.sum_nonneg fun c _ => add_nonneg (add_nonneg (hE0 c) (hF0 c)) (hG0 c)
  have hP3 : 0 ≤ mR * (PiR ^ 3 * X ^ (1 - γ)) :=
    mul_nonneg (by linarith) (mul_nonneg (pow_nonneg hPiR0 3) (Real.rpow_nonneg hX0.le _))
  have hP1 : 0 ≤ mR * (PiR * X ^ (1 - η₀)) :=
    mul_nonneg (by linarith) (mul_nonneg hPiR0 (Real.rpow_nonneg hX0.le _))
  have hC1 : 0 ≤ PTc * d * max C₀ 0 := mul_nonneg (mul_nonneg hPTc0 hd0) (le_max_right _ _)
  have hC2 : 0 ≤ PTc * KP ^ 2 * d * CG :=
    mul_nonneg (mul_nonneg (mul_nonneg hPTc0 (pow_nonneg hKP0 2)) hd0) hCG.le
  have hA1 : Kmax ≤ A := by rw [hAeq]; linarith
  have hA2 : PTc * d * max C₀ 0 ≤ A := by rw [hAeq]; linarith
  have hA3 : PTc * KP ^ 2 * d * CG ≤ A := by rw [hAeq]; linarith
  have hT3' := h3.trans hB3
  have hT4' := h4.trans hB4
  have hT2' := h2.trans hB2
  have k1 := mul_le_mul_of_nonneg_right hA1 hS0
  have k2 := mul_le_mul_of_nonneg_right hA2 hP1
  have k3 := mul_le_mul_of_nonneg_right hA3 hP3
  have hfin : A * (mR * (PiR ^ 3 * X ^ (1 - γ) + PiR * X ^ (1 - η₀)) +
      ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹))) =
      A * (mR * (PiR ^ 3 * X ^ (1 - γ))) + A * (mR * (PiR * X ^ (1 - η₀))) +
      A * ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
        X * ((Q c : ℝ) ^ l c / X) ^ ((s : ℝ)⁻¹)) := by ring
  rw [hfin]
  linarith

end OrbitPowerL

open OrbitCoreL OrbitCoreT OrbitCoreG OrbitPowerG OrbitPowerL in
/-- Paper: the twisted growing-cylinder bound at fixed levels (proof of
`thm:automatic-orbit` with progressions and twists), from Proposition `b:z1-comparison` and the
two-ends approximation (§`b:two-ends`). -/
theorem orbitPowerLevel_of (hC : ZOneComparisonStatement) (hTE : TwoEndsShiftStatement) :
    OrbitPowerLevelStatement := by
  intro t t' Q hQ hind S _ _ M o hzero P hP hdeg hPn Cb hCb k
  have hlc : 0 < P.leadingCoeff := cfOrb_leading_pos hdeg hPn
  have hQ0 : ∀ c, 0 < Q c := fun c => by have := hQ c; omega
  have hQ1 : ∀ c, (1 : ℝ) ≤ Q c := fun c => by exact_mod_cast (hQ0 c)
  -- the transformation automata and their frames
  let Tr : ∀ c, Automaton (Q c) (S c → S c) := fun c => transAut (M c)
  let Fr : ∀ c, ResetFrame (Tr c) := fun c => (Tr c).resetFrame (hQ0 c)
  -- Proposition `b:z1-comparison`
  set B₀ : ℝ := (P.natDegree : ℝ) + (⌈Cb⌉₊ : ℝ) with hB₀def
  have hB₀ : 0 < B₀ := by
    have : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hdeg
    positivity
  obtain ⟨η₀, C₀, hη₀, hcmp⟩ :=
    hC.1 t' Q hQ hind (fun c => S c → S c) Tr Fr P hP hdeg hlc B₀ hB₀ k
  -- the two-ends approximation for every class
  have hte := fun c => hTE (Q c) (hQ c) (S c → S c) (Tr c) (Fr c) P hP hdeg hlc Cb hCb
  choose RT δT KT hδT hRT hTEb using hte
  have hKT : ∀ c, 0 < KT c := fun c => by
    have h1 := (hRT c 0).1
    have h2 := (hRT c 0).2
    have : (1 : ℝ) ≤ RT c 0 := by exact_mod_cast h1
    simp only [pow_zero, mul_one] at h2
    linarith
  -- Lemma `b:z1-cylinder` for every class
  have hcyl := fun c => cylinder_vector (hQ c) (M c) (o c) (hzero c)
  choose εc Kc hεc hεc1 hKc hcylb using hcyl
  -- Lemma `b:z1-pull` for every class
  have hint : IntegerValuedOnPositive P := fun n _ => by
    obtain ⟨z, hz⟩ := hP n
    exact ⟨z, hz.symm⟩
  have hpull := fun c => rational_polynomial_shifted_pullback P hint hdeg (Q c) (hQ c) (εc c)
    (hεc c)
  choose den hden sav cst hsav hcst hpullb using hpull
  -- periodicity of the residues and the GRH estimate
  obtain ⟨d, hd, hdper⟩ := PrimeLevel.polynomial_residue_periodic P hP
  obtain ⟨CG, hCG, hgrh⟩ := grh_cut_sum k
  -- the finite value sets and the exponent
  set PT := Fintype.piFinset (fun c => sharpVals (o c)) with hPTdef
  obtain ⟨β, hβ, -, hβle⟩ := exists_pos_le (fun c => min (δT c) (sav c))
    (fun c => lt_min (hδT c) (hsav c))
  have hβδ : ∀ c, β ≤ δT c := fun c => (hβle c).trans (min_le_left _ _)
  have hβs : ∀ c, β ≤ sav c := fun c => (hβle c).trans (min_le_right _ _)
  set γ : ℝ := GRH.polynomialExponent k with hγdef
  have hγ : 0 < γ := GRH.polynomialExponent_pos k
  have hγ1 : γ ≤ 1 := by
    have := GRH.polynomialExponent_lt_half k
    simp only [hγdef]
    linarith
  set PTc : ℝ := (PT.card : ℝ) with hPTc
  have hPTc0 : 0 ≤ PTc := Nat.cast_nonneg _
  set Kmax : ℝ := ∑ c, (cst c * (Kc c + 1) + 2 + 2 * PTc * KT c) with hKmax
  have hKmax : ∀ c, cst c * (Kc c + 1) + 2 + 2 * PTc * KT c ≤ Kmax := fun c =>
    Finset.single_le_sum (f := fun c => cst c * (Kc c + 1) + 2 + 2 * PTc * KT c)
      (fun c _ => by have := hcst c; have := hKc c; have := hKT c; positivity) (Finset.mem_univ c)
  have hKmax0 : 0 ≤ Kmax :=
    Finset.sum_nonneg fun c _ => by have := hcst c; have := hKc c; have := hKT c; positivity
  set A : ℝ := Kmax + PTc * d * max C₀ 0 + PTc * (∏ c, KT c) ^ 2 * d * CG with hAdef
  have hA : 0 ≤ A := by
    have : 0 ≤ ∏ c, KT c := Finset.prod_nonneg fun c _ => (hKT c).le
    positivity
  refine ⟨A, γ, η₀, β, hA, hγ, hη₀, hβ, ?_⟩
  intro X hX l hl2 H hH1 hH4 b hb G hG u hu cut hcut Q₀ hQ₀
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set N : ℕ := ⌊X⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hmemI : ∀ n ∈ cut.indices N, 1 ≤ n ∧ n ≤ N := fun n hn =>
    ((mem_cut_indices cut N n).1 hn).1
  have hmR1 : (1 : ℝ) ≤ (cut.modulus : ℝ) := by exact_mod_cast cut.modulus_pos
  set mR : ℝ := (cut.modulus : ℝ) with hmRdef
  -- the cylinder data at the levels `l c`
  have hcl := fun c => hcylb c (l c) H hH1 (hH4 c)
  choose bad hbadsub hbadcard WF hWF using hcl
  -- the two-ends data at the levels `l c`, for every indicator row
  have hbZ : ∀ c, (((b c : ℕ) : ℤ) : ℝ) ≤ Cb * X ^ P.natDegree := fun c => by
    rw [Int.cast_natCast]; exact hb c
  have htl := fun c (v : S c → Fin t → ℂ) => hTEb c X hX (l c) (hl2 c) ((b c : ℕ) : ℤ)
    (Int.natCast_nonneg _) (hbZ c) (indRow (o c) v) (fun φ => norm_indRow_le (o c) v φ)
    (fun φ => indRow_zero (M c) (hQ c) (o c) (hzero c) v φ)
  choose mT JT cT hmT hcT hnormT hexcT using htl
  -- moduli
  set Pi : ℕ := ∏ c, Q c ^ l c with hPidef
  have hPi : 0 < Pi := Finset.prod_pos fun c _ => pow_pos (hQ0 c) _
  set R₀ : ℕ := d * Pi with hR₀def
  have hR₀ : 0 < R₀ := Nat.mul_pos hd hPi
  have : NeZero R₀ := ⟨hR₀.ne'⟩
  -- the objects of the proof
  set y : Fin t' → ℕ → ℕ := fun c n => (intEval P n).toNat + b c with hydef
  set rr : ℕ → Fin t' → ℕ := fun n c => y c n % Q c ^ l c with hrrdef
  set good : ℕ → Prop := fun n => ∀ c, rr n c ∉ bad c with hgooddef
  set Φ : (Fin t' → ℕ) → (∀ c, S c → Fin t → ℂ) → ℂ :=
    fun r v => G (fun c => WF c (r c) (v c)) with hΦdef
  set κ : (∀ c, S c → Fin t → ℂ) → ℕ → ℂ := fun v n => if good n then Φ (rr n) v else 0
    with hκdef
  have hκ1 : ∀ v n, ‖κ v n‖ ≤ 1 := fun v n => by
    simp only [hκdef]
    split_ifs
    · exact hG _
    · simp
  set κZ : (∀ c, S c → Fin t → ℂ) → ZMod R₀ → ℂ := fun v a => κ v (a.val + R₀) with hκZdef
  have hrr : ∀ n, 1 ≤ n → rr n = rr (n % R₀ + R₀) := fun n hn => by
    funext c
    exact toNat_mod_periodic hPn hd hdper hPi
      (Finset.dvd_prod_of_mem (fun c => Q c ^ l c) (Finset.mem_univ c)) (b c) hn
  have hκZ : ∀ v n, 1 ≤ n → κ v n = κZ v (n : ZMod R₀) := fun v n hn => by
    simp only [hκZdef, ZMod.val_natCast]
    simp only [hκdef, hgooddef, ← hrr n hn]
  set Ind : ∀ c, (S c → Fin t → ℂ) → ℕ → ℂ :=
    fun c v n => (Tr c).lsdOutput (hQ c) (indRow (o c) v) (y c n) with hInddef
  set Vs : ∀ c, (S c → Fin t → ℂ) → ℕ → ℂ :=
    fun c v n => autStructuredMean (Fr c) (hQ c) (indRow (o c) v) (y c n) with hVsdef
  set Ap : ∀ c, (S c → Fin t → ℂ) → ℕ → ℂ := fun c v n => ∑ i : Fin (mT c v),
    (if (JT c v i).1 ≤ n ∧ n ≤ (JT c v i).2 then cT c v i (n : ZMod (RT c (l c))) else 0)
    with hApdef
  -- the pointwise decomposition
  have hpt : ∀ n ∈ cut.indices N, ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
      G (fun c (j : Fin H) => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j)) =
      (if good n then 0 else ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
        G (fun c (j : Fin H) => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))) +
      ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) * ∑ v ∈ PT, κ v n * ((∏ c, Ind c (v c) n) - ∏ c, Vs c (v c) n) +
      ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) * ∑ v ∈ PT, κ v n * ((∏ c, Vs c (v c) n) - ∏ c, Ap c (v c) n) +
      ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) * ∑ v ∈ PT, κ v n * ∏ c, Ap c (v c) n := by
    intro n _
    by_cases hg : good n
    · have hwin : (fun c (j : Fin H) => (M c).lsdOutput (hQ c) (o c)
          ((intEval P n).toNat + b c + j)) =
          fun c => WF c (rr n c) (sharp (M c) (hQ c) (o c) (y c n)) := by
        funext c
        exact hWF c (y c n) (hg c)
      have hexp := expand_point_indicators hQ M o (Φ (rr n)) (fun c => y c n)
      have hκg : ∀ v, κ v n = Φ (rr n) v := fun v => by simp only [hκdef, if_pos hg]
      rw [if_pos hg, hwin]
      change ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) * Φ (rr n) (fun c => sharp (M c) (hQ c) (o c) (y c n)) = _
      rw [hexp]
      simp only [hκg]
      rw [zero_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hInddef]
      ring
    · have hκ0 : ∀ v, κ v n = 0 := fun v => by simp only [hκdef, if_neg hg]
      simp only [hκ0, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, if_neg hg]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hmem1 : ∀ n ∈ cut.indices N, 1 ≤ n := fun n hn => (hmemI n hn).1
  have hu1 : ∀ n, ‖((u.value n : ℂ) * eR (Q₀.eval (n : ℝ)))‖ ≤ 1 := fun n => by
    rw [norm_mul, norm_eR_eq_one, mul_one]
    exact GRH.signedWeight_norm_le_one u hu n
  -- (1) bad residues: Lemmas `b:z1-cylinder` and `b:z1-pull`
  have hT1 : ‖∑ n ∈ cut.indices N, (if good n then 0 else ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
        G (fun c (j : Fin H) => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j)))‖ ≤
      ∑ c, (cst c * (Kc c + 1) * X * ((Q c : ℝ) ^ l c) ^ (-β) + 2 * (Q c : ℝ) ^ l c) := by
    have hite : ∀ n, (if good n then (0 : ℂ) else ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
        G (fun c (j : Fin H) => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))) =
        if ¬ good n then ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
        G (fun c (j : Fin H) => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))
        else 0 := fun n => by
      by_cases h : good n <;> simp [h]
    simp only [hite]
    refine (norm_sum_ite_le _ _ _ fun n => ?_).trans ?_
    · rw [norm_mul]
      exact mul_le_one₀ (hu1 n) (norm_nonneg _) (hG _)
    have hsub : (cut.indices N).filter (fun n => ¬ good n) ⊆
        Finset.univ.biUnion (fun c => (Finset.Icc 1 N).filter
          (fun n => ((intEval P n).toNat + b c) % Q c ^ l c ∈ bad c)) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have hn1 := hmem1 n hn.1
      have hnN : n ≤ N := (hmemI n hn.1).2
      simp only [hgooddef, not_forall, not_not] at hn
      obtain ⟨c, hc⟩ := hn.2
      exact Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn1, hnN⟩, hc⟩⟩
    calc (((cut.indices N).filter (fun n => ¬ good n)).card : ℝ)
        ≤ ((Finset.univ.biUnion (fun c => (Finset.Icc 1 N).filter
          (fun n => ((intEval P n).toNat + b c) % Q c ^ l c ∈ bad c))).card : ℝ) :=
          Nat.cast_le.2 (Finset.card_le_card hsub)
      _ ≤ ∑ c, (((Finset.Icc 1 N).filter
          (fun n => ((intEval P n).toNat + b c) % Q c ^ l c ∈ bad c)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ c, (cst c * (Kc c + 1) * X * ((Q c : ℝ) ^ l c) ^ (-β) + 2 * (Q c : ℝ) ^ l c) := by
          refine Finset.sum_le_sum fun c _ => ?_
          refine (bad_count hPn (hpullb c) (l c) (bad c) (Kc c) (hKc c) (hbadcard c) (b c)
            N).trans ?_
          have h1 : ((Q c : ℝ) ^ l c) ^ (-sav c) ≤ ((Q c : ℝ) ^ l c) ^ (-β) :=
            pow_rpow_neg_le (hQ1 c) (l c) (hβs c)
          have h0 : 0 ≤ cst c * (Kc c + 1) := by have := hcst c; have := hKc c; positivity
          have h2 : cst c * (Kc c + 1) * (N : ℝ) ≤ cst c * (Kc c + 1) * X :=
            mul_le_mul_of_nonneg_left hNX h0
          have h3 : 0 ≤ ((Q c : ℝ) ^ l c) ^ (-sav c) := by
            have := hQ1 c; positivity
          have h4 : 0 ≤ cst c * (Kc c + 1) * X := by positivity
          nlinarith
  -- (2) Proposition `b:z1-comparison` on every class modulo `R₀`
  have hbB : ∀ c, (b c : ℝ) ≤ X ^ B₀ := fun c => shift_le_rpow hX P.natDegree (hb c)
  have hT2 : ‖∑ n ∈ cut.indices N, ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
      ∑ v ∈ PT, κ v n * ((∏ c, Ind c (v c) n) - ∏ c, Vs c (v c) n)‖ ≤
      PTc * ((R₀ * mR) * (C₀ * X ^ (1 - η₀))) := by
    have hswap : ∑ n ∈ cut.indices N, ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
        ∑ v ∈ PT, κ v n * ((∏ c, Ind c (v c) n) - ∏ c, Vs c (v c) n) =
        ∑ v ∈ PT, ∑ n ∈ cut.indices N, ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
          (κZ v (n : ZMod R₀) * ((∏ c, Ind c (v c) n) - ∏ c, Vs c (v c) n)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun n hn => ?_
      rw [hκZ v n (hmem1 n hn)]
    rw [hswap]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v ∈ PT, ‖∑ n ∈ cut.indices N, ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
          (κZ v (n : ZMod R₀) * ((∏ c, Ind c (v c) n) - ∏ c, Vs c (v c) n))‖
        ≤ ∑ _v ∈ PT, ((R₀ : ℝ) * mR) * (C₀ * X ^ (1 - η₀)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          exact cmp_cut_sum hQ Fr hPn hcmp X hX b hbB (fun c => indRow (o c) (v c))
            (fun c φ => norm_indRow_le (o c) (v c) φ)
            (fun c φ => indRow_zero (M c) (hQ c) (o c) (hzero c) (v c) φ) u R₀ (κZ v)
            (fun a => hκ1 v _) cut hcut Q₀ hQ₀
      _ = PTc * ((R₀ * mR) * (C₀ * X ^ (1 - η₀))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- (3) the two-ends approximation of every indicator machine
  have hT3 : ‖∑ n ∈ cut.indices N, ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) *
      ∑ v ∈ PT, κ v n * ((∏ c, Vs c (v c) n) - ∏ c, Ap c (v c) n)‖ ≤
      ∑ _v ∈ PT, ∑ c, 2 * (KT c * (X * (Q c : ℝ) ^ (-(δT c * l c)) +
        X * ((Q c : ℝ) ^ l c / X) ^ ((P.natDegree : ℝ)⁻¹) + (Q c : ℝ) ^ l c)) := by
    refine (norm_sum_prod_approx_le (cut.indices N) PT
      (fun n => ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))))
      (fun n v => κ v n) (fun c v n => Vs c (v c) n) (fun c v n => Ap c (v c) n) hu1
      (fun n v => hκ1 v n)
      (fun c v n => (Fr c).norm_paddedWordMean_le (hQ c) _ (indRow (o c) (v c)) 1
        (fun φ => norm_indRow_le _ _ _) _)
      (fun c v n => hnormT c (v c) n)).trans ?_
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun c _ => ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hexcT c (v c))
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    have hn1 := hmem1 n hn.1
    have hnN : n ≤ N := (hmemI n hn.1).2
    refine ⟨Finset.mem_Icc.2 ⟨hn1, hnN⟩, ?_, ?_⟩
    · have := PrimeLevel.intEval_nonneg hPn hn1
      positivity
    · rw [toNat_add_eq hPn hn1]
      exact hn.2
  -- (4) the progression-interval sums: Lemma `a:grh-progression`
  set Rs : ℕ := R₀ * ∏ c, RT c (l c) with hRsdef
  have hRT1 : ∀ c, 1 ≤ RT c (l c) := fun c => (hRT c (l c)).1
  have hRs : 1 ≤ Rs := Nat.mul_pos hR₀ (Finset.prod_pos fun c _ => hRT1 c)
  have hR₀Rs : R₀ ∣ Rs := dvd_mul_right _ _
  have hRTRs : ∀ c, RT c (l c) ∣ Rs := fun c =>
    (Finset.dvd_prod_of_mem (fun c => RT c (l c)) (Finset.mem_univ c)).trans (dvd_mul_left _ _)
  set I := PT.sigma (fun v => (Finset.univ : Finset (∀ c, Fin (mT c (v c))))) with hIdef
  set pp : (Σ v : (∀ c, S c → Fin t → ℂ), ∀ c, Fin (mT c (v c))) → ℕ → Prop :=
    fun x n => ∀ c, (JT c (x.1 c) (x.2 c)).1 ≤ n ∧ n ≤ (JT c (x.1 c) (x.2 c)).2 with hppdef
  set gg : (Σ v : (∀ c, S c → Fin t → ℂ), ∀ c, Fin (mT c (v c))) → ZMod Rs → ℂ :=
    fun x a => κZ x.1 (ZMod.cast a) *
      ∏ c, cT c (x.1 c) (x.2 c) (ZMod.cast a : ZMod (RT c (l c))) with hggdef
  have hident : ∀ n ∈ cut.indices N, ∑ v ∈ PT, κ v n * ∏ c, Ap c (v c) n =
      ∑ x ∈ I, (if pp x n then gg x (n : ZMod Rs) else 0) := by
    intro n hn
    have hn1 := hmem1 n hn
    have h := main_term_identity PT mT JT (fun c v i => cT c v i (n : ZMod (RT c (l c))))
      (fun v => κ v n) n
    simp only [hApdef]
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hppdef, hggdef]
    congr 1
    rw [ZMod.cast_natCast hR₀Rs, ← hκZ x.1 n hn1]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [ZMod.cast_natCast (hRTRs c)]
  have hT4 : ‖∑ n ∈ cut.indices N, ((u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) * ∑ v ∈ PT, κ v n * ∏ c, Ap c (v c) n‖ ≤
      ((I.card : ℝ) * (Rs * mR)) * (CG * (N : ℝ) ^ (1 - γ)) := by
    rw [Finset.sum_congr rfl fun n hn => by rw [hident n hn]]
    refine hgrh I N hN2 Rs hRs pp gg (fun x _ a => ?_) (fun x _ a z w h1 h2 ha hw => ?_) u hu
      Q₀ hQ₀ cut
    · simp only [hggdef]
      rw [norm_mul, norm_prod]
      exact mul_le_one₀ (hκ1 _ _) (Finset.prod_nonneg fun c _ => norm_nonneg _)
        (Finset.prod_le_one₀ (fun c _ => norm_nonneg _) fun c _ => hcT c _ _ _)
    · simp only [hppdef] at ha hw ⊢
      intro c
      exact ⟨(ha c).1.trans h1, h2.trans (hw c).2⟩
  -- the final count of constants
  set PiR : ℝ := ∏ c, (Q c : ℝ) ^ l c with hPiRdef
  have hPiR0 : 0 ≤ PiR := Finset.prod_nonneg fun c _ => by have := hQ1 c; positivity
  have hPiRcast : (Pi : ℝ) = PiR := by simp only [hPidef, hPiRdef]; push_cast; rfl
  have hR₀R : (R₀ : ℝ) = d * PiR := by simp only [hR₀def]; push_cast; rw [hPiRcast]
  set KP : ℝ := ∏ c, KT c with hKPdef
  have hKP0 : 0 ≤ KP := Finset.prod_nonneg fun c _ => (hKT c).le
  have hprodK : ∏ c, (KT c * (Q c : ℝ) ^ l c) = KP * PiR := by
    rw [Finset.prod_mul_distrib]
  have hIcard : (I.card : ℝ) ≤ PTc * (KP * PiR) := by
    have h1 : I.card = ∑ v ∈ PT, ∏ c, mT c (v c) := by
      rw [hIdef, Finset.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_univ, Fintype.card_pi]
      simp only [Fintype.card_fin]
    rw [h1]
    push_cast
    calc ∑ v ∈ PT, ∏ c, (mT c (v c) : ℝ) ≤ ∑ _v ∈ PT, ∏ c, (KT c * (Q c : ℝ) ^ l c) :=
          Finset.sum_le_sum fun v _ => Finset.prod_le_prod₀ (fun c _ => Nat.cast_nonneg _)
            fun c _ => hmT c (v c)
      _ = PTc * (KP * PiR) := by rw [Finset.sum_const, nsmul_eq_mul, hprodK]
  have hRsR : (Rs : ℝ) ≤ d * PiR * (KP * PiR) := by
    simp only [hRsdef]
    push_cast
    rw [hR₀R, ← hprodK]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hPiR0)
    exact Finset.prod_le_prod₀ (fun c _ => Nat.cast_nonneg _) fun c _ => (hRT c (l c)).2
  have hT3e : ∑ _v ∈ PT, ∑ c, 2 * (KT c * (X * (Q c : ℝ) ^ (-(δT c * l c)) +
        X * ((Q c : ℝ) ^ l c / X) ^ ((P.natDegree : ℝ)⁻¹) + (Q c : ℝ) ^ l c)) =
      PTc * ∑ c, 2 * (KT c * (X * (Q c : ℝ) ^ (-(δT c * l c)) +
        X * ((Q c : ℝ) ^ l c / X) ^ ((P.natDegree : ℝ)⁻¹) + (Q c : ℝ) ^ l c)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (norm_add₄_le).trans ?_
  exact power_final_bound Q l hQ1 hX0 P.natDegree cst Kc KT δT hcst hKc hKT hβδ hPTc0
    (Nat.cast_nonneg d) hCG hKP0 hPiR0 hmR1 hγ1 (Nat.cast_nonneg N) hNX (Nat.cast_nonneg _) hIcard
    (Nat.cast_nonneg _) hRsR hR₀R hKmax hKmax0 rfl hT1 hT2 (hT3.trans_eq hT3e) hT4

end GelfondSarnak.AutomaticOrbits
