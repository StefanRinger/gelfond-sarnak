import GelfondSarnak.LocalLaws.MixedLargeQTCount

/-!
# Mixed character bounds, case Q: the slope tests (final theorems)

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q":

"We prove the exclusions on average over the Type II multiplier box and uniformly per Type I
multiplier. … By the congruence estimate, since `Y` and each varied `M` are at least
`N^{K^{11}}`, the exceptional proportion with `β ∈ ℤ` for some test and multiplier is
`O_s(Q^{151} N^{-1/(10^4(s+1)^4)}) = O(Q^{-100})`. On all other tuples (`cllt:jointweight`) for
normalized weights gives discrepancy `O(Q^{-60} + Q^{120} N^{-20K})` in the testing phase as `u`
varies. Summing over `O(Q^{30})` tests and using (`cllt:jointweight`) also on the exceptions
gives total failure mass `O(Q^{-10})` on average."

* `mixedQSlopeMassI_holds : MixedQSlopeMassStatementI` (Type I, uniformly in `m₁`);
* `mixedQSlopeMassII_holds : MixedQSlopeMassStatementII` (Type II, on average over `m₂`).

Proof: for every valid test `τ` (file `MixedLargeQTSum.lean`), the Fejér majorant of length
`A = ⌊Q^{40}/8⌋` and the mean property give failure mass
`(4/A²)(∑_{j,j'} #{y : (j − j')β_τ ∈ ℤ} + A² N^{-20} Y)` (`qt_core`). The diagonal `j = j'` gives
`4/A ≤ 64 Q^{-40}`, the exceptional frequencies give `≤ 4s/Q^{41}` by the congruence estimates
(`qt_countI`, `qt_countII`), and `N^{-20} ≤ Q^{-40}`. There are at most
`n_g H_1 ((2Q^{30}+1) + (2Q^8+1)^2) ≤ 24 H_1 Q^{30}` tests, `H_1 ≤ (s+2)⌈2/ε⌉`. The constant is
`C = 1728 (s+2) ⌈2/ε⌉` (it may depend on `ε`, as in the statement).

Deviations in the proof route (not in the statements): the Fejér length is `A ≈ Q^{40}` instead
of the multiplier `|a| ≤ Q^{120}`, the case threshold is `T'/D₀ ≷ N^{1/8}` instead of
`N^{1/10}`, and the congruence estimate is used with windows `Q^{41}` and threshold
`Q^{41(s(s+1)+1)^2}` (powers of `Q` instead of `N^{-1/(10^4(s+1)^4)}`), with
`ε < 1/(2000 (s+1)^4)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration Polynomial

/-! ## 1. Numerical lemmas -/

/-- The final numerical bound: `4 I (1/A + X/Y + ν) ≤ 1728 H Q^{-10}`. -/
theorem qt_numeric {Q A H X Y I ν ng : ℝ} {s : ℕ} (hQ : 16 * ((s : ℝ) + 1) ≤ Q)
    (hA : Q ^ 40 / 16 ≤ A) (hY : 0 < Y) (hX : X ≤ 4 * s * Y / Q ^ 41) (hν : ν ≤ (Q ^ 40)⁻¹)
    (hI : I ≤ ng * H * ((2 * Q ^ 30 + 1) + (2 * Q ^ 8 + 1) ^ 2)) (hng : ng ≤ 2)
    (hH : 0 ≤ H) (hI0 : 0 ≤ I) :
    4 * I * (1 / A + X / Y + ν) ≤ 1728 * H * (Q ^ 10)⁻¹ := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ40 : 0 < Q ^ 40 := by positivity
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h1 : 1 / A ≤ 16 / Q ^ 40 := by
    rw [div_le_div_iff₀ hA0 hQ40]; linarith
  have h2 : X / Y ≤ 1 / Q ^ 40 := by
    rw [div_le_iff₀ hY]
    calc X ≤ 4 * s * Y / Q ^ 41 := hX
      _ ≤ 1 / Q ^ 40 * Y := by
        rw [div_le_iff₀ (by positivity)]
        have : 4 * (s : ℝ) ≤ Q := by linarith
        have e : 1 / Q ^ 40 * Y * Q ^ 41 = Q * Y := by field_simp
        rw [e]; nlinarith
  have h3 : ν ≤ 1 / Q ^ 40 := by rw [one_div]; exact hν
  have hsum : 1 / A + X / Y + ν ≤ 18 / Q ^ 40 := by
    have : 16 / Q ^ 40 + 1 / Q ^ 40 + 1 / Q ^ 40 = 18 / Q ^ 40 := by ring
    linarith
  have hQ8 : Q ^ 8 ≤ Q ^ 30 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hQ16 : Q ^ 16 ≤ Q ^ 30 := pow_le_pow_right₀ hQ1 (by norm_num)
  have h1Q : 1 ≤ Q ^ 8 := one_le_pow₀ hQ1
  have hpar : (2 * Q ^ 30 + 1) + (2 * Q ^ 8 + 1) ^ 2 ≤ 12 * Q ^ 30 := by
    have e : (2 * Q ^ 8 + 1) ^ 2 = 4 * Q ^ 16 + 4 * Q ^ 8 + 1 := by ring
    rw [e]; nlinarith
  have hI' : I ≤ 24 * H * Q ^ 30 := by
    calc I ≤ ng * H * ((2 * Q ^ 30 + 1) + (2 * Q ^ 8 + 1) ^ 2) := hI
      _ ≤ 2 * H * (12 * Q ^ 30) := by
        have : 0 ≤ (2 * Q ^ 30 + 1) + (2 * Q ^ 8 + 1) ^ 2 := by positivity
        gcongr
      _ = 24 * H * Q ^ 30 := by ring
  calc 4 * I * (1 / A + X / Y + ν) ≤ 4 * I * (18 / Q ^ 40) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 4 * (24 * H * Q ^ 30) * (18 / Q ^ 40) := by gcongr
    _ = 1728 * H * (Q ^ 10)⁻¹ := by
        have e : Q ^ 40 = Q ^ 30 * Q ^ 10 := by ring
        rw [e]; field_simp; ring

/-- `(s − 1)(⌊Y/ℓ⌋ + 1) ≤ 4 s Y/ℓ` for `ℓ = Q^{41} ≤ Y`. -/
theorem qt_XI_le {Q Y s : ℕ} (hQ : 1 ≤ Q) (hY : Q ^ 41 ≤ Y) :
    (((s - 1) * (Y / Q ^ 41 + 1) : ℕ) : ℝ) ≤ 4 * s * Y / (Q : ℝ) ^ 41 := by
  have hℓ : (0 : ℝ) < (Q : ℝ) ^ 41 := by positivity
  have h1 : ((Y / Q ^ 41 : ℕ) : ℝ) ≤ (Y : ℝ) / (Q : ℝ) ^ 41 := by
    have := Nat.cast_div_le (m := Y) (n := Q ^ 41) (α := ℝ)
    simpa using this
  have h2 : (1 : ℝ) ≤ (Y : ℝ) / (Q : ℝ) ^ 41 := by
    rw [le_div_iff₀ hℓ, one_mul]; exact_mod_cast hY
  have h3 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
  push_cast
  calc ((s - 1 : ℕ) : ℝ) * (((Y / Q ^ 41 : ℕ) : ℝ) + 1)
      ≤ s * ((Y : ℝ) / (Q : ℝ) ^ 41 + (Y : ℝ) / (Q : ℝ) ^ 41) := by
        gcongr
    _ = 2 * s * Y / (Q : ℝ) ^ 41 := by ring
    _ ≤ 4 * s * Y / (Q : ℝ) ^ 41 := by
        gcongr
        · norm_num

/-- The Type II pair count over `M Y`: `≤ 4 s M Y/Q^{41}` for `ℓ = Q^{41} ≤ Y`,
`ℓ₂ = Q^{41(u+1)} ≤ M`, `u = (s−1)s`. -/
theorem qt_XII_le {Q M Y s : ℕ} (hQ : 1 ≤ Q) (hY : Q ^ 41 ≤ Y)
    (hM : Q ^ (41 * ((s - 1) * (s - 1 + 1) + 1)) ≤ M) :
    (((Q ^ 41) ^ ((s - 1) * (s - 1 + 1)) * (s * (M / Q ^ (41 * ((s - 1) * (s - 1 + 1) + 1)) + 1)) *
        Y + M * ((s - 1) * (Y / Q ^ 41 + 1)) : ℕ) : ℝ) ≤ 4 * s * ((M : ℝ) * Y) / (Q : ℝ) ^ 41 := by
  set u := (s - 1) * (s - 1 + 1) with hu
  have hℓ : (0 : ℝ) < (Q : ℝ) ^ 41 := by positivity
  have hℓ2 : (0 : ℝ) < (Q : ℝ) ^ (41 * (u + 1)) := by positivity
  have hD : ((Q : ℝ) ^ 41) ^ u * (Q : ℝ) ^ 41 = (Q : ℝ) ^ (41 * (u + 1)) := by
    rw [← pow_mul, ← pow_add]; congr 1
  have h1 : ((M / Q ^ (41 * (u + 1)) : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) ^ (41 * (u + 1)) := by
    have := Nat.cast_div_le (m := M) (n := Q ^ (41 * (u + 1))) (α := ℝ)
    simpa using this
  have h2 : (1 : ℝ) ≤ (M : ℝ) / (Q : ℝ) ^ (41 * (u + 1)) := by
    rw [le_div_iff₀ hℓ2, one_mul]; exact_mod_cast hM
  have hXI := qt_XI_le (s := s) hQ hY
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hA : (((Q ^ 41) ^ u * (s * (M / Q ^ (41 * (u + 1)) + 1)) * Y : ℕ) : ℝ) ≤
      2 * s * ((M : ℝ) * Y) / (Q : ℝ) ^ 41 := by
    push_cast
    calc ((Q : ℝ) ^ 41) ^ u * ((s : ℝ) * (((M / Q ^ (41 * (u + 1)) : ℕ) : ℝ) + 1)) * Y
        ≤ ((Q : ℝ) ^ 41) ^ u * ((s : ℝ) * ((M : ℝ) / (Q : ℝ) ^ (41 * (u + 1)) +
            (M : ℝ) / (Q : ℝ) ^ (41 * (u + 1)))) * Y := by gcongr
      _ = 2 * s * ((M : ℝ) * Y) * (((Q : ℝ) ^ 41) ^ u / (Q : ℝ) ^ (41 * (u + 1))) := by ring
      _ = 2 * s * ((M : ℝ) * Y) / (Q : ℝ) ^ 41 := by
          rw [← hD]; field_simp
  have hB : ((M * ((s - 1) * (Y / Q ^ 41 + 1)) : ℕ) : ℝ) ≤ 2 * s * ((M : ℝ) * Y) / (Q : ℝ) ^ 41 := by
    have h4 : (((s - 1) * (Y / Q ^ 41 + 1) : ℕ) : ℝ) ≤ 2 * s * Y / (Q : ℝ) ^ 41 := by
      have h1' : ((Y / Q ^ 41 : ℕ) : ℝ) ≤ (Y : ℝ) / (Q : ℝ) ^ 41 := by
        have := Nat.cast_div_le (m := Y) (n := Q ^ 41) (α := ℝ)
        simpa using this
      have h2' : (1 : ℝ) ≤ (Y : ℝ) / (Q : ℝ) ^ 41 := by
        rw [le_div_iff₀ hℓ, one_mul]; exact_mod_cast hY
      have h3 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
      push_cast
      calc ((s - 1 : ℕ) : ℝ) * (((Y / Q ^ 41 : ℕ) : ℝ) + 1)
          ≤ s * ((Y : ℝ) / (Q : ℝ) ^ 41 + (Y : ℝ) / (Q : ℝ) ^ 41) := by
            gcongr
        _ = 2 * s * Y / (Q : ℝ) ^ 41 := by ring
    rw [Nat.cast_mul]
    calc (M : ℝ) * (((s - 1) * (Y / Q ^ 41 + 1) : ℕ) : ℝ) ≤ M * (2 * s * Y / (Q : ℝ) ^ 41) :=
          mul_le_mul_of_nonneg_left h4 hM0
      _ = 2 * s * ((M : ℝ) * Y) / (Q : ℝ) ^ 41 := by ring
  rw [Nat.cast_add]
  calc _ ≤ 2 * s * ((M : ℝ) * Y) / (Q : ℝ) ^ 41 + 2 * s * ((M : ℝ) * Y) / (Q : ℝ) ^ 41 :=
        add_le_add hA hB
    _ = 4 * s * ((M : ℝ) * Y) / (Q : ℝ) ^ 41 := by ring

/-- `∑_{j,j' < A} c(j, j') ≤ A Y + A² X` when `c(j, j) ≤ Y` and `c(j, j') ≤ X` for `j ≠ j'`
(with `j, j' < A`). -/
theorem qt_pairsum_bound' (A : ℕ) (c : ℕ → ℕ → ℝ) {X Y : ℝ} (hX : 0 ≤ X)
    (hdiag : ∀ j, j < A → c j j ≤ Y) (hoff : ∀ j j', j < A → j' < A → j ≠ j' → c j j' ≤ X) :
    ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, c j j' ≤ A * Y + (A : ℝ) ^ 2 * X := by
  have hpt : ∀ j ∈ Finset.range A, ∀ j' ∈ Finset.range A,
      c j j' ≤ (if j = j' then Y else 0) + X := by
    intro j hj j' hj'
    rw [Finset.mem_range] at hj hj'
    by_cases h : j = j'
    · subst h; rw [ite_eq_left rfl]; linarith [hdiag j hj]
    · rw [ite_eq_right h, zero_add]; exact hoff j j' hj hj' h
  calc ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, c j j'
      ≤ ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, ((if j = j' then Y else 0) + X) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun j' hj' => hpt j hj j' hj'
    _ = A * Y + (A : ℝ) ^ 2 * X := by
        have e1 : ∀ j ∈ Finset.range A,
            ∑ j' ∈ Finset.range A, ((if j = j' then Y else 0) + X) = Y + A * X := by
          intro j hj
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hj, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
        rw [Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

open Classical in
/-- `qt_core` for a slope vector given as a function equal to `i ↦ Ω(m_v(i))`. -/
theorem qt_core' (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (B₀ : ℕ)
    (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) (q : ℕ) (hq : 2 ≤ q) (ng : ℕ)
    (hng : ng = 1 ∨ ng = 2) (cs : MixedShapeConsts) {ε N : ℝ} (hε : 0 < ε)
    (hsc : MixedQScaleOK q ε N) (hQ2 : 2 ≤ mixedQRadix q ε N) (mv : Fin ng → ℤ) (x : ℤ)
    (Ωf : ℤ → ℤ → Fin (mixedQShapeOf P.natDegree hP1 q hq ng hng cs).ng → ℤ)
    (hΩ : ∀ u y, Ωf u y = fun i => mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u (mv i) y x)
    (U : ℕ) (Gd : Finset ℤ) (W : ℤ → ℤ → ℝ) (hW : ∀ y u, 0 ≤ W y u)
    (hmean : ∀ y ∈ Gd, ∀ γ : ℚ, (γ * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (W y u : ℂ) * eR ((u : ℝ) * γ)) -
        (if γ.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ)) :
    ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
        (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N (Ωf u y)
          then 0 else W y u) ≤
      ∑ τ ∈ qtIdx (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N,
        (if qtValid (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N τ then
          U * (4 / (qtA q ε N : ℝ) ^ 2) * (∑ j ∈ Finset.range (qtA q ε N),
            ∑ j' ∈ Finset.range (qtA q ε N),
              ((Gd.filter (fun y => (((j : ℚ) - j') * qtBeta P B₀ q P.natDegree ε N
                (mixedQShapeOf P.natDegree hP1 q hq ng hng cs).g₀ mv x τ y).den = 1)).card : ℝ) +
            (qtA q ε N : ℝ) ^ 2 * N ^ (-20 : ℝ) * Gd.card)
        else 0) := by
  have e : ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
      (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N (Ωf u y)
        then 0 else W y u) =
      ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
      (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N
          (fun i => mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u (mv i) y x)
        then 0 else W y u) := by
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hΩ u y]
    rfl
  rw [e]
  exact qt_core P hP1 B₀ hB q hq ng hng cs hε hsc hQ2 mv x U Gd W hW hmean

/-- `41 ≤ E`. -/
theorem qtE0_ge_41 (s : ℕ) : 41 ≤ qtE0 s := by
  unfold qtE0
  have : 1 ≤ (s * (s + 1) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-- `Q^n ≤ Y` for `n ≤ E`, `Q^E ≤ N² ≤ Y`. -/
theorem qt_pow_le_of {Q Y n E : ℕ} {N : ℝ} (hQ : 1 ≤ Q) (hn : n ≤ E)
    (hQE : (Q : ℝ) ^ E ≤ N ^ 2) (hY : N ^ 2 ≤ (Y : ℝ)) : Q ^ n ≤ Y := by
  have h1 : (Q : ℝ) ^ n ≤ (Q : ℝ) ^ E :=
    pow_le_pow_right₀ (by exact_mod_cast hQ) hn
  have : ((Q ^ n : ℕ) : ℝ) ≤ (Y : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- `1728 H Q^{-10} ≤ 1728 (s+2)⌈2/ε⌉ Q^{-10}` with `Q^{-10}` as a real power. -/
theorem qt_final_const {q s : ℕ} {ε N : ℝ} (hε : 0 < ε) (hsc : MixedQScaleOK q ε N) :
    1728 * (mixedQH1 q s ε N : ℝ) * (((mixedQRadix q ε N : ℝ)) ^ 10)⁻¹ ≤
      1728 * (((s + 2) * ⌈2 / ε⌉₊ : ℕ) : ℝ) * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ) := by
  have hH : (mixedQH1 q s ε N : ℝ) ≤ (((s + 2) * ⌈2 / ε⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast mixedQ_H1_le hε hsc
  have hQ0 : (0 : ℝ) ≤ (mixedQRadix q ε N : ℝ) := Nat.cast_nonneg _
  rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQ0, Real.rpow_natCast]
  have : 0 ≤ ((mixedQRadix q ε N : ℝ) ^ 10)⁻¹ := by positivity
  gcongr

open Classical in
/-- Paper: `cllt:mixed-tests`, case Q, "Slope and original-offset tests in case Q", Type I:
"We prove the exclusions … uniformly per Type I multiplier. … in Type I fix `m₁, x` and vary
`y'`. … Summing over `O(Q^{30})` tests and using (`cllt:jointweight`) also on the exceptions
gives total failure mass `O(Q^{-10})`." -/
theorem mixedQSlopeMassI_holds : MixedQSlopeMassStatementI := by
  intro P hP1 hlead B₀ hB0 hB q hq cs
  refine ⟨1 / (2000 * ((P.natDegree : ℝ) + 1) ^ 4), by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨N₀, hN₀⟩ := qt_good hP1 hq (abs_nonneg ((qtL0 P B₀ : ℤ) : ℝ)) hε hε1
  refine ⟨1728 * (((P.natDegree + 2) * ⌈2 / ε⌉₊ : ℕ) : ℝ), N₀, ?_⟩
  intro N hN m₁ hm₁ hm₁N Y U hY hU Gd hGd W hW hmean x _ _
  obtain ⟨hsc, hQ16, hQE, hν, hτ1, hτR, hkey⟩ := hN₀ N hN
  have hQ2 : 2 ≤ mixedQRadix q ε N := by omega
  have hQ1 : 1 ≤ mixedQRadix q ε N := by omega
  obtain ⟨hA1, -, hA16, -⟩ := qtA_props hQ2
  have hY41 : mixedQRadix q ε N ^ 41 ≤ Y := qt_pow_le_of hQ1 (qtE0_ge_41 _) hQE hY
  have hYpos : (0 : ℝ) < Y := by
    have : 1 ≤ Y := le_trans (Nat.one_le_pow _ _ (by omega)) hY41
    exact_mod_cast this
  have hUpos : (0 : ℝ) < U := by exact_mod_cast hU
  have hApos : (0 : ℝ) < (qtA q ε N : ℝ) := by exact_mod_cast hA1
  have hν0 : (0 : ℝ) ≤ N ^ (-20 : ℝ) := Real.rpow_nonneg (by linarith [hsc.N_gt]) _
  have hGdc : (Gd.card : ℝ) ≤ Y := by
    have := Finset.card_le_card hGd
    simp only [Int.card_Ico] at this
    have h2 : ((2 * (Y : ℤ) - Y).toNat) = Y := by omega
    rw [h2] at this
    exact_mod_cast this
  have hcm : ((m₁ ^ P.natDegree : ℕ) : ℝ) ≤ N ^ (1 / 1000 : ℝ) := by push_cast; exact hm₁N
  have hkey' : 2 * (mixedQRadix q ε N : ℝ) ^ 78 * P.natDegree * |((qtL0 P B₀ : ℤ) : ℝ)| *
      ((m₁ ^ P.natDegree : ℕ) : ℝ) * ((mixedQRadix q ε N ^ qtE0 P.natDegree : ℕ) : ℝ) <
        N ^ (1 / 8 : ℝ) := by
    have := hkey _ (Nat.cast_nonneg _) hcm
    push_cast at this ⊢
    exact this
  -- the core bound
  have hcore := qt_core' P hP1 B₀ hB q hq 1 (Or.inl rfl) cs hε hsc hQ2 (fun _ => (m₁ : ℤ)) x
    (fun u y _ => mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m₁ y x) (fun u y => rfl)
    U Gd W hW hmean
  set A := qtA q ε N with hAdef
  set Xn : ℕ := (P.natDegree - 1) * (Y / mixedQRadix q ε N ^ 41 + 1) with hXn
  set Bd : ℝ := U * (4 / (A : ℝ) ^ 2) *
    (A * Y + (A : ℝ) ^ 2 * Xn + (A : ℝ) ^ 2 * N ^ (-20 : ℝ) * Y) with hBd
  have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
  have hterm : ∀ τ ∈ qtIdx (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N,
      (if qtValid (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N τ then
        U * (4 / (A : ℝ) ^ 2) * (∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
          ((Gd.filter (fun y => (((j : ℚ) - j') * qtBeta P B₀ q P.natDegree ε N
            (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs).g₀ (fun _ => (m₁ : ℤ)) x τ
              y).den = 1)).card : ℝ) + (A : ℝ) ^ 2 * N ^ (-20 : ℝ) * Gd.card)
      else 0) ≤ Bd := by
    intro τ _
    by_cases hv : qtValid (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N τ
    · rw [ite_eq_left hv, hBd]
      have hpair := qt_pairsum_bound' A (fun j j' => ((Gd.filter (fun y => (((j : ℚ) - j') *
          qtBeta P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs).g₀
            (fun _ => (m₁ : ℤ)) x τ y).den = 1)).card : ℝ)) (Nat.cast_nonneg Xn)
        (fun j _ => le_trans (by exact_mod_cast Finset.card_filter_le _ _) hGdc)
        (fun j j' hj hj' hjj => by
          exact_mod_cast qt_countI P hP1 hlead B₀ hB0 hB q hq cs hε hsc hQ2 hτ1 hτR m₁ hm₁
            hkey' x Y Gd hGd τ hv hj hj' hjj)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : (A : ℝ) ^ 2 * N ^ (-20 : ℝ) * Gd.card ≤ (A : ℝ) ^ 2 * N ^ (-20 : ℝ) * Y := by
        gcongr
      linarith
    · rw [ite_eq_right hv]; exact hBd0
  have hsumτ := (hcore.trans (Finset.sum_le_sum hterm))
  rw [Finset.sum_const, nsmul_eq_mul] at hsumτ
  have hI := qt_idx_card (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N
  have hX := qt_XI_le (s := P.natDegree) hQ1 hY41
  have hnum := qt_numeric (Q := (mixedQRadix q ε N : ℝ)) (A := (A : ℝ))
    (H := (mixedQH1 q P.natDegree ε N : ℝ)) (X := (Xn : ℝ)) (Y := (Y : ℝ))
    (I := ((qtIdx (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N).card : ℝ))
    (ν := N ^ (-20 : ℝ)) (ng := ((1 : ℕ) : ℝ)) (s := P.natDegree)
    (by exact_mod_cast hQ16) hA16 hYpos hX hν hI (by norm_num) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
  calc _ ≤ ((Y : ℝ) * U)⁻¹ *
        (((qtIdx (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsumτ (by positivity)
    _ = 4 * ((qtIdx (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N).card : ℝ) *
        (1 / (A : ℝ) + (Xn : ℝ) / Y + N ^ (-20 : ℝ)) := by
        rw [hBd]; field_simp
    _ ≤ _ := hnum
    _ ≤ _ := qt_final_const hε hsc

/-- `∑_{m ∈ S} ∑_{j, j' < A} c = ∑_{j, j' < A} ∑_{m ∈ S} c`. -/
theorem qt_sum_comm3 (S : Finset ℕ) (A : ℕ) (c : ℕ → ℕ → ℕ → ℝ) :
    ∑ m ∈ S, ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, c m j j' =
      ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, ∑ m ∈ S, c m j j' := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- The Type II bound for one test, summed over the varied multiplier. -/
theorem qt_typeII_tau (A : ℕ) (S : Finset ℕ) (c : ℕ → ℕ → ℕ → ℝ) (g : ℕ → ℝ) {K X Z ν : ℝ}
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hν : 0 ≤ ν)
    (hdiag : ∀ j, j < A → ∑ m ∈ S, c m j j ≤ Z)
    (hoff : ∀ j j', j < A → j' < A → j ≠ j' → ∑ m ∈ S, c m j j' ≤ X)
    (hg : ∑ m ∈ S, g m ≤ Z) :
    ∑ m ∈ S, K * (∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, c m j j' + (A : ℝ) ^ 2 * ν * g m)
      ≤ K * (A * Z + (A : ℝ) ^ 2 * X + (A : ℝ) ^ 2 * ν * Z) := by
  have h1 := qt_pairsum_bound' A (fun j j' => ∑ m ∈ S, c m j j') hX hdiag hoff
  have h2 : (A : ℝ) ^ 2 * ν * ∑ m ∈ S, g m ≤ (A : ℝ) ^ 2 * ν * Z :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, qt_sum_comm3]
  refine mul_le_mul_of_nonneg_left ?_ hK
  linarith

open Classical in
/-- Paper: `cllt:mixed-tests`, case Q, "Slope and original-offset tests in case Q", Type II:
"We prove the exclusions on average over the Type II multiplier box … In Type II fix `m₁, x`
and vary `(m_g, y')`. … Summing over `O(Q^{30})` tests and using (`cllt:jointweight`) also on
the exceptions gives total failure mass `O(Q^{-10})` on average." -/
theorem mixedQSlopeMassII_holds : MixedQSlopeMassStatementII := by
  intro P hP1 hlead B₀ hB0 hB q hq cs
  refine ⟨1 / (2000 * ((P.natDegree : ℝ) + 1) ^ 4), by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨N₀, hN₀⟩ := qt_good hP1 hq (abs_nonneg ((qtL0 P B₀ : ℤ) : ℝ)) hε hε1
  refine ⟨1728 * (((P.natDegree + 2) * ⌈2 / ε⌉₊ : ℕ) : ℝ), N₀, ?_⟩
  intro N hN m₁ M hm₁ hM Y U hY hU Gd hGd W hW hmean x _ _
  obtain ⟨hsc, hQ16, hQE, hν, hτ1, hτR, hkey⟩ := hN₀ N hN
  have hQ2 : 2 ≤ mixedQRadix q ε N := by omega
  have hQ1 : 1 ≤ mixedQRadix q ε N := by omega
  obtain ⟨hA1, -, hA16, -⟩ := qtA_props hQ2
  have hY41 : mixedQRadix q ε N ^ 41 ≤ Y := qt_pow_le_of hQ1 (qtE0_ge_41 _) hQE hY
  have hE2 : 41 * ((P.natDegree - 1) * (P.natDegree - 1 + 1) + 1) ≤ qtE0 P.natDegree := by
    have h0 := qtE0_ge P.natDegree
    have h1 : 0 < P.natDegree * (P.natDegree + 1) := Nat.mul_pos (by omega) (by omega)
    calc 41 * ((P.natDegree - 1) * (P.natDegree - 1 + 1) + 1)
        ≤ 41 * ((P.natDegree - 1) * (P.natDegree - 1 + 1) + 1) *
            (P.natDegree * (P.natDegree + 1)) := Nat.le_mul_of_pos_right _ h1
      _ ≤ qtE0 P.natDegree := by omega
  have hM41 : mixedQRadix q ε N ^ (41 * ((P.natDegree - 1) * (P.natDegree - 1 + 1) + 1)) ≤ M :=
    qt_pow_le_of hQ1 hE2 hQE hM
  have hYpos : (0 : ℝ) < Y := by
    have : 1 ≤ Y := le_trans (Nat.one_le_pow _ _ (by omega)) hY41
    exact_mod_cast this
  have hMpos : (0 : ℝ) < M := by
    have : 1 ≤ M := le_trans (Nat.one_le_pow _ _ (by omega)) hM41
    exact_mod_cast this
  have hUpos : (0 : ℝ) < U := by exact_mod_cast hU
  have hApos : (0 : ℝ) < (qtA q ε N : ℝ) := by exact_mod_cast hA1
  have hν0 : (0 : ℝ) ≤ N ^ (-20 : ℝ) := Real.rpow_nonneg (by linarith [hsc.N_gt]) _
  have hGdc : ∀ m₂, ((Gd m₂).card : ℝ) ≤ Y := by
    intro m₂
    have := Finset.card_le_card (hGd m₂)
    simp only [Int.card_Ico] at this
    have h2 : ((2 * (Y : ℤ) - Y).toNat) = Y := by omega
    rw [h2] at this
    exact_mod_cast this
  have hMY : ∑ m₂ ∈ Finset.Ico M (2 * M), (Y : ℝ) = M * Y := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * M - M = M by omega]
  have h1N : (1 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := Real.one_le_rpow hsc.N_gt.le (by norm_num)
  have hkey' : 2 * (mixedQRadix q ε N : ℝ) ^ 78 * P.natDegree * |((qtL0 P B₀ : ℤ) : ℝ)| *
      ((1 : ℕ) : ℝ) * ((mixedQRadix q ε N ^ qtE0 P.natDegree : ℕ) : ℝ) < N ^ (1 / 8 : ℝ) := by
    have := hkey 1 zero_le_one h1N
    push_cast
    linarith
  set A := qtA q ε N with hAdef
  set Xn : ℕ := (mixedQRadix q ε N ^ 41) ^ ((P.natDegree - 1) * (P.natDegree - 1 + 1)) *
      (P.natDegree * (M / mixedQRadix q ε N ^ (41 * ((P.natDegree - 1) *
        (P.natDegree - 1 + 1) + 1)) + 1)) * Y +
      M * ((P.natDegree - 1) * (Y / mixedQRadix q ε N ^ 41 + 1)) with hXn
  set Bd : ℝ := U * (4 / (A : ℝ) ^ 2) *
    (A * ((M : ℝ) * Y) + (A : ℝ) ^ 2 * Xn + (A : ℝ) ^ 2 * N ^ (-20 : ℝ) * ((M : ℝ) * Y))
    with hBd
  have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
  -- per multiplier
  have hper : ∀ m₂ ∈ Finset.Ico M (2 * M), ((Y : ℝ) * U)⁻¹ *
      ∑ y ∈ Gd m₂, ∑ u ∈ Finset.Icc (1 : ℤ) U,
        (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N
            ![mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m₁ y x,
              mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m₂ y x]
          then 0 else W m₂ y u) ≤
      ((Y : ℝ) * U)⁻¹ * ∑ τ ∈ qtIdx (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N,
        (if qtValid (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N τ then
          U * (4 / (A : ℝ) ^ 2) * (∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
            (((Gd m₂).filter (fun y => (((j : ℚ) - j') * qtBeta P B₀ q P.natDegree ε N
              (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ ![(m₁ : ℤ), (m₂ : ℤ)] x τ
                y).den = 1)).card : ℝ) + (A : ℝ) ^ 2 * N ^ (-20 : ℝ) * (Gd m₂).card)
        else 0) := by
    intro m₂ hm₂
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine qt_core' P hP1 B₀ hB q hq 2 (Or.inr rfl) cs hε hsc hQ2 ![(m₁ : ℤ), (m₂ : ℤ)] x
      (fun u y => ![mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m₁ y x,
        mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m₂ y x]) ?_ U (Gd m₂) (W m₂)
      (hW m₂) (hmean m₂ hm₂)
    intro u y
    funext i
    rcases i with ⟨_ | _ | iv, hiv⟩
    · rfl
    · rfl
    · exact absurd hiv (by change ¬ (iv + 1 + 1 < 2); omega)
  -- per test, summed over the varied multiplier
  have hterm : ∀ τ ∈ qtIdx (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N,
      ∑ m₂ ∈ Finset.Ico M (2 * M),
      (if qtValid (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N τ then
          U * (4 / (A : ℝ) ^ 2) * (∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
            (((Gd m₂).filter (fun y => (((j : ℚ) - j') * qtBeta P B₀ q P.natDegree ε N
              (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ ![(m₁ : ℤ), (m₂ : ℤ)] x τ
                y).den = 1)).card : ℝ) + (A : ℝ) ^ 2 * N ^ (-20 : ℝ) * (Gd m₂).card)
        else 0) ≤ Bd := by
    intro τ _
    by_cases hv : qtValid (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N τ
    · simp only [hv, ↓reduceIte]
      exact qt_typeII_tau A (Finset.Ico M (2 * M))
        (fun m₂ j j' => (((Gd m₂).filter (fun y => (((j : ℚ) - j') *
          qtBeta P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀
            ![(m₁ : ℤ), (m₂ : ℤ)] x τ y).den = 1)).card : ℝ))
        (fun m₂ => ((Gd m₂).card : ℝ)) (by positivity) (Nat.cast_nonneg Xn) hν0
        (fun j _ => (Finset.sum_le_sum fun m₂ _ =>
          le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hGdc m₂)).trans_eq hMY)
        (fun j j' hj hj' hjj => by
          exact_mod_cast qt_countII P hP1 hlead B₀ hB0 hB q hq cs hε hsc hQ2 hτ1 hτR m₁ hkey' x
            M Y Gd hGd τ hv hj hj' hjj)
        ((Finset.sum_le_sum fun m₂ _ => hGdc m₂).trans_eq hMY)
    · simp only [hv, ↓reduceIte, Finset.sum_const_zero]
      exact hBd0
  have hT := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hT
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (by positivity)) ?_
  rw [← Finset.mul_sum (s := Finset.Ico M (2 * M)), Finset.sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (by positivity))
    (by positivity)) ?_
  have hI := qt_idx_card (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N
  have hX := qt_XII_le (s := P.natDegree) hQ1 hY41 hM41
  have hMY0 : (0 : ℝ) < (M : ℝ) * Y := mul_pos hMpos hYpos
  have hnum := qt_numeric (Q := (mixedQRadix q ε N : ℝ)) (A := (A : ℝ))
    (H := (mixedQH1 q P.natDegree ε N : ℝ)) (X := (Xn : ℝ)) (Y := (M : ℝ) * Y)
    (I := ((qtIdx (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N).card : ℝ))
    (ν := N ^ (-20 : ℝ)) (ng := ((2 : ℕ) : ℝ)) (s := P.natDegree)
    (by exact_mod_cast hQ16) hA16 hMY0 hX hν hI (by norm_num) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
  calc _ = 4 * ((qtIdx (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N).card : ℝ) *
        (1 / (A : ℝ) + (Xn : ℝ) / ((M : ℝ) * Y) + N ^ (-20 : ℝ)) := by
        rw [hBd]; field_simp
    _ ≤ _ := hnum
    _ ≤ _ := qt_final_const hε hsc

end GelfondSarnak.LocalLaws
