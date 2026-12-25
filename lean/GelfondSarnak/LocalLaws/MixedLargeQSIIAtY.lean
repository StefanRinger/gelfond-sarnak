import GelfondSarnak.LocalLaws.MixedLargeQSIIRet

/-!
# Case Q, Type II: the statement at one pair of scales `(M, Y)`

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, `cllt:mixed-tests`, case Q,
Type II: at fixed `M, Y` (`N = Y^{ζ₂}`) the bad pairs (translation count, root test, averaged
slope test) number `≪ M² Y^{-ζ₂ ε}`, the errors `e(m₁, m₂) = C₀ Y^{-ζ₂ ε} + 2 G(m₁, m₂)/Y` sum
to `≪ M² Y^{-ζ₂ ε}`, and every retained pair has the local representations
(`mixedQII_retained`).

* `mixedQII_D0Mb`: `1 ≤ D₀ ≤ N^{s+6}`, `1 ≤ M_b ≤ N^{s+3}`;
* `mixedQII_win`: the window conditions `eHJ, eJJ, ecov`;
* `mixedQIICerr`: the constant;
* `mixedQII_atY`: the statement at `(M, Y)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic Finset

open scoped ComplexConjugate

/-- `1 ≤ D₀ ≤ N^{2+(s+1)+3}` and `1 ≤ M_b ≤ N^{s+1+2}`. -/
theorem mixedQII_D0Mb {q s : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε)
    (hεs : ((s : ℝ) + 2) * ε ≤ 1) (hsc : MixedQScaleOK q ε N) :
    1 ≤ mixedQD0 q s ε N ∧ (mixedQD0 q s ε N : ℝ) ≤ N ^ ((2 * 1 + (s + 1) + 3 : ℕ) : ℝ) ∧
    1 ≤ mixedQMb q s ε N ∧ (mixedQMb q s ε N : ℝ) ≤ N ^ ((s + 1 + 2 : ℕ) : ℝ) := by
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hQle : (mixedQRadix q ε N : ℝ) ≤ N ^ ε := mixedQ_radix_le hq hε hN1.le
  have hQs : (mixedQRadix q ε N : ℝ) ^ (s + 2) ≤ N := by
    calc (mixedQRadix q ε N : ℝ) ^ (s + 2) ≤ (N ^ ε) ^ (s + 2) :=
          pow_le_pow_left₀ (by positivity) hQle _
      _ = N ^ (((s : ℝ) + 2) * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le hεs
      _ = N := Real.rpow_one N
  have hMb : (mixedQMb q s ε N : ℝ) ≤ N ^ ((s : ℝ) + 2) := by
    refine (mixedQ_Mb_le hε hsc).trans ?_
    have e : N ^ ((s : ℝ) + 2) = N * N ^ ((s : ℝ) + 1) := by
      rw [show (s : ℝ) + 2 = 1 + ((s : ℝ) + 1) by ring, Real.rpow_add hN0 1 ((s : ℝ) + 1),
        Real.rpow_one]
    rw [e]; exact mul_le_mul_of_nonneg_right hQs (by positivity)
  have hD0 : (mixedQD0 q s ε N : ℝ) ≤ N ^ ((s : ℝ) + 2) := (mixedQ_D0_le_Mb hε hsc).trans hMb
  refine ⟨mixedQD0_pos (by omega) _ _ _, ?_, Nat.one_le_pow _ _ (mixedQ_radix_one_le (by omega) ε N),
    ?_⟩
  · exact hD0.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith))
  · exact hMb.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith))

/-- The window conditions of the long box: `Q N^{s+3} ≤ T ≤ N^{L_*}` for
`T = (2MY)^s Y^{-1/100}`, and `C_R (4MY)^s < N^{L_*}`. -/
theorem mixedQII_win {N Y Q ζ Lstar CR E Λ : ℝ} (s : ℕ) (hs : 1 ≤ s) (hY : 1 ≤ Y)
    (hNY : N = Y ^ ζ) (hζ : 0 < ζ) (hQ : Q ≤ N) (hE : (s : ℝ) + 4 ≤ E)
    (hev : 4 * Y ^ (ζ * E) ≤ Y ^ (1 / 4 : ℝ)) (hYΛ : Y ≤ Λ)
    (hro : max CR 1 * (9 * Λ) ^ s < Y ^ (ζ * Lstar)) :
    Q * N ^ ((s : ℝ) + 3) ≤ (2 * Λ) ^ s * Y ^ (-(1 / 100 : ℝ)) ∧
    (2 * Λ) ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ N ^ Lstar ∧ CR * (2 * (2 * Λ)) ^ s < N ^ Lstar := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hNY]; exact Real.one_le_rpow hY hζ.le
  have hN0 : 0 < N := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hNL : N ^ Lstar = Y ^ (ζ * Lstar) := by rw [hNY, ← Real.rpow_mul hY0.le]
  have hC1 : 1 ≤ max CR 1 := le_max_right _ _
  have h9 : (2 * (2 * Λ)) ^ s ≤ (9 * Λ) ^ s := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : (2 * Λ) ^ s ≤ (9 * Λ) ^ s := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hYi : Y ^ (-(1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have hYi0 : 0 < Y ^ (-(1 / 100 : ℝ)) := Real.rpow_pos_of_pos hY0 _
  have h9p : 0 ≤ (9 * Λ) ^ s := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- `Q N^{s+3} Y^{1/100} ≤ Y ≤ (2Λ)^s`
    have h1 : Q * N ^ ((s : ℝ) + 3) ≤ N ^ E := by
      calc Q * N ^ ((s : ℝ) + 3) ≤ N * N ^ ((s : ℝ) + 3) :=
            mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = N ^ ((s : ℝ) + 4) := by
            rw [show (s : ℝ) + 4 = 1 + ((s : ℝ) + 3) by ring, Real.rpow_add hN0 1 ((s : ℝ) + 3),
              Real.rpow_one]
        _ ≤ N ^ E := Real.rpow_le_rpow_of_exponent_le hN1 hE
    have h2' : N ^ E ≤ Y ^ (1 / 4 : ℝ) := by
      rw [hNY, ← Real.rpow_mul hY0.le]
      have : 0 ≤ Y ^ (ζ * E) := by positivity
      linarith
    have h3 : Y ^ (1 / 4 : ℝ) * Y ^ (1 / 100 : ℝ) ≤ Y := by
      rw [← Real.rpow_add hY0]
      calc Y ^ ((1 / 4 : ℝ) + 1 / 100) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
        _ = Y := Real.rpow_one Y
    have h4 : Y ≤ (2 * Λ) ^ s := by
      calc Y ≤ 2 * Λ := by linarith
        _ = (2 * Λ) ^ 1 := (pow_one _).symm
        _ ≤ (2 * Λ) ^ s := pow_le_pow_right₀ (by linarith) hs
    have h5 : Y ^ (1 / 100 : ℝ) * Y ^ (-(1 / 100 : ℝ)) = 1 := by
      rw [← Real.rpow_add hY0]; norm_num
    have h6 : Q * N ^ ((s : ℝ) + 3) * Y ^ (1 / 100 : ℝ) ≤ (2 * Λ) ^ s := by
      have := mul_le_mul_of_nonneg_right (h1.trans h2') (by positivity :
        (0 : ℝ) ≤ Y ^ (1 / 100 : ℝ))
      linarith
    calc Q * N ^ ((s : ℝ) + 3) = Q * N ^ ((s : ℝ) + 3) * Y ^ (1 / 100 : ℝ) *
          Y ^ (-(1 / 100 : ℝ)) := by rw [mul_assoc _ (Y ^ (1 / 100 : ℝ)), h5, mul_one]
      _ ≤ (2 * Λ) ^ s * Y ^ (-(1 / 100 : ℝ)) := mul_le_mul_of_nonneg_right h6 hYi0.le
  · rw [hNL]
    calc (2 * Λ) ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ (9 * Λ) ^ s * 1 :=
          mul_le_mul h2 hYi hYi0.le h9p
      _ ≤ max CR 1 * (9 * Λ) ^ s := by nlinarith
      _ ≤ Y ^ (ζ * Lstar) := hro.le
  · rw [hNL]
    calc CR * (2 * (2 * Λ)) ^ s ≤ max CR 1 * (9 * Λ) ^ s :=
          mul_le_mul (le_max_left _ _) h9 (by positivity) (by linarith)
      _ < Y ^ (ζ * Lstar) := hro

/-- The constant of Type II, case Q: bad pairs `2 + C_sl q^9`, the pair-independent error
`C₀ = C_t + 24 + 2(2 C_R 3^s + 5) + 3`, the grid-bad errors `384 (q^4+2)(2L_*/ε+1) C_A C_div`. -/
def mixedQIICerr (s q : ℕ) (Ctr Csl CR Lstar ε Cdiv : ℝ) : ℝ :=
  (2 + Csl * (q : ℝ) ^ 9) + (Ctr + 24 + 2 * (2 * CR * 3 ^ s + 5) + 3) +
    384 * ((q : ℝ) ^ 4 + 2) * (2 * Lstar / ε + 1) * costsCA 1 * Cdiv

/-- `mixedQII_bad_of` with the filter predicates (and their decidability) read off the
counts. -/
theorem mixedQII_bad_of' (M : ℕ) (good : Finset (ℕ × ℕ)) (Tr Rt : (Fin 2 → ℤ) → Prop)
    {Bf Sl : ℕ × ℕ → Prop} {iB : DecidablePred Bf} {iS : DecidablePred Sl}
    (hBf : ∀ n, ¬ Bf n → Rt (csmp2Mult (M : ℤ) n))
    (hgood : ∀ n ∈ good, Tr (csmp2Mult (M : ℤ) n)) {A B C : ℝ}
    (hA : (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤ A)
    (hB : ((@Finset.filter _ Bf iB (Finset.range M ×ˢ Finset.range M)).card : ℝ) ≤ B)
    (hC : ((@Finset.filter _ Sl iS (Finset.Ico M (2 * M) ×ˢ Finset.Ico M (2 * M))).card : ℝ) ≤
      C) :
    ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ A + B + C ∧
      ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
        Tr ![(m₁ : ℤ), (m₂ : ℤ)] ∧ Rt ![(m₁ : ℤ), (m₂ : ℤ)] ∧ ¬ Sl (m₁, m₂) := by
  classical
  have hsub : (Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ Rt (csmp2Mult (M : ℤ) n)) ⊆
      @Finset.filter _ Bf iB (Finset.range M ×ˢ Finset.range M) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_filter]
    exact ⟨hn.1, by by_contra h; exact hn.2 (hBf n h)⟩
  have hB' : (((Finset.range M ×ˢ Finset.range M).filter
      (fun n => ¬ Rt (csmp2Mult (M : ℤ) n))).card : ℝ) ≤ B :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) hB
  have hC' : ((@Finset.filter _ Sl (fun p => Classical.propDecidable (Sl p))
      (Finset.Ico M (2 * M) ×ˢ Finset.Ico M (2 * M))).card : ℝ) ≤ C := by
    rw [Finset.filter_congr_decidable]; convert hC using 3
  exact mixedQII_bad_of M good Tr Rt Sl hgood hA hB' hC'

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Q, Type II, at one pair of
scales `(M, Y)`, `N = Y^{ζ₂}`. -/
theorem mixedQII_atY {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (k : ℕ)
    {Ctr N₀tr : ℝ} (hCtr : 0 ≤ Ctr) (hTR : MixedQIITransAll P.natDegree Ctr N₀tr)
    {κ L₀ : ℝ}
    (hGB : MixedQGB P.natDegree (mixedQBexp P.natDegree * mixedQZeta2 P.natDegree) κ L₀)
    {N₀sm : ℝ} (hSM : MixedQSmB P.natDegree (mixedK 1 (P.natDegree + 1)) N₀sm)
    {N₀mr : ℝ} (hMR : MixedQMR P.natDegree N₀mr)
    {Ca x₀ CR : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 20000) (hεs : ((P.natDegree : ℝ) + 2) * ε ≤ 1)
    (h8 : 8 * (mixedQZeta2 P.natDegree * ε) ≤ min κ 1)
    (hεκ : ε ≤ csmp3Kappa P.natDegree / 4)
    {Csl N₀sl : ℝ} (hCsl : 0 ≤ Csl) (hSL : MixedQIISlAll P hP1 q hq (mixedQCSq P.natDegree hP1 q hq) ε Csl N₀sl)
    {nL : ℕ} (hnL : 4 * (mixedQLstar P.natDegree + 1) / ε + 40 ≤ nL)
    {N₀rt : ℝ} (hRT : MixedQIIRootAll P.natDegree (P.leadingCoeff : ℝ) q ε nL N₀rt)
    {Cdiv : ℝ} (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤
      Cdiv * (n : ℝ) ^ (mixedQBexp P.natDegree * (mixedQZeta2 P.natDegree * ε)))
    {N : ℝ} (M Yn : ℕ) (hM : 1 ≤ M) (hY1 : 1 ≤ Yn)
    (hNY : N = (Yn : ℝ) ^ mixedQZeta2 P.natDegree)
    (hsc : MixedQScaleOK q ε N) (hQ2 : (2 : ℝ) < mixedQRadix q ε N)
    (hBpN : (csmp4Bp P : ℝ) ≤ N) (hN100 : 100 ≤ N)
    (eCa : ((P.natDegree : ℝ) + 1) ^ 4 * Ca * 48 ^ P.natDegree ≤ N)
    (eBA : (csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ) ≤ N) (hlcN : (P.leadingCoeff : ℝ) ≤ N)
    (hNtr : N₀tr ≤ N) (hNsm : N₀sm ≤ N) (hNmr : N₀mr ≤ N) (hNsl : N₀sl ≤ N) (hNrt : N₀rt ≤ N)
    (hFRN : ∃ hne : Nonempty (MixedQLab 2 (mixedQnO q P.natDegree (mixedQLstar P.natDegree) ε N)
        (mixedQnZ q P.natDegree (mixedQLstar P.natDegree) ε N)),
      MixedFrameOK (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne) N
        (mixedQRadix q ε N : ℝ) ε 0 (mixedQCA P.natDegree hP1 q hq) (1 / 2)
        (mixedQLstar P.natDegree + 1) ∧
      ∀ υ : ℝ, 0 ≤ υ → υ ≤ 1 / 10 →
        ∀ (b : (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).L)
        (k : Fin 2 → ℤ), (∀ m, |(k m : ℝ)| ≤ N ^ υ) →
        (mixedQR0 q P.natDegree ε N : ℝ) ^ P.natDegree *
          |cupRow k ((mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).v b)| ≤
          N ^ (-(6 / 10 : ℝ)))
    (hev : 4 * (Yn : ℝ) ^ (mixedQZeta2 P.natDegree * ((mixedK 1 (P.natDegree + 1) : ℝ) +
      P.natDegree + 6 + (mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)) ≤ (Yn : ℝ) ^ (1 / 4 : ℝ))
    (hev2 : (max CR 1 * 9 ^ P.natDegree + 1) *
      ((2 : ℝ) ^ P.natDegree * 2 ^ ((P.natDegree : ℝ) / mixedQBexp P.natDegree)) *
      (Yn : ℝ) ^ ((P.natDegree : ℝ) / mixedQBexp P.natDegree) ≤
        (Yn : ℝ) ^ (((P.natDegree : ℝ) + 1) / mixedQBexp P.natDegree))
    (h96 : 96 * (Yn : ℝ) ^ (3 * mixedQZeta2 P.natDegree) ≤ (Yn : ℝ) ^ (1 / 100 : ℝ))
    (hx₀Y : x₀ ≤ Yn) (hL₀Y : L₀ ≤ Yn)
    (hMK : N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤ M)
    (hΛ : (M : ℝ) * Yn ≤ 2 * (2 * (Yn : ℝ)) ^ (1 / mixedQBexp P.natDegree))
    (θ α : ℝ) (D : Polynomial ℝ) (hD : D.natDegree ≤ k) :
    ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤
      mixedQIICerr P.natDegree q Ctr Csl CR (mixedQLstar P.natDegree) ε Cdiv * (M : ℝ) ^ 2 *
        (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          mixedQIICerr P.natDegree q Ctr Csl CR (mixedQLstar P.natDegree) ε Cdiv * (M : ℝ) ^ 2 *
            (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Yn : ℝ),
            MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
                (mixedQCSq P.natDegree hP1 q hq)) ε N k α Yn
              (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
                  (fun _ _ => α) D (m₁ * y) *
                conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
                  (fun _ _ => α) D (m₂ * y)))
              J.indices (e m₁ m₂) := by
  obtain ⟨hζ0, -, -, hζ2, hLs', h3ζ, -, -, hζζ₁⟩ := mixedQII_params hP1
  obtain ⟨hne, hfr, hrootfr⟩ := hFRN
  have hb0 := mixedQBexp_pos hP1
  have hb8 := mixedQBexp_le P.natDegree
  have hY1r : (1 : ℝ) ≤ Yn := by exact_mod_cast hY1
  have hY0 : (0 : ℝ) < Yn := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hQ1 : (1 : ℝ) < mixedQRadix q ε N := hsc.Q_gt
  have hQ0 : (0 : ℝ) < mixedQRadix q ε N := by linarith
  have hQle : (mixedQRadix q ε N : ℝ) ≤ N ^ ε := mixedQ_radix_le hq hε hN1.le
  have hQge : N ^ ε / q ≤ (mixedQRadix q ε N : ℝ) := mixedQ_radix_ge hq hε hN1.le
  have hQN : (mixedQRadix q ε N : ℝ) ≤ N := hQle.trans (by
    calc N ^ ε ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ = N := Real.rpow_one N)
  have hpow : ∀ a : ℝ, N ^ a = (Yn : ℝ) ^ (mixedQZeta2 P.natDegree * a) := fun a => by
    rw [hNY, ← Real.rpow_mul hY0.le]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hK2 := mixedQ_K_ge P.natDegree
  have hs1 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hP1
  have hL0 : 0 ≤ mixedQLstar P.natDegree := by linarith [mixedQLstar_ge5 P.natDegree]
  have hLs : 3 * ((P.natDegree : ℝ) + 2) ≤ mixedQLstar P.natDegree := by
    linarith [mixedQLstar_ge P.natDegree]
  -- the window
  have hro := mixedsII_readout (Λ := (M : ℝ) * Yn) hY1r (by positivity) hΛ
    (le_trans zero_le_one (le_max_right CR 1)) hev2 hLs'
  obtain ⟨eHJ, eJJ, ecov⟩ := mixedQII_win (Λ := (M : ℝ) * Yn) P.natDegree hP1 hY1r hNY hζ0 hQN
    (show (P.natDegree : ℝ) + 4 ≤ (mixedK 1 (P.natDegree + 1) : ℝ) + P.natDegree + 6 +
      (mixedK 1 (P.natDegree + 1) : ℝ) ^ 11 by
        have h1 : (0 : ℝ) ≤ (mixedK 1 (P.natDegree + 1) : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (mixedK 1 (P.natDegree + 1) : ℝ) ^ 11 := by positivity
        linarith) hev (by nlinarith) hro
  have e2M : 2 * ((M : ℝ) * Yn) = 2 * (M : ℝ) * Yn := by ring
  rw [e2M] at eHJ eJJ ecov
  obtain ⟨Jz, hidx, -, hJz1, hJz2⟩ := mixedQ_window hε (by linarith) hsc hQ2 hLs eHJ eJJ
  -- the slope test
  obtain ⟨hD1, hD0', hMb1, hMb'⟩ := mixedQII_D0Mb (s := P.natDegree) hq hε hεs hsc
  have hNK1 : 1 ≤ N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) :=
    Real.one_le_rpow hN1.le (by positivity)
  have hUge : N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤
      (⌈N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)⌉₊ : ℝ) := Nat.le_ceil _
  have hU1 : 1 ≤ ⌈N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)⌉₊ := by
    exact_mod_cast hNK1.trans hUge
  have hN2K : N ^ 2 ≤ N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by
      have : (2 : ℝ) ≤ (mixedK 1 (P.natDegree + 1) : ℝ) ^ 11 :=
        hK2.trans (le_self_pow₀ (by linarith) (by norm_num))
      exact_mod_cast this)
  have hNM2 : N ^ 2 ≤ (M : ℝ) := hN2K.trans hMK
  have hNY2 : N ^ 2 ≤ (Yn : ℝ) := by
    rw [← Real.rpow_natCast, hpow]
    calc (Yn : ℝ) ^ (mixedQZeta2 P.natDegree * ((2 : ℕ) : ℝ)) ≤ (Yn : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1r (by push_cast; linarith)
      _ = Yn := Real.rpow_one _
  have hslc := hSL N hNsl M hNM2 Yn ⌈N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)⌉₊ hNY2 hU1
    (fun m₁ m₂ => mixedQIIGd P.natDegree N Yn ![(m₁ : ℤ), (m₂ : ℤ)])
    (fun m₁ m₂ => mixedQIIGd_sub _ _ _ _)
    (fun m₁ m₂ => mixedQIIW P.natDegree N (mixedQD0 q P.natDegree ε N) ![(m₁ : ℤ), (m₂ : ℤ)])
    (fun m₁ m₂ y u => mixedQIIW_nonneg hN0 _ _ y u)
    (fun m₁ _ m₂ _ y hy β hβ => by
      have hind := (Finset.mem_filter.mp hy).2
      refine (hMR N hNmr 2 le_rfl (Finset.Icc 1 P.natDegree) (costsAlpha mixedZeckA) _ _ hind
        (mixedQD0 q P.natDegree ε N) hD1 hD0' (mixedQMb q P.natDegree ε N) hMb1 hMb' _ hUge
        β hβ).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le hN1.le
      have : (1 : ℝ) ≤ mixedK 1 (P.natDegree + 1) := by linarith
      linarith)
  -- the root test
  have hυ := mixedQUps_spec hP1
  have hLcard : Fintype.card (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).L ≤
      nL := by
    have h := hfr.card
    have : (Fintype.card (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).L : ℝ)
        ≤ nL := h.trans hnL
    exact_mod_cast this
  have hNM2' : N ^ (2 : ℝ) ≤ (M : ℝ) := by rw [Real.rpow_two]; exact hNM2
  have hrc := hRT N hNrt (mixedQUps P.natDegree) hυ.1.le (mixedQUps_le_kappa P.natDegree) _
    hLcard (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).v
    (fun b k hk => hrootfr _ hυ.1.le (by linarith [hυ.2]) b k hk) M hNM2' (M : ℤ)
    (by exact_mod_cast hM)
  -- the translation
  obtain ⟨good, -, hgc, hgbody⟩ := hTR N hNtr M hMK (M : ℤ)
  -- the bad pairs
  obtain ⟨bad, hbadc, hbad⟩ := mixedQII_bad_of' M good
    (fun mm => MixedQIITrans P.natDegree Ctr N mm)
    (fun mm => ∀ (i : Fin 2)
      (b : (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).L),
      CUpRootTest P.natDegree (mixedQR0 q P.natDegree ε N) N (mixedQUps P.natDegree)
        (fun m => (P.leadingCoeff : ℝ) * ((mm i : ℤ) : ℝ) ^ P.natDegree *
          (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).v b m)
        (fun _ : Fin 1 => (P.leadingCoeff : ℝ) * ((mm 1 : ℤ) : ℝ) ^ P.natDegree /
          (mixedQTstar q P.natDegree ε N : ℝ)))
    (fun n h => not_not.mp h) hgbody hgc hrc hslc
  -- the constants
  have hCdiv0 : 0 ≤ Cdiv := by
    have h := hCdiv 1 le_rfl
    simp at h
    linarith
  have hCA1 : 0 ≤ costsCA 1 := by unfold costsCA; positivity
  have hC0 : 0 ≤ Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3 := by positivity
  have hCgb : 0 ≤ 384 * ((q : ℝ) ^ 4 + 2) * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 *
      Cdiv := by positivity
  have hYc0 : 0 ≤ (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by positivity
  have hM2 : 0 ≤ (M : ℝ) ^ 2 := by positivity
  have hYc : ∀ x : ℝ, mixedQZeta2 P.natDegree * ε ≤ x →
      (Yn : ℝ) ^ (-x) ≤ (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := fun x hx =>
    csmp4_rpow_le_rpow_neg hY1r hx
  refine ⟨bad, ?_, fun m₁ m₂ => (Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) *
      (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) +
      2 * (mixedQIIGc hP1 hq (mixedQCSq P.natDegree hP1 q hq) (mixedQLstar P.natDegree) ε N
        Jz Yn m₁ m₂ : ℝ) / Yn, fun m₁ m₂ => by positivity, ?_, ?_⟩
  · -- the number of bad pairs
    have t1 : N ^ (-(10 * (mixedK 1 (P.natDegree + 1) : ℝ))) ≤
        (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by
      rw [hpow, show mixedQZeta2 P.natDegree * -(10 * (mixedK 1 (P.natDegree + 1) : ℝ)) =
        -(mixedQZeta2 P.natDegree * (10 * (mixedK 1 (P.natDegree + 1) : ℝ))) by ring]
      exact hYc _ (mul_le_mul_of_nonneg_left (by linarith) hζ0.le)
    have t2 : N ^ (-(csmp3Kappa P.natDegree / 4)) ≤
        (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by
      rw [hpow, show mixedQZeta2 P.natDegree * -(csmp3Kappa P.natDegree / 4) =
        -(mixedQZeta2 P.natDegree * (csmp3Kappa P.natDegree / 4)) by ring]
      exact hYc _ (mul_le_mul_of_nonneg_left hεκ hζ0.le)
    have t3 : ((mixedQRadix q ε N : ℝ)) ^ (-9 : ℝ) ≤
        (q : ℝ) ^ 9 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by
      have hNε : N ^ ε = (Yn : ℝ) ^ (mixedQZeta2 P.natDegree * ε) := hpow ε
      set yc := (Yn : ℝ) ^ (mixedQZeta2 P.natDegree * ε) with hyc
      have hyc1 : 1 ≤ yc := Real.one_le_rpow hY1r (by positivity)
      have hlo : yc / q ≤ (mixedQRadix q ε N : ℝ) := by rw [← hNε]; exact hQge
      have h1 : (mixedQRadix q ε N : ℝ) ^ (-9 : ℝ) = ((mixedQRadix q ε N : ℝ) ^ 9)⁻¹ := by
        rw [Real.rpow_neg hQ0.le]; norm_cast
      have h2 : ((mixedQRadix q ε N : ℝ) ^ 9)⁻¹ ≤ ((yc / q) ^ 9)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlo 9)
      have h3 : ((yc / q) ^ 9)⁻¹ = (q : ℝ) ^ 9 * (yc ^ 9)⁻¹ := by
        rw [div_pow]; field_simp
      have h4 : (yc ^ 9)⁻¹ ≤ (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by
        rw [Real.rpow_neg hY0.le, ← hyc]
        exact inv_anti₀ (by positivity) (le_self_pow₀ hyc1 (by norm_num))
      rw [h1]
      calc ((mixedQRadix q ε N : ℝ) ^ 9)⁻¹ ≤ ((yc / q) ^ 9)⁻¹ := h2
        _ = (q : ℝ) ^ 9 * (yc ^ 9)⁻¹ := h3
        _ ≤ (q : ℝ) ^ 9 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
    unfold mixedQIICerr
    have u1 := mul_le_mul_of_nonneg_left t1 hM2
    have u2 := mul_le_mul_of_nonneg_left t2 hM2
    have u3 : Csl * (M : ℝ) ^ 2 * ((mixedQRadix q ε N : ℝ)) ^ (-9 : ℝ) ≤
        Csl * (M : ℝ) ^ 2 * ((q : ℝ) ^ 9 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε))) :=
      mul_le_mul_of_nonneg_left t3 (by positivity)
    have p1 : 0 ≤ (Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) * (M : ℝ) ^ 2 *
        (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by positivity
    have p2 : 0 ≤ 384 * ((q : ℝ) ^ 4 + 2) * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 *
        Cdiv * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by positivity
    have e : ((2 + Csl * (q : ℝ) ^ 9) + (Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) +
        384 * ((q : ℝ) ^ 4 + 2) * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 * Cdiv) *
        (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) =
        (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) +
        (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) +
        Csl * (M : ℝ) ^ 2 * ((q : ℝ) ^ 9 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε))) +
        (Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) * (M : ℝ) ^ 2 *
          (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) +
        384 * ((q : ℝ) ^ 4 + 2) * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 *
          Cdiv * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by ring
    rw [e]
    linarith
  · -- the sum of the errors
    have hcard : (Finset.Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
    have hgb := mixedQII_gbY hP hP1 hlead hq (mixedQCSq P.natDegree hP1 q hq) hGB
      (fun x hx => (hRmono x x hx le_rfl).1) hb0 (by linarith) hζ0 (by linarith) hε
      (by linarith) rfl hCdiv h8 hL0 M Yn hM hY1 hNY hsc hQ2 Jz hJz1 hL₀Y hx₀Y h96 hΛ hlcN hBpN
      hN100
    simp only [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    unfold mixedQIICerr
    have e : (M : ℝ) * ((M : ℝ) * ((Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) *
        (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)))) =
        (Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) * (M : ℝ) ^ 2 *
          (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by ring
    have e2 : ((2 + Csl * (q : ℝ) ^ 9) + (Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) +
        384 * ((q : ℝ) ^ 4 + 2) * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 * Cdiv) *
        (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) =
        (2 + Csl * (q : ℝ) ^ 9) * ((M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε))) +
        (Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) * (M : ℝ) ^ 2 *
          (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) +
        384 * ((q : ℝ) ^ 4 + 2) * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 *
          Cdiv * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) := by ring
    have p3 : 0 ≤ (2 + Csl * (q : ℝ) ^ 9) *
        ((M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε))) := by positivity
    rw [e, e2]
    linarith
  · intro m₁ hm₁ m₂ hm₂ hnb J
    obtain ⟨htr, hroot, hsl⟩ := hbad m₁ hm₁ m₂ hm₂ hnb
    exact mixedQII_retained hP hP1 hlead hq k hSM hCa hRmono hCR0 hCR hε hε1 hεs M Yn hM hY1 hNY
      hsc hQ2 hBpN hN100 eCa eBA hNsm hev ecov hx₀Y hne hfr Jz hidx hJz2 θ α D hD m₁ m₂ hm₁ hm₂
      hCtr htr hroot (not_lt.mp hsl) J

end GelfondSarnak.LocalLaws
