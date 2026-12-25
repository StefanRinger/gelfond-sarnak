import GelfondSarnak.PisotNumeration.CFPrUFinal
import GelfondSarnak.PisotNumeration.CFPrVStmt

/-!
# The terminal input with `M₀ = C_{β,c}D₀` independent of the cylinder and `P`

Paper, Theorem `c:finite-state-primes` ("For the product machine reading `F`, take `D₀` as in
Section `c:terminal`, and put `M_R = C_{β,c}D₀N_β^R`"). In the proof of `CFPrmTerminalHyp`
(`cfprmTerminal_of_prime`, `CFPrTFinal.lean`) the modulus constant is `M₀ = C_{β,c}D₀` with

* `C_{β,c}` from Lemma `c:ray-tori` (`cTermRayTori_holds β … c`), depending on `β` and `c` only;
* `D₀ = ord Ξ(1)` of a Pisot frame `Fr` of the low-first form of the high-first machine
  `creadHigh A dir` of the reading (Section `c:terminal`; `exists_pisotFrame`), depending on
  `β`, `A` and `dir` only. The cylinder `Φ` enters only through the bounded lower rule
  `cfOrbRule`, the polynomial only through the levels and the marker failure.

`cfprvTerminal_of_prime` is the proof of `cfprmTerminal_of_prime` with the frame and the ray
torus constant chosen before the cylinder and the polynomial; every other step is the same
(the setup `St` of Section `c:terminal` depends on `h` and `s = deg P`, but `St.D0 = Fr.D0`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

/-- Paper: c:finite-state-primes (proof), the terminal input in the uniform form
`CFPrmTerminalHypUnif` (`M₀ = C_{β,c}D₀` before the cylinder and the polynomial), from weak
finiteness, Dirichlet GRH and the evaluation `CFPrTPrimeHyp` of the `Λ`-weighted orbit
expectation by the class modes of the tables. -/
theorem cfprvTerminal_of_prime (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (h4 : CFPrTPrimeHyp) :
    CFPrmTerminalHypUnif := by
  intro β _ hP hβZ c hc S _ _ Aut o dir z
  classical
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set Mh := creadHigh Aut dir with hMhdef
  set o' := creadHighOut Aut o z with ho'def
  have hM0 : Mh.step 0 Mh.initial = Mh.initial := cfOrb_creadHigh_zero Aut dir
  have hword : ∀ u K : ℕ, (u : ℝ) / (c : ℝ) < β ^ (K + 1) →
      creadSeq β (c : ℝ) Aut o dir z u =
        o' (Mh.run (toLetters β (greedyDigitsAt β ((u : ℝ) / (c : ℝ)) K)) Mh.initial) :=
    fun u K hK => (cread_frames hβ1 hc Aut o dir z u K hK).1
  -- the frame of the machine (Section `c:terminal`) and `C_{β,c}` (Lemma `c:ray-tori`)
  obtain ⟨Fr⟩ := exists_pisotFrame (lowFirst Mh) β hβ1 (g0_spec hP) (Nat.succ_pos _)
  obtain ⟨D₁, hD₁, hD₁i⟩ := cchar_exists_denom c
  obtain ⟨B, t₀, v₀, cmin, hBε, hv₀, ht₀, hBP, hcmin, h2v, hterm⟩ :=
    cTermTerminal_holds hW β hP (c : ℝ) hc
  have hspec : CFPrTBoxSpec β (c : ℝ) B t₀ v₀ cmin := ⟨hBε, hv₀, ht₀, hBP, hcmin, h2v, hterm⟩
  obtain ⟨Cβc, Csize, hCβc, hrt, -⟩ := cTermRayTori_holds β hP hβZ (c : ℝ) ⟨c, rfl⟩ hc
  have hFD0 : 0 < Fr.D0 (Nat.succ_pos _) := Fr.D0_pos _
  refine ⟨Cβc * Fr.D0 (Nat.succ_pos _), Nat.mul_pos hCβc hFD0, ?_⟩
  -- from here on: the proof of `cfprmTerminal_of_prime`
  intro h Φ hΦ P hint hdeg hnn
  have hlc := cfOrb_leading_pos hdeg hnn
  set s := P.natDegree with hsdef
  set St : CTermSetup β Mh := ⟨Fr, B, t₀, (c : ℝ), s, h⟩ with hStdef
  have hStD0 : St.D0 = Fr.D0 (Nat.succ_pos _) := rfl
  rw [← hStD0]
  obtain ⟨w₀, hw₀⟩ := hterm h
  have hD0 : 0 < St.D0 := Fr.D0_pos _
  obtain ⟨c₀, c₁, Cmf, hc₀, -, w₁, hmf⟩ := cTermMarkerFailure_holds hW β hP hβZ (c : ℝ)
    ⟨c, rfl⟩ hc P hint hdeg hlc _ Mh Fr B hBε St.D0 hD0
  obtain ⟨ε₄, η₄, K₄, c₄, w₄, hε₄, hη₄, hc₄, h4'⟩ := h4 hW hGRH β hP hβZ c hc _ Mh o' hM0 St
    v₀ cmin rfl hspec Φ hΦ P hint rfl hdeg hnn D₁ Cβc hD₁ hD₁i hCβc
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / v₀) hβ1
  have hgap : 0 < cmin - 2 * v₀ := by linarith
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt ((h : ℝ) / ((c : ℝ) * (cmin - 2 * v₀))) hβ1
  set A3 := cTermA3 β s with hA3def
  set wb := w₀ + w₁ + w₂ + w₄ + 60 * (g0 β + N + 1) + 1 with hwb
  have hNβ0 : 0 < cTermNβ β := calgNβ_pos (β := β) (by linarith)
  have hNβe : cfprmNβ β = cTermNβ β := rfl
  set Cmf' := max Cmf 0 with hCmf'
  set K₄' := max K₄ 0 with hK₄'
  have hCmf'0 : 0 ≤ Cmf' := le_max_right _ _
  have hK₄'0 : 0 ≤ K₄' := le_max_right _ _
  have hb0 : 0 ≤ β ^ c₀ := Real.rpow_nonneg hβ0.le _
  have hb4 : 0 ≤ β ^ c₄ := Real.rpow_nonneg hβ0.le _
  set K : ℝ := 2 + Cmf' * β ^ c₀ + K₄' * β ^ c₄ with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hKC : max Cmf' 0 * β ^ c₀ ≤ K := by
    rw [max_eq_left hCmf'0]; linarith [mul_nonneg hK₄'0 hb4]
  have hK4 : max K₄ 0 * β ^ c₄ ≤ K := by linarith [mul_nonneg hCmf'0 hb0]
  have h2K : (2 : ℝ) ≤ K := by linarith [mul_nonneg hCmf'0 hb0, mul_nonneg hK₄'0 hb4]
  have hA3p : (0 : ℝ) < (A3 : ℝ) + 1 := by positivity
  set c₂ : ℝ := min (c₀ / ((A3 : ℝ) + 1)) (c₄ / ((A3 : ℝ) + 1)) with hc₂def
  set ε₁ : ℝ := min ε₄ (1 / (100 * ((A3 : ℝ) + 1))) with hε₁def
  refine ⟨_, inferInstance, inferInstance, lowFirst Mh, Fr, h,
    cfOrbTau h, D₁, hD₁, hD₁i, ε₁, c₂, η₄, K, 1, lt_min hε₄ (by positivity),
    lt_min (div_pos hc₀ hA3p) (div_pos hc₄ hA3p), hη₄, one_pos, hK0, (A3 + 1) * wb,
    fun R hR => ?_⟩
  set w := R / (A3 + 1) with hwdef
  have hw : wb ≤ w := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hR)
  have hw0 : w₀ ≤ w := by omega
  have hw1' : w₁ ≤ w := by omega
  have hw4 : w₄ ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  set R' := cTermR β s w with hR'def
  have hR'R : R' ≤ R := by
    simp only [hR'def, cTermR, hwdef]
    rw [mul_comm]; exact Nat.div_mul_le_self R (A3 + 1)
  have hwR : w ≤ R := Nat.div_le_self R (A3 + 1)
  set j := R - R' with hjdef
  have hRj : R = R' + j := by omega
  set L := cTermL β s w with hLdef
  have hLR' : L ≤ R' := by
    simp only [hLdef, hR'def, cTermL, cTermR]
    have := Nat.div_le_self w 3
    nlinarith
  have hwN : cTermL β s w + w / 5 + g0 β + N ≤ cTermA3 β s * w + 3 * w / 4 := by
    unfold cTermL; omega
  have hwh : (h : ℝ) / ((c : ℝ) * β ^ w) < cmin - 2 * v₀ := by
    have hpw : β ^ w₂ ≤ β ^ w := pow_le_pow_right₀ hβ1.le (by omega)
    have hcp : (0 : ℝ) < (c : ℝ) * β ^ w := mul_pos hc (pow_pos hβ0 _)
    rw [div_lt_iff₀ hcp]
    rw [div_lt_iff₀ (mul_pos hc hgap)] at hw₂
    calc (h : ℝ) < β ^ w₂ * ((c : ℝ) * (cmin - 2 * v₀)) := hw₂
      _ ≤ β ^ w * ((c : ℝ) * (cmin - 2 * v₀)) :=
          mul_le_mul_of_nonneg_right hpw (mul_pos hc hgap).le
      _ = (cmin - 2 * v₀) * ((c : ℝ) * β ^ w) := by ring
  have hmark := fun v => (hw₀ s w hw0 St.D0 hD0 v).1
  obtain ⟨a, U, hrepR, -, -, hctAll, -⟩ := hrt St.D0 R' hD0
  set x₁ := physPoint β (-((1 / (c : ℝ)) / ((St.D0 : ℝ) * β ^ R'))) with hx₁
  set M' := Cβc * St.D0 * cTermNβ β ^ R' with hM'def
  have hM' : 0 < M' := by positivity
  have hq : 0 < cTermNβ β ^ j := pow_pos hNβ0 _
  have hMod : cfprmM (Cβc * St.D0) (cfprmNβ β) R = cTermNβ β ^ j * M' := by
    simp only [cfprmM, hNβe, hM'def]; rw [hRj, pow_add]; ring
  have hMod' : cfprmM (Cβc * St.D0) (cfprmNβ β) R = Cβc * St.D0 * cTermNβ β ^ (R' + j) := by
    simp only [cfprmM, hNβe]; rw [← hRj]
  have hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (M' : ℝ) :=
    hrepR
  refine ⟨L, cfOrbRule Mh o' Φ, cfprtE St w, {ι // cfprtPHW c St o' Φ D₁ w ι},
    fun ι r => cfprtI St o' Φ w U x₁ ι.1 r, fun r => cfprtDelta St w U x₁ r, ?_,
    cfOrbRule_bounded Mh o' hΦ, ?_, ?_, fun r => cfprt_law_re_nonneg U (cfprt_fail_nonneg St w) _,
    ?_, ?_⟩
  · rw [one_mul]; exact_mod_cast hLR'.trans hR'R
  · -- clause 1: the finite tail
    intro v hv
    have hsucc : cTermLowSuccess β B (cTermRho Fr) (c : ℝ) St.D0 s w (v : ℝ) := not_not.mp hv
    obtain ⟨hlow, -, -⟩ := hsucc
    have h3 := (hw₀ s w hw0 St.D0 hD0 v).2.2 _ Mh o' Φ (creadSeq β (c : ℝ) Aut o dir z) hword
      (cfcmpTop β (Option (S → S) → Option (S → S)) ((v : ℝ) / (c : ℝ)) L)
      (by have := cfOrb_le_top (S := Option (S → S)) (β := β) ((v : ℝ) / (c : ℝ)) L; omega)
      (cfOrb_top_le _ _) hlow
    rw [cfOrb_cfcmpF_eq c Mh o' Φ D₁ L v, ← h3]
    rfl
  · -- clause 2: the table and failure laws on prescribed high words
    intro ι r
    exact cfprt_cl2_level hW hP hβZ c St hM0 hc ht₀ hv₀ hcmin hN hw1 hwN hwh hmark o' hΦ D₁ a U
      hM' hq hMod hrepR ι r h2K
  · -- clause 3: the all-class failure average
    intro b
    have hc3 := cfprt_cl3_final hW hP hβZ St hM0 hc ht₀ hv₀ hcmin hN hw1 hwN hwh hmark P hint rfl
      hdeg hnn a U hM' hrepR (hctAll P hint 0) (hmf w hw1').1 hq hMod b
    refine hc3.trans ?_
    have hd := cfprt_decay_le (c₂ := c₂) hβ1 hc₀.le A3 R (min_le_left _ _)
    have hpw : 0 ≤ (β ^ w) ^ (-c₀) := Real.rpow_nonneg (pow_nonneg hβ0.le _) _
    have hpR : 0 ≤ β ^ (-(c₂ * (R : ℝ))) := Real.rpow_nonneg hβ0.le _
    calc Cmf * (β ^ w) ^ (-c₀) ≤ Cmf' * (β ^ w) ^ (-c₀) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpw
      _ ≤ Cmf' * (β ^ c₀ * β ^ (-(c₂ * (R : ℝ)))) := mul_le_mul_of_nonneg_left hd hCmf'0
      _ = (Cmf' * β ^ c₀) * β ^ (-(c₂ * (R : ℝ))) := by ring
      _ ≤ K * β ^ (-(c₂ * (R : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hK₄'0 hb4]) hpR
  · -- clause 4: the growing-scale prime estimates
    intro X hX hRX b m₁ m₂ hm₁ hm₂
    have hX1 : 1 ≤ X := by linarith
    have hHX4 : β ^ w ≤ X ^ ε₄ := cfprt_pow_le_rpow hβ1 hX1 hwR hRX (min_le_left _ _)
    have hHXm : β ^ w ≤ X ^ ((1 : ℝ) / (100 * ((A3 : ℝ) + 1))) :=
      cfprt_pow_le_rpow hβ1 hX1 hwR hRX (min_le_right _ _)
    refine ⟨(cfprt_cl4_fail hnn St rfl w b hX1 hm₁ hm₂ (η := η₄)
      ((hmf w hw1').1 X hX1 hHXm b) hβ0).trans
        (cfprt_err_le hβ1 hc₀.le hX1 A3 R (min_le_left _ _) hKC), ?_⟩
    obtain ⟨m, lam, ιs, hPHW, hlam, hsum, hnorm⟩ :=
      h4' w hw4 a U hrepR j _ hMod' X hX hHX4 b m₁ m₂ hm₁ hm₂
    exact ⟨m, lam, fun k => ⟨ιs k, hPHW k⟩, hlam,
      hsum.trans (cfprt_err_le hβ1 hc₄.le hX1 A3 R (min_le_right _ _) hK4),
      hnorm.trans (cfprt_err_le hβ1 hc₄.le hX1 A3 R (min_le_right _ _) hK4)⟩

/-- Paper: c:finite-state-primes (proof), the terminal input with `M₀ = C_{β,c}D₀` chosen
before the cylinder and the polynomial, from `WeakFiniteness` and `GRHDirichlet`. -/
theorem cfprvTerminal_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : CFPrmTerminalHypUnif :=
  cfprvTerminal_of_prime hW hGRH (cfprt_primeHyp_of_split cfprtReachPHW_holds cfprtModeEval_holds)

end GelfondSarnak.PisotNumeration
