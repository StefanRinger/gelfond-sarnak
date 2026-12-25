import GelfondSarnak.PisotNumeration.CXFsmTypeII
import GelfondSarnak.PisotNumeration.CNegUFinal
import GelfondSarnak.PisotNumeration.CFCmSFinal

/-!
# The case-(B) sampling of window systems with the positive target

Paper, Proposition `c:arithmetic-sampling`, case (B) (`d ≥ 3` or `N(β) > 1`), in the form
used by the full-preperiod comparison in the proof of Theorem `c:full-automata`
(`CXFcmSampStatement β cxfcmRepP`): the actual summands of bounded window systems of case (B)
admit the local representations of case (B) with the positive target (`CNegLocalHyp`) on Type
I and Type II boxes. The box tests are those of the scalar case (B) (`cnegU4_typeI_box`,
`cnegU4_typeII_box`), packaged as `CXFsmBoxTestsI`/`CXFsmBoxTestsII`; the window systems enter
only through `cxfsm_typeI` and `cxfsm_typeII`.

The hypotheses are the weak finiteness property of Barge (`WeakFiniteness`) and
c:small-coefficients (`CSmallCoefficientsStatement`); part 2 of c:pisot-separation in case (B)
is `cnegSepTwo_holds`. The parameters are those of `cneg_sampling` with one copy (`S = {0}`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling, case (B), Type I: the box tests of case (B) with the
positive target (`CNegLocalHyp`), from `cnegU4_typeI_box`. -/
theorem cxfsm_boxI_pos (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (hsep : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CNegSepTwoAtScale β ε N)
    (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (S : Finset ℕ)
    (hS1 : P.natDegree = 1 → S.card = 1) (jstar : Fin S.card) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (hdυ : (dimP β : ℝ) * υ ≤ 1 / 100) :
    CXFsmBoxTestsI P hP1 S jstar hυ hL (fun ε N => CNegLocalHyp
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N) := by
  intro Ca JS hJS
  obtain ⟨ε₀, hε₀, h⟩ := cnegU4_typeI_box hP hd hsep hP1 (csmp4Bp P) (csmp4Bp_pos P)
    (Ca := Ca) hJS
  obtain ⟨hζ0, -, -, -⟩ := csmp4_K0_facts hP hd P.natDegree
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨C, Y₀, hC, hY₀, h'⟩ := h ε hε hεle _ hζ0 le_rfl
  refine ⟨C, Y₀, hC, hY₀, fun Y hY pp hBp hDst hCa hjj hinj hdiv has hmm hms A₀ L hA hL1 hL2 =>
    ?_⟩
  obtain ⟨bad, -, htr, hYnn, hw, hPLH⟩ := h' Y hY
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) rfl rfl
    (fun h => hS1 h) hdυ (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl) pp hBp hDst hCa hjj hinj hdiv has hmm hms A₀ L hA hL1 hL2
  exact ⟨bad, htr, hYnn, hw, hPLH⟩

/-- Paper: c:arithmetic-sampling, case (B), Type II: the box tests of case (B) with the
positive target (`CNegLocalHyp`) on the good multiplier pairs, from `cnegU4_typeII_box`. -/
theorem cxfsm_boxII_pos (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (hsep : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CNegSepTwoAtScale β ε N)
    (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hS1 : P.natDegree = 1 → S.card = 1) (jstar : Fin S.card) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (hdυ : (dimP β : ℝ) * υ ≤ csmp3Kappa P.natDegree / 8) {ζ : ℝ} (hζ0 : 0 < ζ)
    (hζ1 : ζ ≤ csmp3Zeta1 β P.natDegree) :
    CXFsmBoxTestsII P hP1 S jstar hυ hL (fun ε N => CNegLocalHyp
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N)
      ζ := by
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  set JS : ℝ := (S.max' hS : ℝ) + 1 with hJS_def
  have hJS1 : 1 ≤ JS := by have := Nat.cast_nonneg (α := ℝ) (S.max' hS); linarith
  have hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS := fun j => by
    have h1 := S.le_max' _ (csmp4_ccharEnum_mem S j)
    have : (ccharEnum S j : ℝ) ≤ (S.max' hS : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨ε₀, hε₀, h⟩ := cnegU4_typeII_box hP hd hsep hP1 (csmp4Bp P) (csmp4Bp_pos P)
    (csmp4A P) (Ca := Ca) hJS1 (fun l hl => hCa l hl) (csmp4_hint hPI) (csmp4_A_pos hlead)
    S.card Lstar
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨C, Y₀, hC, hY₀, h'⟩ := h ε hε hεle ζ hζ0 hζ1
  refine ⟨C, Y₀, hC, hY₀, fun Y hY M hMK hM => ?_⟩
  obtain ⟨good, -, hgcard, hgood⟩ := h' Y hY
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) rfl rfl
    rfl rfl (fun h => hS1 h) hυ.1.le hdυ (show (2 : ℝ) ≤ 2 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl) (show (2 : ℝ) ≤ 2 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl) (ccharEnum S) hjjJ
    (csmp4_ccharEnum_injective S) M (M : ℤ) hMK (by exact_mod_cast hM)
  refine ⟨good, hgcard, fun n hn pp ha hBp hjj hmm hDst A₀ L hA hL1 hL2 => ?_⟩
  obtain ⟨bad, -, htr, hYnn, hw, hPLH⟩ := hgood n hn pp ha hBp hjj hmm hDst A₀ L hA hL1 hL2
  exact ⟨bad, htr, hYnn, hw, hPLH⟩

/-- Paper: c:arithmetic-sampling, case (B), for window systems of case (B) with the positive
target (`cxfcmRepP`), in the form used by the proof of c:full-automata, assuming the weak
finiteness property of Barge and c:small-coefficients. -/
theorem cxfsm_sampling_pos (hW : WeakFiniteness) (hS : CSmallCoefficientsStatement) :
    ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepP := by
  intro β _ hP hint hcase P hPI hP1 hlead _ k
  have hd := two_le_dimP (β := β) hint
  have hcode := ctor_code_statement hP
  have hwin := ctor_window hW hP
  have hsep := cnegSepTwo_holds hS.1 β hP hint hcase
  have hF := hS.2 β hP hint
  have hν0 := csep_nu_pos hP hd
  obtain ⟨hζ10, hζK5', -, -⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ1 := csmp3Tau_le hP1
  have hκs0 := csmp3Kappa_pos hP1
  have hκs1 := csmp3Kappa_le hP1
  set s := P.natDegree with hs_def
  set ζ₁ := csmp3Zeta1 β s with hζ₁_def
  set d := dimP β with hd_def
  set κs := csmp3Kappa s with hκs_def
  set ν := csampNu β with hν_def
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hζ₁τ : ζ₁ ≤ csmp3Tau s :=
    le_trans (le_mul_of_one_le_right hζ10.le (by linarith)) hζK5'
  have hζ₁1 : ζ₁ ≤ 1 / 100 := by linarith
  set bexp : ℝ := ζ₁ / (10000 * ((s : ℝ) + 1)) with hbexp
  have hb0 : 0 < bexp := by positivity
  have hb4 : bexp ≤ 1 / 4 := by
    rw [hbexp, div_le_iff₀ (by positivity)]; nlinarith
  have hbζ : 4000 * (s : ℝ) * bexp ≤ ζ₁ := by
    rw [hbexp, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set ζ₂ : ℝ := bexp * ζ₁ with hζ₂
  have hζ₂0 : 0 < ζ₂ := by positivity
  have hζ₂₁ : ζ₂ ≤ ζ₁ := by
    rw [hζ₂]; exact mul_le_of_le_one_left hζ10.le (by linarith only [hb4])
  set υ : ℝ := κs / (100 * ((d : ℝ) + 1)) with hυ_def
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hυ0 : 0 < υ := by positivity
  have hdυ : (d : ℝ) * υ ≤ κs / 100 := by
    rw [hυ_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hυ : 0 < υ ∧ υ ≤ 1 / 10 := by
    refine ⟨hυ0, ?_⟩
    rw [hυ_def, div_le_iff₀ (by positivity)]; nlinarith
  set Lstar : ℝ := 3 + |1 / ν| + 3 * s / (ν * ζ₂ * bexp) + 2 * s / (ν * ζ₁) with hLstar
  have hL1 : 0 ≤ 3 * (s : ℝ) / (ν * ζ₂ * bexp) := by positivity
  have hL2 : 0 ≤ 2 * (s : ℝ) / (ν * ζ₁) := by positivity
  have hL : 2 + 1 / ν < Lstar := by
    have := le_abs_self (1 / ν)
    rw [hLstar]; linarith
  have hLsI : 2 * (s : ℝ) ≤ Lstar * ν * ζ₁ := by
    have h1 : 2 * (s : ℝ) / (ν * ζ₁) * (ν * ζ₁) = 2 * s := by field_simp
    have h2 : (2 * (s : ℝ) / (ν * ζ₁)) * (ν * ζ₁) ≤ Lstar * (ν * ζ₁) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hLstar]
      have := abs_nonneg (1 / ν)
      linarith
    rw [mul_assoc]; linarith
  have hLsII : 3 * (s : ℝ) ≤ Lstar * ν * ζ₂ * bexp := by
    have h1 : 3 * (s : ℝ) / (ν * ζ₂ * bexp) * (ν * ζ₂ * bexp) = 3 * s := by field_simp
    have h2 : (3 * (s : ℝ) / (ν * ζ₂ * bexp)) * (ν * ζ₂ * bexp) ≤
        Lstar * (ν * ζ₂ * bexp) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hLstar]
      have := abs_nonneg (1 / ν)
      linarith
    have e : Lstar * ν * ζ₂ * bexp = Lstar * (ν * ζ₂ * bexp) := by ring
    rw [e]; linarith
  -- one copy
  have hS0 : ({0} : Finset ℕ).Nonempty := Finset.singleton_nonempty 0
  have hS1 : P.natDegree = 1 → ({0} : Finset ℕ).card = 1 := fun _ => Finset.card_singleton 0
  have hnS : ({0} : Finset ℕ).card = 1 := Finset.card_singleton 0
  obtain ⟨jstar, -⟩ : ∃ j : Fin ({0} : Finset ℕ).card, j = ⟨0, by rw [hnS]; norm_num⟩ :=
    ⟨_, rfl⟩
  have hI := cxfsm_typeI hP hd hcode hwin hF P hPI hP1 hlead {0} hS0 k hυ hL hb0 hb4 hbζ hLsI
    jstar (fun ε N => CNegLocalHyp
      (ccharShape β s hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1 hυ hL) ε N)
    (fun _ _ _ h keep _ => cnegS_hyp_restrict h keep)
    (fun ε N hQ => cnegS_hyp_empty _ ε N (by norm_num [ccharShape]) (by norm_num [ccharShape])
      (by norm_num [ccharShape]) (by norm_num [ccharShape]) (by norm_num [ccharShape]) hQ)
    (cxfsm_boxI_pos hP hd hsep P hP1 {0} hS1 jstar hυ hL (by linarith only [hdυ, hκs1]))
  have hII := cxfsm_typeII hP hd hcode hwin hF P hPI hP1 hlead {0} hS0 k (ζ := ζ₂) hυ hL hb0 hb4
    hζ₂0 le_rfl hLsII jstar (fun ε N => CNegLocalHyp
      (ccharShape β s hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1 hυ hL) ε N)
    (fun _ _ _ h keep _ => cnegS_hyp_restrict h keep)
    (fun ε N hQ => cnegS_hyp_empty _ ε N (by norm_num [ccharShape]) (by norm_num [ccharShape])
      (by norm_num [ccharShape]) (by norm_num [ccharShape]) (by norm_num [ccharShape]) hQ)
    (cxfsm_boxII_pos hP hd hsep P hPI hP1 hlead {0} hS0 hS1 jstar hυ hL
      (by linarith only [hdυ, hκs0]) hζ₂0 hζ₂₁)
  have hen : ccharEnum ({0} : Finset ℕ) = fun _ => 0 := funext cfcmS_enum_zero
  rw [hen] at hI hII
  exact ⟨bexp, ζ₁, ζ₂, hb0, hb4, hζ₂0, hζ₂₁, _, _, rfl, hnS, rfl, hnS, hI, hII⟩

end GelfondSarnak.PisotNumeration
