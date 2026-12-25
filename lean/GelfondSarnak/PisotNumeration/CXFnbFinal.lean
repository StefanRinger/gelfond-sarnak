import GelfondSarnak.PisotNumeration.CXFnbBoxI
import GelfondSarnak.PisotNumeration.CXFnbBoxIIStmt
import GelfondSarnak.PisotNumeration.CXFbxMain

/-!
# The case-(B) sampling with the negative target and the centred comparison

Paper, Lemma `c:negative-window` ("its arithmetic realization") and Proposition
`c:arithmetic-sampling`, case (B), for the window systems with the negative retained window.

* `cxfnb_boxI`: the Type I box tests of `CXFnwLocalHyp` (one copy) for `υ ≤ υ₀`;
* `cxfnb_sampling_of_box`: the sampling statement from box tests for `υ ≤ υ₀` only (the
  arithmetic `υ` is decreased to `min(κ_s/(100(d+1)), υ₀)`);
* `cxfnb_sampling_neg`: `CXFcmSampStatement β cxfcmRepN` for the bases of case (B), from Barge's
  weak finiteness, c:small-coefficients and the Type II box tests (`CXFnbBoxIIStatement`);
* `cxfnb_comparison`: Theorem `c:full-automata`, (c:full-centred) (`CXFcmStatement`).

The box tests are used only for `υ ≤ υ₀(β)`: for all `υ` with `dυ ≤ κ_s/100` they do not follow from
c:negative-frequency (the root test with the negative target needs
`|φ_{R_{*,-}}(ℓ)| ≫ N^{-1/2}` for `|ℓ| ≤ N^υ`, which the ineffective `η` of
c:negative-frequency gives only for `υ ≤ υ₀(β)`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:negative-window on the Type I boxes of c:arithmetic-sampling (case (B), one
copy): the box tests of `CXFnwLocalHyp` for `υ ≤ υ₀`. -/
theorem cxfnb_boxI (hP : IsPisot β) (hd : 2 ≤ dimP β) (hF : CXFnbFreq β)
    (hopp : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CXFnwSepOppAtScale β ε N) :
    ∃ υ₀ : ℝ, 0 < υ₀ ∧ ∀ (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
      (jstar : Fin ({0} : Finset ℕ).card) {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10)
      (hL : 2 + 1 / csampNu β < Lstar), (dimP β : ℝ) * υ ≤ 1 / 100 → υ ≤ υ₀ →
      CXFsmBoxTestsI P hP1 {0} jstar hυ hL (fun ε N => CXFnwLocalHyp
        (ccharShape β P.natDegree hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1
          hυ hL) ε N) := by
  obtain ⟨υ₀, hυ₀, hbox⟩ := cxfnb_typeI_box hP hd hF hopp
  refine ⟨υ₀, hυ₀, fun P hP1 jstar υ Lstar hυ hL hdυ hυυ₀ => ?_⟩
  intro Ca JS hJS
  obtain ⟨ε₀, hε₀, h⟩ := hbox hP1 (csmp4Bp P) (csmp4Bp_pos P) (Ca := Ca) hJS
  obtain ⟨hζ0, -, -, -⟩ := csmp4_K0_facts hP hd P.natDegree
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨C, Y₀, hC, hY₀, h'⟩ := h ε hε hεle _ hζ0 le_rfl
  refine ⟨C, Y₀, hC, hY₀, fun Y hY pp hBp hDst hCa hjj hinj hdiv has hmm hms A₀ L hA hL1 hL2 =>
    ?_⟩
  obtain ⟨bad, -, htr, hYnn, hw, hPLH⟩ := h' Y hY
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1 hυ
      hL) rfl rfl (Finset.card_singleton 0) hdυ hυυ₀ (show (2 : ℝ) ≤ 2 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl) pp hBp hDst hCa hjj hinj hdiv has hmm hms A₀ L hA hL1 hL2
  exact ⟨bad, htr, hYnn, hw, hPLH⟩

set_option maxHeartbeats 1000000 in
/-- Paper: c:arithmetic-sampling, case (B), for window systems of case (B) and a family of
test predicates `Hyp sh ε N`, closed under deleting atoms and true for the empty measure, given
the box tests with one copy on Type I and Type II boxes for the arithmetic parameters
`υ ≤ υ₀` only, and `c:negative-frequency` (`hF`). As `cxfsm_sampling_of_box`, with
`υ = min(κ_s/(100(d+1)), υ₀)` (c:negative-window: "Decrease the arithmetic `υ`"). -/
theorem cxfnb_sampling_of_box (hW : WeakFiniteness) (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    (hF : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Real.exp (η * j) →
        csampRho β ^ j * Real.exp (-(δ * j)) ≤ ‖cnegFreq β k j‖)
    (Hyp : (sh : CSampLocalShape β) → ℝ → ℝ → CSampLocalData sh → Prop)
    (hres : ∀ (sh : CSampLocalShape β) (ε N : ℝ) (data : CSampLocalData sh), Hyp sh ε N data →
      ∀ (keep : Fin data.count → Prop) [DecidablePred keep], Hyp sh ε N (csmp4Restrict data keep))
    (hemp : ∀ (sh : CSampLocalShape β) (ε N : ℝ), 0 ≤ sh.massBound → 0 ≤ sh.slopeBound →
      0 ≤ sh.Cdom → 0 ≤ sh.C₁ → 0 ≤ sh.CF → 0 < csampQ β ε N → Hyp sh ε N (csmp4Empty sh))
    (υ₀ : ℝ) (hυ₀ : 0 < υ₀)
    (hbox : ∀ (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (jstar : Fin ({0} : Finset ℕ).card)
      {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar),
      IntegerValued P → 0 < P.leadingCoeff →
      (dimP β : ℝ) * υ ≤ csmp3Kappa P.natDegree / 100 → υ ≤ υ₀ →
      CXFsmBoxTestsI P hP1 {0} jstar hυ hL (Hyp _) ∧
      ∀ ζ : ℝ, 0 < ζ → ζ ≤ csmp3Zeta1 β P.natDegree →
        CXFsmBoxTestsII P hP1 {0} jstar hυ hL (Hyp _) ζ) :
    CXFcmSampStatement β
      (fun sh k ε N Fl Y G J err => CXFsmRepG (Hyp sh ε N) ε N k Fl Y G J err) := by
  intro P hPI hP1 hlead _ k
  have hd := two_le_dimP (β := β) hint
  have hcode := ctor_code_statement hP
  have hwin := ctor_window hW hP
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
  set υ' : ℝ := κs / (100 * ((d : ℝ) + 1)) with hυ'_def
  set υ : ℝ := min υ' υ₀ with hυ_def
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hυ'0 : 0 < υ' := by positivity
  have hυ0 : 0 < υ := lt_min hυ'0 hυ₀
  have hυυ' : υ ≤ υ' := min_le_left _ _
  have hυυ₀ : υ ≤ υ₀ := min_le_right _ _
  have hdυ' : (d : ℝ) * υ' ≤ κs / 100 := by
    rw [hυ'_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hdυ : (d : ℝ) * υ ≤ κs / 100 :=
    le_trans (mul_le_mul_of_nonneg_left hυυ' hd0) hdυ'
  have hυ : 0 < υ ∧ υ ≤ 1 / 10 := by
    refine ⟨hυ0, hυυ'.trans ?_⟩
    rw [hυ'_def, div_le_iff₀ (by positivity)]; nlinarith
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
  have hnS : ({0} : Finset ℕ).card = 1 := Finset.card_singleton 0
  obtain ⟨jstar, -⟩ : ∃ j : Fin ({0} : Finset ℕ).card, j = ⟨0, by rw [hnS]; norm_num⟩ :=
    ⟨_, rfl⟩
  obtain ⟨hbI, hbII⟩ := hbox P hP1 jstar hυ hL hPI hlead hdυ hυυ₀
  have hI := cxfsm_typeI hP hd hcode hwin hF P hPI hP1 hlead {0} hS0 k hυ hL hb0 hb4 hbζ hLsI
    jstar (Hyp _) (fun ε N data h keep _ => hres _ ε N data h keep)
    (fun ε N hQ => hemp _ ε N (by norm_num [ccharShape]) (by norm_num [ccharShape])
      (by norm_num [ccharShape]) (by norm_num [ccharShape]) (by norm_num [ccharShape]) hQ) hbI
  have hII := cxfsm_typeII hP hd hcode hwin hF P hPI hP1 hlead {0} hS0 k (ζ := ζ₂) hυ hL hb0 hb4
    hζ₂0 le_rfl hLsII jstar (Hyp _) (fun ε N data h keep _ => hres _ ε N data h keep)
    (fun ε N hQ => hemp _ ε N (by norm_num [ccharShape]) (by norm_num [ccharShape])
      (by norm_num [ccharShape]) (by norm_num [ccharShape]) (by norm_num [ccharShape]) hQ)
    (hbII ζ₂ hζ₂0 hζ₂₁)
  have hen : ccharEnum ({0} : Finset ℕ) = fun _ => 0 := funext cfcmS_enum_zero
  rw [hen] at hI hII
  exact ⟨bexp, ζ₁, ζ₂, hb0, hb4, hζ₂0, hζ₂₁, _, _, rfl, hnS, rfl, hnS, hI, hII⟩

/-- Paper: c:arithmetic-sampling, case (B), for the window systems of case (B) with the
negative target (`cxfcmRepN`), from the weak finiteness property of Barge, c:small-coefficients
and the Type II box tests of c:negative-window (`CXFnbBoxIIStatement`). -/
theorem cxfnb_sampling_neg (hW : WeakFiniteness) (hS : CSmallCoefficientsStatement)
    (hII : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFnbBoxIIStatement β) :
    ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepN := by
  intro β _ hP hne hB
  have hint : ∀ n : ℤ, (n : ℝ) ≠ β := fun n h => hne n h.symm
  have hd := two_le_dimP (β := β) hint
  have hF : CXFnbFreq β := hS.2 β hP hint
  have hopp := cxfnw_sepOpp_holds hS.1 β hP hint hB
  obtain ⟨υ₁, hυ₁, hI⟩ := cxfnb_boxI hP hd hF hopp
  obtain ⟨υ₂, hυ₂, hII'⟩ := hII β hP hint hB
  refine cxfnb_sampling_of_box hW hP hint (hS.2 β hP hint) (fun sh ε N => CXFnwLocalHyp sh ε N)
    (fun _ _ _ _ h keep _ => cxfsm_hypN_restrict h keep)
    (fun sh ε N h1 h2 h3 h4 h5 hQ => cxfsm_hypN_empty sh ε N h1 h2 h3 h4 h5 hQ)
    (min υ₁ υ₂) (lt_min hυ₁ hυ₂)
    (fun P hP1 jstar _ _ hυ hL hPI hlead hdυ hυυ₀ => ⟨?_, fun ζ hζ0 hζ1 =>
      hII' P hP1 jstar hυ hL hPI hlead hdυ (hυυ₀.trans (min_le_right _ _)) ζ hζ0 hζ1⟩)
  have hκ := csmp3Kappa_le hP1
  exact hI P hP1 jstar hυ hL (hdυ.trans (by linarith)) (hυυ₀.trans (min_le_left _ _))

/-- Paper: Theorem `c:full-automata`, (c:full-centred), from Barge's weak finiteness,
c:small-coefficients and the Type II box tests of c:negative-window for the bases of
case (B). -/
theorem cxfnb_comparison (hW : WeakFiniteness) (hS : CSmallCoefficientsStatement)
    (hII : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFnbBoxIIStatement β) : CXFcmStatement :=
  cxfcm_comparison_of_sampling hW hS
    (fun β _ hP hne hB => cxfsm_sampling_pos hW hS β hP (fun n h => hne n h.symm) hB)
    (cxfnb_sampling_neg hW hS hII)

end GelfondSarnak.PisotNumeration
