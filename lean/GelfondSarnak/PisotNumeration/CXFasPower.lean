import GelfondSarnak.PisotNumeration.CXFtbNeg
import GelfondSarnak.PisotNumeration.CXFcmStatement
import GelfondSarnak.PisotNumeration.CFOrbConst
import GelfondSarnak.Pisot.FrameExists
import GelfondSarnak.PisotNumeration.CXStmtConcl

/-!
# The power clause of `c:full-automata` in case (B)

Paper, Appendix `pisot.tex`, Theorem `c:full-automata`, case `d ≥ 3` or `N_β > 1`.

## The dyadic estimate of `c:full-automata` on the shifts, case (B)

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, case `d ≥ 3` or `N_β > 1`:
"Otherwise Lemma `c:full-shift-coding` combines the cylinder's adjacent outputs into one machine
on the complete word of `v = P(n)+b`. Storing finite state transformations reverses readings;
the entry state selects a finite output table." and
"`T_+T_− − T̄_+T̄_− = (T_+ − T̄_+)T_− + T̄_+(T_− − T̄_−)` [...] Together with (c:full-centred) this
gives the dyadic estimate in case (B), uniformly for arbitrarily large `b`."

* `cxfas_normal`: a high-first full-preperiod reading bounded by one is the output `cxftbOut` of
  a digit machine ignoring high zeros (the added initial state of `creadSkip`, Section
  `c:frames`: "add an initial state ignoring leading zeros"), a radix step and an output bounded
  by one;
* `cxfas_out_split`: actual output = projected output + difference (`cxftbOut = cxftbProj +
  (cxfcmOut − cxfcmProj)`, the objects agree definitionally);
* `cxfas_shift_bound`: the dyadic estimate on the shifts, uniformly in `b ≥ 0`: the projected
  part by the table law `CXFtbOrbitSum`, the difference by the centred comparison
  `CXFcmStatement` (equation (c:full-centred)).

## The power clause of `c:full-automata`, case (B)

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`: "For constant `P` use Theorem
`a:polynomial-twist`. Otherwise Lemma `c:full-shift-coding` combines the cylinder's adjacent
outputs into one machine on the complete word of `v = P(n)+b`. [...] Apply the concluding
argument of Theorem `c:residue-orbits`: uniformity in `b ≥ 0` gives all orbit points".

For a sequence `a` with finitely many values:

* `cxfas_const_power`: constant `P`, from `a:polynomial-twist` (`cfOrb_twist_cut`), for every
  finitely-valued sequence;
* `cxfas_cyl_shift`: the cylinder readout along the shifted orbit is the cylinder sequence
  `v ↦ Φ(a(v), …, a(v + h − 1))` at `P(n) + b`;
* `cxfas_orbPower_caseB`: the power estimate `CXStmtOrbPower a` for a high-first full-preperiod
  reading `a` in case `d ≥ 3` or `N_β > 1`: truncation of the cylinder to the finite value set,
  the cylinder machine of `c:full-shift-coding` (`cxfsc_full_cylinder`), the dyadic estimate on
  the shifts (`cxfas_shift_bound`) and density of the shift orbit in `X_a`
  (`cfOrb_sum_closure`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

section Machine

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-! ### Normal form of a bounded full-preperiod reading -/

/-- Truncation of a complex number to the closed unit disc (zero outside). -/
def cxfasClip (w : ℂ) : ℂ := if ‖w‖ ≤ 1 then w else 0

theorem cxfas_clip_norm_le (w : ℂ) : ‖cxfasClip w‖ ≤ 1 := by
  unfold cxfasClip
  split_ifs with h
  · exact h
  · simp

theorem cxfas_clip_eq {w : ℂ} (h : ‖w‖ ≤ 1) : cxfasClip w = w := by
  simp [cxfasClip, h]

variable {β : ℝ}

/-- Paper, proof of c:full-automata and Section `c:frames` ("add an initial state ignoring
leading zeros"): a high-first full-preperiod reading bounded by one is `cxftbOut M rad o` for a
digit machine `M` ignoring high zeros, a radix step `rad` and an output `o` bounded by one. -/
theorem cxfas_normal (hβ : 1 < β) {c : ℕ → ℂ} (hc : CXFscIsFull β .highFirst c)
    (hb : ∀ v, ‖c v‖ ≤ 1) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (M : Automaton (⌊β⌋₊ + 1) S)
      (rad : S → S) (o : S → ℝ → ℂ), M.step 0 M.initial = M.initial ∧
        (∀ s x, ‖o s x‖ ≤ 1) ∧ ∀ v, c v = cxftbOut M rad o v := by
  obtain ⟨S, i1, i2, δ, s₀, o, rfl⟩ := hc
  set M := cxfscDigitMachine δ s₀ with hMdef
  refine ⟨Option S, inferInstance, inferInstance, creadSkip M,
    fun t => some (δ none (t.getD s₀)), fun t x => cxfasClip (o (t.getD s₀) x),
    by simp [creadSkip], fun _ _ => cxfas_clip_norm_le _, fun v => ?_⟩
  have hw := creadWord_noLeadZero hβ (Nat.cast_nonneg (α := ℝ) v)
  have hpad := creadSkip_run_pad M hw 0
  simp only [List.replicate_zero, List.nil_append] at hpad
  have hrad : (fun t : Option S => some (δ none (t.getD s₀)))
      ((creadSkip M).run (toLetters β (creadWord β (v : ℝ))) (creadSkip M).initial) =
      some (δ none (M.run (toLetters β (creadWord β (v : ℝ))) M.initial)) := by
    rw [hpad]
    split_ifs with h0
    · rw [h0]; rfl
    · rfl
  have e1 : cxftbOut (creadSkip M) (fun t => some (δ none (t.getD s₀)))
      (fun t x => cxfasClip (o (t.getD s₀) x)) v =
      cxfasClip (cxftbOut M (δ none) o v) := by
    unfold cxftbOut
    rw [hrad, creadSkip_run_some]
    rfl
  rw [e1, ← cxftb_fullSeq_eq_out, cxfas_clip_eq (hb v)]

/-! ### Actual output = projected output + difference -/

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper, proof of c:full-automata: the actual output is the projected output
`ā = o T̄_+ T̄_− e_in` plus the centred difference `a − ā`. -/
theorem cxfas_out_split (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (v : ℕ) :
    cxftbOut M rad o v = cxftbProj FrP FrN rad o v +
      (cxfcmOut M rad o v - cxfcmProj FrP FrN rad o v) := by
  have e1 : cxfcmOut M rad o v = cxftbOut M rad o v := rfl
  have e2 : cxfcmProj FrP FrN rad o v = cxftbProj FrP FrN rad o v := rfl
  rw [e1, e2]
  ring

/-- The weighted twisted sum of the actual output splits into the projected sum and the
comparison sum of (c:full-centred). -/
theorem cxfas_sum_split (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (I : Finset ℕ) (u : ℕ → ℂ) (P : Polynomial ℚ) (b : ℕ) (Q₀ : Polynomial ℝ) :
    ∑ n ∈ I, u n * eR (Q₀.eval (n : ℝ)) * cxftbOut M rad o ((intEval P n).toNat + b) =
      ∑ n ∈ I, u n * eR (Q₀.eval (n : ℝ)) * cxftbProj FrP FrN rad o ((intEval P n).toNat + b) +
      ∑ n ∈ I, u n * cxfcmSummand FrP FrN rad o P b Q₀ n := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cxfas_out_split FrP FrN rad o]
  unfold cxfcmSummand cxfcmArg
  ring

/-! ### The dyadic estimate on the shifts, case (B) -/

/-- Paper: c:full-automata, case `d ≥ 3` or `N_β > 1` ("Together with (c:full-centred) this
gives the dyadic estimate in case (B), uniformly for arbitrarily large `b`"): for a high-first
full-preperiod reading `c` bounded by one and a nonconstant integer-valued `P` nonnegative on the
positive integers, the twisted sums of `c((P(n))_+ + b)` with `u ∈ {μ, λ}` are `O(X^{1−η})`,
uniformly in the shift `b ≥ 0`, intervals, progressions and twists of degree `≤ k`. The
projected part is the table law `CXFtbOrbitSum`, the difference the centred comparison
`CXFcmStatement`. -/
theorem cxfas_shift_bound (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hNeg : CNegativeFrequency)
    (hCmp : CXFcmStatement) (hTab : CXFtbOrbitSum) {β : ℝ} [Fact (IsIntegral ℤ β)]
    (hP : IsPisot β) (hint : ∀ m : ℤ, β ≠ m) (hB : 3 ≤ dimP β ∨ 1 < cTermNβ β)
    {c : ℕ → ℂ} (hc : CXFscIsFull β .highFirst c) (hb : ∀ v, ‖c v‖ ≤ 1)
    {P : Polynomial ℚ} (hPi : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (k : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ (b : ℕ) (cut : ProgressionCut), cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            c ((intEval P n).toNat + b)‖ ≤ C * X ^ (1 - η) := by
  obtain ⟨S, _, _, M, rad, o, hM0, ho, hco⟩ := cxfas_normal hP.2.1 hc hb
  have FrP : PisotFrame (lowFirst M) β :=
    Classical.choice (exists_pisotFrame (lowFirst M) β hP.2.1 (g0_spec hP) (Nat.succ_pos _))
  have hlead := cfOrb_leading_pos hdeg hnn
  obtain ⟨η₁, C₁, hη₁, h1⟩ := hTab hW hGRH hNeg β hP hint hB S M hM0 FrP FrP rad o ho P hPi hdeg
    hlead hnn k
  obtain ⟨η₂, C₂, hη₂, h2⟩ := hCmp β hP hint hB S M hM0 FrP FrP rad o ho P hPi hdeg hlead hnn k
  refine ⟨min η₁ η₂, max C₁ 0 + max C₂ 0, lt_min hη₁ hη₂,
    fun X hX u hu b cut hcut Q₀ hQ₀ => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hr1 : X ^ (1 - η₁) ≤ X ^ (1 - min η₁ η₂) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left η₁ η₂])
  have hr2 : X ^ (1 - η₂) ≤ X ^ (1 - min η₁ η₂) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right η₁ η₂])
  have hp0 : 0 ≤ X ^ (1 - min η₁ η₂) := Real.rpow_nonneg (by linarith) _
  have hs := cxfas_sum_split FrP FrP rad o (cut.indices ⌊X⌋₊) (fun n => (u.value n : ℂ)) P b Q₀
  simp only [← hco] at hs
  rw [hs]
  have e1 := h1 X hX u hu b cut hcut Q₀ hQ₀
  have e2 := h2 X hX u b cut hcut Q₀ hQ₀
  calc _ ≤ ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
          cxftbProj FrP FrP rad o ((intEval P n).toNat + b)‖ +
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * cxfcmSummand FrP FrP rad o P b Q₀ n‖ :=
        norm_add_le _ _
    _ ≤ max C₁ 0 * X ^ (1 - min η₁ η₂) + max C₂ 0 * X ^ (1 - min η₁ η₂) := by
        refine add_le_add (e1.trans ?_) (e2.trans ?_)
        · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)).trans
            (mul_le_mul_of_nonneg_left hr1 (le_max_right _ _))
        · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)).trans
            (mul_le_mul_of_nonneg_left hr2 (le_max_right _ _))
    _ = (max C₁ 0 + max C₂ 0) * X ^ (1 - min η₁ η₂) := by ring

end Machine

section Power

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

variable {a : ℕ → ℂ}

/-- The values of the shifts of a point of `X_a` lie in the finite value set of `a`. -/
theorem cxfas_closure_vals (ha : (Set.range a).Finite) {x : ℕ → ℂ} (hx : x ∈ cfOrbClosure a)
    (m i : ℕ) : cfOrbShift m x i ∈ ha.toFinset :=
  ha.mem_toFinset.2 (cfOrb_mem_range ha (cfOrb_shift_mem hx m) i)

/-- Paper, c:full-automata, constant `P`: Theorem `a:polynomial-twist`, for every
finitely-valued sequence. -/
theorem cxfas_const_power (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (ha : (Set.range a).Finite) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {P : Polynomial ℚ}
    (hP : P.natDegree = 0) (k : ℕ) :
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure a,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤ C * X ^ (1 - η) := by
  obtain ⟨C, hC, htw⟩ := cfOrb_twist_cut hGRH k
  set V := ha.toFinset
  set B := cfOrbTruncBound Φ V
  refine ⟨GRH.polynomialExponent k, C * B, GRH.polynomialExponent_pos k,
    fun X hX x hx u hu cut hcut Q₀ hQ₀ => ?_⟩
  have hκ : ‖cfOrbCyl Φ (cfOrbShift (intEval P 0).toNat x)‖ ≤ B := by
    rw [← cfOrb_cyl_trunc Φ (cxfas_closure_vals ha hx _)]
    exact cfOrb_trunc_le Φ V _
  simp_rw [cfOrb_intEval_const hP]
  rw [← Finset.sum_mul, norm_mul]
  calc _ ≤ C * X ^ (1 - GRH.polynomialExponent k) * B :=
        mul_le_mul (htw X hX u hu cut hcut Q₀ hQ₀) hκ (norm_nonneg _)
          (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))
    _ = C * B * X ^ (1 - GRH.polynomialExponent k) := by ring

/-- The cylinder readout along the shifted orbit is the cylinder sequence at the shifted
argument. -/
theorem cxfas_cyl_shift {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (m b : ℕ) :
    cfOrbCyl Φ (cfOrbShift m (cfOrbShift b a)) = (fun v => Φ fun i : Fin h => a (v + i)) (m + b) := by
  simp only [cfOrbCyl, cfOrbShift]
  congr 1
  funext j
  congr 1
  omega

/-- Paper: c:full-automata, power clause, case `d ≥ 3` or `N_β > 1`: for a finitely-valued
high-first full-preperiod reading `a`, the power estimate eq:main-pisot-orbit holds (fixed
cylinders, `u ∈ {μ, λ}`, uniformly in `x ∈ X_a`, intervals, progressions and twists), from
Barge's weak finiteness, Dirichlet GRH, `c:negative-frequency`, the centred comparison
`CXFcmStatement` and the table law `CXFtbOrbitSum`. -/
theorem cxfas_orbPower_caseB (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hNeg : CNegativeFrequency)
    (hCmp : CXFcmStatement) (hTab : CXFtbOrbitSum) {β : ℝ} [Fact (IsIntegral ℤ β)]
    (hP : IsPisot β) (hint : ∀ m : ℤ, β ≠ m) (hB : 3 ≤ dimP β ∨ 1 < cTermNβ β)
    (hfull : CXFscIsFull β .highFirst a) (ha : (Set.range a).Finite) : CXStmtOrbPower a := by
  intro h Φ P hPi hnn k
  by_cases hdeg : P.natDegree = 0
  · exact cxfas_const_power hGRH ha Φ hdeg k
  have hdeg1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
  set V := ha.toFinset with hVdef
  set Bt := cfOrbTruncBound Φ V with hBtdef
  have hBt : 0 ≤ Bt := cfOrb_truncBound_nonneg Φ V
  set Φ₁ : (Fin h → ℂ) → ℂ := fun y => cfOrbTrunc Φ V y / ((Bt + 1 : ℝ) : ℂ) with hΦ₁def
  have hBt1 : ‖((Bt + 1 : ℝ) : ℂ)‖ = Bt + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hΦ₁ : ∀ y, ‖Φ₁ y‖ ≤ 1 := fun y => by
    rw [hΦ₁def, norm_div, hBt1, div_le_one (by linarith)]
    exact (cfOrb_trunc_le Φ V y).trans (by linarith)
  have hc := cxfsc_full_cylinder hP hint hfull h Φ₁ .highFirst
  obtain ⟨η, C, hη, hsb⟩ := cxfas_shift_bound hW hGRH hNeg hCmp hTab hP hint hB hc
    (fun v => hΦ₁ _) hPi hdeg1 hnn k
  refine ⟨η, (Bt + 1) * C, hη, fun X hX x hx u hu cut hcut Q₀ hQ₀ => ?_⟩
  have hcyl : ∀ n, cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) =
      ((Bt + 1 : ℝ) : ℂ) * cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x) := fun n => by
    have hne : ((Bt + 1 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; linarith
    simp only [cfOrbCyl, hΦ₁def]
    rw [mul_div_cancel₀ _ hne]
    exact (cfOrb_trunc_eq Φ fun j => cxfas_closure_vals ha hx _ _).symm
  have hcl := cfOrb_sum_closure ha (cut.indices ⌊X⌋₊)
    (fun n => (u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) (fun n => (intEval P n).toNat) Φ₁
    (fun b => by
      simp only [cxfas_cyl_shift Φ₁]
      exact hsb X hX u hu b cut hcut Q₀ hQ₀) hx
  simp_rw [hcyl]
  have hrw : ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
      (((Bt + 1 : ℝ) : ℂ) * cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x)) =
      ((Bt + 1 : ℝ) : ℂ) * ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, norm_mul, hBt1, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcl (by linarith)

end Power

end GelfondSarnak.PisotNumeration
