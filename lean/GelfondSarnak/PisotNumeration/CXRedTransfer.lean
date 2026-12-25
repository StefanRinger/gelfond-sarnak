import GelfondSarnak.PisotNumeration.CXStmtConcl

/-!
# Reduction to case 1 by identities of sequences

Paper, Appendix `pisot.tex`, proof of Theorem `c:finite-state-orbit`: "The trace-address case
is reduced by Theorem `c:trace-address` to the first case with `c = 1/m`. A reversed reading
and all zero conventions were converted to low-to-high finite states in Section `c:frames`."

All case-1 statements quantify over the sequences `creadSeq β c A o dir z`; the conclusions are
the predicates `CXStmtPartTwoConcl`, `CXStmtPartThreeConcl` of `CXStmtConcl.lean`. A sequence
that *is* a case-1 sequence therefore inherits every conclusion by rewriting. This file provides
the identities used by the extensions.

* `cxred_creadSeq_map`: a fixed letter map `g` of a case-1 sequence is a case-1 sequence (output
  `g ∘ o`, value at zero mapped by `g`).
* `cxred_creadSeq_pair`: a fixed combination `g(a₁(v), a₂(v))` of two case-1 readings of the
  same digits (automata in arbitrary directions, with their own zero conventions) is a case-1
  sequence, read high first (product of the high-first machines of `c:frames`).
* `cxred_bridge`: the output form of Theorem `c:trace-address` (`Pisot.TraceAddressTheorem`: a
  machine on the padded greedy digits of `mv`, for every admissible number of places) is the
  case-1 sequence `creadSeq β (1/m) M o .highFirst (some a₀)`, with any prescribed value at zero.
* `CXRedAllCase1 β Pred`: the predicate `Pred` holds for all case-1 sequences in the base `β`;
  `cxred_allCase1_orbPower`, …, `cxred_allCase1_partThree` obtain it from the case-1 statements.
* `cxred_of_eq`, `cxred_of_map`, `cxred_of_pair`: transfer along an identity
  `a = creadSeq β c A o dir z`, a letter map, or a product of two readings;
  `cxred_of_traceOutput`: every case-1 conclusion for the trace-address output form, with
  `c = 1/m` and any prescribed value at zero.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ}

/-! ### Letter maps and products of readings -/

section Maps

variable {S : Type}

/-- A letter map of a reading convention is the reading convention with the mapped output. -/
theorem cxred_creadOutput_map {q : ℕ} (A : Automaton (q + 1) S) (o : S → ℂ) (dir : CReadDir)
    (z : Option ℂ) (g : ℂ → ℂ) (w : List (Fin (q + 1))) :
    g (creadOutput A o dir z w) = creadOutput A (g ∘ o) dir (z.map g) w := by
  unfold creadOutput
  split_ifs
  · cases z <;> rfl
  · rfl

/-- Paper, c:frames: a fixed letter map of a case-1 sequence is a case-1 sequence. -/
theorem cxred_creadSeq_map (c : ℝ) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir)
    (z : Option ℂ) (g : ℂ → ℂ) :
    (fun v => g (creadSeq β c A o dir z v)) = creadSeq β c A (g ∘ o) dir (z.map g) := by
  funext v
  exact cxred_creadOutput_map A o dir z g _

variable {S₁ S₂ : Type}

/-- The product of the high-first machines (ignoring leading zeros) of two readings. -/
def cxredPairAut {q : ℕ} (A₁ : Automaton (q + 1) S₁) (dir₁ : CReadDir)
    (A₂ : Automaton (q + 1) S₂) (dir₂ : CReadDir) :
    Automaton (q + 1) (Option (S₁ → S₁) × Option (S₂ → S₂)) where
  initial := ((creadHigh A₁ dir₁).initial, (creadHigh A₂ dir₂).initial)
  step d p := ((creadHigh A₁ dir₁).step d p.1, (creadHigh A₂ dir₂).step d p.2)

theorem cxredPairAut_run {q : ℕ} (A₁ : Automaton (q + 1) S₁) (dir₁ : CReadDir)
    (A₂ : Automaton (q + 1) S₂) (dir₂ : CReadDir) (w : List (Fin (q + 1)))
    (p : Option (S₁ → S₁) × Option (S₂ → S₂)) :
    (cxredPairAut A₁ dir₁ A₂ dir₂).run w p =
      ((creadHigh A₁ dir₁).run w p.1, (creadHigh A₂ dir₂).run w p.2) := by
  induction w generalizing p with
  | nil => rfl
  | cons d w ih => exact ih _

/-- The output of the product machine. -/
def cxredPairOut (A₁ : Automaton (⌊β⌋₊ + 1) S₁) (o₁ : S₁ → ℂ) (z₁ : Option ℂ)
    (A₂ : Automaton (⌊β⌋₊ + 1) S₂) (o₂ : S₂ → ℂ) (z₂ : Option ℂ) (g : ℂ → ℂ → ℂ)
    (p : Option (S₁ → S₁) × Option (S₂ → S₂)) : ℂ :=
  g (creadHighOut A₁ o₁ z₁ p.1) (creadHighOut A₂ o₂ z₂ p.2)

/-- Paper, c:frames ("Fixed products of machines are treated by the product state set"): a
fixed combination of two case-1 readings of the genuine digits of `v/c`, in arbitrary
directions and with their own values at zero, is one case-1 reading, high first. -/
theorem cxred_creadSeq_pair (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (A₁ : Automaton (⌊β⌋₊ + 1) S₁) (o₁ : S₁ → ℂ) (dir₁ : CReadDir) (z₁ : Option ℂ)
    (A₂ : Automaton (⌊β⌋₊ + 1) S₂) (o₂ : S₂ → ℂ) (dir₂ : CReadDir) (z₂ : Option ℂ)
    (g : ℂ → ℂ → ℂ) :
    (fun v => g (creadSeq β c A₁ o₁ dir₁ z₁ v) (creadSeq β c A₂ o₂ dir₂ z₂ v)) =
      creadSeq β c (cxredPairAut A₁ dir₁ A₂ dir₂) (cxredPairOut A₁ o₁ z₁ A₂ o₂ z₂ g) .highFirst
        (some (g (z₁.getD (o₁ A₁.initial)) (z₂.getD (o₂ A₂.initial)))) := by
  funext v
  have hx : (0 : ℝ) ≤ (v : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
  have hw := creadWord_noLeadZero hβ hx
  unfold creadSeq
  set w := toLetters β (creadWord β ((v : ℝ) / c))
  by_cases h0 : w = []
  · simp only [creadOutput, h0, ↓reduceIte, Option.getD_some]
  · have e₁ := cread_high_spec A₁ o₁ dir₁ z₁ hw 0
    have e₂ := cread_high_spec A₂ o₂ dir₂ z₂ hw 0
    simp only [List.replicate_zero, List.nil_append] at e₁ e₂
    rw [← e₁, ← e₂]
    simp only [creadOutput, h0, ↓reduceIte, creadOriented]
    rw [cxredPairAut_run]
    rfl

end Maps

/-! ### The trace-address output form -/

section Bridge

/-- A nonempty genuine word is the padded greedy word with exactly its own number of places. -/
theorem cxred_greedy_top (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (hw : creadWord β x ≠ []) :
    x < β ^ (topPlace β x - 1 + 1) ∧ greedyDigitsAt β x (topPlace β x - 1) = creadWord β x := by
  have ht : topPlace β x ≠ 0 := by
    intro h
    apply hw
    simp [creadWord, lowerDigits, h]
  have he : topPlace β x - 1 + 1 = topPlace β x := by omega
  have hlt : x < β ^ (topPlace β x - 1 + 1) := by rw [he]; exact lt_pow_topPlace hβ x
  refine ⟨hlt, ?_⟩
  rw [cread_greedy_pad hβ hx hlt, he, Nat.sub_self, List.replicate_zero, List.nil_append]

theorem cxred_div_inv_natCast (v m : ℕ) (hm : 1 ≤ m) :
    (v : ℝ) / (m : ℝ)⁻¹ = ((m * v : ℕ) : ℝ) := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  field_simp

variable {S : Type}

/-- Paper: proof of c:finite-state-orbit ("The trace-address case is reduced by Theorem
c:trace-address to the first case with `c = 1/m`"), the bridge. If a machine `M` with output
`o` returns `lab v` on the padded greedy digits of `mv` for every admissible number of places
(the output form of `Pisot.TraceAddressTheorem`), then `lab`, with any prescribed value at zero,
is the case-1 sequence of `M` read high first on the genuine digits of `v/(1/m)`. -/
theorem cxred_bridge (hβ : 1 < β) {m : ℕ} (hm : 1 ≤ m) (M : Automaton (⌊β⌋₊ + 1) S)
    (o : S → ℂ) (lab : ℕ → ℂ)
    (hlab : ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
      lab v = o (M.run ((greedyDigitsAt β (m * v : ℕ) K).map (digitLetter ⌊β⌋₊)) M.initial))
    (z : Option ℂ) :
    cxstmtPrescribe lab z =
      creadSeq β ((m : ℝ)⁻¹) M o .highFirst (some (z.getD (lab 0))) := by
  funext v
  unfold cxstmtPrescribe creadSeq creadOutput
  rw [cxred_div_inv_natCast v m hm]
  have hnil := creadWord_eq_nil_iff hβ one_pos le_rfl (m * v)
  rw [div_one] at hnil
  by_cases hv : v = 0
  · subst hv
    have h0 : toLetters β (creadWord β ((m * 0 : ℕ) : ℝ)) = [] := by
      rw [hnil.mpr (by simp)]; rfl
    simp only [h0, ↓reduceIte, Option.getD_some]
  · have hmv : m * v ≠ 0 := Nat.mul_ne_zero (by omega) hv
    have hw : creadWord β ((m * v : ℕ) : ℝ) ≠ [] := fun h => hmv (hnil.mp h)
    have hw' : toLetters β (creadWord β ((m * v : ℕ) : ℝ)) ≠ [] := by
      intro h
      exact hw (List.map_eq_nil_iff.mp h)
    simp only [hv, ↓reduceIte, hw', creadOriented]
    obtain ⟨hlt, hg⟩ := cxred_greedy_top hβ (Nat.cast_nonneg _) hw
    rw [hlab v _ hlt, hg]
    rfl

end Bridge

/-! ### Transfer of the conclusions -/

section Transfer

/-- A property `Pred` of sequences holds for every case-1 sequence in the base `β` (every
`c ∈ ℚ(β)_{>0}`, automaton, output, direction and value at zero). -/
def CXRedAllCase1 (β : ℝ) (Pred : (ℕ → ℂ) → Prop) : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ), Pred (creadSeq β (c : ℝ) A o dir z)

variable (hβ : IsPisot β) (hnint : ∀ m : ℤ, β ≠ m)
include hβ hnint

theorem cxred_allCase1_orbPower (h1 : FiniteStateOrbitCase1) :
    CXRedAllCase1 β CXStmtOrbPower :=
  fun c hc S _ _ A o dir z => h1 β hβ hnint c hc S A o dir z

theorem cxred_allCase1_orbQual (h1q : FiniteStateOrbitQualCase1) :
    CXRedAllCase1 β CXStmtOrbQual :=
  fun c hc S _ _ A o dir z => h1q β hβ hnint c hc S A o dir z

theorem cxred_allCase1_prmCyl (h3 : FiniteStatePrimesCase1) :
    CXRedAllCase1 β (fun a => CXStmtPrmCyl a (cfprmNβ β)) :=
  fun c hc S _ _ A o dir z => h3.1 β hβ hnint c hc S A o dir z

theorem cxred_allCase1_prmCont (h3 : FiniteStatePrimesCase1) :
    CXRedAllCase1 β CXStmtPrmCont :=
  fun c hc S _ _ A o dir z => h3.2.1 β hβ hnint c hc S A o dir z

/-- Paper: c:finite-state-orbit, case 1, as the conclusion of master:C (ii). -/
theorem cxred_allCase1_partTwo (h1 : FiniteStateOrbitCase1)
    (h1q : FiniteStateOrbitQualCase1) : CXRedAllCase1 β CXStmtPartTwoConcl :=
  fun c hc _ _ _ A o dir z => cxstmt_partTwo_creadSeq h1 h1q hβ hnint c hc A o dir z

/-- Paper: c:finite-state-primes, case 1, as the conclusion of master:C (iii). -/
theorem cxred_allCase1_partThree (h3 : FiniteStatePrimesCase1) :
    CXRedAllCase1 β (fun a => CXStmtPartThreeConcl a (cfprmNβ β)) :=
  fun c hc _ _ _ A o dir z => cxstmt_partThree_creadSeq h3 hβ hnint c hc A o dir z

omit hβ hnint

variable {Pred : (ℕ → ℂ) → Prop}

/-- The conclusions transfer along an identity `a = creadSeq β c A o dir z`. -/
theorem cxred_of_eq (hP : CXRedAllCase1 β Pred) (c : Fld β) (hc : 0 < (c : ℝ))
    {S : Type} [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) {a : ℕ → ℂ} (ha : a = creadSeq β (c : ℝ) A o dir z) :
    Pred a := by
  subst ha
  exact hP c hc S A o dir z

/-- The conclusions transfer to a fixed letter map of a case-1 sequence. -/
theorem cxred_of_map (hP : CXRedAllCase1 β Pred) (c : Fld β) (hc : 0 < (c : ℝ))
    {S : Type} [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) (g : ℂ → ℂ) :
    Pred (fun v => g (creadSeq β (c : ℝ) A o dir z v)) :=
  cxred_of_eq hP c hc A (g ∘ o) dir (z.map g) (cxred_creadSeq_map _ A o dir z g)

/-- The conclusions transfer to a fixed combination of two case-1 readings of the same
digits. -/
theorem cxred_of_pair (hβ : 1 < β) (hP : CXRedAllCase1 β Pred) (c : Fld β) (hc : 0 < (c : ℝ))
    {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    (A₁ : Automaton (⌊β⌋₊ + 1) S₁) (o₁ : S₁ → ℂ) (dir₁ : CReadDir) (z₁ : Option ℂ)
    (A₂ : Automaton (⌊β⌋₊ + 1) S₂) (o₂ : S₂ → ℂ) (dir₂ : CReadDir) (z₂ : Option ℂ)
    (g : ℂ → ℂ → ℂ) :
    Pred (fun v => g (creadSeq β (c : ℝ) A₁ o₁ dir₁ z₁ v) (creadSeq β (c : ℝ) A₂ o₂ dir₂ z₂ v)) :=
  cxred_of_eq hP c hc _ _ .highFirst _ (cxred_creadSeq_pair hβ hc A₁ o₁ dir₁ z₁ A₂ o₂ dir₂ z₂ g)

theorem cxred_coe_inv_natCast (m : ℕ) : (((m : Fld β)⁻¹ : Fld β) : ℝ) = (m : ℝ)⁻¹ := by
  simp

theorem cxred_inv_pos {m : ℕ} (hm : 1 ≤ m) : 0 < (((m : Fld β)⁻¹ : Fld β) : ℝ) := by
  rw [cxred_coe_inv_natCast]
  exact inv_pos.mpr (by exact_mod_cast (show 0 < m by omega))

/-- The trace-address output form is the case-1 sequence with `c = 1/m ∈ ℚ(β)`. -/
theorem cxred_eq_of_traceOutput (hβ : 1 < β) {m : ℕ} (hm : 1 ≤ m) {S : Type}
    (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (lab : ℕ → ℂ)
    (hlab : ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
      lab v = o (M.run ((greedyDigitsAt β (m * v : ℕ) K).map (digitLetter ⌊β⌋₊)) M.initial))
    (z : Option ℂ) :
    cxstmtPrescribe lab z =
      creadSeq β (((m : Fld β)⁻¹ : Fld β) : ℝ) M o .highFirst (some (z.getD (lab 0))) := by
  rw [cxred_coe_inv_natCast]
  exact cxred_bridge hβ hm M o lab hlab z

/-- Paper: proof of c:finite-state-orbit, "The trace-address case is reduced by Theorem
c:trace-address to the first case with `c = 1/m`": every case-1 conclusion holds for the
trace-address output form, with any prescribed value at zero. -/
theorem cxred_of_traceOutput (hβ : 1 < β) (hP : CXRedAllCase1 β Pred) {m : ℕ} (hm : 1 ≤ m)
    {S : Type} [Fintype S] (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (lab : ℕ → ℂ)
    (hlab : ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
      lab v = o (M.run ((greedyDigitsAt β (m * v : ℕ) K).map (digitLetter ⌊β⌋₊)) M.initial))
    (z : Option ℂ) : Pred (cxstmtPrescribe lab z) := by
  classical
  exact cxred_of_eq hP _ (cxred_inv_pos hm) M o .highFirst _
    (cxred_eq_of_traceOutput hβ hm M o lab hlab z)

end Transfer

end GelfondSarnak.PisotNumeration
