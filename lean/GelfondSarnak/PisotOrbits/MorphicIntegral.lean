import GelfondSarnak.PisotOrbits.StatementsExtra
import GelfondSarnak.PisotOrbits.Criterion
import GelfondSarnak.Morphic.TraceInteger

/-!
# `master:C` (ii), last sentence, for an integral Pisot number `β = k`

Paper, `master:C` (ii): "The same conclusions hold for morphic words whose reachable output
lengths have an exact eventual trace expression in one Pisot number." For `β = k ≥ 2`,
Theorem `c:trace-address` (integral case, `m = 1`, "In particular" clause) makes the morphic word
`k`-automatic (`cmorphic_int_isAut`); the conclusions for Möbius and Liouville then come from the
automatic orbit theorems `thm:automatic-orbit` and Corollary `cor:automatic-rate`, proved in
`AutomaticOrbits/MainUnconditional.lean`.

The reduction to the reachable letters uses the restricted presentation `creachPres P` on the
reachable alphabet: it has the same word, and its length relation on all letters is the
criterion `CTraceCriterion` on the reachable letters of `P`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open Classical GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata Polynomial

variable (P : Morphic.MorphicPresentation)

/-! ### The presentation on the reachable letters -/

/-- Lift a word of reachable letters to the reachable alphabet. -/
def creachLift (l : List P.Letter) (h : ∀ c ∈ l, cxstmtMorReachable P c) : List (CReach P) :=
  l.attach.map fun c => ⟨c.1, h c.1 c.2⟩

theorem creachLift_map (l : List P.Letter) (h : ∀ c ∈ l, cxstmtMorReachable P c) :
    (creachLift P l h).map Subtype.val = l := by
  simp [creachLift]

theorem creach_tail_reach : ∀ c ∈ P.tail, cxstmtMorReachable P c := fun c hc =>
  cxmor_reach_subst P (cxmor_reach_start P) (by rw [P.subst_start]; exact List.mem_cons_of_mem _ hc)

/-- The substitution restricted to the reachable letters. -/
def creachSubst (b : CReach P) : List (CReach P) :=
  creachLift P (P.subst b.1) fun _ hc => cxmor_reach_subst P b.2 hc

theorem creachSubst_map (b : CReach P) : (creachSubst P b).map Subtype.val = P.subst b.1 :=
  creachLift_map P _ _

theorem creach_substWord_map (L : List (CReach P)) :
    (Morphic.substWord (creachSubst P) L).map Subtype.val =
      Morphic.substWord P.subst (L.map Subtype.val) := by
  simp only [Morphic.substWord, List.map_flatMap, List.flatMap_map, creachSubst_map]

theorem creach_iterate_map (k : ℕ) (L : List (CReach P)) :
    ((Morphic.substWord (creachSubst P))^[k] L).map Subtype.val =
      (Morphic.substWord P.subst)^[k] (L.map Subtype.val) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, creach_substWord_map]

theorem creach_flatMap_out (L : List (CReach P)) :
    L.flatMap (fun b => P.out b.1) = (L.map Subtype.val).flatMap P.out := by
  rw [List.flatMap_map]

/-- The presentation restricted to the reachable letters. -/
@[reducible] def creachPres : Morphic.MorphicPresentation where
  Letter := CReach P
  instFintype := inferInstance
  instDecEq := inferInstance
  subst := creachSubst P
  out b := P.out b.1
  start := ⟨P.start, cxmor_reach_start P⟩
  tail := creachLift P P.tail (creach_tail_reach P)
  subst_start := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [creachSubst_map, List.map_cons, creachLift_map]
    exact P.subst_start
  unbounded := by
    have h : ∀ k, (((Morphic.substWord (creachSubst P))^[k] [⟨P.start, cxmor_reach_start P⟩]).flatMap
        fun b => P.out b.1).length =
        (((Morphic.substWord P.subst)^[k] [P.start]).flatMap P.out).length := by
      intro k
      rw [creach_flatMap_out, creach_iterate_map]
      rfl
    simp_rw [h]
    exact P.unbounded

theorem creachPres_outWord (k : ℕ) : (creachPres P).outWord k = P.outWord k := by
  show ((Morphic.substWord (creachSubst P))^[k] [⟨P.start, cxmor_reach_start P⟩]).flatMap
      (fun b => P.out b.1) = ((Morphic.substWord P.subst)^[k] [P.start]).flatMap P.out
  rw [creach_flatMap_out, creach_iterate_map]
  rfl

/-- The restricted presentation has the same word. -/
theorem creachPres_word : (creachPres P).word = P.word := by
  funext n
  obtain ⟨k, hk⟩ := P.exists_outWord_length_gt n
  have hk' : n < ((creachPres P).outWord k).length := by rwa [creachPres_outWord]
  rw [(creachPres P).word_eq_getD hk', P.word_eq_getD hk, creachPres_outWord]

/-- The length relation of the restricted presentation is the criterion on the reachable
letters. -/
theorem creachPres_lengthRelation (f : Polynomial ℤ) (i0 : ℕ) (h : CTraceCriterion P f i0) :
    (creachPres P).LengthRelation f i0 := by
  have hinc : (creachPres P).incidence = creachInc P := by
    funext b c
    simp only [Morphic.MorphicPresentation.incidence, creachInc, creachPres]
    rw [← creachSubst_map P b]
    norm_cast
    rw [List.count_map_of_injective _ _ Subtype.val_injective]
    unfold List.count
    congr 1
    funext x
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
  have hlen : (creachPres P).tileLen 0 = creachLen P := by
    funext b
    simp [Morphic.MorphicPresentation.tileLen, creachLen, Morphic.MorphicPresentation.tile,
      Morphic.MorphicPresentation.letterIter, creachPres, ]
  unfold Morphic.MorphicPresentation.LengthRelation
  rw [hinc, hlen]
  exact h

/-! ### The integral case is automatic -/

theorem cisPisot_nat {k : ℕ} (hk : 2 ≤ k) : IsPisot (k : ℝ) := by
  have hmin : minpoly ℤ (k : ℝ) = X - C (k : ℤ) := by
    rw [show (k : ℝ) = algebraMap ℤ ℝ (k : ℤ) by simp]
    exact minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap ℤ ℝ).injective_int
  refine ⟨by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (k : ℤ))),
    by exact_mod_cast hk, fun z hz hzk => ?_⟩
  · exfalso
    rw [hmin, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
    exact hzk (by rw [hz]; simp)

/-- Paper: Theorem `c:trace-address`, integral case (`m = 1`), "In particular" clause, in the
form: a morphic word whose reachable output lengths have exact eventual traces in an
integer `k ≥ 2` is the least-significant-digit-first output of a finite automaton in base `k`
(`Morphic.traceAddressInteger_holds` applied to the presentation on the reachable letters). -/
theorem cmorphic_int_isAut (k : ℕ) (hk : 2 ≤ k) (htr : CXStmtMorTrace P (k : ℝ)) :
    AutomaticOrbits.IsAutTupleImage P.word := by
  have hP := cisPisot_nat hk
  obtain ⟨i0, hcrit⟩ := (cTraceCriterionTrace_holds P (k : ℝ) hP).2 htr
  have hmin : minpoly ℤ (k : ℝ) = X - C (k : ℤ) := by
    rw [show (k : ℝ) = algebraMap ℤ ℝ (k : ℤ) by simp]
    exact minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap ℤ ℝ).injective_int
  rw [hmin] at hcrit
  obtain ⟨S, hS, hdS, M, o, -, hw⟩ := Morphic.traceAddressInteger_holds (creachPres P) k hk i0
    (creachPres_lengthRelation P _ i0 hcrit)
  let p : AutomaticOrbits.AutPres :=
    { q := k, q_ge_two := hk, State := S, fintypeState := hS, decEqState := hdS, machine := M,
      dir := .lowFirst, out := o }
  refine ⟨1, fun _ => p, fun x => x 0, ?_⟩
  funext n
  rw [← creachPres_word, hw n]
  rfl

end GelfondSarnak.PisotOrbits
