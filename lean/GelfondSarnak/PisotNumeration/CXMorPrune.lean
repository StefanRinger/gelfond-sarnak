import GelfondSarnak.PisotNumeration.CXStmtMaster
import GelfondSarnak.PisotNumeration.CXAdrMain
import GelfondSarnak.Morphic.TraceAddressMorphic

/-!
# Morphic words, pruning to reachable letters

Paper, Appendix `pisot.tex`, Corollary `c:pisot-morphic` and Theorem `c:trace-address`
("In particular" clause, `sections/pisot-trace-address.tex`): "Condition (c:trace-criterion) is
the recurrence `f` for every reachable scalar length sequence beyond `i₀`. [...] the recurrence
then gives `|πτ^i(a)| = Tr(c_a β^i)` for all `i ≥ i₀`. Adding prefix coefficients proves
(c:address-trace)."

The address system of occurrence edges `Morphic.MorphicPresentation.addressSystem` has the
cost `|πσ^i(σ(a)_{<j})|` on the edge `(a, j)`. The main-text hypothesis `CXStmtMorTrace` gives
exact eventual traces only on the reachable letters. Here the costs of the edges leaving
unreachable letters are replaced by `0` (`cxmorSys`, with coefficient `0`). A path from the
start visits only reachable letters (`cxmor_reach_tgt`), so the addresses and their values are
unchanged (`cxmor_isAddress_iff`), and the pruned system has exact eventual traces on all
edges (`cxmor_trace`). Theorem `c:trace-address` and the bridge to case 1 (`cxadr_of_hyp`) then
apply.

* `cxmor_of_trace`: every property of all case-1 sequences in the base `β` holds for a morphic
  word with exact eventual traces on the reachable letters.
* `cxstmt_morTwo_of : FiniteStateOrbitCase1 → FiniteStateOrbitQualCase1 → CXStmtMorTwo`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable (P : Morphic.MorphicPresentation)

/-! ### Reachable letters -/

theorem cxmor_reach_start : cxstmtMorReachable P P.start :=
  ⟨0, List.mem_singleton_self _⟩

theorem cxmor_iter_succ (k : ℕ) : P.iter (k + 1) = (P.iter k).flatMap P.subst := by
  show (Morphic.substWord P.subst)^[k + 1] [P.start] = _
  rw [Function.iterate_succ_apply']
  rfl

/-- The letters of `σ(a)` are reachable when `a` is. -/
theorem cxmor_reach_subst {a b : P.Letter} (ha : cxstmtMorReachable P a) (hb : b ∈ P.subst a) :
    cxstmtMorReachable P b := by
  obtain ⟨k, hk⟩ := ha
  exact ⟨k + 1, by rw [cxmor_iter_succ]; exact List.mem_flatMap.2 ⟨a, hk, hb⟩⟩

/-! ### The pruned address system -/

open Classical in
/-- The address system of occurrence edges with the costs of the edges leaving unreachable
letters replaced by `0`. -/
@[reducible] def cxmorSys : AddressSystem ℂ where
  V := P.Letter
  E := Σ a : P.Letter, Fin (P.subst a).length
  src e := e.1
  tgt e := (P.subst e.1)[(e.2 : ℕ)]
  start := P.start
  cost e i := if cxstmtMorReachable P e.1 then
    ((((P.subst e.1).take e.2).flatMap (P.tile i)).length : ℤ) else 0
  term a := Finset.Ico 0 ((P.out a).length : ℤ)
  label a b := (P.out a).getD b.toNat 0

theorem cxmor_reach_tgt {e : (cxmorSys P).E} (he : cxstmtMorReachable P e.1) :
    cxstmtMorReachable P ((cxmorSys P).tgt e) :=
  cxmor_reach_subst P he (List.getElem_mem _)

theorem cxmor_cost_reach {e : (cxmorSys P).E} (he : cxstmtMorReachable P e.1) (i : ℕ) :
    (cxmorSys P).cost e i = P.addressSystem.cost e i :=
  ite_eq_left he

theorem cxmor_cost_not_reach {e : (cxmorSys P).E} (he : ¬ cxstmtMorReachable P e.1) (i : ℕ) :
    (cxmorSys P).cost e i = 0 :=
  ite_eq_right he

/-- The pruned system has the same paths. -/
theorem cxmor_path_iff : ∀ (l : List (cxmorSys P).E) (x y : P.Letter),
    (cxmorSys P).IsPathFrom x l y ↔ P.addressSystem.IsPathFrom x l y
  | [], _, _ => Iff.rfl
  | _ :: l, _, y => and_congr Iff.rfl (cxmor_path_iff l _ y)

/-- On paths from a reachable letter the pruned values are the original ones. -/
theorem cxmor_pathValue : ∀ (l : List (cxmorSys P).E) (x y : P.Letter),
    cxstmtMorReachable P x → (cxmorSys P).IsPathFrom x l y →
      (cxmorSys P).pathValue l = P.addressSystem.pathValue l
  | [], _, _, _, _ => rfl
  | e :: l, x, y, hx, hp => by
    obtain ⟨hs, hp'⟩ := hp
    have he : cxstmtMorReachable P e.1 := by
      have hs' : e.1 = x := hs
      rw [hs']; exact hx
    show (cxmorSys P).cost e l.length + (cxmorSys P).pathValue l =
      P.addressSystem.cost e l.length + P.addressSystem.pathValue l
    rw [cxmor_pathValue l _ y (cxmor_reach_tgt P he) hp', cxmor_cost_reach P he]

/-- The pruned system has the same addresses. -/
theorem cxmor_isAddress_iff (v : ℤ) (l : List (cxmorSys P).E) (y : P.Letter) (b : ℤ) :
    (cxmorSys P).IsAddress v l y b ↔ P.addressSystem.IsAddress v l y b := by
  constructor
  · rintro ⟨hp, hb, hv⟩
    refine ⟨(cxmor_path_iff P l _ y).1 hp, hb, ?_⟩
    rw [hv, cxmor_pathValue P l _ y (cxmor_reach_start P) hp]
  · rintro ⟨hp, hb, hv⟩
    have hp' := (cxmor_path_iff P l _ y).2 hp
    refine ⟨hp', hb, ?_⟩
    rw [hv, cxmor_pathValue P l _ y (cxmor_reach_start P) hp']

/-! ### Exact eventual traces of the pruned costs -/

variable {β : ℝ}

/-- Adding prefix coefficients on a word of reachable letters. -/
theorem cxmor_flatMap_trace (c : P.Letter → Fld β) {i0 : ℕ}
    (hc : ∀ b, cxstmtMorReachable P b → ∀ i, i0 ≤ i →
      (((P.tile i b).length : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (c b * gen β ^ i))
    (L : List P.Letter) (hL : ∀ b ∈ L, cxstmtMorReachable P b) (i : ℕ) (hi : i0 ≤ i) :
    (((L.flatMap (P.tile i)).length : ℤ) : ℚ) =
      Algebra.trace ℚ (Fld β) ((L.map c).sum * gen β ^ i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, add_mul, map_add,
      ← hc a (hL a List.mem_cons_self) i hi,
      ← ih (fun b hb => hL b (List.mem_cons_of_mem a hb))]
    push_cast
    ring

/-- Paper: proof of c:trace-address ("Adding prefix coefficients proves (c:address-trace)"),
with exact traces on the reachable letters only: the pruned costs satisfy (c:address-trace). -/
theorem cxmor_trace (htr : CXStmtMorTrace P β) :
    ∃ (i0 : ℕ) (cE : (cxmorSys P).E → Fld β), ∀ e i, i0 ≤ i →
      (((cxmorSys P).cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (cE e * gen β ^ i) := by
  classical
  obtain ⟨i0, c, hc⟩ := htr
  refine ⟨i0, fun e => if cxstmtMorReachable P e.1 then
    (((P.subst e.1).take e.2).map c).sum else 0, fun e i hi => ?_⟩
  beta_reduce
  by_cases he : cxstmtMorReachable P e.1
  · rw [ite_eq_left he, cxmor_cost_reach P he]
    exact cxmor_flatMap_trace P c hc _
      (fun b hb => cxmor_reach_subst P he (List.mem_of_mem_take hb)) i hi
  · rw [ite_eq_right he, cxmor_cost_not_reach P he]
    simp

/-! ### Reduction to case 1 -/

/-- Paper: c:pisot-morphic, reduced by c:trace-address to case 1 with `c = 1/m`: every
property of all case-1 sequences in a nonintegral Pisot base `β` holds for a morphic word whose
reachable output lengths have exact eventual traces in `β`. -/
theorem cxmor_of_trace {Pred : (ℕ → ℂ) → Prop} (hβ : IsPisot β) (hnint : ∀ n : ℤ, (n : ℝ) ≠ β)
    (hP : CXRedAllCase1 β Pred) (htr : CXStmtMorTrace P β) : Pred P.word := by
  have hyp := cxadr_label_hyp (β := β) (cxmorSys P) id P.word (cxmor_trace P htr)
    (fun v => by
      obtain ⟨l, y, b, h⟩ := P.exists_address v
      exact ⟨l, y, b, (cxmor_isAddress_iff P v l y b).2 h⟩)
    (fun v l y b h => P.word_eq_label_of_address v l y b ((cxmor_isAddress_iff P v l y b).1 h))
  have := cxadr_of_hyp hβ (fun n h => hnint n h.symm) hP hyp none
  rwa [cxstmtPrescribe_none] at this

/-- Paper: master:C (ii), last sentence, and c:pisot-morphic: morphic words whose reachable
output lengths have an exact eventual trace expression in one nonintegral Pisot number satisfy
the power estimate and the qualitative clause, from case 1 of c:finite-state-orbit. -/
theorem cxstmt_morTwo_of (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1) :
    CXStmtMorTwo := by
  rintro a N ⟨P, β, hβ, hnint, -, htr, rfl⟩
  exact cxmor_of_trace P hβ hnint
    (cxred_allCase1_partTwo hβ (fun n h => hnint n h.symm) h1 h1q) htr

end GelfondSarnak.PisotNumeration
