import GelfondSarnak.PisotResidues.Statements
import GelfondSarnak.PisotNumeration.MasterC
import GelfondSarnak.PisotNumeration.CXFasMain
import GelfondSarnak.PisotNumeration.CXTwoRange
import GelfondSarnak.PisotNumeration.CRankDisp
import GelfondSarnak.Barge.Main
import GelfondSarnak.Unconditional.GRHProved
import GelfondSarnak.MainTheorems.SmallCoefficients

/-!
# Theorem `c:residue-orbits`, the branches `z_+` and `z_G`

Paper, Theorem `c:residue-orbits` ("Fixed residue cylinders on the orbit closure"). For `z_+`
in a nonintegral Pisot base and for a rank sum `z_G` under (c:rank-trace) the residue sequence
`v ↦ z(v) mod m` is a finite-state output: an automaton with state `s ∈ ℤ/m` adds the digits
("Automata for the digit sum mod `m`, output `(s + b_*) mod m`"). Main Theorem C (ii)
(`masterC_holds`, inputs `Barge.weakFiniteness_holds`, `Unconditional.grhDirichlet`,
`MainTheorems.cSmallCoefficientsStatement_holds`) gives the power estimate; the qualitative clause on
progressions follows from it by uniform cylinder approximation (`ro_qualProg_of_power`, the
argument of `cxfas_qualML_of_power` with a `ProgressionCut`).

Here: `cresidueOrbits_digits`, `cresidueOrbits_rank` and
`cresidueOrbits_of_ost : CResidueOrbitsOstStatement → CResidueOrbitsStatement`. The Ostrowski
branch without eventual periodicity is `CResidueOrbitsOstStatement`, proved as
`cresidueOrbitsOst_holds` in `PisotResidues/ResOrbOst.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets GelfondSarnak.Automata
  Finset

/-! ### The qualitative clause on progressions -/

theorem ro_card_indices_le (cut : ProgressionCut) {X : ℝ} (hX : 0 ≤ X) :
    ((cut.indices ⌊X⌋₊).card : ℝ) ≤ X := by
  have h1 : (cut.indices ⌊X⌋₊).card ≤ ⌊X⌋₊ := by
    unfold ProgressionCut.indices
    calc _ ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_filter_le _ _
      _ = ⌊X⌋₊ := by rw [Nat.card_Icc]; omega
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le hX)

/-- Paper: c:residue-orbits, qualitative clause: for a finitely valued sequence, the power
estimate gives the untwisted sums with continuous observables on progressions (sample limit
first, then approximation limit; the argument of `cxfas_qualML_of_power`). -/
theorem ro_qualProg_of_power {a : ℕ → ℂ} (ha : (Set.range a).Finite) (hpow : CXStmtOrbPower a) :
    ResOrbQualProg a := by
  intro P hPi hnn w hw F hF ε hε
  obtain ⟨BF, hBF⟩ := (cfOrb_isCompact ha).exists_bound_of_continuousOn hF
  have hB0 : 0 ≤ max BF 0 := le_max_right _ _
  have hB : ∀ x ∈ cfOrbClosure a, ‖F x‖ ≤ max BF 0 :=
    fun x hx => (hBF x hx).trans (le_max_left _ _)
  obtain ⟨H, Φ, -, hΦ⟩ := cfOrb_cyl_approx ha hF hB hB0 (η := ε / 2) (by positivity)
  obtain ⟨η, C, hη, hpb⟩ := hpow H Φ P hPi hnn 0
  obtain ⟨X₁, hX₁⟩ := cxfas_rpow_small hη C (δ := ε / 2) (by positivity)
  refine ⟨max X₁ 2, fun X hX x hx cut hcut => ?_⟩
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hu1 : ∀ n, ‖(w.value n : ℂ)‖ ≤ 1 := cfOrb_signed_norm_le hw
  set idx := cut.indices ⌊X⌋₊ with hidx
  have hsplit : ∑ n ∈ idx, (w.value n : ℂ) * F (cfOrbShift (intEval P n).toNat x) =
      ∑ n ∈ idx, (w.value n : ℂ) * (F (cfOrbShift (intEval P n).toNat x) -
        cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)) +
      ∑ n ∈ idx, (w.value n : ℂ) * cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h1 : ‖∑ n ∈ idx, (w.value n : ℂ) * (F (cfOrbShift (intEval P n).toNat x) -
      cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x))‖ ≤ ε / 2 * X := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n ∈ idx, (1 : ℝ) * (ε / 2) := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          exact mul_le_mul (hu1 n) (hΦ _ (cfOrb_shift_mem hx _)) (norm_nonneg _) zero_le_one
      _ = idx.card * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ X * (ε / 2) :=
          mul_le_mul_of_nonneg_right (ro_card_indices_le cut hX0.le) (by positivity)
      _ = ε / 2 * X := by ring
  have h2 : ‖∑ n ∈ idx, (w.value n : ℂ) * cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤
      ε / 2 * X := by
    have hb := hpb X hX2 x hx w hw cut hcut 0 (by simp)
    simp only [Polynomial.eval_zero, eR, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at hb
    exact hb.trans (hX₁ X ((le_max_left _ _).trans hX) hX0)
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 * X + ε / 2 * X := add_le_add h1 h2
    _ = ε * X := by ring

/-- The conclusion of c:residue-orbits from the conclusion of master:C (ii). -/
theorem ro_concl_of_two {a : ℕ → ℂ} (ha : (Set.range a).Finite) (h : CXStmtPartTwoConcl a) :
    ResidueOrbitConcl a :=
  ⟨h.1, ro_qualProg_of_power ha h.1⟩

/-! ### The residue automaton -/

/-- `x mod m` as a complex number `0, …, m − 1`. -/
def roOut (m : ℕ) (s : ZMod m) : ℂ := ((s.val : ℕ) : ℂ)

theorem ro_range_finite (m : ℕ) [NeZero m] (x : ℕ → ℤ) : (Set.range (resModSeq m x)).Finite := by
  refine (Set.finite_range (roOut m)).subset ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨((x v : ℤ) : ZMod m), rfl⟩

theorem ro_foldl_add {m q : ℕ} (w : List (Fin q)) (s : ZMod m) :
    w.foldl (fun (s : ZMod m) (e : Fin q) => s + ((e.val : ℕ) : ZMod m)) s =
      s + (((w.map Fin.val).sum : ℕ) : ZMod m) := by
  induction w generalizing s with
  | nil => simp
  | cons d w ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem ro_run_add {m q : ℕ} (w : List (Fin q)) (s : ZMod m) :
    (⟨0, fun d s => s + ((d : ℕ) : ZMod m)⟩ : Automaton q (ZMod m)).run w s =
      s + (((w.map Fin.val).sum : ℕ) : ZMod m) := by
  induction w generalizing s with
  | nil => simp
  | cons d w ih =>
    rw [Automaton.run_cons, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem ro_letters_sum {q : ℕ} (w : List ℕ) (hw : ∀ d ∈ w, d ≤ q) :
    ((w.map (digitLetter q)).map Fin.val).sum = w.sum := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      ih fun e he => hw e (List.mem_cons_of_mem d he),
      digitLetter_val (hw d List.mem_cons_self)]

theorem ro_dropWhile_sum {q : ℕ} (l : List (Fin (q + 1))) :
    ((l.dropWhile fun d => decide (d = 0)).map Fin.val).sum = (l.map Fin.val).sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : d = 0
    · rw [List.dropWhile_cons_of_pos (by simpa using hd), ih, List.map_cons, List.sum_cons, hd]
      simp
    · rw [List.dropWhile_cons_of_neg (by simpa using hd)]

/-- Paper: c:residue-orbits, the branch `z_+`: `z_+(v) mod m` is the output of an automaton
on the genuine digits (`c = 1`). -/
theorem ro_isDigits {β : ℝ} (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (m : ℕ) [NeZero m] :
    CXStmtIsDigits (resModSeq m fun v => (posDigitSum β v : ℤ)) (cfprmNβ β) := by
  have hβ : 1 < β := hP.2.1
  refine ⟨β, hP, fun n h => hβZ n h.symm, rfl, 1, by simp, ZMod m, inferInstance,
    inferInstance, ⟨0, fun d s => s + ((d : ℕ) : ZMod m)⟩, roOut m, .highFirst, none, ?_⟩
  funext v
  unfold creadSeq creadOutput resModSeq
  have hv : (0 : ℝ) ≤ (v : ℝ) / ((1 : Fld β) : ℝ) := by simp
  have hsum : (((toLetters β (creadWord β ((v : ℝ) / ((1 : Fld β) : ℝ)))).map Fin.val).sum) =
      posDigitSum β v := by
    unfold toLetters
    rw [ro_letters_sum _ (fun d hd => ?_), creadWord_sum]
    · simp
    · unfold creadWord lowerDigits at hd
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
      exact digitAt_le hβ hv _
  split_ifs with h
  · rw [Option.getD_none]
    have : posDigitSum β v = 0 := by
      rw [← hsum, h]; rfl
    simp [roOut, this]
  · simp only [creadOriented]
    rw [ro_run_add, hsum, zero_add]
    unfold roOut
    rw [Int.cast_natCast]

/-- Paper: c:residue-orbits, the branch `z_G`: `z_G(v) mod m` is the output of an automaton
on the rank digits with output `(s + b_*) mod m` at the terminal cap and copy. -/
theorem ro_isRank {β : ℝ} [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β)
    (mu : ℝ → ℕ) (hmu : ∀ y ∈ caps β, 0 < mu y) (bstar : ℝ → ℕ → ℤ) (c : Fld β)
    (hc : 0 < (c : ℝ)) (htr : CRankTrace β mu c) (m : ℕ) [NeZero m] :
    CXStmtIsRank (resModSeq m fun v => crankScore β mu bstar v) (cfprmNβ β) := by
  have hβ : 1 < β := hP.2.1
  refine ⟨β, hP, hβZ, rfl, mu, hmu, c, hc, htr, ZMod m, inferInstance, inferInstance,
    fun d s => s + ((d : ℕ) : ZMod m), 0, .highFirst,
    fun s cap copy => roOut m (s + ((bstar cap copy : ℤ) : ZMod m)), none, ?_⟩
  rw [cxstmtPrescribe_none]
  funext v
  unfold cxstmtRankSeq resModSeq
  have hmem := List.mem_of_getElem? (crank_objOf_get hβ hmu v)
  obtain ⟨-, hleg, -, -⟩ := crank_mem _ _ _ hmem
  have hle := crank_digits_le hβ one_pos le_rfl hleg
  simp only [cxstmtRead]
  rw [ro_foldl_add, zero_add]
  unfold cxstmtRankWord
  rw [ro_dropWhile_sum, ro_letters_sum _ hle]
  unfold crankScore
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.cast_nonneg v)), Int.toNat_natCast]
  unfold crankObjScore roOut
  congr 2
  rw [Int.cast_add, Int.cast_natCast]
  ring

/-! ### The theorem -/

theorem ro_masterC : MasterC :=
  masterC_holds Barge.weakFiniteness_holds Unconditional.grhDirichlet
    MainTheorems.cSmallCoefficientsStatement_holds

/-- Paper: c:residue-orbits for `z_+`. -/
theorem cresidueOrbits_digits (β : ℝ) (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (m : ℕ)
    (hm : 2 ≤ m) : ResidueOrbitConcl (resModSeq m fun v => (posDigitSum β v : ℤ)) := by
  have : NeZero m := ⟨by omega⟩
  exact ro_concl_of_two (ro_range_finite m _)
    (ro_masterC.2.1.1 _ _ (ro_isDigits hP hβZ m))

/-- Paper: c:residue-orbits for rank sums under (c:rank-trace). -/
theorem cresidueOrbits_rank (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (mu : ℝ → ℕ) (hmu : ∀ y ∈ caps β, 0 < mu y)
    (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ)) (htr : CRankTrace β mu c) (m : ℕ)
    (hm : 2 ≤ m) : ResidueOrbitConcl (resModSeq m fun v => crankScore β mu bstar v) := by
  have : NeZero m := ⟨by omega⟩
  exact ro_concl_of_two (ro_range_finite m _)
    (ro_masterC.2.1.2.2.1 _ _ (ro_isRank hP hβZ mu hmu bstar c hc htr m))

/-- Paper: c:residue-orbits, from its Ostrowski branch. -/
theorem cresidueOrbits_of_ost (H : CResidueOrbitsOstStatement) : CResidueOrbitsStatement :=
  ⟨cresidueOrbits_digits, fun β _ hP hβZ mu hmu bstar c hc htr m hm =>
    cresidueOrbits_rank β hP hβZ mu hmu bstar c hc htr m hm, H⟩

end GelfondSarnak.PisotResidues
