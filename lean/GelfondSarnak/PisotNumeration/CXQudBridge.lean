import GelfondSarnak.PisotNumeration.CXQudMain
import GelfondSarnak.PisotNumeration.CXStmtMaster

/-!
# Bridge to the statements `CXStmtQuadTwo`, `CXStmtQuadThree`

Paper, Main Theorem `master:C` (ii), (iii), for complete finite quadratic-unit expansions.
`CXStmtSystems.lean` reads the full word `cxstmtFullWord q.β v` (positive word,
radix letter `none`, negative digits through the entry index `ccharEntryIndex q.β v` of
Lemma `c:preperiod-entry`) on the alphabet `Option (Fin (⌊β⌋ + 1))`, without sign labels.

* `cxqud_entryIndex_eq`: for a quadratic unit the entry index of an integer `v ≥ 0` is the
  terminal depth `j(v)` (the remainders reach the fixed point `0`; Lemma
  `c:quadratic-finiteness`, "the entry state is zero");
* `cxqud_fullWord_eq`: the full word `cxstmtFullWord` is the complete word `cxqudWord q v`
  with the sign labels forgotten (`cxqudForget`);
* `cxqud_isQuad`: every sequence of the quadratic-unit system `CXStmtIsQuad` is a sequence
  `cxqudSeq`;
* `cxqud_quadTwo_of_case1`, `cxqud_quadThree_of_case1`: the case-1 propositions imply
  `CXStmtQuadTwo` and `CXStmtQuadThree`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Automata GelfondSarnak.Pisot

/-- Forget the sign label of a full-word letter; the radix marker becomes `none`. -/
def cxqudForget {n : ℕ} (l : Fin (2 * (n + 1) + 1)) : Option (Fin (n + 1)) :=
  if h : (l : ℕ) < n + 1 then some ⟨l, h⟩
  else if h' : (l : ℕ) < 2 * (n + 1) then some ⟨l - (n + 1), by omega⟩ else none

theorem cxqudForget_pos {n : ℕ} (d : Fin (n + 1)) : cxqudForget (cxqudPosL d) = some d := by
  unfold cxqudForget cxqudPosL
  rw [dite_eq_left d.isLt]

theorem cxqudForget_neg {n : ℕ} (d : Fin (n + 1)) : cxqudForget (cxqudNegL d) = some d := by
  have := d.isLt
  unfold cxqudForget cxqudNegL
  rw [dite_eq_right (by dsimp only; omega),
    dite_eq_left (by dsimp only; omega)]
  simp

theorem cxqudForget_radix {n : ℕ} : cxqudForget (cxqudRadix : Fin (2 * (n + 1) + 1)) = none := by
  unfold cxqudForget cxqudRadix
  rw [dite_eq_right (by dsimp only; omega),
    dite_eq_right (by dsimp only; omega)]

namespace CQuadData

variable (q : CQuadData)

/-- The negative remainders of `v` vanish exactly below the terminal depth. -/
theorem cxqud_rem_zero_iff (v j : ℕ) :
    cqRem q.β v (-(j : ℤ)) = 0 ↔ ∀ i, j ≤ i → q.cxqudNegDig v i = 0 := by
  have hβ := q.one_lt
  have hb := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  constructor
  · intro h0 i hi
    have hz : ∀ k : ℕ, cqRem q.β v (-((j + k : ℕ) : ℤ)) = 0 := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [cqRem_step hβ hv0, show -((j + (k + 1) : ℕ) : ℤ) + 1 = -((j + k : ℕ) : ℤ) by
          push_cast; ring, ih, cq_betaMap_zero]
    unfold cxqudNegDig
    apply q.cq_dig_zero_of_rem
    have := hz (i - j)
    rwa [show -((j + (i - j) : ℕ) : ℤ) = -((i : ℤ) + 1) + 1 by push_cast; omega] at this
  · intro hd
    obtain ⟨m, hm⟩ := q.cquad_finite v
    have h := cq_value hβ hv0 (-((j + m : ℕ) : ℤ)) m
    rw [hm (-((j + m : ℕ) : ℤ)) (by push_cast; omega), zero_mul, add_zero,
      show -((j + m : ℕ) : ℤ) + (m : ℤ) = -(j : ℤ) by push_cast; ring] at h
    have hs : ∑ i ∈ Finset.range m, (cqDig q.β v (-((j + m : ℕ) : ℤ) + i) : ℝ) *
        q.β ^ (-((j + m : ℕ) : ℤ) + i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have := hd (j + m - 1 - i) (by omega)
      unfold cxqudNegDig at this
      rw [show -((j + m : ℕ) : ℤ) + i = -(((j + m - 1 - i : ℕ) : ℤ) + 1) by omega, this]
      simp
    rw [hs] at h
    exact (mul_eq_zero.1 h).resolve_right (zpow_pos hb _).ne'

/-- Lemma `c:quadratic-finiteness` ("The entry state is zero"): for a quadratic unit the entry
index of `c:preperiod-entry` of an integer `v ≥ 0` is the terminal depth `j(v)`. -/
theorem cxqud_entryIndex_eq (v : ℕ) : ccharEntryIndex q.β v = q.cxqudDepth v := by
  classical
  have hβ := q.one_lt
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hiff : ∀ j : ℕ, (∃ p : ℕ, 0 < p ∧ (betaMap q.β)^[p] (ccharRemNeg q.β v j) =
      ccharRemNeg q.β v j) ↔ ∀ i, j ≤ i → q.cxqudNegDig v i = 0 := by
    intro j
    rw [← q.cxqud_rem_zero_iff v j, cqRem_neg_eq hβ hv0]
    constructor
    · rintro ⟨p, hp, hper⟩
      obtain ⟨m, hm⟩ := q.cquad_finite v
      have hk : ∀ k : ℕ, (betaMap q.β)^[p * k] (ccharRemNeg q.β v j) = ccharRemNeg q.β v j := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
      rw [← hk m]
      unfold ccharRemNeg
      rw [← Function.iterate_add_apply, ← ccharRemNeg, ← cqRem_neg_eq hβ hv0]
      exact hm _ (by have : m ≤ p * m := Nat.le_mul_of_pos_left m hp; push_cast; omega)
    · intro h0
      exact ⟨1, one_pos, by rw [h0, Function.iterate_one, cq_betaMap_zero]⟩
  unfold ccharEntryIndex cxqudDepth
  rw [Nat.sInf_def ⟨_, (hiff _).2 (Nat.find_spec (q.cxqud_negDig_eventually v))⟩]
  congr 1
  funext j
  exact propext (hiff j)

/-- The full word `cxstmtFullWord` is the complete word with the sign labels forgotten. -/
theorem cxqud_fullWord_eq (v : ℕ) : cxstmtFullWord q.β v = (cxqudWord q v).map cxqudForget := by
  have hβ := q.one_lt
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  unfold cxstmtFullWord cxqudWord cxqudNegWord toLetters
  simp only [List.map_append, List.map_map, List.map_cons, List.append_assoc,
    List.singleton_append, Function.comp_def, cxqudForget_pos, cxqudForget_neg,
    cxqudForget_radix, cxqud_entryIndex_eq]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  unfold cxqudNegDig
  rw [cqDig_neg_eq hβ hv0]

end CQuadData

theorem cxqud_run_foldl {n : ℕ} {S : Type} (A : Automaton n S) (w : List (Fin n)) (s : S) :
    A.run w s = w.foldl (fun s d => A.step d s) s := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih => exact ih _

theorem cxqud_read_map {m : ℕ} {S E : Type} (δ : E → S → S) (s₀ : S) (f : Fin (m + 1) → E)
    (dir : CReadDir) (w : List (Fin (m + 1))) :
    cxstmtRead δ s₀ dir (w.map f) =
      (⟨s₀, fun l s => δ (f l) s⟩ : Automaton (m + 1) S).run (creadOriented dir w) s₀ := by
  cases dir with
  | highFirst =>
    change (w.map f).foldl (fun s e => δ e s) s₀ = _
    rw [cxqud_run_foldl, List.foldl_map]
    rfl
  | lowFirst =>
    change (w.map f).foldr δ s₀ = _
    induction w with
    | nil => rfl
    | cons d w ih =>
      rw [List.map_cons, List.foldr_cons, ih]
      show _ = Automaton.run _ (d :: w).reverse s₀
      rw [List.reverse_cons, Automaton.run_append]
      rfl

/-- Every sequence of the quadratic-unit system (`CXStmtIsQuad`) is a complete-word sequence
`cxqudSeq q A o dir z`. -/
theorem cxqud_isQuad (a : ℕ → ℂ) (ha : CXStmtIsQuad a) :
    ∃ (q : CQuadData) (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (A : Automaton (2 * (⌊q.β⌋₊ + 1) + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ),
      a = cxqudSeq q A o dir z := by
  obtain ⟨q, S, hF, hD, δ, s₀, dir, o, z, rfl⟩ := ha
  refine ⟨q, S, hF, hD, ⟨s₀, fun l s => δ (cxqudForget l) s⟩, o, dir, z, ?_⟩
  funext v
  unfold cxstmtPrescribe cxstmtQuadSeq cxqudSeq
  simp only [q.cxqud_fullWord_eq, cxqud_read_map]

theorem cxqud_normOne (q : CQuadData) : cfprmNβ q.β = 1 := by
  unfold cfprmNβ
  rw [q.minpoly_eq]
  unfold CQuadData.poly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
  rcases q.hσ with h | h <;> simp [h]

/-- Paper: master:C (ii) for complete finite quadratic-unit expansions in the formulation, from case
1 of Theorem `c:finite-state-orbit`. -/
theorem cxqud_quadTwo_of_case1 (H1 : FiniteStateOrbitCase1) (H2 : FiniteStateOrbitQualCase1) :
    CXStmtQuadTwo := by
  intro a ha
  obtain ⟨q, S, _, _, A, o, dir, z, rfl⟩ := cxqud_isQuad a ha
  exact ⟨quadUnitOrbit_of_case1 H1 q S A o dir z, quadUnitOrbitQual_of_case1 H2 q S A o dir z⟩

/-- Paper: master:C (iii) for complete finite quadratic-unit expansions in the formulation (unit
base, `N = 1`), from case 1 of Theorem `c:finite-state-primes`. -/
theorem cxqud_quadThree_of_case1 (H : FiniteStatePrimesCase1) : CXStmtQuadThree := by
  intro a ha
  obtain ⟨q, S, _, _, A, o, dir, z, rfl⟩ := cxqud_isQuad a ha
  obtain ⟨c1, c2, c3⟩ := quadUnitPrimes_of_case1 H
  have h1 := c1 q S A o dir z
  rw [cxqud_normOne q] at h1
  exact ⟨h1, c2 q S A o dir z, c3 q S A o dir z⟩

end GelfondSarnak.PisotNumeration
