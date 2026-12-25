import GelfondSarnak.PisotNumeration.CXOstWord
import GelfondSarnak.PisotNumeration.COstDigits
import GelfondSarnak.Pisot.TraceAddress

/-!
# The block address system of an Ostrowski system

Paper, Appendix `pisot.tex`, proof of Corollary `c:ostrowski-automata`: "The Ostrowski
maximal-digit restriction is periodic after `i₀`, hence is a finite regular constraint on
consecutive block letters. A block `e = (d_r)` has value `∑_r d_r q_{pi+r+i₀} = Tr(c_e β^i)`
[...]. The finite lower prefix is a terminal choice."

Fix a period `p ≥ 1` and a start `j₀ ≥ 1` beyond the preperiod, so that
`a_{j₀+pi+r+1} = a_{j₀+r+1}`. The digits of `v` at the indices `[j₀ + pi, j₀ + p(i+1))` form the
block letter `i`; the digits below `j₀` form the lower prefix.

* Block letters `e : Fin p → Fin (A+1)`, `cxostBlk e r` the digit at position `r`.
* `CXOstValid a j₀ x e`: the block satisfies the Ostrowski rules inside the block
  (`d ≤ a_{j+1}`, and `d_j = a_{j+1} ⇒ d_{j−1} = 0`), and if the block above ended (at its lowest
  position) with a maximal digit (`x = true`), its top digit is `0`.
* `cxostSys a A p j₀`: vertices `Option Bool` (`some x`: the flag `x` of the block above; `none`:
  a dead vertex after an invalid block, without terminal choices or outgoing edges), edges
  `(x, e)` from `some x`, costs `U_e(i) = ∑_r d_r q_{j₀+pi+r}`, start `some false`, terminal
  choices the prefix values `b < q_{j₀}` (with `d_{j₀−1}(b) = 0` after the flag `true`).
* `cxost_exists_address`: every `v ≥ 0` has an address (its own digits, block by block).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- The digit at position `r` of a block letter (`0` outside the block). -/
def cxostBlk {p A : ℕ} (e : Fin p → Fin (A + 1)) (r : ℕ) : ℕ :=
  if h : r < p then (e ⟨r, h⟩ : ℕ) else 0

/-- The Ostrowski rules for a block letter after the flag `x` of the block above. -/
def CXOstValid (a : ℕ → ℕ) (j0 : ℕ) {p A : ℕ} (x : Bool) (e : Fin p → Fin (A + 1)) : Prop :=
  (∀ r < p, cxostBlk e r ≤ a (j0 + r + 1)) ∧
  (∀ r, 1 ≤ r → r < p → cxostBlk e r = a (j0 + r + 1) → cxostBlk e (r - 1) = 0) ∧
  (x = true → cxostBlk e (p - 1) = 0)

/-- The value `∑_r d_r q_{j₀+pi+r}` of a block letter at the block index `i`. -/
def cxostBlockVal (a : ℕ → ℕ) (j0 : ℕ) {p A : ℕ} (e : Fin p → Fin (A + 1)) (i : ℕ) : ℕ :=
  ∑ r ∈ Finset.range p, cxostBlk e r * COst.q a (j0 + p * i + r)

/-- The terminal choices: the prefix values `b < q_{j₀}`, with `d_{j₀−1}(b) = 0` after the
flag `true`; none at the dead vertex. -/
def cxostTerm (a : ℕ → ℕ) (j0 : ℕ) : Option Bool → Finset ℤ
  | none => ∅
  | some f => ((Finset.range (COst.q a j0)).filter
      (fun b => f = true → COst.digit a (j0 - 1) b = 0)).image (fun b : ℕ => (b : ℤ))

open Classical in
/-- Paper: c:ostrowski-automata. The block address system of an eventually periodic
Ostrowski system. -/
def cxostSys (a : ℕ → ℕ) (A p j0 : ℕ) : AddressSystem Unit where
  V := Option Bool
  E := Bool × (Fin p → Fin (A + 1))
  src x := some x.1
  tgt x := if CXOstValid a j0 x.1 x.2 then some (decide (cxostBlk x.2 0 = a (j0 + 1))) else none
  start := some false
  cost x i := (cxostBlockVal a j0 x.2 i : ℤ)
  term := cxostTerm a j0
  label _ _ := ()

variable {a : ℕ → ℕ} {A p j0 : ℕ}

theorem cxostSys_tgt_valid {x : Bool} {e : Fin p → Fin (A + 1)} (h : CXOstValid a j0 x e) :
    (cxostSys a A p j0).tgt (x, e) = some (decide (cxostBlk e 0 = a (j0 + 1))) := by
  simp [cxostSys, h]

theorem cxostSys_tgt_invalid {x : Bool} {e : Fin p → Fin (A + 1)} (h : ¬ CXOstValid a j0 x e) :
    (cxostSys a A p j0).tgt (x, e) = none := by
  simp [cxostSys, h]

theorem cxost_mem_term {f : Bool} {b : ℤ} :
    b ∈ (cxostSys a A p j0).term (some f) ↔
      ∃ n : ℕ, n < COst.q a j0 ∧ (f = true → COst.digit a (j0 - 1) n = 0) ∧ (n : ℤ) = b := by
  change b ∈ cxostTerm a j0 (some f) ↔ _
  simp [cxostTerm, and_assoc]

/-- Ostrowski digits are at most `A`. -/
theorem cxost_digit_le (hb : COst.Bounded a A) (j v : ℕ) : COst.digit a j v ≤ A := by
  have hadm := COst.cost_digit_adm hb v
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h1 := hb.le 1 le_rfl
    have h2 : COst.digit a 0 v < a 1 := hadm.1
    omega
  · have h1 : COst.digit a j v ≤ a (j + 1) := (hadm.2 j hj).1
    have := hb.le (j + 1) (by omega)
    omega

/-! ### Existence of addresses -/

/-- The block letter `i` of `v`. -/
def cxostBlockOf (a : ℕ → ℕ) (A p j0 v i : ℕ) : Fin p → Fin (A + 1) :=
  fun r => digitLetter A (COst.digit a (j0 + p * i + r) v)

theorem cxostBlk_blockOf (hb : COst.Bounded a A) (v i : ℕ) {r : ℕ} (hr : r < p) :
    cxostBlk (cxostBlockOf a A p j0 v i) r = COst.digit a (j0 + p * i + r) v := by
  simp only [cxostBlk, cxostBlockOf, hr, ↓reduceDIte]
  rw [digitLetter_val (cxost_digit_le hb _ _)]

/-- The flag of the block `i` of `v`: its lowest digit is maximal. -/
def cxostFlag (a : ℕ → ℕ) (p j0 v i : ℕ) : Bool :=
  decide (COst.digit a (j0 + p * i) v = a (j0 + 1))

/-- The blocks `k − 1, …, 0` of `v`, high first, with the flags of the blocks above. -/
def cxostPathOf (a : ℕ → ℕ) (A p j0 v : ℕ) : ℕ → List (Bool × (Fin p → Fin (A + 1)))
  | 0 => []
  | i + 1 => (cxostFlag a p j0 v (i + 1), cxostBlockOf a A p j0 v i) :: cxostPathOf a A p j0 v i

section Exist

variable (hb : COst.Bounded a A) (hp : 1 ≤ p) (hj0 : 1 ≤ j0)
  (hperA : ∀ i r, a (j0 + p * i + r + 1) = a (j0 + r + 1))
include hb hp hj0 hperA

theorem cxost_valid_blockOf (v i : ℕ) :
    CXOstValid a j0 (cxostFlag a p j0 v (i + 1)) (cxostBlockOf a A p j0 v i) := by
  have hadm := COst.cost_digit_adm hb v
  refine ⟨fun r hr => ?_, fun r hr1 hr hmax => ?_, fun hf => ?_⟩
  · rw [cxostBlk_blockOf hb v i hr, ← hperA i r]
    exact (hadm.2 _ (by omega)).1
  · rw [cxostBlk_blockOf hb v i hr, ← hperA i r] at hmax
    rw [cxostBlk_blockOf hb v i (by omega)]
    have := (hadm.2 _ (by omega)).2 hmax
    rwa [show j0 + p * i + r - 1 = j0 + p * i + (r - 1) by omega] at this
  · unfold cxostFlag at hf
    have hmax := of_decide_eq_true hf
    rw [cxostBlk_blockOf hb v i (by omega)]
    have h1 := hperA (i + 1) 0
    rw [add_zero] at h1
    rw [← h1] at hmax
    have := (hadm.2 _ (by omega)).2 hmax
    rwa [show j0 + p * (i + 1) - 1 = j0 + p * i + (p - 1) by
      rw [Nat.mul_succ]; omega] at this

theorem cxost_pathOf_isPath (v : ℕ) :
    ∀ k, (cxostSys a A p j0).IsPathFrom (some (cxostFlag a p j0 v k)) (cxostPathOf a A p j0 v k)
      (some (cxostFlag a p j0 v 0))
  | 0 => rfl
  | k + 1 => by
    refine ⟨rfl, ?_⟩
    rw [cxostSys_tgt_valid (cxost_valid_blockOf hb hp hj0 hperA v k)]
    have : decide (cxostBlk (cxostBlockOf a A p j0 v k) 0 = a (j0 + 1)) = cxostFlag a p j0 v k := by
      rw [cxostBlk_blockOf hb v k hp, add_zero]; rfl
    rw [this]
    exact cxost_pathOf_isPath v k

omit hp hj0 hperA in
theorem cxost_pathOf_value (v : ℕ) :
    ∀ k, (COst.prefixVal a j0 v : ℤ) + (cxostSys a A p j0).pathValue (cxostPathOf a A p j0 v k) =
      (COst.value a (fun j => COst.digit a j v) (j0 + p * k) : ℤ)
  | 0 => by simp [cxostPathOf, AddressSystem.pathValue, COst.prefixVal]
  | k + 1 => by
    have hlen : (cxostPathOf a A p j0 v k).length = k := by
      clear hb
      induction k with
      | zero => rfl
      | succ k ih => simp [cxostPathOf, ih]
    change (COst.prefixVal a j0 v : ℤ) + (((cxostBlockVal a j0 (cxostBlockOf a A p j0 v k)
      (cxostPathOf a A p j0 v k).length : ℕ) : ℤ) +
        (cxostSys a A p j0).pathValue (cxostPathOf a A p j0 v k)) = _
    rw [hlen, add_left_comm, cxost_pathOf_value v k, show j0 + p * (k + 1) = j0 + p * k + p by
      ring]
    have hsplit : COst.value a (fun j => COst.digit a j v) (j0 + p * k + p) =
        COst.value a (fun j => COst.digit a j v) (j0 + p * k) +
          ∑ r ∈ Finset.range p, COst.digit a (j0 + p * k + r) v * COst.q a (j0 + p * k + r) :=
      Finset.sum_range_add _ _ _
    rw [hsplit, Nat.cast_add, add_comm]
    congr 2
    unfold cxostBlockVal
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [cxostBlk_blockOf hb v k (Finset.mem_range.1 hr)]

/-- Paper: c:ostrowski-automata (c:ostrowski-geometry, existence of the expansion): every
`v ≥ 0` has an address in the block address system. -/
theorem cxost_exists_address (v : ℕ) : ∃ l y b, (cxostSys a A p j0).IsAddress v l y b := by
  have hv : v < COst.q a (j0 + p * (v + 1)) := by
    have := COst.cost_q_ge hb (j0 + p * (v + 1))
    nlinarith
  have hadm := COst.cost_digit_adm hb v
  have hk : cxostFlag a p j0 v (v + 1) = false := by
    unfold cxostFlag
    rw [COst.cost_digit_ge hb hv le_rfl]
    have := hb.pos (j0 + 1) (by omega)
    simp only [decide_eq_false_iff_not]
    omega
  refine ⟨cxostPathOf a A p j0 v (v + 1), some (cxostFlag a p j0 v 0),
    (COst.prefixVal a j0 v : ℤ), ?_, ?_, ?_⟩
  · have h := cxost_pathOf_isPath hb hp hj0 hperA v (v + 1)
    rwa [hk] at h
  · rw [cxost_mem_term]
    refine ⟨_, COst.cost_prefixVal_lt hb j0 v, fun hf => ?_, rfl⟩
    unfold cxostFlag at hf
    have hmax := of_decide_eq_true hf
    rw [mul_zero, add_zero] at hmax
    rw [COst.cost_digit_prefixVal hb]
    simp only [show j0 - 1 < j0 by omega, ↓reduceIte]
    exact (hadm.2 j0 hj0).2 hmax
  · rw [cxost_pathOf_value hb v (v + 1), COst.cost_value_digit hb hv]

end Exist

end GelfondSarnak.PisotNumeration
