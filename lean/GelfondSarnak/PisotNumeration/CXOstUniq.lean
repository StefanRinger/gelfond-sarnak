import GelfondSarnak.PisotNumeration.CXOstSys

/-!
# Every address is the canonical expansion

Paper, Appendix `pisot.tex`, proof of Corollary `c:ostrowski-automata`: "Canonical uniqueness
gives exactly one integer label for every accepted address, including the zero and top
conventions." (Uniqueness of the Ostrowski expansion, c:ostrowski-geometry.)

An address `(l, y, b)` of `v` in the block address system `cxostSys a A p j₀` determines a digit
function `cxostAddrDigits a A p j₀ b l`: the digits of the prefix value `b` below `j₀`, then the
blocks of `l` (the last edge of `l` is the block `0`).

* `cxostAddrDigits_supp`, `cxostAddrDigits_value`: it is supported below `j₀ + p·|l|` and has
  the value `b + ∑_i U_{e_i}(i)`;
* `cxostAddrDigits_adm`: along a path from the start it satisfies the Ostrowski rules (the flag
  vertices carry the maximal-digit rule across block boundaries, the terminal choice across the
  prefix boundary);
* `cxostAddrDigits_word`: the word read along the address (blocks high first, then the prefix)
  is the digit word of `cxostAddrDigits`;
* `cxost_address_digits`: for an address of `v` it is the digit sequence of `v`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- The digit function of an address: the digits of the prefix value `b` below `j₀`, then the
blocks of the path (high first; the last edge is the block `0`). -/
def cxostAddrDigits (a : ℕ → ℕ) (A p j0 b : ℕ) :
    List (Bool × (Fin p → Fin (A + 1))) → ℕ → ℕ
  | [] => fun j => COst.digit a j b
  | e :: l => fun j => if j0 + p * l.length ≤ j ∧ j < j0 + p * l.length + p then
      cxostBlk e.2 (j - (j0 + p * l.length)) else cxostAddrDigits a A p j0 b l j

variable {a : ℕ → ℕ} {A p j0 : ℕ}

theorem cxostAddrDigits_low (b : ℕ) (e : Bool × (Fin p → Fin (A + 1)))
    (l : List (Bool × (Fin p → Fin (A + 1)))) {j : ℕ} (hj : j < j0 + p * l.length) :
    cxostAddrDigits a A p j0 b (e :: l) j = cxostAddrDigits a A p j0 b l j := by
  simp only [cxostAddrDigits]
  split_ifs with h
  · exact absurd h.2 (by omega)
  · rfl

theorem cxostAddrDigits_blk (b : ℕ) (e : Bool × (Fin p → Fin (A + 1)))
    (l : List (Bool × (Fin p → Fin (A + 1)))) {r : ℕ} (hr : r < p) :
    cxostAddrDigits a A p j0 b (e :: l) (j0 + p * l.length + r) = cxostBlk e.2 r := by
  simp only [cxostAddrDigits]
  split_ifs with h
  · congr 1; omega
  · exact absurd ⟨by omega, by omega⟩ h

theorem cxostAddrDigits_supp (hb : COst.Bounded a A) {b : ℕ} (hb0 : b < COst.q a j0) :
    ∀ (l : List (Bool × (Fin p → Fin (A + 1)))) (j : ℕ), j0 + p * l.length ≤ j →
      cxostAddrDigits a A p j0 b l j = 0
  | [], j, hj => COst.cost_digit_ge hb hb0 (by simpa using hj)
  | e :: l, j, hj => by
    simp only [List.length_cons, Nat.mul_succ] at hj
    simp only [cxostAddrDigits]
    split_ifs with h
    · exact absurd h.2 (by omega)
    · exact cxostAddrDigits_supp hb hb0 l j (by omega)

/-- The value of the digit function of an address is `b + ∑_i U_{e_i}(i)`. -/
theorem cxostAddrDigits_value (hb : COst.Bounded a A) {b : ℕ} (hb0 : b < COst.q a j0) :
    ∀ l : List (Bool × (Fin p → Fin (A + 1))),
      (COst.value a (cxostAddrDigits a A p j0 b l) (j0 + p * l.length) : ℤ) =
        b + (cxostSys a A p j0).pathValue l
  | [] => by
    simp only [List.length_nil, mul_zero, add_zero]
    rw [show cxostAddrDigits a A p j0 b [] = fun j => COst.digit a j b from rfl,
      COst.cost_value_digit hb hb0]
    simp [AddressSystem.pathValue]
  | e :: l => by
    have ih := cxostAddrDigits_value hb hb0 l
    have hsplit : COst.value a (cxostAddrDigits a A p j0 b (e :: l)) (j0 + p * (e :: l).length) =
        COst.value a (cxostAddrDigits a A p j0 b l) (j0 + p * l.length) +
          cxostBlockVal a j0 e.2 l.length := by
      rw [List.length_cons, Nat.mul_succ, ← add_assoc]
      unfold COst.value
      rw [Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by
          rw [cxostAddrDigits_low b e l (Finset.mem_range.1 hj)]
      · unfold cxostBlockVal
        exact Finset.sum_congr rfl fun r hr => by
          rw [cxostAddrDigits_blk b e l (Finset.mem_range.1 hr)]
    change _ = (b : ℤ) + (((cxostBlockVal a j0 e.2 l.length : ℕ) : ℤ) +
      (cxostSys a A p j0).pathValue l)
    rw [hsplit, Nat.cast_add]
    linarith

/-- A path from the dead vertex ends there. -/
theorem cxostSys_path_none :
    ∀ {l : List (Bool × (Fin p → Fin (A + 1)))} {y : Option Bool},
      (cxostSys a A p j0).IsPathFrom none l y → y = none
  | [], _, h => h.symm
  | _ :: _, _, h => absurd h.1 (by simp [cxostSys])

/-- Paper: c:ostrowski-automata ("the maximal-digit restriction [...] is a finite regular
constraint on consecutive block letters"; "the finite lower prefix is a terminal choice"): along
a path from a flag vertex, with a terminal choice, the digit function satisfies the Ostrowski
rules, and its top digit vanishes after the flag `true`. -/
theorem cxostAddrDigits_adm (hb : COst.Bounded a A) (hp : 1 ≤ p) (hj0 : 1 ≤ j0)
    (hperA : ∀ i r, a (j0 + p * i + r + 1) = a (j0 + r + 1)) :
    ∀ (l : List (Bool × (Fin p → Fin (A + 1)))) (x : Bool) (y : Option Bool),
      (cxostSys a A p j0).IsPathFrom (some x) l y → ∀ b : ℕ,
      (b : ℤ) ∈ (cxostSys a A p j0).term y →
      COst.Admissible a (cxostAddrDigits a A p j0 b l) ∧
        (x = true → cxostAddrDigits a A p j0 b l (j0 + p * l.length - 1) = 0)
  | [], x, y, h, b, hbt => by
    have hy : some x = y := h
    subst hy
    obtain ⟨n, -, hn, hnb⟩ := cxost_mem_term.1 hbt
    have hnb' : n = b := by exact_mod_cast hnb
    subst hnb'
    refine ⟨COst.cost_digit_adm hb n, fun hx => ?_⟩
    simp only [cxostAddrDigits, List.length_nil, mul_zero, add_zero]
    exact hn hx
  | e :: l, x, y, h, b, hbt => by
    obtain ⟨hsrc, hl⟩ := h
    have hx : e.1 = x := by simpa [cxostSys] using hsrc
    by_cases hv : CXOstValid a j0 e.1 e.2
    · have htgt : (cxostSys a A p j0).tgt e = some (decide (cxostBlk e.2 0 = a (j0 + 1))) :=
        cxostSys_tgt_valid hv
      rw [htgt] at hl
      obtain ⟨hadm, htop⟩ := cxostAddrDigits_adm hb hp hj0 hperA l _ y hl b hbt
      obtain ⟨hv1, hv2, hv3⟩ := hv
      have hbq : b < COst.q a j0 := by
        rcases y with _ | f
        · simp [cxostSys, cxostTerm] at hbt
        · obtain ⟨n, hnq, -, hnb⟩ := cxost_mem_term.1 hbt
          have : n = b := by exact_mod_cast hnb
          omega
      set n := j0 + p * l.length with hn
      have hlow : ∀ j < n, cxostAddrDigits a A p j0 b (e :: l) j =
          cxostAddrDigits a A p j0 b l j := fun j hj => cxostAddrDigits_low b e l hj
      have hblk : ∀ r < p, cxostAddrDigits a A p j0 b (e :: l) (n + r) = cxostBlk e.2 r :=
        fun r hr => cxostAddrDigits_blk b e l hr
      have hhigh : ∀ j, n + p ≤ j → cxostAddrDigits a A p j0 b (e :: l) j = 0 := by
        intro j hj
        refine cxostAddrDigits_supp hb hbq (e :: l) j ?_
        simp only [List.length_cons, Nat.mul_succ]; omega
      have hper : ∀ r, a (n + r + 1) = a (j0 + r + 1) := fun r => hperA l.length r
      refine ⟨⟨?_, fun j hj1 => ?_⟩, fun hxt => ?_⟩
      · rw [hlow 0 (by omega)]; exact hadm.1
      · rcases Nat.lt_or_ge j n with hjn | hjn
        · rw [hlow j hjn, hlow (j - 1) (by omega)]
          exact hadm.2 j hj1
        rcases Nat.lt_or_ge j (n + p) with hjp | hjp
        · obtain ⟨r, rfl⟩ : ∃ r, j = n + r := ⟨j - n, by omega⟩
          have hr : r < p := by omega
          rw [hblk r hr, hper r]
          refine ⟨hv1 r hr, fun hmax => ?_⟩
          rcases Nat.eq_zero_or_pos r with hr0 | hr0
          · subst hr0
            rw [hlow _ (by omega)]
            have := htop (decide_eq_true hmax)
            simpa using this
          · rw [show n + r - 1 = n + (r - 1) by omega, hblk (r - 1) (by omega)]
            exact hv2 r hr0 hr hmax
        · rw [hhigh j hjp]
          refine ⟨Nat.zero_le _, fun h0 => ?_⟩
          have := hb.pos (j + 1) (by omega)
          omega
      · simp only [List.length_cons, Nat.mul_succ]
        rw [show j0 + (p * l.length + p) - 1 = n + (p - 1) by omega, hblk (p - 1) (by omega)]
        exact hv3 (hx.trans hxt)
    · rw [cxostSys_tgt_invalid hv] at hl
      have := cxostSys_path_none hl
      subst this
      simp [cxostSys, cxostTerm] at hbt

/-- The word read along an address (blocks high first, then the prefix) is the digit word of
its digit function. -/
theorem cxostAddrDigits_word (b : ℕ) :
    ∀ l : List (Bool × (Fin p → Fin (A + 1))),
      l.flatMap (fun e => cxostSeg A (cxostBlk e.2) 0 p) ++
          cxostSeg A (fun j => COst.digit a j b) 0 j0 =
        cxostSeg A (cxostAddrDigits a A p j0 b l) 0 (j0 + p * l.length)
  | [] => by simp [cxostAddrDigits]
  | e :: l => by
    rw [List.flatMap_cons, List.append_assoc, cxostAddrDigits_word b l, List.length_cons,
      Nat.mul_succ, ← add_assoc,
      cxostSeg_add (cxostAddrDigits a A p j0 b (e :: l)) 0 (j0 + p * l.length) p, zero_add]
    congr 1
    · exact cxostSeg_congr fun r hr => by rw [cxostAddrDigits_blk b e l hr, zero_add]
    · exact cxostSeg_congr fun r hr => by rw [cxostAddrDigits_low b e l (by omega)]

/-- Paper: c:ostrowski-automata with c:ostrowski-geometry (uniqueness of the expansion): the
digit function of any address of `v` is the Ostrowski digit sequence of `v`. -/
theorem cxost_address_digits (hb : COst.Bounded a A) (hp : 1 ≤ p) (hj0 : 1 ≤ j0)
    (hperA : ∀ i r, a (j0 + p * i + r + 1) = a (j0 + r + 1)) {v : ℕ}
    {l : List (Bool × (Fin p → Fin (A + 1)))} {y : Option Bool} {b : ℤ}
    (h : (cxostSys a A p j0).IsAddress v l y b) :
    ∃ n : ℕ, (n : ℤ) = b ∧ n < COst.q a j0 ∧
      cxostAddrDigits a A p j0 n l = fun j => COst.digit a j v := by
  obtain ⟨hpath, hterm, hval⟩ := h
  obtain ⟨n, hnq, hnb⟩ : ∃ n : ℕ, n < COst.q a j0 ∧ (n : ℤ) = b := by
    rcases y with _ | f
    · simp [cxostSys, cxostTerm] at hterm
    · obtain ⟨n, hnq, -, hnb⟩ := cxost_mem_term.1 hterm
      exact ⟨n, hnq, hnb⟩
  subst hnb
  refine ⟨n, rfl, hnq, ?_⟩
  have hadm := (cxostAddrDigits_adm hb hp hj0 hperA l false y hpath n hterm).1
  have hsupp := cxostAddrDigits_supp hb hnq l
  have hv := cxostAddrDigits_value (p := p) hb hnq l
  rw [← hval] at hv
  have hv' : COst.value a (cxostAddrDigits a A p j0 n l) (j0 + p * l.length) = v := by
    exact_mod_cast hv
  exact (COst.cost_expansion hb v).2.2 _ _ hadm hsupp hv'

end GelfondSarnak.PisotNumeration
