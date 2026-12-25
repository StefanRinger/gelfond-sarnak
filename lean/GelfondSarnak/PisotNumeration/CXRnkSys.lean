import GelfondSarnak.PisotNumeration.CXStmtMaster
import GelfondSarnak.PisotNumeration.CXAdrMain
import GelfondSarnak.PisotNumeration.CRankObj

/-!
# Rank objects as trace addresses

Paper, Appendix `pisot.tex`, Section `c:ranks` (c:rank-value, c:rank-trace) and Theorem
`c:finite-state-orbit`, case 2 ("a rank object satisfying (c:rank-trace), with its terminal cap
and copy available to the automaton").

A trace-rank system is a regular trace-address system (deviation from the paper, which goes
through `c:rank-reading`):

* vertices: the reachable caps, with a flag recording whether a digit has been read, and a dead
  vertex (`Option (Bool × caps β)`);
* edges: a vertex and a digit `j ≤ ⌊β⌋`; from the cap `a` the edge is legal when `j < βa`,
  and from the start (cap one, flag `false`) only nonzero digits are legal; a legal edge goes
  to the cap `min(1, βa − j)` with flag `true`, an illegal one to the dead vertex;
* cost `U_{(x,j)}(i) = j·G_i`, which is `Tr(jcβ^i)` for `i ≥ i₀` under (c:rank-trace);
* terminal choices: the copies `0 ≤ b < m(a)` at the cap `a`, none at the dead vertex.

The addresses of `v` are exactly the rank objects with leading zeros deleted: an address is a
legal word from cap one without leading zero, a terminal cap and a copy, of value
`b + ∑_i d_i G_i` (c:rank-value), and conversely the legal object of this value is the object
of rank `v` (`cxrnk_get_of_legal`, the converse of `crank_mem`); leading zeros preserve ranks
(`cxrnk_pad`, from `crank_lead_zero`).

This file contains the system and its combinatorics; the reduction is in `CXRnkMain.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {m : ℝ → ℕ}

/-! ### The converse of `crank_mem` and leading zeros -/

/-- Paper: c:ranks (c:rank-value, converse of `crank_mem`): a legal word from the cap `a` with
a copy `b` below the multiplicity of its terminal cap is the object of rank
`b + ∑_i d_i G_i`. -/
theorem cxrnk_get_of_legal : ∀ (w : List ℕ) (a : ℝ) (b : ℕ), LegalFrom β a w →
    b < m (capAfter β a w) →
    (crankObjs β m a w.length)[b + crankRankW β m w]? = some (w, capAfter β a w, b)
  | [], a, b, _, hb => by
    simp only [List.length_nil, crankRankW, add_zero, capAfter_nil] at hb ⊢
    rw [crankObjs_zero, List.getElem?_map, List.getElem?_range hb]
    rfl
  | j :: w, a, b, hl, hb => by
    obtain ⟨hj, hl'⟩ := hl
    rw [capAfter_cons] at hb ⊢
    have ih := cxrnk_get_of_legal w (capStep β a j) b hl' hb
    have hlt : b + crankRankW β m w < (crankBlk β m a w.length j).length := by
      rw [crankBlk, List.length_map]
      exact (List.getElem?_eq_some_iff.1 ih).1
    rw [List.length_cons, crankObjs_succ, crankRankW,
      show b + (j * crankG β m w.length + crankRankW β m w) =
        j * crankG β m w.length + (b + crankRankW β m w) by ring,
      ← crank_offset (m := m) (i := w.length) hj, crank_fm_get_of _ (Nat.lt_ceil.2 hj) hlt,
      crankBlk, List.getElem?_map, ih]
    rfl

/-- Leading zeros preserve ranks (iterated `crank_lead_zero`). -/
theorem cxrnk_pad (hβ : 1 < β) {i v : ℕ} {o : CRankObj} (h : (crankObjs β m 1 i)[v]? = some o) :
    ∀ k : ℕ, (crankObjs β m 1 (i + k))[v]? = some (List.replicate k 0 ++ o.1, o.2)
  | 0 => by simpa using h
  | k + 1 => by
    have ih := cxrnk_pad hβ h k
    have hv : v < crankG β m (i + k) := (List.getElem?_eq_some_iff.1 ih).1
    rw [← add_assoc, crank_lead_zero hβ hv, ih]
    simp [List.replicate_succ]

/-- A rank word with a nonzero leading digit is not longer than its rank. -/
theorem cxrnk_len_le (hβ : 1 < β) (hm : ∀ a ∈ caps β, 0 < m a) {j : ℕ} (w : List ℕ)
    (hj : j ≠ 0) (b : ℕ) : (j :: w).length ≤ b + crankRankW β m (j :: w) := by
  simp only [crankRankW, List.length_cons]
  have h1 := crank_G_ge hβ hm w.length
  have h2 : crankG β m w.length ≤ j * crankG β m w.length :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj)
  omega

/-- Every word is a block of zeros followed by a word without leading zero. -/
theorem cxrnk_split_zeros : ∀ w : List ℕ, ∃ (k : ℕ) (w' : List ℕ),
    w = List.replicate k 0 ++ w' ∧ ∀ j ∈ w'.head?, j ≠ 0
  | [] => ⟨0, [], rfl, by simp⟩
  | j :: w => by
    by_cases hj : j = 0
    · obtain ⟨k, w', hw, hw'⟩ := cxrnk_split_zeros w
      exact ⟨k + 1, w', by rw [hj, hw, List.replicate_succ, List.cons_append], hw'⟩
    · exact ⟨0, j :: w, rfl, by simpa using hj⟩

theorem cxrnk_capAfter_zeros (hβ : 1 < β) : ∀ k : ℕ, capAfter β 1 (List.replicate k 0) = 1
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, capAfter_cons, crank_capStep_one_zero hβ, cxrnk_capAfter_zeros hβ k]

theorem cxrnk_rankW_zeros (w : List ℕ) :
    ∀ k : ℕ, crankRankW β m (List.replicate k 0 ++ w) = crankRankW β m w
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, crankRankW, zero_mul, zero_add,
      cxrnk_rankW_zeros w k]

/-- The digits of a legal word from a cap in `(0, 1]` are at most `⌊β⌋`. -/
theorem cxrnk_digit_le (hβ : 1 < β) : ∀ (w : List ℕ) (a : ℝ), 0 < a → a ≤ 1 → LegalFrom β a w →
    ∀ j ∈ w, j ≤ ⌊β⌋₊
  | [], _, _, _, _ => by simp
  | j :: w, a, h0, h1, hl => by
    obtain ⟨hj, hl'⟩ := hl
    have hs := capStep_mem hj
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact Nat.le_floor (by nlinarith)
    · exact cxrnk_digit_le hβ w _ hs.1 hs.2 hl' i hi

/-! ### Letters -/

theorem cxrnk_letter_zero (q : ℕ) : digitLetter q 0 = 0 := Fin.ext (by simp [digitLetter])

theorem cxrnk_letter_val {q : ℕ} (x : Fin (q + 1)) : digitLetter q (x : ℕ) = x :=
  Fin.ext (digitLetter_val (Nat.lt_succ_iff.1 x.2))

/-- Deleting leading zeros of the letter word. -/
theorem cxrnk_dropWhile (q : ℕ) (w' : List ℕ) (hw : ∀ j ∈ w'.head?, j ≠ 0)
    (hq : ∀ j ∈ w', j ≤ q) : ∀ k : ℕ,
    ((List.replicate k 0 ++ w').map (digitLetter q)).dropWhile (fun d => decide (d = 0)) =
      w'.map (digitLetter q)
  | 0 => by
    cases w' with
    | nil => rfl
    | cons j w =>
      have hj : j ≠ 0 := hw j rfl
      have hne : digitLetter q j ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        rw [digitLetter_val (hq j List.mem_cons_self)] at this
        exact hj this
      simp only [List.replicate_zero, List.nil_append, List.map_cons]
      rw [List.dropWhile_cons_of_neg (by simpa using hne)]
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, List.map_cons, cxrnk_letter_zero,
      List.dropWhile_cons_of_pos (by simp)]
    exact cxrnk_dropWhile q w' hw hq k

/-! ### The address system -/

/-- The vertices: the dead vertex `none`, and a reachable cap with a flag recording whether a
digit has been read. -/
abbrev CXRnkV (β : ℝ) : Type := Option (Bool × ↥(caps β))

/-- The edge transition: a legal digit `j < βa` (nonzero before the first digit) goes to the
cap `min(1, βa − j)`; an illegal digit goes to the dead vertex. -/
def cxrnkStep (β : ℝ) : CXRnkV β → Fin (⌊β⌋₊ + 1) → CXRnkV β
  | none, _ => none
  | some (f, a), j =>
    if h : ((j : ℕ) : ℝ) < β * a ∧ (f = true ∨ (j : ℕ) ≠ 0) then
      some (true, ⟨capStep β a j, capAfter_mem_caps a.2 (u := [(j : ℕ)]) ⟨h.1, trivial⟩⟩)
    else none

/-- The cap of a vertex (`1` at the dead vertex, which is never used). -/
def cxrnkCap : CXRnkV β → ℝ
  | none => 1
  | some p => p.2

/-- The terminal choices: the copies at the cap. -/
def cxrnkTerm (m : ℝ → ℕ) : CXRnkV β → Finset ℤ
  | none => ∅
  | some p => Finset.Ico 0 (m p.2 : ℤ)

/-- The start vertex: cap one, no digit read. -/
def cxrnkStart (β : ℝ) : CXRnkV β := some (false, ⟨1, one_mem_caps β⟩)

/-- Paper: c:ranks as a regular trace-address system: edges `(x, j)` with cost `j·G_i`,
terminal choices the copies at the terminal cap. -/
@[reducible] def cxrnkSys (β : ℝ) (m : ℝ → ℕ) [Fintype ↥(caps β)] : AddressSystem Unit where
  V := CXRnkV β
  E := CXRnkV β × Fin (⌊β⌋₊ + 1)
  src e := e.1
  tgt e := cxrnkStep β e.1 e.2
  start := cxrnkStart β
  cost e i := ((e.2 : ℕ) : ℤ) * (crankG β m i : ℤ)
  term := cxrnkTerm m
  label _ _ := ()

/-- The path along a digit word. -/
def cxrnkPath (β : ℝ) : CXRnkV β → List ℕ → List (CXRnkV β × Fin (⌊β⌋₊ + 1))
  | _, [] => []
  | x, j :: w => (x, digitLetter ⌊β⌋₊ j) :: cxrnkPath β (cxrnkStep β x (digitLetter ⌊β⌋₊ j)) w

/-- The digits of a path. -/
def cxrnkDigits (l : List (CXRnkV β × Fin (⌊β⌋₊ + 1))) : List ℕ := l.map fun e => (e.2 : ℕ)

theorem cxrnk_path_snd : ∀ (x : CXRnkV β) (w : List ℕ),
    (cxrnkPath β x w).map Prod.snd = w.map (digitLetter ⌊β⌋₊)
  | _, [] => rfl
  | x, j :: w => by
    rw [cxrnkPath, List.map_cons, List.map_cons, cxrnk_path_snd _ w]

theorem cxrnk_digits_path : ∀ (x : CXRnkV β) (w : List ℕ), (∀ j ∈ w, j ≤ ⌊β⌋₊) →
    cxrnkDigits (cxrnkPath β x w) = w
  | _, [], _ => rfl
  | x, j :: w, hw => by
    rw [cxrnkPath, cxrnkDigits, List.map_cons]
    have h1 := cxrnk_digits_path (cxrnkStep β x (digitLetter ⌊β⌋₊ j)) w
      (fun i hi => hw i (List.mem_cons_of_mem j hi))
    rw [cxrnkDigits] at h1
    rw [h1, digitLetter_val (hw j List.mem_cons_self)]

theorem cxrnk_letters (l : List (CXRnkV β × Fin (⌊β⌋₊ + 1))) :
    (cxrnkDigits l).map (digitLetter ⌊β⌋₊) = l.map Prod.snd := by
  rw [cxrnkDigits, List.map_map]
  exact List.map_congr_left fun e _ => cxrnk_letter_val e.2

variable [Fintype ↥(caps β)]

/-- The value of a path is the rank contribution `∑_i d_i G_i` of its digits. -/
theorem cxrnk_pathValue : ∀ l : List (cxrnkSys β m).E,
    (cxrnkSys β m).pathValue l = (crankRankW β m (cxrnkDigits l) : ℤ)
  | [] => rfl
  | e :: l => by
    show ((e.2 : ℕ) : ℤ) * (crankG β m l.length : ℤ) + (cxrnkSys β m).pathValue l =
      (crankRankW β m ((e.2 : ℕ) :: cxrnkDigits l) : ℤ)
    rw [cxrnk_pathValue l, crankRankW, cxrnkDigits, List.length_map]
    push_cast
    rfl

/-- A legal word (without leading zero from an unflagged vertex) is a path ending at its
terminal cap. -/
theorem cxrnk_isPath_of_legal (hβ : 1 < β) : ∀ (w : List ℕ) (f : Bool) (a : ↥(caps β)),
    LegalFrom β a w → (f = false → ∀ j ∈ w.head?, j ≠ 0) →
    ∃ p : Bool × ↥(caps β), (cxrnkSys β m).IsPathFrom (some (f, a)) (cxrnkPath β (some (f, a)) w)
      (some p) ∧ (p.2 : ℝ) = capAfter β a w
  | [], f, a, _, _ => ⟨(f, a), rfl, rfl⟩
  | j :: w, f, a, hl, hf => by
    obtain ⟨hj, hl'⟩ := hl
    have hjq : j ≤ ⌊β⌋₊ :=
      cxrnk_digit_le hβ [j] a (caps_mem a.2).1 (caps_mem a.2).2 ⟨hj, trivial⟩ j
        List.mem_cons_self
    have hval : ((digitLetter ⌊β⌋₊ j : Fin (⌊β⌋₊ + 1)) : ℕ) = j := digitLetter_val hjq
    have hcond : (((digitLetter ⌊β⌋₊ j : Fin (⌊β⌋₊ + 1)) : ℕ) : ℝ) < β * a ∧
        (f = true ∨ ((digitLetter ⌊β⌋₊ j : Fin (⌊β⌋₊ + 1)) : ℕ) ≠ 0) := by
      rw [hval]
      refine ⟨hj, ?_⟩
      cases f with
      | true => exact Or.inl rfl
      | false => exact Or.inr (hf rfl j rfl)
    have hmem : capStep β a j ∈ caps β := capAfter_mem_caps a.2 (u := [j]) ⟨hj, trivial⟩
    have hstep : cxrnkStep β (some (f, a)) (digitLetter ⌊β⌋₊ j) =
        some (true, ⟨capStep β a j, hmem⟩) := by
      rw [cxrnkStep, dite_eq_left hcond]
      simp only [hval]
    obtain ⟨p, hp, hcap⟩ := cxrnk_isPath_of_legal hβ w true ⟨capStep β a j, hmem⟩ hl'
      (fun h => absurd h (by simp))
    refine ⟨p, ⟨rfl, ?_⟩, ?_⟩
    · show (cxrnkSys β m).IsPathFrom (cxrnkStep β (some (f, a)) (digitLetter ⌊β⌋₊ j))
        (cxrnkPath β (cxrnkStep β (some (f, a)) (digitLetter ⌊β⌋₊ j)) w) (some p)
      rw [hstep]
      exact hp
    · rw [hcap, capAfter_cons]

/-- Decoding a path that does not end at the dead vertex: its digits form a legal word from the
cap of its first vertex, without leading zero from an unflagged vertex, and its end vertex has
the terminal cap. -/
theorem cxrnk_decode : ∀ (l : List (cxrnkSys β m).E) (x y : CXRnkV β),
    (cxrnkSys β m).IsPathFrom x l y → y ≠ none →
    ∃ (f : Bool) (a : ↥(caps β)), x = some (f, a) ∧ LegalFrom β a (cxrnkDigits l) ∧
      cxrnkCap y = capAfter β a (cxrnkDigits l) ∧
      (f = false → ∀ j ∈ (cxrnkDigits l).head?, j ≠ 0)
  | [], x, y, hp, hy => by
    have hxy : x = y := hp
    subst hxy
    obtain ⟨⟨f, a⟩, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    exact ⟨f, a, rfl, trivial, rfl, fun _ j hj => by simp [cxrnkDigits] at hj⟩
  | e :: l, x, y, hp, hy => by
    obtain ⟨hs, hp'⟩ := hp
    obtain ⟨f', a', ht, hl, hcap, -⟩ := cxrnk_decode l _ y hp' hy
    have hs' : e.1 = x := hs
    have ht' : cxrnkStep β e.1 e.2 = some (f', a') := ht
    rw [hs'] at ht'
    cases x with
    | none => exact absurd ht' (by simp [cxrnkStep])
    | some p =>
      obtain ⟨f, a⟩ := p
      rw [cxrnkStep] at ht'
      split_ifs at ht' with hc
      have hpa : a' = ⟨capStep β a e.2, capAfter_mem_caps a.2 (u := [((e.2 : ℕ))]) ⟨hc.1, trivial⟩⟩ :=
        (Prod.mk.inj (Option.some.inj ht')).2.symm
      refine ⟨f, a, rfl, ⟨hc.1, ?_⟩, ?_, ?_⟩
      · rw [hpa] at hl; exact hl
      · rw [hcap, hpa]; rfl
      · intro hf j hj
        simp only [cxrnkDigits, List.map_cons, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hj
        subst hj
        rcases hc.2 with h | h
        · rw [hf] at h; exact absurd h (by simp)
        · exact h

end GelfondSarnak.PisotNumeration
