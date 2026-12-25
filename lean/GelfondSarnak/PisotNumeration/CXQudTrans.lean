import GelfondSarnak.PisotNumeration.CXQudMach
import GelfondSarnak.PisotNumeration.CXQudFoldDig

/-!
# The two transducers on genuine digits

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, paragraph "Quadratic units".

*Negative norm.* "Pad the positive word to even length `H'` and read `i = H' − 1, …, 0`. At an
odd index `i = 2k − 1`, remember `u_k = e_{2k}(v)`, initially zero, and read
`v_{k−1} = e_{2k−1}(v)`. Starting with `h_{H'/2} = 0`, the transition computes
`(h_{k−1}, U_k, V_{k−1})`. Emit `U_k = e_{−2k}(v)` now, and retain `V_{k−1}` for the next even
step, when the new even input digit is remembered. The emitted pair at every index is thus
`(e_i(v), e_{−i−1}(v))`." This is the transducer `(cxqudFoldM n, cxqudFoldEm n)`, with states
`(phase, h, stored digit)`; `cxqud_foldM_pairs` computes its run and emissions pair by pair, and
`cxqud_fold_emit` identifies the emissions on the padded word of `v` with `e_{−i−1}(v)`
(`cxqud_fold_digits`).

*Positive norm.* "For positive norm its second component is the preceding positive digit,
initially the padded zero" (Lemma `c:quadratic-reflection`, `e_{−i} = e_i`): the one-letter delay
`(cxqudDelayM n, cxqudDelayEm n)`, `cxqud_delay_emit`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Automata GelfondSarnak.Pisot

/-- The letters of `f(H − 1), f(H − 2), …, f(H − m)` (high first). -/
def cxqudRevL (n : ℕ) (f : ℕ → ℕ) (H m : ℕ) : List (Fin (n + 1)) :=
  (List.range m).map fun j => digitLetter n (f (H - 1 - j))

theorem cxqudRevL_length (n : ℕ) (f : ℕ → ℕ) (H m : ℕ) : (cxqudRevL n f H m).length = m := by
  simp [cxqudRevL]

theorem cxqudRevL_two (n : ℕ) (f : ℕ → ℕ) (H m : ℕ) :
    cxqudRevL n f H (2 * (m + 1)) = cxqudRevL n f H (2 * m) ++
      [digitLetter n (f (H - 1 - 2 * m)), digitLetter n (f (H - 1 - (2 * m + 1)))] := by
  unfold cxqudRevL
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ]
  simp

theorem cxqud_digitLetter_zero (n : ℕ) : digitLetter n 0 = 0 := by
  ext; simp [digitLetter]

/-! ### The folded transducer (negative norm) -/

section Fold

variable (n : ℕ)

/-- Paper: ccost:fold-transition, as a transducer on letters. State `(false, h_k, u_k)` before
an odd index, `(true, h_{k−1}, V_{k−1})` before an even index. -/
def cxqudFoldM : Automaton (n + 1) (Bool × Bool × Fin (n + 1)) where
  initial := (false, false, 0)
  step d s := if s.1 then (false, s.2.1, d)
    else (true, cxqudT s.2.2 d s.2.1, digitLetter n (n * (cxqudT s.2.2 d s.2.1).toNat - d))

/-- The emission: `U_k = u_k + h_{k−1} − h_k` at an odd index, the retained `V_{k−1}` at an even
index. -/
def cxqudFoldEm (d : Fin (n + 1)) (s : Bool × Bool × Fin (n + 1)) : Fin (n + 1) :=
  if s.1 then s.2.2 else digitLetter n (s.2.2 + (cxqudT s.2.2 d s.2.1).toNat - s.2.1.toNat)

/-- The run of the folded transducer on the top `2m` letters of a word of length `2K`: the
state is `(false, h_{K−m}, u_{K−m})` and the emissions are `E_{2K−1}, …, E_{2K−2m}`. -/
theorem cxqud_foldM_pairs {d : ℕ → ℕ} {K : ℕ} (hd : CXQudFoldHyp n d K) (m : ℕ) (hm : m ≤ K) :
    (cxqudFoldM n).run (cxqudRevL n d (2 * K) (2 * m)) (cxqudFoldM n).initial =
        (false, cxqudH d K (K - m), digitLetter n (d (2 * (K - m)))) ∧
      cxqudMOut (cxqudFoldM n) (cxqudFoldEm n) (cxqudRevL n d (2 * K) (2 * m))
          (cxqudFoldM n).initial = cxqudRevL n (cxqudE n d K) (2 * K) (2 * m) := by
  induction m with
  | zero =>
    refine ⟨?_, rfl⟩
    simp only [Nat.sub_zero, cxqudH_ge (le_refl K), hd.top (2 * K) le_rfl, cxqud_digitLetter_zero]
    rfl
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    set k := K - (m + 1) with hk
    have hkK : k < K := by omega
    have e1 : 2 * K - 1 - 2 * m = 2 * k + 1 := by omega
    have e2 : 2 * K - 1 - (2 * m + 1) = 2 * k := by omega
    have e3 : K - m = k + 1 := by omega
    rw [cxqudRevL_two, cxqudRevL_two, e1, e2, Automaton.run_append, cxqudMOut_append, ih1, ih2, e3]
    have hv1 : ((digitLetter n (d (2 * k + 1)) : Fin (n + 1)) : ℕ) = d (2 * k + 1) :=
      digitLetter_val (hd.le _)
    have hv2 : ((digitLetter n (d (2 * (k + 1))) : Fin (n + 1)) : ℕ) = d (2 * k + 2) :=
      digitLetter_val (hd.le _)
    have hT : cxqudT (d (2 * k + 2)) (d (2 * k + 1)) (cxqudH d K (k + 1)) = cxqudH d K k :=
      (cxqudH_lt hkK).symm
    constructor
    · simp only [Automaton.run_cons, Automaton.run_nil, cxqudFoldM, Bool.false_eq_true,
        ↓reduceIte, hv1, hv2, hT]
    · simp only [cxqudMOut, cxqudFoldM, cxqudFoldEm, Bool.false_eq_true, ↓reduceIte, hv1, hv2,
        hT, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [cxqudE_odd, cxqudE_even]
      exact ⟨rfl, rfl⟩

end Fold

namespace CQuadData

variable (q : CQuadData)

/-- The genuine word of `v` as letters. -/
theorem cxqud_word_letters (v : ℕ) :
    toLetters q.β (creadWord q.β v) =
      cxqudRevL ⌊q.β⌋₊ (fun j => digitAt q.β v j) (topPlace q.β v) (topPlace q.β v) := by
  unfold toLetters creadWord lowerDigits cxqudRevL
  rw [List.map_map]
  rfl

/-- Padding the genuine word to even length `2K`, `K = ⌈t/2⌉`, gives the letters of the digits
at the places `2K − 1, …, 0`. -/
theorem cxqud_pad_word (v : ℕ) :
    cxqudPad (toLetters q.β (creadWord q.β v)) =
        cxqudRevL ⌊q.β⌋₊ (fun j => digitAt q.β v j) (2 * ((topPlace q.β v + 1) / 2))
          (2 * ((topPlace q.β v + 1) / 2)) ∧
      cxqudPad (toLetters q.β (creadWord q.β v)) =
        List.replicate (2 * ((topPlace q.β v + 1) / 2) - topPlace q.β v) 0 ++
          toLetters q.β (creadWord q.β v) := by
  rw [q.cxqud_word_letters v]
  set t := topPlace q.β v with ht
  unfold cxqudPad
  rw [cxqudRevL_length]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [ite_eq_left h, show 2 * ((t + 1) / 2) = t by omega, Nat.sub_self]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by omega), show 2 * ((t + 1) / 2) = t + 1 by omega,
      show t + 1 - t = 1 by omega]
    refine ⟨?_, rfl⟩
    unfold cxqudRevL
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have h0 : digitAt q.β v t = 0 := digitAt_eq_zero q.one_lt (by rw [ht])
    congr 1
    · simp only [show t + 1 - 1 - 0 = t by omega, h0, cxqud_digitLetter_zero]
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp]
      congr 2
      omega

/-- Paper: c:full-automata ("Quadratic units", negative norm). On the padded word of `v`,
the folded transducer emits `e_{−2K}(v), …, e_{−1}(v)`: the reversed complete negative word
behind bottom zeros. -/
theorem cxqud_fold_emit (hσ : q.σ = -1) (v : ℕ) :
    cxqudMOut (cxqudFoldM ⌊q.β⌋₊) (cxqudFoldEm ⌊q.β⌋₊)
        (cxqudPad (toLetters q.β (creadWord q.β v))) (cxqudFoldM ⌊q.β⌋₊).initial =
      List.replicate (2 * ((topPlace q.β v + 1) / 2) - q.cxqudDepth v) 0 ++
        (toLetters q.β (q.cxqudNegWord v)).reverse := by
  set K := (topPlace q.β v + 1) / 2 with hK
  have hKt : topPlace q.β v ≤ 2 * K := by omega
  have hyp := q.cxqud_fold_hyp hσ v K hKt
  rw [(q.cxqud_pad_word v).1, ← hK, (cxqud_foldM_pairs ⌊q.β⌋₊ hyp K le_rfl).2]
  have hE : cxqudE ⌊q.β⌋₊ (fun j => digitAt q.β v j) K = q.cxqudNegDig v := by
    funext i; exact (q.cxqud_fold_digits hσ v K hKt i).symm
  rw [hE]
  exact q.cxqud_emit_form v (2 * K) fun i hi => by
    rw [q.cxqud_fold_digits hσ v K hKt i]; exact cxqudE_ge hyp hi

end CQuadData

/-! ### The delay transducer (positive norm) -/

section Delay

variable (n : ℕ)

/-- Paper: c:quadratic-reflection, as a transducer: remember the preceding digit. -/
def cxqudDelayM : Automaton (n + 1) (Fin (n + 1)) where
  initial := 0
  step d _ := d

/-- Emit the preceding digit (initially the padded zero). -/
def cxqudDelayEm (_d : Fin (n + 1)) (s : Fin (n + 1)) : Fin (n + 1) := s

theorem cxqud_delay_out (w : List (Fin (n + 1))) (s : Fin (n + 1)) :
    cxqudMOut (cxqudDelayM n) (cxqudDelayEm n) w s = (s :: w).dropLast := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih =>
    change s :: cxqudMOut (cxqudDelayM n) (cxqudDelayEm n) w d = _
    rw [ih]; rfl

end Delay

namespace CQuadData

variable (q : CQuadData)

/-- Paper: c:full-automata ("Quadratic units", positive norm). On the genuine word of `v`, the
delay emits `e_{−t}(v), …, e_{−1}(v)` (`e_{−i} = e_i`): the reversed complete negative word
behind bottom zeros. -/
theorem cxqud_delay_emit (hσ : q.σ = 1) (v : ℕ) :
    cxqudMOut (cxqudDelayM ⌊q.β⌋₊) (cxqudDelayEm ⌊q.β⌋₊) (toLetters q.β (creadWord q.β v))
        (cxqudDelayM ⌊q.β⌋₊).initial =
      List.replicate (topPlace q.β v - q.cxqudDepth v) 0 ++
        (toLetters q.β (q.cxqudNegWord v)).reverse := by
  have hβ := q.one_lt
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set t := topPlace q.β v with ht
  have hneg : ∀ i, q.cxqudNegDig v i = digitAt q.β v (i + 1) := fun i => by
    unfold cxqudNegDig
    rw [← q.cquad_reflect hσ v, neg_neg, ← cqDig_eq_digitAt hβ hv0]
    push_cast; ring_nf
  rw [← q.cxqud_emit_form v t fun i hi => by rw [hneg]; exact digitAt_eq_zero hβ (by omega),
    cxqud_delay_out, q.cxqud_word_letters v, ← ht]
  change (0 :: cxqudRevL _ _ t t).dropLast = _
  unfold cxqudRevL
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [h0]; rfl
  · obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h0 : digitAt q.β v (s + 1) = 0 := digitAt_eq_zero hβ (by rw [← hs, ht])
    rw [hs]
    conv_lhs => rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append,
      List.dropLast_concat]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp only [show s + 1 - 1 - 0 = s by omega, hneg, h0, cxqud_digitLetter_zero]
    · refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.1 hj
      simp only [Function.comp, hneg]
      congr 2
      omega

end CQuadData

end GelfondSarnak.PisotNumeration
