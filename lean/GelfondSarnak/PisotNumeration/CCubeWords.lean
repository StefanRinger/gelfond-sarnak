import GelfondSarnak.PisotNumeration.CCubeSquare
import GelfondSarnak.PisotNumeration.CTorCoding

/-!
# Coding words, the canonical digit sum and window replacements (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Discard the null sets of ambiguous
codings … Every external digit increment is then the same at all its vertices and cancels."

On the finite level the codings of a point need not be unique. We use the set of coding words
`ccubeWords n q` (depth `n`) and the *canonical* digit sum
`ccubeZs W q = ∑_{W ≤ i < 2W} d_i(q)`, where `d_i(q)` is the common digit at the place `i` of all
coding words of `q` (zero if they disagree). Then:

* `{q | w ∈ ccubeWords n q}` is measurable (a countable union of compact images), hence so are
  all predicates "every coding word of `q` has property `P`" and the function `ccubeZs`;
* `ccubeZs` agrees with any selection `Z` wherever the coding words agree on `[W, 2W)`;
* if the coding words of `q'` are obtained from those of `q` by replacing a window
  `P ↦ P'` inside `[W, 2W)`, then `ccubeZs q' = ccubeZs q + ΣP' − ΣP` (`ccubeZs_repl`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The set of coding words of depth `n` of `q`. -/
def ccubeWords (n : ℕ) (q : CTorV β) : Set (List ℕ) := {w | ∃ κ : CTorCoding β q n, κ.word = w}

/-- The digit of a word at the place `i` (zero outside the word). -/
def ccubeAt (w : List ℕ) (i : ℕ) : ℕ := w.getD i 0

open Classical in
/-- The common digit at the place `i` of a nonempty set of words (zero if they disagree). -/
def ccubeDig (S : Set (List ℕ)) (i : ℕ) : ℕ :=
  if h : ∃ e, (∃ w ∈ S, ccubeAt w i = e) ∧ ∀ w ∈ S, ccubeAt w i = e then h.choose else 0

/-- The canonical digit sum `∑_{W ≤ i < 2W} d_i(q)` (the places `[K, K+W)` at the top level
`K + 2W`). -/
def ccubeZs (W : ℕ) (q : CTorV β) : ℤ :=
  ∑ i ∈ Finset.Ico W (2 * W), (ccubeDig (ccubeWords (2 * W) q) i : ℤ)

/-- The window replacement `w ↦ w_{<p} ++ P' ++ w_{≥ p + |P'|}`. -/
def ccubeRepl (p : ℕ) (P' : List ℕ) (w : List ℕ) : List ℕ :=
  w.take p ++ P' ++ w.drop (p + P'.length)

/-- `w` has the word `P` at the places `[p, p + |P|)`. -/
def CCubeHas (p : ℕ) (P : List ℕ) (w : List ℕ) : Prop := (w.drop p).take P.length = P

/-! ### The common digit -/

theorem ccubeDig_eq {S : Set (List ℕ)} {i e : ℕ} (hS : S.Nonempty)
    (h : ∀ w ∈ S, ccubeAt w i = e) : ccubeDig S i = e := by
  classical
  obtain ⟨w₀, hw₀⟩ := hS
  have hex : ∃ e, (∃ w ∈ S, ccubeAt w i = e) ∧ ∀ w ∈ S, ccubeAt w i = e :=
    ⟨e, ⟨w₀, hw₀, h w₀ hw₀⟩, h⟩
  unfold ccubeDig
  rw [dite_eq_left hex]
  obtain ⟨⟨w, hw, hwe⟩, _⟩ := hex.choose_spec
  rw [← hwe, h w hw]

theorem ccubeAt_repl {p : ℕ} {P' w : List ℕ} (hw : p + P'.length ≤ w.length) (i : ℕ) :
    ccubeAt (ccubeRepl p P' w) i =
      if i < p then ccubeAt w i else if i < p + P'.length then ccubeAt P' (i - p)
      else ccubeAt w i := by
  unfold ccubeAt ccubeRepl
  simp only [List.getD_eq_getElem?_getD]
  have hp : (w.take p).length = p := List.length_take_of_le (by omega)
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getElem?_append_left (by rw [hp]; exact h1),
      List.getElem?_take_of_lt h1]
  · rw [List.append_assoc, List.getElem?_append_right (by rw [hp]; omega), hp,
      List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by simp [hp]; omega)]
    simp only [List.length_append, hp, List.getElem?_drop]
    congr 2
    omega

theorem ccubeAt_of_has {p : ℕ} {P w : List ℕ} (h : CCubeHas p P w) {i : ℕ} (hi1 : p ≤ i)
    (hi2 : i < p + P.length) : ccubeAt w i = ccubeAt P (i - p) := by
  unfold CCubeHas at h
  unfold ccubeAt
  simp only [List.getD_eq_getElem?_getD]
  rw [← h, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  congr 2
  omega

theorem ccube_length_repl {p : ℕ} {P' w : List ℕ} (hw : p + P'.length ≤ w.length) :
    (ccubeRepl p P' w).length = w.length := by
  unfold ccubeRepl
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem ccube_has_repl {p : ℕ} {P' w : List ℕ} (hw : p + P'.length ≤ w.length) :
    CCubeHas p P' (ccubeRepl p P' w) := by
  unfold CCubeHas ccubeRepl
  have hp : (w.take p).length = p := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.drop_append_of_le_length (by rw [hp]), List.drop_of_length_le
    (by rw [hp]), List.nil_append, List.take_append_of_le_length le_rfl, List.take_length]

theorem ccube_has_iff {q : ℕ} {Q w : List ℕ} (hq : q + Q.length ≤ w.length) :
    CCubeHas q Q w ↔ ∀ j < Q.length, ccubeAt w (q + j) = ccubeAt Q j := by
  unfold CCubeHas ccubeAt
  simp only [List.getD_eq_getElem?_getD]
  constructor
  · intro h j hj
    conv_rhs => rw [← h]
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
  · intro h
    refine List.ext_getElem? fun j => ?_
    by_cases hj : j < Q.length
    · have := h j hj
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj] at this ⊢
      simp only [Option.getD_some] at this
      rw [this]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Places outside the window are unchanged by a replacement. -/
theorem ccube_has_repl_other {p q : ℕ} {P' Q w : List ℕ} (hw : p + P'.length ≤ w.length)
    (hdisj : q + Q.length ≤ p ∨ p + P'.length ≤ q) (hq : q + Q.length ≤ w.length) :
    CCubeHas q Q (ccubeRepl p P' w) ↔ CCubeHas q Q w := by
  have hlen := ccube_length_repl hw
  have key : ∀ j < Q.length, ccubeAt (ccubeRepl p P' w) (q + j) = ccubeAt w (q + j) := by
    intro j hj
    rw [ccubeAt_repl hw]
    rcases hdisj with h | h
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [ccube_has_iff (by rw [hlen]; exact hq), ccube_has_iff hq]
  exact forall₂_congr fun j hj => by rw [key j hj]

/-! ### The canonical digit sum -/

theorem ccube_sum_eq_range (l : List ℕ) :
    ((l.sum : ℕ) : ℤ) = ∑ i ∈ Finset.range l.length, (ccubeAt l i : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', Nat.cast_add, ih]
    simp [ccubeAt, add_comm]

theorem ccube_sum_drop {W : ℕ} {l : List ℕ} (hl : l.length = 2 * W) :
    (((l.drop W).sum : ℕ) : ℤ) = ∑ i ∈ Finset.Ico W (2 * W), (ccubeAt l i : ℤ) := by
  rw [ccube_sum_eq_range, List.length_drop, hl, Finset.sum_Ico_eq_sum_range,
    show 2 * W - W = W by omega]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ccubeAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The selection `Z` agrees with the canonical digit sum where the coding words agree on
`[W, 2W)`. -/
theorem ccubeZs_eq_of_agree {W : ℕ} {q : CTorV β} (κ : CTorCoding β q (2 * W))
    (h : ∀ w ∈ ccubeWords (2 * W) q, w.drop W = κ.word.drop W) :
    ccubeZs W q = (((κ.word.drop W).sum : ℕ) : ℤ) := by
  rw [ccube_sum_drop κ.length_word]
  unfold ccubeZs
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  congr 1
  refine ccubeDig_eq ⟨κ.word, κ, rfl⟩ fun w hw => ?_
  have := h w hw
  unfold ccubeAt
  have e1 : w.getD i 0 = (w.drop W).getD (i - W) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega
  have e2 : κ.word.getD i 0 = (κ.word.drop W).getD (i - W) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega
  rw [e1, e2, this]

/-- Paper: c:cube (the digit increment of one change). If every coding word of `q` has `P`
at `[p, p + |P|) ⊆ [W, 2W)` and the coding words of `q'` are exactly the replacements
`P ↦ P'`, then `ccubeZs q' = ccubeZs q + ΣP' − ΣP`. -/
theorem ccubeZs_repl {W : ℕ} {q q' : CTorV β} {p : ℕ} {P P' : List ℕ}
    (hlen : P'.length = P.length) (hW1 : W ≤ p) (hW2 : p + P.length ≤ 2 * W)
    (hne : (ccubeWords (2 * W) q).Nonempty)
    (hP : ∀ w ∈ ccubeWords (2 * W) q, CCubeHas p P w)
    (hq' : ccubeWords (2 * W) q' = ccubeRepl p P' '' ccubeWords (2 * W) q) :
    ccubeZs W q' = ccubeZs W q + ((P'.sum : ℕ) : ℤ) - ((P.sum : ℕ) : ℤ) := by
  classical
  have hwl : ∀ w ∈ ccubeWords (2 * W) q, w.length = 2 * W := by
    rintro w ⟨κ, rfl⟩; exact κ.length_word
  have hne' : (ccubeWords (2 * W) q').Nonempty := by
    obtain ⟨w, hw⟩ := hne
    refine ⟨ccubeRepl p P' w, ?_⟩
    rw [hq']; exact ⟨w, hw, rfl⟩
  have hin : ∀ i ∈ Finset.Ico p (p + P.length),
      ccubeDig (ccubeWords (2 * W) q) i = ccubeAt P (i - p) ∧
        ccubeDig (ccubeWords (2 * W) q') i = ccubeAt P' (i - p) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    refine ⟨ccubeDig_eq hne fun w hw => ccubeAt_of_has (hP w hw) hi.1 hi.2,
      ccubeDig_eq hne' fun w' hw' => ?_⟩
    rw [hq'] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    rw [ccubeAt_repl (by rw [hwl w hw, hlen]; omega), ite_eq_right (by omega),
      ite_eq_left (by rw [hlen]; omega)]
  have hout : ∀ i, i ∉ Finset.Ico p (p + P.length) →
      ccubeDig (ccubeWords (2 * W) q') i = ccubeDig (ccubeWords (2 * W) q) i := by
    intro i hi
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
    unfold ccubeDig
    have hiff : ∀ e, ((∃ w ∈ ccubeWords (2 * W) q', ccubeAt w i = e) ∧
        ∀ w ∈ ccubeWords (2 * W) q', ccubeAt w i = e) ↔
        ((∃ w ∈ ccubeWords (2 * W) q, ccubeAt w i = e) ∧
          ∀ w ∈ ccubeWords (2 * W) q, ccubeAt w i = e) := by
      intro e
      have hc : ∀ w ∈ ccubeWords (2 * W) q, ccubeAt (ccubeRepl p P' w) i = ccubeAt w i := by
        intro w hw
        rw [ccubeAt_repl (by rw [hwl w hw, hlen]; omega)]
        rcases hi with h | h
        · rw [ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right (by rw [hlen]; omega)]
      rw [hq']
      constructor
      · rintro ⟨⟨_, ⟨w, hw, rfl⟩, he⟩, hall⟩
        exact ⟨⟨w, hw, by rw [← hc w hw]; exact he⟩, fun w hw => by
          rw [← hc w hw]; exact hall _ ⟨w, hw, rfl⟩⟩
      · rintro ⟨⟨w, hw, he⟩, hall⟩
        exact ⟨⟨_, ⟨w, hw, rfl⟩, by rw [hc w hw]; exact he⟩, by
          rintro _ ⟨w, hw, rfl⟩; rw [hc w hw]; exact hall w hw⟩
    have hex : (∃ e, (∃ w ∈ ccubeWords (2 * W) q', ccubeAt w i = e) ∧
        ∀ w ∈ ccubeWords (2 * W) q', ccubeAt w i = e) ↔
        (∃ e, (∃ w ∈ ccubeWords (2 * W) q, ccubeAt w i = e) ∧
          ∀ w ∈ ccubeWords (2 * W) q, ccubeAt w i = e) := exists_congr hiff
    by_cases h : ∃ e, (∃ w ∈ ccubeWords (2 * W) q, ccubeAt w i = e) ∧
        ∀ w ∈ ccubeWords (2 * W) q, ccubeAt w i = e
    · rw [dite_eq_left h, dite_eq_left (hex.2 h)]
      have h1 := (hex.2 h).choose_spec
      have h2 := h.choose_spec
      obtain ⟨⟨w, hw, hwe⟩, _⟩ := (hiff _).1 h1
      rw [← hwe, h2.2 w hw]
    · rw [dite_eq_right h, dite_eq_right (fun h' => h (hex.1 h'))]
  have hsub : Finset.Ico p (p + P.length) ⊆ Finset.Ico W (2 * W) := by
    intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
  unfold ccubeZs
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun i =>
    ((ccubeDig (ccubeWords (2 * W) q) i : ℕ) : ℤ))]
  have h1 : ∑ i ∈ Finset.Ico W (2 * W) \ Finset.Ico p (p + P.length),
      ((ccubeDig (ccubeWords (2 * W) q') i : ℕ) : ℤ) =
      ∑ i ∈ Finset.Ico W (2 * W) \ Finset.Ico p (p + P.length),
      ((ccubeDig (ccubeWords (2 * W) q) i : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun i hi => by rw [hout i (Finset.mem_sdiff.1 hi).2]
  have h2 : ∑ i ∈ Finset.Ico p (p + P.length), ((ccubeDig (ccubeWords (2 * W) q') i : ℕ) : ℤ) =
      ((P'.sum : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(hin i hi).2], ccube_sum_eq_range, hlen,
      Finset.sum_Ico_eq_sum_range]
    simp
  have h3 : ∑ i ∈ Finset.Ico p (p + P.length), ((ccubeDig (ccubeWords (2 * W) q) i : ℕ) : ℤ) =
      ((P.sum : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(hin i hi).1], ccube_sum_eq_range,
      Finset.sum_Ico_eq_sum_range]
    simp
  rw [h1, h2, h3]
  ring

end GelfondSarnak.PisotNumeration
