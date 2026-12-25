import GelfondSarnak.PisotNumeration.CCubeGreedy
import GelfondSarnak.PisotNumeration.CTorWindowAux

/-!
# Exact transport of coding words by a window translation (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Translation of the base by
`p(β^kΔ)` maps it bijectively onto the changed domain."

For guarded words `P, P'` of the same length and a position `p`, put
`s = (val P' − val P)/β^{p+|P|}` and `t = π(physPoint(−s))` (`ccubeKTr`): a translation with
vanishing stable coordinates. If a coding `κ` of `q` of depth `n` has `P` at `[p, p+|P|)`, then
`κ.lift + physPoint(−s)` with the word `w_{<p} P' w_{≥p+|P|}` is a coding of `q + t`
(`ccubeK_forward`): the remainder is unchanged, the stable coordinates are unchanged, and legality
and the final cap are preserved because guarded words reset the cap. The translation for
`P' ↦ P` is `−t`. Hence (`ccubeK_words_eq`): if all coding words of `q` have `P` at `p` and all
coding words of `q + t` have `P'` at `p`, then `Words(q + t) = repl '' Words(q)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The physical size `s = (val P' − val P)/β^{p+|P|}` of the change `P ↦ P'` at `p`. -/
def ccubeKShift (p : ℕ) (P P' : List ℕ) : ℝ :=
  (hornerR β P' - hornerR β P) / β ^ (p + P.length)

/-- The window translation `t = π(physPoint(−s))`. -/
def ccubeKTr (p : ℕ) (P P' : List ℕ) : CTorV β := ctorProj (physPoint β (-ccubeKShift β p P P'))

theorem ccubeK_physPoint_add (s t : ℝ) : physPoint β s + physPoint β t = physPoint β (s + t) := by
  funext k; simp only [physPoint, Pi.add_apply]; ring

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_shift_symm {p : ℕ} {P P' : List ℕ} (hlen : P'.length = P.length) :
    ccubeKShift β p P' P = -ccubeKShift β p P P' := by
  unfold ccubeKShift; rw [hlen]; ring

theorem ccubeK_tr_symm {p : ℕ} {P P' : List ℕ} (hlen : P'.length = P.length) :
    ccubeKTr (β := β) p P' P = -ccubeKTr p P P' := by
  unfold ccubeKTr
  rw [ccubeK_shift_symm hlen, neg_neg, eq_neg_iff_add_eq_zero, ← ctorProj_add,
    ccubeK_physPoint_add, add_neg_cancel]
  funext k; simp [physPoint, ctorProj]

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_repl_repl {p : ℕ} {P P' w : List ℕ} (hlen : P'.length = P.length)
    (hw : p + P.length ≤ w.length) (h : CCubeHas p P' w) :
    ccubeRepl p P' (ccubeRepl p P w) = w := by
  have hs := ccube_split_has h
  unfold ccubeRepl
  have hp : (w.take p).length = p := List.length_take_of_le (by omega)
  have e1 : (w.take p ++ P ++ w.drop (p + P.length)).take p = w.take p := by
    rw [List.append_assoc, List.take_append_of_le_length (by rw [hp]), List.take_of_length_le
      (by rw [hp])]
  have e2 : (w.take p ++ P ++ w.drop (p + P.length)).drop (p + P'.length) =
      w.drop (p + P.length) := by
    rw [hlen, List.append_assoc, show p + P.length = (w.take p).length + P.length by rw [hp],
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_left]
  rw [e1, e2]
  conv_rhs => rw [hs]
  rw [hlen]

/-- Paper: c:cube (forward map of codings). A coding of `q` with the guarded word `P` at `p`
gives a coding of `q + t` with `P` replaced by the guarded word `P'`. -/
theorem ccubeK_forward (hP : IsPisot β) {q : CTorV β} {n p : ℕ} {P P' : List ℕ}
    (hg : CCubeGuarded β P) (hg' : CCubeGuarded β P') (hlen : P'.length = P.length)
    (hpn : p + P.length ≤ n) (κ : CTorCoding β q n) (hhas : CCubeHas p P κ.word) :
    ∃ κ' : CTorCoding β (q + ccubeKTr p P P') n,
      κ'.word = ccubeRepl p P' κ.word ∧ κ'.lift = κ.lift + physPoint β (-ccubeKShift β p P P') := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set w := κ.word with hwdef
  have hwlen : w.length = n := κ.length_word
  set s := ccubeKShift β p P P' with hsdef
  set A := w.take p
  set B := w.drop (p + P.length)
  have hsplit : w = A ++ P ++ B := ccube_split_has hhas
  have hAlen : A.length = p := List.length_take_of_le (by omega)
  have hBlen : B.length = n - (p + P.length) := by simp [B, hwlen]
  have hleg := κ.legal_word
  rw [← hwdef, hsplit, Legal, legalFrom_append, legalFrom_append] at hleg
  have hcA : capAfter β 1 A ∈ caps β := capAfter_mem_caps (one_mem_caps β) hleg.1.1
  obtain ⟨hPl, hPc⟩ := ccube_guarded_cap hP hg hcA
  obtain ⟨hP'l, hP'c⟩ := ccube_guarded_cap hP hg' hcA
  set w' := A ++ P' ++ B with hw'def
  have hleg' : Legal β w' := by
    rw [Legal, legalFrom_append, legalFrom_append, capAfter_append, hP'c]
    have := hleg.2
    rw [capAfter_append, hPc] at this
    exact ⟨⟨hleg.1.1, hP'l⟩, this⟩
  have hcap' : capAfter β 1 w' = capAfter β 1 w := by
    rw [hsplit, hw'def, capAfter_append, capAfter_append, capAfter_append, capAfter_append, hPc,
      hP'c]
  have hw'len : w'.length = n := by
    simp only [hw'def, List.length_append, hAlen, hlen, hBlen]; omega
  have hval : hornerR β w' = hornerR β w + (hornerR β P' - hornerR β P) * β ^ B.length := by
    rw [hsplit, hw'def, hornerR_append', hornerR_append', hornerR_append', hornerR_append', hlen]
    ring
  have hpow : β ^ n = β ^ B.length * β ^ (p + P.length) := by
    rw [← pow_add, hBlen]; congr 1; omega
  set l' := κ.lift + physPoint β (-s) with hl'
  have hphys : -phys β l' = -phys β κ.lift + s := by
    rw [hl', phys_add, phys_physPoint]; ring
  have hkey : β ^ n * -phys β l' - hornerR β w' = β ^ n * -phys β κ.lift - hornerR β w := by
    have hne : β ^ (p + P.length) ≠ 0 := (pow_pos hβ0 _).ne'
    have h2 : β ^ n * s = (hornerR β P' - hornerR β P) * β ^ B.length := by
      rw [hpow, hsdef, ccubeKShift]; field_simp
    rw [hphys, mul_add, hval, h2]; ring
  have hrem0 := κ.rem_nonneg
  have hremc := κ.rem_le_cap
  rw [← hwdef] at hrem0 hremc
  have hle := hornerR_add_capAfter_le hβ0.le w' 1 hleg'
  rw [hw'len, mul_one] at hle
  have hpn0 : 0 < β ^ n := pow_pos hβ0 n
  have hnn' := hornerR_nonneg hβ0.le w'
  have hcapw : capAfter β 1 w = capAfter β 1 κ.word := rfl
  refine ⟨{
    lift := l'
    proj_lift := by rw [hl', ctorProj_add, κ.proj_lift]; rfl
    phys_nonpos := by
      have h1 : 0 ≤ β ^ n * -phys β l' := by linarith
      have : 0 ≤ -phys β l' := nonneg_of_mul_nonneg_right (a := β ^ n) (by linarith) hpn0
      linarith
    neg_phys_le_one := by
      by_contra hgt
      push Not at hgt
      have : β ^ n < β ^ n * -phys β l' := by nlinarith
      rw [hcap'] at hle
      linarith
    conj_le := fun σ hσ => by
      rw [hl', conjF_add, conjF_physPoint σ hσ, add_zero]
      exact κ.conj_le σ hσ
    word := w'
    length_word := hw'len
    legal_word := hleg'
    rem_nonneg := by rw [hkey]; exact hrem0
    rem_le_cap := by rw [hkey, hcap']; exact hremc }, ?_, rfl⟩
  show w' = ccubeRepl p P' w
  unfold ccubeRepl
  rw [hlen]

/-- The word sets of `q` and `q + t`: if all coding words of `q` have `P` at `p` and all coding
words of `q + t` have `P'` at `p`, then the words of `q + t` are exactly the replacements. -/
theorem ccubeK_words_eq (hP : IsPisot β) {q : CTorV β} {n p : ℕ} {P P' : List ℕ}
    (hg : CCubeGuarded β P) (hg' : CCubeGuarded β P') (hlen : P'.length = P.length)
    (hpn : p + P.length ≤ n) (hall : ∀ w ∈ ccubeWords n q, CCubeHas p P w)
    (hall' : ∀ w ∈ ccubeWords n (q + ccubeKTr p P P'), CCubeHas p P' w) :
    ccubeWords n (q + ccubeKTr p P P') = ccubeRepl p P' '' ccubeWords n q := by
  ext w'
  constructor
  · rintro ⟨κ', rfl⟩
    have hhas := hall' _ ⟨κ', rfl⟩
    obtain ⟨κ, hκw, -⟩ := ccubeK_forward hP hg' hg hlen.symm (by rw [hlen]; exact hpn) κ' hhas
    have hq : q + ccubeKTr p P P' + ccubeKTr p P' P = q := by
      rw [ccubeK_tr_symm hlen]; abel
    obtain ⟨κ₂, -, hκ₂w⟩ := CTorCoding.castPt hq κ
    refine ⟨κ₂.word, ⟨κ₂, rfl⟩, ?_⟩
    rw [hκ₂w, hκw]
    exact ccubeK_repl_repl hlen (by rw [κ'.length_word]; exact hpn) hhas
  · rintro ⟨w, ⟨κ, rfl⟩, rfl⟩
    obtain ⟨κ', hκ'w, -⟩ := ccubeK_forward hP hg hg' hlen hpn κ (hall _ ⟨κ, rfl⟩)
    exact ⟨κ', hκ'w⟩

/-- `ccubeZs` under a window translation inside `[W, 2W)`. -/
theorem ccubeK_zs_tr (hP : IsPisot β) {W : ℕ} {q : CTorV β} {p : ℕ} {P P' : List ℕ}
    (hg : CCubeGuarded β P) (hg' : CCubeGuarded β P') (hlen : P'.length = P.length)
    (hW1 : W ≤ p) (hW2 : p + P.length ≤ 2 * W) (hne : (ccubeWords (2 * W) q).Nonempty)
    (hall : ∀ w ∈ ccubeWords (2 * W) q, CCubeHas p P w)
    (hall' : ∀ w ∈ ccubeWords (2 * W) (q + ccubeKTr p P P'), CCubeHas p P' w) :
    ccubeZs W (q + ccubeKTr p P P') = ccubeZs W q + ((P'.sum : ℕ) : ℤ) - ((P.sum : ℕ) : ℤ) :=
  ccubeZs_repl hlen hW1 hW2 hne hall (ccubeK_words_eq hP hg hg' hlen hW2 hall hall')

end GelfondSarnak.PisotNumeration
