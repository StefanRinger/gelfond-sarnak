import GelfondSarnak.Automata.CarryControlWords
import GelfondSarnak.Automata.ImageControlWords
import GelfondSarnak.Automata.LSDWordEnumeration
import Mathlib.FieldTheory.Finite.Basic

/-!
# Identity loops with an assigned residue (two slopes)

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Control words with assigned
residue": "for `i = 0, 1` the word `R_i = (i z)^{|G|}` is an identity loop at `V`. These two words
have a common length `r_0` and distinct numeric values whose positive difference is
`D_* = ∑_{j<|G|} q^{j(1+|z|)}`. […] To a control word ending at `V` append `(c-1)o` such loops […]
Thus we can prescribe any residue of the value `u` modulo `c` without changing the exit, the
action or the resulting length."

Here the spacing `o` is the totient `φ(c)` (Euler instead of the multiplicative order), and the
appended list consists of `c` super-blocks `R_i R_0^{φ(c)-1}`, of which the first `s` use `R_1`.

* `IsIdentityLoop`: a word returning to the distinguished image with trivial transition;
* `residueBlock`, `residueGap`: the loops `R_i` and the difference `D_*`;
* `residueWord`: the appended loops, `exists_residueWord`: every residue modulo `c` occurs;
* `groupTransition_identityLoop`: an identity loop after a word ending at the distinguished image
  changes neither the transition nor the exit.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The value of a concatenation of words of one common length `λ` with `q^λ ≡ 1` modulo `c` is
the sum of their values modulo `c`. -/
theorem lsdWordValue_flatten_zmod {q c lam : ℕ} (ws : List (List (Fin q)))
    (hlen : ∀ w ∈ ws, w.length = lam) (hq : ((q : ZMod c)) ^ lam = 1) :
    ((lsdWordValue ws.flatten : ℕ) : ZMod c) =
      (ws.map (fun w => ((lsdWordValue w : ℕ) : ZMod c))).sum := by
  induction ws with
  | nil => simp [lsdWordValue]
  | cons w ws ih =>
    rw [List.flatten_cons, lsdWordValue_append, List.map_cons, List.sum_cons]
    push_cast
    rw [hlen w (by simp), hq, one_mul, ih (fun x hx => hlen x (by simp [hx]))]

/-- The value of a word repeated `n` times. -/
theorem lsdWordValue_flatten_replicate {q : ℕ} (u : List (Fin q)) (n : ℕ) :
    lsdWordValue (List.replicate n u).flatten =
      lsdWordValue u * ∑ j ∈ Finset.range n, q ^ (j * u.length) := by
  induction n with
  | zero => simp [lsdWordValue]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, lsdWordValue_append, ih, Finset.sum_range_succ']
    have hpow : ∀ j : ℕ, q ^ ((j + 1) * u.length) = q ^ u.length * q ^ (j * u.length) := by
      intro j
      rw [← pow_add]
      congr 1
      ring
    simp only [hpow, ← Finset.mul_sum, zero_mul, pow_zero]
    ring

/-- The length of a word repeated `n` times. -/
theorem length_flatten_replicate {q : ℕ} (u : List (Fin q)) (n : ℕ) :
    (List.replicate n u).flatten.length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)

/-- A word returning to the distinguished image with trivial transition. -/
def IsIdentityLoop (w : List (Fin q)) : Prop :=
  F.act F.baseImage w = F.baseImage ∧ F.groupTransition F.baseImage w = 1

theorem isIdentityLoop_nil : F.IsIdentityLoop [] :=
  ⟨F.act_nil _, F.groupTransition_nil _⟩

theorem isIdentityLoop_append {u v : List (Fin q)} (hu : F.IsIdentityLoop u)
    (hv : F.IsIdentityLoop v) : F.IsIdentityLoop (u ++ v) :=
  ⟨by rw [F.act_append, hu.1, hv.1],
    by rw [F.groupTransition_append, hu.1, hv.2, hu.2, one_mul]⟩

theorem isIdentityLoop_flatten (ws : List (List (Fin q)))
    (h : ∀ w ∈ ws, F.IsIdentityLoop w) : F.IsIdentityLoop ws.flatten := by
  induction ws with
  | nil => exact F.isIdentityLoop_nil
  | cons w ws ih =>
    rw [List.flatten_cons]
    exact F.isIdentityLoop_append (h w (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- Paper: b:two-slopes. An identity loop after a word ending at the distinguished image
changes neither the transition nor the exit. -/
theorem groupTransition_identityLoop (U : Image (M := M)) (x w y : List (Fin q))
    (hx : F.act U x = F.baseImage) (hw : F.IsIdentityLoop w) :
    F.groupTransition U (x ++ (w ++ y)) = F.groupTransition U (x ++ y) := by
  rw [← List.append_assoc, F.groupTransition_append U (x ++ w) y, F.groupTransition_append U x w,
    F.act_append, hx, hw.1, hw.2, one_mul, F.groupTransition_append U x y, hx]

theorem act_identityLoop (U : Image (M := M)) (x w y : List (Fin q))
    (hx : F.act U x = F.baseImage) (hw : F.IsIdentityLoop w) :
    F.act U (x ++ (w ++ y)) = F.act U (x ++ y) := by
  rw [← List.append_assoc, F.act_append U (x ++ w) y, F.act_append U x w, hx, hw.1,
    F.act_append U x y, hx]

/-- Paper: b:two-slopes. Appending an identity loop to a control word whose exit is the
distinguished image, below a common padding, changes neither transition nor exit. -/
theorem residue_control_congr (U : Image (M := M)) (low head res padding : List (Fin q))
    (hhead : ∀ V : Image (M := M), F.act V head = F.baseImage) (hres : F.IsIdentityLoop res) :
    F.groupTransition U (low ++ ((head ++ res) ++ padding)) =
        F.groupTransition U (low ++ (head ++ padding)) ∧
      F.act U (low ++ ((head ++ res) ++ padding)) = F.act U (low ++ (head ++ padding)) := by
  have hx : F.act U (low ++ head) = F.baseImage := by rw [F.act_append, hhead]
  have e1 : low ++ ((head ++ res) ++ padding) = (low ++ head) ++ (res ++ padding) := by
    simp only [List.append_assoc]
  have e2 : low ++ (head ++ padding) = (low ++ head) ++ padding := by
    simp only [List.append_assoc]
  rw [e1, e2]
  exact ⟨F.groupTransition_identityLoop U _ res padding hx hres,
    F.act_identityLoop U _ res padding hx hres⟩

/-- One residue unit `i z`. -/
def residueUnit (i : Fin q) : List (Fin q) := i :: F.word

theorem act_residueUnit (U : Image (M := M)) (i : Fin q) :
    F.act U (F.residueUnit i) = F.baseImage := by
  rw [residueUnit, ← List.singleton_append, F.act_append, F.act_reset]

theorem flatten_replicate_loop (u : List (Fin q)) (hu : F.act F.baseImage u = F.baseImage)
    (n : ℕ) :
    F.act F.baseImage (List.replicate n u).flatten = F.baseImage ∧
      F.groupTransition F.baseImage (List.replicate n u).flatten =
        (F.groupTransition F.baseImage u) ^ n := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    constructor
    · rw [F.act_append, hu, ih.1]
    · rw [F.groupTransition_append, hu, ih.2, pow_succ]

/-- The identity loop `R_i = (i z)^{|G|}` of the paper. -/
def residueBlock (i : Fin q) : List (Fin q) :=
  (List.replicate (Nat.card F.transitionGroup) (F.residueUnit i)).flatten

theorem isIdentityLoop_residueBlock (i : Fin q) : F.IsIdentityLoop (F.residueBlock i) := by
  have h := F.flatten_replicate_loop (F.residueUnit i) (F.act_residueUnit _ i)
    (Nat.card F.transitionGroup)
  exact ⟨h.1, by rw [residueBlock, h.2, pow_card_eq_one']⟩

theorem residueBlock_length (i : Fin q) :
    (F.residueBlock i).length = Nat.card F.transitionGroup * (F.word.length + 1) := by
  rw [residueBlock, length_flatten_replicate]
  simp [residueUnit]

/-- The difference `D_*` of the values of the two identity loops. -/
def residueGap : ℕ :=
  ∑ j ∈ Finset.range (Nat.card F.transitionGroup), q ^ (j * (F.word.length + 1))

theorem residueBlock_value (i : Fin q) :
    lsdWordValue (F.residueBlock i) = i.val * F.residueGap + q * lsdWordValue F.word * F.residueGap := by
  rw [residueBlock, lsdWordValue_flatten_replicate, residueGap]
  simp only [residueUnit, lsdWordValue_cons, List.length_cons]
  ring

/-- Paper: b:two-slopes. The gap `D_*` is positive. -/
theorem residueGap_pos : 0 < F.residueGap := by
  have hcard : 0 < Nat.card F.transitionGroup := Nat.card_pos
  rw [residueGap]
  apply Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.mpr hcard⟩
  apply pow_pos
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0
    exact Fin.elim0 (F.word.head F.word_nonempty)
  · exact h0

/-- A super-block `R_i R_0^{φ(c)-1}`. -/
def superBlock (hq : 2 ≤ q) (c : ℕ) (i : Fin q) : List (Fin q) :=
  F.residueBlock i ++ (List.replicate (Nat.totient c - 1) (F.residueBlock ⟨0, by omega⟩)).flatten

theorem superBlock_length (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) (i : Fin q) :
    (F.superBlock hq c i).length =
      Nat.totient c * (Nat.card F.transitionGroup * (F.word.length + 1)) := by
  have htot : 1 ≤ Nat.totient c := Nat.totient_pos.mpr (by omega)
  rw [superBlock, List.length_append, length_flatten_replicate, F.residueBlock_length,
    F.residueBlock_length]
  have : Nat.totient c = (Nat.totient c - 1) + 1 := by omega
  conv_rhs => rw [this]
  ring

theorem isIdentityLoop_superBlock (hq : 2 ≤ q) (c : ℕ) (i : Fin q) :
    F.IsIdentityLoop (F.superBlock hq c i) :=
  F.isIdentityLoop_append (F.isIdentityLoop_residueBlock i)
    (F.isIdentityLoop_flatten _ (fun w hw => by
      rw [(List.mem_replicate.mp hw).2]
      exact F.isIdentityLoop_residueBlock _))

theorem superBlock_value_one (hq : 2 ≤ q) (c : ℕ) :
    lsdWordValue (F.superBlock hq c ⟨1, by omega⟩) =
      lsdWordValue (F.superBlock hq c ⟨0, by omega⟩) + F.residueGap := by
  simp only [superBlock, lsdWordValue_append, F.residueBlock_length, F.residueBlock_value]
  ring

/-- The appended identity loops: `s` super-blocks with `R_1`, then `c - s` with `R_0` only. -/
def residueWord (hq : 2 ≤ q) (c s : ℕ) : List (Fin q) :=
  (List.replicate s (F.superBlock hq c ⟨1, by omega⟩) ++
    List.replicate (c - s) (F.superBlock hq c ⟨0, by omega⟩)).flatten

theorem isIdentityLoop_residueWord (hq : 2 ≤ q) (c s : ℕ) :
    F.IsIdentityLoop (F.residueWord hq c s) := by
  apply F.isIdentityLoop_flatten
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · rw [(List.mem_replicate.mp h).2]
    exact F.isIdentityLoop_superBlock hq c _
  · rw [(List.mem_replicate.mp h).2]
    exact F.isIdentityLoop_superBlock hq c _

/-- The common length `c φ(c) r_0` of all appended loop words. -/
def residueLength (c : ℕ) : ℕ :=
  c * (Nat.totient c * (Nat.card F.transitionGroup * (F.word.length + 1)))

theorem residueWord_length (hq : 2 ≤ q) {c s : ℕ} (hc : 1 ≤ c) (hs : s ≤ c) :
    (F.residueWord hq c s).length = F.residueLength c := by
  rw [residueWord, List.length_flatten, List.map_append, List.map_replicate, List.map_replicate,
    List.sum_append, List.sum_replicate, List.sum_replicate, F.superBlock_length hq hc,
    F.superBlock_length hq hc, residueLength, smul_eq_mul, smul_eq_mul, ← add_mul]
  congr 1
  omega

/-- Paper: b:two-slopes. Modulo `c` the appended loops have value `s D_*`. -/
theorem residueWord_zmod (hq : 2 ≤ q) {c s : ℕ} (hc : 1 ≤ c) (hcq : Nat.Coprime q c)
    (hs : s ≤ c) :
    ((lsdWordValue (F.residueWord hq c s) : ℕ) : ZMod c) = (s : ZMod c) * (F.residueGap : ZMod c) := by
  have hpow : ((q : ZMod c)) ^ (Nat.totient c * (Nat.card F.transitionGroup * (F.word.length + 1))) = 1 := by
    have h := Nat.ModEq.pow_totient hcq
    have h' : ((q ^ Nat.totient c : ℕ) : ZMod c) = ((1 : ℕ) : ZMod c) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at h'
    rw [pow_mul, h', one_pow]
  rw [residueWord, lsdWordValue_flatten_zmod _ (fun w hw => ?_) hpow]
  · rw [List.map_append, List.map_replicate, List.map_replicate, List.sum_append, List.sum_replicate,
      List.sum_replicate, F.superBlock_value_one hq c, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [Nat.cast_sub hs, ZMod.natCast_self]
    ring
  · rcases List.mem_append.mp hw with h | h
    · rw [(List.mem_replicate.mp h).2, F.superBlock_length hq hc]
    · rw [(List.mem_replicate.mp h).2, F.superBlock_length hq hc]

/-- Paper: b:two-slopes. After any head, appended identity loops of the common length
`residueLength c` realise every residue modulo `c` (here `D_*` is prime to `c`). -/
theorem exists_residueWord (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) (hcq : Nat.Coprime q c)
    (hgap : Nat.Coprime F.residueGap c) (head : List (Fin q)) (k : ℕ) :
    ∃ s, s < c ∧ lsdWordValue (head ++ F.residueWord hq c s) % c = k % c := by
  haveI : NeZero c := ⟨by omega⟩
  have hunit : Nat.Coprime (q ^ head.length * F.residueGap) c :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.pow_left _ hcq, hgap⟩
  let t : ZMod c := ((k : ZMod c) - (lsdWordValue head : ZMod c)) *
    ((q ^ head.length * F.residueGap : ℕ) : ZMod c)⁻¹
  refine ⟨t.val, ZMod.val_lt t, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', lsdWordValue_append]
  push_cast
  rw [F.residueWord_zmod hq hc hcq (ZMod.val_lt t).le, ZMod.natCast_zmod_val]
  have h1 := ZMod.coe_mul_inv_eq_one _ hunit
  push_cast at h1
  simp only [t]
  push_cast
  linear_combination ((k : ZMod c) - (lsdWordValue head : ZMod c)) * h1

end ResetFrame

end

end GelfondSarnak.Automata
