import GelfondSarnak.AutomaticOrbits.OrbitNormalForm
import GelfondSarnak.Automata.IntegerConversion

/-!
# Cylinder sequences are automatic (`AutCylinderStatement`)

Paper, proof of Theorem `thm:automatic-prime` (Appendix `integer-automata.tex`): "Fix a
length-`H` output table `f`. Its cylinder sequence is automatic by simultaneous low-first
addition of the fixed integers `0, …, H−1` (store the remaining addends as carries, emit their
next low digit after adding the input digit, divide by `q` and round down, finish the bounded
carries in the output row)."

* `adderStep`: one coordinate of the simultaneous addition: a state of the normal-form machine
  and a carry `< h`.
* `adder_run`: after reading a word of value `v` from `(ι, j)` the coordinate is the state reached
  by a word of the same length with value `(v + j) mod q^{|w|}`, and the carry is
  `⌊(v + j)/q^{|w|}⌋ ≤ j`.
* `autCylinder_holds : AutCylinderStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration

namespace CylAut

variable {q : ℕ} {S : Type}

/-- The carry bound: `⌊(v + j)/Q⌋ ≤ j` for `v < Q`. -/
theorem carry_le (Q v j : ℕ) (hQ : 1 ≤ Q) (hv : v < Q) : (v + j) / Q ≤ j := by
  have : (v + j) / Q < j + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  omega

/-- The digit arithmetic of one addition step. -/
theorem digit_arith (Q q v j d : ℕ) (hQ : 0 < Q) (hq : 0 < q) :
    (v + Q * d + j) % (Q * q) = (v + j) % Q + Q * ((d + (v + j) / Q) % q) ∧
      (v + Q * d + j) / (Q * q) = (d + (v + j) / Q) / q := by
  have hsplit : v + j = (v + j) % Q + Q * ((v + j) / Q) := (Nat.mod_add_div _ _).symm
  have hdc : d + (v + j) / Q = (d + (v + j) / Q) % q + q * ((d + (v + j) / Q) / q) :=
    (Nat.mod_add_div _ _).symm
  have hrlt : (v + j) % Q < Q := Nat.mod_lt _ hQ
  have hmodlt : (d + (v + j) / Q) % q < q := Nat.mod_lt _ hq
  have htotal : v + Q * d + j =
      ((v + j) % Q + Q * ((d + (v + j) / Q) % q)) + Q * q * ((d + (v + j) / Q) / q) := by
    have h1 : v + Q * d + j = (v + j) % Q + Q * (d + (v + j) / Q) := by
      have := hsplit
      nlinarith
    rw [h1]
    nth_rewrite 1 [hdc]
    ring
  have hlow : (v + j) % Q + Q * ((d + (v + j) / Q) % q) < Q * q := by nlinarith
  have hQq : 0 < Q * q := by positivity
  constructor
  · rw [htotal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  · rw [htotal, Nat.add_mul_div_left _ _ hQq, Nat.div_eq_of_lt hlow, zero_add]

theorem lsdWordValue_singleton (d : Fin q) : lsdWordValue [d] = d.val := by
  simp [lsdWordValue]

/-- One coordinate of the simultaneous low-first addition, with carries in `Fin h`. -/
def adderStep (M : Automaton q S) (hq : 2 ≤ q) {h : ℕ} (j : Fin h) (d : Fin q)
    (x : S × Fin h) : S × Fin h :=
  (M.step ⟨(d.val + x.2.val) % q, Nat.mod_lt _ (by omega)⟩ x.1,
    ⟨min ((d.val + x.2.val) / q) (h - 1), by have := j.2; omega⟩)

theorem adderStep_fst (M : Automaton q S) (hq : 2 ≤ q) {h : ℕ} (j : Fin h) (d : Fin q)
    (x : S × Fin h) :
    (adderStep M hq j d x).1 = M.step ⟨(d.val + x.2.val) % q, Nat.mod_lt _ (by omega)⟩ x.1 := rfl

theorem adderStep_snd_val (M : Automaton q S) (hq : 2 ≤ q) {h : ℕ} (j : Fin h) (d : Fin q)
    (x : S × Fin h) :
    ((adderStep M hq j d x).2 : ℕ) = min ((d.val + x.2.val) / q) (h - 1) := rfl

/-- The cylinder automaton: all coordinates `j < h` in parallel. -/
def cylMachine (M : Automaton q S) (hq : 2 ≤ q) (h : ℕ) : Automaton q (Fin h → S × Fin h) where
  initial := fun j => (M.initial, j)
  step d x := fun j => adderStep M hq j d (x j)

theorem cylMachine_run_apply (M : Automaton q S) (hq : 2 ≤ q) (h : ℕ) (w : List (Fin q))
    (x : Fin h → S × Fin h) (j : Fin h) :
    (cylMachine M hq h).run w x j =
      (List.foldl (fun y d => adderStep M hq j d y) (x j) w) := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
      rw [Automaton.run_cons, ih]
      rfl

theorem cylMachine_run_initial (M : Automaton q S) (hq : 2 ≤ q) (h : ℕ) (w : List (Fin q))
    (j : Fin h) :
    (cylMachine M hq h).run w (cylMachine M hq h).initial j =
      (List.foldl (fun y d => adderStep M hq j d y) (M.initial, j) w) :=
  cylMachine_run_apply M hq h w _ j

/-- The invariant of the simultaneous addition. -/
theorem adder_run (M : Automaton q S) (hq : 2 ≤ q) {h : ℕ} (j : Fin h) (w : List (Fin q)) :
    ∃ u : List (Fin q), u.length = w.length ∧
      lsdWordValue u = (lsdWordValue w + j.val) % q ^ w.length ∧
      (List.foldl (fun y d => adderStep M hq j d y) (M.initial, j) w).1 = M.run u M.initial ∧
      ((List.foldl (fun y d => adderStep M hq j d y) (M.initial, j) w).2 : ℕ) =
        (lsdWordValue w + j.val) / q ^ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨[], rfl, by simp only [lsdWordValue, List.map_nil, Nat.ofDigits_nil, List.length_nil,
      pow_zero, Nat.mod_one, zero_add], rfl, by simp [lsdWordValue]⟩
  | append_singleton w d ih =>
    obtain ⟨u, hulen, huval, hstate, hcarry⟩ := ih
    have hQpos : 0 < q ^ w.length := pow_pos (by omega) _
    have hvlt : lsdWordValue w < q ^ w.length := lsdWordValue_lt hq w
    have hcj : (lsdWordValue w + j.val) / q ^ w.length ≤ j.val :=
      carry_le _ _ _ hQpos hvlt
    obtain ⟨hmod, hdiv⟩ := digit_arith (q ^ w.length) q (lsdWordValue w) j.val d.val hQpos
      (by omega)
    have hval : lsdWordValue (w ++ [d]) = lsdWordValue w + q ^ w.length * d.val := by
      rw [lsdWordValue_append, lsdWordValue_singleton]
    have hlen : (w ++ [d]).length = w.length + 1 := by simp
    refine ⟨u ++ [⟨(d.val + (lsdWordValue w + j.val) / q ^ w.length) % q, Nat.mod_lt _ (by omega)⟩],
      by simp [hulen], ?_, ?_, ?_⟩
    · rw [lsdWordValue_append, lsdWordValue_singleton, hulen, huval, hval, hlen, pow_succ, hmod]
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Automaton.run_append,
        Automaton.run_singleton, adderStep_fst, hstate]
      congr 1
      exact Fin.ext (by simp only [hcarry])
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, adderStep_snd_val, hcarry, hval,
        hlen, pow_succ, hdiv, min_eq_left]
      have : (d.val + (lsdWordValue w + j.val) / q ^ w.length) / q ≤
          (lsdWordValue w + j.val) / q ^ w.length := by
        apply carry_le q d.val _ (by omega) d.2 |>.trans_eq'
        ring_nf
      have := j.2
      omega

/-- The output row of the cylinder automaton: finish the carries. -/
def cylOut (M : Automaton q S) (hq : 2 ≤ q) (o : S → ℂ) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ)
    (x : Fin h → S × Fin h) : ℂ :=
  Φ fun j => o (M.run (lsdDigits hq (x j).2.val) (x j).1)

theorem cylMachine_lsdOutput (M : Automaton q S) (hq : 2 ≤ q) (o : S → ℂ)
    (hzero : ∀ s : S, o (M.step ⟨0, by omega⟩ s) = o s) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ)
    (v : ℕ) :
    (cylMachine M hq h).lsdOutput hq (cylOut M hq o Φ) v =
      cfprmCyl (M.lsdOutput hq o) Φ v := by
  have hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial) := by
    intro w
    rw [M.run_append, M.run_singleton]
    exact hzero _
  unfold Automaton.lsdOutput cylOut cfprmCyl
  congr 1
  funext j
  rw [cylMachine_run_initial]
  obtain ⟨u, hulen, huval, hstate, hcarry⟩ := adder_run M hq j (lsdDigits hq v)
  rw [hstate, hcarry, ← M.run_append, M.output_eq_lsdOutput_value hq o hpad]
  congr 1
  have key : ∀ n, lsdWordValue (lsdDigits hq n) = n := lsdDigits_value hq
  rw [lsdWordValue_append, huval, hulen]
  simp only [key]
  exact Nat.mod_add_div _ _

end CylAut

open CylAut

/-- Paper: proof of `thm:automatic-prime` ("Its cylinder sequence is automatic by simultaneous
low-first addition of the fixed integers `0, …, H−1`"): every cylinder sequence of an automatic
sequence is automatic in the same base. -/
theorem autCylinder_holds : AutCylinderStatement := by
  intro p h Φ
  obtain ⟨S, hS, hdec, M, o, -, hzero, hseq⟩ := autNormalForm_holds p
  have hq := p.q_ge_two
  refine ⟨@AutPres.mk p.q hq (Fin h → S × Fin h) inferInstance inferInstance
    (cylMachine M hq h) .lowFirst (cylOut M hq o Φ), rfl, ?_⟩
  funext v
  change (cylMachine M hq h).lsdOutput hq (cylOut M hq o Φ) v = _
  rw [cylMachine_lsdOutput M hq o hzero Φ v, show M.lsdOutput hq o = p.seq from funext hseq]

end GelfondSarnak.AutomaticOrbits
