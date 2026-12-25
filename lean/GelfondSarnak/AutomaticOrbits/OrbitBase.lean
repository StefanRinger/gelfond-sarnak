import GelfondSarnak.AutomaticOrbits.OrbitInterfaces
import GelfondSarnak.AutomaticOrbits.OrbitNormalForm
import GelfondSarnak.Automata.IntegerConversion

/-!
# Grouping of dependent bases (`OrbitClassDecompStatement`)

Paper, proof of Lemma `b:integer-conversion`: "Group all dependent bases as `q_i = u^{d_i}`
via their proportional prime exponent vectors, choose `q = u^{lcm_i d_i}`, and in each machine
simulate a digit of `q` by the corresponding fixed-length block in base `q_i`. Take the
product." Used in the proof of Theorem `thm:automatic-orbit` ("Group dependent bases by Lemma
`b:integer-conversion`, leaving `t'` independent classes").

Formalization: the classes are the classes of the equivalence relation
`q_i^m = q_j^n` (`m, n ≥ 1`); the common base of a class is `q_r^K` for a representative `r` and
`K` the product of the exponents `m_j` with `q_r^{m_j} = q_j^{n_j}` (instead of a common root
`u`, which is not needed). Each member is first put into LSD normal form
(`autNormalForm_holds`).

* `OrbitBase.baseChange`: a base-`q` automaton read in base `Q = q^k` by fixed blocks of `k`
  digits; `baseChange_lsdOutput`: same output for padding-invariant rows.
* `OrbitBase.prodAut`: product of automata in one base.
* `orbitClassDecomp_holds : OrbitClassDecompStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration

namespace OrbitBase

variable {q : ℕ} {S : Type}

/-- The base-`q` automaton read in base `Q` by blocks of `k` digits (meant for `Q = q^k`). -/
def baseChange (M : Automaton q S) (hq : 0 < q) (Q k : ℕ) : Automaton Q S where
  initial := M.initial
  step D s := M.run (fixedLSDWord hq k D.val) s

/-- The base-`q` word of a base-`Q` word, block by block. -/
def blocks (hq : 0 < q) (k : ℕ) {Q : ℕ} (w : List (Fin Q)) : List (Fin q) :=
  w.flatMap fun D => fixedLSDWord hq k D.val

theorem baseChange_run (M : Automaton q S) (hq : 0 < q) (Q k : ℕ) (w : List (Fin Q))
    (s : S) : (baseChange M hq Q k).run w s = M.run (blocks hq k w) s := by
  induction w generalizing s with
  | nil => rfl
  | cons D w ih =>
      show (baseChange M hq Q k).run w ((baseChange M hq Q k).step D s) = _
      rw [ih]
      simp only [blocks, List.flatMap_cons]
      rw [M.run_append]
      rfl

theorem blocks_value (hq : 2 ≤ q) (k : ℕ) {Q : ℕ} (hQ : Q = q ^ k) (w : List (Fin Q)) :
    lsdWordValue (blocks (by omega : 0 < q) k w) = lsdWordValue w := by
  induction w with
  | nil => rfl
  | cons D w ih =>
      have hD : D.val < q ^ k := hQ ▸ D.2
      simp only [blocks, List.flatMap_cons] at ih ⊢
      rw [lsdWordValue_append, fixedLSDWord_length, ih,
        fixedLSDWord_value_of_lt _ _ _ hD]
      unfold lsdWordValue
      rw [List.map_cons, Nat.ofDigits_cons, ← hQ]

theorem ofDigits_eq_zero {b : ℕ} (hb : 1 ≤ b) :
    ∀ L : List ℕ, Nat.ofDigits b L = 0 → ∀ d ∈ L, d = 0 := by
  intro L
  induction L with
  | nil => intro _ d hd; simp at hd
  | cons x L ih =>
      intro h d hd
      rw [Nat.ofDigits_cons] at h
      have hx : x = 0 := by omega
      have hL : Nat.ofDigits b L = 0 := by
        have : b * Nat.ofDigits b L = 0 := by omega
        rcases Nat.mul_eq_zero.mp this with h' | h'
        · omega
        · exact h'
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hx
      · exact ih hL d hd

theorem run_zero_word (M : Automaton q S) (hq : 2 ≤ q) {A : Type*} (o : S → A)
    (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) :
    ∀ (w : List (Fin q)), (∀ d ∈ w, d.val = 0) → ∀ s : S, o (M.run w s) = o s := by
  intro w
  induction w with
  | nil => intro _ s; rfl
  | cons d w ih =>
      intro hw s
      show o (M.run w (M.step d s)) = o s
      rw [ih (fun e he => hw e (List.mem_cons_of_mem _ he))]
      have : d = ⟨0, by omega⟩ := Fin.ext (hw d List.mem_cons_self)
      rw [this, hzero]

theorem baseChange_zero (M : Automaton q S) (hq : 2 ≤ q) {Q k : ℕ} (hQ2 : 2 ≤ Q)
    {A : Type*} (o : S → A) (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) (s : S) :
    o ((baseChange M (by omega) Q k).step ⟨0, by omega⟩ s) = o s := by
  show o (M.run (fixedLSDWord (by omega) k 0) s) = o s
  apply run_zero_word M hq o hzero
  have h0 : Nat.ofDigits q ((fixedLSDWord (q := q) (by omega) k 0).map Fin.val) = 0 := by
    have := fixedLSDWord_value (q := q) (by omega) k 0
    rw [Nat.zero_mod] at this
    exact this
  intro d hd
  exact ofDigits_eq_zero (by omega) _ h0 d.val (List.mem_map_of_mem hd)

/-- Paper: proof of `b:integer-conversion` ("simulate a digit of `q` by the corresponding
fixed-length block in base `q_i`"): for padding-invariant rows the base change keeps the
output. -/
theorem baseChange_lsdOutput (M : Automaton q S) (hq : 2 ≤ q) {Q k : ℕ} (hQ2 : 2 ≤ Q)
    (hQ : Q = q ^ k) {A : Type*} (o : S → A) (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s)
    (n : ℕ) : (baseChange M (by omega) Q k).lsdOutput hQ2 o n = M.lsdOutput hq o n := by
  have hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial) := fun w => by
    rw [M.run_append, M.run_singleton]
    exact hzero _
  show o ((baseChange M _ Q k).run (lsdDigits hQ2 n) M.initial) = _
  rw [baseChange_run, M.output_eq_lsdOutput_value hq o hpad, blocks_value hq k hQ]
  rw [show lsdWordValue (lsdDigits hQ2 n) = n from lsdDigits_value hQ2 n]

/-- The product of automata in one base. -/
def prodAut {ι : Type} {Q : ℕ} (T : ι → Type) (M : ∀ j, Automaton Q (T j)) :
    Automaton Q (∀ j, T j) where
  initial := fun j => (M j).initial
  step D s := fun j => (M j).step D (s j)

theorem prodAut_run {ι : Type} {Q : ℕ} (T : ι → Type) (M : ∀ j, Automaton Q (T j))
    (w : List (Fin Q)) (s : ∀ j, T j) :
    (prodAut T M).run w s = fun j => (M j).run w (s j) := by
  induction w generalizing s with
  | nil => rfl
  | cons D w ih => exact ih _

end OrbitBase

open OrbitBase

/-- `OrbitClassDecompStatement` with the additional information that every class base is a
positive power of the bases of its members. -/
def OrbitClassDecompStrong : Prop :=
  ∀ (t : ℕ) (pres : Fin t → AutPres),
    ∃ (t' : ℕ) (cls : Fin t → Fin t') (Q : Fin t' → ℕ) (hQ : ∀ c, 2 ≤ Q c),
      MulIndependentBases Q ∧ (∀ i, ∃ k : ℕ, 1 ≤ k ∧ Q (cls i) = (pres i).q ^ k) ∧
      ∃ (S : Fin t' → Type) (_ : ∀ c, Fintype (S c)) (_ : ∀ c, DecidableEq (S c))
        (M : ∀ c, Automaton (Q c) (S c)) (o : ∀ c, S c → (Fin t → ℂ)),
        (∀ c s, o c ((M c).step ⟨0, by have := hQ c; omega⟩ s) = o c s) ∧
        ∀ n i, tupleSeq pres n i = (M (cls i)).lsdOutput (hQ (cls i)) (o (cls i)) n i

/-- Paper: proof of Lemma `b:integer-conversion` and of `thm:automatic-orbit` ("Group
dependent bases …, leaving `t'` independent classes"), with the class bases as powers. -/
theorem orbitClassDecompStrong_holds : OrbitClassDecompStrong := by
  intro t pres
  choose S hSf hSd M o hreach hzero heq using fun i => autNormalForm_holds (pres i)
  letI : ∀ i, Fintype (S i) := hSf
  letI : ∀ i, DecidableEq (S i) := hSd
  set q : Fin t → ℕ := fun i => (pres i).q with hqdef
  have hq2 : ∀ i, 2 ≤ q i := fun i => (pres i).q_ge_two
  -- the dependence relation
  let Dep : Fin t → Fin t → Prop := fun i j => ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ q i ^ m = q j ^ n
  have hrefl : ∀ i, Dep i i := fun i => ⟨1, 1, le_rfl, le_rfl, rfl⟩
  have hsymm : ∀ {i j}, Dep i j → Dep j i := fun ⟨m, n, hm, hn, h⟩ => ⟨n, m, hn, hm, h.symm⟩
  have htrans : ∀ {i j k}, Dep i j → Dep j k → Dep i k := by
    rintro i j k ⟨m, n, hm, hn, h⟩ ⟨m', n', hm', hn', h'⟩
    refine ⟨m * m', n * n', Nat.mul_le_mul hm hm', Nat.mul_le_mul hn hn', ?_⟩
    calc q i ^ (m * m') = (q i ^ m) ^ m' := pow_mul _ _ _
      _ = (q j ^ n) ^ m' := by rw [h]
      _ = (q j ^ m') ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (q k ^ n') ^ n := by rw [h']
      _ = q k ^ (n * n') := by rw [← pow_mul, mul_comm]
  let sD : Setoid (Fin t) := ⟨Dep, ⟨hrefl, hsymm, htrans⟩⟩
  let e := Fintype.equivFin (Quotient sD)
  set t' := Fintype.card (Quotient sD)
  let cls : Fin t → Fin t' := fun i => e (Quotient.mk sD i)
  let rep : Fin t' → Fin t := fun c => (e.symm c).out
  have hcls_rep : ∀ c, cls (rep c) = c := by
    intro c
    show e (Quotient.mk sD (e.symm c).out) = c
    rw [Quotient.out_eq, Equiv.apply_symm_apply]
  have hdep_rep : ∀ i, Dep (rep (cls i)) i := by
    intro i
    have h : Quotient.mk sD (rep (cls i)) = Quotient.mk sD i := by
      show Quotient.mk sD (e.symm (e (Quotient.mk sD i))).out = _
      rw [Equiv.symm_apply_apply, Quotient.out_eq]
    exact Quotient.exact h
  choose mm nn hmm hnn hmn using hdep_rep
  set K : Fin t' → ℕ := fun c => ∏ j ∈ Finset.univ.filter (fun j => cls j = c), mm j with hKdef
  have hK : ∀ c, 1 ≤ K c := fun c =>
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => by
      have := hmm j; omega)
  set Q : Fin t' → ℕ := fun c => q (rep c) ^ K c with hQdef
  have hQ2 : ∀ c, 2 ≤ Q c := fun c =>
    (hq2 (rep c)).trans (Nat.le_self_pow (by have := hK c; omega) _)
  set k : Fin t → ℕ := fun i => nn i * (K (cls i) / mm i) with hkdef
  have hQk : ∀ i, Q (cls i) = q i ^ k i := by
    intro i
    have hdvd : mm i ∣ K (cls i) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    obtain ⟨r, hr⟩ := hdvd
    have hmpos : 0 < mm i := hmm i
    have hdiv : K (cls i) / mm i = r := by rw [hr, Nat.mul_div_cancel_left _ hmpos]
    show q (rep (cls i)) ^ K (cls i) = q i ^ (nn i * (K (cls i) / mm i))
    rw [hdiv, hr, pow_mul, hmn i, ← pow_mul]
  have hk1 : ∀ i, 1 ≤ k i := by
    intro i
    have hdvd : mm i ∣ K (cls i) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    obtain ⟨r, hr⟩ := hdvd
    have hmpos : 0 < mm i := hmm i
    have hdiv : K (cls i) / mm i = r := by rw [hr, Nat.mul_div_cancel_left _ hmpos]
    have hr1 : 1 ≤ r := by
      have := hK (cls i)
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [hr, h0, mul_zero] at this; omega
      · exact h0
    show 1 ≤ nn i * (K (cls i) / mm i)
    rw [hdiv]
    exact Nat.mul_le_mul (hnn i) hr1
  -- independence of the class bases
  have hind : MulIndependentBases Q := by
    intro c c' hcc' m n hmn'
    rcases Nat.eq_zero_or_pos m with hm | hm <;> rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨hm, hn⟩
    · exfalso
      rw [hm, pow_zero] at hmn'
      have := hQ2 c'
      rcases pow_eq_one_iff.mp hmn'.symm with h | h <;> omega
    · exfalso
      rw [hn, pow_zero] at hmn'
      have := hQ2 c
      rcases pow_eq_one_iff.mp hmn' with h | h <;> omega
    · exfalso
      apply hcc'
      have hdep : Dep (rep c) (rep c') := by
        refine ⟨K c * m, K c' * n, Nat.mul_le_mul (hK c) hm, Nat.mul_le_mul (hK c') hn, ?_⟩
        rw [pow_mul, pow_mul]
        exact hmn'
      have h : Quotient.mk sD (rep c) = Quotient.mk sD (rep c') := Quotient.sound hdep
      rw [← hcls_rep c, ← hcls_rep c']
      show e (Quotient.mk sD (rep c)) = e (Quotient.mk sD (rep c'))
      rw [h]
  -- the class automata
  let SC : Fin t' → Type := fun c => ∀ j : {j // cls j = c}, S j.1
  let MC : ∀ c, Automaton (Q c) (SC c) := fun c =>
    prodAut (fun j : {j // cls j = c} => S j.1)
      (fun j => baseChange (M j.1) (by have := (pres j.1).q_ge_two; omega) (Q c) (k j.1))
  let oC : ∀ c, SC c → (Fin t → ℂ) := fun c s i =>
    if h : cls i = c then o i (s ⟨i, h⟩) else 0
  refine ⟨t', cls, Q, hQ2, hind, fun i => ⟨k i, hk1 i, hQk i⟩, SC, fun c => inferInstance,
    fun c => inferInstance, MC, oC, ?_, ?_⟩
  · intro c s
    funext i
    simp only [oC]
    split_ifs with h
    · subst h
      exact baseChange_zero (M i) (hq2 i) (hQ2 (cls i)) (o i) (hzero i) (s ⟨i, rfl⟩)
    · rfl
  · intro n i
    show (pres i).seq n = oC (cls i) ((MC (cls i)).run (lsdDigits (hQ2 (cls i)) n)
      (MC (cls i)).initial) i
    simp only [oC, dif_pos rfl]
    rw [prodAut_run]
    show _ = o i ((baseChange (M i) _ (Q (cls i)) (k i)).run (lsdDigits (hQ2 (cls i)) n)
      (M i).initial)
    have h := baseChange_lsdOutput (M i) (hq2 i) (hQ2 (cls i)) (hQk i) (o i) (hzero i) n
    rw [← heq i n]
    exact h.symm

/-- Paper: proof of `thm:automatic-orbit` ("Group dependent bases by Lemma
`b:integer-conversion`, leaving `t'` independent classes"). -/
theorem orbitClassDecomp_holds : OrbitClassDecompStatement := by
  intro t pres
  obtain ⟨t', cls, Q, hQ, hind, -, S, hSf, hSd, M, o, hzero, hrep⟩ :=
    orbitClassDecompStrong_holds t pres
  exact ⟨t', cls, Q, hQ, hind, S, hSf, hSd, M, o, hzero, hrep⟩

end GelfondSarnak.AutomaticOrbits
