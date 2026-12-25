import GelfondSarnak.Morphic.Words
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Nonerasing presentations (`d:erasure`)

Paper, Section `sec:morphic`, Lemma `d:erasure` ("Nonerasing presentation with output
slots"). This file proves:

* the first sentence of `d:erasure`: every morphic word `π₀(σ₀^∞(a_*))` with possibly
  erasing maps has a presentation `π(σ^∞(a_*))` with nonerasing `σ` and `π`
  (`MorphicPresentation.exists_nonerasing`);
* powers of a presentation present the same word (`MorphicPresentation.pow`);
* after a power, the occurrence relation is transitively closed: a letter occurring in some
  positive iterate of `a` already occurs in `σ(a)`
  (`MorphicPresentation.exists_nonerasing_closed`). In particular every recurrent strongly
  connected component has a strictly positive diagonal incidence block and every other
  component is a transient singleton (`MorphicPresentation.recurrent_block_pos`,
  `MorphicPresentation.reaches_self_of_mutual`).

The two further normalizations of `d:erasure` (idempotent first active-child maps and
eigenvalue ratios) are in `MorphicSystems/ErasureFull.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter

/-! ### Eventual periodicity of orbits in finite sets -/

/-- An orbit of a self-map of a finite set is eventually periodic. -/
theorem exists_iterate_periodic {α : Type*} [Finite α] (f : α → α) (x : α) :
    ∃ b e : ℕ, 1 ≤ e ∧ ∀ j n : ℕ, f^[b + n + e * j] x = f^[b + n] x := by
  obtain ⟨i, i', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  -- normalize to `i < i'`
  obtain ⟨b, b', hlt, hbb⟩ : ∃ b b' : ℕ, b < b' ∧ f^[b] x = f^[b'] x := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, i', h, heq⟩
    · exact ⟨i', i, h, heq.symm⟩
  refine ⟨b, b' - b, by omega, fun j => ?_⟩
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    have h1 : b + n + (b' - b) * (j + 1) = n + (b' - b) * j + b' := by
      rw [Nat.mul_succ]; omega
    have h2 : f^[b + n + (b' - b) * (j + 1)] x = f^[n + (b' - b) * j] (f^[b'] x) := by
      rw [h1, Function.iterate_add_apply]
    rw [h2, ← hbb, ← Function.iterate_add_apply]
    have h3 : n + (b' - b) * j + b = b + n + (b' - b) * j := by omega
    rw [h3, ih n]

/-- Some positive multiple of the iteration index stabilizes an orbit in a finite set. -/
theorem exists_iterate_mul_stable {α : Type*} [Finite α] (f : α → α) (x : α) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 1 ≤ m → f^[m * k] x = f^[k] x := by
  obtain ⟨b, e, he, hper⟩ := exists_iterate_periodic f x
  refine ⟨e * (b + 1), Nat.one_le_iff_ne_zero.mpr (by positivity), fun m hm => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : (m' + 1) * (e * (b + 1)) = b + (e * (b + 1) - b) + e * (m' * (b + 1)) := by
    have : b ≤ e * (b + 1) := by nlinarith
    rw [Nat.add_sub_cancel' this]; ring
  have h2 : e * (b + 1) = b + (e * (b + 1) - b) := by
    have : b ≤ e * (b + 1) := by nlinarith
    omega
  rw [h1, hper, ← h2]

/-! ### Iterates of a substitution on single letters -/

theorem iterate_substWord_eq_flatMap {A : Type*} (σ : A → List A) (k : ℕ) (l : List A) :
    (substWord σ)^[k] l = l.flatMap fun c => (substWord σ)^[k] [c] := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  | cons c l ih =>
    rw [show c :: l = [c] ++ l from rfl, iterate_substWord_append, ih, List.flatMap_append]
    simp

theorem substWord_eq_flatMap {A : Type*} (σ : A → List A) (l : List A) :
    substWord σ l = l.flatMap σ := rfl

theorem iterate_substWord_add_single {A : Type*} (σ : A → List A) (n m : ℕ) (a : A) :
    (substWord σ)^[n + m] [a] =
      ((substWord σ)^[m] [a]).flatMap fun c => (substWord σ)^[n] [c] := by
  rw [Function.iterate_add_apply, iterate_substWord_eq_flatMap]

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-- The iterate `σ^k(a)` of a single letter. -/
def letterIter (k : ℕ) (a : P.Letter) : List P.Letter := (substWord P.subst)^[k] [a]

/-- A presentation is nonerasing when neither the substitution nor the output erases a
letter. -/
def Nonerasing : Prop := (∀ a, P.subst a ≠ []) ∧ (∀ a, P.out a ≠ [])

/-- The letters whose `k`-th iterate has nonempty output. -/
def outSupport (k : ℕ) : Finset P.Letter :=
  open Classical in Finset.univ.filter fun a => (P.letterIter k a).flatMap P.out ≠ []

theorem mem_outSupport {k : ℕ} {a : P.Letter} :
    a ∈ P.outSupport k ↔ (P.letterIter k a).flatMap P.out ≠ [] := by
  classical
  simp [outSupport]

theorem flatMap_out_letterIter_add (n m : ℕ) (a : P.Letter) :
    (P.letterIter (n + m) a).flatMap P.out =
      (P.letterIter m a).flatMap fun c => (P.letterIter n c).flatMap P.out := by
  rw [letterIter, iterate_substWord_add_single, List.flatMap_assoc]
  rfl

theorem mem_outSupport_add {n m : ℕ} {a : P.Letter} :
    a ∈ P.outSupport (n + m) ↔ ∃ c ∈ P.letterIter m a, c ∈ P.outSupport n := by
  rw [mem_outSupport, flatMap_out_letterIter_add]
  simp only [ne_eq, List.flatMap_eq_nil_iff, not_forall, mem_outSupport, exists_prop]

/-- The support sets form an orbit of a self-map of the finite set of letter sets. -/
theorem outSupport_succ (k : ℕ) :
    P.outSupport (k + 1) =
      (open Classical in Finset.univ.filter fun a => ∃ c ∈ P.subst a, c ∈ P.outSupport k) := by
  classical
  ext a
  rw [mem_outSupport_add]
  simp [letterIter, substWord]

theorem outSupport_iterate :
    ∃ Φ : Finset P.Letter → Finset P.Letter, ∀ k, P.outSupport k = Φ^[k] (P.outSupport 0) := by
  classical
  refine ⟨fun S => Finset.univ.filter fun a => ∃ c ∈ P.subst a, c ∈ S, fun k => ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, outSupport_succ]

theorem outWord_eq_letterIter (k : ℕ) :
    P.outWord k = (P.letterIter k P.start).flatMap P.out := rfl

/-! ### The nonerasing presentation -/

/-- The data of the nonerasing presentation for a periodic level `b + e j`. -/
structure ErasureData where
  b : ℕ
  e : ℕ
  he : 1 ≤ e
  hper : ∀ j, P.outSupport (b + e * j) = P.outSupport b

theorem exists_erasureData : Nonempty P.ErasureData := by
  obtain ⟨Φ, hΦ⟩ := P.outSupport_iterate
  obtain ⟨b, e, he, hper⟩ := exists_iterate_periodic Φ (P.outSupport 0)
  refine ⟨⟨b, e, he, fun j => ?_⟩⟩
  have := hper j 0
  simp only [Nat.add_zero] at this
  rw [hΦ (b + e * j), hΦ b, this]

namespace ErasureData

variable {P} (E : P.ErasureData)

/-- The surviving letters `𝒜 = supp(M₀^b u₀)`. -/
def alph : Finset P.Letter := P.outSupport E.b

/-- The erasure `κ` of the letters outside `𝒜`. -/
def kappa (l : List P.Letter) : List E.alph :=
  l.filterMap fun c => if h : c ∈ E.alph then some ⟨c, h⟩ else none

theorem kappa_append (l l' : List P.Letter) : E.kappa (l ++ l') = E.kappa l ++ E.kappa l' := by
  simp [kappa, List.filterMap_append]

theorem kappa_single_of_mem {c : P.Letter} (h : c ∈ E.alph) : E.kappa [c] = [⟨c, h⟩] := by
  simp [kappa, h]

theorem kappa_single_of_not_mem {c : P.Letter} (h : c ∉ E.alph) : E.kappa [c] = [] := by
  simp [kappa, h]

theorem kappa_eq_nil_iff (l : List P.Letter) : E.kappa l = [] ↔ ∀ c ∈ l, c ∉ E.alph := by
  induction l with
  | nil => simp [kappa]
  | cons c l ih =>
    rw [show c :: l = [c] ++ l from rfl, kappa_append, List.append_eq_nil_iff, ih]
    by_cases hc : c ∈ E.alph
    · rw [E.kappa_single_of_mem hc]; simp [hc]
    · rw [E.kappa_single_of_not_mem hc]; simp [hc]

/-- The new substitution `σ = κ σ₀^e` on `𝒜`. -/
def subst' (a : E.alph) : List E.alph := E.kappa (P.letterIter E.e a.1)

/-- The new output `π = π₀ σ₀^b` on `𝒜`. -/
def out' (a : E.alph) : List ℂ := (P.letterIter E.b a.1).flatMap P.out

theorem mem_alph_iff_period (j : ℕ) (c : P.Letter) :
    c ∈ P.outSupport (E.b + E.e * j) ↔ c ∈ E.alph := by
  rw [E.hper j]; rfl

/-- A letter has a descendant in `𝒜` after `e` steps exactly when it lies in `𝒜`. -/
theorem kappa_letterIter_e_ne_nil_iff (c : P.Letter) :
    E.kappa (P.letterIter E.e c) ≠ [] ↔ c ∈ E.alph := by
  rw [← E.mem_alph_iff_period 1, Nat.mul_one, mem_outSupport_add, Ne, kappa_eq_nil_iff]
  simp only [not_forall, not_not, exists_prop]
  rfl

theorem subst'_ne_nil (a : E.alph) : E.subst' a ≠ [] :=
  (E.kappa_letterIter_e_ne_nil_iff a.1).mpr a.2

theorem out'_ne_nil (a : E.alph) : E.out' a ≠ [] := by
  exact (P.mem_outSupport).mp a.2

/-- `κ σ₀^e = σ κ` on words. -/
theorem kappa_iterate_e (l : List P.Letter) :
    E.kappa ((substWord P.subst)^[E.e] l) = substWord E.subst' (E.kappa l) := by
  induction l with
  | nil =>
    rw [iterate_substWord_eq_flatMap]; simp [kappa, substWord]
  | cons c l ih =>
    rw [show c :: l = [c] ++ l from rfl, iterate_substWord_append, kappa_append, kappa_append,
      substWord_append, ih]
    congr 1
    by_cases hc : c ∈ E.alph
    · rw [E.kappa_single_of_mem hc]; simp [substWord, subst', letterIter]
    · rw [E.kappa_single_of_not_mem hc]
      have := (E.kappa_letterIter_e_ne_nil_iff c).not.mpr hc
      rw [not_not] at this
      simpa [letterIter] using this

theorem kappa_iterate_mul (j : ℕ) (l : List P.Letter) :
    E.kappa ((substWord P.subst)^[E.e * j] l) = (substWord E.subst')^[j] (E.kappa l) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, kappa_iterate_e, ih,
      Function.iterate_succ_apply']

/-- `π₀ σ₀^b = π κ` on words. -/
theorem flatMap_out_iterate_b (l : List P.Letter) :
    ((substWord P.subst)^[E.b] l).flatMap P.out = (E.kappa l).flatMap E.out' := by
  induction l with
  | nil =>
    rw [iterate_substWord_eq_flatMap]; simp [kappa]
  | cons c l ih =>
    rw [show c :: l = [c] ++ l from rfl, iterate_substWord_append, kappa_append,
      List.flatMap_append, List.flatMap_append, ih]
    congr 1
    by_cases hc : c ∈ E.alph
    · rw [E.kappa_single_of_mem hc]; simp [out', letterIter]
    · rw [E.kappa_single_of_not_mem hc]
      have : ¬ ((P.letterIter E.b c).flatMap P.out ≠ []) := by
        rw [← mem_outSupport]; exact hc
      rw [not_not] at this
      simpa [letterIter] using this

theorem start_mem_alph : P.start ∈ E.alph := by
  have htend : Tendsto (fun j : ℕ => E.b + E.e * j) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ E.b + E.e * j by nlinarith [E.he]) tendsto_id
  obtain ⟨j, hj⟩ := ((P.unbounded.comp htend).eventually (eventually_gt_atTop 0)).exists
  rw [← E.mem_alph_iff_period j, mem_outSupport]
  intro hnil
  simp only [Function.comp_apply] at hj
  have : ((substWord P.subst)^[E.b + E.e * j] [P.start]).flatMap P.out = [] := hnil
  rw [this] at hj
  simp at hj

/-- The new prolongable letter. -/
def start' : E.alph := ⟨P.start, E.start_mem_alph⟩

theorem iter_e_eq : ∃ t, P.letterIter E.e P.start = P.start :: t := by
  obtain ⟨t, ht⟩ := P.iter_prefix (Nat.zero_le E.e)
  exact ⟨t, by rw [letterIter, ← iter, ← ht]; rfl⟩

/-- The new tail. -/
def tail' : List E.alph := E.kappa (Classical.choose E.iter_e_eq)

theorem subst'_start : E.subst' E.start' = E.start' :: E.tail' := by
  rw [subst', start', Classical.choose_spec E.iter_e_eq, show
    P.start :: Classical.choose E.iter_e_eq = [P.start] ++ Classical.choose E.iter_e_eq
    from rfl, kappa_append, E.kappa_single_of_mem E.start_mem_alph]
  rfl

theorem outWord'_eq (j : ℕ) :
    ((substWord E.subst')^[j] [E.start']).flatMap E.out' = P.outWord (E.b + E.e * j) := by
  rw [show [E.start'] = E.kappa [P.start] from (E.kappa_single_of_mem E.start_mem_alph).symm,
    ← kappa_iterate_mul, ← flatMap_out_iterate_b, ← Function.iterate_add_apply]
  rfl

/-- The nonerasing presentation. -/
def presentation : MorphicPresentation where
  Letter := E.alph
  subst := E.subst'
  out := E.out'
  start := E.start'
  tail := E.tail'
  subst_start := E.subst'_start
  unbounded := by
    have htend : Tendsto (fun j : ℕ => E.b + E.e * j) atTop atTop :=
      tendsto_atTop_mono (fun j => show j ≤ E.b + E.e * j by nlinarith [E.he]) tendsto_id
    have h := P.unbounded.comp htend
    refine h.congr fun j => ?_
    simp only [Function.comp_apply]
    rw [E.outWord'_eq j]
    rfl

theorem presentation_outWord (j : ℕ) :
    E.presentation.outWord j = P.outWord (E.b + E.e * j) := E.outWord'_eq j

theorem presentation_nonerasing : E.presentation.Nonerasing :=
  ⟨E.subst'_ne_nil, E.out'_ne_nil⟩

end ErasureData

/-- Two presentations whose output prefixes are cofinal in each other present the same
word. -/
theorem word_eq_of_outWord (Q : MorphicPresentation) (f : ℕ → ℕ)
    (hf : ∀ j, Q.outWord j = P.outWord (f j)) : Q.word = P.word := by
  funext n
  obtain ⟨k, hk⟩ := Q.exists_outWord_length_gt n
  rw [Q.word_eq_getD hk, hf k]
  rw [hf k] at hk
  rw [P.word_eq_getD hk]

/-- Paper: d:erasure, first sentence ("Nonerasing presentation with output slots"):
there are a nonerasing substitution `σ`, a nonerasing output morphism `π` and a prolongable
letter with `w = π(σ^∞(a_*))`. -/
theorem exists_nonerasing : ∃ Q : MorphicPresentation, Q.Nonerasing ∧ Q.word = P.word := by
  obtain ⟨E⟩ := P.exists_erasureData
  exact ⟨E.presentation, E.presentation_nonerasing,
    P.word_eq_of_outWord _ _ E.presentation_outWord⟩

/-! ### Powers of a presentation -/

theorem letterIter_start_eq (k : ℕ) : ∃ t, P.letterIter k P.start = P.start :: t := by
  obtain ⟨t, ht⟩ := P.iter_prefix (Nat.zero_le k)
  exact ⟨t, by rw [letterIter, ← iter, ← ht]; rfl⟩

theorem iterate_substWord_pow (k j : ℕ) (l : List P.Letter) :
    (substWord fun a => P.letterIter k a)^[j] l = (substWord P.subst)^[k * j] l := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, Nat.mul_succ, Function.iterate_add_apply]
    congr 1
    rw [substWord_eq_flatMap, iterate_substWord_eq_flatMap (k := k)]
    rfl

/-- The `k`-th power `(σ^k, π, a_*)` of a presentation, `k ≥ 1`. -/
def pow (k : ℕ) (hk : 1 ≤ k) : MorphicPresentation where
  Letter := P.Letter
  subst := fun a => P.letterIter k a
  out := P.out
  start := P.start
  tail := Classical.choose (P.letterIter_start_eq k)
  subst_start := Classical.choose_spec (P.letterIter_start_eq k)
  unbounded := by
    have htend : Tendsto (fun j : ℕ => k * j) atTop atTop :=
      tendsto_id.const_mul_atTop' (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    refine (P.unbounded.comp htend).congr fun j => ?_
    simp only [Function.comp_apply]
    rw [iterate_substWord_pow]

theorem pow_outWord (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (P.pow k hk).outWord j = P.outWord (k * j) := by
  show ((substWord fun a => P.letterIter k a)^[j] [P.start]).flatMap P.out = _
  rw [iterate_substWord_pow]
  rfl

theorem pow_word (k : ℕ) (hk : 1 ≤ k) : (P.pow k hk).word = P.word :=
  P.word_eq_of_outWord _ _ (P.pow_outWord k hk)

theorem pow_letterIter (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (a : P.Letter) :
    (P.pow k hk).letterIter j a = P.letterIter (k * j) a :=
  P.iterate_substWord_pow k j [a]

theorem pow_occurrences_aux (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (a : P.Letter) :
    ((P.pow k hk).letterIter j a).toFinset = (P.letterIter (k * j) a).toFinset :=
  congrArg List.toFinset (P.pow_letterIter k hk j a)

theorem iterate_substWord_ne_nil (h : ∀ a, P.subst a ≠ []) (k : ℕ) {l : List P.Letter}
    (hl : l ≠ []) : (substWord P.subst)^[k] l ≠ [] := by
  induction k generalizing l with
  | zero => exact hl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih ?_
    obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    rw [substWord_cons]
    exact List.append_ne_nil_of_left_ne_nil (h c) _

theorem pow_nonerasing (h : P.Nonerasing) (k : ℕ) (hk : 1 ≤ k) : (P.pow k hk).Nonerasing :=
  ⟨fun a => P.iterate_substWord_ne_nil h.1 k (List.cons_ne_nil a []), h.2⟩

/-! ### Transitively closed occurrence relation after a power -/

/-- The set of letters occurring in `σ^k(a)`. -/
def occurrences (k : ℕ) (a : P.Letter) : Finset P.Letter := (P.letterIter k a).toFinset

theorem occurrences_succ (k : ℕ) (a : P.Letter) :
    P.occurrences (k + 1) a = (P.subst a).toFinset.biUnion (P.occurrences k) := by
  ext c
  simp only [occurrences, List.mem_toFinset, Finset.mem_biUnion]
  rw [letterIter, Function.iterate_succ_apply, iterate_substWord_eq_flatMap]
  simp [substWord, letterIter]

theorem occurrences_iterate :
    ∃ Ψ : (P.Letter → Finset P.Letter) → (P.Letter → Finset P.Letter),
      ∀ k, P.occurrences k = Ψ^[k] (P.occurrences 0) := by
  refine ⟨fun R a => (P.subst a).toFinset.biUnion R, fun k => ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext a
    exact P.occurrences_succ k a

/-- Occurrence is transitively closed when every letter occurring in a positive iterate of
`a` already occurs in `σ(a)`. -/
def OccurrenceClosed : Prop := ∀ (m : ℕ) (a : P.Letter), 1 ≤ m →
  P.occurrences m a = P.occurrences 1 a

theorem exists_pow_occurrenceClosed : ∃ k : ℕ, ∃ hk : 1 ≤ k, (P.pow k hk).OccurrenceClosed := by
  obtain ⟨Ψ, hΨ⟩ := P.occurrences_iterate
  obtain ⟨k, hk, hst⟩ := exists_iterate_mul_stable Ψ (P.occurrences 0)
  refine ⟨k, hk, fun m a hm => ?_⟩
  have h1 := hst m hm
  rw [← hΨ, ← hΨ] at h1
  have h2 : P.occurrences (k * m) a = P.occurrences (k * 1) a := by
    rw [Nat.mul_one, Nat.mul_comm]; exact congrFun h1 a
  exact (P.pow_occurrences_aux k hk m a).trans (h2.trans (P.pow_occurrences_aux k hk 1 a).symm)

/-- Paper: d:erasure, first sentence together with the power normalization of the
second sentence, in occurrence form: there is a nonerasing presentation of `w` whose
occurrence relation is transitively closed. -/
theorem exists_nonerasing_closed :
    ∃ Q : MorphicPresentation, Q.Nonerasing ∧ Q.word = P.word ∧ Q.OccurrenceClosed := by
  obtain ⟨Q, hQ, hw⟩ := P.exists_nonerasing
  obtain ⟨k, hk, hcl⟩ := Q.exists_pow_occurrenceClosed
  exact ⟨Q.pow k hk, Q.pow_nonerasing hQ k hk, (Q.pow_word k hk).trans hw, hcl⟩

/-- `a'` is reachable from `a` by a directed path of positive length. -/
def Reaches (a a' : P.Letter) : Prop := ∃ m : ℕ, 1 ≤ m ∧ a' ∈ P.letterIter m a

theorem mem_subst_iff_occurrences {a a' : P.Letter} :
    a' ∈ P.subst a ↔ a' ∈ P.occurrences 1 a := by
  simp [occurrences, letterIter, substWord]

theorem reaches_iff_mem_subst (h : P.OccurrenceClosed) {a a' : P.Letter} :
    P.Reaches a a' ↔ a' ∈ P.subst a := by
  constructor
  · rintro ⟨m, hm, hmem⟩
    rw [mem_subst_iff_occurrences, ← h m a hm]
    simpa [occurrences] using hmem
  · intro hmem
    exact ⟨1, le_rfl, by simpa [letterIter, substWord] using hmem⟩

/-- Paper: d:erasure, second sentence (transient clause): two mutually reachable letters
lie on a directed cycle, so a strongly connected component without a directed cycle is a
singleton. -/
theorem reaches_self_of_mutual {a a' : P.Letter}
    (h1 : P.Reaches a a') (h2 : P.Reaches a' a) : P.Reaches a a := by
  obtain ⟨m, hm, hmem⟩ := h1
  obtain ⟨m', hm', hmem'⟩ := h2
  refine ⟨m' + m, by omega, ?_⟩
  rw [letterIter, iterate_substWord_add_single, List.mem_flatMap]
  exact ⟨a', hmem, hmem'⟩

/-- Paper: d:erasure, second sentence (positivity clause): after the power normalization,
every recurrent strongly connected component has a strictly positive diagonal incidence
block: if `a` and `a'` reach each other, then `a'` occurs in `σ(a)` (and `a` in `σ(a)`). -/
theorem recurrent_block_pos (h : P.OccurrenceClosed) {a a' : P.Letter}
    (h1 : P.Reaches a a') (h2 : P.Reaches a' a) :
    a' ∈ P.subst a ∧ a ∈ P.subst a := by
  have htrans : P.Reaches a a := P.reaches_self_of_mutual h1 h2
  exact ⟨(P.reaches_iff_mem_subst h).mp h1, (P.reaches_iff_mem_subst h).mp htrans⟩

end MorphicPresentation

end

end GelfondSarnak.Morphic
