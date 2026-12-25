import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Complex
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD

/-!
# Morphic words with possibly erasing substitutions and outputs

Paper, Appendix E (`app:morphic`), first paragraph of `app:morphic`:
a morphic word is `w = π₀(σ₀^∞(a_*))`, where `σ₀` is prolongable at `a_*`,
its iterates are nested prefixes, and the lengths of their images under
the output morphism `π₀` tend to infinity. Both morphisms may erase
letters; the finite output alphabet is a subset of `ℂ`.

This file fixes the presentation, proves that the iterates are nested
prefixes, defines the infinite word, its one-sided orbit closure `X_w`
and the left shift `T`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology

/-- The extension of a letter substitution to words (a free-monoid morphism). -/
def substWord {A : Type*} (σ : A → List A) (l : List A) : List A := l.flatMap σ

@[simp] theorem substWord_nil {A : Type*} (σ : A → List A) : substWord σ [] = [] := rfl

theorem substWord_append {A : Type*} (σ : A → List A) (l l' : List A) :
    substWord σ (l ++ l') = substWord σ l ++ substWord σ l' := by
  simp [substWord, List.flatMap_append]

theorem substWord_cons {A : Type*} (σ : A → List A) (a : A) (l : List A) :
    substWord σ (a :: l) = σ a ++ substWord σ l := by
  simp [substWord]

theorem iterate_substWord_append {A : Type*} (σ : A → List A) (k : ℕ) (l l' : List A) :
    (substWord σ)^[k] (l ++ l') = (substWord σ)^[k] l ++ (substWord σ)^[k] l' := by
  induction k generalizing l l' with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      substWord_append, ih]

/-- A morphic presentation `(σ₀, π₀, a_*)` in the sense of Appendix E.
Both the substitution `subst` and the output morphism `out` may erase
letters. The output letters are complex numbers; the output alphabet is the
finite set of values occurring in the images `out a`. -/
structure MorphicPresentation where
  /-- The finite source alphabet. -/
  Letter : Type
  [instFintype : Fintype Letter]
  [instDecEq : DecidableEq Letter]
  /-- The substitution `σ₀`, possibly erasing. -/
  subst : Letter → List Letter
  /-- The output morphism `π₀`, possibly erasing. -/
  out : Letter → List ℂ
  /-- The prolongable letter `a_*`. -/
  start : Letter
  /-- The continuation `v` in `σ₀(a_*) = a_* v`. -/
  tail : List Letter
  /-- Prolongability: `σ₀(a_*)` begins with `a_*`. -/
  subst_start : subst start = start :: tail
  /-- The output lengths `|π₀ σ₀^k(a_*)|` tend to infinity. -/
  unbounded : Tendsto (fun k : ℕ => (((substWord subst)^[k] [start]).flatMap out).length)
    atTop atTop

namespace MorphicPresentation

variable (P : MorphicPresentation)

attribute [instance] MorphicPresentation.instFintype MorphicPresentation.instDecEq

/-- The source iterate `σ₀^k(a_*)`. -/
def iter (k : ℕ) : List P.Letter := (substWord P.subst)^[k] [P.start]

/-- The output prefix `π₀ σ₀^k(a_*)`. -/
def outWord (k : ℕ) : List ℂ := (P.iter k).flatMap P.out

theorem iter_succ (k : ℕ) :
    P.iter (k + 1) = P.iter k ++ (substWord P.subst)^[k] P.tail := by
  unfold iter
  rw [Function.iterate_succ_apply]
  have h : substWord P.subst [P.start] = [P.start] ++ P.tail := by
    simp [substWord, P.subst_start]
  rw [h, iterate_substWord_append]

/-- The source iterates are nested prefixes. -/
theorem iter_prefix {k m : ℕ} (h : k ≤ m) : P.iter k <+: P.iter m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [iter_succ]
    exact ih.trans (List.prefix_append _ _)

/-- The output prefixes are nested. -/
theorem outWord_prefix {k m : ℕ} (h : k ≤ m) : P.outWord k <+: P.outWord m := by
  obtain ⟨t, ht⟩ := P.iter_prefix h
  refine ⟨t.flatMap P.out, ?_⟩
  simp [outWord, ← ht, List.flatMap_append]

theorem exists_outWord_length_gt (n : ℕ) : ∃ k, n < (P.outWord k).length := by
  obtain ⟨k, hk⟩ := (P.unbounded.eventually (eventually_gt_atTop n)).exists
  exact ⟨k, hk⟩

/-- The infinite morphic word `w = π₀(σ₀^∞(a_*))`, indexed from zero. -/
noncomputable def word (n : ℕ) : ℂ :=
  (P.outWord (Nat.find (P.exists_outWord_length_gt n))).getD n 0

theorem word_eq_getD {n k : ℕ} (hk : n < (P.outWord k).length) :
    P.word n = (P.outWord k).getD n 0 := by
  unfold word
  set k₀ := Nat.find (P.exists_outWord_length_gt n) with hk₀
  have h₀ : n < (P.outWord k₀).length := Nat.find_spec (P.exists_outWord_length_gt n)
  rcases le_total k₀ k with hle | hle
  · obtain ⟨t, ht⟩ := P.outWord_prefix hle
    rw [← ht, List.getD_append _ _ _ _ h₀]
  · obtain ⟨t, ht⟩ := P.outWord_prefix hle
    rw [← ht, List.getD_append _ _ _ _ hk]

/-- Every value of the word lies in the finite output alphabet. -/
def outputAlphabet : Finset ℂ :=
  (Finset.univ : Finset P.Letter).biUnion fun a => (P.out a).toFinset

theorem word_mem_outputAlphabet (n : ℕ) : P.word n ∈ P.outputAlphabet := by
  obtain ⟨k, hk⟩ := P.exists_outWord_length_gt n
  rw [P.word_eq_getD hk, List.getD_eq_getElem _ _ hk]
  have hmem : (P.outWord k)[n] ∈ P.outWord k := List.getElem_mem hk
  unfold outWord at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨a, -, ha⟩ := hmem
  simp only [outputAlphabet, Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and]
  exact ⟨a, ha⟩

/-! ### The one-sided orbit closure -/

/-- The one-sided left shift on `ℕ → ℂ`. -/
def seqShift (x : ℕ → ℂ) : ℕ → ℂ := fun n => x (n + 1)

theorem continuous_seqShift : Continuous seqShift :=
  continuous_pi fun n => continuous_apply (n + 1)

theorem seqShift_iterate (x : ℕ → ℂ) (m : ℕ) : seqShift^[m] x = fun n => x (n + m) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    funext n
    simp [seqShift, Nat.add_assoc]

/-- The one-sided orbit closure `X_w ⊆ ℂ^ℕ` of the morphic word. -/
def orbitClosure : Set (ℕ → ℂ) :=
  closure (Set.range fun m : ℕ => seqShift^[m] P.word)

theorem word_mem_orbitClosure : P.word ∈ P.orbitClosure :=
  subset_closure ⟨0, rfl⟩

theorem seqShift_mapsTo : Set.MapsTo seqShift P.orbitClosure P.orbitClosure := by
  have h : Set.MapsTo seqShift (Set.range fun m : ℕ => seqShift^[m] P.word)
      (Set.range fun m : ℕ => seqShift^[m] P.word) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m + 1, by
      show seqShift^[m + 1] P.word = seqShift (seqShift^[m] P.word)
      rw [Function.iterate_succ_apply']⟩
  exact h.closure continuous_seqShift

/-- The orbit closure as a topological space. -/
abbrev OrbitClosure : Type := P.orbitClosure

/-- The left shift `T` on the orbit closure. -/
def orbitShift (x : P.OrbitClosure) : P.OrbitClosure :=
  ⟨seqShift x.1, P.seqShift_mapsTo x.2⟩

theorem continuous_orbitShift : Continuous P.orbitShift :=
  (continuous_seqShift.comp continuous_subtype_val).subtype_mk _

@[simp] theorem orbitShift_iterate_val (x : P.OrbitClosure) (m : ℕ) :
    (P.orbitShift^[m] x).1 = seqShift^[m] x.1 := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    rfl

/-- The word itself as a point of its orbit closure. -/
def wordPoint : P.OrbitClosure := ⟨P.word, P.word_mem_orbitClosure⟩

end MorphicPresentation

end

end GelfondSarnak.Morphic
