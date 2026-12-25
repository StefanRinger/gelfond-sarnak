import GelfondSarnak.MorphicSystems.Statements
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# `d:erasure`, complete

Paper, sections/morphic-erasure (Lemma "Nonerasing presentation with output slots"). Proof:
the nonerasing presentation `πσ^j(a_*) = π_0σ_0^{b+ej}(a_*)` (`Morphic.ErasureData`), then
powers: "Take a common multiple of the periods of all recurrent components [...] A further power
makes each such diagonal block positive. [...] Take in addition a multiple of the orders of all
root-of-unity eigenvalue ratios [...] The first occurrence from a recurrent component in the image
of one of its letters defines a finite self-map. For a power of the substitution it becomes the
corresponding power of that self-map, since descendants cannot return. A sufficiently large common
multiple of the cycle lengths makes all these maps idempotent. These operations preserve the fixed
word and the prefix presentation."

Formal route. `R` is a nonerasing presentation of `w` whose occurrence relation is transitively
closed (`Morphic.MorphicPresentation.OccurrenceClosed`, obtained by a power). For every further
power `R^m`:
* reachability, hence the strongly connected components, are those of `R`
  (`pow_reaches_iff`), and `R^m` is again occurrence-closed (`pow_occurrenceClosed`);
* the first active child of `R^m` is `f^m`, `f` the first-active-child map of `R`
  (`firstActiveChild_pow`; "descendants cannot return" is `find?_flatMap_of` with
  `flatMap_condition`);
* the incidence matrix is `M^m` (`incidence_pow`), so the eigenvalues are `ζ^m`.
The power `m = N k` with `f^{2k} = f^k` and `N` a common multiple of the orders of all
root-of-unity ratios of eigenvalues of `M` gives all clauses (`erasure_core`).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicSystems

noncomputable section

open GelfondSarnak.Morphic

section Components

variable {R : MorphicPresentation}

theorem reaches_trans {a b c : R.Letter} (h1 : R.Reaches a b) (h2 : R.Reaches b c) :
    R.Reaches a c := by
  obtain ⟨m, hm, hmem⟩ := h1
  obtain ⟨m', hm', hmem'⟩ := h2
  refine ⟨m' + m, by omega, ?_⟩
  rw [MorphicPresentation.letterIter, iterate_substWord_add_single, List.mem_flatMap]
  exact ⟨b, hmem, hmem'⟩

theorem SameComponent.symm' {a c : R.Letter} (h : SameComponent R a c) : SameComponent R c a :=
  ⟨h.2, h.1⟩

theorem SameComponent.trans' {a b c : R.Letter} (h1 : SameComponent R a b)
    (h2 : SameComponent R b c) : SameComponent R a c :=
  ⟨reaches_trans h1.1 h2.1, reaches_trans h2.2 h1.2⟩

theorem SameComponent.recurrent {a c : R.Letter} (h : SameComponent R a c) : R.Reaches c c :=
  reaches_trans h.2 h.1

theorem letterIter_one (a : R.Letter) : R.letterIter 1 a = R.subst a := by
  simp [MorphicPresentation.letterIter, substWord]

theorem letterIter_succ_eq_flatMap (n : ℕ) (a : R.Letter) :
    R.letterIter (n + 1) a = (R.subst a).flatMap (R.letterIter n) := by
  rw [MorphicPresentation.letterIter, iterate_substWord_add_single, ← letterIter_one]
  rfl

theorem mem_letterIter_iff (hR : R.OccurrenceClosed) {n : ℕ} (hn : 1 ≤ n) {a c : R.Letter} :
    c ∈ R.letterIter n a ↔ R.Reaches a c := by
  constructor
  · intro h
    exact ⟨n, hn, h⟩
  · intro h
    have h1 : c ∈ R.subst a := (R.reaches_iff_mem_subst hR).mp h
    have h2 : c ∈ R.occurrences 1 a := R.mem_subst_iff_occurrences.mp h1
    rw [← hR n a hn] at h2
    simpa [MorphicPresentation.occurrences] using h2

theorem pow_reaches_iff (hR : R.OccurrenceClosed) {m : ℕ} (hm : 1 ≤ m) {a c : R.Letter} :
    (R.pow m hm).Reaches a c ↔ R.Reaches a c := by
  constructor
  · rintro ⟨j, hj, hmem⟩
    rw [R.pow_letterIter m hm j a] at hmem
    exact ⟨m * j, Nat.mul_pos hm hj, hmem⟩
  · intro h
    refine ⟨1, le_rfl, ?_⟩
    rw [R.pow_letterIter m hm 1 a, Nat.mul_one]
    exact (mem_letterIter_iff hR hm).mpr h

theorem pow_sameComponent_iff (hR : R.OccurrenceClosed) {m : ℕ} (hm : 1 ≤ m) {a c : R.Letter} :
    SameComponent (R.pow m hm) a c ↔ SameComponent R a c := by
  unfold SameComponent
  rw [pow_reaches_iff hR hm, pow_reaches_iff hR hm]

theorem pow_occurrenceClosed (hR : R.OccurrenceClosed) {m : ℕ} (hm : 1 ≤ m) :
    (R.pow m hm).OccurrenceClosed := by
  intro j a hj
  have e : ∀ i, (R.pow m hm).occurrences i a = R.occurrences (m * i) a := fun i =>
    R.pow_occurrences_aux m hm i a
  rw [e, e, hR (m * j) a (Nat.mul_pos hm hj), hR (m * 1) a (by omega)]

end Components

/-! ### First active children of powers -/

theorem find?_flatMap_of {α : Type*} (l : List α) (g : α → List α) (p : α → Bool)
    (h : ∀ x ∈ l, (∃ y ∈ g x, p y = true) ↔ p x = true) :
    (l.flatMap g).find? p = (l.find? p).bind fun x => (g x).find? p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.find?_append]
    by_cases hx : p x = true
    · obtain ⟨y, hy, hpy⟩ := (h x (by simp)).mpr hx
      obtain ⟨z, hz⟩ : ∃ z, (g x).find? p = some z := by
        rcases hfind : (g x).find? p with _ | z
        · rw [List.find?_eq_none] at hfind
          exact absurd hpy (hfind y hy)
        · exact ⟨z, rfl⟩
      rw [List.find?_cons_of_pos hx, Option.bind_some, hz]
      rfl
    · rw [List.find?_cons_of_neg hx]
      have hnone : (g x).find? p = none := by
        rw [List.find?_eq_none]
        intro y hy hpy
        exact hx ((h x (by simp)).mp ⟨y, hy, hpy⟩)
      rw [hnone, Option.none_or]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

section ActiveChild

variable {R : MorphicPresentation}

/-- The first-active-child map as a self-map (the letter itself where there is none). -/
def activeChild (R : MorphicPresentation) (a : R.Letter) : R.Letter :=
  (firstActiveChild R a).getD a

open Classical in
theorem firstActiveChild_eq_find (a : R.Letter) :
    firstActiveChild R a = (R.subst a).find? fun c => decide (SameComponent R a c) := rfl

open Classical in
theorem firstActiveChild_recurrent (hR : R.OccurrenceClosed) {a : R.Letter}
    (ha : R.Reaches a a) :
    firstActiveChild R a = some (activeChild R a) ∧ SameComponent R a (activeChild R a) := by
  have hmem : a ∈ R.subst a := (R.reaches_iff_mem_subst hR).mp ha
  rcases hfind : firstActiveChild R a with _ | c
  · rw [firstActiveChild_eq_find, List.find?_eq_none] at hfind
    exact absurd (decide_eq_true ⟨ha, ha⟩) (hfind a hmem)
  · refine ⟨by simp [activeChild, hfind], ?_⟩
    have hc : activeChild R a = c := by simp [activeChild, hfind]
    rw [hc]
    rw [firstActiveChild_eq_find] at hfind
    exact of_decide_eq_true (List.find?_some (p := fun c => decide (SameComponent R a c)) hfind)

open Classical in
theorem flatMap_condition (hR : R.OccurrenceClosed) {n : ℕ} (hn : 1 ≤ n) (a x : R.Letter)
    (hx : x ∈ R.subst a) :
    (∃ y ∈ R.letterIter n x, decide (SameComponent R a y) = true) ↔
      decide (SameComponent R a x) = true := by
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hay⟩
    have hxy : R.Reaches x y := (mem_letterIter_iff hR hn).mp hy
    have hax : R.Reaches a x := ⟨1, le_rfl, by rwa [letterIter_one]⟩
    exact ⟨hax, reaches_trans hxy hay.2⟩
  · intro hax
    exact ⟨x, (mem_letterIter_iff hR hn).mpr (SameComponent.recurrent hax), hax⟩

open Classical in
theorem find?_letterIter (hR : R.OccurrenceClosed) (n : ℕ) (hn : 1 ≤ n) :
    ∀ a : R.Letter, R.Reaches a a →
      (R.letterIter n a).find? (fun c => decide (SameComponent R a c)) =
          some ((activeChild R)^[n] a) ∧
        SameComponent R a ((activeChild R)^[n] a) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro a ha
    rw [letterIter_one, ← firstActiveChild_eq_find]
    exact firstActiveChild_recurrent hR ha
  | succ n hn ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := firstActiveChild_recurrent hR ha
    set c := activeChild R a with hc
    obtain ⟨ih1, ih2⟩ := ih c (SameComponent.recurrent h2)
    have hpred : (fun y => decide (SameComponent R a y)) = fun y => decide (SameComponent R c y) := by
      funext y
      rw [decide_eq_decide]
      exact ⟨fun h => h2.symm'.trans' h, fun h => h2.trans' h⟩
    rw [letterIter_succ_eq_flatMap,
      find?_flatMap_of _ _ _ fun x hx => flatMap_condition hR hn a x hx,
      ← firstActiveChild_eq_find, h1, Option.bind_some, hpred, ih1,
      Function.iterate_succ_apply]
    exact ⟨rfl, h2.trans' ih2⟩

open Classical in
theorem firstActiveChild_pow (hR : R.OccurrenceClosed) {m : ℕ} (hm : 1 ≤ m) {a : R.Letter}
    (ha : R.Reaches a a) : firstActiveChild (R.pow m hm) a = some ((activeChild R)^[m] a) := by
  have hpred : (fun c : R.Letter => decide (SameComponent (R.pow m hm) a c)) =
      fun c : R.Letter => decide (SameComponent R a c) := by
    funext c
    rw [decide_eq_decide]
    exact pow_sameComponent_iff hR hm
  have e : firstActiveChild (R.pow m hm) a =
      (R.letterIter m a).find? (fun c : R.Letter => decide (SameComponent (R.pow m hm) a c)) :=
    rfl
  rw [e, hpred]
  exact (find?_letterIter hR m hm a ha).1

end ActiveChild

/-! ### Idempotent powers of a self-map -/

theorem iterate_comp_id {α : Type*} (f : α → α) (n : ℕ) :
    (fun g : α → α => f ∘ g)^[n] id = f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ']

theorem exists_iterate_idempotent {α : Type*} [Finite α] (f : α → α) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ c : ℕ, 1 ≤ c → f^[c * k] = f^[k] := by
  obtain ⟨k, hk, hst⟩ := exists_iterate_mul_stable (fun g : α → α => f ∘ g) id
  refine ⟨k, hk, fun c hc => ?_⟩
  have := hst c hc
  rwa [iterate_comp_id, iterate_comp_id] at this

/-! ### The incidence matrix of a power -/

theorem count_letterIter (R : MorphicPresentation) (n : ℕ) (a c : R.Letter) :
    (((R.letterIter n a).count c : ℕ) : ℤ) = (R.incidence ^ n) a c := by
  induction n generalizing a with
  | zero =>
    simp only [MorphicPresentation.letterIter, Function.iterate_zero, id, pow_zero,
      List.count_singleton, Matrix.one_apply, beq_iff_eq]
    by_cases h : a = c
    · subst h; simp
    · simp [h]
  | succ n ih =>
    rw [letterIter_succ_eq_flatMap, List.count_flatMap, Nat.cast_list_sum, List.map_map,
      pow_succ', Matrix.mul_apply]
    rw [R.sum_map_eq_sum_count (R.subst a) _]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Function.comp_apply, ih b, MorphicPresentation.incidence]

theorem incidence_pow (R : MorphicPresentation) (m : ℕ) (hm : 1 ≤ m) :
    (R.pow m hm).incidence = R.incidence ^ m := by
  funext a c
  exact count_letterIter R m a c

theorem incidenceEigenvalues_pow (R : MorphicPresentation) (m : ℕ) (hm : 1 ≤ m) :
    incidenceEigenvalues (R.pow m hm) = (· ^ m) '' incidenceEigenvalues R := by
  have hmp : (R.incidence ^ m).map (Int.cast : ℤ → ℂ) =
      (R.incidence.map (Int.cast : ℤ → ℂ)) ^ m :=
    Matrix.map_pow R.incidence (Int.castRingHom ℂ) m
  have hA : (Matrix.of fun a c : R.Letter => (((R.pow m hm).incidence a c : ℤ) : ℂ)) =
      (R.incidence.map (Int.cast : ℤ → ℂ)) ^ m := by
    rw [← hmp]
    ext a c
    rw [Matrix.of_apply, Matrix.map_apply]
    exact congrArg (Int.cast : ℤ → ℂ) (count_letterIter R m a c)
  calc incidenceEigenvalues (R.pow m hm)
      = spectrum ℂ (Matrix.of fun a c : R.Letter => (((R.pow m hm).incidence a c : ℤ) : ℂ)) :=
        rfl
    _ = spectrum ℂ ((R.incidence.map (Int.cast : ℤ → ℂ)) ^ m) := by rw [hA]
    _ = _ := spectrum.map_pow_of_pos _ (by omega)

/-! ### Root-of-unity ratios -/

/-- A common multiple of the orders of all root-of-unity ratios of nonzero elements of a finite
set. -/
theorem exists_common_order {S : Set ℂ} (hS : S.Finite) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ζ ∈ S, ∀ η ∈ S, ∀ n : ℕ, 0 < n → (ζ / η) ^ n = 1 → (ζ / η) ^ N = 1 := by
  classical
  set Pairs : Set (ℂ × ℂ) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ ∃ n : ℕ, 0 < n ∧ (p.1 / p.2) ^ n = 1}
    with hPairs
  have hfin : Pairs.Finite := (hS.prod hS).subset fun p hp => ⟨hp.1, hp.2.1⟩
  have hord : ∀ p ∈ Pairs, ∃ n : ℕ, 0 < n ∧ (p.1 / p.2) ^ n = 1 := fun p hp => hp.2.2
  choose! ord hord using hord
  refine ⟨∏ p ∈ hfin.toFinset, ord p, ?_, ?_⟩
  · exact Finset.prod_pos fun p hp => (hord p ((Set.Finite.mem_toFinset hfin).mp hp)).1
  · intro ζ hζ η hη n hn h
    have hp : (ζ, η) ∈ Pairs := ⟨hζ, hη, n, hn, h⟩
    obtain ⟨t, ht⟩ : ord (ζ, η) ∣ ∏ p ∈ hfin.toFinset, ord p :=
      Finset.dvd_prod_of_mem _ ((Set.Finite.mem_toFinset hfin).mpr hp)
    rw [ht, pow_mul, (hord _ hp).2, one_pow]

theorem no_root_ratio_pow {S : Set ℂ} {N m : ℕ} (hNm : N ∣ m) (hm : 1 ≤ m)
    (hN : ∀ ζ ∈ S, ∀ η ∈ S, ∀ n : ℕ, 0 < n → (ζ / η) ^ n = 1 → (ζ / η) ^ N = 1) :
    ∀ ζ ∈ (· ^ m) '' S, ∀ η ∈ (· ^ m) '' S, ζ ≠ 0 → η ≠ 0 → ζ ≠ η →
      ∀ n : ℕ, 0 < n → (ζ / η) ^ n ≠ 1 := by
  rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨η, hη, rfl⟩ hζ0 hη0 hne n hn h
  have h1 : (ζ / η) ^ (m * n) = 1 := by rwa [pow_mul, div_pow]
  have h2 := hN ζ hζ η hη (m * n) (Nat.mul_pos hm hn) h1
  obtain ⟨t, rfl⟩ := hNm
  have h3 : (ζ / η) ^ (N * t) = 1 := by rw [pow_mul, h2, one_pow]
  rw [div_pow, div_eq_one_iff_eq hη0] at h3
  exact hne h3

/-! ### The core construction -/

/-- All clauses of d:erasure for a suitable power of an occurrence-closed presentation. -/
theorem exists_good_pow (R : MorphicPresentation) (hR : R.OccurrenceClosed) :
    ∃ (m : ℕ) (hm : 1 ≤ m),
      (∀ a c, SameComponent (R.pow m hm) a c → 0 < (R.pow m hm).incidence a c) ∧
      (∀ a, ¬ (R.pow m hm).Reaches a a → ∀ c, ¬ SameComponent (R.pow m hm) a c) ∧
      (∀ a, (R.pow m hm).Reaches a a → ∃ c, firstActiveChild (R.pow m hm) a = some c ∧
        firstActiveChild (R.pow m hm) c = some c) ∧
      (∀ ζ ∈ incidenceEigenvalues (R.pow m hm), ∀ η ∈ incidenceEigenvalues (R.pow m hm),
        ζ ≠ 0 → η ≠ 0 → ζ ≠ η → ∀ n : ℕ, 0 < n → (ζ / η) ^ n ≠ 1) := by
  obtain ⟨k, hk, hidem⟩ := exists_iterate_idempotent (activeChild R)
  obtain ⟨N, hN1, hN⟩ := exists_common_order (Matrix.finite_spectrum
    (R.incidence.map (Int.cast : ℤ → ℂ)))
  have hm : 1 ≤ N * k := Nat.mul_pos hN1 hk
  refine ⟨N * k, hm, ?_, ?_, ?_, ?_⟩
  · intro a c hac
    have hQ := pow_occurrenceClosed hR hm
    have hmem := ((R.pow (N * k) hm).recurrent_block_pos hQ hac.1 hac.2).1
    have hcount : 0 < ((R.pow (N * k) hm).subst a).count c := List.count_pos_iff.mpr hmem
    show (0 : ℤ) < (((R.pow (N * k) hm).subst a).count c : ℤ)
    exact_mod_cast hcount
  · intro a ha c hc
    exact ha ((R.pow (N * k) hm).reaches_self_of_mutual hc.1 hc.2)
  · rintro (a : R.Letter) ha
    have haR : R.Reaches a a := (pow_reaches_iff hR hm).mp ha
    obtain ⟨-, hcomp⟩ := find?_letterIter hR (N * k) hm a haR
    have hfix : (activeChild R)^[N * k] ((activeChild R)^[N * k] a) =
        (activeChild R)^[N * k] a := by
      rw [← Function.iterate_add_apply]
      have h2 : N * k + N * k = (2 * N) * k := by ring
      rw [h2, hidem (2 * N) (by omega), ← hidem N hN1]
    exact ⟨(activeChild R)^[N * k] a, firstActiveChild_pow hR hm haR,
      (firstActiveChild_pow hR hm (SameComponent.recurrent hcomp)).trans (congrArg some hfix)⟩
  · rw [incidenceEigenvalues_pow]
    exact no_root_ratio_pow (Dvd.intro k rfl) hm hN

/-- Paper: d:erasure, all clauses together with the prefix relation of the proof. -/
theorem erasure_core (P : MorphicPresentation) :
    ∃ Q : MorphicPresentation,
      Q.Nonerasing ∧ Q.word = P.word ∧
      (∀ a c : Q.Letter, SameComponent Q a c → 0 < Q.incidence a c) ∧
      (∀ a : Q.Letter, ¬ Q.Reaches a a → ∀ c : Q.Letter, ¬ SameComponent Q a c) ∧
      (∀ a : Q.Letter, Q.Reaches a a →
        ∃ c, firstActiveChild Q a = some c ∧ firstActiveChild Q c = some c) ∧
      (∀ ζ ∈ incidenceEigenvalues Q, ∀ η ∈ incidenceEigenvalues Q, ζ ≠ 0 → η ≠ 0 → ζ ≠ η →
        ∀ n : ℕ, 0 < n → (ζ / η) ^ n ≠ 1) ∧
      ∃ b e : ℕ, 1 ≤ e ∧ ∀ j, Q.outWord j = P.outWord (b + e * j) := by
  obtain ⟨E⟩ := P.exists_erasureData
  set Q₀ := E.presentation with hQ₀
  obtain ⟨k, hk, hcl⟩ := Q₀.exists_pow_occurrenceClosed
  set R := Q₀.pow k hk with hRdef
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := exists_good_pow R hcl
  have hne : (R.pow m hm).Nonerasing :=
    R.pow_nonerasing (Q₀.pow_nonerasing E.presentation_nonerasing k hk) m hm
  have hout : ∀ j, (R.pow m hm).outWord j = P.outWord (E.b + (E.e * k * m) * j) := by
    intro j
    rw [R.pow_outWord m hm j, Q₀.pow_outWord k hk (m * j), E.presentation_outWord]
    congr 2
    ring
  refine ⟨R.pow m hm, hne, P.word_eq_of_outWord _ _ hout, h1, h2, h3, h4, E.b, E.e * k * m,
    Nat.mul_pos (Nat.mul_pos E.he hk) hm, hout⟩

/-- Paper: d:erasure (Lemma "Nonerasing presentation with output slots"), complete. -/
theorem erasure_holds : ErasureStatement := fun P => by
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, -⟩ := erasure_core P
  exact ⟨Q, h1, h2, h3, h4, h5, h6⟩

end

end GelfondSarnak.MorphicSystems
