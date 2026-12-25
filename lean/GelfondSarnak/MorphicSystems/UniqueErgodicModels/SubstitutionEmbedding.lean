import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Statements
import GelfondSarnak.MorphicSystems.TwoSided
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The subshift of a substitution inside the subshift of a morphic word

The construction after `master:D`, used in `cor:momo-models`. Let `θ` be a substitution on the
finite alphabet `A = {a_1, …, a_r}`. Extend it by a new letter `*` with `θ(*) = * a_1 ⋯ a_r`,
erase `*` in the output and code the letters by distinct complex numbers. This gives the morphic
word `w = θ^0(a_1 ⋯ a_r) θ^1(a_1 ⋯ a_r) θ^2(a_1 ⋯ a_r) ⋯` unless the words `θ^t(a_1 ⋯ a_r)` are
eventually empty, in which case `X_θ` is empty (`iterate_letters_ne_nil`). Every `θ^t(a_i)` occurs
in `w`, so `X_θ` is a closed shift-invariant subset of the two-sided subshift of `w`
(`exists_embedding_twoSided`).

The strong MOMO property passes to closed invariant subsets by Tietze's extension theorem
(`StrongMOMO.of_isClosedEmbedding`).
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology GelfondSarnak.Morphic GelfondSarnak.MorphicSystems

/-- The strong MOMO property passes to closed invariant subsystems. -/
theorem StrongMOMO.of_isClosedEmbedding {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [NormalSpace X'] {T : X → X} {T' : X' → X'} {u : ℕ → ℂ}
    (h : StrongMOMO T' u) {j : X → X'} (hj : IsClosedEmbedding j)
    (hT : ∀ x, j (T x) = T' (j x)) : StrongMOMO T u := by
  intro b hb0 hb hgap x f
  obtain ⟨g, hg⟩ := f.exists_extension hj
  have hit : ∀ (m : ℕ) (z : X), j (T^[m] z) = T'^[m] (j z) := by
    intro m z
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hT, ih, Function.iterate_succ_apply']
  have hfg : ∀ z, f z = g (j z) := fun z => (congrArg (fun q : C(X, ℂ) => q z) hg).symm
  refine (h b hb0 hb hgap (fun k => j (x k)) g).congr fun K => ?_
  simp only [hfg, hit]

/-! ### Topology of `X_θ` -/

section Topology

variable {A : Type} [Finite A] [TopologicalSpace A] [DiscreteTopology A] (θ : A → List A)

omit [Finite A] in
theorem isClosed_substitutionSubshift : IsClosed (substitutionSubshift θ) := by
  have e : substitutionSubshift θ = ⋂ (m : ℤ) (L : ℕ),
      (fun (x : ℤ → A) (i : Fin L) => x (m + (i : ℕ))) ⁻¹'
        {v | ∃ (t : ℕ) (a : A), List.ofFn v <:+: (substWord θ)^[t] [a]} := by
    ext x
    simp only [substitutionSubshift, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [e]
  exact isClosed_iInter fun m => isClosed_iInter fun L =>
    (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply _)

instance : CompactSpace (SubstitutionSubshift θ) :=
  isCompact_iff_compactSpace.mp (isClosed_substitutionSubshift θ).isCompact

omit [Finite A] [DiscreteTopology A] in
theorem continuous_substitutionShift : Continuous (substitutionShift θ) := by
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  exact (continuous_apply (n + 1)).comp continuous_subtype_val

end Topology

/-! ### The morphic word containing all `θ^t(a)` -/

section Word

variable {A : Type} [Fintype A] [DecidableEq A] (θ : A → List A)

/-- The word `a_1 ⋯ a_r` of all letters. -/
noncomputable def allLetters (A : Type) [Fintype A] : List A := (Finset.univ : Finset A).toList

omit [DecidableEq A] in
/-- `θ^t(a)` is a factor of `θ^t(a_1 ⋯ a_r)`. -/
theorem iterate_letter_infix (t : ℕ) (a : A) :
    (substWord θ)^[t] [a] <:+: (substWord θ)^[t] (allLetters A) := by
  have ha : a ∈ allLetters A := Finset.mem_toList.mpr (Finset.mem_univ a)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ha
  refine ⟨(substWord θ)^[t] l₁, (substWord θ)^[t] l₂, ?_⟩
  rw [hl, ← iterate_substWord_append, ← iterate_substWord_append]
  simp

theorem iterate_substWord_nil {B : Type*} (σ : B → List B) (t : ℕ) :
    (substWord σ)^[t] [] = [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, substWord_nil, ih]

omit [DecidableEq A] in
/-- If the words `θ^t(a_1 ⋯ a_r)` are eventually empty, then `X_θ` is empty. -/
theorem iterate_letters_ne_nil (x : SubstitutionSubshift θ) (t : ℕ) :
    (substWord θ)^[t] (allLetters A) ≠ [] := by
  intro h0
  have hnil : ∀ s a, t ≤ s → (substWord θ)^[s] [a] = [] := by
    intro s a hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have h1 := iterate_letter_infix θ t a
    rw [h0, List.infix_nil] at h1
    rw [Function.iterate_add_apply, h1, iterate_substWord_nil]
  let M : ℕ := ∑ s ∈ Finset.range t, ∑ a : A, ((substWord θ)^[s] [a]).length
  obtain ⟨s, a, hs⟩ := x.2 0 (M + 1)
  have hlen := hs.length_le
  rw [List.length_ofFn] at hlen
  rcases Nat.lt_or_ge s t with h | h
  · have h1 : ((substWord θ)^[s] [a]).length ≤ ∑ a : A, ((substWord θ)^[s] [a]).length :=
      Finset.single_le_sum (f := fun a => ((substWord θ)^[s] [a]).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h2 : ∑ a : A, ((substWord θ)^[s] [a]).length ≤ M :=
      Finset.single_le_sum (f := fun s => ∑ a : A, ((substWord θ)^[s] [a]).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    omega
  · rw [hnil s a h] at hlen
    simp at hlen

/-- The extended substitution: `* ↦ * a_1 ⋯ a_r`, `a ↦ θ(a)`; the new letter is `none`. -/
noncomputable def extendedSubst : Option A → List (Option A)
  | none => none :: (allLetters A).map some
  | some a => (θ a).map some

/-- The output map: `*` is erased, `a` is coded by the number `ι a`. -/
def extendedOut (ι : A → ℂ) : Option A → List ℂ
  | none => []
  | some a => [ι a]

/-- The concatenation `θ^0(a_1 ⋯ a_r) ⋯ θ^{k-1}(a_1 ⋯ a_r)`. -/
noncomputable def concatWord (k : ℕ) : List A :=
  (List.range k).flatMap fun t => (substWord θ)^[t] (allLetters A)

omit [DecidableEq A] in
theorem concatWord_succ (k : ℕ) :
    concatWord θ (k + 1) = concatWord θ k ++ (substWord θ)^[k] (allLetters A) := by
  simp [concatWord, List.range_succ, List.flatMap_append]

omit [DecidableEq A] in
theorem iterate_extendedSubst_map_some (k : ℕ) (l : List A) :
    (substWord (extendedSubst θ))^[k] (l.map some) = ((substWord θ)^[k] l).map some := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h : substWord (extendedSubst θ) (l.map some) = (substWord θ l).map some := by
      simp only [substWord, List.flatMap_map, List.map_flatMap]
      rfl
    rw [Function.iterate_succ_apply, h, ih, Function.iterate_succ_apply]

omit [DecidableEq A] in
theorem iterate_extendedSubst_none (k : ℕ) :
    (substWord (extendedSubst θ))^[k] [none] = none :: (concatWord θ k).map some := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : substWord (extendedSubst θ) [none] = [none] ++ (allLetters A).map some := by
      simp [substWord, extendedSubst]
    rw [Function.iterate_succ_apply, h, iterate_substWord_append, ih,
      iterate_extendedSubst_map_some, concatWord_succ, List.map_append, List.cons_append]

omit [Fintype A] [DecidableEq A] in
theorem flatMap_extendedOut (ι : A → ℂ) (l : List A) :
    (none :: l.map some).flatMap (extendedOut ι) = l.map ι := by
  rw [List.flatMap_cons]
  show [] ++ _ = _
  rw [List.nil_append, List.flatMap_map]
  exact List.flatMap_pure_eq_map ι l

omit [DecidableEq A] in
theorem le_length_concatWord (hne : ∀ t, (substWord θ)^[t] (allLetters A) ≠ []) (k : ℕ) :
    k ≤ (concatWord θ k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [concatWord_succ, List.length_append]
    have := List.length_pos_iff.mpr (hne k)
    omega

/-- The presentation of `w = θ^0(a_1 ⋯ a_r) θ^1(a_1 ⋯ a_r) ⋯`, letters coded by `ι`. -/
noncomputable def substitutionPresentation (ι : A → ℂ)
    (hne : ∀ t, (substWord θ)^[t] (allLetters A) ≠ []) : MorphicPresentation where
  Letter := Option A
  subst := extendedSubst θ
  out := extendedOut ι
  start := none
  tail := (allLetters A).map some
  subst_start := rfl
  unbounded := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    rw [iterate_extendedSubst_none, flatMap_extendedOut, List.length_map]
    exact le_length_concatWord θ hne k

theorem outWord_substitutionPresentation (ι : A → ℂ)
    (hne : ∀ t, (substWord θ)^[t] (allLetters A) ≠ []) (k : ℕ) :
    (substitutionPresentation θ ι hne).outWord k = (concatWord θ k).map ι := by
  show ((substWord (extendedSubst θ))^[k] [none]).flatMap (extendedOut ι) = _
  rw [iterate_extendedSubst_none, flatMap_extendedOut]

end Word

/-- A finite word that is a factor of some output prefix occurs in the morphic word. -/
theorem exists_occurrence_of_infix (P : MorphicPresentation) {k L : ℕ} {v : Fin L → ℂ}
    (h : List.ofFn v <:+: P.outWord k) : ∃ p : ℕ, ∀ i : Fin L, v i = P.word (p + i) := by
  obtain ⟨l₁, l₂, hl⟩ := h
  refine ⟨l₁.length, fun i => ?_⟩
  have hlen : l₁.length + (i : ℕ) < (P.outWord k).length := by
    rw [← hl]
    simp only [List.length_append, List.length_ofFn]
    omega
  rw [P.word_eq_getD hlen, ← hl, List.append_assoc,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.2),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

/-- `X_θ` is a closed invariant subset of the two-sided subshift of one morphic word, unless it is
empty. -/
theorem exists_embedding_twoSided {A : Type} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (θ : A → List A) (hX : Nonempty (SubstitutionSubshift θ)) :
    ∃ (P : MorphicPresentation) (j : SubstitutionSubshift θ → TwoSided P),
      IsClosedEmbedding j ∧ ∀ x, j (substitutionShift θ x) = twoShift P 1 (j x) := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨x₀⟩ := hX
  let ι : A → ℂ := fun a => ((Fintype.equivFin A a : ℕ) : ℂ)
  have hι : Function.Injective ι := fun a a' h =>
    (Fintype.equivFin A).injective (Fin.ext (Nat.cast_injective h))
  let P := substitutionPresentation θ ι (iterate_letters_ne_nil θ x₀)
  have hmem : ∀ x : SubstitutionSubshift θ, (fun n => ι (x.1 n)) ∈ twoSidedSet P := by
    intro x m L
    obtain ⟨t, a, h⟩ := x.2 m L
    have h1 : List.ofFn (fun i : Fin L => ι (x.1 (m + (i : ℕ)))) <:+: P.outWord (t + 1) := by
      have e : List.ofFn (fun i : Fin L => ι (x.1 (m + (i : ℕ)))) =
          (List.ofFn fun i : Fin L => x.1 (m + (i : ℕ))).map ι := by
        rw [List.map_ofFn]
        rfl
      rw [e, outWord_substitutionPresentation, concatWord_succ]
      exact ((h.trans (iterate_letter_infix θ t a)).trans
        (List.suffix_append _ _).isInfix).map ι
    obtain ⟨p, hp⟩ := exists_occurrence_of_infix P h1
    exact ⟨p, fun i hi => hp ⟨i, hi⟩⟩
  refine ⟨P, fun x => ⟨fun n => ι (x.1 n), hmem x⟩, ?_, fun x => rfl⟩
  refine Continuous.isClosedEmbedding ?_ fun x x' h => ?_
  · exact (continuous_pi fun n => (continuous_of_discreteTopology (f := ι)).comp
      ((continuous_apply n).comp continuous_subtype_val)).subtype_mk _
  · apply Subtype.ext
    funext n
    exact hι (congrFun (congrArg Subtype.val h) n)

end GelfondSarnak.UniqueErgodicModels
