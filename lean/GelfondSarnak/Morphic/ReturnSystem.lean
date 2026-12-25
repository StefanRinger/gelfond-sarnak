import GelfondSarnak.Morphic.ReturnWords

/-!
# The return-word system

Paper, proof of d:return-recoding, Step 1: "List all legal words between successive occurrences
of `a` … The list is finite … Splitting `σ_D(ι(b))Q` at the occurrences of `a` writes it as
`Q ι(τ₀(b))` for a word `τ₀(b)` of return names … By induction
`σ_D^m(ι(b)) Q_m = Q_m ι(τ₀^m(b))` (d:return-conjugacy)."

Here `σ(a₀) = Q a₀ rest` with `Q` passive. A return word is stored as its tail `v`
(`a₀ ∉ v`, `a₀ v a₀` legal), with `ι(v) = a₀ v`. The splitting of `a₀ rest σ(v) Q` at the letter
`a₀` defines `τ₀(v)`; the conjugacy, the explicit form
`ι(τ₀^m(v)) = a₀ R_m σ^m(v) Q_m` (with `σ^m(a₀) = Q_m a₀ R_m`), and the additive consequences
are proved here.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Filter Topology

noncomputable section

/-! ### Splitting a word at a letter -/

section Split

variable {α : Type*} [DecidableEq α]

theorem not_mem_of_mem_splitOn (a : α) (xs : List α) : ∀ l ∈ xs.splitOn a, a ∉ l := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · simp
      · exact ih l hl
    · rename_i hx
      obtain ⟨h, t, ht⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil a xs)
      rw [ht] at ih ⊢
      simp only [List.modifyHead_cons, List.mem_cons]
      rintro l (rfl | hl)
      · have hxa : x ≠ a := fun e => hx (by simp [e])
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hxa e.symm, ih h (by simp)⟩
      · exact ih l (by simp [hl])

theorem flatMap_cons_eq_intercalate (a : α) :
    ∀ ls : List (List α), ls ≠ [] → ls.flatMap (a :: ·) = a :: [a].intercalate ls := by
  intro ls hls
  induction ls with
  | nil => exact absurd rfl hls
  | cons l ls ih =>
    cases ls with
    | nil => simp
    | cons l' ls =>
      rw [List.flatMap_cons, ih (by simp), List.intercalate_cons_cons]
      simp

theorem flatMap_cons_splitOn (a : α) (xs : List α) :
    (xs.splitOn a).flatMap (a :: ·) = a :: xs := by
  rw [flatMap_cons_eq_intercalate a _ (List.splitOn_ne_nil a xs), List.intercalate_splitOn]

theorem splitOn_of_flatMap (a : α) {ls : List (List α)} (hx : ∀ l ∈ ls, a ∉ l) (hls : ls ≠ [])
    {t : List α} (ht : ls.flatMap (a :: ·) = a :: t) : t.splitOn a = ls := by
  rw [flatMap_cons_eq_intercalate a ls hls, List.cons.injEq] at ht
  rw [← ht.2]
  exact List.splitOn_intercalate a hx hls

theorem mem_splitOn_of_infix (a : α) {u t : List α} (hu : a ∉ u)
    (h : a :: u ++ [a] <:+: a :: t) : u ∈ t.splitOn a := by
  obtain ⟨p, s, h⟩ := h
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.append_assoc, List.singleton_append,
      List.cons.injEq, true_and] at h
    rw [← h, List.splitOn_append_cons_self_of_not_mem hu]
    simp
  | cons x p =>
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.cons.injEq] at h
    rw [← h.2, List.splitOn_append_cons_self, List.splitOn_append_cons_self_of_not_mem hu]
    simp

theorem infix_of_mem_splitOn (a : α) {l t : List α} (hl : l ∈ t.splitOn a) :
    a :: l ++ [a] <:+: a :: t ++ [a] := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hl
  have h1 := flatMap_cons_splitOn a t
  rw [hAB] at h1
  obtain ⟨s, hs⟩ : ∃ s, B.flatMap (a :: ·) ++ [a] = a :: s := by
    cases B with
    | nil => exact ⟨[], rfl⟩
    | cons b B => exact ⟨b ++ B.flatMap (a :: ·) ++ [a], by simp⟩
  refine ⟨A.flatMap (a :: ·), s, ?_⟩
  rw [← h1]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [hs]
  simp

theorem exists_first_mem {a : α} {l : List α} (h : a ∈ l) :
    ∃ s t : List α, l = s ++ a :: t ∧ a ∉ s := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x = a
    · exact ⟨[], l, by simp [hx], by simp⟩
    · have h' : a ∈ l := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm hx
        · exact e
      obtain ⟨s, t, hst, has⟩ := ih h'
      refine ⟨x :: s, t, by simp [hst], ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hx e.symm, has⟩

end Split

theorem infix_flatMap_infix {α β : Type*} {l₁ l₂ : List α} (h : l₁ <:+: l₂) (f : α → List β) :
    l₁.flatMap f <:+: l₂.flatMap f := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨s.flatMap f, t.flatMap f, by simp [List.flatMap_append]⟩

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-! ### Return words and their recoding -/

/-- Return words (stored as tails): `a₀ ∉ v` and `a₀ v a₀` is legal. -/
def retWords (a₀ : D.Letter) : Set (List D.Letter) :=
  {v | a₀ ∉ v ∧ D.Legal a₀ (a₀ :: v ++ [a₀])}

/-- The pieces of `rest σ(v) Q` between occurrences of `a₀`. -/
def retPieces (a₀ : D.Letter) (Q rest v : List D.Letter) : List (List D.Letter) :=
  (rest ++ v.flatMap D.subst ++ Q).splitOn a₀

theorem legal_flatMap_subst {a₀ : D.Letter} {w : List D.Letter} (hw : D.Legal a₀ w) :
    D.Legal a₀ (w.flatMap D.subst) := by
  have h := D.legal_flatMap_letterIter hw 1
  have e : D.letterIter 1 = D.subst := funext D.letterIter_one
  rwa [e] at h

theorem retPieces_mem {a₀ : D.Letter} {Q rest : List D.Letter}
    (hσ : D.subst a₀ = Q ++ a₀ :: rest) {v : List D.Letter} (hv : v ∈ D.retWords a₀) :
    ∀ l ∈ D.retPieces a₀ Q rest v, l ∈ D.retWords a₀ := by
  intro l hl
  refine ⟨not_mem_of_mem_splitOn a₀ _ l hl, ?_⟩
  have h1 := infix_of_mem_splitOn a₀ hl
  have h2 := D.legal_flatMap_subst hv.2
  refine D.legal_of_infix h2 (h1.trans ?_)
  refine ⟨Q, rest, ?_⟩
  simp only [List.flatMap_cons, List.flatMap_append, hσ, List.flatMap_nil, List.append_nil,
    List.cons_append, List.append_assoc, List.nil_append]

variable {D}

/-- The recoding substitution `τ₀` on return words. -/
def retSubst {a₀ : D.Letter} {Q rest : List D.Letter} (hσ : D.subst a₀ = Q ++ a₀ :: rest)
    (v : D.retWords a₀) : List (D.retWords a₀) :=
  (D.retPieces a₀ Q rest v.1).pmap Subtype.mk (D.retPieces_mem hσ v.2)

variable (D) in
/-- The embedding `ι` of words of return names into the source alphabet. -/
def retEmb (a₀ : D.Letter) (w : List (D.retWords a₀)) : List D.Letter :=
  w.flatMap (fun v => a₀ :: v.1)

section Conj

variable {a₀ : D.Letter} {Q rest : List D.Letter} (hσ : D.subst a₀ = Q ++ a₀ :: rest)

theorem map_val_retSubst (v : D.retWords a₀) :
    (retSubst hσ v).map Subtype.val = D.retPieces a₀ Q rest v.1 := by
  rw [retSubst, List.map_pmap]
  exact List.pmap_eq_self.mpr (fun _ _ => rfl)

theorem retEmb_append (w₁ w₂ : List (D.retWords a₀)) :
    D.retEmb a₀ (w₁ ++ w₂) = D.retEmb a₀ w₁ ++ D.retEmb a₀ w₂ := by
  simp [retEmb, List.flatMap_append]

theorem retEmb_eq_map (w : List (D.retWords a₀)) :
    D.retEmb a₀ w = (w.map Subtype.val).flatMap (a₀ :: ·) := by
  rw [retEmb, List.flatMap_map]

theorem retEmb_retSubst (v : D.retWords a₀) :
    D.retEmb a₀ (retSubst hσ v) = a₀ :: (rest ++ v.1.flatMap D.subst ++ Q) := by
  rw [retEmb_eq_map, map_val_retSubst, retPieces, flatMap_cons_splitOn]

theorem conj_one (v : D.retWords a₀) :
    (a₀ :: v.1).flatMap D.subst ++ Q = Q ++ D.retEmb a₀ (retSubst hσ v) := by
  rw [retEmb_retSubst, List.flatMap_cons, hσ]
  simp

theorem conj_word (w : List (D.retWords a₀)) :
    (D.retEmb a₀ w).flatMap D.subst ++ Q =
      Q ++ D.retEmb a₀ (w.flatMap (retSubst hσ)) := by
  induction w with
  | nil => simp [retEmb]
  | cons v w ih =>
    have e : D.retEmb a₀ (v :: w) = (a₀ :: v.1) ++ D.retEmb a₀ w := by simp [retEmb]
    rw [e, List.flatMap_append, List.append_assoc, ih, ← List.append_assoc, conj_one hσ,
      List.flatMap_cons, retEmb_append, List.append_assoc]

variable (Q rest) in
/-- `Q_m`: `Q_0 = []`, `Q_{m+1} = σ(Q_m) Q`. -/
def retQ : ℕ → List D.Letter
  | 0 => []
  | n + 1 => (retQ n).flatMap D.subst ++ Q

variable (Q rest) in
/-- `R_m`: `R_0 = []`, `R_{m+1} = rest σ(R_m)`. -/
def retR : ℕ → List D.Letter
  | 0 => []
  | n + 1 => rest ++ (retR n).flatMap D.subst

/-- (d:return-conjugacy) `σ^m(ι(w)) Q_m = Q_m ι(τ₀^m(w))`. -/
theorem conj_iter (n : ℕ) (w : List (D.retWords a₀)) :
    (substWord D.subst)^[n] (D.retEmb a₀ w) ++ retQ (D := D) Q n =
      retQ (D := D) Q n ++ D.retEmb a₀ ((substWord (retSubst hσ))^[n] w) := by
  induction n with
  | zero => simp [retQ]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', retQ]
    simp only [substWord]
    rw [← List.append_assoc, ← List.flatMap_append, ih, List.flatMap_append, List.append_assoc,
      conj_word hσ, List.append_assoc]

include hσ in
theorem iter_a₀ (n : ℕ) :
    (substWord D.subst)^[n] [a₀] = retQ (D := D) Q n ++ a₀ :: retR (D := D) rest n := by
  induction n with
  | zero => simp [retQ, retR]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, retQ, retR]
    simp only [substWord, List.flatMap_append, List.flatMap_cons, hσ, List.append_assoc,
      List.cons_append]

/-- The explicit form `ι(τ₀^m(v)) = a₀ R_m σ^m(v) Q_m`. -/
theorem retEmb_iter (n : ℕ) (u : D.retWords a₀) :
    D.retEmb a₀ ((substWord (retSubst hσ))^[n] [u]) =
      a₀ :: (retR (D := D) rest n ++ (substWord D.subst)^[n] u.1 ++ retQ (D := D) Q n) := by
  have h := conj_iter hσ n [u]
  have e : D.retEmb a₀ [u] = [a₀] ++ u.1 := by simp [retEmb]
  rw [e, iterate_substWord_append, iter_a₀ hσ n] at h
  have h' : retQ (D := D) Q n ++ (a₀ :: (retR (D := D) rest n ++
      (substWord D.subst)^[n] u.1 ++ retQ (D := D) Q n)) =
      retQ (D := D) Q n ++ D.retEmb a₀ ((substWord (retSubst hσ))^[n] [u]) := by
    rw [← h]
    simp
  exact (List.append_cancel_left h').symm

/-- Additive consequence of the conjugacy: `ι(τ₀^m(w))` and `σ^m(ι(w))` have the same letter
sums. -/
theorem sum_retEmb_iter {M : Type*} [AddCancelCommMonoid M] (g : D.Letter → M) (n : ℕ)
    (w : List (D.retWords a₀)) :
    ((D.retEmb a₀ ((substWord (retSubst hσ))^[n] w)).map g).sum =
      (((substWord D.subst)^[n] (D.retEmb a₀ w)).map g).sum := by
  have h := congrArg (fun l => (l.map g).sum) (conj_iter hσ n w)
  simp only [List.map_append, List.sum_append] at h
  rw [add_comm] at h
  exact (add_left_cancel h).symm

end Conj

end MorphicPresentation

end

end GelfondSarnak.Morphic
