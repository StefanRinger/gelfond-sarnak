import GelfondSarnak.Morphic.RecodingPower

/-!
# Return words: a length bound

Paper, proof of d:return-recoding: "List all legal words between successive occurrences of `a`
… The list is finite: … at a fixed depth every active image contains `a`, bounding the number of
active letters between successive `a`'s, and Lemma d:active-gaps bounds their full gaps."

With closed occurrences every active image `σ(y)` contains `a₀`. A legal segment `a₀ v a₀`
(`a₀ ∉ v`) lies in some `σ(w)` with `w` legal; the blocks `σ(z)` strictly inside it belong to
passive letters `z`, the two end blocks to active letters, so at most `K` blocks lie between them
and `|v| + 2 ≤ (K + 2) B` with `B` the largest image length.

* `exists_returnWord_length_le`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Covering a factor of a concatenation by blocks -/

/-- A nonempty initial piece of a concatenation ends inside some block. -/
theorem exists_block_prefix {α β : Type*} (f : α → List β) :
    ∀ (l : List α) (u s : List β), u ≠ [] → u ++ s = l.flatMap f →
      ∃ (m : List α) (x : α) (l₃ : List α) (w : List β),
        l = m ++ x :: l₃ ∧ u = m.flatMap f ++ w ∧ w ≠ [] ∧ w <+: f x := by
  intro l
  induction l with
  | nil =>
    intro u s hu h
    simp only [List.flatMap_nil, List.append_eq_nil_iff] at h
    exact absurd h.1 hu
  | cons x l ih =>
    intro u s hu h
    rw [List.flatMap_cons] at h
    rcases le_or_gt u.length (f x).length with hle | hlt
    · -- `u` ends inside `f x`
      refine ⟨[], x, l, u, by simp, by simp, hu, ?_⟩
      have h1 : u <+: f x ++ l.flatMap f := ⟨s, h⟩
      exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hle
    · -- `u` passes beyond `f x`
      obtain ⟨u₂, hu₂⟩ : ∃ u₂, u = f x ++ u₂ := by
        have h1 : f x <+: u ++ s := ⟨l.flatMap f, h.symm⟩
        have h2 := List.prefix_of_prefix_length_le h1 (List.prefix_append u s) hlt.le
        obtain ⟨t, ht⟩ := h2
        exact ⟨t, ht.symm⟩
      subst hu₂
      have hu₂ne : u₂ ≠ [] := by
        rintro rfl
        simp at hlt
      have h' : u₂ ++ s = l.flatMap f := by
        rw [List.append_assoc] at h
        exact List.append_cancel_left h
      obtain ⟨m, y, l₃, w, hl, hu, hw, hwp⟩ := ih u₂ s hu₂ne h'
      exact ⟨x :: m, y, l₃, w, by simp [hl], by simp [hu], hw, hwp⟩

/-- A factor `a :: v ++ [b]` of a concatenation either lies in one block, or begins in a block
`f x₁`, ends in a block `f x₂`, and the complete blocks of a factor `m` between them lie in `v`. -/
theorem infix_flatMap_cover {α β : Type*} (f : α → List β) :
    ∀ (l : List α) (p : List β) (a b : β) (v s : List β),
      p ++ (a :: v ++ [b]) ++ s = l.flatMap f →
      (∃ x ∈ l, a :: v ++ [b] <:+: f x) ∨
      ∃ (x₁ : α) (m : List α) (x₂ : α), x₁ :: m ++ [x₂] <:+: l ∧ a ∈ f x₁ ∧ b ∈ f x₂ ∧
        m.flatMap f <:+: v ∧
        v.length + 2 ≤ (f x₁).length + (m.flatMap f).length + (f x₂).length := by
  intro l
  induction l with
  | nil =>
    intro p a b v s h
    simp at h
  | cons x l ih =>
    intro p a b v s h
    rw [List.flatMap_cons] at h
    rcases le_or_gt (f x).length p.length with hle | hlt
    · -- the factor starts after `f x`
      obtain ⟨p₀, hp₀⟩ : ∃ p₀, p = f x ++ p₀ := by
        have h1 : f x <+: p ++ (a :: v ++ [b]) ++ s := ⟨l.flatMap f, h.symm⟩
        have h2 : f x <+: p := by
          rw [List.append_assoc] at h1
          exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hle
        obtain ⟨t, ht⟩ := h2
        exact ⟨t, ht.symm⟩
      subst hp₀
      have h' : p₀ ++ (a :: v ++ [b]) ++ s = l.flatMap f := by
        simp only [List.append_assoc] at h ⊢
        exact List.append_cancel_left h
      rcases ih p₀ a b v s h' with ⟨y, hy, hyin⟩ | ⟨x₁, m, x₂, hinf, ha, hb, hm, hlen⟩
      · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hyin⟩
      · exact Or.inr ⟨x₁, m, x₂, hinf.trans (List.infix_cons (List.infix_refl _)) |>.trans
          (List.infix_refl _), ha, hb, hm, hlen⟩
    · -- the factor starts inside `f x`
      rw [List.append_assoc] at h
      rcases List.append_eq_append_iff.mp h with ⟨a', hfx, hrest⟩ | ⟨c', hp, _⟩
      · rcases List.append_eq_append_iff.mp hrest with ⟨a'', ha', _⟩ | ⟨c'', hu, hL⟩
        · -- the factor lies inside `f x`
          refine Or.inl ⟨x, List.mem_cons_self .., ⟨p, a'', ?_⟩⟩
          rw [hfx, ha']
          simp
        · rcases List.eq_nil_or_concat c'' with hc | ⟨w₀, b₀, hc⟩
          · subst hc
            refine Or.inl ⟨x, List.mem_cons_self .., ⟨p, [], ?_⟩⟩
            rw [hfx, hu]
            simp
          · have ha'ne : a' ≠ [] := by
              rintro rfl
              rw [List.append_nil] at hfx
              rw [hfx] at hlt
              exact lt_irrefl _ hlt
            have hc''ne : c'' ≠ [] := by
              rw [hc]
              simp
            obtain ⟨m, y, l₃, w, hl, hc''w, hw, hwp⟩ :=
              exists_block_prefix f l c'' s hc''ne hL.symm
            -- the first block
            obtain ⟨t, rfl⟩ : ∃ t, a' = a :: t := by
              rw [List.cons_append] at hu
              rcases List.cons_eq_append_iff.mp hu with ⟨h0, _⟩ | ⟨t, ht, _⟩
              · exact absurd h0 ha'ne
              · exact ⟨t, ht⟩
            -- the last block
            obtain ⟨w', b', rfl⟩ : ∃ w' b', w = w' ++ [b'] := by
              rcases List.eq_nil_or_concat w with hw0 | ⟨w', b', hw'⟩
              · exact absurd hw0 hw
              · exact ⟨w', b', by rw [hw', List.concat_eq_append]⟩
            have hu' : a :: v ++ [b] = (a :: t ++ m.flatMap f ++ w') ++ [b'] := by
              rw [hu, hc''w]
              simp
            obtain ⟨hv, hbb⟩ := List.append_inj' hu' rfl
            simp only [List.cons_append, List.cons.injEq, true_and] at hv
            simp only [List.cons.injEq, and_true] at hbb
            subst hbb
            refine Or.inr ⟨x, m, y, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hl]
              exact ⟨[], l₃, by simp⟩
            · rw [hfx]
              simp
            · obtain ⟨r, hr⟩ := hwp
              rw [← hr]
              simp
            · rw [hv]
              exact ⟨t, w', by simp⟩
            · have h1 : (f x).length = p.length + (t.length + 1) := by
                rw [hfx]
                simp
              have h2 : (w' ++ [b]).length ≤ (f y).length := hwp.length_le
              rw [hv]
              simp only [List.length_append, List.length_singleton] at h1 h2 ⊢
              omega
      · rw [hp] at hlt
        simp at hlt

namespace MorphicPresentation

variable (D : MorphicPresentation)

omit D in
theorem length_flatMap_le_mul {α β : Type*} (f : α → List β) (l : List α) (B : ℕ)
    (hB : ∀ x, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hB x
    nlinarith

/-- Paper, proof of d:return-recoding: "The list is finite". With closed occurrences and the
gap bound `K` of d:active-gaps, return words `a₀ v` (`a₀ ∉ v`, `a₀ v a₀` legal) have bounded
length. -/
theorem exists_returnWord_length_le (hocc : D.OccurrenceClosed) {a₀ : D.Letter}
    (ha₀ : D.Active a₀ a₀) (K : ℕ)
    (hK : ∀ (a b : D.Letter) (s : List D.Letter), D.Active a₀ a → D.Active a₀ b →
      (∀ x ∈ s, ¬ D.Active a₀ x) → D.Legal a₀ (a :: s ++ [b]) → s.length ≤ K) :
    ∃ N : ℕ, ∀ v : List D.Letter, a₀ ∉ v → D.Legal a₀ (a₀ :: v ++ [a₀]) → v.length ≤ N := by
  set B : ℕ := ∑ x, (D.subst x).length with hBdef
  have hB : ∀ x, (D.subst x).length ≤ B := fun x =>
    Finset.single_le_sum (f := fun x => (D.subst x).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  refine ⟨(K + 2) * B, fun v hv hleg => ?_⟩
  obtain ⟨n, hn⟩ := D.legal_infix_letterIter hocc hleg
  have hinf := hn (n + 1) (Nat.lt_succ_self n) a₀ ha₀
  rw [letterIter_succ'] at hinf
  obtain ⟨p, s, hps⟩ := hinf
  rcases infix_flatMap_cover D.subst _ p a₀ a₀ v s hps with ⟨x, _, hx⟩ |
    ⟨x₁, m, x₂, hinf', h1, h2, hm, hlen⟩
  · have := hx.length_le
    simp only [List.length_append, List.length_cons, List.length_singleton] at this
    have := hB x
    nlinarith
  · have hlegm : D.Legal a₀ (x₁ :: m ++ [x₂]) := ⟨n, a₀, ha₀, hinf'⟩
    have hact : ∀ x ∈ x₁ :: m ++ [x₂], a₀ ∈ D.subst x → D.Active a₀ x := fun x hx hx₀ =>
      ⟨D.reaches_of_mem_legal hlegm hx, (D.reaches_iff_mem_subst hocc).mpr hx₀⟩
    have hx₁ : D.Active a₀ x₁ := hact x₁ (by simp) h1
    have hx₂ : D.Active a₀ x₂ := hact x₂ (by simp) h2
    have hpas : ∀ z ∈ m, ¬ D.Active a₀ z := by
      intro z hz hza
      have : a₀ ∈ m.flatMap D.subst :=
        List.mem_flatMap.mpr ⟨z, hz, D.active_mem_subst hocc ha₀ hza⟩
      exact hv (hm.subset this)
    have hmK := hK x₁ x₂ m hx₁ hx₂ hpas hlegm
    have hfl := length_flatMap_le_mul D.subst m B hB
    have e1 := hB x₁
    have e2 := hB x₂
    have : m.length * B ≤ K * B := Nat.mul_le_mul_right B hmK
    nlinarith

end MorphicPresentation

end

end GelfondSarnak.Morphic
