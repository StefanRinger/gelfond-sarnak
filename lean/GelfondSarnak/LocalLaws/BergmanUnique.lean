import GelfondSarnak.LocalLaws.BergmanTrim

/-!
# Uniqueness of paths with a given input word (Section `cllt:bgtrans`)

Paper, `pisot-laws.tex`, Section `cllt:bgtrans`: "Any two fixed states have at most one path
with a given input word. In particular a fixed entry of a word matrix, weighted by `e(θ)` to the
path cost, has modulus at most one."

Certificate: the set `bgDivW` of ordered pairs of distinct states of `D` (by index in `bgDList`)
reached by two paths with the same input after their first divergence. It contains all first
divergences, is closed under steps with a common input letter, and avoids the diagonal (kernel
check `bgCheckDivW`). Hence two paths with the same input that diverge never meet again.

Main results: `bgTransUnique_holds : BgTransUniqueStatement`,
`bgEntryBound_holds : BgEntryBoundStatement`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration

/-- The index of a state in `bgDList`. -/
def bgDIdx (s : BgState) : ℕ := bgDList.idxOf s

/-- The four output pairs `(p, r)`. -/
def bgOutPairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem bg_mem_outPairs (x : Bool × Bool) : x ∈ bgOutPairs := by
  obtain ⟨p, r⟩ := x; cases p <;> cases r <;> simp [bgOutPairs]

/-- The divergence pairs (generated). -/
def bgDivW : List (ℕ × ℕ) :=
  [(0, 6), (0, 11), (2, 8), (4, 10), (6, 0), (7, 11), (8, 2), (10, 4), (11, 0), (11, 7), (15, 18),
    (18, 15), (20, 27), (21, 22), (22, 21), (22, 31), (23, 32), (26, 30), (27, 20), (28, 34),
    (30, 26), (31, 22), (32, 23), (34, 28), (37, 41), (39, 42), (39, 44), (40, 45), (41, 37),
    (42, 39), (44, 39), (45, 40)]

/-- First divergences lie in `bgDivW`; `bgDivW` is closed and off the diagonal. -/
def bgCheckDivW : Bool :=
  (bgDList.all fun s => [false, true].all fun z => bgOutPairs.all fun o₁ => bgOutPairs.all fun o₂ =>
      decide (o₁ = o₂) ||
        match bgDStep s z o₁.1 o₁.2, bgDStep s z o₂.1 o₂.2 with
        | some m₁, some m₂ => bgDivW.elem (bgDIdx m₁, bgDIdx m₂)
        | _, _ => true) &&
    bgDivW.all fun ab => decide (ab.1 ≠ ab.2) && decide (ab.1 < 46) && decide (ab.2 < 46) &&
      [false, true].all fun z => bgOutPairs.all fun o₁ => bgOutPairs.all fun o₂ =>
        match bgDStep (bgDList.getD ab.1 bgZero) z o₁.1 o₁.2,
            bgDStep (bgDList.getD ab.2 bgZero) z o₂.1 o₂.2 with
        | some m₁, some m₂ => bgDivW.elem (bgDIdx m₁, bgDIdx m₂)
        | _, _ => true

theorem bgCheckDivW_eq : bgCheckDivW = true := by decide +kernel

theorem bg_getD_idx {s : BgState} (hs : s ∈ bgDList) : bgDList.getD (bgDIdx s) bgZero = s := by
  unfold bgDIdx
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hs)]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 hs)

theorem bg_mem_bool (z : Bool) : z ∈ [false, true] := by cases z <;> simp

/-- The divergence relation on states of `D`. -/
def BgDivRel (a b : BgState) : Prop := (bgDIdx a, bgDIdx b) ∈ bgDivW

theorem bgDivW_first {s m₁ m₂ : BgState} (hs : s ∈ bgDList) {z p₁ r₁ p₂ r₂ : Bool}
    (hne : (p₁, r₁) ≠ (p₂, r₂)) (h₁ : bgDStep s z p₁ r₁ = some m₁)
    (h₂ : bgDStep s z p₂ r₂ = some m₂) : BgDivRel m₁ m₂ := by
  have h := bgCheckDivW_eq
  unfold bgCheckDivW at h
  rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
    h.1 s hs) z (bg_mem_bool z)) (p₁, r₁) (bg_mem_outPairs _)) (p₂, r₂) (bg_mem_outPairs _)
  rw [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hne
  · simp only [h₁, h₂, List.elem_eq_mem, decide_eq_true_eq] at h1
    exact h1

theorem bgDivW_closed {a b m₁ m₂ : BgState} (ha : a ∈ bgDList) (hb : b ∈ bgDList) (hab : BgDivRel a b)
    {z p₁ r₁ p₂ r₂ : Bool} (h₁ : bgDStep a z p₁ r₁ = some m₁)
    (h₂ : bgDStep b z p₂ r₂ = some m₂) : BgDivRel m₁ m₂ := by
  have h := bgCheckDivW_eq
  unfold bgCheckDivW at h
  rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 h.2 _ hab
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨-, -⟩, -⟩, h2⟩ := h1
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 z (bg_mem_bool z))
    (p₁, r₁) (bg_mem_outPairs _)) (p₂, r₂) (bg_mem_outPairs _)
  simp only [bg_getD_idx ha, bg_getD_idx hb, h₁, h₂, List.elem_eq_mem, decide_eq_true_eq] at h3
  exact h3

theorem bgDivW_ne {a b : BgState} (hab : BgDivRel a b) : a ≠ b := by
  intro h
  subst h
  have h := bgCheckDivW_eq
  unfold bgCheckDivW at h
  rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 h.2 _ hab
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1.1.1 rfl

/-- A step from a state of `D` that ends, along a further run, in `D` stays in `D`. -/
theorem bg_step_mem_D {a a₁ s' : BgState} (ha : a ∈ bgDList) {z p r : Bool}
    (h : bgStep a z p r = some a₁) {w : List (Bool × Bool × Bool)} (hw : bgRun a₁ w = some s')
    (hs' : s' ∈ bgDList) : a₁ ∈ bgDList := by
  rw [bg_mem_D_iff] at ha hs' ⊢
  refine ⟨bgReachable_step ha.1 h, ?_⟩
  obtain ⟨w', t, d0, hw', ht⟩ := hs'.2
  refine ⟨w ++ w', t, d0, ?_, ht⟩
  rw [bgRun_append, hw]
  exact hw'

theorem bgDStep_of_step {a a₁ : BgState} {z p r : Bool} (h : bgStep a z p r = some a₁)
    (h₁ : a₁ ∈ bgDList) : bgDStep a z p r = some a₁ := by
  unfold bgDStep
  rw [h]
  simp [h₁]

theorem bgDStep_spec {s m : BgState} {z p r : Bool} (h : bgDStep s z p r = some m) :
    bgStep s z p r = some m ∧ m ∈ bgDList := by
  unfold bgDStep at h
  cases hst : bgStep s z p r with
  | none => rw [hst] at h; simp at h
  | some m' =>
    rw [hst] at h
    simp only at h
    by_cases hm : m' ∈ bgDList
    · rw [if_pos hm] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hm⟩
    · rw [if_neg hm] at h; simp at h

theorem bg_unique_aux : ∀ (zs : List Bool) (pr pr' : List (Bool × Bool)) (a b s' : BgState),
    a ∈ bgDList → b ∈ bgDList → s' ∈ bgDList → pr.length = zs.length → pr'.length = zs.length →
    bgRun a (List.zip zs pr) = some s' → bgRun b (List.zip zs pr') = some s' →
    ¬ BgDivRel a b ∧ (a = b → pr = pr') := by
  intro zs
  induction zs with
  | nil =>
    intro pr pr' a b s' ha hb hs' hl hl' h h'
    rw [List.length_nil, List.length_eq_zero_iff] at hl hl'
    subst hl hl'
    simp only [List.zip_nil_right, bgRun, Option.some.injEq] at h h'
    subst h h'
    exact ⟨fun hw => bgDivW_ne hw rfl, fun _ => rfl⟩
  | cons z zs ih =>
    intro pr pr' a b s' ha hb hs' hl hl' h h'
    rcases pr with _ | ⟨⟨p, r⟩, pr⟩
    · simp at hl
    rcases pr' with _ | ⟨⟨p', r'⟩, pr'⟩
    · simp at hl'
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hl'
    simp only [List.zip_cons_cons] at h h'
    rw [bgRun_cons] at h h'
    cases h1 : bgStep a z p r with
    | none => rw [h1] at h; simp at h
    | some a₁ =>
    cases h2 : bgStep b z p' r' with
    | none => rw [h2] at h'; simp at h'
    | some b₁ =>
    rw [h1] at h
    rw [h2] at h'
    simp only [Option.bind_some] at h h'
    have ha₁ := bg_step_mem_D ha h1 h hs'
    have hb₁ := bg_step_mem_D hb h2 h' hs'
    have hd₁ := bgDStep_of_step h1 ha₁
    have hd₂ := bgDStep_of_step h2 hb₁
    have IH := ih pr pr' a₁ b₁ s' ha₁ hb₁ hs' hl hl' h h'
    refine ⟨fun hw => IH.1 (bgDivW_closed ha hb hw hd₁ hd₂), fun hab => ?_⟩
    subst hab
    by_cases hpr : (p, r) = (p', r')
    · simp only [Prod.mk.injEq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      rw [h1] at h2
      simp only [Option.some.injEq] at h2
      subst h2
      rw [IH.2 rfl]
    · exact absurd (bgDivW_first ha hpr hd₁ hd₂) IH.1

/-- Paper: `cllt:bgtrans`, "Any two fixed states have at most one path with a given input
word." -/
theorem bgTransUnique_holds : BgTransUniqueStatement := by
  intro s hs s' hs' zs pr pr' hl hl' h h'
  exact (bg_unique_aux zs pr pr' s s s' hs hs hs' hl hl' h h').2 rfl

/-! ## Word-matrix entries -/

theorem bgDRun_run : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState),
    bgDRun s w = some s' → bgRun s w = some s' ∧ s' ∈ bgDList ∨ (w = [] ∧ s = s') := by
  intro w
  induction w with
  | nil => intro s s' h; simp only [bgDRun, Option.some.injEq] at h; exact Or.inr ⟨rfl, h⟩
  | cons x w ih =>
    intro s s' h
    obtain ⟨z, p, r⟩ := x
    simp only [bgDRun] at h
    cases hd : bgDStep s z p r with
    | none => rw [hd] at h; simp at h
    | some m =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      obtain ⟨hst, hm⟩ := bgDStep_spec hd
      left
      rcases ih m s' h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
      · exact ⟨by rw [bgRun_cons, hst]; exact h1, h2⟩
      · exact ⟨by rw [bgRun_cons, hst]; rfl, hm⟩

/-- A nonzero entry has a path. -/
theorem bgWordEntry_ne_zero (θ : ℝ) : ∀ (zs : List Bool) (s s' : BgState),
    bgWordEntry θ s s' zs ≠ 0 →
      ∃ pr : List (Bool × Bool), pr.length = zs.length ∧ bgDRun s (List.zip zs pr) = some s' := by
  intro zs
  induction zs with
  | nil =>
    intro s s' h
    unfold bgWordEntry at h
    split_ifs at h with hss
    · exact ⟨[], rfl, by simp [bgDRun, hss]⟩
    · exact absurd rfl h
  | cons z zs ih =>
    intro s s' h
    unfold bgWordEntry at h
    have : ∃ p r : Bool, (match bgDStep s z p r with
        | some m => eR (θ * ((bgBit p + bgBit r : ℤ) : ℝ)) * bgWordEntry θ m s' zs
        | none => 0) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply h
      exact Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun r _ => hc p r))
    obtain ⟨p, r, hpr⟩ := this
    cases hd : bgDStep s z p r with
    | none => rw [hd] at hpr; exact absurd rfl hpr
    | some m =>
      rw [hd] at hpr
      simp only at hpr
      have hm : bgWordEntry θ m s' zs ≠ 0 := fun h0 => hpr (by rw [h0, mul_zero])
      obtain ⟨pr, hl, hr⟩ := ih m s' hm
      refine ⟨(p, r) :: pr, by simp [hl], ?_⟩
      simp only [List.zip_cons_cons, bgDRun, hd, Option.bind_some]
      exact hr

theorem bg_norm_eR' (x : ℝ) : ‖eR x‖ = 1 := by
  unfold eR
  rw [show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Paper: `cllt:bgtrans`, "a fixed entry of a word matrix, weighted by `e(θ)` to the path
cost, has modulus at most one". -/
theorem bgEntryBound_holds : BgEntryBoundStatement := by
  intro θ s s' zs hs
  induction zs generalizing s with
  | nil =>
    unfold bgWordEntry
    split_ifs <;> simp
  | cons z zs ih =>
    unfold bgWordEntry
    -- at most one branch is nonzero
    set F : Bool → Bool → ℂ := fun p r => match bgDStep s z p r with
      | some m => eR (θ * ((bgBit p + bgBit r : ℤ) : ℝ)) * bgWordEntry θ m s' zs
      | none => 0 with hF
    have hbranch : ∀ p r, F p r ≠ 0 → ∃ m, bgDStep s z p r = some m ∧ m ∈ bgDList ∧
        ∃ pr : List (Bool × Bool), pr.length = zs.length ∧
          bgDRun m (List.zip zs pr) = some s' := by
      intro p r h
      simp only [hF] at h
      cases hd : bgDStep s z p r with
      | none => rw [hd] at h; exact absurd rfl h
      | some m =>
        rw [hd] at h
        simp only at h
        have hm : bgWordEntry θ m s' zs ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
        have hmD : m ∈ bgDList := (bgDStep_spec hd).2
        exact ⟨m, rfl, hmD, bgWordEntry_ne_zero θ zs m s' hm⟩
    have hnorm : ∀ p r, ‖F p r‖ ≤ 1 := by
      intro p r
      simp only [hF]
      cases hd : bgDStep s z p r with
      | none => simp
      | some m =>
        simp only
        rw [norm_mul, bg_norm_eR', one_mul]
        have hmD : m ∈ bgDList := (bgDStep_spec hd).2
        exact ih m hmD
    -- two nonzero branches would give two paths
    have huniq : ∀ p r p' r', F p r ≠ 0 → F p' r' ≠ 0 → (p, r) = (p', r') := by
      intro p r p' r' h1 h2
      obtain ⟨m, hd, hmD, pr, hl, hr⟩ := hbranch p r h1
      obtain ⟨m', hd', hmD', pr', hl', hr'⟩ := hbranch p' r' h2
      by_contra hne
      -- the two full paths from `s`
      have hrun : ∀ (q t : Bool) (n : BgState) (qr : List (Bool × Bool)), bgDStep s z q t = some n →
          bgDRun n (List.zip zs qr) = some s' → bgDRun s (List.zip (z :: zs) ((q, t) :: qr)) =
            some s' := by
        intro q t n qr h3 h4
        simp only [List.zip_cons_cons, bgDRun, h3, Option.bind_some]
        exact h4
      have e1 := bgDRun_run _ _ _ (hrun p r m pr hd hr)
      have e2 := bgDRun_run _ _ _ (hrun p' r' m' pr' hd' hr')
      rcases e1 with ⟨e1, hs'D⟩ | ⟨e1, -⟩
      · rcases e2 with ⟨e2, -⟩ | ⟨e2, -⟩
        · have := bgTransUnique_holds s hs s' hs'D (z :: zs) ((p, r) :: pr) ((p', r') :: pr')
            (by simp [hl]) (by simp [hl']) e1 e2
          simp only [List.cons.injEq] at this
          exact hne this.1
        · simp at e2
      · simp at e1
    -- the sum has at most one nonzero term
    change ‖∑ p : Bool, ∑ r : Bool, F p r‖ ≤ 1
    rw [← Fintype.sum_prod_type' (fun p r => F p r)]
    by_cases hex : ∃ x : Bool × Bool, F x.1 x.2 ≠ 0
    · obtain ⟨x₀, hx₀⟩ := hex
      rw [Finset.sum_eq_single x₀ (fun x _ hx => by
        by_contra hc
        exact hx (huniq x.1 x.2 x₀.1 x₀.2 hc hx₀)) (fun h => absurd (Finset.mem_univ x₀) h)]
      exact hnorm _ _
    · push Not at hex
      rw [Finset.sum_eq_zero (fun x _ => hex x), norm_zero]
      exact zero_le_one

end GelfondSarnak.LocalLaws
