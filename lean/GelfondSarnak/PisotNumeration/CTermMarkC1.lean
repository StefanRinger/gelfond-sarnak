import GelfondSarnak.PisotNumeration.CTermMarkB3

/-!
# Constancy intervals of a convex labelling

Paper, Lemma `c:marker-failure` (3), proof.  If a labelling `f` of `[n₀, n₁)` takes the same
value at `b` whenever it does at `a ≤ b ≤ c` (the labels are high cylinders of a monotone
sequence), then `[n₀, n₁)` splits into at most `#f([n₀, n₁))` intervals of constancy.  And
`δ`-separated reals in an interval of length `ℓ` number at most `ℓ/δ + 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

open Classical in
/-- The next change point after `a` (or `n₁`). -/
def ctermNext {α : Type*} (f : ℕ → α) (n1 a : ℕ) : ℕ :=
  if h : ∃ n, a < n ∧ n < n1 ∧ f n ≠ f a then Nat.find h else n1

/-- The change points from `n₀`. -/
def ctermRuns {α : Type*} (f : ℕ → α) (n0 n1 : ℕ) : ℕ → ℕ
  | 0 => n0
  | i + 1 => ctermNext f n1 (ctermRuns f n0 n1 i)

theorem cterm_le_next {α : Type*} (f : ℕ → α) {n1 a : ℕ} (ha : a ≤ n1) :
    a ≤ ctermNext f n1 a := by
  classical
  unfold ctermNext
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact ha

theorem cterm_next_le {α : Type*} (f : ℕ → α) (n1 a : ℕ) : ctermNext f n1 a ≤ n1 := by
  classical
  unfold ctermNext
  split_ifs with h
  · exact (Nat.find_spec h).2.1.le
  · exact le_rfl

theorem cterm_next_const {α : Type*} (f : ℕ → α) (n1 a : ℕ) :
    ∀ n, a ≤ n → n < ctermNext f n1 a → f n = f a := by
  classical
  intro n han hn
  rcases han.lt_or_eq with h | h
  · unfold ctermNext at hn
    split_ifs at hn with hex
    · have := Nat.find_min hex hn
      push Not at this
      exact this h (lt_of_lt_of_le hn (Nat.find_spec hex).2.1.le)
    · by_contra hne
      exact hex ⟨n, h, hn, hne⟩
  · rw [h]

theorem cterm_next_change {α : Type*} (f : ℕ → α) (n1 a : ℕ) (h : ctermNext f n1 a < n1) :
    f (ctermNext f n1 a) ≠ f a := by
  classical
  unfold ctermNext at h ⊢
  split_ifs at h ⊢ with hex
  · exact (Nat.find_spec hex).2.2
  · exact absurd h (lt_irrefl _)

theorem cterm_runs_le {α : Type*} (f : ℕ → α) {n0 n1 : ℕ} (h01 : n0 ≤ n1) :
    ∀ i, ctermRuns f n0 n1 i ≤ n1
  | 0 => h01
  | i + 1 => cterm_next_le f n1 _

theorem cterm_runs_mono {α : Type*} (f : ℕ → α) {n0 n1 : ℕ} (h01 : n0 ≤ n1) :
    Monotone (ctermRuns f n0 n1) :=
  monotone_nat_of_le_succ fun i => cterm_le_next f (cterm_runs_le f h01 i)

/-- Paper: c:marker-failure (3), proof. A convex labelling of `[n₀, n₁)` is constant on at
most `k = #f([n₀, n₁))` consecutive intervals. -/
theorem cterm_convex_runs {α : Type*} [DecidableEq α] (f : ℕ → α) {n0 n1 : ℕ} (h01 : n0 < n1)
    (hconv : ∀ a b c, n0 ≤ a → a ≤ b → b ≤ c → c < n1 → f a = f c → f b = f a) :
    ∃ (m : ℕ) (a : ℕ → ℕ), m ≤ ((Ico n0 n1).image f).card ∧ Monotone a ∧ a 0 = n0 ∧
      n1 ≤ a m ∧ ∀ i < m, ∀ n ∈ Ico (a i) (a (i + 1)), ∀ n' ∈ Ico (a i) (a (i + 1)),
        f n = f n' := by
  set a := ctermRuns f n0 n1 with ha
  have hle := cterm_runs_le f h01.le
  have hmono := cterm_runs_mono f h01.le
  -- the values at the change points below `n₁` are pairwise distinct
  have hge : ∀ i, n0 ≤ a i := fun i => (hmono (Nat.zero_le i)).trans' le_rfl
  have hdist : ∀ i j, i < j → a j < n1 → f (a i) ≠ f (a j) := by
    intro i j hij hj heq
    have h1 : a (i + 1) ≤ a j := hmono hij
    have h2 : a (i + 1) < n1 := lt_of_le_of_lt h1 hj
    have hc := cterm_next_change f n1 (a i) h2
    exact hc (hconv (a i) (a (i + 1)) (a j) (hge i) (hmono (Nat.le_succ i)) h1 hj heq)
  set k := ((Ico n0 n1).image f).card with hk
  have hak : n1 ≤ a k := by
    by_contra hlt
    push Not at hlt
    have hinj : Set.InjOn (fun i => f (a i)) (range (k + 1) : Set ℕ) := by
      intro i hi j hj hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hdist i j h (lt_of_le_of_lt (hmono (by simp at hj; omega)) hlt) hij
      · exact hdist j i h (lt_of_le_of_lt (hmono (by simp at hi; omega)) hlt) hij.symm
    have hsub : (range (k + 1)).image (fun i => f (a i)) ⊆ (Ico n0 n1).image f := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      refine mem_image.2 ⟨a i, mem_Ico.2 ⟨hge i, ?_⟩, rfl⟩
      exact lt_of_le_of_lt (hmono (by simp at hi; omega)) hlt
    have := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at this
    omega
  refine ⟨k, a, le_rfl, hmono, rfl, hak, fun i _ n hn n' hn' => ?_⟩
  rw [mem_Ico] at hn hn'
  rw [cterm_next_const f n1 (a i) n hn.1 hn.2, cterm_next_const f n1 (a i) n' hn'.1 hn'.2]

/-- `δ`-separated reals in `[A, B]` number at most `(B − A)/δ + 1`. -/
theorem cterm_separated_card {s : Finset ℝ} {A B δ : ℝ} (hδ : 0 < δ) (hAB : A ≤ B)
    (hs : ∀ x ∈ s, A ≤ x ∧ x ≤ B) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y|) :
    (s.card : ℝ) ≤ (B - A) / δ + 1 := by
  set g : ℝ → ℕ := fun x => ⌊(x - A) / δ⌋₊ with hg
  have hinj : Set.InjOn g s := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    have hx' : 0 ≤ (x - A) / δ := div_nonneg (by linarith [(hs x hx).1]) hδ.le
    have hy' : 0 ≤ (y - A) / δ := div_nonneg (by linarith [(hs y hy).1]) hδ.le
    have e1 := Nat.floor_le hx'
    have e2 := Nat.lt_floor_add_one ((x - A) / δ)
    have e3 := Nat.floor_le hy'
    have e4 := Nat.lt_floor_add_one ((y - A) / δ)
    have hxy' : (⌊(x - A) / δ⌋₊ : ℝ) = ⌊(y - A) / δ⌋₊ := by exact_mod_cast hxy
    rw [hxy'] at e1 e2
    have h3 : |(x - A) / δ - (y - A) / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ, sub_sub_sub_cancel_right] at h3
    linarith
  have hsub : s.image g ⊆ range (⌊(B - A) / δ⌋₊ + 1) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (by linarith [(hs x hx).2]) hδ.le
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  have h2 : ((⌊(B - A) / δ⌋₊ + 1 : ℕ) : ℝ) ≤ (B - A) / δ + 1 := by
    push_cast
    linarith [Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ B - A) hδ.le)]
  exact (Nat.cast_le.2 this).trans h2

end GelfondSarnak.PisotNumeration
