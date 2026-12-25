import GelfondSarnak.PisotNumeration.CQuadFinite

/-!
# Legal words for positive norm (Lemma `c:quadratic-finiteness`)

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness`: for `σ = 1`, `A = ⌊β⌋ = a − 1`,
`c = β − A = 1 − β^{−1}`, "a finite word, padded by zeros, is legal exactly when there is no
factor `A(A − 1)^jA`, `j ≥ 0`, when read from high to low. The two cap lengths are `1, c`."
Proof: "choosing its largest digit `A` leaves a remainder in `[0, c)` [...] `βc = (A − 1) + c`:
the digit `A − 1` keeps the restricted cap, whereas any smaller digit resets it. [...]
Conversely, reading a finite permitted continuation backwards from zero gives strict membership
in its required interval."

* `cqRst A f l`: the cut below the place `l` is restricted (the digits at `l, l+1, …` read
  upwards are `(A − 1)^j A`); `cqLegal A f`: digits `≤ A` and no factor `A(A − 1)^jA`;
* `cq_greedy_cap`, `cq_greedy_legal`: greedy digit strings are legal, with remainders `< c` at
  restricted cuts;
* `cq_greedy_below`: if the digits below a cut do not start with `(A − 1)^jA`, the remainder
  there is `< c` (comparison with `c = .(A−1)^∞`);
* `cq_legal_tails`: tails of finite legal strings lie in `[0, 1)`, and in `[0, c)` at restricted
  cuts;
* `cq_legal_reflect`: the forbidden factors are palindromes, so reversal preserves legality.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- The cut below the place `l` is restricted: `f(l + i) = A − 1` for `i < j` and
`f(l + j) = A`. -/
def cqRst (A : ℕ) (f : ℤ → ℕ) (l : ℤ) : Prop :=
  ∃ j : ℕ, (∀ i : ℕ, i < j → f (l + i) = A - 1) ∧ f (l + j) = A

/-- The digits below the cut at `l` start with `(A − 1)^jA` (read downwards). -/
def cqBelowRst (A : ℕ) (f : ℤ → ℕ) (l : ℤ) : Prop :=
  ∃ j : ℕ, (∀ i : ℕ, i < j → f (l - 1 - i) = A - 1) ∧ f (l - 1 - j) = A

/-- Paper: c:quadratic-finiteness. A legal digit string for positive norm: digits `≤ A` and
no factor `A(A − 1)^jA`. -/
def cqLegal (A : ℕ) (f : ℤ → ℕ) : Prop :=
  (∀ i, f i ≤ A) ∧ ∀ p, f p = A → ¬ cqRst A f (p + 1)

namespace CQuadData

variable (q : CQuadData)

/-- `A = ⌊β⌋`. -/
def A : ℕ := (q.a - 1).toNat

/-- The restricted cap `c = β − A`. -/
def cap : ℝ := q.β - q.A

theorem pos_facts (h : q.σ = 1) :
    ((q.A : ℕ) : ℝ) = q.a - 1 ∧ 2 ≤ q.A ∧ ⌊q.β⌋₊ = q.A ∧ 0 < q.cap ∧ q.cap < 1 ∧
      q.β * q.cap = ((q.A - 1 : ℕ) : ℝ) + q.cap ∧ (q.A : ℝ) + q.cap = q.β ∧
      (((q.A - 1 : ℕ) : ℕ) : ℝ) = q.A - 1 := by
  obtain ⟨ha3, hb1, hb2, hg0, hg1, -⟩ := q.pos_range h
  have hA : ((q.A : ℕ) : ℝ) = q.a - 1 := by
    unfold A
    have : (0 : ℤ) ≤ q.a - 1 := by omega
    rw [show ((q.a - 1).toNat : ℝ) = (((q.a - 1).toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg this]
    push_cast; ring
  have hA2 : 2 ≤ q.A := by unfold A; omega
  have hA1 : (((q.A - 1 : ℕ) : ℕ) : ℝ) = q.A - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hc : q.cap = q.β - (q.a - 1) := by unfold cap; rw [hA]
  have hsq := q.sq_eq
  rw [h] at hsq
  refine ⟨hA, hA2, ?_, by rw [hc]; linarith, by rw [hc]; linarith, ?_, by rw [hc, hA]; ring, hA1⟩
  · rw [Nat.floor_eq_iff (by linarith), hA]; constructor <;> linarith
  · rw [hA1, hc, hA]; push_cast at hsq; nlinarith

section Greedy

variable {q}

/-- Greedy remainders at restricted cuts are `< c` ("the digit `A − 1` keeps the restricted
cap"). -/
theorem cq_greedy_cap (h : q.σ = 1) {x : ℝ} (hx : 0 ≤ x) :
    ∀ (j : ℕ) (l : ℤ), (∀ i : ℕ, i < j → cqDig q.β x (l + i) = q.A - 1) →
      cqDig q.β x (l + j) = q.A → cqRem q.β x l < q.cap := by
  obtain ⟨hA, hA2, -, hc0, hc1, hβc, hAc, hA1⟩ := q.pos_facts h
  have hβ := q.one_lt
  intro j
  induction j with
  | zero =>
    intro l _ hA'
    have hs := cqRem_succ hβ hx l
    have hm := cqRem_mem hβ hx (l + 1)
    rw [Nat.cast_zero, add_zero] at hA'
    rw [hA'] at hs
    nlinarith
  | succ j ih =>
    intro l hlow htop
    have h1 := ih (l + 1) (fun i hi => by
      have := hlow (i + 1) (by omega); rwa [show l + ((i + 1 : ℕ) : ℤ) = l + 1 + i by
        push_cast; ring] at this) (by rwa [show l + ((j + 1 : ℕ) : ℤ) = l + 1 + j by
        push_cast; ring] at htop)
    have h0 := hlow 0 (by omega)
    rw [Nat.cast_zero, add_zero] at h0
    have hs := cqRem_succ hβ hx l
    rw [h0, hA1] at hs
    nlinarith

/-- Paper: c:quadratic-finiteness. Greedy digit strings are legal. -/
theorem cq_greedy_legal (h : q.σ = 1) {x : ℝ} (hx : 0 ≤ x) : cqLegal q.A (cqDig q.β x) := by
  obtain ⟨hA, hA2, hfl, hc0, hc1, hβc, hAc, hA1⟩ := q.pos_facts h
  have hβ := q.one_lt
  refine ⟨fun i => hfl ▸ cqDig_le hβ hx i, fun p hp ⟨j, hj1, hj2⟩ => ?_⟩
  have hcap := cq_greedy_cap h hx j (p + 1) hj1 hj2
  have hlt : q.β * cqRem q.β x (p + 1) < q.A := by
    have : q.β * cqRem q.β x (p + 1) < q.β * q.cap := mul_lt_mul_of_pos_left hcap q.beta_pos
    rw [hβc, hA1] at this; linarith
  have : cqDig q.β x p < q.A := by
    unfold cqDig
    rw [Nat.floor_lt (mul_nonneg q.beta_pos.le (cqRem_mem hβ hx _).1)]
    exact hlt
  omega

/-- Paper: c:quadratic-finiteness. For a finite greedy expansion, if the digits below the cut
at `l` do not start with `(A − 1)^jA`, then `r_l < c`. -/
theorem cq_greedy_below (h : q.σ = 1) {x : ℝ} (hx : 0 ≤ x) {m : ℤ}
    (hfin : ∀ l, l ≤ m → cqRem q.β x l = 0) :
    ∀ l : ℤ, ¬ cqBelowRst q.A (cqDig q.β x) l → cqRem q.β x l < q.cap := by
  obtain ⟨hA, hA2, -, hc0, hc1, hβc, hAc, hA1⟩ := q.pos_facts h
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have key : ∀ k : ℕ, ∀ l, l ≤ m + k → ¬ cqBelowRst q.A (cqDig q.β x) l →
      cqRem q.β x l < q.cap := by
    intro k
    induction k with
    | zero => intro l hl _; rw [hfin l (by simpa using hl)]; exact hc0
    | succ k ih =>
      intro l hl hnot
      by_cases hlm : l ≤ m + k
      · exact ih l hlm hnot
      have hl' : l = (l - 1) + 1 := by ring
      have hs := cqRem_succ hβ hx (l - 1)
      rw [← hl'] at hs
      have hm := cqRem_mem hβ hx (l - 1)
      have hneA : cqDig q.β x (l - 1) ≠ q.A := fun hA' =>
        hnot ⟨0, fun i hi => absurd hi (by omega), by simpa using hA'⟩
      have hle := (cq_greedy_legal h hx).1 (l - 1)
      by_cases hd : cqDig q.β x (l - 1) = q.A - 1
      · have hnot' : ¬ cqBelowRst q.A (cqDig q.β x) (l - 1) := by
          rintro ⟨j, hj1, hj2⟩
          refine hnot ⟨j + 1, fun i hi => ?_, ?_⟩
          · rcases Nat.eq_zero_or_pos i with hi0 | hi0
            · subst hi0; simpa using hd
            · have := hj1 (i - 1) (by omega)
              rwa [show l - 1 - 1 - ((i - 1 : ℕ) : ℤ) = l - 1 - i by
                rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
          · rwa [show l - 1 - ((j + 1 : ℕ) : ℤ) = l - 1 - 1 - j by push_cast; ring]
        have h1 := ih (l - 1) (by omega) hnot'
        rw [hd, hA1] at hs
        have : q.β * cqRem q.β x l < q.β * q.cap := by rw [hs, hβc, hA1]; linarith
        exact lt_of_mul_lt_mul_left this hb0.le
      · have hd2 : cqDig q.β x (l - 1) + 2 ≤ q.A := by omega
        have hd2' : (cqDig q.β x (l - 1) : ℝ) + 2 ≤ q.A := by exact_mod_cast hd2
        have : q.β * cqRem q.β x l < q.β * q.cap := by rw [hs, hβc, hA1]; linarith
        exact lt_of_mul_lt_mul_left this hb0.le
  intro l hnot
  exact key (l - m).toNat l (by omega) hnot

end Greedy

/-! ### Finite legal strings have tails in `[0, 1)` -/

section Legal

variable {q}

/-- Paper: c:quadratic-finiteness ("reading a finite permitted continuation backwards from zero
gives strict membership in its required interval"). For a legal string supported above `lo`,
every tail is `< 1`, and `< c` at restricted cuts. -/
theorem cq_legal_tails (h : q.σ = 1) (f : ℤ → ℕ) (hf : cqLegal q.A f) (lo : ℤ) :
    ∀ k : ℕ, cqTail q.β f lo (lo + k) < 1 ∧
      (cqRst q.A f (lo + k) → cqTail q.β f lo (lo + k) < q.cap) := by
  obtain ⟨hA, hA2, -, hc0, hc1, hβc, hAc, hA1⟩ := q.pos_facts h
  have hb0 := q.beta_pos
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero, cqTail_lo]
    exact ⟨one_pos, fun _ => hc0⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set l := lo + (k : ℤ) with hl
    have e : lo + ((k + 1 : ℕ) : ℤ) = l + 1 := by rw [hl]; push_cast; ring
    rw [e]
    have hs := cqTail_succ hb0 f (show lo ≤ l by omega)
    have h0 : 0 ≤ cqTail q.β f lo l := by unfold cqTail; positivity
    have hfA := hf.1 l
    have hfA' : (f l : ℝ) ≤ q.A := by exact_mod_cast hfA
    -- the restricted case
    have hrst : cqRst q.A f (l + 1) → cqTail q.β f lo (l + 1) < q.cap := by
      intro hR
      have hne : f l ≠ q.A := fun hA' => hf.2 l hA' hR
      by_cases hd : f l = q.A - 1
      · have hR' : cqRst q.A f l := by
          obtain ⟨j, hj1, hj2⟩ := hR
          refine ⟨j + 1, fun i hi => ?_, ?_⟩
          · rcases Nat.eq_zero_or_pos i with hi0 | hi0
            · subst hi0; simpa using hd
            · have := hj1 (i - 1) (by omega)
              rwa [show l + 1 + ((i - 1 : ℕ) : ℤ) = l + i by
                rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
          · rwa [show l + ((j + 1 : ℕ) : ℤ) = l + 1 + j by push_cast; ring]
        have h1 := ih2 hR'
        rw [hd, hA1] at hs
        have : q.β * cqTail q.β f lo (l + 1) < q.β * q.cap := by rw [hs, hβc, hA1]; linarith
        exact lt_of_mul_lt_mul_left this hb0.le
      · have hd2 : f l + 2 ≤ q.A := by omega
        have hd2' : (f l : ℝ) + 2 ≤ q.A := by exact_mod_cast hd2
        have : q.β * cqTail q.β f lo (l + 1) < q.β * q.cap := by rw [hs, hβc, hA1]; linarith
        exact lt_of_mul_lt_mul_left this hb0.le
    refine ⟨?_, hrst⟩
    by_cases hR : cqRst q.A f (l + 1)
    · exact (hrst hR).trans hc1
    · by_cases hd : f l = q.A
      · have h1 := ih2 ⟨0, fun i hi => absurd hi (by omega), by simpa using hd⟩
        rw [hd] at hs
        have : q.β * cqTail q.β f lo (l + 1) < q.β * 1 := by rw [hs]; linarith
        exact lt_of_mul_lt_mul_left this hb0.le
      · have hd1 : f l + 1 ≤ q.A := by omega
        have hd1' : (f l : ℝ) + 1 ≤ q.A := by exact_mod_cast hd1
        have : q.β * cqTail q.β f lo (l + 1) < q.β * 1 := by rw [hs]; linarith
        exact lt_of_mul_lt_mul_left this hb0.le

end Legal

/-- Paper: c:quadratic-finiteness, c:quadratic-reflection ("the forbidden words are
palindromes, so the reversed string is legal"). -/
theorem cq_legal_reflect {A : ℕ} {f : ℤ → ℕ} (hf : cqLegal A f) :
    cqLegal A (fun i => f (-i)) := by
  refine ⟨fun i => hf.1 _, fun p hp ⟨j, hj1, hj2⟩ => ?_⟩
  -- the factor `A(A−1)^jA` at `p` in the reversal is one at `−p − j − 1` in `f`
  refine hf.2 (-p - j - 1) ?_ ⟨j, fun i hi => ?_, ?_⟩
  · have := hj2; simp only at this
    rwa [show -(p + 1 + (j : ℤ)) = -p - j - 1 by ring] at this
  · have := hj1 (j - 1 - i) (by omega)
    simp only at this
    rwa [show -(p + 1 + ((j - 1 - i : ℕ) : ℤ)) = -p - j - 1 + 1 + i by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring] at this
  · rwa [show -p - (j : ℤ) - 1 + 1 + j = -p by ring]

end CQuadData

end GelfondSarnak.PisotNumeration
