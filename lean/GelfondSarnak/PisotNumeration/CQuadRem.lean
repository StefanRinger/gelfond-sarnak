import GelfondSarnak.PisotNumeration.CQuadStatement

/-!
# Two-sided greedy remainders and digits

Paper, Appendix `pisot.tex`, Section `c:quadratic-units` (proof of
Lemma `c:quadratic-finiteness`): for `x ≥ 0` the greedy remainder at the height `l ∈ ℤ` is
`r_l(x) = ∑_{i<l} e_i(x)β^{i−l} ∈ [0, 1)` and the digit at the place `l` is
`e_l(x) = ⌊βr_{l+1}(x)⌋`, `r_l = T_β(r_{l+1})`.

* `cqRem β x l`, `cqDig β x l`: the remainders and digits at all heights (`x/β^l` at and above
  the leading place `t = topPlace β x`, the `β`-transformation orbit of `x/β^t` below);
* `cqDig_eq_digitAt`, `cqRem_neg_eq`, `cqDig_neg_eq`: they are the digits `digitAt` at the
  places `≥ 0` and the negative digits `ccharNegDigit` of `CCharCaseB.lean`;
* `cq_value`: `r_{hi}β^{hi} = ∑_{lo ≤ i < hi} e_iβ^i + r_{lo}β^{lo}`;
* `cq_greedy_of_tails`: a finite digit string whose tails all lie in `[0, 1)` is the greedy
  expansion of its value ("each allowed digit map fills its half-open subinterval").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- The greedy remainder `r_l(x)` at the height `l ∈ ℤ`. -/
def cqRem (β x : ℝ) (l : ℤ) : ℝ :=
  if (topPlace β x : ℤ) ≤ l then x / β ^ l
  else (betaMap β)^[(topPlace β x - l).toNat] (x / β ^ topPlace β x)

/-- The greedy digit `e_l(x) = ⌊βr_{l+1}(x)⌋` at the place `l ∈ ℤ`. -/
def cqDig (β x : ℝ) (l : ℤ) : ℕ := ⌊β * cqRem β x (l + 1)⌋₊

section Basic

variable {β x : ℝ}

theorem cq_betaMap_zero (β : ℝ) : betaMap β 0 = 0 := by simp [betaMap]

/-- Above the leading place: `r_l(x) = x/β^l`. -/
theorem cqRem_high {l : ℤ} (hl : (topPlace β x : ℤ) ≤ l) : cqRem β x l = x / β ^ l := by
  unfold cqRem; rw [if_pos hl]

theorem cqRem_top : cqRem β x (topPlace β x) = x / β ^ topPlace β x := by
  rw [cqRem_high le_rfl, zpow_natCast]

/-- `r_l = T_β(r_{l+1})`. -/
theorem cqRem_step (hβ : 1 < β) (hx : 0 ≤ x) (l : ℤ) :
    cqRem β x l = betaMap β (cqRem β x (l + 1)) := by
  have hb : 0 < β := by linarith
  set t := topPlace β x with ht
  by_cases h1 : (t : ℤ) ≤ l
  · rw [cqRem_high h1, cqRem_high (by omega)]
    have hlt : x / β ^ l < 1 := by
      rw [div_lt_one (zpow_pos hb l)]
      calc x < β ^ t := lt_pow_topPlace hβ x
        _ = β ^ (t : ℤ) := (zpow_natCast β t).symm
        _ ≤ β ^ l := zpow_le_zpow_right₀ hβ.le h1
    have h0 : 0 ≤ x / β ^ l := div_nonneg hx (zpow_pos hb l).le
    have e : β * (x / β ^ (l + 1)) = x / β ^ l := by
      rw [zpow_add₀ hb.ne', zpow_one]; field_simp
    rw [betaMap, e, Int.floor_eq_zero_iff.mpr ⟨h0, hlt⟩]; simp
  · by_cases h2 : (t : ℤ) ≤ l + 1
    · have hl : l + 1 = t := by omega
      unfold cqRem
      rw [if_neg h1, if_pos h2, hl, zpow_natCast, show ((t : ℤ) - l).toNat = 1 by omega]
      rfl
    · unfold cqRem
      rw [if_neg h1, if_neg h2, show ((t : ℤ) - l).toNat = ((t : ℤ) - (l + 1)).toNat + 1 by omega,
        Function.iterate_succ_apply']

theorem cqRem_mem (hβ : 1 < β) (hx : 0 ≤ x) (l : ℤ) : 0 ≤ cqRem β x l ∧ cqRem β x l < 1 := by
  have hb : 0 < β := by linarith
  set t := topPlace β x with ht
  by_cases h1 : (t : ℤ) ≤ l
  · rw [cqRem_high h1]
    refine ⟨div_nonneg hx (zpow_pos hb l).le, ?_⟩
    rw [div_lt_one (zpow_pos hb l)]
    calc x < β ^ t := lt_pow_topPlace hβ x
      _ = β ^ (t : ℤ) := (zpow_natCast β t).symm
      _ ≤ β ^ l := zpow_le_zpow_right₀ hβ.le h1
  · unfold cqRem
    rw [if_neg h1]
    refine iterate_betaMap_mem (div_nonneg hx (pow_pos hb _).le) ?_ _
    rw [div_lt_one (pow_pos hb _)]; exact lt_pow_topPlace hβ x

/-- `βr_{l+1} = e_l + r_l`. -/
theorem cqRem_succ (hβ : 1 < β) (hx : 0 ≤ x) (l : ℤ) :
    β * cqRem β x (l + 1) = (cqDig β x l : ℝ) + cqRem β x l := by
  rw [cqRem_step hβ hx l, cqDig]
  exact mul_eq_floor_add_betaMap (by linarith) (cqRem_mem hβ hx (l + 1)).1

theorem cqDig_le (hβ : 1 < β) (hx : 0 ≤ x) (l : ℤ) : cqDig β x l ≤ ⌊β⌋₊ := by
  unfold cqDig
  apply Nat.floor_le_floor
  have := cqRem_mem hβ hx (l + 1)
  nlinarith

/-- Digits vanish at and above the leading place. -/
theorem cqDig_high (hβ : 1 < β) (hx : 0 ≤ x) {l : ℤ} (hl : (topPlace β x : ℤ) ≤ l) :
    cqDig β x l = 0 := by
  have h := cqRem_succ hβ hx l
  have hm := cqRem_mem hβ hx (l + 1)
  rw [cqRem_high (show (topPlace β x : ℤ) ≤ l + 1 by omega), cqRem_high hl] at h
  have hb : 0 < β := by linarith
  have e : β * (x / β ^ (l + 1)) = x / β ^ l := by
    rw [zpow_add₀ hb.ne', zpow_one]; field_simp
  rw [e] at h
  have : (cqDig β x l : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- `r_{N−k} = T^k(x/β^N)` for `N ≥ t`. -/
theorem cqRem_iter (hβ : 1 < β) (hx : 0 ≤ x) (N : ℕ) (hN : topPlace β x ≤ N) (k : ℕ) :
    cqRem β x ((N : ℤ) - k) = (betaMap β)^[k] (x / β ^ N) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, sub_zero, cqRem_high (by exact_mod_cast hN), zpow_natCast]; rfl
  | succ k ih =>
    rw [cqRem_step hβ hx, show (N : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 = (N : ℤ) - k by push_cast; ring,
      ih, Function.iterate_succ_apply']

/-- The digits at the places `i ≥ 0` are `digitAt`. -/
theorem cqDig_eq_digitAt (hβ : 1 < β) (hx : 0 ≤ x) (i : ℕ) : cqDig β x i = digitAt β x i := by
  set K := max i (topPlace β x) with hK
  have hKx : x < β ^ (K + 1) :=
    lt_of_lt_of_le (lt_pow_topPlace hβ x) (pow_le_pow_right₀ hβ.le (by omega))
  rw [← digitAt_eq hβ hx (le_max_left i _) hKx, cqDig]
  have e : ((i : ℕ) : ℤ) + 1 = ((K + 1 : ℕ) : ℤ) - ((K - i : ℕ) : ℤ) := by
    have : i ≤ K := le_max_left _ _
    push_cast [this]; ring
  rw [e, cqRem_iter hβ hx (K + 1) (by omega)]

/-- The remainder at height `0` is `ccharRem0`, and below it `ccharRemNeg`. -/
theorem cqRem_neg_eq (hβ : 1 < β) (hx : 0 ≤ x) (j : ℕ) : cqRem β x (-(j : ℤ)) = ccharRemNeg β x j := by
  unfold ccharRemNeg ccharRem0
  rw [← Function.iterate_add_apply]
  have e : -(j : ℤ) = ((topPlace β x + 1 : ℕ) : ℤ) - ((j + (topPlace β x + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, cqRem_iter hβ hx _ (by omega)]

/-- The negative digits are `ccharNegDigit`: `e_{−(i+1)} = ccharNegDigit β x i`. -/
theorem cqDig_neg_eq (hβ : 1 < β) (hx : 0 ≤ x) (i : ℕ) :
    cqDig β x (-((i : ℤ) + 1)) = ccharNegDigit β x i := by
  unfold cqDig ccharNegDigit
  rw [show -((i : ℤ) + 1) + 1 = -(i : ℤ) by ring, cqRem_neg_eq hβ hx]

/-- `Z(x) = ∑_{0 ≤ i < t} e_i(x)`. -/
theorem posDigitSum_eq_cq (hβ : 1 < β) (hx : 0 ≤ x) :
    posDigitSum β x = ∑ i ∈ range (topPlace β x), cqDig β x i := by
  unfold posDigitSum
  exact sum_congr rfl fun i _ => (cqDig_eq_digitAt hβ hx i).symm

/-- Telescoping: `r_{lo+n}β^{lo+n} = ∑_{i<n} e_{lo+i}β^{lo+i} + r_{lo}β^{lo}`. -/
theorem cq_value (hβ : 1 < β) (hx : 0 ≤ x) (lo : ℤ) (n : ℕ) :
    cqRem β x (lo + n) * β ^ (lo + n) =
      ∑ i ∈ range n, (cqDig β x (lo + i) : ℝ) * β ^ (lo + i) + cqRem β x lo * β ^ lo := by
  have hb : 0 < β := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show lo + ((n + 1 : ℕ) : ℤ) = lo + n + 1 by push_cast; ring,
      zpow_add₀ hb.ne', zpow_one]
    have h := cqRem_succ hβ hx (lo + n)
    calc cqRem β x (lo + n + 1) * (β ^ (lo + n) * β) =
        (β * cqRem β x (lo + n + 1)) * β ^ (lo + n) := by ring
      _ = ((cqDig β x (lo + n) : ℝ) + cqRem β x (lo + n)) * β ^ (lo + n) := by rw [h]
      _ = _ := by rw [add_mul, ih]; ring

/-- The value from the leading place: `x = ∑_{i<n} e_{t−n+i}β^{t−n+i} + r_{t−n}β^{t−n}`. -/
theorem cq_value_top (hβ : 1 < β) (hx : 0 ≤ x) (n : ℕ) :
    x = ∑ i ∈ range n, (cqDig β x ((topPlace β x : ℤ) - n + i) : ℝ) *
        β ^ ((topPlace β x : ℤ) - n + i) +
      cqRem β x ((topPlace β x : ℤ) - n) * β ^ ((topPlace β x : ℤ) - n) := by
  have hb : 0 < β := by linarith
  have h := cq_value hβ hx ((topPlace β x : ℤ) - n) n
  rw [show (topPlace β x : ℤ) - n + n = topPlace β x by ring, cqRem_top, zpow_natCast,
    div_mul_cancel₀ _ (pow_pos hb _).ne'] at h
  exact h

end Basic

/-! ### Strings whose tails lie in `[0, 1)` are greedy -/

section Greedy

variable {β : ℝ}

/-- The tail value `V_f(l) = ∑_{lo ≤ i < l} f(i)β^{i−l}` of a digit string starting at `lo`. -/
def cqTail (β : ℝ) (f : ℤ → ℕ) (lo l : ℤ) : ℝ :=
  ∑ i ∈ range (l - lo).toNat, (f (lo + i) : ℝ) * β ^ ((lo + i) - l)

theorem cqTail_succ (hβ : 0 < β) (f : ℤ → ℕ) {lo l : ℤ} (hl : lo ≤ l) :
    β * cqTail β f lo (l + 1) = (f l : ℝ) + cqTail β f lo l := by
  unfold cqTail
  rw [show (l + 1 - lo).toNat = (l - lo).toNat + 1 by omega, sum_range_succ, mul_add,
    Finset.mul_sum]
  have e : lo + ((l - lo).toNat : ℤ) = l := by omega
  rw [e]
  have h1 : β * ((f l : ℝ) * β ^ (l - (l + 1))) = f l := by
    rw [show l - (l + 1) = (-1 : ℤ) by ring, zpow_neg_one]; field_simp
  rw [h1, add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show lo + (i : ℤ) - (l + 1) = (lo + i - l) - 1 by ring, zpow_sub₀ hβ.ne', zpow_one]
  field_simp

/-- One step of the greedy map on tails in `[0, 1)`. -/
theorem cqTail_betaMap (hβ : 0 < β) (f : ℤ → ℕ) {lo l : ℤ} (hl : lo ≤ l)
    (h1 : cqTail β f lo l < 1) :
    betaMap β (cqTail β f lo (l + 1)) = cqTail β f lo l ∧
      ⌊β * cqTail β f lo (l + 1)⌋₊ = f l := by
  have hs := cqTail_succ hβ f hl
  have h0 : 0 ≤ cqTail β f lo l := by unfold cqTail; positivity
  have hfl : ⌊(f l : ℝ) + cqTail β f lo l⌋ = (f l : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · unfold betaMap; rw [hs, hfl]; push_cast; ring
  · rw [hs, Nat.floor_eq_iff (by positivity)]; constructor <;> linarith

theorem cqTail_lo (f : ℤ → ℕ) (lo : ℤ) : cqTail β f lo lo = 0 := by simp [cqTail]

open Classical in
/-- Paper: c:quadratic-finiteness (the legality argument). A finite digit string `f`
supported in `[lo, hi)`, `0 ≤ hi`, whose tails `V_f(l)` lie in `[0, 1)`, is the greedy expansion
of its value `x = ∑ f(i)β^i`: `e_l(x) = f(l)` and `r_l(x) = V_f(l)` for `lo ≤ l ≤ hi`. -/
theorem cq_greedy_of_tails (hβ : 1 < β) (f : ℤ → ℕ) (lo hi : ℤ) (hlohi : lo ≤ hi) (hhi : 0 ≤ hi)
    (hsupp : ∀ i, (i < lo ∨ hi ≤ i) → f i = 0) {x : ℝ} (hx : x = cqTail β f lo hi * β ^ hi)
    (htail : ∀ l, lo ≤ l → l ≤ hi → cqTail β f lo l < 1) :
    (∀ l, cqDig β x l = f l) ∧ ∀ l, lo ≤ l → l ≤ hi → cqRem β x l = cqTail β f lo l := by
  have hb : 0 < β := by linarith
  have hT0 : ∀ l, lo ≤ l → 0 ≤ cqTail β f lo l := fun l _ => by
    unfold cqTail; positivity
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg (hT0 hi hlohi) (zpow_pos hb hi).le
  -- the leading place is at most `hi`
  have htop : (topPlace β x : ℤ) ≤ hi := by
    have hxlt : x < β ^ hi.toNat := by
      rw [hx, show β ^ hi = β ^ hi.toNat by rw [← zpow_natCast, Int.toNat_of_nonneg hhi]]
      have := htail hi hlohi le_rfl
      have hp : 0 < β ^ hi.toNat := pow_pos hb _
      nlinarith
    have : topPlace β x ≤ hi.toNat := Nat.sInf_le hxlt
    omega
  -- downward induction from `hi`
  have hrem : ∀ k : ℕ, (k : ℤ) ≤ hi - lo → cqRem β x (hi - k) = cqTail β f lo (hi - k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, sub_zero, cqRem_high htop, hx]
      field_simp [(zpow_pos hb hi).ne']
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hl : lo ≤ hi - ((k + 1 : ℕ) : ℤ) := by omega
      have e : hi - ((k + 1 : ℕ) : ℤ) + 1 = hi - k := by push_cast; ring
      rw [cqRem_step hβ hx0, e, ih']
      have h := (cqTail_betaMap hb f hl (htail _ hl (by omega))).1
      rwa [e] at h
  have hrem' : ∀ l, lo ≤ l → l ≤ hi → cqRem β x l = cqTail β f lo l := by
    intro l h1 h2
    have := hrem (hi - l).toNat (by omega)
    rwa [show hi - ((hi - l).toNat : ℤ) = l by omega] at this
  refine ⟨fun l => ?_, hrem'⟩
  rcases lt_or_ge l lo with h | h
  · -- below `lo` everything vanishes
    rw [hsupp l (Or.inl h)]
    have hz : ∀ k : ℕ, cqRem β x (lo - k) = 0 := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero, sub_zero, hrem' lo le_rfl hlohi, cqTail_lo]
      | succ k ih =>
        rw [cqRem_step hβ hx0, show lo - ((k + 1 : ℕ) : ℤ) + 1 = lo - k by push_cast; ring, ih,
          cq_betaMap_zero]
    unfold cqDig
    have := hz (lo - (l + 1)).toNat
    rw [show lo - ((lo - (l + 1)).toNat : ℤ) = l + 1 by omega] at this
    rw [this, mul_zero, Nat.floor_zero]
  · rcases lt_or_ge l hi with h' | h'
    · have hs := cqTail_succ hb f h
      have hc := cqRem_succ hβ hx0 l
      rw [hrem' (l + 1) (by omega) (by omega), hrem' l h h'.le, hs] at hc
      exact_mod_cast (add_right_cancel hc).symm
    · rw [cqDig_high hβ hx0 (htop.trans h'), hsupp l (Or.inr h')]

end Greedy

end GelfondSarnak.PisotNumeration
