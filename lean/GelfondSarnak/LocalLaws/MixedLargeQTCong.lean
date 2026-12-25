import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs

/-!
# Mixed character bounds, case Q: the congruence estimate

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q":

"Here is a congruence estimate. If some coefficient of a rational polynomial of degree at most
`s` has reduced denominator `≥ N^λ`, then on an interval of length `≥ N²`, `0 < λ ≤ 1`, its
proportion of integral values is `O_s(N^{-λ/(2s(s+1))})`. Indeed `s+1` such values at distinct
integers in an interval of length `⌊N^{λ/(2s(s+1))}⌋` would, by Vandermonde interpolation, force
every denominator to divide a positive integer at most `N^{λ/4}`. Partition into intervals of
that length and a remainder. For a polynomial in two variables of degree at most `s` in each,
apply this first to a coefficient in the second variable viewed as a polynomial in the first.
… Indeed multiply by each possible positive integer denominator, … then use the preceding bound
and the union bound. For every other first variable apply the univariate bound in the second
variable."

We use the top coefficient (the coefficient of `X^d` for a polynomial of degree `≤ d`) and an
arbitrary window length `ℓ`:

* `qt_den_le_of_mul_int`: `n c ∈ ℤ`, `n ≠ 0` ⇒ `den c ≤ |n|`;
* `qt_den_coeff_le_of_window`: `d + 1` integral values in a window of `ℓ` consecutive integers
  force `den (coeff d) ≤ ℓ^{d(d+1)}` (Vandermonde, `Lagrange.coeff_eq_sum`);
* `qt_window_count`, `qt_interval_count`: if `den (coeff d) > ℓ^{d(d+1)}`, a window of length
  `ℓ` carries at most `d` integral values, an interval of length `L` at most `d (⌊L/ℓ⌋ + 1)`;
* `qt_pair_count`: the two-variable form for a family `f_m` of polynomials in `y` whose
  coefficient of `y^d` is `c m^s + c₀`, summed over `m ∈ [M, 2M)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Polynomial Finset

/-- A rational number whose product with a nonzero integer `n` is integral has denominator at
most `|n|`. -/
theorem qt_den_le_of_mul_int {c : ℚ} {n : ℤ} (hn : n ≠ 0) (h : ((n : ℚ) * c).den = 1) :
    c.den ≤ n.natAbs := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hc : c = Rat.divInt ((n : ℚ) * c).num n := by
    rw [Rat.divInt_eq_div, Rat.coe_int_num_of_den_eq_one h]
    field_simp
  have hd : ((c.den : ℕ) : ℤ) ∣ n := by
    have := Rat.den_dvd (((n : ℚ) * c).num) n
    rwa [← hc] at this
  have hd' : c.den ∣ n.natAbs := by
    have := Int.natAbs_dvd_natAbs.2 hd
    simpa using this
  exact Nat.le_of_dvd (Int.natAbs_pos.2 hn) hd'

theorem qt_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs :=
  map_prod Int.natAbsHom f s

/-- `den c ≤ e · den (e c)` for a positive integer `e`. -/
theorem qt_den_le_mul_den_mul {c : ℚ} {e : ℕ} (he : 1 ≤ e) :
    c.den ≤ e * ((e : ℚ) * c).den := by
  have hpos : (e * ((e : ℚ) * c).den : ℤ) ≠ 0 := by
    have : 0 < e * ((e : ℚ) * c).den := Nat.mul_pos he (Rat.den_pos _)
    exact_mod_cast this.ne'
  have h : ((((e * ((e : ℚ) * c).den : ℕ) : ℤ) : ℚ) * c).den = 1 := by
    have e1 : ((((e * ((e : ℚ) * c).den : ℕ) : ℤ) : ℚ) * c) =
        (((e : ℚ) * c).num : ℚ) := by
      rw [← Rat.mul_den_eq_num]; push_cast; ring
    rw [e1]; exact Rat.den_intCast _
  have := qt_den_le_of_mul_int (n := ((e * ((e : ℚ) * c).den : ℕ) : ℤ)) (by exact_mod_cast hpos) h
  rwa [Int.natAbs_natCast] at this

/-- Paper: `cllt:mixed-tests`, case Q, the congruence estimate, Vandermonde step: if a
polynomial of degree `≤ d` takes integral values at `d + 1` distinct integers of a window of `ℓ`
consecutive integers, then the denominator of its coefficient of `X^d` is at most
`ℓ^{d(d+1)}`. -/
theorem qt_den_coeff_le_of_window {f : Polynomial ℚ} {d : ℕ} (hf : f.natDegree ≤ d)
    {S : Finset ℤ} (hS : S.card = d + 1) {a : ℤ} {ℓ : ℕ}
    (hSw : ∀ x ∈ S, a ≤ x ∧ x < a + ℓ)
    (hint : ∀ x ∈ S, (f.eval (x : ℚ)).den = 1) :
    (f.coeff d).den ≤ ℓ ^ (d * (d + 1)) := by
  classical
  have hinj : Set.InjOn (fun x : ℤ => (x : ℚ)) (S : Set ℤ) := fun x _ y _ h =>
    Int.cast_injective h
  have hdeg : f.degree < (S.card : WithBot ℕ) := by
    rw [hS]
    calc f.degree ≤ (f.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ < ((d + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_of_le hf
  have hco := Lagrange.coeff_eq_sum hinj hdeg
  rw [hS, Nat.add_sub_cancel] at hco
  -- the integer weights
  set w : ℤ → ℤ := fun i => ∏ j ∈ S.erase i, (i - j) with hw
  have hw0 : ∀ i ∈ S, w i ≠ 0 := by
    intro i _
    rw [hw]
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase hj).symm
  have hwq : ∀ i, ((w i : ℤ) : ℚ) = ∏ j ∈ S.erase i, ((i : ℚ) - (j : ℚ)) := by
    intro i; rw [hw]; push_cast; rfl
  set W : ℤ := ∏ i ∈ S, w i with hW
  have hW0 : W ≠ 0 := Finset.prod_ne_zero_iff.2 hw0
  -- `W · coeff` is integral
  have hWc : ((W : ℚ) * f.coeff d).den = 1 := by
    have e1 : (W : ℚ) * f.coeff d =
        ∑ i ∈ S, (f.eval (i : ℚ)) * ((∏ i' ∈ S.erase i, w i' : ℤ) : ℚ) := by
      rw [hco, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hwq i, hW]
      have hwi : ((w i : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hw0 i hi
      rw [← Finset.mul_prod_erase S w hi]
      push_cast
      field_simp
    rw [e1]
    have hz : ∀ i ∈ S, ∃ z : ℤ, (f.eval (i : ℚ)) *
        ((∏ i' ∈ S.erase i, w i' : ℤ) : ℚ) = z := by
      intro i hi
      refine ⟨(f.eval (i : ℚ)).num * ∏ i' ∈ S.erase i, w i', ?_⟩
      rw [Int.cast_mul, Rat.coe_int_num_of_den_eq_one (hint i hi)]
    choose! z hz using hz
    rw [Finset.sum_congr rfl hz]
    rw [← Int.cast_sum]
    exact Rat.den_intCast _
  have hden := qt_den_le_of_mul_int hW0 hWc
  -- `|W| ≤ ℓ^{d(d+1)}`
  have hwle : ∀ i ∈ S, (w i).natAbs ≤ ℓ ^ d := by
    intro i hi
    rw [hw, qt_natAbs_prod]
    have hcard : (S.erase i).card = d := by rw [Finset.card_erase_of_mem hi, hS]; rfl
    rw [← hcard]
    refine Finset.prod_le_pow_card _ _ _ fun j hj => ?_
    have hj' := Finset.mem_of_mem_erase hj
    obtain ⟨hi1, hi2⟩ := hSw i hi
    obtain ⟨hj1, hj2⟩ := hSw j hj'
    omega
  have hWle : W.natAbs ≤ ℓ ^ (d * (d + 1)) := by
    rw [hW, qt_natAbs_prod]
    calc ∏ i ∈ S, (w i).natAbs ≤ (ℓ ^ d) ^ S.card := Finset.prod_le_pow_card _ _ _ hwle
      _ = ℓ ^ (d * (d + 1)) := by rw [hS, ← pow_mul]
  omega

/-- Paper: `cllt:mixed-tests`, case Q, the congruence estimate on one window: if the
coefficient of `X^d` of a polynomial of degree `≤ d` has denominator `> ℓ^{d(d+1)}`, then at
most `d` of `ℓ` consecutive integers give integral values. -/
theorem qt_window_count {f : Polynomial ℚ} {d ℓ : ℕ} (hf : f.natDegree ≤ d)
    (hden : ℓ ^ (d * (d + 1)) < (f.coeff d).den) (a : ℤ) :
    ((Finset.Ico a (a + ℓ)).filter (fun y : ℤ => (f.eval (y : ℚ)).den = 1)).card ≤ d := by
  by_contra h
  push Not at h
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ _ from h)
  have hSw : ∀ x ∈ S, a ≤ x ∧ x < a + ℓ := fun x hx => by
    have := (Finset.mem_filter.1 (hSsub hx)).1
    exact Finset.mem_Ico.1 this
  have hint : ∀ x ∈ S, (f.eval (x : ℚ)).den = 1 := fun x hx =>
    (Finset.mem_filter.1 (hSsub hx)).2
  have := qt_den_coeff_le_of_window hf hScard hSw hint
  omega

/-- Paper: `cllt:mixed-tests`, case Q, the congruence estimate: "Partition into intervals of
that length and a remainder." On `n` consecutive windows of length `ℓ` there are at most `n d`
integral values. -/
theorem qt_windows_count {f : Polynomial ℚ} {d ℓ : ℕ} (hf : f.natDegree ≤ d)
    (hden : ℓ ^ (d * (d + 1)) < (f.coeff d).den) (a : ℤ) (n : ℕ) :
    ((Finset.Ico a (a + (n * ℓ : ℕ))).filter (fun y : ℤ => (f.eval (y : ℚ)).den = 1)).card ≤
      n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico a (a + ((n + 1) * ℓ : ℕ)) =
        Finset.Ico a (a + (n * ℓ : ℕ)) ∪ Finset.Ico (a + (n * ℓ : ℕ)) (a + (n * ℓ : ℕ) + ℓ) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by push_cast; nlinarith) (by push_cast; nlinarith)]
      congr 1; push_cast; ring
    rw [hsplit, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    have h2 := qt_window_count hf hden (a + (n * ℓ : ℕ))
    rw [Nat.succ_mul]
    omega

/-- Paper: `cllt:mixed-tests`, case Q, the congruence estimate on an interval of length `L`:
at most `d (⌊L/ℓ⌋ + 1)` integral values. -/
theorem qt_interval_count {f : Polynomial ℚ} {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hf : f.natDegree ≤ d)
    (hden : ℓ ^ (d * (d + 1)) < (f.coeff d).den) (a : ℤ) (L : ℕ) :
    ((Finset.Ico a (a + L)).filter (fun y : ℤ => (f.eval (y : ℚ)).den = 1)).card ≤
      d * (L / ℓ + 1) := by
  have hL : L ≤ (L / ℓ + 1) * ℓ := by
    have := Nat.lt_div_mul_add (a := L) (b := ℓ) (by omega)
    nlinarith [Nat.div_add_mod L ℓ, Nat.mod_lt L (show ℓ > 0 by omega)]
  have hsub : (Finset.Ico a (a + L)).filter (fun y : ℤ => (f.eval (y : ℚ)).den = 1) ⊆
      (Finset.Ico a (a + ((L / ℓ + 1) * ℓ : ℕ))).filter
        (fun y : ℤ => (f.eval (y : ℚ)).den = 1) := by
    refine Finset.filter_subset_filter _ fun y hy => ?_
    rw [Finset.mem_Ico] at hy ⊢
    refine ⟨hy.1, lt_of_lt_of_le hy.2 ?_⟩
    have : (L : ℤ) ≤ ((L / ℓ + 1) * ℓ : ℕ) := by exact_mod_cast hL
    linarith
  refine (Finset.card_le_card hsub).trans ?_
  have := qt_windows_count hf hden a (L / ℓ + 1)
  rw [mul_comm d]
  exact this

/-- The univariate congruence estimate on an interval of natural numbers. -/
theorem qt_interval_count_nat {f : Polynomial ℚ} {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hf : f.natDegree ≤ d)
    (hden : ℓ ^ (d * (d + 1)) < (f.coeff d).den) (M L : ℕ) :
    ((Finset.Ico M (M + L)).filter (fun m : ℕ => (f.eval (m : ℚ)).den = 1)).card ≤
      d * (L / ℓ + 1) := by
  refine le_trans ?_ (qt_interval_count hℓ hf hden (M : ℤ) L)
  refine Finset.card_le_card_of_injOn (fun m : ℕ => (m : ℤ)) ?_ ?_
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_Ico] at hm ⊢
    refine ⟨⟨by exact_mod_cast hm.1.1, by exact_mod_cast hm.1.2⟩, ?_⟩
    simpa using hm.2
  · intro m _ m' _ h
    exact Nat.cast_injective h

/-- Paper: `cllt:mixed-tests`, case Q, the congruence estimate in two variables: "For a
polynomial in two variables of degree at most `s` in each, apply this first to a coefficient in
the second variable viewed as a polynomial in the first. If that polynomial has a coefficient of
denominator `≥ N^λ`, the proportion of first variables where its value has denominator
`≤ N^{λ/(20s(s+1))}` is `O_s(N^{-λ/(10s(s+1))})`. Indeed multiply by each possible positive
integer denominator, … then use the preceding bound and the union bound. For every other first
variable apply the univariate bound in the second variable."

For a family `f_m` (`m ∈ [M, 2M)`) of polynomials of degree `≤ d` in the second variable whose
coefficient of `y^d` is `c m^s + c₀`, with `den c > ℓ^{d(d+1)} ℓ₂^{s(s+1)}`, the number of pairs
`(m, y)`, `y ∈ [a, a + Y)`, with `f_m(y) ∈ ℤ` is at most
`ℓ^{d(d+1)} s (⌊M/ℓ₂⌋ + 1) Y + M d (⌊Y/ℓ⌋ + 1)`. -/
theorem qt_pair_count {d s ℓ ℓ₂ : ℕ} (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ) (hℓ₂ : 1 ≤ ℓ₂)
    (f : ℕ → Polynomial ℚ) (hf : ∀ m, (f m).natDegree ≤ d)
    (c c₀ : ℚ) (hcoef : ∀ m : ℕ, (f m).coeff d = c * (m : ℚ) ^ s + c₀)
    (hden : ℓ ^ (d * (d + 1)) * ℓ₂ ^ (s * (s + 1)) < c.den) (M Y : ℕ) (a : ℤ) :
    ∑ m ∈ Finset.Ico M (2 * M),
        ((Finset.Ico a (a + Y)).filter (fun y : ℤ => ((f m).eval (y : ℚ)).den = 1)).card ≤
      ℓ ^ (d * (d + 1)) * (s * (M / ℓ₂ + 1)) * Y + M * (d * (Y / ℓ + 1)) := by
  classical
  set D₁ := ℓ ^ (d * (d + 1)) with hD₁
  set bad := (Finset.Ico M (2 * M)).filter (fun m : ℕ => ((f m).coeff d).den ≤ D₁) with hbad
  -- the bad first variables
  have hbadcard : bad.card ≤ D₁ * (s * (M / ℓ₂ + 1)) := by
    have hsub : bad ⊆ (Finset.Icc 1 D₁).biUnion (fun e : ℕ =>
        (Finset.Ico M (M + M)).filter
          (fun m : ℕ => ((C (e : ℚ) * (C c * X ^ s + C c₀)).eval (m : ℚ)).den = 1)) := by
      intro m hm
      rw [hbad, Finset.mem_filter] at hm
      rw [Finset.mem_biUnion]
      refine ⟨((f m).coeff d).den, Finset.mem_Icc.2 ⟨Rat.den_pos _, hm.2⟩, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨by rw [two_mul] at hm; exact hm.1, ?_⟩
      have : (C (((f m).coeff d).den : ℚ) * (C c * X ^ s + C c₀)).eval (m : ℚ) =
          (((f m).coeff d).num : ℚ) := by
        simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
        rw [← hcoef m, mul_comm, Rat.mul_den_eq_num]
      rw [this]; exact Rat.den_intCast _
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    have hterm : ∀ e ∈ Finset.Icc 1 D₁, ((Finset.Ico M (M + M)).filter
        (fun m : ℕ => ((C (e : ℚ) * (C c * X ^ s + C c₀)).eval (m : ℚ)).den = 1)).card ≤
          s * (M / ℓ₂ + 1) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.1 he).1
      have heD : e ≤ D₁ := (Finset.mem_Icc.1 he).2
      have hdeg : (C (e : ℚ) * (C c * X ^ s + C c₀)).natDegree ≤ s := by
        refine (natDegree_C_mul_le _ _).trans ?_
        refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (natDegree_C_mul_le _ _).trans (by simp)
      have hco : (C (e : ℚ) * (C c * X ^ s + C c₀)).coeff s = (e : ℚ) * c := by
        rw [coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_pow_self, coeff_C]
        simp only [show s ≠ 0 by omega, ite_false]
        ring
      have hd1 := qt_den_le_mul_den_mul (c := c) he1
      have hdc : ℓ₂ ^ (s * (s + 1)) < ((C (e : ℚ) * (C c * X ^ s + C c₀)).coeff s).den := by
        rw [hco]
        by_contra hle
        push Not at hle
        have : e * ((e : ℚ) * c).den ≤ D₁ * ℓ₂ ^ (s * (s + 1)) :=
          Nat.mul_le_mul heD hle
        omega
      exact qt_interval_count_nat hℓ₂ hdeg hdc M M
    calc ∑ e ∈ Finset.Icc 1 D₁, ((Finset.Ico M (M + M)).filter
          (fun m : ℕ => ((C (e : ℚ) * (C c * X ^ s + C c₀)).eval (m : ℚ)).den = 1)).card
        ≤ ∑ _e ∈ Finset.Icc 1 D₁, s * (M / ℓ₂ + 1) := Finset.sum_le_sum hterm
      _ = D₁ * (s * (M / ℓ₂ + 1)) := by simp
  -- the pointwise bound
  have hpt : ∀ m ∈ Finset.Ico M (2 * M),
      ((Finset.Ico a (a + Y)).filter (fun y : ℤ => ((f m).eval (y : ℚ)).den = 1)).card ≤
        (if ((f m).coeff d).den ≤ D₁ then Y else 0) + d * (Y / ℓ + 1) := by
    intro m _
    by_cases hm : ((f m).coeff d).den ≤ D₁
    · simp only [hm, ite_true]
      have : ((Finset.Ico a (a + Y)).filter
          (fun y : ℤ => ((f m).eval (y : ℚ)).den = 1)).card ≤ Y := by
        refine (Finset.card_filter_le _ _).trans ?_
        simp
      omega
    · simp only [hm, ite_false]
      push Not at hm
      have := qt_interval_count hℓ (hf m) hm a Y
      omega
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, ← hbad]
  have hcardM : (Finset.Ico M (2 * M)).card = M := by simp; omega
  rw [hcardM]
  have := Nat.mul_le_mul_right Y hbadcard
  omega

end GelfondSarnak.LocalLaws
