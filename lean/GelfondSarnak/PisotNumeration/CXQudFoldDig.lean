import GelfondSarnak.PisotNumeration.CXQudFold

/-!
# Lemma `ccost:fold`: the folded transition computes the negative digits

Paper, `appendices/shared-cost-tools.tex`, Lemma `ccost:fold`, for an integer `v ≥ 0` in
negative norm (`β² = aβ + 1`, `t = t' = v`, `D_i = e_{−i}(v)`): reading the positive digits
`(u_k, v_{k−1})` of `v` in decreasing `k`, the transition (ccost:fold-transition) emits
`U_k = e_{−2k}(v)` and `V_{k−1} = e_{−2k+1}(v)`; in the input indexing of the proof of
`c:full-automata`, the digit emitted at the index `i` is `e_{−i−1}(v)` (`cxqud_fold_digits`).

We prove it by the converse direction of the lemma ("two finite legal words satisfying these
relations represent conjugate values [...] Legality gives the greedy words"), which avoids the
induction on the lifts `C_i`:

1. the emitted negative word is legal (`cxqudE_legal`), so its value `N` lies in `[0, 1)`
   (`cxqud_neg_tails`: in negative norm a word in which every `a` is followed by `0` has all
   tails `< 1`);
2. by the telescoping identity `cxqud_fold_value`, `P + N = ∑_i d_i(β^i + γ^i) − d_0 + h_0` is
   an integer (`β^i + γ^i ∈ ℤ`, `cxqud_lucas`), where `P = ∑_{i ≥ 0} e_i(v)β^i`;
3. `v = P + r_0(v)` with `r_0(v) ∈ [0, 1)`, so `P + N = v` and `N = r_0(v)`;
4. a legal word with tails in `[0, 1)` is the greedy expansion of its value
   (`cq_greedy_of_tails`), and the negative digits of `v` are the greedy digits of `r_0(v)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

namespace CQuadData

variable (q : CQuadData)

/-- For negative norm, `β² = ⌊β⌋β + 1`. -/
theorem cxqud_neg_sq (hσ : q.σ = -1) : q.β ^ 2 = (⌊q.β⌋₊ : ℝ) * q.β + 1 := by
  have h := q.sq_eq
  have hA : ((⌊q.β⌋₊ : ℕ) : ℝ) = q.a := by
    rw [q.neg_floor hσ]
    have h1 := (q.neg_range hσ).1
    have : ((q.a.toNat : ℕ) : ℤ) = q.a := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [hA, h, hσ]; push_cast; ring

/-- Paper: c:quadratic-finiteness (legality for negative norm, converse). In negative norm, a
finite word with digits `≤ ⌊β⌋` in which every digit `⌊β⌋` is followed by `0` has all its tails
`∑_{lo ≤ i < l} g_iβ^{i−l}` in `[0, 1)`. -/
theorem cxqud_neg_tails (hσ : q.σ = -1) (g : ℤ → ℕ) (lo : ℤ) (hle : ∀ l, g l ≤ ⌊q.β⌋₊)
    (hleg : ∀ l, g l = ⌊q.β⌋₊ → g (l - 1) = 0) (l : ℤ) (hl : lo ≤ l) :
    cqTail q.β g lo l < 1 := by
  have hb := q.beta_pos
  have hsq := q.cxqud_neg_sq hσ
  have hAβ : (⌊q.β⌋₊ : ℝ) < q.β := by nlinarith
  have key : ∀ m : ℕ, cqTail q.β g lo (lo + m) < 1 ∧
      (g (lo + m - 1) = 0 → q.β * cqTail q.β g lo (lo + m) < 1) := by
    intro m
    induction m with
    | zero => simp [cqTail_lo]
    | succ m ih =>
      have hs := cqTail_succ hb g (show lo ≤ lo + m by omega)
      rw [show lo + ((m + 1 : ℕ) : ℤ) = lo + m + 1 by push_cast; ring]
      have hT0 : 0 ≤ cqTail q.β g lo (lo + m) := by unfold cqTail; positivity
      constructor
      · have hlt : q.β * cqTail q.β g lo (lo + m + 1) < q.β := by
          rw [hs]
          rcases eq_or_lt_of_le (hle (lo + m)) with h | h
          · have h1 := ih.2 (hleg _ h)
            rw [h]
            nlinarith
          · have : (g (lo + m) : ℝ) + 1 ≤ ⌊q.β⌋₊ := by exact_mod_cast h
            linarith [ih.1]
        by_contra hc
        push Not at hc
        nlinarith
      · intro h0
        rw [show lo + m + 1 - 1 = lo + m by ring] at h0
        rw [hs, h0]
        simpa using ih.1
  have := (key (l - lo).toNat).1
  rwa [show lo + ((l - lo).toNat : ℤ) = l by omega] at this

/-- `β^k + γ^k` is an integer. -/
theorem cxqud_lucas (k : ℕ) : ∃ z : ℤ, q.β ^ k + q.γ ^ k = z := by
  obtain ⟨m, j, h1, h2⟩ := q.pair (Polynomial.X ^ k)
  simp only [map_pow, Polynomial.aeval_X] at h1 h2
  refine ⟨2 * m + j * q.a, ?_⟩
  rw [h1, h2]
  have := q.sum_eq
  push_cast
  linear_combination (j : ℝ) * this

/-- The positive digits of `v` satisfy the hypotheses of the fold in negative norm. -/
theorem cxqud_fold_hyp (hσ : q.σ = -1) (v K : ℕ) (hK : topPlace q.β v ≤ 2 * K) :
    CXQudFoldHyp ⌊q.β⌋₊ (fun j => digitAt q.β v j) K := by
  have hβ := q.one_lt
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hdc : ∀ j : ℕ, cqDig q.β v j = digitAt q.β v j := cqDig_eq_digitAt hβ hv0
  refine ⟨Nat.le_floor (by simpa using hβ.le), fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← hdc]; exact cqDig_le hβ hv0 _
  · rw [← hdc] at hj ⊢
    have := q.cquad_neg_legal hσ v ((j + 1 : ℕ) : ℤ) (by exact_mod_cast hj)
    rwa [show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring] at this
  · exact digitAt_eq_zero hβ (by omega)

/-- Paper: ccost:fold and (ccost:fold-transition), negative norm, in the input indexing of
the proof of `c:full-automata`: for every integer `v ≥ 0` and every `K` with `t(v) ≤ 2K`, the
digit emitted at the index `i` by the transition, read from `h_K = 0` on the positive digits of
`v`, is the negative digit `e_{−i−1}(v)`. -/
theorem cxqud_fold_digits (hσ : q.σ = -1) (v K : ℕ) (hK : topPlace q.β v ≤ 2 * K) (i : ℕ) :
    q.cxqudNegDig v i = cxqudE ⌊q.β⌋₊ (fun j => digitAt q.β v j) K i := by
  have hβ := q.one_lt
  have hb := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hyp := q.cxqud_fold_hyp hσ v K hK
  set d : ℕ → ℕ := fun j => digitAt q.β v j with hd
  set E : ℕ → ℕ := cxqudE ⌊q.β⌋₊ d K with hE
  have hdc : ∀ j : ℕ, cqDig q.β v j = d j := cqDig_eq_digitAt hβ hv0
  -- the emitted negative word as a two-sided string
  set g : ℤ → ℕ := fun l => if l < 0 then E (-l - 1).toNat else 0 with hg
  have hgle : ∀ l, g l ≤ ⌊q.β⌋₊ := fun l => by
    simp only [hg]; split_ifs
    · exact cxqudE_le hyp _
    · exact Nat.zero_le _
  have hgleg : ∀ l, g l = ⌊q.β⌋₊ → g (l - 1) = 0 := fun l hl => by
    simp only [hg] at hl ⊢
    split_ifs at hl with h
    · rw [ite_eq_left (by omega), show (-(l - 1) - 1).toNat = (-l - 1).toNat + 1 by omega]
      exact cxqudE_legal hyp hl
    · exact absurd hl.symm (by have := hyp.one_le; omega)
  have hsupp : ∀ l, (l < -((2 * K : ℕ) : ℤ) ∨ 0 ≤ l) → g l = 0 := fun l hl => by
    simp only [hg]
    split_ifs with h
    · exact cxqudE_ge hyp (by omega)
    · rfl
  have htail := q.cxqud_neg_tails hσ g (-((2 * K : ℕ) : ℤ)) hgle hgleg
  set N := cqTail q.β g (-((2 * K : ℕ) : ℤ)) 0 with hN
  have hN1 : N < 1 := htail 0 (by omega)
  have hN0 : 0 ≤ N := by rw [hN]; unfold cqTail; positivity
  -- its value
  have hNsum : N = ∑ j ∈ range (2 * K), (E j : ℝ) * q.β⁻¹ ^ (j + 1) := by
    rw [hN]; unfold cqTail
    rw [show (0 - -((2 * K : ℕ) : ℤ)).toNat = 2 * K by omega, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have e1 : -((2 * K : ℕ) : ℤ) + ((2 * K - 1 - j : ℕ) : ℤ) = -((j : ℤ) + 1) := by omega
    rw [e1, sub_zero]
    simp only [hg]
    rw [ite_eq_left (by omega), show (-(-((j : ℤ) + 1)) - 1).toNat = j by omega, zpow_neg,
      show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, inv_pow]
  have hρ : (⌊q.β⌋₊ : ℝ) * q.β⁻¹ + q.β⁻¹ ^ 2 = 1 := by
    have := q.cxqud_neg_sq hσ
    field_simp
    linarith
  have hval := cxqud_fold_value hyp q.β⁻¹ hρ
  have hγ : -q.β⁻¹ = q.γ := by rw [q.neg_gamma hσ]; ring
  rw [hγ] at hval
  -- `v = P + r_0(v)`
  set t := topPlace q.β v with ht
  have hv : (v : ℝ) = ∑ j ∈ range t, (d j : ℝ) * q.β ^ j + cqRem q.β v 0 := by
    have h := cq_value hβ hv0 0 t
    rw [zero_add, cqRem_top, zpow_natCast, div_mul_cancel₀ _ (pow_pos hb _).ne', zpow_zero,
      mul_one] at h
    refine h.trans ?_
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [zero_add, hdc, zpow_natCast]
  -- `P + N` is an integer
  choose z hz using q.cxqud_lucas
  have hPext : ∑ j ∈ range t, (d j : ℝ) * q.β ^ j = ∑ j ∈ range (2 * K + 1), (d j : ℝ) * q.β ^ j :=
    sum_subset (range_subset_range.2 (by omega)) fun j hj hj' => by
      rw [show d j = 0 from digitAt_eq_zero hβ (by simpa using hj')]; simp
  have hint : ∑ j ∈ range t, (d j : ℝ) * q.β ^ j + N =
      ((∑ j ∈ range (2 * K + 1), (d j : ℤ) * z j - d 0 + (cxqudH d K 0).toNat : ℤ) : ℝ) := by
    rw [hPext, hNsum, hval]
    have hs := sum_range_succ' (fun j => (d j : ℝ) * q.γ ^ j) (2 * K)
    simp only [pow_zero, mul_one] at hs
    push_cast
    simp only [← hz, mul_add, sum_add_distrib]
    linarith
  set Z : ℤ := ∑ j ∈ range (2 * K + 1), (d j : ℤ) * z j - d 0 + (cxqudH d K 0).toNat
  have hr := cqRem_mem hβ hv0 0
  have hZv : Z = v := by
    have h1 : ((Z - v : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h2 : (-1 : ℝ) < ((Z - v : ℤ) : ℝ) := by push_cast; linarith
    have h1' : Z - v < 1 := by exact_mod_cast h1
    have h2' : -1 < Z - v := by exact_mod_cast h2
    omega
  have hNr : N = cqRem q.β v 0 := by
    have : (Z : ℝ) = v := by rw [hZv]; push_cast; ring
    linarith
  -- the emitted word is the greedy expansion of `r_0(v)`
  have hgr := (cq_greedy_of_tails hβ g (-((2 * K : ℕ) : ℤ)) 0 (by omega) le_rfl hsupp
    (x := N) (by rw [zpow_zero, mul_one]) (fun l hl _ => htail l hl)).1
  have htopN : (topPlace q.β N : ℤ) ≤ 0 := by
    have : topPlace q.β N ≤ 0 := Nat.sInf_le (show N < q.β ^ 0 by rw [pow_zero]; exact hN1)
    omega
  have hrem : ∀ m : ℕ, cqRem q.β v (-(m : ℤ)) = cqRem q.β N (-(m : ℤ)) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, neg_zero, ← hNr, cqRem_high htopN, zpow_zero, div_one]
    | succ m ih =>
      rw [cqRem_step hβ hv0, cqRem_step hβ hN0,
        show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, ih]
  unfold cxqudNegDig
  have h := hgr (-((i : ℤ) + 1))
  unfold cqDig at h ⊢
  rw [show -((i : ℤ) + 1) + 1 = -(i : ℤ) by ring] at h ⊢
  rw [hrem, h]
  simp only [hg]
  rw [ite_eq_left (by omega), show (-(-((i : ℤ) + 1)) - 1).toNat = i by omega]

/-- Paper: ccost:fold, (ccost:fold-form), for an integer `v ≥ 0` in negative norm
(`t = t' = v`, `d_i = e_i(v)`, `D_i = e_{−i}(v)`): with the carries `h_k ∈ {0, 1}` of the
transition, `u_{k+1} − U_{k+1} = h_{k+1} − h_k` and `v_k + V_k = a h_k`, i.e.
`e_{2k+2} − e_{−(2k+2)} = h_{k+1} − h_k` and `e_{2k+1} + e_{−(2k+1)} = a h_k`. -/
theorem cxqud_fold_form (hσ : q.σ = -1) (v K : ℕ) (hK : topPlace q.β v ≤ 2 * K) (k : ℕ) :
    ((cqDig q.β v ((2 * k + 2 : ℕ) : ℤ) : ℤ) - cqDig q.β v (-((2 * k + 2 : ℕ) : ℤ)) =
        ((cxqudH (fun j => digitAt q.β v j) K (k + 1)).toNat : ℤ) -
          (cxqudH (fun j => digitAt q.β v j) K k).toNat) ∧
      ((cqDig q.β v ((2 * k + 1 : ℕ) : ℤ) : ℤ) + cqDig q.β v (-((2 * k + 1 : ℕ) : ℤ)) =
        (⌊q.β⌋₊ : ℤ) * (cxqudH (fun j => digitAt q.β v j) K k).toNat) := by
  have hβ := q.one_lt
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hyp := q.cxqud_fold_hyp hσ v K hK
  have h1 := q.cxqud_fold_digits hσ v K hK (2 * k + 1)
  have h2 := q.cxqud_fold_digits hσ v K hK (2 * k)
  unfold cxqudNegDig at h1 h2
  have c1 := cxqudE_odd_cast (a := ⌊q.β⌋₊) (d := fun j => digitAt q.β v j) (K := K) k
  have c2 := cxqudE_even_cast hyp k
  rw [← h1, show -(((2 * k + 1 : ℕ) : ℤ) + 1) = -((2 * k + 2 : ℕ) : ℤ) by push_cast; ring] at c1
  rw [← h2, show -(((2 * k : ℕ) : ℤ) + 1) = -((2 * k + 1 : ℕ) : ℤ) by push_cast; ring] at c2
  rw [cqDig_eq_digitAt hβ hv0, cqDig_eq_digitAt hβ hv0]
  constructor
  · have : ((digitAt q.β v (2 * k + 2) : ℤ) - cqDig q.β v (-((2 * k + 2 : ℕ) : ℤ)) : ℝ) =
        (((cxqudH (fun j => digitAt q.β v j) K (k + 1)).toNat : ℤ) -
          (cxqudH (fun j => digitAt q.β v j) K k).toNat : ℝ) := by
      push_cast at c1 ⊢; rw [c1]; ring
    exact_mod_cast this
  · have : ((digitAt q.β v (2 * k + 1) : ℤ) + cqDig q.β v (-((2 * k + 1 : ℕ) : ℤ)) : ℝ) =
        ((⌊q.β⌋₊ : ℤ) * (cxqudH (fun j => digitAt q.β v j) K k).toNat : ℝ) := by
      push_cast at c2 ⊢; rw [c2]; ring
    exact_mod_cast this

end CQuadData

end GelfondSarnak.PisotNumeration
