import GelfondSarnak.LocalLaws.BlockSampRead
import GelfondSarnak.LocalLaws.BlockPresc
import GelfondSarnak.LocalLaws.BlockTransferDefs
import GelfondSarnak.LocalLaws.FibCellsA

/-!
# Block sampling: the piece factors as functions of the window words

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-transfer`: "Divide each actual digit word
into `[2,W)`, the subsequent length-`W` pieces through `J_0 W` and the high word from that index
to the last one. This last word is not padded. [...] Prescribe the first and last `m` letters of
each piece and expand in their indicators. [...] Each summand is a product of internal phase
factors times endpoint indicators and a constant phase from the crossing blocks."

The pieces are the windows `[h_{r−1}, h_r)`, `1 ≤ r ≤ J_t`, of `c:ostrowski-local` at
`α = 1/φ` (`a ≡ 1`), read in Zeckendorf indices (`d_j = δ_{j+1}`): the first window is the
piece `[2, h_1 + 1)` (the Ostrowski digit `d_0` is always zero), the window `r ≥ 2` is the piece
`[h_{r−1} + 1, h_r + 1)`, and the high word is `[h_{J_t} + 1, ℓ(v) + 1)`. The identity itself is
`blk_presc_expand` (file `BlockPresc.lean`); here its factors are written as
functions of the window words of `c:ostrowski-local`.

* `bsampInd u u'`: the end function `1[first m letters = u, last m letters = u']`;
* `bsampPW m F ϑ w u u'`: the piece factor of a window word `w` (windows `r ≥ 2`);
* `bsampWinF`: the factor of window `r`: `blockRet` (with `b = bsampInd`) for `r = 1`,
  `bsampPW` otherwise;
* `bsampHigh`: the factor of the high word, a function of the digits from the cut on
  (`bsamp_high_congr`);
* `bsampPr`, `bsampCross`: the prescription of a piece and the crossing phase;
* `bsamp_PW_eq`, `bsamp_ret_eq`, `bsamp_high_eq`: the factors are `blkPiece`;
* `bsamp_gap`: for `Q > (A+1)^{m+1}` all windows have length `> m`;
* **`bsamp_expand`**: `e(ϑ f(v)) = ∑_q ∏_r (window factors) · (high factor) · e(ϑ · crossing)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ### Definitions -/

/-- The end function `b(x, y) = 1[x = u ∧ y = u']`. -/
def bsampInd {m : ℕ} (u u' : Fin m → ℕ) (x y : Fin m → ℕ) : ℂ := if x = u ∧ y = u' then 1 else 0

/-- The piece factor of a window word `w`:
`e(ϑ ∑_{0 ≤ j ≤ |w| − m} F(w_j, …, w_{j+m−1})) · 1[w_0 ⋯ w_{m−1} = u, w_{|w|−m} ⋯ w_{|w|−1} = u']`.
-/
def bsampPW (m : ℕ) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) (w : List ℕ) (u u' : Fin m → ℕ) : ℂ :=
  eR (ϑ * ((∑ j ∈ range (w.length + 1 - m), F (fun t => w.getD (j + t) 0) : ℤ) : ℝ)) *
    (if (fun t : Fin m => w.getD t 0) = u ∧ (fun t : Fin m => w.getD (w.length - m + t) 0) = u'
      then 1 else 0)

/-- The factor of window `r` with prescription `uu`: `blockRet` (Lemma `cllt:blockcube`) with the
indicator end function for the first window, `bsampPW` otherwise. -/
def bsampWinF (m : ℕ) (F : (Fin m → ℕ) → ℤ) (h₁ : ℕ) (ϑ : ℝ) (r : ℕ)
    (uu : (Fin m → ℕ) × (Fin m → ℕ)) (w : List ℕ) : ℂ :=
  if r = 1 then blockRet m F h₁ ϑ (bsampInd uu.1 uu.2) w else bsampPW m F ϑ w uu.1 uu.2

/-- The factor of the high word `[c, ℓ(v) + 1)` with prescription `uu`; the end of the word is
`max(ℓ(v), c + m − 1)`, so that the factor depends only on the digits from `c` on. -/
def bsampHigh (m : ℕ) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) (c : ℕ)
    (uu : (Fin m → ℕ) × (Fin m → ℕ)) (v : ℕ) : ℂ :=
  blkPiece m F ϑ (fun i => fibDigit i v) c (max (fibTop v) (c + m - 1) + 1) uu.1 uu.2

/-- The prescription of piece `k` (zero words beyond the last piece). -/
def bsampPr {m n : ℕ} (q : Fin (n + 1) → (Fin m → Fin 2) × (Fin m → Fin 2)) (k : ℕ) :
    (Fin m → ℕ) × (Fin m → ℕ) :=
  if h : k < n + 1 then (fun t => ((q ⟨k, h⟩).1 t : ℕ), fun t => ((q ⟨k, h⟩).2 t : ℕ))
  else (fun _ => 0, fun _ => 0)

/-- The crossing blocks of a prescription: `∑_{k < n} blkCrossOf(tail of p_k, head of p_{k+1})`. -/
def bsampCross {m n : ℕ} (F : (Fin m → ℕ) → ℤ)
    (q : Fin (n + 1) → (Fin m → Fin 2) × (Fin m → Fin 2)) : ℤ :=
  ∑ k : Fin n, blkCrossOf m F (fun t => ((q k.castSucc).2 t : ℕ)) (fun t => ((q k.succ).1 t : ℕ))

/-! ### Bounds -/

theorem bsamp_eR_norm (t : ℝ) : ‖eR t‖ = 1 := by
  rw [eR_eq_e, GelfondSarnak.norm_e]

theorem bsamp_ite_norm (p : Prop) [Decidable p] : ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

theorem bsampInd_norm {m : ℕ} (u u' x y : Fin m → ℕ) : ‖bsampInd u u' x y‖ ≤ 1 := by
  unfold bsampInd; exact bsamp_ite_norm _

theorem bsampPW_norm (m : ℕ) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) (w : List ℕ) (u u' : Fin m → ℕ) :
    ‖bsampPW m F ϑ w u u'‖ ≤ 1 := by
  unfold bsampPW
  rw [norm_mul, bsamp_eR_norm, one_mul]
  exact bsamp_ite_norm _

theorem bsamp_blockRet_norm (m : ℕ) (F : (Fin m → ℕ) → ℤ) (h : ℕ) (ϑ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (hb : ∀ x y, ‖b x y‖ ≤ 1) (w : List ℕ) :
    ‖blockRet m F h ϑ b w‖ ≤ 1 := by
  unfold blockRet
  rw [norm_mul, bsamp_eR_norm, one_mul]
  exact hb _ _

theorem bsampWinF_norm (m : ℕ) (F : (Fin m → ℕ) → ℤ) (h₁ : ℕ) (ϑ : ℝ) (r : ℕ)
    (uu : (Fin m → ℕ) × (Fin m → ℕ)) (w : List ℕ) : ‖bsampWinF m F h₁ ϑ r uu w‖ ≤ 1 := by
  unfold bsampWinF
  split_ifs
  · exact bsamp_blockRet_norm m F h₁ ϑ _ (bsampInd_norm _ _) w
  · exact bsampPW_norm m F ϑ w _ _

theorem bsamp_blkPiece_norm (m : ℕ) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) (δ : ℕ → ℕ) (lo hi : ℕ)
    (u u' : Fin m → ℕ) : ‖blkPiece m F ϑ δ lo hi u u'‖ ≤ 1 := by
  unfold blkPiece
  rw [norm_mul, bsamp_eR_norm, one_mul]
  exact bsamp_ite_norm _

theorem bsampHigh_norm (m : ℕ) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) (c : ℕ)
    (uu : (Fin m → ℕ) × (Fin m → ℕ)) (v : ℕ) : ‖bsampHigh m F ϑ c uu v‖ ≤ 1 :=
  bsamp_blkPiece_norm _ _ _ _ _ _ _ _

/-! ### The window words at `a ≡ 1` -/

theorem bsamp_digW_length (lo hi v : ℕ) : (bsampDigW fibOneA lo hi v).length = hi - lo := by
  unfold bsampDigW; simp

theorem bsamp_digW_getD {lo hi v k : ℕ} (hk : k < hi - lo) :
    (bsampDigW fibOneA lo hi v).getD k 0 = fibDigit (lo + k + 1) v := by
  unfold bsampDigW
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp [fib_digit]

/-- The piece factor of the integer word of a window `[lo, hi)` (Ostrowski indices) of length at
least `m` is `blkPiece` on the Zeckendorf piece `[lo + 1, hi + 1)`. -/
theorem bsamp_PW_eq (m : ℕ) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) {lo hi : ℕ} (hlen : lo + m ≤ hi)
    (v : ℕ) (u u' : Fin m → ℕ) :
    bsampPW m F ϑ (bsampDigW fibOneA lo hi v) u u' =
      blkPiece m F ϑ (fun i => fibDigit i v) (lo + 1) (hi + 1) u u' := by
  have hsum : (∑ j ∈ range ((bsampDigW fibOneA lo hi v).length + 1 - m),
      F (fun t => (bsampDigW fibOneA lo hi v).getD (j + t) 0) : ℤ) =
      ∑ i ∈ Icc (lo + 1) (hi + 1 - m), F (fun t => fibDigit (i + t) v) := by
    rw [bsamp_digW_length, blk_Icc_eq_Ico, sum_Ico_eq_sum_range,
      show hi + 1 - m + 1 - (lo + 1) = hi - lo + 1 - m by omega]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    congr 1
    funext t
    rw [bsamp_digW_getD (by have := t.2; omega)]
    congr 1; omega
  have h1 : (fun t : Fin m => (bsampDigW fibOneA lo hi v).getD t 0) =
      fun t : Fin m => fibDigit (lo + 1 + t) v := by
    funext t
    rw [bsamp_digW_getD (by have := t.2; omega)]
    congr 1; omega
  have h2 : (fun t : Fin m => (bsampDigW fibOneA lo hi v).getD
      ((bsampDigW fibOneA lo hi v).length - m + t) 0) =
      fun t : Fin m => fibDigit (hi + 1 - m + t) v := by
    funext t
    rw [bsamp_digW_length, bsamp_digW_getD (by have := t.2; omega)]
    congr 1; omega
  unfold bsampPW blkPiece blkInner blkHead blkTail
  rw [hsum, h1, h2]

/-- The retained function of the first window `[0, h)` with the indicator end function is
`blkPiece` on the Zeckendorf piece `[2, h + 1)`. -/
theorem bsamp_ret_eq (m : ℕ) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) {h : ℕ} (hh : m + 1 ≤ h) (v : ℕ)
    (u u' : Fin m → ℕ) :
    blockRet m F h ϑ (bsampInd u u') (bsampDigW fibOneA 0 h v) =
      blkPiece m F ϑ (fun i => fibDigit i v) 2 (h + 1) u u' := by
  have hsum : (∑ i ∈ Icc 2 (h + 1 - m),
      F (fun t => (bsampDigW fibOneA 0 h v).getD (i + t - 1) 0) : ℤ) =
      ∑ i ∈ Icc 2 (h + 1 - m), F (fun t => fibDigit (i + t) v) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    congr 1
    funext t
    rw [bsamp_digW_getD (by have := t.2; omega)]
    congr 1; omega
  have h1 : (fun t : Fin m => (bsampDigW fibOneA 0 h v).getD (2 + t - 1) 0) =
      fun t : Fin m => fibDigit (2 + t) v := by
    funext t
    rw [bsamp_digW_getD (by have := t.2; omega)]
    congr 1; omega
  have h2 : (fun t : Fin m => (bsampDigW fibOneA 0 h v).getD (h + 1 - m + t - 1) 0) =
      fun t : Fin m => fibDigit (h + 1 - m + t) v := by
    funext t
    rw [bsamp_digW_getD (by have := t.2; omega)]
    congr 1; omega
  unfold blockRet blkPiece blkInner blkHead blkTail bsampInd
  push_cast
  rw [← Int.cast_sum, ← Int.cast_sum, hsum, h1, h2]

/-- The high factor is `blkPiece` on `[c, ℓ(v) + 1)` when `ℓ(v) ≥ c + m − 1`. -/
theorem bsamp_high_eq (m : ℕ) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) {c : ℕ}
    (uu : (Fin m → ℕ) × (Fin m → ℕ)) {v : ℕ} (hv : c + m - 1 ≤ fibTop v) :
    bsampHigh m F ϑ c uu v = blkPiece m F ϑ (fun i => fibDigit i v) c (fibTop v + 1) uu.1 uu.2 := by
  unfold bsampHigh
  rw [max_eq_left hv]

theorem bsamp_top_digit {v : ℕ} (hv : 2 ≤ fibTop v) : fibDigit (fibTop v) v = 1 := by
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · unfold fibTop at hv; simp at hv
    · exact h
  rw [fibDigit_eq_one]; exact fib_top_mem hv0

theorem bsamp_le_top {v i : ℕ} (hi : fibDigit i v = 1) : i ≤ fibTop v :=
  fib_zeck_le_top (fibDigit_eq_one.1 hi)

/-- The high factor depends only on the digits from the cut `c ≥ 2` on. -/
theorem bsamp_high_congr (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) {c : ℕ}
    (hc : 2 ≤ c) (uu : (Fin m → ℕ) × (Fin m → ℕ)) {v v' : ℕ}
    (h : ∀ i, c ≤ i → fibDigit i v = fibDigit i v') :
    bsampHigh m F ϑ c uu v = bsampHigh m F ϑ c uu v' := by
  have htop : max (fibTop v) (c + m - 1) = max (fibTop v') (c + m - 1) := by
    by_cases h1 : c ≤ fibTop v
    · have d1 := bsamp_top_digit (le_trans hc h1)
      have e1 : fibTop v ≤ fibTop v' := bsamp_le_top (by rw [← h _ h1]; exact d1)
      have d2 := bsamp_top_digit (le_trans (le_trans hc h1) e1)
      have e2 : fibTop v' ≤ fibTop v := bsamp_le_top (by rw [h _ (le_trans h1 e1)]; exact d2)
      rw [le_antisymm e1 e2]
    · by_cases h2 : c ≤ fibTop v'
      · exfalso
        have d2 := bsamp_top_digit (le_trans hc h2)
        have := bsamp_le_top (by rw [h _ h2]; exact d2)
        omega
      · rw [max_eq_right (by omega), max_eq_right (by omega)]
  unfold bsampHigh
  rw [htop]
  set T := max (fibTop v') (c + m - 1) + 1 with hT
  have hTc : c + m ≤ T := by
    have := le_max_right (fibTop v') (c + m - 1); omega
  unfold blkPiece blkInner blkHead blkTail
  congr 1
  · congr 3
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    congr 1
    funext t
    exact h _ (by omega)
  · have h1 : (fun t : Fin m => fibDigit (c + t) v) = fun t : Fin m => fibDigit (c + t) v' := by
      funext t; exact h _ (by omega)
    have h2 : (fun t : Fin m => fibDigit (T - m + t) v) =
        fun t : Fin m => fibDigit (T - m + t) v' := by
      funext t; exact h _ (by omega)
    rw [h1, h2]

/-! ### The window lengths -/

theorem bsamp_q_add (a : ℕ → ℕ) {A : ℕ} (hb : Bounded a A) (j : ℕ) :
    ∀ k, (q a (j + k) : ℝ) ≤ ((A : ℝ) + 1) ^ k * q a j
  | 0 => by simp
  | k + 1 => by
    have h1 : (q a (j + k + 1) : ℝ) ≤ ((A : ℝ) + 1) * q a (j + k) := by
      exact_mod_cast cost_q_succ_le hb (j + k)
    have h2 := bsamp_q_add a hb j k
    rw [show j + (k + 1) = j + k + 1 by omega, pow_succ]
    have : (0 : ℝ) ≤ (A : ℝ) + 1 := by positivity
    nlinarith

/-- For `Q > (A+1)^{m+1}` every window `[h_{r−1}, h_r)`, `r ≥ 1`, has length `> m`. -/
theorem bsamp_gap (a : ℕ → ℕ) {A : ℕ} (hb : Bounded a A) {ε N : ℝ} (m : ℕ)
    (hQ : ((A : ℝ) + 1) ^ (m + 1) < costlQ ε N) {r : ℕ} (hr : 1 ≤ r) :
    costlh a ε N (r - 1) + m + 1 ≤ costlh a ε N r := by
  set Q := costlQ ε N with hQdef
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have : (0 : ℝ) ≤ A := Nat.cast_nonneg A; linarith
  have hQ1 : 1 < Q := lt_of_le_of_lt (one_le_pow₀ hA1) hQ
  have hQr : 1 < Q ^ r := one_lt_pow₀ hQ1 (by omega)
  obtain ⟨-, hr1, -⟩ := costl_first_bounds hb hQr
  have hm1 : (q a (costlh a ε N (r - 1)) : ℝ) ≤ ((A : ℝ) + 1) * Q ^ (r - 1) := by
    rcases Nat.eq_zero_or_pos (r - 1) with h0 | h0
    · rw [h0, costl_h_zero, pow_zero]; simp [q]
    · exact (costl_first_bounds hb (one_lt_pow₀ hQ1 (by omega))).2.2
  by_contra hc
  push Not at hc
  have hle : costlh a ε N r ≤ costlh a ε N (r - 1) + m := by omega
  have hmono : (q a (costlh a ε N r) : ℝ) ≤ q a (costlh a ε N (r - 1) + m) := by
    exact_mod_cast cost_q_mono hb hle
  have hadd := bsamp_q_add a hb (costlh a ε N (r - 1)) m
  have hQpow : Q ^ r = Q * Q ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < Q ^ (r - 1) := pow_pos (by linarith) _
  have hpm : (0 : ℝ) ≤ ((A : ℝ) + 1) ^ m := by positivity
  have key : Q * Q ^ (r - 1) ≤ ((A : ℝ) + 1) ^ (m + 1) * Q ^ (r - 1) := by
    calc Q * Q ^ (r - 1) = Q ^ r := hQpow.symm
      _ ≤ q a (costlh a ε N r) := hr1
      _ ≤ ((A : ℝ) + 1) ^ m * q a (costlh a ε N (r - 1)) := hmono.trans hadd
      _ ≤ ((A : ℝ) + 1) ^ m * (((A : ℝ) + 1) * Q ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left hm1 hpm
      _ = ((A : ℝ) + 1) ^ (m + 1) * Q ^ (r - 1) := by rw [pow_succ]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith

/-! ### The prescription expansion with the windows of `c:ostrowski-local` -/

theorem bsamp_blockF_eq (m : ℕ) (F : (Fin m → ℕ) → ℤ) (v : ℕ) :
    blockF m F v = ∑ i ∈ Icc 2 (fibTop v + 1 - m), F (fun t => fibDigit (i + t) v) := rfl

/-- Paper: Section `cllt:block-transfer`, the prescription expansion (`blk_presc_expand`)
with the pieces of `c:ostrowski-local` at `a ≡ 1`: the first window `[0, h_1)`, the windows
`[h_{r−1}, h_r)`, `2 ≤ r ≤ J_t`, all of length `> m`, and the high word, of length at least `m`:
`e(ϑ f(v)) = ∑_q ∏_{1 ≤ r ≤ J_t} (factor of window r) · (high factor) · e(ϑ · crossing(q))`. -/
theorem bsamp_expand (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (ϑ : ℝ) (hh : ℕ → ℕ)
    (hh0 : hh 0 = 0) (Jt : ℕ) (hJt : 1 ≤ Jt) (hgap : ∀ r, 1 ≤ r → hh (r - 1) + m + 1 ≤ hh r)
    (v : ℕ) (htop : hh Jt + m ≤ fibTop v) :
    eR (ϑ * (blockF m F v : ℝ)) =
      ∑ q : Fin (Jt + 1) → (Fin m → Fin 2) × (Fin m → Fin 2),
        (∏ r ∈ Icc 1 Jt, bsampWinF m F (hh 1) ϑ r (bsampPr q (r - 1))
            (bsampDigW fibOneA (hh (r - 1)) (hh r) v)) *
          bsampHigh m F ϑ (hh Jt + 1) (bsampPr q Jt) v *
          eR (ϑ * (bsampCross F q : ℝ)) := by
  set c : ℕ → ℕ := fun k => if k = 0 then 2 else if k ≤ Jt then hh k + 1 else fibTop v + 1
    with hc
  have hc0 : c 0 = 2 := by simp [hc]
  have hcJ : c (Jt + 1) = fibTop v + 1 := by
    simp only [hc]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hcond : ∀ k ≤ Jt, c k + m ≤ c (k + 1) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have g1 := hgap 1 le_rfl
      rw [show 1 - 1 = 0 from rfl, hh0] at g1
      show c 0 + m ≤ c 1
      simp only [hc]
      split_ifs <;> first | contradiction | omega
    · by_cases hk1 : k + 1 ≤ Jt
      · have gk := hgap (k + 1) (by omega)
        rw [show k + 1 - 1 = k by omega] at gk
        simp only [hc]
        split_ifs <;> first | contradiction | omega
      · have hkJ : k = Jt := by omega
        subst hkJ
        simp only [hc]
        split_ifs <;> first | contradiction | omega
  have hδ : ∀ i, fibDigit i v ≤ 1 := fun i => fibDigit_le_one i v
  have hexp := blk_presc_expand m hm F ϑ (fun i => fibDigit i v) hδ Jt c hc0 hcond
  rw [hcJ] at hexp
  rw [bsamp_blockF_eq, hexp]
  refine sum_congr rfl fun q _ => ?_
  congr 1
  rw [Fin.prod_univ_castSucc]
  congr 1
  · -- the windows
    have hW : ∀ k : Fin Jt, blkPiece m F ϑ (fun i => fibDigit i v) (c (k.castSucc : ℕ))
        (c ((k.castSucc : ℕ) + 1)) (fun t => ((q k.castSucc).1 t : ℕ))
        (fun t => ((q k.castSucc).2 t : ℕ)) =
        bsampWinF m F (hh 1) ϑ ((k : ℕ) + 1) (bsampPr q k)
          (bsampDigW fibOneA (hh k) (hh ((k : ℕ) + 1)) v) := by
      intro k
      have hk := k.2
      have hpr : bsampPr q k =
          (fun t => ((q k.castSucc).1 t : ℕ), fun t => ((q k.castSucc).2 t : ℕ)) := by
        simp only [bsampPr, dite_eq_left (show (k : ℕ) < Jt + 1 by omega)]
        rfl
      rw [hpr, Fin.val_castSucc]
      unfold bsampWinF
      rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | hk0
      · rw [h0, ite_eq_left rfl, hc0]
        have e1 : c (0 + 1) = hh 1 + 1 := by
          simp only [hc]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [e1, hh0]
        have hh1 := hgap 1 le_rfl
        rw [show 1 - 1 = 0 from rfl, hh0] at hh1
        exact (bsamp_ret_eq m F ϑ (by omega) v _ _).symm
      · rw [ite_eq_right (by omega)]
        have e0 : c k = hh k + 1 := by
          simp only [hc]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have e1 : c ((k : ℕ) + 1) = hh ((k : ℕ) + 1) + 1 := by
          simp only [hc]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [e0, e1]
        have hg := hgap ((k : ℕ) + 1) (by omega)
        rw [show (k : ℕ) + 1 - 1 = k by omega] at hg
        exact (bsamp_PW_eq m F ϑ (by omega) v _ _).symm
    rw [Finset.prod_congr rfl (fun k _ => hW k), Fin.prod_univ_eq_prod_range (fun k =>
      bsampWinF m F (hh 1) ϑ (k + 1) (bsampPr q k) (bsampDigW fibOneA (hh k) (hh (k + 1)) v)) Jt,
      show Icc 1 Jt = Ico 1 (Jt + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
      prod_Ico_eq_prod_range, show Jt + 1 - 1 = Jt by omega]
    refine prod_congr rfl fun k _ => ?_
    rw [show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega]
  · -- the high word
    have hlast : ((Fin.last Jt : Fin (Jt + 1)) : ℕ) = Jt := rfl
    rw [hlast]
    have e1 : c Jt = hh Jt + 1 := by
      simp only [hc]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
    rw [e1, hcJ, bsamp_high_eq m F ϑ _ (by omega)]
    simp only [bsampPr, dite_eq_left (show Jt < Jt + 1 by omega)]
    rfl

end GelfondSarnak.LocalLaws
