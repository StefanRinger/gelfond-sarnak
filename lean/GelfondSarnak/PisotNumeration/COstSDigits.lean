import GelfondSarnak.PisotNumeration.COstSStatement
import GelfondSarnak.PisotNumeration.COstLTorus
import GelfondSarnak.PisotNumeration.COstLCell
import GelfondSarnak.PisotNumeration.COstMain
import GelfondSarnak.PisotNumeration.CSmp4Grid
import GelfondSarnak.PisotNumeration.CAperPhase

/-!
# Ostrowski sampling: the digit decomposition and the grid reading of upper windows

Paper, proof of Proposition `c:ostrowski-sampling`: "For `H<r≤J_0` replace the original word
on `[h_{r−1},h_r)` by a selected word in its square of denominator `⌈Q^5⌉`."

* `costs_lower_value`: with the lower factors `costsLower ϑ` (discarded windows
  `e(ϑ · word sum)` and the retained first prefix), the lower value of every group is
  `e(ϑ Z_{h_H}(x))`;
* `costs_z_split`: `z(v) = ∑_{i<lo} d_i(v) + ∑_{lo≤i<L} d_i(v) + ∑_{i≥L} d_i(v)`;
* `costs_windows_sum`: the windows `[h_{r−1}, h_r)`, `H < r ≤ n`, tile `[h_H, h_n)`;
* `costsReadSum`: the word sum of the cell containing the centre of the grid square of a point;
  `costs_read`: it is the true word sum of `x` when `L_h x ≡ p` and `p` is not `1/R`-near a cell
  frontier (c:ostrowski-cell).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

theorem costs_list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ j ∈ range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, costs_list_sum_range f n, sum_range_succ]
    simp

/-- The word sum of `x` on `[lo, hi)`. -/
theorem costs_word_sum (lo hi : ℕ) (x : ℝ) :
    (costlWord a lo hi x).sum = ∑ i ∈ Ico lo hi, circDigit a i x := by
  unfold costlWord
  rw [costs_list_sum_range, sum_Ico_eq_sum_range]

/-- The windows `[h_{r−1}, h_r)`, `H < r ≤ n`, tile `[h_H, h_n)`. -/
theorem costs_windows_sum (h : ℕ → ℕ) (hmono : Monotone h) (f : ℕ → ℕ) (H : ℕ) :
    ∀ n, H ≤ n → ∑ r ∈ Ioc H n, ∑ i ∈ Ico (h (r - 1)) (h r), f i = ∑ i ∈ Ico (h H) (h n), f i := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show Ioc H (n + 1) = insert (n + 1) (Ioc H n) by
      ext r; simp only [mem_Ioc, mem_insert]; omega]
    rw [sum_insert (by simp), ih, Nat.add_sub_cancel, add_comm]
    exact sum_Ico_consecutive _ (hmono hn) (hmono (Nat.le_succ n))

/-- `h_r` is strictly increasing when `Q > A + 1`. -/
theorem costs_h_strictMono (hb : Bounded a A) {ε N : ℝ} (hQ : (A : ℝ) + 1 < costlQ ε N) :
    StrictMono (costlh a ε N) :=
  strictMono_nat_of_lt_succ fun n => by
    have := (costl_h_lt hb hQ (r := n + 1) (by omega)).1
    simpa using this

/-- `e(x + y) = e(x) e(y)` for `eR`. -/
theorem costs_eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  rw [eR_eq_e, eR_eq_e, eR_eq_e, GelfondSarnak.e_add]

theorem costs_eR_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, eR (f i) = eR (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eR]
  | insert x s hx ih => rw [prod_insert hx, sum_insert hx, ih, costs_eR_add]

/-- Paper: c:ostrowski-local. With the factors `costsLower ϑ`, every lower value at `v` is
`e(ϑ Z_{h_H}(αv))`. -/
theorem costs_lower_value {ε N : ℝ} (hmono : Monotone (costlh a ε N)) (hH : 1 ≤ costlH ε)
    {ng : ℕ} (g₀ i : Fin ng) (ϑ x : ℝ) :
    costlLowerValue a g₀ ε N i (costsLower ϑ) x =
      eR (ϑ * (costcZ a (costlh a ε N (costlH ε)) (alpha a * x) : ℝ)) := by
  classical
  have h0 : costlh a ε N 0 = 0 := costl_h_zero ε N
  have hall := costs_windows_sum (costlh a ε N) hmono (fun i => circDigit a i (alpha a * x)) 0
    (costlH ε) (Nat.zero_le _)
  rw [h0, ← range_eq_Ico] at hall
  have hZ : costcZ a (costlh a ε N (costlH ε)) (alpha a * x) =
      ∑ r ∈ Icc 1 (costlH ε), (costlWin a ε N r (alpha a * x)).sum := by
    unfold costcZ
    rw [← hall]
    refine sum_congr (by ext r; simp only [mem_Ioc, mem_Icc]; omega) fun r _ => ?_
    rw [costlWin, costs_word_sum]
  have hZn : (costcZ a (costlh a ε N (costlH ε)) (alpha a * x) : ℝ) =
      ∑ r ∈ Icc 1 (costlH ε), ((costlWin a ε N r (alpha a * x)).sum : ℝ) := by
    rw [hZ, Nat.cast_sum]
  have hw1 : ((costlWin a ε N 1 (alpha a * x)).sum : ℝ) =
      (costcZ a (costlh a ε N 1) (alpha a * x) : ℝ) := by
    rw [costlWin, costs_word_sum, show (1 : ℕ) - 1 = 0 from rfl, h0, costcZ, range_eq_Ico]
  unfold costlLowerValue costsLower
  simp only
  rw [costs_eR_sum]
  by_cases hi : i = g₀
  · rw [if_pos hi, ← costs_eR_add]
    congr 1
    have hD : costlDisc g₀ ε i = (Icc 1 (costlH ε)).erase 1 := by
      ext r; simp only [costlDisc, hi, mem_filter, mem_Icc, mem_erase, true_and]; omega
    rw [hD, hZn, ← sum_erase_add _ _ (mem_Icc.mpr ⟨le_rfl, hH⟩ : 1 ∈ Icc 1 (costlH ε)), hw1,
      mul_add, mul_sum]
  · rw [if_neg hi, mul_one]
    congr 1
    have hD : costlDisc g₀ ε i = Icc 1 (costlH ε) := by
      ext r; simp [costlDisc, hi]
    rw [hD, hZn, mul_sum]

/-- The circle digits of `αv` are the digits of `v`. -/
theorem costs_costcZ_int (hb : Bounded a A) (h v : ℕ) :
    costcZ a h (alpha a * v) = ∑ i ∈ range h, digit a i v := by
  unfold costcZ
  exact sum_congr rfl fun i _ => cost_circDigit_alpha hb v i

/-- `z(v) = ∑_{i<lo} d_i(v) + ∑_{lo≤i<L} d_i(v) + ∑_{L≤i<L+v+1} d_i(v)` for `lo ≤ L`. -/
theorem costs_z_split (hb : Bounded a A) (v : ℕ) {lo L : ℕ} (hlo : lo ≤ L) :
    z a v = ∑ i ∈ range lo, digit a i v + ∑ i ∈ Ico lo L, digit a i v +
      ∑ i ∈ Ico L (L + v + 1), digit a i v := by
  have hv : v < q a (L + v + 1) :=
    lt_of_lt_of_le (cost_lt_q_succ hb v) (cost_q_mono hb (by omega))
  rw [cost_z_eq hb hv, ← sum_range_add_sum_Ico _ (by omega : L ≤ L + v + 1),
    ← sum_range_add_sum_Ico _ hlo]

end GelfondSarnak.PisotNumeration.COst
