import GelfondSarnak.PisotNumeration.COstKInt
import GelfondSarnak.PisotNumeration.COstBlock
import GelfondSarnak.PisotNumeration.COstCStatement

/-!
# Marked Ostrowski cube: circle points, cells and the translation by `α q_k`

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "It is translation by `α q_k`
on the circle: longer prefixes gain `q_k` with unchanged high-end state, so their arcs in
c:ostrowski-arcs translate exactly."

* periodicity of the cells, circle digits and `Z_h`;
* `costk_cell_shift`: a point `x' = x + α(v' - v) + ε` (mod `1`) with `x` at distance `≥ δ ≥ |ε|`
  inside its level-`H` arc lies in the cell of `v'` (same flag);
* `costk_trans_add`, `costk_trans_sub`: translation by `± α q_k` performs an admissible window
  change, and `Z_h` changes by the window difference.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Periodicity -/

lemma costk_inCell_add_int (h u : ℕ) (x : ℝ) (m : ℤ) :
    inCell a h u (x + m) ↔ inCell a h u x := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n - m, by push_cast; convert hn using 1; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨n + m, by push_cast; convert hn using 1; ring⟩

lemma costk_cellIndex_add_int (hb : Bounded a A) (h : ℕ) (x : ℝ) (m : ℤ) :
    cellIndex a h (x + m) = cellIndex a h x := by
  obtain ⟨hu, hx⟩ := cost_cellIndex_spec hb h x
  exact cost_cellIndex_eq hb hu ((costk_inCell_add_int h _ x m).mpr hx)

lemma costk_circDigit_add_int (hb : Bounded a A) (i : ℕ) (x : ℝ) (m : ℤ) :
    circDigit a i (x + m) = circDigit a i x := by
  unfold circDigit; rw [costk_cellIndex_add_int hb]

lemma costk_Z_add_int (hb : Bounded a A) (h : ℕ) (x : ℝ) (m : ℤ) :
    costcZ a h (x + m) = costcZ a h x := by
  unfold costcZ; exact sum_congr rfl fun i _ => costk_circDigit_add_int hb i x m

lemma costk_Z_eq (hb : Bounded a A) (h : ℕ) (x : ℝ) :
    costcZ a h x = ∑ j ∈ range h, digit a j (cellIndex a h x) := by
  unfold costcZ
  exact sum_congr rfl fun i hi => cost_circDigit_eq hb (mem_range.mp hi) x

/-! ### Cells -/

/-- The cell decomposition `x = α U_H(x) + s + n` with `s ∈ J_{H,c}`. -/
lemma costk_cell_decomp (hb : Bounded a A) (H : ℕ) (x : ℝ) :
    ∃ n : ℤ, x - alpha a * cellIndex a H x - n ∈ J a H (cflag a H (cellIndex a H x)) :=
  (cost_cellIndex_spec hb H x).2

lemma costk_mem_J_abs (hb : Bounded a A) {H c : ℕ} (hc : c ≤ 1) {s : ℝ} (hs : s ∈ J a H c) :
    |s| ≤ 1 / q a H :=
  (cost_J_abs_le hb hc hs).trans (cost_tPrev_le hb H)

/-- Paper: c:ostrowski-cube. A perturbation inside the margin keeps the cell: if
`x - α v - n` lies at distance `≥ δ` inside `J_{H, c(v)}`, `v' < q_H` has the same flag and
`|ε| ≤ δ`, then `x' = x + α (v' - v) + ε + m` lies in the cell of `v'`. -/
lemma costk_cell_shift (hb : Bounded a A) {H v v' : ℕ} {x x' ε δ : ℝ} {n m : ℤ}
    (hv' : v' < q a H) (hc : cflag a H v' = cflag a H v)
    (hs : x - alpha a * v - n ∈
      Set.Ico (Jleft a H (cflag a H v) + δ) (Jright a H (cflag a H v) - δ))
    (hε : |ε| ≤ δ) (hx' : x' = x + alpha a * ((v' : ℝ) - v) + ε + m) :
    cellIndex a H x' = v' := by
  refine cost_cellIndex_eq hb hv' ⟨n + m, ?_⟩
  obtain ⟨h1, h2⟩ := hs
  rw [abs_le] at hε
  rw [hc, J, Set.mem_Ico]
  push_cast
  constructor <;> rw [hx'] <;> nlinarith [hε.1, hε.2]

/-! ### Translation by `α q_k` -/

lemma costk_cflag_eq_of_digit {H u u' : ℕ} (h : digit a (H - 1) u' = digit a (H - 1) u) :
    cflag a H u' = cflag a H u := by
  unfold cflag; rw [h]

/-- Paper: c:ostrowski-cube. Translation by `α q_k` performs an admissible `+q_k` change on
the window `[lo, hi)`, `hi < h`, of the level-`h` cell index. -/
lemma costk_trans_add (hb : Bounded a A) {h k lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi)
    (hhh : hi < h) {x : ℝ} {W : ℕ → ℕ}
    (hW : costkAdm a k lo hi (fun j => digit a j (cellIndex a h x)) W) :
    cellIndex a h (x + alpha a * q a k) = cellIndex a h x + q a k ∧
      ∀ j, digit a j (cellIndex a h (x + alpha a * q a k)) =
        costkRepl (fun j => digit a j (cellIndex a h x)) W lo hi j := by
  set v := cellIndex a h x
  obtain ⟨hv, n, hn⟩ := cost_cellIndex_spec hb h x
  obtain ⟨hlt, hdig⟩ := costk_win_add hb hv hlo hlh hhh.le hW
  have hc : cflag a h (v + q a k) = cflag a h v := by
    refine costk_cflag_eq_of_digit ?_
    rw [hdig, costk_repl_out (by omega)]
  have he : cellIndex a h (x + alpha a * q a k) = v + q a k := by
    refine cost_cellIndex_eq hb hlt ⟨n, ?_⟩
    rw [hc]; convert hn using 1; push_cast; ring
  exact ⟨he, fun j => by rw [he, hdig]⟩

/-- Paper: c:ostrowski-cube. Translation by `-α q_k` performs an admissible `-q_k` change. -/
lemma costk_trans_sub (hb : Bounded a A) {h k lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi)
    (hhh : hi < h) {x : ℝ} {W : ℕ → ℕ}
    (hW : costkAdmNeg a k lo hi (fun j => digit a j (cellIndex a h x)) W) :
    cellIndex a h (x - alpha a * q a k) + q a k = cellIndex a h x ∧
      ∀ j, digit a j (cellIndex a h (x - alpha a * q a k)) =
        costkRepl (fun j => digit a j (cellIndex a h x)) W lo hi j := by
  set v := cellIndex a h x
  obtain ⟨hv, n, hn⟩ := cost_cellIndex_spec hb h x
  obtain ⟨hle, hdig⟩ := costk_win_sub hb hv hlo hlh hhh.le hW
  have hlt : v - q a k < q a h := lt_of_le_of_lt (Nat.sub_le _ _) hv
  have hc : cflag a h (v - q a k) = cflag a h v := by
    refine costk_cflag_eq_of_digit ?_
    rw [hdig, costk_repl_out (by omega)]
  have he : cellIndex a h (x - alpha a * q a k) = v - q a k := by
    refine cost_cellIndex_eq hb hlt ⟨n, ?_⟩
    rw [hc]; convert hn using 1; rw [Nat.cast_sub hle]; ring
  exact ⟨by rw [he]; omega, fun j => by rw [he, hdig]⟩

/-- The digit sum after a window change. -/
lemma costk_Z_repl (hb : Bounded a A) {h lo hi : ℕ} (hlh : lo ≤ hi) (hhh : hi ≤ h)
    {x x' : ℝ} {W : ℕ → ℕ}
    (hd : ∀ j, digit a j (cellIndex a h x') = costkRepl (fun j => digit a j (cellIndex a h x)) W
      lo hi j) :
    (costcZ a h x' : ℤ) = costcZ a h x + ∑ j ∈ Ico lo hi, ((W j : ℤ) - digit a j (cellIndex a h x)) := by
  rw [costk_Z_eq hb, costk_Z_eq hb, sum_congr rfl fun j _ => hd j]
  exact costk_sum_repl _ _ hlh hhh

/-- Circle digits below `h` after a window change. -/
lemma costk_circDigit_repl (hb : Bounded a A) {h lo hi : ℕ} {x x' : ℝ} {W : ℕ → ℕ}
    (hd : ∀ j, digit a j (cellIndex a h x') = costkRepl (fun j => digit a j (cellIndex a h x)) W
      lo hi j) {j : ℕ} (hj : j < h) :
    circDigit a j x' = costkRepl (fun j => circDigit a j x) W lo hi j := by
  rw [cost_circDigit_eq hb hj, hd]
  unfold costkRepl
  split_ifs
  · rfl
  · exact (cost_circDigit_eq hb hj x).symm

end GelfondSarnak.PisotNumeration.COst
