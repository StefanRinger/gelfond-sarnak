import GelfondSarnak.PisotNumeration.COstKMeas
import GelfondSarnak.PisotNumeration.COstKOrbit

/-!
# Marked Ostrowski cube: forward and changed domains

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube` (cube order `a = 2`; the
general order is reduced to this case in `COstKRed`). The vertices are `y + c_i` and
`y + z + c_i`. At a center `k` with `a_{k+1} = a_*`:

"At each proper reference vertex change `(0, a_*-1, 0)` on `[k-1, k+2)` to `(0, a_*, 0)`. At the
full vertex change `(0, 1, a_*-1, 0, 0)` on `[k-2, k+3)` to `(0, 0, 0, 1, 0)`. Both gain `q_k`,
since `q_{k+1} = a_* q_k + q_{k-1}`, with digit-sum increments `1` and `1 - a_*`. At an external
stream use one common admissible word and change at every vertex."

* `costkFwPred`, `costkBwPred`: the forward and changed domains (window tests);
* `costk_vert_fwd`, `costk_vert_bwd`: translation by `± α q_k` at a single vertex;
* `costk_dom_fwd`, `costk_dom_bwd`: the local moves, the phase increment `a_* θ_{i₀}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Single vertices -/

lemma costk_circDigit_adm (hb : Bounded a A) (x : ℝ) : Admissible a (fun j => circDigit a j x) := by
  obtain ⟨h0, hj⟩ := cost_digit_adm hb (cellIndex a 1 x)
  refine ⟨?_, fun j hj1 => ?_⟩
  · simp only [circDigit]; exact h0
  · obtain ⟨b1, r1⟩ := (cost_digit_adm hb (cellIndex a (j + 1) x)).2 j hj1
    simp only
    rw [cost_circDigit_eq hb (show j < j + 1 by omega), cost_circDigit_eq hb (show j - 1 < j + 1 by
      omega)]
    exact ⟨b1, r1⟩

lemma costk_adm_circ (hb : Bounded a A) {h k lo hi : ℕ} (hlh : lo < hi) (hhh : hi < h) {x : ℝ}
    {W : ℕ → ℕ} :
    costkAdm a k lo hi (fun j => circDigit a j x) W ↔
      costkAdm a k lo hi (fun j => digit a j (cellIndex a h x)) W :=
  costk_adm_congr hlh fun j _ hj => cost_circDigit_eq hb (by omega) x

lemma costk_admNeg_circ (hb : Bounded a A) {h k lo hi : ℕ} (hlh : lo < hi) (hhh : hi < h) {x : ℝ}
    {W : ℕ → ℕ} :
    costkAdmNeg a k lo hi (fun j => circDigit a j x) W ↔
      costkAdmNeg a k lo hi (fun j => digit a j (cellIndex a h x)) W :=
  costk_admNeg_congr hlh fun j _ hj => cost_circDigit_eq hb (by omega) x

/-- Paper: c:ostrowski-cube. Translation by `α q_k` at a vertex whose window word admits the
change: the circle digits below `h` are replaced on the window and `Z_h` gains the window
difference. -/
lemma costk_vert_fwd (hb : Bounded a A) {h k lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi)
    (hhh : hi < h) {x : ℝ} {W : ℕ → ℕ} (hW : costkAdm a k lo hi (fun j => circDigit a j x) W) :
    (∀ j, j < h → circDigit a j (x + alpha a * q a k) =
      costkRepl (fun j => circDigit a j x) W lo hi j) ∧
    (costcZ a h (x + alpha a * q a k) : ℤ) =
      costcZ a h x + ∑ j ∈ Ico lo hi, ((W j : ℤ) - circDigit a j x) := by
  obtain ⟨_, hd⟩ := costk_trans_add hb hlo hlh hhh ((costk_adm_circ hb hlh hhh).mp hW)
  refine ⟨fun j hj => costk_circDigit_repl hb hd hj, ?_⟩
  rw [costk_Z_repl hb hlh.le hhh.le hd]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [← cost_circDigit_eq hb (show j < h by simp at hj; omega)]

/-- Paper: c:ostrowski-cube. Translation by `-α q_k`. -/
lemma costk_vert_bwd (hb : Bounded a A) {h k lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi)
    (hhh : hi < h) {x : ℝ} {W : ℕ → ℕ} (hW : costkAdmNeg a k lo hi (fun j => circDigit a j x) W) :
    (∀ j, j < h → circDigit a j (x - alpha a * q a k) =
      costkRepl (fun j => circDigit a j x) W lo hi j) := by
  obtain ⟨_, hd⟩ := costk_trans_sub hb hlo hlh hhh ((costk_admNeg_circ hb hlh hhh).mp hW)
  exact fun j hj => costk_circDigit_repl hb hd hj

/-! ### Windows of three and five digits -/

lemma costk_sum_Ico3 {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Ico (k - 1) (k + 2), f j = f (k - 1) + f k + f (k + 1) := by
  rw [sum_Ico_eq_sum_range, show k + 2 - (k - 1) = 3 by omega]
  simp only [sum_range_succ, sum_range_zero, zero_add, add_zero]
  rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]

lemma costk_sum_Ico5 {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Ico (k - 2) (k + 3), f j = f (k - 2) + f (k - 1) + f k + f (k + 1) + f (k + 2) := by
  rw [sum_Ico_eq_sum_range, show k + 3 - (k - 2) = 5 by omega]
  simp only [sum_range_succ, sum_range_zero, zero_add, add_zero]
  rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega,
    show k - 2 + 3 = k + 1 by omega, show k - 2 + 4 = k + 2 by omega]

/-! ### The reference words -/

/-- The proper reference word before the change: `(0, a_* - 1, 0)` on `[k-1, k+2)`. -/
def costkRefFwP (k s : ℕ) (D : ℕ → ℕ) : Prop := D (k - 1) = 0 ∧ D k = s - 1 ∧ D (k + 1) = 0

/-- The proper reference word after the change: `(0, a_*, 0)`. -/
def costkRefBwP (k s : ℕ) (D : ℕ → ℕ) : Prop := D (k - 1) = 0 ∧ D k = s ∧ D (k + 1) = 0

/-- The full reference word before the change: `(0, 1, a_* - 1, 0, 0)` on `[k-2, k+3)`. -/
def costkRefFwF (k s : ℕ) (D : ℕ → ℕ) : Prop :=
  D (k - 2) = 0 ∧ D (k - 1) = 1 ∧ D k = s - 1 ∧ D (k + 1) = 0 ∧ D (k + 2) = 0

/-- The full reference word after the change: `(0, 0, 0, 1, 0)`. -/
def costkRefBwF (k s : ℕ) (D : ℕ → ℕ) : Prop :=
  D (k - 2) = 0 ∧ D (k - 1) = 0 ∧ D k = 0 ∧ D (k + 1) = 1 ∧ D (k + 2) = 0

lemma costk_q_succ_eq {k s : ℕ} (hk : 1 ≤ k) (hs : a (k + 1) = s) :
    q a (k + 1) = s * q a k + q a (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [q_succ, hs, qPrev_succ, Nat.add_sub_cancel]

lemma costk_refP_adm (hb : Bounded a A) {k s : ℕ} (hk : 1 ≤ k) (hs : a (k + 1) = s) (hs1 : 1 ≤ s)
    {D : ℕ → ℕ} (hD : costkRefFwP k s D) : costkAdm a k (k - 1) (k + 2) D (costkSingle k s) := by
  obtain ⟨h1, h2, h3⟩ := hD
  refine ⟨costk_single_adm hb hk (by omega), ?_, ?_, ?_⟩
  · simp [costkSingle, h1, show k - 1 ≠ k by omega]
  · rw [show k + 2 - 1 = k + 1 by omega]; simp [costkSingle, h3]
  · rw [costk_sum_Ico3 _ hk, costk_sum_Ico3 _ hk]
    simp only [costkSingle, show k - 1 ≠ k by omega, show k + 1 ≠ k by omega, ite_false, ite_true,
      h1, h2, h3, zero_mul, zero_add, add_zero]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

lemma costk_refF_adm (hb : Bounded a A) {k s : ℕ} (hk : 2 ≤ k) (hs : a (k + 1) = s) (hs1 : 1 ≤ s)
    {D : ℕ → ℕ} (hD : costkRefFwF k s D) :
    costkAdm a k (k - 2) (k + 3) D (costkSingle (k + 1) 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD
  refine ⟨costk_single_adm hb (by omega) (hb.pos _ (by omega)), ?_, ?_, ?_⟩
  · simp [costkSingle, h1, show k - 2 ≠ k + 1 by omega]
  · rw [show k + 3 - 1 = k + 2 by omega]; simp [costkSingle, h5]
  · rw [costk_sum_Ico5 _ hk, costk_sum_Ico5 _ hk]
    simp only [costkSingle, show k - 2 ≠ k + 1 by omega, show k - 1 ≠ k + 1 by omega,
      show k ≠ k + 1 by omega, show k + 2 ≠ k + 1 by omega, ite_false, ite_true,
      h1, h2, h3, h4, h5, zero_mul, zero_add, add_zero, one_mul]
    rw [costk_q_succ_eq (by omega) hs]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

lemma costk_refP_admNeg (hb : Bounded a A) {k s : ℕ} (hk : 1 ≤ k) (hs : a (k + 1) = s)
    (hs1 : 1 ≤ s) {D : ℕ → ℕ} (hD : costkRefBwP k s D) :
    costkAdmNeg a k (k - 1) (k + 2) D (costkSingle k (s - 1)) := by
  obtain ⟨h1, h2, h3⟩ := hD
  refine ⟨costk_single_adm hb hk (by omega), ?_, ?_, ?_⟩
  · simp [costkSingle, h1, show k - 1 ≠ k by omega]
  · rw [show k + 2 - 1 = k + 1 by omega]; simp [costkSingle, h3]
  · rw [costk_sum_Ico3 _ hk, costk_sum_Ico3 _ hk]
    simp only [costkSingle, show k - 1 ≠ k by omega, show k + 1 ≠ k by omega, ite_false, ite_true,
      h1, h2, h3, zero_mul, zero_add, add_zero]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

lemma costk_refF_admNeg (hb : Bounded a A) {k s : ℕ} (hk : 2 ≤ k) (hs : a (k + 1) = s)
    (hs1 : 1 ≤ s) {D : ℕ → ℕ} (hD : costkRefBwF k s D) :
    costkAdmNeg a k (k - 2) (k + 3) D (costkPair k (s - 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD
  refine ⟨costk_pair_adm hb hk (by omega), ?_, ?_, ?_⟩
  · simp [costkPair, h1, show k - 2 ≠ k - 1 by omega, show k - 2 ≠ k by omega]
  · rw [show k + 3 - 1 = k + 2 by omega]
    simp [costkPair, h5, show k + 2 ≠ k - 1 by omega]
  · rw [costk_sum_Ico5 _ hk, costk_sum_Ico5 _ hk]
    simp only [costkPair, show k - 2 ≠ k - 1 by omega, show k - 2 ≠ k by omega,
      show k ≠ k - 1 by omega, show k + 1 ≠ k - 1 by omega, show k + 1 ≠ k by omega,
      show k + 2 ≠ k - 1 by omega, show k + 2 ≠ k by omega, ite_false, ite_true,
      h1, h2, h3, h4, h5, zero_mul, zero_add, add_zero, one_mul]
    rw [costk_q_succ_eq (by omega) hs]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

end GelfondSarnak.PisotNumeration.COst
