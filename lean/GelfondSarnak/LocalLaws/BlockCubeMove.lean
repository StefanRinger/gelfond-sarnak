import GelfondSarnak.LocalLaws.BlockCubeScore
import GelfondSarnak.LocalLaws.FibAvgIdentity
import GelfondSarnak.LocalLaws.FibBridge
import GelfondSarnak.PisotNumeration.COstKDom

/-!
# Block cube: the local moves and the block classes

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube` (cube of order two after the
reduction, inputs `u₀, u₁, u₂`), and Lemma `cllt:fibonacci-block-averaging` (the equivalence
relation). The vertices moved at a centre are `u₂ + c_s` and `u₂ + u₀ + c_s`; the translation of
`u₂` by `φ F_k` (`k = κ + 1`) is the circle translation by `α q_κ` of `PisotNumeration/COstK*` at
`a = fibOneA` up to an integer. At the reference stream `s = 0` (offset `0`) the two vertices carry
the patterns `e₀`, `e₁` before and `e₂`, `e₃` after the move (`BlockCubeDefect`); at an external
stream both vertices share one window word on `[κ - U, κ + U)` which admits the change on
`[κ - U', κ + U')`.

Deviation from the paper: the classes are the two-element orbits `{0, ±F_k e₂}` of this single
move (the paper allows more general legal translations inside a block); the equivalence relation
and the block factorization are proved for them directly.

* `bcFw`, `bcBw`: the forward and the changed domain at a centre;
* `bc_fw_move`, `bc_bw_move`: the move changes only the windows and maps the forward domain to
  the changed domain and back;
* `bcCls`, `bc_classes`: the block classes satisfy `FibClasses`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Translation of a single vertex -/

lemma bc_phi_shift (κ : ℕ) (x : ℝ) :
    x + φ * Nat.fib (κ + 1) =
      x + COst.alpha fibOneA * COst.q fibOneA κ + ((Nat.fib (κ + 1) : ℤ) : ℝ) := by
  rw [fib_alpha, fib_q]
  have h : φ - φ⁻¹ = 1 := by
    rw [Real.inv_goldenRatio]; unfold Real.goldenRatio Real.goldenConj; ring
  push_cast
  linear_combination (Nat.fib (κ + 1) : ℝ) * h

lemma bc_phi_shift_neg (κ : ℕ) (x : ℝ) :
    x - φ * Nat.fib (κ + 1) =
      x - COst.alpha fibOneA * COst.q fibOneA κ + ((-(Nat.fib (κ + 1) : ℤ) : ℤ) : ℝ) := by
  rw [fib_alpha, fib_q]
  have h : φ - φ⁻¹ = 1 := by
    rw [Real.inv_goldenRatio]; unfold Real.goldenRatio Real.goldenConj; ring
  push_cast
  linear_combination -(Nat.fib (κ + 1) : ℝ) * h

lemma bc_fib_digit_succ (j : ℕ) (x : ℝ) :
    fibCircDigit (j + 1) x = COst.circDigit fibOneA j x := (fib_circDigit j x).symm

/-- Paper: cllt:blockcube. Translation by `φ F_{κ+1}` performs an admissible `+q_κ` change on
the COst window `[lo, hi)`, i.e. on the circle digits `lo < i ≤ hi`. -/
theorem bc_vert_fwd {κ lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi) {x : ℝ} {W : ℕ → ℕ}
    (hW : COst.costkAdm fibOneA κ lo hi (fun j => COst.circDigit fibOneA j x) W) (i : ℕ) :
    fibCircDigit i (x + φ * Nat.fib (κ + 1)) =
      if lo < i ∧ i ≤ hi then W (i - 1) else fibCircDigit i x := by
  rcases i with _ | j
  · simp [fibCircDigit_zero]
  · rw [bc_fib_digit_succ, bc_fib_digit_succ, bc_phi_shift,
      COst.costk_circDigit_add_int fibOneA_bounded]
    have := (COst.costk_vert_fwd fibOneA_bounded (h := j + hi + 1) hlo hlh (by omega) hW).1 j
      (by omega)
    rw [this]
    unfold COst.costkRepl
    simp only [show (lo < j + 1 ∧ j + 1 ≤ hi) ↔ (lo ≤ j ∧ j < hi) by omega, Nat.add_sub_cancel]

/-- Paper: cllt:blockcube. Translation by `-φ F_{κ+1}`. -/
theorem bc_vert_bwd {κ lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi) {x : ℝ} {W : ℕ → ℕ}
    (hW : COst.costkAdmNeg fibOneA κ lo hi (fun j => COst.circDigit fibOneA j x) W) (i : ℕ) :
    fibCircDigit i (x - φ * Nat.fib (κ + 1)) =
      if lo < i ∧ i ≤ hi then W (i - 1) else fibCircDigit i x := by
  rcases i with _ | j
  · simp [fibCircDigit_zero]
  · rw [bc_fib_digit_succ, bc_fib_digit_succ, bc_phi_shift_neg,
      COst.costk_circDigit_add_int fibOneA_bounded]
    have := COst.costk_vert_bwd fibOneA_bounded (h := j + hi + 1) hlo hlh (by omega) hW j
      (by omega)
    rw [this]
    unfold COst.costkRepl
    simp only [show (lo < j + 1 ∧ j + 1 ≤ hi) ↔ (lo ≤ j ∧ j < hi) by omega, Nat.add_sub_cancel]

/-! ### Vertices, patterns and windows -/

variable {R : ℕ}

/-- The moved vertices `u₂ + b u₀ + c_s`. -/
def bcVert (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (s : Fin (R + 1)) (b : Bool) : ℝ :=
  u 2 + (if b then u 0 else 0) + c s

/-- Their COst circle digits. -/
def bcD (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) : Fin (R + 1) → Bool → ℕ → ℕ :=
  fun s b j => COst.circDigit fibOneA j (bcVert c u s b)

/-- The COst word `j ↦ e (j - κ)` of a pattern placed at the centre `κ`. -/
def bcPat (κ : ℕ) (e : ℤ → ℕ) : ℕ → ℕ := fun j => e ((j : ℤ) - κ)

/-- The translation vector `F_{κ+1} e₂`. -/
def bcVec (κ : ℕ) : Fin 3 → ℤ := fun i => if i = 2 then (Nat.fib (κ + 1) : ℤ) else 0

lemma bc_vec_ne (κ : ℕ) : bcVec κ ≠ 0 := by
  intro h
  have := congrFun h 2
  simp only [bcVec, ite_true, Pi.zero_apply, Nat.cast_eq_zero] at this
  exact absurd this (Nat.fib_pos.mpr (by omega)).ne'

lemma bc_vec_ne_neg (κ : ℕ) : bcVec κ ≠ -bcVec κ := by
  intro h
  have := congrFun h 2
  simp only [bcVec, ite_true, Pi.neg_apply] at this
  have h2 := Nat.fib_pos.mpr (show 0 < κ + 1 by omega)
  omega

lemma bc_vert_shift (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (n : ℤ) (s : Fin (R + 1)) (b : Bool) :
    bcVert c (fibShift u (fun i => if i = 2 then n else 0)) s b = bcVert c u s b + φ * n := by
  unfold bcVert fibShift
  simp only [ite_true, show (0 : Fin 3) ≠ 2 by decide, ite_false, Int.cast_zero, mul_zero,
    add_zero]
  ring

lemma bc_shift_vec (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (κ : ℕ) (s : Fin (R + 1)) (b : Bool) :
    bcVert c (fibShift u (bcVec κ)) s b = bcVert c u s b + φ * Nat.fib (κ + 1) := by
  have := bc_vert_shift c u (Nat.fib (κ + 1) : ℤ) s b
  push_cast at this
  exact this

lemma bc_shift_vec_neg (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (κ : ℕ) (s : Fin (R + 1))
    (b : Bool) : bcVert c (fibShift u (-bcVec κ)) s b = bcVert c u s b - φ * Nat.fib (κ + 1) := by
  have := bc_vert_shift c u (-(Nat.fib (κ + 1) : ℤ)) s b
  have e : (-bcVec κ) = fun i => if i = 2 then -(Nat.fib (κ + 1) : ℤ) else 0 := by
    funext i; simp only [bcVec, Pi.neg_apply]; split_ifs <;> simp
  rw [e, this]; push_cast; ring

lemma bc_D_add_int (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    bcD c (u + fibCastZ n) = bcD c u := by
  funext s b j
  unfold bcD bcVert
  have : (u + fibCastZ n) 2 + (if b then (u + fibCastZ n) 0 else 0) + c s =
      u 2 + (if b then u 0 else 0) + c s + ((n 2 + if b then n 0 else 0 : ℤ) : ℝ) := by
    simp only [Pi.add_apply, fibCastZ]; split_ifs <;> push_cast <;> ring
  rw [this, COst.costk_circDigit_add_int fibOneA_bounded]

/-- Paper: cllt:blockcube. The COst form of the translation by `φ F_{κ+1}`. -/
lemma bc_cvert_fwd {κ lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi) {x : ℝ} {W : ℕ → ℕ}
    (hW : COst.costkAdm fibOneA κ lo hi (fun j => COst.circDigit fibOneA j x) W) (j : ℕ) :
    COst.circDigit fibOneA j (x + φ * Nat.fib (κ + 1)) =
      COst.costkRepl (fun j => COst.circDigit fibOneA j x) W lo hi j := by
  rw [bc_phi_shift, COst.costk_circDigit_add_int fibOneA_bounded]
  exact (COst.costk_vert_fwd fibOneA_bounded (h := j + hi + 1) hlo hlh (by omega) hW).1 j
    (by omega)

/-- Paper: cllt:blockcube. The COst form of the translation by `-φ F_{κ+1}`. -/
lemma bc_cvert_bwd {κ lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi) {x : ℝ} {W : ℕ → ℕ}
    (hW : COst.costkAdmNeg fibOneA κ lo hi (fun j => COst.circDigit fibOneA j x) W) (j : ℕ) :
    COst.circDigit fibOneA j (x - φ * Nat.fib (κ + 1)) =
      COst.costkRepl (fun j => COst.circDigit fibOneA j x) W lo hi j := by
  rw [bc_phi_shift_neg, COst.costk_circDigit_add_int fibOneA_bounded]
  exact COst.costk_vert_bwd fibOneA_bounded (h := j + hi + 1) hlo hlh (by omega) hW j
    (by omega)

/-! ### The domains -/

/-- The fixed data of the moves: reference window `[κ - E₁, κ + E₁)`, external agreement window
`[κ - U, κ + U)`, external move window `[κ - U', κ + U')` (COst indices), and the defect words. -/
structure BcPar where
  L : ℕ
  E : ℕ
  E₁ : ℕ
  U : ℕ
  U' : ℕ
  e : Fin 4 → ℤ → ℕ

/-- Paper: cllt:blockcube. The forward domain at the centre `κ`. -/
def bcFw (p : BcPar) (κ : ℕ) (D : Fin (R + 1) → Bool → ℕ → ℕ) : Prop :=
  (∀ j, κ - p.E₁ ≤ j → j < κ + p.E₁ → D 0 false j = bcPat κ (p.e 0) j) ∧
  (∀ j, κ - p.E₁ ≤ j → j < κ + p.E₁ → D 0 true j = bcPat κ (p.e 1) j) ∧
  ∀ s : Fin (R + 1), s ≠ 0 → (∀ j, κ - p.U ≤ j → j < κ + p.U → D s false j = D s true j) ∧
    ∃ W, COst.costkAdm fibOneA κ (κ - p.U') (κ + p.U') (D s false) W

/-- Paper: cllt:blockcube. The changed domain at the centre `κ`. -/
def bcBw (p : BcPar) (κ : ℕ) (D : Fin (R + 1) → Bool → ℕ → ℕ) : Prop :=
  (∀ j, κ - p.E₁ ≤ j → j < κ + p.E₁ → D 0 false j = bcPat κ (p.e 2) j) ∧
  (∀ j, κ - p.E₁ ≤ j → j < κ + p.E₁ → D 0 true j = bcPat κ (p.e 3) j) ∧
  ∀ s : Fin (R + 1), s ≠ 0 → (∀ j, κ - p.U ≤ j → j < κ + p.U → D s false j = D s true j) ∧
    ∃ W, COst.costkAdmNeg fibOneA κ (κ - p.U') (κ + p.U') (D s false) W

/-- The conditions on the data at a centre `κ`. -/
structure BcOK (m : ℕ) (p : BcPar) (κ : ℕ) : Prop where
  hU' : 1 ≤ p.U'
  hU : p.U' ≤ p.U
  hE : p.U ≤ p.E₁
  hUm : p.U' + m ≤ p.U
  hEE : p.E + m + 2 ≤ p.E₁
  hL : p.L + 1 ≤ p.E
  hκ : p.E₁ + 1 ≤ κ
  fin : ∀ i, FibFinWord (p.e i)
  supp : ∀ i t, p.e i t ≠ 0 → -(p.E : ℤ) ≤ t ∧ t < p.E
  sum1 : fibcBk (κ + 1) (p.e 1) = fibcBk (κ + 1) (p.e 0) + Nat.fib (κ + 1 - p.L)
  sum2 : fibcBk (κ + 1) (p.e 2) = fibcBk (κ + 1) (p.e 0) + Nat.fib (κ + 1)
  sum3 : fibcBk (κ + 1) (p.e 3) = fibcBk (κ + 1) (p.e 1) + Nat.fib (κ + 1)

lemma bc_fw_congr (p : BcPar) (κ : ℕ) (hU' : 1 ≤ p.U') (hU : p.U' ≤ p.U) (hE : p.U ≤ p.E₁)
    {D D' : Fin (R + 1) → Bool → ℕ → ℕ}
    (h : ∀ s b j, κ - p.E₁ ≤ j → j < κ + p.E₁ → D s b j = D' s b j) :
    bcFw p κ D ↔ bcFw p κ D' := by
  unfold bcFw
  refine and_congr (forall_congr' fun j => imp_congr_right fun h1 => imp_congr_right fun h2 => by
    rw [h 0 false j h1 h2]) (and_congr (forall_congr' fun j => imp_congr_right fun h1 =>
    imp_congr_right fun h2 => by rw [h 0 true j h1 h2]) (forall_congr' fun s =>
    imp_congr_right fun _ => and_congr ?_ ?_))
  · exact forall_congr' fun j => imp_congr_right fun h1 => imp_congr_right fun h2 => by
      rw [h s false j (by omega) (by omega), h s true j (by omega) (by omega)]
  · exact exists_congr fun W => COst.costk_adm_congr (by omega) fun j h1 h2 =>
      h s false j (by omega) (by omega)

lemma bc_bw_congr (p : BcPar) (κ : ℕ) (hU' : 1 ≤ p.U') (hU : p.U' ≤ p.U) (hE : p.U ≤ p.E₁)
    {D D' : Fin (R + 1) → Bool → ℕ → ℕ}
    (h : ∀ s b j, κ - p.E₁ ≤ j → j < κ + p.E₁ → D s b j = D' s b j) :
    bcBw p κ D ↔ bcBw p κ D' := by
  unfold bcBw
  refine and_congr (forall_congr' fun j => imp_congr_right fun h1 => imp_congr_right fun h2 => by
    rw [h 0 false j h1 h2]) (and_congr (forall_congr' fun j => imp_congr_right fun h1 =>
    imp_congr_right fun h2 => by rw [h 0 true j h1 h2]) (forall_congr' fun s =>
    imp_congr_right fun _ => and_congr ?_ ?_))
  · exact forall_congr' fun j => imp_congr_right fun h1 => imp_congr_right fun h2 => by
      rw [h s false j (by omega) (by omega), h s true j (by omega) (by omega)]
  · exact exists_congr fun W => COst.costk_admNeg_congr (by omega) fun j h1 h2 =>
      h s false j (by omega) (by omega)

/-! ### The reference patterns -/

lemma bc_pat_sum {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (i : Fin 4) :
    ∑ j ∈ Ico (κ - p.E₁) (κ + p.E₁), bcPat κ (p.e i) j * COst.q fibOneA j =
      fibcBk (κ + 1) (p.e i) := by
  have hκ := hp.hκ
  have hEE := hp.hEE
  have hs : ∀ t, p.e i t ≠ 0 → t ∈ (Ico (κ - p.E₁) (κ + p.E₁)).image
      (fun j : ℕ => (j : ℤ) - κ) := fun t ht => by
    have := hp.supp i t ht
    exact mem_image.mpr ⟨(t + κ).toNat, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [fibc_bk_sum hs, sum_image fun j _ j' _ h => by simpa using h]
  refine sum_congr rfl fun j hj => ?_
  unfold bcPat
  rw [fib_q]
  congr 2
  simp only [mem_Ico] at hj
  omega

lemma bc_pat_adm {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (i : Fin 4) :
    COst.Admissible fibOneA (bcPat κ (p.e i)) := by
  have hκ := hp.hκ
  have hEE := hp.hEE
  have h0 : bcPat κ (p.e i) 0 = 0 := by
    by_contra h; have := hp.supp i _ h; omega
  refine ⟨by rw [h0]; simp [fibOneA], fun j hj => ⟨?_, fun h1 => ?_⟩⟩
  · simp only [fibOneA]; exact (hp.fin i).1 _
  · have := (hp.fin i).2.1 ((j : ℤ) - κ - 1)
    simp only [fibOneA] at h1
    unfold bcPat at h1 ⊢
    rw [show (((j - 1 : ℕ) : ℤ) - κ) = (j : ℤ) - κ - 1 by omega]
    have h2 := (hp.fin i).1 ((j : ℤ) - κ - 1)
    rw [show (j : ℤ) - κ - 1 + 1 = (j : ℤ) - κ by ring] at this
    omega

lemma bc_pat_end {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (i : Fin 4) :
    bcPat κ (p.e i) (κ - p.E₁) = 0 ∧ bcPat κ (p.e i) (κ + p.E₁ - 1) = 0 := by
  have hκ := hp.hκ
  have hEE := hp.hEE
  constructor <;> (by_contra h; have := hp.supp i _ h; omega)

lemma bc_ref_adm {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) :
    COst.costkAdm fibOneA κ (κ - p.E₁) (κ + p.E₁) (bcPat κ (p.e 0)) (bcPat κ (p.e 2)) ∧
    COst.costkAdm fibOneA κ (κ - p.E₁) (κ + p.E₁) (bcPat κ (p.e 1)) (bcPat κ (p.e 3)) ∧
    COst.costkAdmNeg fibOneA κ (κ - p.E₁) (κ + p.E₁) (bcPat κ (p.e 2)) (bcPat κ (p.e 0)) ∧
    COst.costkAdmNeg fibOneA κ (κ - p.E₁) (κ + p.E₁) (bcPat κ (p.e 3)) (bcPat κ (p.e 1)) := by
  have e0 := bc_pat_end hp 0
  have e1 := bc_pat_end hp 1
  have e2 := bc_pat_end hp 2
  have e3 := bc_pat_end hp 3
  have hq : COst.q fibOneA κ = Nat.fib (κ + 1) := fib_q κ
  refine ⟨⟨bc_pat_adm hp 2, by rw [e2.1, e0.1], by rw [e2.2, e0.2], ?_⟩,
    ⟨bc_pat_adm hp 3, by rw [e3.1, e1.1], by rw [e3.2, e1.2], ?_⟩,
    ⟨bc_pat_adm hp 0, by rw [e2.1, e0.1], by rw [e2.2, e0.2], ?_⟩,
    ⟨bc_pat_adm hp 1, by rw [e3.1, e1.1], by rw [e3.2, e1.2], ?_⟩⟩ <;>
    rw [bc_pat_sum hp, bc_pat_sum hp, hq]
  · exact hp.sum2
  · exact hp.sum3
  · exact hp.sum2.symm
  · exact hp.sum3.symm

lemma bc_fw_bw_disj {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (D : Fin (R + 1) → Bool → ℕ → ℕ)
    (h1 : bcFw p κ D) (h2 : bcBw p κ D) : False := by
  have hs := bc_pat_sum hp 0
  have hs2 := bc_pat_sum hp 2
  have : ∑ j ∈ Ico (κ - p.E₁) (κ + p.E₁), bcPat κ (p.e 0) j * COst.q fibOneA j =
      ∑ j ∈ Ico (κ - p.E₁) (κ + p.E₁), bcPat κ (p.e 2) j * COst.q fibOneA j :=
    sum_congr rfl fun j hj => by
      simp only [mem_Ico] at hj
      rw [← h1.1 j hj.1 hj.2, h2.1 j hj.1 hj.2]
  rw [hs, hs2, hp.sum2] at this
  have := Nat.fib_pos.mpr (show 0 < κ + 1 by omega)
  omega

/-! ### The moves -/

lemma bc_D_adm (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (s : Fin (R + 1)) (b : Bool) :
    COst.Admissible fibOneA (bcD c u s b) :=
  COst.costk_circDigit_adm fibOneA_bounded _

/-- Paper: cllt:blockcube. The forward move: the reference vertices get the patterns `e₂`, `e₃`
on the reference window, the external vertices the common word `W` on the external window. -/
theorem bc_fw_move {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} (hF : bcFw p κ (bcD c u)) :
    (∀ j, bcD c (fibShift u (bcVec κ)) 0 false j =
      COst.costkRepl (bcD c u 0 false) (bcPat κ (p.e 2)) (κ - p.E₁) (κ + p.E₁) j) ∧
    (∀ j, bcD c (fibShift u (bcVec κ)) 0 true j =
      COst.costkRepl (bcD c u 0 true) (bcPat κ (p.e 3)) (κ - p.E₁) (κ + p.E₁) j) ∧
    ∀ s : Fin (R + 1), s ≠ 0 → ∀ W,
      COst.costkAdm fibOneA κ (κ - p.U') (κ + p.U') (bcD c u s false) W → ∀ b j,
      bcD c (fibShift u (bcVec κ)) s b j =
        COst.costkRepl (bcD c u s b) W (κ - p.U') (κ + p.U') j := by
  have hκ := hp.hκ; have hE := hp.hE; have hU := hp.hU; have hU' := hp.hU'
  obtain ⟨r0, r1, r2, r3⟩ := bc_ref_adm hp
  refine ⟨fun j => ?_, fun j => ?_, fun s hs W hW b j => ?_⟩
  · unfold bcD; rw [bc_shift_vec]
    exact bc_cvert_fwd (by omega) (by omega)
      ((COst.costk_adm_congr (by omega) fun j h1 h2 => hF.1 j h1 h2).mpr r0) j
  · unfold bcD; rw [bc_shift_vec]
    exact bc_cvert_fwd (by omega) (by omega)
      ((COst.costk_adm_congr (by omega) fun j h1 h2 => hF.2.1 j h1 h2).mpr r1) j
  · unfold bcD; rw [bc_shift_vec]
    refine bc_cvert_fwd (by omega) (by omega) ?_ j
    cases b
    · exact hW
    · exact (COst.costk_adm_congr (by omega) fun j h1 h2 =>
        ((hF.2.2 s hs).1 j (by omega) (by omega))).mp hW

/-- Paper: cllt:blockcube. The backward move. -/
theorem bc_bw_move {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} (hB : bcBw p κ (bcD c u)) :
    (∀ j, bcD c (fibShift u (-bcVec κ)) 0 false j =
      COst.costkRepl (bcD c u 0 false) (bcPat κ (p.e 0)) (κ - p.E₁) (κ + p.E₁) j) ∧
    (∀ j, bcD c (fibShift u (-bcVec κ)) 0 true j =
      COst.costkRepl (bcD c u 0 true) (bcPat κ (p.e 1)) (κ - p.E₁) (κ + p.E₁) j) ∧
    ∀ s : Fin (R + 1), s ≠ 0 → ∀ W,
      COst.costkAdmNeg fibOneA κ (κ - p.U') (κ + p.U') (bcD c u s false) W → ∀ b j,
      bcD c (fibShift u (-bcVec κ)) s b j =
        COst.costkRepl (bcD c u s b) W (κ - p.U') (κ + p.U') j := by
  have hκ := hp.hκ; have hE := hp.hE; have hU := hp.hU; have hU' := hp.hU'
  obtain ⟨r0, r1, r2, r3⟩ := bc_ref_adm hp
  refine ⟨fun j => ?_, fun j => ?_, fun s hs W hW b j => ?_⟩
  · unfold bcD; rw [bc_shift_vec_neg]
    exact bc_cvert_bwd (by omega) (by omega)
      ((COst.costk_admNeg_congr (by omega) fun j h1 h2 => hB.1 j h1 h2).mpr r2) j
  · unfold bcD; rw [bc_shift_vec_neg]
    exact bc_cvert_bwd (by omega) (by omega)
      ((COst.costk_admNeg_congr (by omega) fun j h1 h2 => hB.2.1 j h1 h2).mpr r3) j
  · unfold bcD; rw [bc_shift_vec_neg]
    refine bc_cvert_bwd (by omega) (by omega) ?_ j
    cases b
    · exact hW
    · exact (COst.costk_admNeg_congr (by omega) fun j h1 h2 =>
        ((hB.2.2 s hs).1 j (by omega) (by omega))).mp hW

lemma bc_repl_in {d W : ℕ → ℕ} {lo hi j : ℕ} (h1 : lo ≤ j) (h2 : j < hi) :
    COst.costkRepl d W lo hi j = W j := COst.costk_repl_win h1 h2

lemma bc_repl_out {d W : ℕ → ℕ} {lo hi j : ℕ} (h : ¬ (lo ≤ j ∧ j < hi)) :
    COst.costkRepl d W lo hi j = d j := COst.costk_repl_out h

/-- Paper: cllt:blockcube. The forward move leads into the changed domain. -/
theorem bc_fw_to_bw {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} (hF : bcFw p κ (bcD c u)) : bcBw p κ (bcD c (fibShift u (bcVec κ))) := by
  have hκ := hp.hκ; have hE := hp.hE; have hU := hp.hU; have hU' := hp.hU'
  obtain ⟨m0, m1, m2⟩ := bc_fw_move hp hF
  refine ⟨fun j h1 h2 => by rw [m0, bc_repl_in h1 h2], fun j h1 h2 => by rw [m1, bc_repl_in h1 h2],
    fun s hs => ?_⟩
  obtain ⟨W, hW⟩ := (hF.2.2 s hs).2
  refine ⟨fun j h1 h2 => ?_, ⟨bcD c u s false, ?_⟩⟩
  · rw [m2 s hs W hW, m2 s hs W hW]
    by_cases hj : κ - p.U' ≤ j ∧ j < κ + p.U'
    · rw [bc_repl_in hj.1 hj.2, bc_repl_in hj.1 hj.2]
    · rw [bc_repl_out hj, bc_repl_out hj, (hF.2.2 s hs).1 j h1 h2]
  · have := COst.costk_adm_back (by omega) (bc_D_adm c u s false) hW
    have e : bcD c (fibShift u (bcVec κ)) s false =
        COst.costkRepl (bcD c u s false) W (κ - p.U') (κ + p.U') := funext (m2 s hs W hW false)
    rw [e]; exact this

/-- Paper: cllt:blockcube. The backward move leads into the forward domain. -/
theorem bc_bw_to_fw {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} (hB : bcBw p κ (bcD c u)) : bcFw p κ (bcD c (fibShift u (-bcVec κ))) := by
  have hκ := hp.hκ; have hE := hp.hE; have hU := hp.hU; have hU' := hp.hU'
  obtain ⟨m0, m1, m2⟩ := bc_bw_move hp hB
  refine ⟨fun j h1 h2 => by rw [m0, bc_repl_in h1 h2], fun j h1 h2 => by rw [m1, bc_repl_in h1 h2],
    fun s hs => ?_⟩
  obtain ⟨W, hW⟩ := (hB.2.2 s hs).2
  refine ⟨fun j h1 h2 => ?_, ⟨bcD c u s false, ?_⟩⟩
  · rw [m2 s hs W hW, m2 s hs W hW]
    by_cases hj : κ - p.U' ≤ j ∧ j < κ + p.U'
    · rw [bc_repl_in hj.1 hj.2, bc_repl_in hj.1 hj.2]
    · rw [bc_repl_out hj, bc_repl_out hj, (hB.2.2 s hs).1 j h1 h2]
  · have := COst.costk_admNeg_back (by omega) (bc_D_adm c u s false) hW
    have e : bcD c (fibShift u (-bcVec κ)) s false =
        COst.costkRepl (bcD c u s false) W (κ - p.U') (κ + p.U') := funext (m2 s hs W hW false)
    rw [e]; exact this

/-! ### The classes -/

open Classical in
/-- Paper: cllt:blockcube, cllt:fibonacci-block-averaging. The block class at the centre `κ`:
`{0, F_{κ+1} e₂}` on the forward domain, `{0, -F_{κ+1} e₂}` on the changed domain, `{0}`
otherwise. -/
def bcCls (p : BcPar) (κ : ℕ) (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) : Finset (Fin 3 → ℤ) :=
  if bcFw p κ (bcD c u) then {0, bcVec κ}
  else if bcBw p κ (bcD c u) then {0, -bcVec κ} else {0}

lemma bc_cls_cases {p : BcPar} {κ : ℕ} {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ}
    {a : Fin 3 → ℤ} (ha : a ∈ bcCls p κ c u) :
    a = 0 ∨ (bcFw p κ (bcD c u) ∧ a = bcVec κ) ∨ (bcBw p κ (bcD c u) ∧ a = -bcVec κ) := by
  unfold bcCls at ha
  split_ifs at ha with h1 h2
  · rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, mem_singleton.mp h⟩)
  · rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, mem_singleton.mp h⟩)
  · exact Or.inl (mem_singleton.mp ha)

lemma bc_cls_zero_mem (p : BcPar) (κ : ℕ) (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) :
    (0 : Fin 3 → ℤ) ∈ bcCls p κ c u := by
  unfold bcCls; split_ifs <;> simp

lemma bc_cls_congr {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ}
    {u u' : Fin 3 → ℝ}
    (h : ∀ s b j, κ - p.E₁ ≤ j → j < κ + p.E₁ → bcD c u' s b j = bcD c u s b j) :
    bcCls p κ c u' = bcCls p κ c u := by
  have h1 := bc_fw_congr p κ hp.hU' hp.hU hp.hE h
  have h2 := bc_bw_congr p κ hp.hU' hp.hU hp.hE h
  unfold bcCls
  by_cases hf : bcFw p κ (bcD c u)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (h1.mpr hf)), ite_eq_left_of_eq_true _ _ (eq_true hf)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hf (h1.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false hf)]
    by_cases hb : bcBw p κ (bcD c u)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (h2.mpr hb)), ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (h2.mp h)),
        ite_eq_right_of_eq_false _ _ (eq_false hb)]

lemma bc_cls_coord {p : BcPar} {κ : ℕ} {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ}
    {a : Fin 3 → ℤ} (ha : a ∈ bcCls p κ c u) (i : Fin 3) (hi : i ≠ 2) : a i = 0 := by
  rcases bc_cls_cases ha with h | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> simp [bcVec, hi]

/-- Paper: cllt:blockcube. A class move changes the digits only on the reference window. -/
theorem bc_move_out {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} {a : Fin 3 → ℤ} (ha : a ∈ bcCls p κ c u) (s : Fin (R + 1)) (b : Bool)
    (j : ℕ) (hj : ¬ (κ - p.E₁ ≤ j ∧ j < κ + p.E₁)) :
    bcD c (fibShift u a) s b j = bcD c u s b j := by
  have hκ := hp.hκ; have hE := hp.hE; have hU := hp.hU; have hU' := hp.hU'
  have hj' : ¬ (κ - p.U' ≤ j ∧ j < κ + p.U') := fun h => hj ⟨by omega, by omega⟩
  rcases bc_cls_cases ha with h | ⟨hF, h⟩ | ⟨hB, h⟩ <;> subst h
  · rw [fibavg_shift_zero]
  · obtain ⟨m0, m1, m2⟩ := bc_fw_move hp hF
    by_cases hs : s = 0
    · subst hs; cases b
      · rw [m0, bc_repl_out hj]
      · rw [m1, bc_repl_out hj]
    · obtain ⟨W, hW⟩ := (hF.2.2 s hs).2
      rw [m2 s hs W hW, bc_repl_out hj']
  · obtain ⟨m0, m1, m2⟩ := bc_bw_move hp hB
    by_cases hs : s = 0
    · subst hs; cases b
      · rw [m0, bc_repl_out hj]
      · rw [m1, bc_repl_out hj]
    · obtain ⟨W, hW⟩ := (hB.2.2 s hs).2
      rw [m2 s hs W hW, bc_repl_out hj']

/-- Paper: cllt:blockcube. On the reference window, the moved digits depend only on the
digits on the reference window. -/
theorem bc_move_det {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ}
    {u u' : Fin 3 → ℝ} {a : Fin 3 → ℤ} (ha : a ∈ bcCls p κ c u)
    (h : ∀ s b j, κ - p.E₁ ≤ j → j < κ + p.E₁ → bcD c u' s b j = bcD c u s b j)
    (s : Fin (R + 1)) (b : Bool) (j : ℕ) (h1 : κ - p.E₁ ≤ j) (h2 : j < κ + p.E₁) :
    bcD c (fibShift u' a) s b j = bcD c (fibShift u a) s b j := by
  have hκ := hp.hκ; have hE := hp.hE; have hU := hp.hU; have hU' := hp.hU'
  rcases bc_cls_cases ha with e | ⟨hF, e⟩ | ⟨hB, e⟩ <;> subst e
  · rw [fibavg_shift_zero, fibavg_shift_zero]; exact h s b j h1 h2
  · have hF' : bcFw p κ (bcD c u') := (bc_fw_congr p κ hp.hU' hp.hU hp.hE h).mpr hF
    obtain ⟨m0, m1, m2⟩ := bc_fw_move hp hF
    obtain ⟨m0', m1', m2'⟩ := bc_fw_move hp hF'
    by_cases hs : s = 0
    · subst hs; cases b
      · rw [m0, m0', bc_repl_in h1 h2, bc_repl_in h1 h2]
      · rw [m1, m1', bc_repl_in h1 h2, bc_repl_in h1 h2]
    · obtain ⟨W, hW⟩ := (hF.2.2 s hs).2
      have hW' : COst.costkAdm fibOneA κ (κ - p.U') (κ + p.U') (bcD c u' s false) W :=
        (COst.costk_adm_congr (by omega) fun j h1 h2 => (h s false j (by omega) (by omega)).symm).mp hW
      rw [m2 s hs W hW, m2' s hs W hW']
      by_cases hj : κ - p.U' ≤ j ∧ j < κ + p.U'
      · rw [bc_repl_in hj.1 hj.2, bc_repl_in hj.1 hj.2]
      · rw [bc_repl_out hj, bc_repl_out hj, h s b j h1 h2]
  · have hB' : bcBw p κ (bcD c u') := (bc_bw_congr p κ hp.hU' hp.hU hp.hE h).mpr hB
    obtain ⟨m0, m1, m2⟩ := bc_bw_move hp hB
    obtain ⟨m0', m1', m2'⟩ := bc_bw_move hp hB'
    by_cases hs : s = 0
    · subst hs; cases b
      · rw [m0, m0', bc_repl_in h1 h2, bc_repl_in h1 h2]
      · rw [m1, m1', bc_repl_in h1 h2, bc_repl_in h1 h2]
    · obtain ⟨W, hW⟩ := (hB.2.2 s hs).2
      have hW' : COst.costkAdmNeg fibOneA κ (κ - p.U') (κ + p.U') (bcD c u' s false) W :=
        (COst.costk_admNeg_congr (by omega) fun j h1 h2 =>
          (h s false j (by omega) (by omega)).symm).mp hW
      rw [m2 s hs W hW, m2' s hs W hW']
      by_cases hj : κ - p.U' ≤ j ∧ j < κ + p.U'
      · rw [bc_repl_in hj.1 hj.2, bc_repl_in hj.1 hj.2]
      · rw [bc_repl_out hj, bc_repl_out hj, h s b j h1 h2]

/-- Paper: cllt:fibonacci-block-averaging (equivalence relation). -/
theorem bc_cls_shift {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) {c : Fin (R + 1) → ℝ}
    {u : Fin 3 → ℝ} {a : Fin 3 → ℤ} (ha : a ∈ bcCls p κ c u) :
    bcCls p κ c (fibShift u a) = (bcCls p κ c u).image (· - a) := by
  rcases bc_cls_cases ha with e | ⟨hF, e⟩ | ⟨hB, e⟩ <;> subst e
  · rw [fibavg_shift_zero]; simp
  · have hB' := bc_fw_to_bw hp hF
    have hnF : ¬ bcFw p κ (bcD c (fibShift u (bcVec κ))) := fun h =>
      bc_fw_bw_disj hp _ h hB'
    unfold bcCls
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnF), ite_eq_left_of_eq_true _ _ (eq_true hB'),
      ite_eq_left_of_eq_true _ _ (eq_true hF), image_insert, image_singleton, zero_sub, sub_self,
      pair_comm]
  · have hF' := bc_bw_to_fw hp hB
    have hnF : ¬ bcFw p κ (bcD c u) := fun h => bc_fw_bw_disj hp _ h hB
    unfold bcCls
    rw [ite_eq_left_of_eq_true _ _ (eq_true hF'), ite_eq_right_of_eq_false _ _ (eq_false hnF),
      ite_eq_left_of_eq_true _ _ (eq_true hB), image_insert, image_singleton, zero_sub, neg_neg,
      sub_self, pair_comm]

end GelfondSarnak.LocalLaws
