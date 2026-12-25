import GelfondSarnak.LocalLaws.FibCells
import GelfondSarnak.PisotNumeration.COstLCell

/-!
# Localization and margins (first part), cylinder replacement

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-localization` and the first step of
the proof of `cllt:fibonacci-block-averaging`:
* `fibLocB_holds : FibLocB` (the identities cllt:fibonacci-B, Binet);
* `fibLocExterior_holds : FibLocExterior` (exterior agreement: circle expansions and the
  irrationality of `φ`);
* `fibCylinderReplacement_holds : FibCylinderReplacement`;
* `fibLocMargin_holds : FibLocMargin` (the last assertion of the lemma);
* `fibLocShift_holds : FibLocShift` (cllt:fibonacci-shift, with `k₀ = 2(|a| + |b|) + 2`).

The low digits use `PisotNumeration.COst.costl_vol_cell_ne` (cells of `x` and `x + t` differ on a set of
measure `≤ 2 F_h |t|`), the high digits the cylinder replacement and a count of the at most
`4 |n|` values whose top digit or range changes under `v ↦ v + n`.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### The identities cllt:fibonacci-B -/

lemma fib_phi_mul_fib (k : ℕ) : φ * (Nat.fib k : ℝ) = Nat.fib (k + 1) - ψ ^ k := by
  rw [Real.coe_fib_eq, Real.coe_fib_eq]
  have h5 : √5 ≠ 0 := by positivity
  have hs : φ - ψ = √5 := Real.goldenRatio_sub_goldenConj
  field_simp
  rw [pow_succ, pow_succ, ← hs]; ring

/-- Paper: cllt:fibonacci-B. -/
theorem fibLocB_holds : FibLocB := by
  intro k a b
  refine ⟨?_, ⟨a * Nat.fib (k + 1) + b * Nat.fib (k + 2), ?_⟩⟩
  · unfold fibB fibVal fibConj
    push_cast
    rw [Real.coe_fib_eq, Real.coe_fib_eq]
    ring
  · unfold fibB fibConj
    push_cast
    have e1 := fib_phi_mul_fib k
    have e2 := fib_phi_mul_fib (k + 1)
    linear_combination (a : ℝ) * e1 + (b : ℝ) * e2

/-! ### Exterior agreement -/

lemma fib_phi_int_eq {m z : ℤ} (h : φ * m = z) : m = 0 := by
  by_contra hm
  have := (Real.goldenRatio_irrational.intCast_mul hm).ne_int z
  exact this (by rw [mul_comm]; exact h)

/-- Paper: cllt:fibonacci-localization (proof), exterior agreement. -/
theorem fibLocExterior_holds : FibLocExterior := by
  intro x n lo hi hag
  obtain ⟨N1, h1⟩ := fib_circle_expansion x
  obtain ⟨N2, h2⟩ := fib_circle_expansion (x + φ * n)
  set d : ℕ → ℤ := fun i => (fibCircDigit i (x + φ * n) : ℤ) - fibCircDigit i x with hd
  have hsub := h2.sub h1
  have hfin : HasSum (fun i : ℕ => -(ψ ^ i * (fibCircDigit i (x + φ * n) : ℝ)) -
      -(ψ ^ i * (fibCircDigit i x : ℝ)))
      (∑ i ∈ Ico lo hi, (-(ψ ^ i * (fibCircDigit i (x + φ * n) : ℝ)) -
        -(ψ ^ i * (fibCircDigit i x : ℝ)))) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi' => ?_
    rw [mem_Ico] at hi'
    rw [hag i (by omega)]; ring
  have heq := hsub.unique hfin
  -- `φ D = Z - ∑ d_i ψ^i`
  set D : ℤ := ∑ i ∈ Ico lo hi, d i * Nat.fib i with hD
  set Z : ℤ := ∑ i ∈ Ico lo hi, d i * Nat.fib (i + 1) with hZ
  have hφD : φ * (D : ℝ) = Z + ∑ i ∈ Ico lo hi, (-(ψ ^ i * (fibCircDigit i (x + φ * n) : ℝ)) -
      -(ψ ^ i * (fibCircDigit i x : ℝ))) := by
    simp only [hD, hZ, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := fib_phi_mul_fib i
    simp only [hd, Int.cast_sub, Int.cast_natCast]
    linear_combination ((fibCircDigit i (x + φ * n) : ℝ) - fibCircDigit i x) * this
  rw [← heq] at hφD
  have key : φ * ((D - n : ℤ) : ℝ) = ((Z + N1 - N2 : ℤ) : ℝ) := by
    push_cast; linarith
  have := fib_phi_int_eq key
  change D = n
  omega

/-! ### Cylinder replacement -/

lemma fibLow_congr (h v v' : ℕ) (hd : ∀ j, j < h → fibDigit j v = fibDigit j v') :
    fibLow h v = fibLow h v' := by
  unfold fibLow; exact sum_congr rfl fun j hj => by rw [hd j (mem_range.1 hj)]

/-- Paper: cllt:fibonacci-block-averaging (proof): a legal cylinder replacement with equal top
digit is the circle translation by `φ (u' - u)` and preserves every higher digit. -/
theorem fibCylinderReplacement_holds : FibCylinderReplacement := by
  intro h u u' hh hu hu' htop x
  have hshift : ∀ (V V' : ℕ) (n : ℤ), (V' : ℝ) - V = (u' : ℝ) - u →
      x + φ * ((u' : ℝ) - u) - V' * φ - n = x - V * φ - n := by
    intro V V' n e; rw [← e]; ring
  refine ⟨?_, fun hx i hi => ?_⟩
  · constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hshift u u' n rfl, ← htop]; exact hn
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hshift u u' n rfl, ← htop] at hn; exact hn
  -- the level-`H` cell of `x`, `H = i + 1 > h`
  set H := i + 1 with hH
  obtain ⟨hV, hVx⟩ := fibCircWord_spec H (by omega) x
  set V := fibCircWord H x with hVdef
  have hcu : fibCircWord h x = u := fibCircWord_eq hh hu hx
  -- digits of `V` below `h` are those of `u`
  have hlowd : ∀ j, j < h → fibDigit j V = fibDigit j u := by
    intro j hj
    rw [← fibCircDigit_eq_word (by omega) (by omega) x, fibCircDigit_eq_word hj hh x, hcu]
  have hlow : fibLow h V = u := by
    rw [fibLow_congr h V u hlowd, fib_eq_fibLow h u (by omega) hu]
  -- the block of `V` on `[h, H)`
  set w := fibWordOf h H V with hw
  have hwl : FibLegalOn w h H := fibWordOf_legal' h H V
  have hsplit := fibLow_split h H V (by omega)
  rw [fib_eq_fibLow H V (by omega) hV, hlow, ← fibWordVal_wordOf] at hsplit
  set M := fibWordVal w h H with hM
  have hR : fibPolyR w h = Nat.fib (h - fibDigit h V) := by
    unfold fibPolyR; rw [hw]; unfold fibWordOf
    simp only [le_refl, show h < H by omega, and_self, ↓reduceIte]
  have hu'R : u' < fibPolyR w h := by
    rw [hR]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (fibDigit_le_one h V) with h0 | h1
    · rw [h0, Nat.sub_zero]; exact hu'
    · rw [h1]
      have hd0 : fibDigit (h - 1) V = 0 := by
        have := fibDigit_not_adj (h - 1) V
        rw [show h - 1 + 1 = h by omega, h1] at this
        have := fibDigit_le_one (h - 1) V; omega
      rw [hlowd (h - 1) (by omega), htop] at hd0
      rw [fib_lt_fib_iff (by omega)]
      intro j hj
      rcases eq_or_lt_of_le hj with e | hlt
      · rw [← e]; exact hd0
      · exact (fib_lt_fib_iff (by omega)).1 hu' j (by omega)
  obtain ⟨hV'lt, hV'w⟩ := fib_digits_of_block h H w hh (by omega) hwl (M + u') (by omega)
    (by omega)
  have hdigi : fibDigit i (M + u') = fibDigit i V := by
    have e := congrFun hV'w i
    rw [hw] at e
    unfold fibWordOf at e
    simp only [show h ≤ i by omega, show i < H by omega, and_self, ↓reduceIte] at e
    exact e
  have hArc : FibInArc H (M + u') (x + φ * ((u' : ℝ) - u)) := by
    obtain ⟨n, hn⟩ := hVx
    refine ⟨n, ?_⟩
    rw [hshift V (M + u') n (by rw [hsplit]; push_cast; ring),
      show H - 1 = i by omega, hdigi]
    rw [show H - 1 = i by omega] at hn
    exact hn
  unfold fibCircDigit
  rw [← hH, fibCircWord_eq (by omega) hV'lt hArc, hdigi]

/-! ### Cells read along `L_h` -/

/-- The cell of `L_h(x)` in the interior of a polygon gives the circle cell of `x` at level `h`,
with index the (integer) first linear coordinate. -/
lemma fib_line_cell (a h : ℕ) (ha : 2 ≤ a) (hah : a < h) (x : ℝ) (w : ℕ → ℕ)
    (hw : FibLegalOn w a h) (n : Fin 2 → ℤ)
    (hy : fibL h x - fibCastZ n ∈ interior (fibPolygon w a h)) :
    ∃ v : ℕ, v < Nat.fib h ∧ w = fibWordOf a h v ∧
      (v : ℝ) = fibLam1 h (fibL h x - fibCastZ n) ∧ FibInArc h v x := by
  have hstrict := fib_interior_strict w a h _ hy
  obtain ⟨v', hv', hwv, hk, hN⟩ :=
    fib_tiling_solution a h ha hah _ w n hw (interior_subset hy)
  have hid := fib_polyX_identity h (by omega) (fibL h x) n
  rw [hk] at hid
  rw [fib_polyX_fibL] at hN hid
  rw [Int.cast_natCast] at hid
  set N := fibJ h n + (-1) ^ h * fibLamZ h n
  have hb : w (h - 1) = fibDigit (h - 1) v' := by
    rw [hwv]; unfold fibWordOf
    simp only [show a ≤ h - 1 by omega, show h - 1 < h by omega, and_self, ↓reduceIte]
  have hr := pow_pos fib_r_pos h
  have hlow : (if fibDigit (h - 1) v' = 0 then -φ else -φ⁻¹) * φ⁻¹ ^ h <
      (-1) ^ h * x - (-1) ^ h * (v' : ℝ) * φ - N := by
    rw [← hid, ← hb]
    have : fibPolyB w h * φ⁻¹ ^ h < fibLam2 (fibL h x - fibCastZ n) * φ⁻¹ ^ h :=
      mul_lt_mul_of_pos_right hstrict hr
    unfold fibPolyB at this
    linarith
  have hArc : FibInArc h v' x := by
    by_cases he : Even h
    · have := (fibArcI_even h _ he _).1 hN
      rw [he.neg_one_pow] at this
      exact ⟨N, by simpa using this⟩
    · have hneg : (-1 : ℝ) ^ h = -1 := (Nat.not_even_iff_odd.1 he).neg_one_pow
      have h2 := hN.2
      rw [hneg] at hlow h2
      refine ⟨-N, ?_, ?_⟩
      · unfold fibArcLeft; simp only [he, ↓reduceIte, fib_zpow_neg_nat]
        push_cast; linarith
      · unfold fibArcRight
        simp only [he, ↓reduceIte, fib_zpow_one_sub', fib_zpow_neg_one_sub]
        by_cases hc : fibDigit (h - 1) v' = 0
        · simp only [hc, ↓reduceIte, neg_mul] at hlow ⊢; push_cast; linarith
        · simp only [hc, ↓reduceIte, neg_mul] at hlow ⊢; push_cast; linarith
  refine ⟨v', hv', hwv, ?_, hArc⟩
  have h0 := (fib_lam_fibL h x).1
  rw [fibLam1_sub, h0]
  have : ((⌊(0 : ℝ)⌋ - fibLamZ h n : ℤ) : ℝ) = v' := by rw [← h0, hk]; simp
  rw [← this]; simp

/-! ### Margins -/

lemma fibL_add (h : ℕ) (x y : ℝ) : fibL h (x + y) = fibL h x + fibL h y := by
  funext i; fin_cases i <;> simp [fibL] <;> ring

lemma fibLam1_add (h : ℕ) (y z : Fin 2 → ℝ) : fibLam1 h (y + z) = fibLam1 h y + fibLam1 h z := by
  simp only [fibLam1, Pi.add_apply]; ring

lemma fibP_norm_le (h : ℕ) (N : ℝ) : ‖fibP h N‖ ≤ |N| * φ ^ (-(h : ℤ)) := by
  have hr := pow_pos fib_r_pos h
  have hp : φ⁻¹ ^ (h + 1) ≤ φ⁻¹ ^ h := pow_le_pow_of_le_one fib_r_pos.le fib_r_lt_one.le (by omega)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; fin_cases i
  · simp only [fibP, Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul,
      fib_zpow_neg_nat, abs_of_pos hr]
    rw [mul_comm]
  · simp only [fibP, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
      abs_mul, fib_zpow_neg_nat, fib_zpow_neg_nat_sub_one, abs_of_pos (pow_pos fib_r_pos (h + 1))]
    rw [mul_comm |N|]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

/-- Paper: cllt:fibonacci-localization, last assertion (margins). -/
theorem fibLocMargin_holds : FibLocMargin := by
  rintro b h hb hbh x w δ hw ⟨n, hball⟩ N hN i hi
  have hpN := fibP_norm_le h (N : ℝ)
  have hδ : 0 < δ := lt_of_le_of_lt (by positivity) hN
  set z := fibL h x - fibCastZ n with hz
  have hballz : Metric.ball z δ ⊆ fibPolygon w b h := fun y hy =>
    hball y (by rw [Metric.mem_ball, dist_eq_norm] at hy; exact hy)
  have hzi : z ∈ interior (fibPolygon w b h) :=
    interior_maximal hballz Metric.isOpen_ball (Metric.mem_ball_self hδ)
  obtain ⟨m, hm⟩ := (fibCellsLift_holds.1 h N)
  have hz' : fibL h (x + φ * N) - fibCastZ (n - m) = z + fibP h N := by
    rw [fibL_add, hz]
    have e : fibL h (φ * N) = fibP h N - fibCastZ m := by
      rw [show fibCastZ m = fun i => (m i : ℝ) from rfl, ← hm]; ring_nf
    rw [e]
    funext j; simp only [fibCastZ, Pi.add_apply, Pi.sub_apply, Int.cast_sub]; ring
  have hz'i : fibL h (x + φ * N) - fibCastZ (n - m) ∈ interior (fibPolygon w b h) := by
    rw [hz']
    refine interior_maximal (t := Metric.ball (z + fibP h N) (δ - ‖fibP h N‖)) ?_
      Metric.isOpen_ball (Metric.mem_ball_self (show 0 < δ - ‖fibP h N‖ by linarith))
    intro y hy
    refine hballz ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - z‖ = ‖(y - (z + fibP h N)) + fibP h N‖ := by congr 1; abel
      _ ≤ ‖y - (z + fibP h N)‖ + ‖fibP h N‖ := norm_add_le _ _
      _ < δ := by linarith
  obtain ⟨v, hv, hwv, hvl, hvx⟩ := fib_line_cell b h hb hbh x w hw n hzi
  obtain ⟨v', hv', hwv', hvl', hvx'⟩ := fib_line_cell b h hb hbh (x + φ * N) w hw (n - m) hz'i
  have hvv : (v' : ℝ) - v = N := by
    rw [hvl', hvl, hz', fibLam1_add, (fib_lam_fibP h N).1]; ring
  have hdw : ∀ j, b ≤ j → j < h → fibDigit j v = w j ∧ fibDigit j v' = w j := by
    intro j hj1 hj2
    constructor
    · rw [hwv]; unfold fibWordOf; simp only [hj1, hj2, and_self, ↓reduceIte]
    · rw [hwv']; unfold fibWordOf; simp only [hj1, hj2, and_self, ↓reduceIte]
  by_cases hih : i < h
  · rw [fibCircDigit_eq_word hih (by omega), fibCircDigit_eq_word hih (by omega),
      fibCircWord_eq (by omega) hv hvx, fibCircWord_eq (by omega) hv' hvx',
      (hdw i hi hih).1, (hdw i hi hih).2]
  · have htop : fibDigit (h - 1) v = fibDigit (h - 1) v' := by
      rw [(hdw (h - 1) (by omega) (by omega)).1, (hdw (h - 1) (by omega) (by omega)).2]
    have := (fibCylinderReplacement_holds h v v' (by omega) hv hv' htop x).2 hvx i (by omega)
    rw [hvv] at this
    exact this

/-! ### Shifts by `φ B_k(u)` -/

lemma fibCircWord_add_int (h : ℕ) (x : ℝ) (m : ℤ) : fibCircWord h (x + m) = fibCircWord h x := by
  by_cases hh : 2 ≤ h
  · obtain ⟨h1, h2⟩ := fibCircWord_spec h hh x
    exact fibCircWord_eq hh h1 ((fibInArc_add_int h _ x m).2 h2)
  · rw [fibCircWord_small h (by omega), fibCircWord_small h (by omega)]

lemma fibArc_len (h c : ℕ) (hh : 2 ≤ h) :
    fibArcLeft h c ≤ fibArcRight h c ∧ fibArcRight h c - fibArcLeft h c ≤ φ ^ 2 * φ⁻¹ ^ h ∧
      φ ^ 2 * φ⁻¹ ^ h ≤ 1 := by
  have hr := pow_pos fib_r_pos h
  have hφ1 := Real.one_lt_goldenRatio
  have hrl : φ⁻¹ ≤ φ := by linarith [fib_r_lt_one]
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have h3 : φ ^ 2 * φ⁻¹ ^ h ≤ 1 := by
    have : φ⁻¹ ^ h ≤ φ⁻¹ ^ 2 := pow_le_pow_of_le_one fib_r_pos.le fib_r_lt_one.le hh
    calc φ ^ 2 * φ⁻¹ ^ h ≤ φ ^ 2 * φ⁻¹ ^ 2 := by gcongr
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  refine ⟨?_, ?_, h3⟩ <;> unfold fibArcLeft fibArcRight <;>
    simp only [fib_zpow_neg_nat, fib_zpow_one_sub', fib_zpow_neg_one_sub] <;> split_ifs <;>
    nlinarith [mul_pos fib_r_pos hr]

lemma fib_vol_cell_le (H u : ℕ) (hH : 2 ≤ H) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ FibInArc H u x} ≤
      ENNReal.ofReal (φ ^ 2 * φ⁻¹ ^ H) := by
  obtain ⟨h1, h2, h3⟩ := fibArc_len H (fibDigit (H - 1) u) hH
  have := COst.cost_periodic_Ico_volume (u * φ) (fibArcLeft H (fibDigit (H - 1) u))
    (fibArcRight H (fibDigit (H - 1) u)) h1 (h2.trans h3)
  unfold FibInArc fibArc
  rw [this]
  exact ENNReal.ofReal_le_ofReal h2

lemma fib_vol_word_ne (h : ℕ) (hh : 2 ≤ h) (t : ℝ) (ht : |t| ≤ 1) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWord h (x + t) ≠ fibCircWord h x} ≤
      ENNReal.ofReal (2 * Nat.fib h * |t|) := by
  have hq : COst.q fibOneA (h - 1) = Nat.fib h := fib_q_pred h (by omega)
  have hc : ∀ y, COst.cellIndex fibOneA (h - 1) y = fibCircWord h y := fib_cellIndex h hh
  have hconv : ∀ s : ℝ, 0 ≤ s →
      ((2 * COst.q fibOneA (h - 1) : ℕ) : ENNReal) * ENNReal.ofReal s =
        ENNReal.ofReal (2 * Nat.fib h * s) := by
    intro s hs
    rw [hq, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    push_cast; rfl
  rcases le_or_gt 0 t with h0 | h0
  · have := COst.costl_vol_cell_ne fibOneA_bounded (h - 1) h0 (by rw [abs_of_nonneg h0] at ht; simpa using ht)
    rw [hconv _ (by linarith), sub_zero] at this
    rw [abs_of_nonneg h0]
    refine le_trans (measure_mono ?_) this
    rintro x ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    rw [hc, hc, add_zero]; exact hne
  · have := COst.costl_vol_cell_ne fibOneA_bounded (h - 1) h0.le
      (by rw [abs_of_neg h0] at ht; linarith)
    rw [hconv _ (by linarith), zero_sub] at this
    rw [abs_of_neg h0]
    refine le_trans (measure_mono ?_) this
    rintro x ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    rw [hc, hc, add_zero]; exact fun e => hne e.symm

lemma fib_top_iff (H u : ℕ) (hH : 2 ≤ H) (hu : u < Nat.fib H) :
    fibDigit (H - 1) u = 0 ↔ u < Nat.fib (H - 1) := by
  rw [fib_lt_fib_iff (by omega)]
  have := (fib_lt_fib_iff (by omega)).1 hu
  constructor
  · intro h0 i hi
    rcases eq_or_lt_of_le hi with e | hlt
    · rw [← e]; exact h0
    · exact this i (by omega)
  · intro h; exact h (H - 1) le_rfl

/-- High digits: the set where a translation by `φ n` changes a digit at an index `≥ H` has
measure at most `4 |n| φ² φ^{-H}`. -/
lemma fib_vol_high (H : ℕ) (hH : 2 ≤ H) (n : ℤ) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ i, H ≤ i ∧
        fibCircDigit i (x + φ * n) ≠ fibCircDigit i x} ≤
      ENNReal.ofReal (4 * |(n : ℝ)| * (φ ^ 2 * φ⁻¹ ^ H)) := by
  classical
  set F := Nat.fib H
  set F1 := Nat.fib (H - 1)
  set nn := n.natAbs
  set Bad := (range F).filter (fun u : ℕ => ¬ ((0 : ℤ) ≤ u + n ∧ (u : ℤ) + n < F ∧
    ((u : ℤ) < F1 ↔ (u : ℤ) + n < F1)))
  have hsub : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ i, H ≤ i ∧
      fibCircDigit i (x + φ * n) ≠ fibCircDigit i x} ⊆
      ⋃ u ∈ Bad, {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ FibInArc H u x} := by
    rintro x ⟨hx, i, hi, hne⟩
    obtain ⟨hu, hux⟩ := fibCircWord_spec H hH x
    set u := fibCircWord H x
    refine Set.mem_biUnion (x := u) ?_ ⟨hx, hux⟩
    rw [Finset.mem_coe, mem_filter, mem_range]
    refine ⟨hu, fun ⟨g1, g2, g3⟩ => hne ?_⟩
    obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = u + n := ⟨(u + n).toNat, Int.toNat_of_nonneg g1⟩
    have hu'F : u' < F := by omega
    have htop : fibDigit (H - 1) u = fibDigit (H - 1) u' := by
      have e1 := fib_top_iff H u hH hu
      have e2 := fib_top_iff H u' hH hu'F
      have l1 := fibDigit_le_one (H - 1) u
      have l2 := fibDigit_le_one (H - 1) u'
      have : (u < F1 ↔ u' < F1) := by
        constructor
        · intro h; have := g3.1 (by exact_mod_cast h); omega
        · intro h; have := g3.2 (by omega); exact_mod_cast this
      by_cases hc : u < F1
      · rw [e1.2 hc, e2.2 (this.1 hc)]
      · have a1 : fibDigit (H - 1) u ≠ 0 := fun e => hc (e1.1 e)
        have a2 : fibDigit (H - 1) u' ≠ 0 := fun e => hc (this.2 (e2.1 e))
        omega
    have := (fibCylinderReplacement_holds H u u' hH hu hu'F htop x).2 hux i hi
    have e : (u' : ℝ) - u = n := by
      have : ((u' : ℤ) : ℝ) = ((u + n : ℤ) : ℝ) := by rw [hu']
      push_cast at this; linarith
    rw [e] at this
    exact this
  have hcard : Bad.card ≤ 4 * nn := by
    have hn : n = nn ∨ n = -(nn : ℤ) := Int.natAbs_eq n
    have hsub2 : Bad ⊆ Ico 0 nn ∪ Ico (F - nn) F ∪ Ico (F1 - nn) F1 ∪ Ico F1 (F1 + nn) := by
      intro u hu
      simp only [Bad, mem_filter, mem_range] at hu
      obtain ⟨hu1, hu2⟩ := hu
      simp only [mem_union, mem_Ico]
      rcases hn with hn | hn <;> rw [hn] at hu2 <;> omega
    refine (card_le_card hsub2).trans ?_
    have e1 := card_union_le (Ico 0 nn ∪ Ico (F - nn) F ∪ Ico (F1 - nn) F1) (Ico F1 (F1 + nn))
    have e2 := card_union_le (Ico 0 nn ∪ Ico (F - nn) F) (Ico (F1 - nn) F1)
    have e3 := card_union_le (Ico 0 nn) (Ico (F - nn) F)
    simp only [Nat.card_Ico] at e1 e2 e3
    omega
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum fun u _ => fib_vol_cell_le H u hH).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hnn : ((nn : ℕ) : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hpos : 0 ≤ φ ^ 2 * φ⁻¹ ^ H := by positivity
  calc (Bad.card : ENNReal) * ENNReal.ofReal (φ ^ 2 * φ⁻¹ ^ H)
      = ENNReal.ofReal (Bad.card * (φ ^ 2 * φ⁻¹ ^ H)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (4 * |(n : ℝ)| * (φ ^ 2 * φ⁻¹ ^ H)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc, ← hnn]
        have : (Bad.card : ℝ) ≤ 4 * nn := by exact_mod_cast hcard
        nlinarith

lemma fib_phi_pow_ge (k : ℕ) : 1 + (k : ℝ) / 2 ≤ φ ^ k := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ φ - 1 by linarith [Real.one_lt_goldenRatio]) k
  rw [show 1 + (φ - 1) = φ by ring] at h
  have : (k : ℝ) / 2 ≤ k * (φ - 1) := by
    have := fib_phi_ge
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  linarith

/-- Paper: cllt:fibonacci-shift. -/
theorem fibLocShift_holds : FibLocShift := by
  intro a b
  refine ⟨2 * (a.natAbs + b.natAbs) + 2, fun k hk R => ?_⟩
  set n := fibB k a b
  obtain ⟨hB, Z, hZ⟩ := fibLocB_holds k a b
  set u := fibVal a b
  set u' := fibConj a b
  set t := -(ψ ^ k * u') with ht
  have hr0 := fib_r_pos
  have hrk := pow_pos fib_r_pos k
  have hrR := pow_pos fib_r_pos R
  have hu'ab : |u'| ≤ a.natAbs + b.natAbs := by
    have h1 : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have h2 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [h1, h2]
    calc |u'| ≤ |(a : ℝ)| + |(b : ℝ) * ψ| := abs_add_le _ _
      _ ≤ |(a : ℝ)| + |(b : ℝ)| := by
          rw [abs_mul, fib_abs_psi]
          have := abs_nonneg (b : ℝ)
          nlinarith [fib_r_lt_one]
  have hφk : |u'| ≤ φ ^ k := by
    have := fib_phi_pow_ge k
    have hk' : (2 * (a.natAbs + b.natAbs) + 2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hφkr : φ ^ k * φ⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  have htabs : |t| = φ⁻¹ ^ k * |u'| := by
    rw [ht, abs_neg, abs_mul, fib_psi_pow_abs]
  have ht1 : |t| ≤ 1 := by
    rw [htabs]
    calc φ⁻¹ ^ k * |u'| ≤ φ⁻¹ ^ k * φ ^ k := by gcongr
      _ = 1 := by rw [mul_comm, hφkr]
  -- the two parts
  set S := {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ i, 2 ≤ i ∧ (i + R < k ∨ k + R ≤ i) ∧
      fibCircDigit i (x + φ * n) ≠ fibCircDigit i x}
  set SL := {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ i, 2 ≤ i ∧ i + R < k ∧
      fibCircDigit i (x + φ * n) ≠ fibCircDigit i x}
  set SH := {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ i, k + R ≤ i ∧
      fibCircDigit i (x + φ * n) ≠ fibCircDigit i x}
  have hS : S ⊆ SL ∪ SH := by
    rintro x ⟨hx, i, hi2, hi | hi, hne⟩
    · exact Or.inl ⟨hx, i, hi2, hi, hne⟩
    · exact Or.inr ⟨hx, i, hi, hne⟩
  have hL : volume SL ≤ ENNReal.ofReal (2 * |u'| * φ⁻¹ ^ R) := by
    by_cases hkR : R + 2 < k
    · set h0 := k - R
      have hsub : SL ⊆ {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
          fibCircWord h0 (x + t) ≠ fibCircWord h0 x} := by
        rintro x ⟨hx, i, hi2, hi, hne⟩
        refine ⟨hx, fun e => hne ?_⟩
        have hxn : x + φ * n = (x + t) + (Z : ℝ) := by rw [hZ]; ring
        rw [fibCircDigit_eq_word (h := h0) (by omega) (by omega),
          fibCircDigit_eq_word (h := h0) (by omega) (by omega), hxn, fibCircWord_add_int, e]
      refine (measure_mono hsub).trans ((fib_vol_word_ne h0 (by omega) t ht1).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [htabs]
      have hF : (Nat.fib h0 : ℝ) ≤ φ ^ h0 := fib_le_phi_pow h0
      have hkk : φ ^ h0 * φ⁻¹ ^ k = φ⁻¹ ^ R := by
        rw [mul_comm, fib_rpow_mul_phipow k h0 (by omega), show k - h0 = R by omega]
      calc 2 * (Nat.fib h0 : ℝ) * (φ⁻¹ ^ k * |u'|) ≤ 2 * φ ^ h0 * (φ⁻¹ ^ k * |u'|) := by
            gcongr
        _ = 2 * |u'| * (φ ^ h0 * φ⁻¹ ^ k) := by ring
        _ = 2 * |u'| * φ⁻¹ ^ R := by rw [hkk]
    · have : SL = ∅ := by
        ext x; simp only [SL, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, i, hi2, hi, -⟩; omega
      rw [this, measure_empty]; exact zero_le
  have hH : volume SH ≤ ENNReal.ofReal (6 * (|u| + |u'|) * φ⁻¹ ^ R) := by
    refine (fib_vol_high (k + R) (by omega) n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn : |(n : ℝ)| ≤ (φ ^ k * |u| + φ⁻¹ ^ k * |u'|) / 2 := by
      rw [hB, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √5)]
      have h5 : (2 : ℝ) ≤ √5 := by
        rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hnum : |φ ^ k * u - ψ ^ k * u'| ≤ φ ^ k * |u| + φ⁻¹ ^ k * |u'| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, fib_psi_pow_abs, abs_of_pos (by positivity : (0 : ℝ) < φ ^ k)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg (φ ^ k * u - ψ ^ k * u'), abs_nonneg u, abs_nonneg u']
    have hsq : φ ^ 2 ≤ 3 := by rw [Real.goldenRatio_sq]; linarith [Real.goldenRatio_lt_two]
    rw [pow_add]
    have e1 : φ ^ k * |u| * φ⁻¹ ^ k = |u| := by rw [mul_comm (φ ^ k), mul_assoc, hφkr, mul_one]
    have hrk1 : φ⁻¹ ^ k ≤ 1 := pow_le_one₀ hr0.le fib_r_lt_one.le
    have hrkk : φ⁻¹ ^ k * |u'| * φ⁻¹ ^ k ≤ |u'| := by
      have := abs_nonneg u'
      calc φ⁻¹ ^ k * |u'| * φ⁻¹ ^ k ≤ 1 * |u'| * 1 := by gcongr
        _ = |u'| := by ring
    have hnr : |(n : ℝ)| * φ⁻¹ ^ k ≤ (|u| + |u'|) / 2 := by
      calc |(n : ℝ)| * φ⁻¹ ^ k ≤ (φ ^ k * |u| + φ⁻¹ ^ k * |u'|) / 2 * φ⁻¹ ^ k := by gcongr
        _ = (φ ^ k * |u| * φ⁻¹ ^ k + φ⁻¹ ^ k * |u'| * φ⁻¹ ^ k) / 2 := by ring
        _ ≤ (|u| + |u'|) / 2 := by rw [e1]; linarith
    calc 4 * |(n : ℝ)| * (φ ^ 2 * (φ⁻¹ ^ k * φ⁻¹ ^ R))
        = 4 * φ ^ 2 * (|(n : ℝ)| * φ⁻¹ ^ k) * φ⁻¹ ^ R := by ring
      _ ≤ 4 * 3 * ((|u| + |u'|) / 2) * φ⁻¹ ^ R := by gcongr
      _ = 6 * (|u| + |u'|) * φ⁻¹ ^ R := by ring
  refine (measure_mono hS).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hL hH).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), fib_zpow_neg_nat]
  refine ENNReal.ofReal_le_ofReal ?_
  have := abs_nonneg u; have := abs_nonneg u'
  nlinarith

end GelfondSarnak.LocalLaws
