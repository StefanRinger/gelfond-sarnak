import GelfondSarnak.LocalLaws.FibStatements
import GelfondSarnak.PisotNumeration.COstMain

/-!
# Fibonacci geometry: the bridge to the Ostrowski numeration at `α = 1/φ`

Paper, Appendix `pisot-laws.tex`, Section `cllt:fibonacci-interface`: at
`α = 1/φ = [0; 1, 1, …]` the Ostrowski denominators are `q_j = F_{j+1}`,
`e_j = (-1)^j φ^{-j-1}`, the digits satisfy `d_j = δ_{j+1}`, and the Ostrowski cells of level
`h - 1` are the Fibonacci arcs of level `h`. This file proves `fibInterface_holds`, together with
the basic facts on Mathlib's Zeckendorf representation used for it.

* `fib_digit`, `fib_circDigit`, `fib_inCell_iff`, `fib_cellIndex`: the identifications;
* `fib_arc_partition`, `fibCircWord_eq`, `fibCircWord_spec`: partition of the circle by arcs;
* `fibInterface_holds : FibInterfaceStatement`.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset GelfondSarnak.PisotNumeration
open scoped goldenRatio

instance fibZeckTrans : Trans (fun a b : ℕ => b + 2 ≤ a) (fun a b : ℕ => b + 2 ≤ a)
    (fun a b : ℕ => b + 2 ≤ a) := ⟨fun h1 h2 => by omega⟩

lemma fib_zeck_pairwise (y : ℕ) :
    ((Nat.zeckendorf y) ++ [0]).Pairwise (fun a b => b + 2 ≤ a) :=
  List.isChain_iff_pairwise.1 (Nat.isZeckendorfRep_zeckendorf y)

lemma fib_zeck_ge_two {y i : ℕ} (hi : i ∈ Nat.zeckendorf y) : 2 ≤ i := by
  have h := fib_zeck_pairwise y
  rw [List.pairwise_append] at h
  have := h.2.2 i hi 0 (by simp)
  omega

lemma fib_zeck_ne {y i j : ℕ} (hi : i ∈ Nat.zeckendorf y) (hj : j ∈ Nat.zeckendorf y)
    (hij : i ≠ j) : j + 2 ≤ i ∨ i + 2 ≤ j := by
  have h := (List.pairwise_append.1 (fib_zeck_pairwise y)).1
  have h' : (Nat.zeckendorf y).Pairwise (fun a b => b + 2 ≤ a ∨ a + 2 ≤ b) :=
    h.imp (fun hab => Or.inl hab)
  have : Std.Symm (fun a b : ℕ => b + 2 ≤ a ∨ a + 2 ≤ b) := ⟨fun a b h => h.symm⟩
  exact h'.forall hi hj hij

lemma fib_zeck_nodup (y : ℕ) : (Nat.zeckendorf y).Nodup :=
  (List.pairwise_append.1 (fib_zeck_pairwise y)).1.imp (fun h => by omega)

lemma fib_zeck_le {y i : ℕ} (hi : i ∈ Nat.zeckendorf y) : Nat.fib i ≤ y := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) hi)
  rwa [Nat.sum_zeckendorf_fib] at this

lemma fibDigit_le_one (i y : ℕ) : fibDigit i y ≤ 1 := by
  unfold fibDigit; split_ifs <;> omega

lemma fibDigit_eq_one {i y : ℕ} : fibDigit i y = 1 ↔ i ∈ Nat.zeckendorf y := by
  unfold fibDigit; split_ifs with h <;> simp [h]

lemma fibDigit_eq_zero {i y : ℕ} : fibDigit i y = 0 ↔ i ∉ Nat.zeckendorf y := by
  unfold fibDigit; split_ifs with h <;> simp [h]

lemma fibDigit_not_adj (i y : ℕ) : ¬ (fibDigit i y = 1 ∧ fibDigit (i + 1) y = 1) := by
  rw [fibDigit_eq_one, fibDigit_eq_one]
  rintro ⟨h1, h2⟩
  have := fib_zeck_ne h1 h2 (by omega)
  omega

lemma fibDigit_small {i y : ℕ} (hi : i < 2) : fibDigit i y = 0 := by
  rw [fibDigit_eq_zero]; intro h; have := fib_zeck_ge_two h; omega

/-- The value of the digits below `N`, when all digits vanish from `N` on. -/
lemma fib_sum_digits {y N : ℕ} (hN : ∀ i ∈ Nat.zeckendorf y, i < N) :
    ∑ i ∈ range N, fibDigit i y * Nat.fib i = y := by
  classical
  have h1 : ∑ i ∈ range N, fibDigit i y * Nat.fib i =
      ∑ i ∈ (range N).filter (· ∈ Nat.zeckendorf y), Nat.fib i := by
    rw [sum_filter]; refine sum_congr rfl fun i _ => ?_
    unfold fibDigit; split_ifs <;> simp
  have h2 : (range N).filter (· ∈ Nat.zeckendorf y) = (Nat.zeckendorf y).toFinset := by
    ext i; simp only [mem_filter, mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hN i h, h⟩⟩
  rw [h1, h2, List.sum_toFinset _ (fib_zeck_nodup y), Nat.sum_zeckendorf_fib]


/-! ### The Ostrowski data at `α = 1/φ` -/

lemma fibOneA_bounded : COst.Bounded fibOneA 1 := ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩

lemma fib_q : ∀ j, COst.q fibOneA j = Nat.fib (j + 1)
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [COst.q_add_two, fib_q (j + 1), fib_q j]
    simp only [fibOneA, one_mul]
    have := Nat.fib_add_two (n := j + 1)
    rw [show j + 2 + 1 = j + 1 + 2 by omega, this]; ring

lemma fib_p : ∀ j, COst.p fibOneA j = Nat.fib j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [COst.p_add_two, fib_p (j + 1), fib_p j]
    simp only [fibOneA, one_mul]
    rw [Nat.fib_add_two]; ring

lemma fib_qPrev : ∀ h, COst.qPrev fibOneA h = Nat.fib h
  | 0 => rfl
  | h + 1 => fib_q h

/-- `F_{j+1}/φ - F_j = -ψ^{j+1}`. -/
lemma fib_conv_err (j : ℕ) : (Nat.fib (j + 1) : ℝ) * φ⁻¹ - Nat.fib j = -ψ ^ (j + 1) := by
  rw [Real.inv_goldenRatio, ← Real.goldenConj_mul_fib_succ_add_fib]; ring

lemma fib_alpha : COst.alpha fibOneA = φ⁻¹ := by
  by_contra hne
  have hε : 0 < |COst.alpha fibOneA - φ⁻¹| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / |COst.alpha fibOneA - φ⁻¹|)
  have hq := COst.cost_q_ge fibOneA_bounded j
  rw [fib_q] at hq
  have he := COst.cost_abs_e fibOneA_bounded j
  have ht := COst.cost_t_lt fibOneA_bounded j
  rw [fib_q] at ht
  have hF : (1 : ℝ) ≤ Nat.fib (j + 2) := by
    exact_mod_cast Nat.fib_pos.2 (by omega)
  have ht1 : COst.t fibOneA j < 1 := lt_of_lt_of_le ht (by
    rw [div_le_one (by linarith)]; exact hF)
  have hed : COst.e fibOneA j = (Nat.fib (j + 1) : ℝ) * COst.alpha fibOneA - Nat.fib j := by
    unfold COst.e; rw [fib_q, fib_p]
  have hψ : |ψ ^ (j + 1)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg])
  have key : (Nat.fib (j + 1) : ℝ) * (COst.alpha fibOneA - φ⁻¹) =
      COst.e fibOneA j + ψ ^ (j + 1) := by
    rw [hed]; have := fib_conv_err j; linarith
  have hb : (Nat.fib (j + 1) : ℝ) * |COst.alpha fibOneA - φ⁻¹| ≤ 2 := by
    have h1 : |(Nat.fib (j + 1) : ℝ) * (COst.alpha fibOneA - φ⁻¹)| ≤ 2 := by
      rw [key]; calc |COst.e fibOneA j + ψ ^ (j + 1)| ≤ |COst.e fibOneA j| + |ψ ^ (j + 1)| :=
            abs_add_le _ _
        _ ≤ 2 := by rw [he]; linarith
    rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h1
  have hjF : (j : ℝ) ≤ Nat.fib (j + 1) := by exact_mod_cast hq
  have : 2 < (Nat.fib (j + 1) : ℝ) * |COst.alpha fibOneA - φ⁻¹| := by
    rw [div_lt_iff₀ hε] at hj; nlinarith
  linarith

lemma fib_e (j : ℕ) : COst.e fibOneA j = (-1) ^ j * φ ^ (-(j : ℤ) - 1) := by
  unfold COst.e
  rw [fib_q, fib_p, fib_alpha, fib_conv_err, show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, ← inv_pow, Real.inv_goldenRatio, neg_pow ψ, pow_succ (-1 : ℝ) j]
  have h : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  linear_combination ψ ^ (j + 1) * h

lemma fib_t (j : ℕ) : COst.t fibOneA j = φ ^ (-(j : ℤ) - 1) := by
  unfold COst.t; rw [fib_e, ← mul_assoc, ← mul_pow]; norm_num

lemma fib_tPrev (h : ℕ) : COst.tPrev fibOneA h = φ ^ (-(h : ℤ)) := by
  cases h with
  | zero => simp [COst.tPrev]
  | succ h => simp only [COst.tPrev]; rw [fib_t]; congr 1; push_cast; ring

lemma fib_ePrev (h : ℕ) (hh : 1 ≤ h) : COst.ePrev fibOneA h = (-1) ^ (h - 1) * φ ^ (-(h : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  simp only [COst.ePrev, fib_e, Nat.add_sub_cancel]; congr 2; push_cast; ring


/-! ### Digits -/

lemma fib_zeck_lt {y i : ℕ} (hi : i ∈ Nat.zeckendorf y) : i < y + 2 := by
  have h1 := fib_zeck_le hi
  have h2 := COst.cost_q_ge fibOneA_bounded (i - 1)
  rw [fib_q, show i - 1 + 1 = i by have := fib_zeck_ge_two hi; omega] at h2
  omega

lemma fibDigit_eq_zero_of_ge {y i : ℕ} (hi : y + 2 ≤ i) : fibDigit i y = 0 := by
  rw [fibDigit_eq_zero]; intro h; have := fib_zeck_lt h; omega

lemma fib_digit_adm (v : ℕ) : COst.Admissible fibOneA (fun j => fibDigit (j + 1) v) := by
  refine ⟨?_, fun j hj => ⟨fibDigit_le_one _ _, fun h1 => ?_⟩⟩
  · simp only [fibOneA]; rw [fibDigit_small (by norm_num)]; norm_num
  · have := fibDigit_not_adj j v
    have h0 := fibDigit_le_one j v
    show fibDigit (j - 1 + 1) v = 0
    rw [show j - 1 + 1 = j by omega]
    simp only [fibOneA] at h1
    omega

/-- Paper: cllt:fibonacci-interface. The Ostrowski digits at `α = 1/φ` are the Zeckendorf
digits with the index shift `d_j = δ_{j+1}`. -/
theorem fib_digit (j v : ℕ) : COst.digit fibOneA j v = fibDigit (j + 1) v := by
  have hadm := fib_digit_adm v
  have hs : COst.SupportedBelow (fun j => fibDigit (j + 1) v) (v + 2) :=
    fun j hj => fibDigit_eq_zero_of_ge (by omega)
  have hval : COst.value fibOneA (fun j => fibDigit (j + 1) v) (v + 2) = v := by
    unfold COst.value
    simp_rw [fib_q]
    have h := fib_sum_digits (y := v) (N := v + 3) (fun i hi => by have := fib_zeck_lt hi; omega)
    rw [Finset.sum_range_succ', fibDigit_small (by norm_num : 0 < 2), zero_mul, add_zero] at h
    exact h
  have := congrFun (COst.cost_digit_unique fibOneA_bounded hadm hs) j
  rwa [hval] at this

lemma fib_value (d : ℕ → ℕ) (h : ℕ) :
    COst.value fibOneA d h = ∑ j ∈ range h, d j * Nat.fib (j + 1) := by
  unfold COst.value; simp_rw [fib_q]

lemma fib_prefixVal (h v : ℕ) : COst.prefixVal fibOneA (h - 1) v = fibLow h v := by
  unfold COst.prefixVal fibLow
  rw [fib_value]
  simp_rw [fib_digit]
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_range_succ' (fun i => fibDigit i v * Nat.fib i),
      fibDigit_small (by norm_num : 0 < 2), zero_mul, add_zero]

lemma fib_cflag (h u : ℕ) (hh : 2 ≤ h) : COst.cflag fibOneA (h - 1) u = fibDigit (h - 1) u := by
  unfold COst.cflag
  simp only [show ¬ (h - 1 = 0) by omega, ↓reduceIte]
  rw [fib_digit, show h - 1 - 1 + 1 = h - 1 by omega]
  have := fibDigit_le_one (h - 1) u
  split_ifs <;> omega

/-! ### Arcs and cells -/

lemma fib_J_eq (h c : ℕ) (hh : 2 ≤ h) (hc : c ≤ 1) : COst.J fibOneA (h - 1) c = fibArc h c := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold COst.J fibArc COst.Jleft COst.Jright fibArcLeft fibArcRight
  rw [fib_tPrev, fib_t]
  have e1 : (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
  have e2 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
  have e3 : (-1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 2 := by push_cast; ring
  rw [e1, e2, e3]
  have hφ : (0 : ℝ) < φ := Real.goldenRatio_pos
  have hrel : φ ^ (-(k : ℤ)) - φ ^ (-(k : ℤ) - 1) = φ ^ (-(k : ℤ) - 2) := by
    have h1 : φ ^ (-(k : ℤ)) = φ ^ (-(k : ℤ) - 2) * φ ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ hφ.ne']; congr 1; push_cast; ring
    have h2 : φ ^ (-(k : ℤ) - 1) = φ ^ (-(k : ℤ) - 2) * φ := by
      rw [show -(k : ℤ) - 1 = (-(k : ℤ) - 2) + 1 by ring, zpow_add_one₀ hφ.ne']
    rw [h1, h2, Real.goldenRatio_sq]; ring
  rcases Nat.even_or_odd k with he | ho
  · have hne : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
    simp only [he, hne, ↓reduceIte]
    interval_cases c
    · simp
    · simp only [Nat.cast_one, one_mul, one_ne_zero, ↓reduceIte, hrel]
  · have hno : ¬ Even k := Nat.not_even_iff_odd.2 ho
    have he1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hno
    simp only [hno, he1, ↓reduceIte]
    interval_cases c
    · simp
    · simp only [Nat.cast_one, one_mul, one_ne_zero, ↓reduceIte, hrel]

/-- Paper: cllt:fibonacci-interface. The Ostrowski cells of level `h - 1` are the Fibonacci
arcs of level `h`. -/
theorem fib_inCell_iff (h u : ℕ) (x : ℝ) (hh : 2 ≤ h) :
    COst.inCell fibOneA (h - 1) u x ↔ FibInArc h u x := by
  unfold COst.inCell FibInArc
  rw [fib_cflag h u hh, fib_J_eq h _ hh (fibDigit_le_one _ _), fib_alpha]
  have hα : φ⁻¹ = φ - 1 := by
    have := Real.inv_goldenRatio; have := Real.one_sub_goldenConj; linarith
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n - u, ?_⟩; convert hn using 1; rw [hα]; push_cast; ring
  · rintro ⟨n, hn⟩; refine ⟨n + u, ?_⟩; convert hn using 1; rw [hα]; push_cast; ring


lemma fib_q_pred (h : ℕ) (hh : 1 ≤ h) : COst.q fibOneA (h - 1) = Nat.fib h := by
  rw [fib_q, Nat.sub_add_cancel hh]

/-- The level-`h` Fibonacci arcs partition the circle (`h ≥ 2`). -/
lemma fib_arc_partition (h : ℕ) (hh : 2 ≤ h) (x : ℝ) : ∃! u, u < Nat.fib h ∧ FibInArc h u x := by
  obtain ⟨u, hu, huniq⟩ := COst.cost_partition fibOneA_bounded (h - 1) x
  rw [fib_q_pred h (by omega), fib_inCell_iff h u x hh] at hu
  refine ⟨u, hu, fun u' hu' => huniq u' ?_⟩
  show u' < COst.q fibOneA (h - 1) ∧ COst.inCell fibOneA (h - 1) u' x
  rw [fib_q_pred h (by omega), fib_inCell_iff h u' x hh]; exact hu'

lemma fibCircWord_eq {h u : ℕ} {x : ℝ} (hh : 2 ≤ h) (hu : u < Nat.fib h) (hx : FibInArc h u x) :
    fibCircWord h x = u := by
  classical
  have hex : ∃ u, u < Nat.fib h ∧ FibInArc h u x := ⟨u, hu, hx⟩
  unfold fibCircWord
  rw [dite_eq_left hex]
  obtain ⟨u₀, -, huniq⟩ := fib_arc_partition h hh x
  exact (huniq _ (Nat.find_spec hex)).trans (huniq _ ⟨hu, hx⟩).symm

lemma fibCircWord_spec (h : ℕ) (hh : 2 ≤ h) (x : ℝ) :
    fibCircWord h x < Nat.fib h ∧ FibInArc h (fibCircWord h x) x := by
  obtain ⟨u, hu, -⟩ := fib_arc_partition h hh x
  rw [fibCircWord_eq hh hu.1 hu.2]; exact hu

lemma fib_cellIndex (h : ℕ) (hh : 2 ≤ h) (x : ℝ) :
    COst.cellIndex fibOneA (h - 1) x = fibCircWord h x := by
  obtain ⟨h1, h2⟩ := COst.cost_cellIndex_spec fibOneA_bounded (h - 1) x
  rw [fib_q_pred h (by omega)] at h1
  rw [fib_inCell_iff h _ x hh] at h2
  exact (fibCircWord_eq hh h1 h2).symm

theorem fib_circDigit (j : ℕ) (x : ℝ) : COst.circDigit fibOneA j x = fibCircDigit (j + 1) x := by
  unfold COst.circDigit fibCircDigit
  have := fib_cellIndex (j + 2) (by omega) x
  rw [show j + 2 - 1 = j + 1 by omega] at this
  rw [fib_digit, this]

/-- Paper: cllt:fibonacci-interface. -/
theorem fibInterface_holds : FibInterfaceStatement := by
  refine ⟨fib_q, fib_alpha, fib_e, fib_digit, fib_circDigit, fun h u x hh => fib_inCell_iff h u x hh,
    fun h hh => ⟨?_, ?_⟩⟩
  · unfold COst.lvec; rw [fib_qPrev, fib_q]
  · unfold COst.bvec; rw [fib_ePrev h hh, fib_e]

end GelfondSarnak.LocalLaws
