import GelfondSarnak.Morphic.MinorDual
import Mathlib.Algebra.Order.Chebyshev

/-!
# One dyadic band of primes: Cauchy–Schwarz and summation by parts

Paper, proof of Lemma d:short-projected, display (d:minor-short): "In one dyadic band,
Cauchy–Schwarz in `m ≤ Y/P`, followed by summation by parts using variation `O(Y/H)`, bounds the
squared contribution by (d:minor-pair-sum)
`O(P⁻² ∑_{P<p,p'≤2P} min(1, P/(H‖(p − p')α‖_𝕋))) + o_Y(1)`."

* `bandPair`: the inner sums `I(p, p') = ∑_{m ≤ min(Y/p, Y/p')} E(pm) conj E(p'm)`,
  `E(n) = e(αn)θ(n)`;
* `norm_bandPair_le`: `|I(p,p')| ≤ (Y/P)·r(p,p')` with `r = min(1, 18P/(H|e((p−p')α) − 1|))`;
* `norm_band_sq_le`: `|∑_{p∈B} f(p) ∑_{m≤Y/p} c(m)E(pm)|² ≤ (Y/P)² ∑_{p,p'∈B} r(p,p')`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open scoped ComplexConjugate
open Real

theorem conj_ephase (x : ℝ) : conj (ephase x) = ephase (-x) := by
  unfold ephase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- `E(n) = e(αn)θ(n)`. -/
def phaseWeight (α : ℝ) (θ : ℕ → ℂ) (n : ℕ) : ℂ := ephase (α * n) * θ n

/-- The inner sums of the expanded square. -/
def bandPair (α : ℝ) (θ : ℕ → ℂ) (Y p p' : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (min (Y / p) (Y / p')),
    phaseWeight α θ (p * m) * conj (phaseWeight α θ (p' * m))

/-- The pair ratio `r(p, p') = min(1, 18P/(H|e((p − p')α) − 1|))` (and `1` if `e(…) = 1`). -/
def pairRatio (α : ℝ) (H P p p' : ℕ) : ℝ :=
  if ephase (α * ((p : ℝ) - p')) = 1 then 1 else
    min 1 (18 * P / (H * ‖ephase (α * ((p : ℝ) - p')) - 1‖))

theorem pairRatio_le_one (α : ℝ) (H P p p' : ℕ) : pairRatio α H P p p' ≤ 1 := by
  unfold pairRatio
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem pairRatio_nonneg (α : ℝ) (H P p p' : ℕ) : 0 ≤ pairRatio α H P p p' := by
  unfold pairRatio
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (by positivity)

/-- If `α(p − p')` has distance at least `c > 0` from the integers, `r(p,p') ≤ 4.5 P/(cH)`. -/
theorem pairRatio_le_of_dist (α : ℝ) (H P p p' : ℕ) (hH : 1 ≤ H) (c : ℝ) (hc : 0 < c)
    (h : ∀ z : ℤ, c ≤ |α * ((p : ℝ) - p') - z|) :
    pairRatio α H P p p' ≤ 9 * P / (2 * c * H) := by
  have hd := four_mul_le_norm_ephase_sub_one _ c h
  have hne : ephase (α * ((p : ℝ) - p')) ≠ 1 := by
    intro he
    rw [he, sub_self, norm_zero] at hd
    linarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  unfold pairRatio
  rw [if_neg hne]
  refine (min_le_right _ _).trans ?_
  have hpos : 0 < ‖ephase (α * ((p : ℝ) - p')) - 1‖ := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (18 * P : ℝ) * (2 * c * H) = 9 * P * (H * (4 * c)) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hH0.le) (by positivity)

/-- Paper: d:short-projected (d:minor-short). Summation by parts in one inner sum. -/
theorem norm_bandPair_le (α : ℝ) (θ : ℕ → ℂ) (H Y P p p' : ℕ) (hH : 1 ≤ H) (hHY : H ≤ Y)
    (hP : 1 ≤ P) (hp : P ≤ p) (hp' : P ≤ p') (hp2 : p ≤ 2 * P) (hp2' : p' ≤ 2 * P)
    (hθ : ∀ n, ‖θ n‖ ≤ 1) (hv : ∀ n, ‖θ (n + 1) - θ n‖ ≤ 2 / H) :
    ‖bandPair α θ Y p p'‖ ≤ (Y : ℝ) / P * pairRatio α H P p p' := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  set M := min (Y / p) (Y / p') with hM
  have hMY : (M : ℝ) ≤ Y / P := by
    calc (M : ℝ) ≤ ((Y / p : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
      _ ≤ (Y : ℝ) / p := Nat.cast_div_le
      _ ≤ (Y : ℝ) / P := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hP0
          (by exact_mod_cast hp)
  -- the terms
  set g : ℕ → ℂ := fun m => θ (p * m) * conj (θ (p' * m)) with hg
  have hterm : ∀ m, phaseWeight α θ (p * m) * conj (phaseWeight α θ (p' * m)) =
      ephase (α * ((p : ℝ) - p') * m) * g m := by
    intro m
    simp only [phaseWeight, map_mul, conj_ephase, hg]
    have : ephase (α * (((p * m : ℕ) : ℝ))) * ephase (-(α * ((p' * m : ℕ) : ℝ))) =
        ephase (α * ((p : ℝ) - p') * m) := by
      rw [← ephase_add]
      congr 1
      push_cast
      ring
    rw [← this]
    ring
  have hI : bandPair α θ Y p p' = ∑ m ∈ Finset.Icc 1 M, ephase (α * ((p : ℝ) - p') * m) * g m := by
    unfold bandPair
    exact Finset.sum_congr rfl (fun m _ => hterm m)
  have hg1 : ∀ m, ‖g m‖ ≤ 1 := by
    intro m
    simp only [hg, norm_mul, Complex.norm_conj]
    nlinarith [hθ (p * m), hθ (p' * m), norm_nonneg (θ (p * m)), norm_nonneg (θ (p' * m))]
  have hgv : ∀ m, ‖g (m + 1) - g m‖ ≤ 8 * P / H := by
    intro m
    have e : g (m + 1) - g m = (θ (p * m + p) - θ (p * m)) * conj (θ (p' * m + p')) +
        θ (p * m) * conj (θ (p' * m + p') - θ (p' * m)) := by
      simp only [hg, map_sub, mul_add, mul_one]
      ring
    rw [e]
    have h1 := norm_sub_shift_le θ (2 / H) hv (p * m) p
    have h2 := norm_sub_shift_le θ (2 / H) hv (p' * m) p'
    calc ‖(θ (p * m + p) - θ (p * m)) * conj (θ (p' * m + p')) +
          θ (p * m) * conj (θ (p' * m + p') - θ (p' * m))‖
        ≤ ‖θ (p * m + p) - θ (p * m)‖ * 1 + 1 * ‖θ (p' * m + p') - θ (p' * m)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_left (hθ _) (norm_nonneg _)
          · rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_right (hθ _) (norm_nonneg _)
      _ ≤ p * (2 / H) + p' * (2 / H) := by linarith
      _ ≤ 8 * P / H := by
          have : (p : ℝ) + p' ≤ 4 * P := by
            have h3 : (p : ℝ) ≤ 2 * P := by exact_mod_cast hp2
            have h4 : (p' : ℝ) ≤ 2 * P := by exact_mod_cast hp2'
            linarith
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hHi : 0 ≤ (H : ℝ)⁻¹ := inv_nonneg.mpr hH0.le
          nlinarith
  -- trivial bound
  have htriv : ‖bandPair α θ Y p p'‖ ≤ (Y : ℝ) / P := by
    rw [hI]
    calc ‖∑ m ∈ Finset.Icc 1 M, ephase (α * ((p : ℝ) - p') * m) * g m‖
        ≤ ∑ m ∈ Finset.Icc 1 M, ‖ephase (α * ((p : ℝ) - p') * m) * g m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          rw [norm_mul, norm_ephase, one_mul]
          exact hg1 m
      _ = M := by simp
      _ ≤ (Y : ℝ) / P := hMY
  unfold pairRatio
  split_ifs with he
  · rw [mul_one]; exact htriv
  · rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    refine le_min htriv ?_
    rw [hI]
    have hsbp := norm_sum_ephase_mul_le (α * ((p : ℝ) - p')) M g (8 * P / H) hg1 hgv he
    have hd : 0 < ‖ephase (α * ((p : ℝ) - p')) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    refine hsbp.trans ?_
    have hYH : (1 : ℝ) ≤ Y / H := by
      rw [le_div_iff₀ hH0, one_mul]; exact_mod_cast hHY
    have hstep : 1 + (M : ℝ) * (8 * P / H) ≤ 9 * (Y / H) := by
      have : (M : ℝ) * (8 * P / H) ≤ Y / P * (8 * P / H) :=
        mul_le_mul_of_nonneg_right hMY (by positivity)
      have e : (Y : ℝ) / P * (8 * P / H) = 8 * (Y / H) := by field_simp
      linarith
    calc (1 + (M : ℝ) * (8 * P / H)) * (2 / ‖ephase (α * ((p : ℝ) - p')) - 1‖)
        ≤ 9 * (Y / H) * (2 / ‖ephase (α * ((p : ℝ) - p')) - 1‖) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (Y : ℝ) / P * (18 * P / (H * ‖ephase (α * ((p : ℝ) - p')) - 1‖)) := by
          field_simp
          ring

/-- Paper: d:short-projected (d:minor-short). Cauchy–Schwarz in `m` for one band
`B ⊆ (P, 2P]`. -/
theorem norm_band_sq_le (α : ℝ) (θ f c : ℕ → ℂ) (H Y P : ℕ) (B : Finset ℕ) (hH : 1 ≤ H)
    (hHY : H ≤ Y) (hP : 1 ≤ P) (hB : ∀ p ∈ B, P < p ∧ p ≤ 2 * P)
    (hθ : ∀ n, ‖θ n‖ ≤ 1) (hv : ∀ n, ‖θ (n + 1) - θ n‖ ≤ 2 / H)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ∀ n, ‖c n‖ ≤ 1) :
    ‖∑ p ∈ B, f p * ∑ m ∈ Finset.Icc 1 (Y / p), c m * phaseWeight α θ (p * m)‖ ^ 2 ≤
      ((Y : ℝ) / P) ^ 2 * ∑ p ∈ B, ∑ p' ∈ B, pairRatio α H P p p' := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  set X : ℕ → ℕ → ℂ := fun p m => if m ≤ Y / p then f p * phaseWeight α θ (p * m) else 0
    with hX
  -- swap the sums
  have hswap : ∑ p ∈ B, f p * ∑ m ∈ Finset.Icc 1 (Y / p), c m * phaseWeight α θ (p * m) =
      ∑ m ∈ Finset.Icc 1 (Y / P), c m * ∑ p ∈ B, X p m := by
    have hrow : ∀ p ∈ B, f p * ∑ m ∈ Finset.Icc 1 (Y / p), c m * phaseWeight α θ (p * m) =
        ∑ m ∈ Finset.Icc 1 (Y / P), c m * X p m := by
      intro p hp
      have hle : Y / p ≤ Y / P := Nat.div_le_div_left (hB p hp).1.le (by omega)
      rw [Finset.mul_sum]
      have hset : Finset.Icc 1 (Y / p) = (Finset.Icc 1 (Y / P)).filter (fun m => m ≤ Y / p) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hset, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [hX]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
  rw [hswap]
  set Z : ℕ → ℂ := fun m => ∑ p ∈ B, X p m with hZ
  -- triangle inequality and Cauchy–Schwarz
  have h1 : ‖∑ m ∈ Finset.Icc 1 (Y / P), c m * Z m‖ ≤ ∑ m ∈ Finset.Icc 1 (Y / P), ‖Z m‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc m)
  have h2 : (∑ m ∈ Finset.Icc 1 (Y / P), ‖Z m‖) ^ 2 ≤
      ((Finset.Icc 1 (Y / P)).card : ℝ) * ∑ m ∈ Finset.Icc 1 (Y / P), ‖Z m‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.Icc 1 (Y / P)).card : ℝ) ≤ (Y : ℝ) / P := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.cast_div_le
  -- expanding the square
  have h3 : ∑ m ∈ Finset.Icc 1 (Y / P), ‖Z m‖ ^ 2 ≤
      ∑ p ∈ B, ∑ p' ∈ B, ‖bandPair α θ Y p p'‖ := by
    have hsq : ∀ m, ((‖Z m‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ B, ∑ p' ∈ B, X p m * conj (X p' m) := by
      intro m
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hZ, map_sum, Finset.sum_mul_sum]
    have hpair : ∀ p ∈ B, ∀ p' ∈ B, ∑ m ∈ Finset.Icc 1 (Y / P), X p m * conj (X p' m) =
        f p * conj (f p') * bandPair α θ Y p p' := by
      intro p hp p' hp'
      have hle : Y / p ≤ Y / P := Nat.div_le_div_left (hB p hp).1.le (by omega)
      unfold bandPair
      rw [Finset.mul_sum]
      have hset : Finset.Icc 1 (min (Y / p) (Y / p')) =
          (Finset.Icc 1 (Y / P)).filter (fun m => m ≤ Y / p ∧ m ≤ Y / p') := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_filter, le_min_iff]; omega
      rw [hset, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [hX]
      split_ifs <;> simp_all [map_mul] <;> ring
    have hreal : ∑ m ∈ Finset.Icc 1 (Y / P), ‖Z m‖ ^ 2 =
        ‖∑ m ∈ Finset.Icc 1 (Y / P), ((‖Z m‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg (fun m _ => by positivity))]
    rw [hreal, Finset.sum_congr rfl (fun m _ => hsq m), Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p' hp' => ?_))
    rw [hpair p hp p' hp', norm_mul, norm_mul, Complex.norm_conj]
    have := hf p
    have := hf p'
    calc ‖f p‖ * ‖f p'‖ * ‖bandPair α θ Y p p'‖ ≤ 1 * 1 * ‖bandPair α θ Y p p'‖ := by
          gcongr
      _ = ‖bandPair α θ Y p p'‖ := by ring
  have h4 : ∑ p ∈ B, ∑ p' ∈ B, ‖bandPair α θ Y p p'‖ ≤
      (Y : ℝ) / P * ∑ p ∈ B, ∑ p' ∈ B, pairRatio α H P p p' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p' hp' => ?_)
    exact norm_bandPair_le α θ H Y P p p' hH hHY hP (hB p hp).1.le (hB p' hp').1.le
      (hB p hp).2 (hB p' hp').2 hθ hv
  have hYP : (0 : ℝ) ≤ Y / P := by positivity
  calc ‖∑ m ∈ Finset.Icc 1 (Y / P), c m * Z m‖ ^ 2
      ≤ (∑ m ∈ Finset.Icc 1 (Y / P), ‖Z m‖) ^ 2 := by
        gcongr
    _ ≤ ((Finset.Icc 1 (Y / P)).card : ℝ) * ∑ m ∈ Finset.Icc 1 (Y / P), ‖Z m‖ ^ 2 := h2
    _ ≤ (Y : ℝ) / P * ((Y : ℝ) / P * ∑ p ∈ B, ∑ p' ∈ B, pairRatio α H P p p') := by
        exact mul_le_mul hcard (h3.trans h4) (Finset.sum_nonneg (fun m _ => by positivity)) hYP
    _ = ((Y : ℝ) / P) ^ 2 * ∑ p ∈ B, ∑ p' ∈ B, pairRatio α H P p p' := by ring

end

end GelfondSarnak.Morphic
