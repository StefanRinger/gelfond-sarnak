import GelfondSarnak.Supplements.PowerPhaseSingle
import GelfondSarnak.Power.OriginalFiniteFourier
import GelfondSarnak.Arithmetic.PrimeBounds

/-!
# Paper: `b:power-phase-cylinders`, tools

* `pp_arc_count`: the arc bound `a:fejer` for the points `φ(n) mod 1`, `n` in a finite set of
  naturals: `|#{n : φ(n) ∈ A} - |A| #S| ≤ #S · 2/√H + H W` when all Fourier sums of frequency
  `0 < |k| < H` are at most `W`.
* The level `q^{L_X}` with `L_X = ⌊(log_q X)/10⌋` lies in `[X^{1/10}/q, X^{1/10}]`.
* The dyadic indices `X ≤ n < 2X` form a `SummationInterval` with at least `X/2` points.
* At most `10 X / log X` primes lie in `[X, 2X)`.
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped BigOperators

namespace GelfondSarnak.Supplements

/-! ## The arc bound for finite sets of naturals -/

/-- A sum over `Fin #S` along the increasing enumeration of `S` is the sum over `S`. -/
theorem pp_sum_orderEmb {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (G : ℕ → M) :
    ∑ p : Fin S.card, G (S.orderEmbOfFin rfl p) = ∑ n ∈ S, G n := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_map]
  rfl

/-- Paper: `a:fejer` for finite sets of naturals. -/
theorem pp_arc_count (S : Finset ℕ) (φ : ℕ → ℝ) {H : ℕ} (hH : 0 < H) {W : ℝ} (hW : 0 ≤ W)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) → ‖∑ n ∈ S, e ((k : ℝ) * φ n)‖ ≤ W)
    (A : ArcSet) :
    |(arcCount S φ A : ℝ) - A.length * (S.card : ℝ)| ≤
      (S.card : ℝ) * (2 / Real.sqrt H) + (H : ℝ) * W := by
  classical
  set emb := S.orderEmbOfFin rfl with hemb
  have h := PowerTransfer.original_finite_arc_discrepancy (L := S.card) (H := H)
    (fun p => φ (emb p)) (Y := 1) (E := W) one_pos hH hW
    (fun k hk hkH => by
      rw [one_mul, pp_sum_orderEmb S (fun n => e ((k : ℝ) * φ n))]
      exact hmode k hk hkH) A
  have hcard : ((Finset.univ.filter (fun p : Fin S.card =>
      ((φ (emb p) : ℝ) : UnitAddCircle) ∈ A.carrier)).card : ℝ) = arcCount S φ A := by
    unfold arcCount
    congr 1
    rw [Finset.card_filter, Finset.card_filter]
    exact pp_sum_orderEmb S (fun n => if ((φ n : ℝ) : UnitAddCircle) ∈ A.carrier then 1 else 0)
  rw [hcard] at h
  simpa only [div_one, mul_comm (A.length)] using h

/-- Every count of points in an arc is at most the number of points. -/
theorem pp_arc_count_trivial (S : Finset ℕ) (φ : ℕ → ℝ) (A : ArcSet) :
    |(arcCount S φ A : ℝ) - A.length * (S.card : ℝ)| ≤ S.card := by
  classical
  have h1 : (arcCount S φ A : ℝ) ≤ S.card := by
    unfold arcCount
    exact_mod_cast Finset.card_filter_le _ _
  have h2 : A.length * (S.card : ℝ) ≤ S.card :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) A.length_le_one
  have h3 : 0 ≤ A.length * (S.card : ℝ) := mul_nonneg A.length_nonneg (Nat.cast_nonneg _)
  have h4 : (0 : ℝ) ≤ arcCount S φ A := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-! ## The digit level -/

/-- `q^{L_X} ≤ X^{1/10}`. -/
theorem cylinderLevel_pow_le {q : ℕ} (hq : 2 ≤ q) {X : ℝ} (hX : 1 ≤ X) :
    (q : ℝ) ^ cylinderLevel q X ≤ X ^ (1 / 10 : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.logb q X / 10 := div_nonneg (Real.logb_nonneg hq1 hX) (by norm_num)
  unfold cylinderLevel
  rw [← Real.rpow_natCast]
  calc (q : ℝ) ^ (⌊Real.logb q X / 10⌋₊ : ℝ) ≤ (q : ℝ) ^ (Real.logb q X / 10) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le (Nat.floor_le hlog)
    _ = X ^ (1 / 10 : ℝ) := by
        rw [div_eq_mul_one_div, Real.rpow_mul (by positivity), Real.rpow_logb (by positivity)
          hq1.ne' hX0]

/-- `X^{1/10} ≤ q · q^{L_X}`. -/
theorem cylinderLevel_pow_ge {q : ℕ} (hq : 2 ≤ q) {X : ℝ} (hX : 1 ≤ X) :
    X ^ (1 / 10 : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ cylinderLevel q X := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hX0 : 0 < X := by linarith
  unfold cylinderLevel
  rw [← Real.rpow_natCast, ← Real.rpow_one_add' hq0.le (by positivity)]
  calc X ^ (1 / 10 : ℝ) = (q : ℝ) ^ (Real.logb q X / 10) := by
        rw [div_eq_mul_one_div (Real.logb q X), Real.rpow_mul hq0.le,
          Real.rpow_logb hq0 hq1.ne' hX0]
    _ ≤ (q : ℝ) ^ (1 + (⌊Real.logb q X / 10⌋₊ : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        have := Nat.lt_floor_add_one (Real.logb q X / 10)
        linarith

/-- `q^{L_X} > 0`. -/
theorem cylinderLevel_pow_pos {q : ℕ} (hq : 2 ≤ q) (X : ℝ) :
    0 < (q : ℝ) ^ cylinderLevel q X := by
  have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  positivity

/-! ## Dyadic indices -/

/-- The integers of `[X, 2X)` as a `SummationInterval`. -/
def dyadicInterval (X : ℝ) : Arithmetic.SummationInterval X where
  indices := dyadicIndices X
  orderConnected := by
    constructor
    intro x hx y hy n hn
    simp only [dyadicIndices, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy ⊢
    refine ⟨lt_of_le_of_lt hn.2 hy.1, le_trans hx.2 (by exact_mod_cast hn.1)⟩
  lower := by
    intro n hn
    simp only [dyadicIndices, Finset.mem_filter] at hn
    exact hn.2
  upper := by
    intro n hn
    simp only [dyadicIndices, Finset.mem_filter, Finset.mem_range] at hn
    exact Nat.lt_ceil.mp hn.1

/-- For `X ≥ 2` there are at least `X/2` integers in `[X, 2X)`. -/
theorem dyadicIndices_card_ge {X : ℝ} (hX : 2 ≤ X) : X / 2 ≤ ((dyadicIndices X).card : ℝ) := by
  have hsub : Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊ ⊆ dyadicIndices X := by
    intro n hn
    have h := Finset.mem_Ico.mp hn
    simp only [dyadicIndices, Finset.mem_filter, Finset.mem_range]
    exact ⟨h.2, (Nat.le_ceil X).trans (by exact_mod_cast h.1)⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have hle : ⌈X⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono (by linarith)
  have h1 : 2 * X ≤ (⌈2 * X⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcast : ((⌈2 * X⌉₊ - ⌈X⌉₊ : ℕ) : ℝ) = (⌈2 * X⌉₊ : ℝ) - ⌈X⌉₊ := by
    rw [Nat.cast_sub hle]
  have : ((⌈2 * X⌉₊ - ⌈X⌉₊ : ℕ) : ℝ) ≤ (dyadicIndices X).card := by exact_mod_cast hcard
  linarith

/-! ## Primes in `[X, 2X)` -/

/-- For `X ≥ 2`, at most `10 X / log X` primes lie in a subinterval of `[X, 2X)`. -/
theorem pp_prime_card_le {X : ℝ} (hX : 2 ≤ X) (I : Arithmetic.SummationInterval X) :
    ((I.indices.filter Nat.Prime).card : ℝ) ≤ 10 * X / Real.log X := by
  set N : ℕ := ⌊2 * X⌋₊ with hN
  have hN4 : 4 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hNX : X ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (2 * X)
    rw [← hN] at this
    linarith
  have hN2X : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hsub : I.indices.filter Nat.Prime ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro n hn
    have h := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨h.2.one_lt.le, ?_⟩, h.2⟩
    exact Nat.le_floor (I.upper n h.1).le
  have hcard : ((I.indices.filter Nat.Prime).card : ℝ) ≤ (Targets.primeCount N : ℝ) := by
    unfold Targets.primeCount
    exact_mod_cast Finset.card_le_card hsub
  have hup := Arithmetic.primeCount_upper N (by omega)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogN : Real.log X ≤ Real.log N := Real.log_le_log (by linarith) hNX
  have hlog4 : Real.log 4 < 7 / 5 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hconst : 0 ≤ 2 * Real.log 4 + 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  calc ((I.indices.filter Nat.Prime).card : ℝ) ≤ (2 * Real.log 4 + 2) * (N : ℝ) / Real.log N :=
        hcard.trans hup
    _ ≤ (2 * Real.log 4 + 2) * (2 * X) / Real.log X := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN2X hconst) hlogX hlogN
    _ ≤ 10 * X / Real.log X := by
        apply div_le_div_of_nonneg_right _ hlogX.le
        have hX0 : 0 ≤ X := by linarith
        have := mul_le_mul_of_nonneg_right (by linarith : 4 * Real.log 4 + 4 ≤ 10) hX0
        linarith

/-! ## Floors -/

/-- `t/2 ≤ ⌊t⌋` for `t ≥ 1`. -/
theorem pp_half_le_floor {t : ℝ} (ht : 1 ≤ t) : t / 2 ≤ (⌊t⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast ht)
  have h2 := Nat.lt_floor_add_one t
  linarith

end GelfondSarnak.Supplements
