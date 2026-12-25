import GelfondSarnak.PisotNumeration.CSampRows
import GelfondSarnak.Drawing.Upper.Support

/-!
# The movement bound of the row weight

Paper, proof of Proposition `c:arithmetic-sampling`, before `c:weighted-translation`:
"For `w = x + D_* u t`, `x ∈ [⌊N²⌋]`, `t ∈ [T]` … On the support of either `𝒲(y,u)` or
`𝒲(y+w,u)`, `‖(R(y+w) − R(y))u^k‖ ≪ N^{−10} ρ_R` (`1 ≤ k ≤ j_R`). To see this from `y`, expand
a divided derivative of order `l`. It is an integer multiple of a constrained row of order
`j_R + l`. In `w^l` a term with `x^{l−i}(D_* t)^i` uses `u^{k+i}`, where `k + i ≤ j_R + l`,
and has bound `O_s(N^{3l} ρ_R N^{−A_2 l})`. From `y + w` use `−x, −t`. Thus every unnormalized
doubled tent at `y` is at least `1/3` whenever either original product is nonzero. Lipschitz
continuity and telescoping give `|𝒲(y+w,u) − 𝒲(y,u)| ≪ N^{−10} 𝒲₂(y,u)`."

For the monomial rows of `CSampRows` (constrained rows only in the weight), with
`|x| ≤ N²`, `|D t| ≤ N³` (`D ≤ N²`, `|t| ≤ T ≤ N`):

* `csamp_rows_move_support`: on the support of `𝒲(y,u)`,
  `‖(R(y+w) − R(y))u^k‖ ≤ s(s+1)4^s N^{3−A} ρ_R`;
* `csamp_rowWeight_move`: `|𝒲(y+w,u) − 𝒲(y,u)| ≤ n 6^n ε 𝒲₂(y,u)` with
  `ε = s(s+1)4^s N^{3−A} ≤ 1/3` and `n` the number of tents.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer

variable {g r s : ℕ} {lset : Finset ℕ}

/-- The constrained rows. -/
abbrev CSampConstr (g r s : ℕ) (lset : Finset ℕ) : Type :=
  {R : CSampRowIdx g r s lset // ¬ CSampReservedRow R}

/-- The reserved rows. -/
abbrev CSampResv (g r s : ℕ) (lset : Finset ℕ) : Type :=
  {R : CSampRowIdx g r s lset // CSampReservedRow R}

/-- The order of a constrained row. -/
def csampConstrOrder (R : CSampConstr g r s lset) : ℕ := csampRowOrder R.1

/-- The values of the constrained rows at `y`. -/
def csampConstrValue (α : Fin r → ℝ) (mm : Fin g → ℤ) (y : ℝ) (R : CSampConstr g r s lset) :
    ℝ :=
  csampRowValue α mm R.1 y

/-- Paper: c:arithmetic-sampling. The row weight `𝒲(y,u)` (`cw = 1`) and `𝒲₂(y,u)`
(`cw = 2`) of the monomial rows, a product over the constrained rows only. -/
def csampRowWeight (g r s : ℕ) (lset : Finset ℕ) (cw N : ℝ) (A : ℕ) (α : Fin r → ℝ)
    (mm : Fin g → ℤ) (y : ℝ) (u : ℤ) : ℝ :=
  csampWeight cw N A (csampConstrOrder (g := g) (r := r) (s := s) (lset := lset))
    (csampConstrValue α mm y) u

/-! ### Elementary circle-norm bounds -/

theorem csamp_circleNorm_natMul (n : ℕ) (x : ℝ) : circleNorm (n * x) ≤ n * circleNorm x := by
  induction n with
  | zero => simp [circleNorm]
  | succ k ih =>
    push_cast
    calc circleNorm ((k + 1) * x) = circleNorm (k * x + x) := by ring_nf
      _ ≤ circleNorm (k * x) + circleNorm x := circleNorm_add_le _ _
      _ ≤ k * circleNorm x + circleNorm x := by linarith
      _ = (k + 1) * circleNorm x := by ring

theorem csamp_circleNorm_intMul (n : ℤ) (x : ℝ) : circleNorm (n * x) ≤ |(n : ℝ)| * circleNorm x := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]
    have := csamp_circleNorm_natMul n.natAbs x
    simpa [abs_of_nonneg] using this
  · rw [h]
    have := csamp_circleNorm_natMul n.natAbs x
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, circleNorm_neg, abs_neg,
      Nat.abs_cast]
    exact this

theorem csamp_circleNorm_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    circleNorm (∑ i ∈ S, f i) ≤ ∑ i ∈ S, circleNorm (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [circleNorm]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (circleNorm_add_le _ _).trans (by linarith)

/-! ### Support of the weight -/

/-- On the support of `𝒲(y,u)`, every tent coordinate is inside its tent:
`‖R(y)u^e‖ < N^{−A j_R}` for every constrained `R` and `1 ≤ e ≤ j_R`. -/
theorem csamp_rowWeight_support {N : ℝ} (hN : 0 < N) (A : ℕ) (α : Fin r → ℝ) (mm : Fin g → ℤ)
    (y : ℝ) (u : ℤ) (h : csampRowWeight g r s lset 1 N A α mm y u ≠ 0)
    (R : CSampConstr g r s lset) (e : ℕ) (he1 : 1 ≤ e) (he : e ≤ csampConstrOrder R) :
    circleNorm (csampConstrValue α mm y R * (u : ℝ) ^ e) <
      N ^ (-((A : ℝ) * (csampConstrOrder R : ℝ))) := by
  unfold csampRowWeight csampWeight RowCoordinates.weight at h
  have hi := tent_ne_zero_of_productTentWeight_ne_zero _ _ h ⟨R, ⟨e - 1, by omega⟩⟩
  have hr : 0 < (1 : ℝ) * csampRadius N A csampConstrOrder ⟨R, ⟨e - 1, by omega⟩⟩ := by
    rw [one_mul]; exact csampRadius_pos hN A _ _
  have := Drawing.norm_lt_of_circleTent_ne_zero hr _ hi
  simp only [RowCoordinates.coordinate, csampRows, Nat.cast_one, one_mul, sub_zero,
    csampRadius] at this
  have he' : e - 1 + 1 = e := by omega
  rw [he'] at this
  exact this

/-! ### The movement estimate -/

/-- Paper: c:arithmetic-sampling (movement of the weight). On the support of `𝒲(y,u)`,
for `w = x + D u t` with `|x| ≤ N²`, `|D t| ≤ N³`, every constrained row `R` and
`1 ≤ k ≤ j_R`: `‖(R(y+w) − R(y))u^k‖ ≤ s(s+1)4^s N^{3−A} N^{−A j_R}`. -/
theorem csamp_rows_move_support {N : ℝ} (hN : 1 ≤ N) {A : ℕ} (hA : 3 ≤ A) (α : Fin r → ℝ)
    (mm : Fin g → ℤ) (y : ℝ) (x D t u : ℤ) (hx : |(x : ℝ)| ≤ N ^ 2) (hDt : |((D * t : ℤ) : ℝ)| ≤ N ^ 3)
    (h : csampRowWeight g r s lset 1 N A α mm y u ≠ 0)
    (R : CSampConstr g r s lset) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ csampConstrOrder R) :
    circleNorm ((csampConstrValue α mm (y + ((x + D * u * t : ℤ) : ℝ)) R -
        csampConstrValue α mm y R) * (u : ℝ) ^ k) ≤
      (s * (s + 1) : ℝ) * 4 ^ s * N ^ (3 - (A : ℝ)) *
        N ^ (-((A : ℝ) * (csampConstrOrder R : ℝ))) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  set ρ := R.1.deg with hρ
  set w : ℝ := ((x + D * u * t : ℤ) : ℝ) with hw
  set jR : ℕ := csampConstrOrder R with hjR
  -- the lower rows
  let Rm : Fin ρ → CSampConstr g r s lset := fun m =>
    ⟨csampRowLower R.1 m m.2.le, csamp_not_reserved_of_order (by
      rw [csampRowLower_order]; have := csampRowOrder_pos R.1; have := m.2; omega)⟩
  have hRm_order : ∀ m : Fin ρ, csampConstrOrder (Rm m) = jR + (ρ - m) := fun m =>
    csampRowLower_order R.1 m m.2.le
  -- the integer coefficients and the exponents of `u`
  let cf : (m : Fin ρ) → ℕ → ℤ := fun m μ =>
    (ρ.choose m : ℤ) * ((ρ - m).choose μ : ℤ) * x ^ μ * (D * t) ^ (ρ - m - μ)
  have hexp : (csampConstrValue α mm (y + w) R - csampConstrValue α mm y R) * (u : ℝ) ^ k =
      ∑ m : Fin ρ, ∑ μ ∈ Finset.range (ρ - m + 1),
        (cf m μ : ℝ) * (csampConstrValue α mm y (Rm m) * (u : ℝ) ^ (k + (ρ - m - μ))) := by
    unfold csampConstrValue
    rw [csamp_row_value_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hw' : w = (x : ℝ) + (D * t : ℤ) * u := by rw [hw]; push_cast; ring
    rw [hw', add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [cf, Rm]
    push_cast
    rw [pow_add, mul_pow]
    ring
  rw [hexp]
  -- the bound of each term
  have hterm : ∀ m : Fin ρ, ∀ μ ∈ Finset.range (ρ - m + 1),
      circleNorm ((cf m μ : ℝ) * (csampConstrValue α mm y (Rm m) * (u : ℝ) ^ (k + (ρ - m - μ)))) ≤
        4 ^ s * N ^ (3 - (A : ℝ)) * N ^ (-((A : ℝ) * (jR : ℝ))) := by
    intro m μ hμ
    rw [Finset.mem_range] at hμ
    have hn1 : 1 ≤ ρ - m := by have := m.2; omega
    have hρs : ρ ≤ s := by have := R.1.deg_lt_pw; have := R.1.pw_le; omega
    -- the support bound of the lower row
    have hsupp := csamp_rowWeight_support hN0 A α mm y u h (Rm m) (k + (ρ - m - μ)) (by omega)
      (by rw [hRm_order]; omega)
    rw [hRm_order] at hsupp
    -- the coefficient bound `|c| ≤ 4^s N^{3(ρ − m)}`
    have hcf : |(cf m μ : ℝ)| ≤ 4 ^ s * N ^ (3 * ((ρ - m : ℕ) : ℝ)) := by
      simp only [cf]
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
      have hc1 : |(ρ.choose m : ℝ)| ≤ 2 ^ s := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        calc (ρ.choose m : ℝ) ≤ 2 ^ ρ := by exact_mod_cast Nat.choose_le_two_pow ρ m
          _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hρs
      have hc2 : |((ρ - m).choose μ : ℝ)| ≤ 2 ^ s := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        calc ((ρ - m).choose μ : ℝ) ≤ 2 ^ (ρ - m) := by exact_mod_cast Nat.choose_le_two_pow _ μ
          _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
      have hDt' : |(D : ℝ) * t| ≤ N ^ 3 := by simpa using hDt
      have hxp : |(x : ℝ)| ^ μ ≤ (N ^ 3) ^ μ := by
        apply pow_le_pow_left₀ (abs_nonneg _)
        calc |(x : ℝ)| ≤ N ^ 2 := hx
          _ ≤ N ^ 3 := pow_le_pow_right₀ hN (by norm_num)
      have hDp : |(D : ℝ) * t| ^ (ρ - m - μ) ≤ (N ^ 3) ^ (ρ - m - μ) :=
        pow_le_pow_left₀ (abs_nonneg _) hDt' _
      have hN3 : (N ^ 3) ^ μ * (N ^ 3) ^ (ρ - m - μ) = N ^ (3 * ((ρ - m : ℕ) : ℝ)) := by
        rw [← pow_add, show μ + (ρ - m - μ) = ρ - m by omega, ← pow_mul,
          ← Real.rpow_natCast]
        push_cast
        ring_nf
      calc |(ρ.choose m : ℝ)| * |((ρ - m).choose μ : ℝ)| * |(x : ℝ)| ^ μ * |(D : ℝ) * t| ^ (ρ - m - μ)
          ≤ 2 ^ s * 2 ^ s * (N ^ 3) ^ μ * (N ^ 3) ^ (ρ - m - μ) := by gcongr
        _ = 4 ^ s * N ^ (3 * ((ρ - m : ℕ) : ℝ)) := by
          rw [mul_assoc _ ((N ^ 3) ^ μ), hN3, ← mul_pow]; norm_num
    calc circleNorm ((cf m μ : ℝ) * (csampConstrValue α mm y (Rm m) * (u : ℝ) ^ (k + (ρ - m - μ))))
        ≤ |(cf m μ : ℝ)| * circleNorm (csampConstrValue α mm y (Rm m) * (u : ℝ) ^ (k + (ρ - m - μ))) :=
          csamp_circleNorm_intMul _ _
      _ ≤ (4 ^ s * N ^ (3 * ((ρ - m : ℕ) : ℝ))) *
            N ^ (-((A : ℝ) * ((jR + (ρ - m) : ℕ) : ℝ))) :=
          mul_le_mul hcf hsupp.le (by unfold circleNorm; positivity) (by positivity)
      _ = 4 ^ s * N ^ ((3 - (A : ℝ)) * ((ρ - m : ℕ) : ℝ)) * N ^ (-((A : ℝ) * (jR : ℝ))) := by
          rw [mul_assoc, ← Real.rpow_add hN0, mul_assoc, ← Real.rpow_add hN0]
          congr 2
          push_cast
          ring
      _ ≤ 4 ^ s * N ^ (3 - (A : ℝ)) * N ^ (-((A : ℝ) * (jR : ℝ))) := by
          have h3A : 3 - (A : ℝ) ≤ 0 := by
            have : (3 : ℝ) ≤ A := by exact_mod_cast hA
            linarith
          have hn1' : (1 : ℝ) ≤ ((ρ - m : ℕ) : ℝ) := by exact_mod_cast hn1
          have hex : (3 - (A : ℝ)) * ((ρ - m : ℕ) : ℝ) ≤ 3 - (A : ℝ) := by nlinarith
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hex) (by positivity)
  -- sum of the bounds
  refine (csamp_circleNorm_sum _ _).trans ?_
  refine (Finset.sum_le_sum fun m _ => (csamp_circleNorm_sum _ _).trans
    (Finset.sum_le_sum fun μ hμ => hterm m μ hμ)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set Bd : ℝ := 4 ^ s * N ^ (3 - (A : ℝ)) * N ^ (-((A : ℝ) * (jR : ℝ)))
  have hBd : 0 ≤ Bd := by positivity
  have hρs : ρ ≤ s := by have := R.1.deg_lt_pw; have := R.1.pw_le; omega
  calc ∑ m : Fin ρ, ((ρ - m + 1 : ℕ) : ℝ) * Bd ≤ ∑ _m : Fin ρ, ((s + 1 : ℕ) : ℝ) * Bd :=
        Finset.sum_le_sum fun m _ => by
          apply mul_le_mul_of_nonneg_right _ hBd
          exact_mod_cast (by omega : ρ - m + 1 ≤ s + 1)
    _ = (ρ : ℝ) * ((s + 1 : ℕ) * Bd) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (s : ℝ) * ((s + 1 : ℕ) * Bd) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hρs) (by positivity)
    _ = (s * (s + 1) : ℝ) * 4 ^ s * N ^ (3 - (A : ℝ)) * N ^ (-((A : ℝ) * (jR : ℝ))) := by
        simp only [Bd]; push_cast; ring

/-- Paper: c:arithmetic-sampling ("Lipschitz continuity and telescoping give
`|𝒲(y+w,u) − 𝒲(y,u)| ≪ N^{−10} 𝒲₂(y,u)`"): with `w = x + D u t`, `|x| ≤ N²`, `|D t| ≤ N³`
and `ε = s(s+1)4^s N^{3−A} ≤ 1/3`,
`|𝒲(y+w,u) − 𝒲(y,u)| ≤ n 6^n ε 𝒲₂(y,u)`, `n` the number of tents. -/
theorem csamp_rowWeight_move {N : ℝ} (hN : 1 ≤ N) {A : ℕ} (hA : 3 ≤ A) (α : Fin r → ℝ)
    (mm : Fin g → ℤ) (y : ℝ) (x D t u : ℤ) (hx : |(x : ℝ)| ≤ N ^ 2)
    (hDt : |((D * t : ℤ) : ℝ)| ≤ N ^ 3)
    (hε : (s * (s + 1) : ℝ) * 4 ^ s * N ^ (3 - (A : ℝ)) ≤ 1 / 3) :
    |csampRowWeight g r s lset 1 N A α mm (y + ((x + D * u * t : ℤ) : ℝ)) u -
        csampRowWeight g r s lset 1 N A α mm y u| ≤
      (Fintype.card (CSampTent (csampConstrOrder (g := g) (r := r) (s := s) (lset := lset))) : ℝ) *
        6 ^ Fintype.card (CSampTent (csampConstrOrder (g := g) (r := r) (s := s) (lset := lset))) *
        ((s * (s + 1) : ℝ) * 4 ^ s * N ^ (3 - (A : ℝ))) *
        csampRowWeight g r s lset 2 N A α mm y u := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  set ε : ℝ := (s * (s + 1) : ℝ) * 4 ^ s * N ^ (3 - (A : ℝ)) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  set w : ℝ := ((x + D * u * t : ℤ) : ℝ) with hw
  set radius : CSampTent (csampConstrOrder (g := g) (r := r) (s := s) (lset := lset)) → ℝ :=
    fun i => 1 * csampRadius N A csampConstrOrder i with hradius
  have hr : ∀ i, 0 < radius i := fun i => by
    simp only [radius, one_mul]; exact csampRadius_pos hN0 A _ i
  let X : CSampTent (csampConstrOrder (g := g) (r := r) (s := s) (lset := lset)) →
      UnitAddCircle :=
    (csampRows csampConstrOrder).coordinate (csampConstrValue α mm y) (fun _ => 0) u
  let Y : CSampTent (csampConstrOrder (g := g) (r := r) (s := s) (lset := lset)) →
      UnitAddCircle :=
    (csampRows csampConstrOrder).coordinate (csampConstrValue α mm (y + w)) (fun _ => 0) u
  have hXi : ∀ i, X i - Y i = ((csampConstrValue α mm y i.1 * (u : ℝ) ^ (i.2.val + 1) -
      csampConstrValue α mm (y + w) i.1 * (u : ℝ) ^ (i.2.val + 1) : ℝ) : UnitAddCircle) := by
    intro i
    simp only [X, Y, RowCoordinates.coordinate, csampRows, Nat.cast_one, one_mul, sub_zero]
    rfl
  have hmove : productTentWeight radius X ≠ 0 ∨ productTentWeight radius Y ≠ 0 →
      ∀ i, ‖X i - Y i‖ ≤ ε * radius i := by
    intro hs i
    rw [hXi]
    change circleNorm _ ≤ _
    have hk1 : 1 ≤ i.2.val + 1 := Nat.le_add_left 1 _
    have hk : i.2.val + 1 ≤ csampConstrOrder i.1 := i.2.2
    simp only [radius, one_mul, csampRadius]
    rcases hs with hX | hY
    · have := csamp_rows_move_support (lset := lset) hN hA α mm y x D t u hx hDt hX i.1 _ hk1 hk
      rw [show csampConstrValue α mm y i.1 * (u : ℝ) ^ (i.2.val + 1) -
          csampConstrValue α mm (y + w) i.1 * (u : ℝ) ^ (i.2.val + 1) =
          -((csampConstrValue α mm (y + w) i.1 - csampConstrValue α mm y i.1) *
            (u : ℝ) ^ (i.2.val + 1)) by ring, circleNorm_neg]
      exact this
    · have hx' : |((-x : ℤ) : ℝ)| ≤ N ^ 2 := by simpa using hx
      have hDt' : |((D * -t : ℤ) : ℝ)| ≤ N ^ 3 := by simpa using hDt
      have hY' : csampRowWeight g r s lset 1 N A α mm (y + w) u ≠ 0 := hY
      have := csamp_rows_move_support (lset := lset) hN hA α mm (y + w) (-x) D (-t) u hx' hDt'
        hY' i.1 _ hk1 hk
      have hyw : y + w + (((-x) + D * u * (-t) : ℤ) : ℝ) = y := by
        rw [hw]; push_cast; ring
      rw [hyw] at this
      rw [show csampConstrValue α mm y i.1 * (u : ℝ) ^ (i.2.val + 1) -
          csampConstrValue α mm (y + w) i.1 * (u : ℝ) ^ (i.2.val + 1) =
          (csampConstrValue α mm y i.1 - csampConstrValue α mm (y + w) i.1) *
            (u : ℝ) ^ (i.2.val + 1) by ring]
      exact this
  have h := productTentWeight_move radius hr X Y hε0 hε hmove
  rw [abs_sub_comm]
  have hW1 : csampRowWeight g r s lset 1 N A α mm y u = productTentWeight radius X := rfl
  have hW1' : csampRowWeight g r s lset 1 N A α mm (y + w) u = productTentWeight radius Y := rfl
  have hW2 : csampRowWeight g r s lset 2 N A α mm y u = doubledProductTentWeight radius X := by
    simp only [doubledProductTentWeight, radius, one_mul]
    rfl
  rw [hW1, hW1', hW2]
  exact h

end GelfondSarnak.PisotNumeration
