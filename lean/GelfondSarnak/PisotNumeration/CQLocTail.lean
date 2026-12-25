import GelfondSarnak.PisotNumeration.CQLocDig
import GelfondSarnak.PisotNumeration.CQuadFinite

/-!
# Paired quadratic words: the score split and the frozen deep tail

Paper, proof of Proposition `c:quadratic-sampling`: the full score
`S(v) = ∑_{i ∈ ℤ} e_i(v)` of an integer `v ≥ 0` splits into the paired lower places
`1 − HW ≤ i < HW`, the paired upper windows `[(r−1)W, rW)` and `[1 − rW, 1 − (r−1)W)`,
`H < r ≤ J_t`, the positive terminal places `i ≥ J_t W` and the deep negative places
`i < 1 − J_t W` (`cqloc_score_split`).

The deep negative digits are frozen: with `L = J_t W − 1`, the remainder `r_{−L}(v) ∈ ℤ[β] ∩
[0, 1)` has the conjugate `v γ^L − ∑_{i ≥ −L} e_i(v) γ^{i+L}`, which is known to within `< 1`
from `v/β^L` to within `1/4` and the digits on `[−L, −L + W)` (the mirror word of the label
`J_t`), since `|γ| = 1/β`. Two elements `m + kβ` with `|m + kβ| < 1`, `|m + kγ| < 1` vanish
(their norm is an integer of absolute value `< 1`). Hence (`cqloc_negTerm_eq`): if
`|v₁ − v₂| < β^L/4` and the digits on `[−L, −L+W)` agree, then all digits below `−L` agree.

* `CQuadData.cqloc_small_eq_zero`, `CQuadData.cqloc_rem_formula`,
  `CQuadData.cqloc_rem_eq_of_close`, `CQuadData.cqloc_rem_eq_below`,
  `CQuadData.cqloc_negDigit_eq_of_rem`, `CQuadData.cqloc_negTerm_eq`;
* `cqloc_close_of_floor_eq`: equal indices `⌊4v/β^L⌋` give `|v₁ − v₂| < β^L/4`;
* `cqlocNegTerm`, `CQuadData.cqloc_negDigit_eventually`, `CQuadData.cqloc_negSum_split`,
  `CQuadData.cqloc_score_split`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

/-- The deep negative digit sum `∑_{j ≥ m} e_{−(j+1)}(x)` (the places `i ≤ −(m+1)`). -/
def cqlocNegTerm (β x : ℝ) (m : ℕ) : ℕ := ∑ᶠ j : ℕ, ccharNegDigit β x (m + j)

/-- Equal indices `⌊4v/β^L⌋` give `|v₁ − v₂| < β^L/4`. -/
theorem cqloc_close_of_floor_eq {β : ℝ} (hb : 0 < β) {v₁ v₂ : ℝ} (L : ℕ)
    (h : ⌊4 * v₁ / β ^ L⌋ = ⌊4 * v₂ / β ^ L⌋) : |v₁ - v₂| < β ^ L / 4 := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have hL : 0 < β ^ L := pow_pos hb L
  rw [← sub_div, ← mul_sub, abs_div, abs_of_pos hL, div_lt_one hL, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

namespace CQuadData

variable (q : CQuadData)

theorem cqloc_abs_gamma : |q.γ| = 1 / q.β := by
  have hm := q.mul_eq
  have hs : |(q.σ : ℝ)| = 1 := by rcases q.hσ with h | h <;> rw [h] <;> norm_num
  have hb0 := q.beta_pos
  have h1 := abs_mul q.β q.γ
  rw [hm, hs, abs_of_pos hb0] at h1
  rw [eq_div_iff hb0.ne']
  linarith

/-- Two elements `m + kβ` of `ℤ[β]` with `|m + kβ| < 1` and `|m + kγ| < 1` vanish: their norm
`m² + amk + σk²` is an integer of absolute value `< 1`. -/
theorem cqloc_small_eq_zero {m k : ℤ} (h1 : |(m : ℝ) + k * q.β| < 1)
    (h2 : |(m : ℝ) + k * q.γ| < 1) : m = 0 ∧ k = 0 := by
  have hN : ((m : ℝ) + k * q.β) * (m + k * q.γ) =
      ((m ^ 2 + q.a * m * k + q.σ * k ^ 2 : ℤ) : ℝ) := by
    have hs := q.sum_eq
    have hm := q.mul_eq
    have e : ((m : ℝ) + k * q.β) * (m + k * q.γ) =
        m ^ 2 + m * k * (q.β + q.γ) + k ^ 2 * (q.β * q.γ) := by ring
    rw [e, hs, hm]
    push_cast
    ring
  have habs : |((m ^ 2 + q.a * m * k + q.σ * k ^ 2 : ℤ) : ℝ)| < 1 := by
    rw [← hN, abs_mul]
    calc |(m : ℝ) + k * q.β| * |(m : ℝ) + k * q.γ| < 1 * 1 :=
          mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ = 1 := by ring
  have hz : m ^ 2 + q.a * m * k + q.σ * k ^ 2 = 0 := by
    have : |(m ^ 2 + q.a * m * k + q.σ * k ^ 2 : ℤ)| < 1 := by exact_mod_cast habs
    rw [abs_lt] at this
    omega
  have hz' : ((m : ℝ) + k * q.β) * (m + k * q.γ) = 0 := by rw [hN, hz]; simp
  rcases mul_eq_zero.1 hz' with h | h
  · exact q.lin_inj (m := m) (k := k) (m' := 0) (k' := 0) (by simpa using h)
  · have hg : q.γ = q.a - q.β := rfl
    rw [hg] at h
    obtain ⟨h3, h4⟩ := q.lin_inj (m := m + k * q.a) (k := -k) (m' := 0) (k' := 0)
      (by push_cast; linarith)
    have hk : k = 0 := by omega
    subst hk
    simp at h3
    exact ⟨h3, rfl⟩

/-- `r_{−L}(x) = xβ^L − ∑_{i < M + L} e_{i−L}(x) β^i` for `M ≥ top(x)`. -/
theorem cqloc_rem_formula {x : ℝ} (hx : 0 ≤ x) (L M : ℕ) (hM : topPlace q.β x ≤ M) :
    cqRem q.β x (-(L : ℤ)) = x * q.β ^ L -
      ∑ i ∈ range (M + L), (cqDig q.β x ((i : ℤ) - L) : ℝ) * q.β ^ i := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have h := cq_value hβ hx (-(L : ℤ)) (M + L)
  rw [show -(L : ℤ) + ((M + L : ℕ) : ℤ) = (M : ℤ) by push_cast; ring,
    cqRem_high (by exact_mod_cast hM), div_mul_cancel₀ _ (zpow_ne_zero _ hb0.ne')] at h
  have e2 : ∀ i : ℕ, q.β ^ (-(L : ℤ) + i) * q.β ^ L = q.β ^ i := by
    intro i
    rw [← zpow_natCast q.β L, ← zpow_add₀ hb0.ne', ← zpow_natCast q.β i]
    congr 1
    ring
  have e3 : q.β ^ (-(L : ℤ)) * q.β ^ L = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hb0.ne')]
  have h' := congrArg (· * q.β ^ L) h
  simp only [add_mul, Finset.sum_mul, mul_assoc, e2, e3, mul_one] at h'
  rw [h']
  simp only [show ∀ i : ℕ, -(L : ℤ) + i = (i : ℤ) - L from fun i => by ring]
  ring

/-- The polynomial `v X^L − ∑_{i < M+L} e_{i−L}(v) X^i` of the remainder `r_{−L}(v)`. -/
def cqlocRemPoly (v : ℕ) (L M : ℕ) : ℤ[X] :=
  C (v : ℤ) * X ^ L - ∑ i ∈ range (M + L), C (cqDig q.β v ((i : ℤ) - L) : ℤ) * X ^ i

theorem cqloc_aeval_remPoly (x : ℝ) (v : ℕ) (L M : ℕ) :
    aeval x (q.cqlocRemPoly v L M) =
      (v : ℝ) * x ^ L - ∑ i ∈ range (M + L), (cqDig q.β v ((i : ℤ) - L) : ℝ) * x ^ i := by
  simp [cqlocRemPoly]

/-- Paper: c:quadratic-sampling (the frozen deep tail). If `|v₁ − v₂| < β^L/4` and the digits
of `v₁, v₂` on `[−L, −L + W)` agree, with `⌊β⌋ β^{−W}/(1 − 1/β) ≤ 1/2`, then
`r_{−L}(v₁) = r_{−L}(v₂)`. -/
theorem cqloc_rem_eq_of_close {v₁ v₂ : ℕ} (L W : ℕ) (hclose : |(v₁ : ℝ) - v₂| < q.β ^ L / 4)
    (hdig : ∀ i < W, cqDig q.β v₁ ((i : ℤ) - L) = cqDig q.β v₂ ((i : ℤ) - L))
    (htail : (⌊q.β⌋₊ : ℝ) * ((1 / q.β) ^ W / (1 - 1 / q.β)) ≤ 1 / 2) :
    cqRem q.β v₁ (-(L : ℤ)) = cqRem q.β v₂ (-(L : ℤ)) := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  set M := max (topPlace q.β (v₁ : ℝ)) (topPlace q.β (v₂ : ℝ)) with hM
  set p := q.cqlocRemPoly v₁ L M - q.cqlocRemPoly v₂ L M with hp
  have hr1 := q.cqloc_rem_formula (Nat.cast_nonneg v₁) L M (le_max_left _ _)
  have hr2 := q.cqloc_rem_formula (Nat.cast_nonneg v₂) L M (le_max_right _ _)
  have hβp : aeval q.β p = cqRem q.β v₁ (-(L : ℤ)) - cqRem q.β v₂ (-(L : ℤ)) := by
    rw [hp, map_sub, q.cqloc_aeval_remPoly, q.cqloc_aeval_remPoly, hr1, hr2]
  obtain ⟨m, k, hm1, hm2⟩ := q.pair p
  have hb1 : |(m : ℝ) + k * q.β| < 1 := by
    rw [← hm1, hβp]
    have a1 := cqRem_mem hβ (Nat.cast_nonneg (α := ℝ) v₁) (-(L : ℤ))
    have a2 := cqRem_mem hβ (Nat.cast_nonneg (α := ℝ) v₂) (-(L : ℤ))
    rw [abs_lt]; constructor <;> linarith
  have hg := q.cqloc_abs_gamma
  have hinv0 : 0 ≤ 1 / q.β := by positivity
  have hinv1 : 1 / q.β < 1 := by rw [div_lt_one hb0]; exact hβ
  set g : ℕ → ℝ := fun i => if W ≤ i then (⌊q.β⌋₊ : ℝ) * (1 / q.β) ^ i else 0 with hgdef
  have hterm : ∀ i ∈ range (M + L), |((cqDig q.β v₁ ((i : ℤ) - L) : ℝ) -
      (cqDig q.β v₂ ((i : ℤ) - L) : ℝ)) * q.γ ^ i| ≤ g i := by
    intro i _
    rw [abs_mul, abs_pow, hg]
    by_cases hi : W ≤ i
    · simp only [hgdef, hi, ↓reduceIte]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hinv0 _)
      have d1 := cqDig_le hβ (Nat.cast_nonneg (α := ℝ) v₁) ((i : ℤ) - L)
      have d2 := cqDig_le hβ (Nat.cast_nonneg (α := ℝ) v₂) ((i : ℤ) - L)
      have d1' : (cqDig q.β v₁ ((i : ℤ) - L) : ℝ) ≤ ⌊q.β⌋₊ := by exact_mod_cast d1
      have d2' : (cqDig q.β v₂ ((i : ℤ) - L) : ℝ) ≤ ⌊q.β⌋₊ := by exact_mod_cast d2
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (cqDig q.β v₁ ((i : ℤ) - L)) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (cqDig q.β v₂ ((i : ℤ) - L)) : (0 : ℝ) ≤ _)]
    · simp only [hgdef, hi, ↓reduceIte]
      rw [hdig i (by omega), sub_self, abs_zero, zero_mul]
  have hgsum : ∑ i ∈ range (M + L), g i ≤ 1 / 2 := by
    have hg0 : ∀ i, 0 ≤ g i := fun i => by
      simp only [hgdef]; split_ifs <;> positivity
    calc ∑ i ∈ range (M + L), g i ≤ ∑ i ∈ range (M + L + W), g i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun i _ _ => hg0 i
      _ = ∑ i ∈ Ico W (M + L + W), (⌊q.β⌋₊ : ℝ) * (1 / q.β) ^ i := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : W ≤ M + L + W)]
          rw [Finset.sum_eq_zero (fun i hi => by
            rw [Finset.mem_range] at hi
            have hi' : ¬ W ≤ i := by omega
            simp only [hgdef, hi', ↓reduceIte]), zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : W ≤ i := (Finset.mem_Ico.1 hi).1
          simp only [hgdef, hi', ↓reduceIte]
      _ ≤ (⌊q.β⌋₊ : ℝ) * ((1 / q.β) ^ W / (1 - 1 / q.β)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hinv0 hinv1)
            (Nat.cast_nonneg _)
      _ ≤ 1 / 2 := htail
  have hb2 : |(m : ℝ) + k * q.γ| < 1 := by
    rw [← hm2, hp, map_sub, q.cqloc_aeval_remPoly, q.cqloc_aeval_remPoly]
    have e : (v₁ : ℝ) * q.γ ^ L - ∑ i ∈ range (M + L), (cqDig q.β v₁ ((i : ℤ) - L) : ℝ) *
        q.γ ^ i - ((v₂ : ℝ) * q.γ ^ L - ∑ i ∈ range (M + L),
          (cqDig q.β v₂ ((i : ℤ) - L) : ℝ) * q.γ ^ i) =
        ((v₁ : ℝ) - v₂) * q.γ ^ L - ∑ i ∈ range (M + L), ((cqDig q.β v₁ ((i : ℤ) - L) : ℝ) -
          (cqDig q.β v₂ ((i : ℤ) - L) : ℝ)) * q.γ ^ i := by
      rw [sub_mul, Finset.sum_congr rfl fun i _ => sub_mul _ _ _, Finset.sum_sub_distrib]
      ring
    rw [e]
    have h1 : |((v₁ : ℝ) - v₂) * q.γ ^ L| < 1 / 4 := by
      rw [abs_mul, abs_pow, hg, div_pow, one_pow]
      have hL : 0 < q.β ^ L := pow_pos hb0 L
      rw [mul_one_div, div_lt_iff₀ hL]
      linarith
    have h2 := Finset.abs_sum_le_sum_abs (s := range (M + L))
      (fun i : ℕ => ((cqDig q.β v₁ ((i : ℤ) - L) : ℝ) - (cqDig q.β v₂ ((i : ℤ) - L) : ℝ)) *
        q.γ ^ i)
    have h3 := Finset.sum_le_sum hterm
    calc _ ≤ |((v₁ : ℝ) - v₂) * q.γ ^ L| + |∑ i ∈ range (M + L),
          ((cqDig q.β v₁ ((i : ℤ) - L) : ℝ) - (cqDig q.β v₂ ((i : ℤ) - L) : ℝ)) * q.γ ^ i| :=
          abs_sub _ _
      _ < 1 := by linarith
  obtain ⟨hm0, hk0⟩ := q.cqloc_small_eq_zero hb1 hb2
  have : aeval q.β p = 0 := by rw [hm1, hm0, hk0]; simp
  rw [hβp] at this
  linarith

/-- Equal remainders at `−L` give equal remainders at all places `l ≤ −L`. -/
theorem cqloc_rem_eq_below {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (L : ℕ)
    (h : cqRem q.β x₁ (-(L : ℤ)) = cqRem q.β x₂ (-(L : ℤ))) (n : ℕ) :
    cqRem q.β x₁ (-(L : ℤ) - n) = cqRem q.β x₂ (-(L : ℤ) - n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [cqRem_step q.one_lt hx₁, cqRem_step q.one_lt hx₂,
      show -(L : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 = -(L : ℤ) - n by push_cast; ring, ih]

/-- Equal remainders at `−L` give equal digits `e_{−(j+1)}` for `j ≥ L`. -/
theorem cqloc_negDigit_eq_of_rem {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (L : ℕ)
    (h : cqRem q.β x₁ (-(L : ℤ)) = cqRem q.β x₂ (-(L : ℤ))) {j : ℕ} (hj : L ≤ j) :
    ccharNegDigit q.β x₁ j = ccharNegDigit q.β x₂ j := by
  rw [← cqDig_neg_eq q.one_lt hx₁, ← cqDig_neg_eq q.one_lt hx₂]
  unfold cqDig
  have := q.cqloc_rem_eq_below hx₁ hx₂ L h (j - L)
  rw [show -((j : ℤ) + 1) + 1 = -(L : ℤ) - ((j - L : ℕ) : ℤ) by omega, this]

/-- Paper: c:quadratic-sampling. The frozen deep tail: under the hypotheses of
`cqloc_rem_eq_of_close`, the deep negative digit sums `∑_{j ≥ L} e_{−(j+1)}` agree. -/
theorem cqloc_negTerm_eq {v₁ v₂ : ℕ} (L W : ℕ) (hclose : |(v₁ : ℝ) - v₂| < q.β ^ L / 4)
    (hdig : ∀ i < W, cqDig q.β v₁ ((i : ℤ) - L) = cqDig q.β v₂ ((i : ℤ) - L))
    (htail : (⌊q.β⌋₊ : ℝ) * ((1 / q.β) ^ W / (1 - 1 / q.β)) ≤ 1 / 2) :
    cqlocNegTerm q.β v₁ L = cqlocNegTerm q.β v₂ L := by
  have h := q.cqloc_rem_eq_of_close L W hclose hdig htail
  unfold cqlocNegTerm
  congr 1
  funext j
  exact q.cqloc_negDigit_eq_of_rem (Nat.cast_nonneg _) (Nat.cast_nonneg _) L h (Nat.le_add_right L j)

/-! ### The score split -/

/-- The negative digits of an integer `v ≥ 0` vanish eventually. -/
theorem cqloc_negDigit_eventually (v : ℕ) : ∃ n : ℕ, ∀ j, n ≤ j → ccharNegDigit q.β v j = 0 := by
  obtain ⟨m, hm⟩ := q.cquad_finite v
  refine ⟨m, fun j hj => ?_⟩
  rw [← cqDig_neg_eq q.one_lt (Nat.cast_nonneg _)]
  unfold cqDig
  rw [show -((j : ℤ) + 1) + 1 = -(j : ℤ) by ring, hm _ (by omega), mul_zero, Nat.floor_zero]

/-- `∑_j e_{−(j+1)}(v) = ∑_{j < m} e_{−(j+1)}(v) + ∑_{j ≥ m} e_{−(j+1)}(v)`. -/
theorem cqloc_negSum_split (v : ℕ) (m : ℕ) :
    (∑ᶠ j : ℕ, ccharNegDigit q.β v j) =
      ∑ j ∈ range m, ccharNegDigit q.β v j + cqlocNegTerm q.β v m := by
  obtain ⟨n, hn⟩ := q.cqloc_negDigit_eventually v
  have h1 : (∑ᶠ j : ℕ, ccharNegDigit q.β v j) = ∑ j ∈ range (m + n), ccharNegDigit q.β v j := by
    refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
    rw [Function.mem_support] at hj
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hj (hn j (by omega))
  have h2 : cqlocNegTerm q.β v m = ∑ j ∈ range n, ccharNegDigit q.β v (m + j) := by
    refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
    rw [Function.mem_support] at hj
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hj (hn _ (by omega))
  rw [h1, h2, Finset.sum_range_add]

variable [Fact (IsIntegral ℤ q.β)]

/-- Paper: c:quadratic-sampling. The split of the score `S(v)` of an integer `v ≥ 0` into the
paired lower places `1 − HW ≤ i < HW`, the paired upper windows `H < r ≤ J_t`, the positive
terminal places `i ≥ J_t W` and the deep negative places `i ≤ −(J_t W − 1) − 1`. -/
theorem cqloc_score_split (v : ℕ) {W H Jt : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H) (hHJ : H ≤ Jt) :
    (cquadS q.β v : ℝ) =
      (((∑ j ∈ range (H * W), digitAt q.β v j : ℕ) : ℝ) +
        ((∑ j ∈ range (H * W - 1), ccharNegDigit q.β v j : ℕ) : ℝ)) +
      ∑ r ∈ Ioc H Jt, (((clocWord q.β v (r * W) W).sum : ℝ) +
        ((cqlocMirWord q.β v r W).sum : ℝ)) +
      (csmp4Term q.β v (Jt * W) : ℝ) + (cqlocNegTerm q.β v (Jt * W - 1) : ℝ) := by
  have hβ := q.one_lt
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hS : cquadS q.β (v : ℤ) = (posDigitSum q.β (v : ℝ) : ℤ) +
      ((∑ᶠ i : ℕ, ccharNegDigit q.β (v : ℝ) i : ℕ) : ℤ) := by
    unfold cquadS
    simp only [Int.natCast_nonneg v, ↓reduceIte]
    push_cast
    rfl
  have hHW : H * W ≤ Jt * W := Nat.mul_le_mul_right W hHJ
  have h1 := csmp4_posDigitSum_split hβ (v : ℝ) hHW
  have h2 := q.cqloc_negSum_split v (Jt * W - 1)
  have h3 := csmp4_upper_blocks (β := q.β) (v : ℝ) W hHJ
  have h4 := cqloc_mirWords_sum hβ hv hW hH hHJ
  have hsp : ∑ j ∈ range (Jt * W - 1), ccharNegDigit q.β v j =
      ∑ j ∈ range (H * W - 1), ccharNegDigit q.β v j +
        ∑ j ∈ Ico (H * W - 1) (Jt * W - 1), ccharNegDigit q.β v j :=
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have hcast : ((cquadS q.β (v : ℤ) : ℤ) : ℝ) = (posDigitSum q.β (v : ℝ) : ℝ) +
      ((∑ᶠ i : ℕ, ccharNegDigit q.β (v : ℝ) i : ℕ) : ℝ) := by
    rw [hS]; push_cast; ring
  rw [hcast, h1, h2, hsp, Finset.sum_add_distrib, h3]
  rw [show ∑ r ∈ Ioc H Jt, ((cqlocMirWord q.β (v : ℝ) r W).sum : ℝ) =
      ((∑ r ∈ Ioc H Jt, (cqlocMirWord q.β (v : ℝ) r W).sum : ℕ) : ℝ) by push_cast; rfl, h4]
  push_cast
  ring

end CQuadData

end GelfondSarnak.PisotNumeration
