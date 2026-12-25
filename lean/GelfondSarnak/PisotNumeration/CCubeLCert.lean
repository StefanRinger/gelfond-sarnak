import GelfondSarnak.PisotNumeration.CCubeLRead
import GelfondSarnak.PisotNumeration.CCarryIdeal

/-!
# Reference windows from the carry certificates (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "In a marker chart … put an entire
closed cylinder for `[H₀, L)` inside a horizontal interval … the first `g₀` places below `H₀`
are zero. … For `0 < t < M`, the point `x_* + p(t)` has the same upper context and then the greedy
digits of `t`. … The certificates for its color provide strict interior lower and upper guards for
both the original and changed words."

A certificate `t = val(l) β^{a+g₀}`, `t + Δ = val(l') β^{a+g₀}`, `t < y < t + β^a`
(`CCarryCert`) gives the guarded window `0^{g₀} 0^{pad} l 0^{g₀}` padded to the height `H`
(`ccubeLWin`). Behind a legal context `w` and at the scale `K' = |w| + g₀ + H`, the remainder
interval of `w ++ win` is exactly `ctx + β^{−K'}(t, t + β^a)`, `ctx = val(w)/β^{|w|}`
(`ccubeL_win_lo`, `ccubeL_win_hi`), and the window change `win(l) ↦ win(l')` has the shift
`Δ/β^{J₀+K'}` at the position `J₀ + |w|` (`ccubeL_win_delta`) and the colour `Σl' − Σl`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ}

/-- The window of a certificate word `l` (lower cut `a`), padded to the height `H`:
`0^{g₀} 0^{pad} l 0^{g₀}`, `pad = H − (a + g₀ + |l|)`. -/
def ccubeLWin (β : ℝ) (H : ℕ) (a : ℤ) (l : List ℕ) : List ℕ :=
  List.replicate (g0 β) 0 ++ (List.replicate ((H : ℤ) - (a + g0 β + l.length)).toNat 0 ++ l) ++
    List.replicate (g0 β) 0

theorem ccubeL_win_len {H : ℕ} {a : ℤ} {l : List ℕ} (h : a + g0 β + l.length ≤ H) :
    ((ccubeLWin β H a l).length : ℤ) = H - a + g0 β := by
  unfold ccubeLWin
  simp only [List.length_append, List.length_replicate]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem ccubeL_win_val (l : List ℕ) (H : ℕ) (a : ℤ) :
    hornerR β (ccubeLWin β H a l) = hornerR β l * β ^ g0 β := by
  unfold ccubeLWin
  rw [ccarry_hornerR_append_zeros, ccarry_hornerR_zeros_append, ccarry_hornerR_zeros_append]

theorem ccubeL_win_sum (l : List ℕ) (H : ℕ) (a : ℤ) : (ccubeLWin β H a l).sum = l.sum := by
  unfold ccubeLWin
  simp

theorem ccubeL_win_guarded (hβ : 1 < β) {l : List ℕ} (hl : Legal β l) (H : ℕ) (a : ℤ) :
    CCubeGuarded β (ccubeLWin β H a l) :=
  ⟨_, ccarry_legal_zeros_append hβ _ hl, rfl⟩

/-- `CCubeHas` of a concatenation gives `CCubeHas` of the second part. -/
theorem ccubeL_has_right {p : ℕ} {w P x : List ℕ} (h : CCubeHas p (w ++ P) x) :
    CCubeHas (p + w.length) P x := by
  unfold CCubeHas at h ⊢
  rw [List.length_append] at h
  have h2 := congrArg (List.drop w.length) h
  rw [List.drop_take, Nat.add_sub_cancel_left, List.drop_drop, List.drop_left] at h2
  exact h2

/-- zpow bookkeeping: `β^m = β^{(m:ℤ)}`. -/
theorem ccubeL_pow_eq_zpow (m : ℕ) : β ^ m = β ^ (m : ℤ) := (zpow_natCast β m).symm

/-- The lower end of the remainder interval of `w ++ win`. -/
theorem ccubeL_win_lo (hβ : 1 < β) {H : ℕ} {a : ℤ} {l : List ℕ}
    (hH : a + g0 β + l.length ≤ H) (w : List ℕ) :
    hornerR β (w ++ ccubeLWin β H a l) / β ^ (w ++ ccubeLWin β H a l).length =
      hornerR β w / β ^ w.length +
        (hornerR β l * β ^ (a + g0 β)) / β ^ (w.length + g0 β + H) := by
  have hβ0 : β ≠ 0 := by positivity
  rw [hornerR_append', ccubeL_win_val, List.length_append]
  set P := ccubeLWin β H a l
  have hlen := ccubeL_win_len (β := β) hH
  rw [ccubeL_pow_eq_zpow, ccubeL_pow_eq_zpow, ccubeL_pow_eq_zpow, ccubeL_pow_eq_zpow,
    ccubeL_pow_eq_zpow]
  push_cast
  rw [hlen]
  have e1 : (β ^ ((w.length : ℤ) + (H - a + g0 β)) : ℝ) =
      β ^ (w.length : ℤ) * β ^ (H - a + g0 β : ℤ) := zpow_add₀ hβ0 _ _
  have e2 : (β ^ ((w.length : ℤ) + g0 β + H) : ℝ) = β ^ (H - a + g0 β : ℤ) * β ^ (w.length : ℤ) *
      β ^ (a : ℤ) := by
    rw [← zpow_add₀ hβ0, ← zpow_add₀ hβ0]; congr 1; ring
  have e3 : (β ^ (a + g0 β : ℤ) : ℝ) = β ^ (a : ℤ) * β ^ (g0 β : ℤ) := zpow_add₀ hβ0 _ _
  rw [e1, e2, e3]
  have h1 : (β ^ (w.length : ℤ) : ℝ) ≠ 0 := zpow_ne_zero _ hβ0
  have h2 : (β ^ (H - a + g0 β : ℤ) : ℝ) ≠ 0 := zpow_ne_zero _ hβ0
  have h3 : (β ^ (a : ℤ) : ℝ) ≠ 0 := zpow_ne_zero _ hβ0
  field_simp

/-- The upper end of the remainder interval of `w ++ win`. -/
theorem ccubeL_win_hi (hβ : 1 < β) {H : ℕ} {a : ℤ} {l : List ℕ}
    (hH : a + g0 β + l.length ≤ H) (w : List ℕ) :
    (hornerR β (w ++ ccubeLWin β H a l) + 1) / β ^ (w ++ ccubeLWin β H a l).length =
      hornerR β w / β ^ w.length +
        (hornerR β l * β ^ (a + g0 β) + β ^ a) / β ^ (w.length + g0 β + H) := by
  have hβ0 : β ≠ 0 := by positivity
  rw [add_div, ccubeL_win_lo hβ hH, add_div (hornerR β l * _) (β ^ a), add_assoc]
  congr 2
  rw [List.length_append, ccubeL_pow_eq_zpow, ccubeL_pow_eq_zpow]
  push_cast
  rw [ccubeL_win_len hH]
  rw [div_eq_div_iff (zpow_ne_zero _ hβ0) (zpow_ne_zero _ hβ0), one_mul, ← zpow_add₀ hβ0]
  congr 1; ring

/-- The shift of the window change `win(l) ↦ win(l')` at the position `J₀ + |w|`. -/
theorem ccubeL_win_delta (hβ : 1 < β) {H J₀ : ℕ} {a : ℤ} {l l' : List ℕ} {t Δ : ℝ}
    (hH : a + g0 β + l.length ≤ H) (hH' : a + g0 β + l'.length ≤ H)
    (ht : t = hornerR β l * β ^ (a + (g0 β : ℤ)))
    (htΔ : t + Δ = hornerR β l' * β ^ (a + (g0 β : ℤ))) (w : List ℕ) :
    (ccubeLWin β H a l').length = (ccubeLWin β H a l).length ∧
      ccubeKDelta β (J₀ + w.length, ccubeLWin β H a l, ccubeLWin β H a l') =
        Δ / β ^ (J₀ + (w.length + g0 β + H)) := by
  have hβ0 : β ≠ 0 := by positivity
  have hl1 := ccubeL_win_len (β := β) hH
  have hl2 := ccubeL_win_len (β := β) hH'
  have hlen : (ccubeLWin β H a l').length = (ccubeLWin β H a l).length := by omega
  refine ⟨hlen, ?_⟩
  unfold ccubeKDelta
  simp only
  rw [ccubeL_win_val, ccubeL_win_val]
  have hΔ : Δ = (hornerR β l' - hornerR β l) * β ^ (a + (g0 β : ℤ)) := by rw [sub_mul]; linarith
  rw [hΔ, ccubeL_pow_eq_zpow, ccubeL_pow_eq_zpow, ccubeL_pow_eq_zpow]
  push_cast
  rw [hl1]
  rw [div_eq_div_iff (zpow_ne_zero _ hβ0) (zpow_ne_zero _ hβ0)]
  rw [show ((hornerR β l' * β ^ (g0 β : ℤ) - hornerR β l * β ^ (g0 β : ℤ)) : ℝ) =
    (hornerR β l' - hornerR β l) * β ^ (g0 β : ℤ) by ring]
  rw [mul_assoc, mul_assoc, ← zpow_add₀ hβ0, ← zpow_add₀ hβ0]
  congr 2; ring

/-- The colour of the window change. -/
theorem ccubeL_win_colour (hP : IsPisot β) {H : ℕ} {a : ℤ} {l l' : List ℕ} {t Δ y : ℝ}
    (hl : Legal β l) (hl' : Legal β l') (ht : t = hornerR β l * β ^ (a + (g0 β : ℤ)))
    (htΔ : t + Δ = hornerR β l' * β ^ (a + (g0 β : ℤ))) (hy : t < y) (hy' : y < t + β ^ a) :
    (((ccubeLWin β H a l').sum : ℕ) : ℤ) - ((ccubeLWin β H a l).sum : ℕ) = ccarryR β Δ y := by
  rw [ccubeL_win_sum, ccubeL_win_sum]
  rw [ccarryR_of_cert hP ⟨t, a, l, l', hl, hl', ht, htΔ, hy, hy', rfl⟩,
    ccarry_cert_colour hP.2.1 hl hl' ht htΔ]

end GelfondSarnak.PisotNumeration
