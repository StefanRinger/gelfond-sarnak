import GelfondSarnak.LocalLaws.MixedLargeQSIIAsm

/-!
# Case Q, Type II: the averaged grid-bad error at the scale `Y`

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, Type II, as in the
proof of `c:ostrowski-sampling`, Type II: the sum over the pairs of the grid-bad errors
`2 G(m₁, m₂)/Y` is `≪ M² Y^{-ζ ε}` (`mixedQII_gb_count` and `mixedQII_gb_err` with the size
conditions `mixedQII_hup`, `mixedQII_hlow` at `η = b ζ`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

set_option maxHeartbeats 1600000 in
/-- Paper: `c:ostrowski-sampling`, Type II, for case Q: the grid-bad errors of all pairs. -/
theorem mixedQII_gbY {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (cs : MixedShapeConsts)
    {η κ L₀ : ℝ} (hGB : MixedQGB P.natDegree η κ L₀) {x₀ : ℝ}
    (hR0 : ∀ x : ℝ, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    {b ζ ε Cdiv : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hη : η = b * ζ)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ (b * (ζ * ε)))
    (h8 : 8 * (ζ * ε) ≤ min κ 1) {Lstar : ℝ} (hL0 : 0 ≤ Lstar) {N : ℝ} (M Yn : ℕ)
    (hM : 1 ≤ M) (hY : 1 ≤ Yn) (hNY : N = (Yn : ℝ) ^ ζ) (hsc : MixedQScaleOK q ε N)
    (hQ2 : (2 : ℝ) < mixedQRadix q ε N) (Jz : ℕ)
    (hJz : (mixedQRadix q ε N : ℝ) ^ Jz ≤
      (2 * (M : ℝ) * Yn) ^ P.natDegree * (Yn : ℝ) ^ (-(1 / 100 : ℝ)))
    (hL₀ : L₀ ≤ Yn) (hx₀ : x₀ ≤ Yn) (h96 : 96 * (Yn : ℝ) ^ (3 * ζ) ≤ (Yn : ℝ) ^ (1 / 100 : ℝ))
    (hΛ : (M : ℝ) * Yn ≤ 2 * (2 * (Yn : ℝ)) ^ (1 / b)) (hlc : (P.leadingCoeff : ℝ) ≤ N)
    (hBp : (csmp4Bp P : ℝ) ≤ N) (hN100 : 100 ≤ N) :
    (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      2 * (mixedQIIGc hP1 hq cs Lstar ε N Jz Yn m₁ m₂ : ℝ) / Yn) ≤
      384 * ((q : ℝ) ^ 4 + 2) * (2 * Lstar / ε + 1) * costsCA 1 * Cdiv * (M : ℝ) ^ 2 *
        (Yn : ℝ) ^ (-(ζ * ε)) := by
  have hY1 : (1 : ℝ) ≤ Yn := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < Yn := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hQ1 : (1 : ℝ) < mixedQRadix q ε N := hsc.Q_gt
  have hQ0 : (0 : ℝ) < mixedQRadix q ε N := by linarith
  have hQle : (mixedQRadix q ε N : ℝ) ≤ N ^ ε := mixedQ_radix_le hq hε hN1.le
  have hQge : N ^ ε / q ≤ (mixedQRadix q ε N : ℝ) := mixedQ_radix_ge hq hε hN1.le
  have hNε : N ^ ε = (Yn : ℝ) ^ (ζ * ε) := by rw [hNY, ← Real.rpow_mul hY0.le]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hs1 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hP1
  have hCdiv0 : 0 ≤ Cdiv := by
    have h := hCdiv 1 le_rfl
    simp at h
    linarith
  -- `Q^k ≤ N` for `k ≤ 5`
  have hQk : ∀ k : ℕ, k ≤ 5 → (mixedQRadix q ε N : ℝ) ^ k ≤ N := by
    intro k hk
    calc (mixedQRadix q ε N : ℝ) ^ k ≤ (N ^ ε) ^ k := pow_le_pow_left₀ hQ0.le hQle k
      _ = N ^ (ε * k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by
          have : (k : ℝ) ≤ 5 := by exact_mod_cast hk
          nlinarith)
      _ = N := Real.rpow_one N
  -- the radix of the grid
  have hR5 : (mixedQRadix q ε N : ℝ) ^ 5 ≤ (⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have hR2 : (⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ : ℝ) ≤ 2 * (mixedQRadix q ε N : ℝ) ^ 5 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ 5 by positivity)
    have : (1 : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ 5 := one_le_pow₀ hQ1.le
    linarith
  -- `H_z ≥ 4`
  have hH4 : 4 ≤ mixedQHz q P.natDegree ε N := by
    have h1 : ((P.natDegree : ℝ) + 3) * Real.logb (mixedQRadix q ε N : ℝ) N ≤
        mixedQHz q P.natDegree ε N := Nat.le_ceil _
    have h2 : (100 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h3 := hsc.logb_ge
    have h4 : (4 : ℝ) ≤ mixedQHz q P.natDegree ε N := by nlinarith
    exact_mod_cast h4
  -- `(3MY)^η ≤ 12 N`
  set L3 : ℝ := ((3 * M * Yn : ℕ) : ℝ) with hL3d
  have hL3e : L3 = 3 * ((M : ℝ) * Yn) := by rw [hL3d]; push_cast; ring
  have hL30 : 0 < L3 := by rw [hL3e]; positivity
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη]; nlinarith
  have hL3η : L3 ^ η ≤ 12 * N := by
    rw [hL3e, Real.mul_rpow (by norm_num) (by positivity)]
    have h1 : (3 : ℝ) ^ η ≤ 3 := by
      calc (3 : ℝ) ^ η ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
        _ = 3 := Real.rpow_one 3
    have h2 := costs_scale_pow hY1 (by positivity) hΛ hb0 hη0 hη1
      (by rw [hη, mul_div_cancel_left₀ _ hb0.ne']; exact hζ1)
    rw [hη, mul_div_cancel_left₀ _ hb0.ne', ← hNY, ← hη] at h2
    calc (3 : ℝ) ^ η * ((M : ℝ) * Yn) ^ η ≤ 3 * (4 * N) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 12 * N := by ring
  have hL3η0 : 0 < L3 ^ η := Real.rpow_pos_of_pos hL30 η
  -- the upper condition
  have hNS : 6 * N ^ 3 ≤ N ^ ((P.natDegree : ℝ) + 3) := by
    have h1 : N ^ (4 : ℝ) ≤ N ^ ((P.natDegree : ℝ) + 3) :=
      Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
    have h2 : N ^ (4 : ℝ) = N ^ 3 * N := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.rpow_add hN0, Real.rpow_natCast,
        Real.rpow_one]
    have h3 : 6 * N ^ 3 ≤ N ^ 3 * N := by nlinarith [pow_pos hN0 3]
    calc 6 * N ^ 3 ≤ N ^ 3 * N := h3
      _ = N ^ (4 : ℝ) := h2.symm
      _ ≤ N ^ ((P.natDegree : ℝ) + 3) := h1
  have hQH : N ^ ((P.natDegree : ℝ) + 3) ≤
      (mixedQRadix q ε N : ℝ) ^ mixedQHz q P.natDegree ε N :=
    mixedQ_pow_exp_ge hε (by positivity) hsc
  have hup0 := mixedQII_hup hQ0 hN0 hR2 (hQk 4 (by norm_num)) hlc
    (by exact_mod_cast hlead.le) hL30 hL3η hNS hQH
  have hup : (⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ : ℝ) * (P.leadingCoeff : ℝ) ≤
      4 * (mixedQRadix q ε N : ℝ) ^ (mixedQHz q P.natDegree ε N + 1) * L3 ^ (-η) := by
    rw [pow_succ]; exact hup0
  -- the lower condition
  have hYcYi : (Yn : ℝ) ^ (1 / 100 : ℝ) * (Yn : ℝ) ^ (-(1 / 100 : ℝ)) = 1 := by
    rw [← Real.rpow_add hY0]; norm_num
  have hN3 : 96 * N ^ 3 ≤ (Yn : ℝ) ^ (1 / 100 : ℝ) := by
    have : N ^ 3 = (Yn : ℝ) ^ (3 * ζ) := by
      rw [hNY, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num; ring_nf
    rw [this]; exact h96
  have hAB : (2 * (M : ℝ) * Yn) ^ P.natDegree ≤ L3 ^ P.natDegree := by
    rw [hL3e]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hlow0 := mixedQII_hlow hN0 hJz (hR2.trans (by linarith [hQk 5 le_rfl])) (by positivity)
    hBp (Nat.cast_nonneg _) hAB (by positivity) (by positivity) hYcYi hL3η0 hL3η hN3
  have hlow : 4 * (mixedQRadix q ε N : ℝ) ^ Jz * ⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ *
      (csmp4Bp P : ℝ) ≤ L3 ^ ((P.natDegree : ℝ) - η) := by
    rw [Real.rpow_sub hL30, Real.rpow_natCast]; exact hlow0
  -- the count
  have hL₀' : L₀ ≤ L3 := by rw [hL3e]; nlinarith
  have hcount := mixedQII_gb_count hP hP1 hlead hq cs hGB hR0 (by positivity) hCdiv Lstar ε N Jz
    hQ2 hH4 M Yn hM hY hL₀' hx₀ hup hlow
  have e4 : ((4 * M * Yn : ℕ) : ℝ) = 4 * ((M : ℝ) * Yn) := by push_cast; ring
  rw [← hL3d, hL3e, e4] at hcount
  -- the arithmetic
  have hYc : (Yn : ℝ) ^ (ζ * ε) ≤ q * (mixedQRadix q ε N : ℝ) := by
    rw [← hNε]; rw [div_le_iff₀ hq0] at hQge; linarith
  have hYc2 : (mixedQRadix q ε N : ℝ) ≤ (Yn : ℝ) ^ (ζ * ε) := by rw [← hNε]; exact hQle
  have hc1 : ζ * ε ≤ 1 := by nlinarith
  have herr := mixedQII_gb_err (Λ := (M : ℝ) * Yn) (M := (M : ℝ)) (κ := κ) (κ' := min κ 1)
    (Q := (mixedQRadix q ε N : ℝ)) (qq := (q : ℝ)) hY1 (by nlinarith) hΛ rfl hb0 hb1
    (by positivity) hc1 hQ1.le hYc hYc2 hR5 hR2 (min_le_left _ _) (min_le_right _ _) h8
    (Nat.cast_nonneg _) (by unfold costsCA; positivity) hCdiv0 le_rfl hcount
  -- `n_Z`
  have hnZ : ((1 * mixedQnZ q P.natDegree Lstar ε N : ℕ) : ℝ) ≤ 2 * Lstar / ε + 1 := by
    rw [one_mul]; exact mixedQ_nZ_le hε hL0 hsc
  have hsum : (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      2 * (mixedQIIGc hP1 hq cs Lstar ε N Jz Yn m₁ m₂ : ℝ) / Yn) =
      2 * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
        (mixedQIIGc hP1 hq cs Lstar ε N Jz Yn m₁ m₂ : ℝ)) / Yn := by
    simp only [Finset.mul_sum, Finset.sum_div]
  rw [hsum]
  unfold mixedQIIGc
  refine herr.trans ?_
  have hK0 : 0 ≤ 384 * ((q : ℝ) ^ 4 + 2) := by positivity
  have hK1 : 0 ≤ costsCA 1 * Cdiv * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(ζ * ε)) := by
    have : 0 ≤ costsCA 1 := by unfold costsCA; positivity
    positivity
  calc 384 * ((q : ℝ) ^ 4 + 2) * ((1 * mixedQnZ q P.natDegree Lstar ε N : ℕ) : ℝ) * costsCA 1 *
        Cdiv * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(ζ * ε)) =
      384 * ((q : ℝ) ^ 4 + 2) * ((1 * mixedQnZ q P.natDegree Lstar ε N : ℕ) : ℝ) *
        (costsCA 1 * Cdiv * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(ζ * ε))) := by ring
    _ ≤ 384 * ((q : ℝ) ^ 4 + 2) * (2 * Lstar / ε + 1) *
        (costsCA 1 * Cdiv * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(ζ * ε))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnZ hK0) hK1
    _ = _ := by ring

end GelfondSarnak.LocalLaws
