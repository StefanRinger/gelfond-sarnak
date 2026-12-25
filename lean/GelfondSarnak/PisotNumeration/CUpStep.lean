import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.Parameters.NonrootStep
import GelfondSarnak.Parameters.WeylBudgets

/-!
# The conditional return at a nonroot node

Paper: c:upper-tree, "The conditional return", at an internal nonroot node `u` of order
`k` (`2 ≤ k < s`), producing for a child `v` a multiplier `l_v ∈ [1, N^{ν_u}]` with

* c:adaptive-return: `‖c_j l_v^k‖ ≤ N^{-γ_u}` for every listed real coefficient `c_j`
  (vector coordinates `q_b(c_j l^k)` are just more listed coefficients, see
  `cup_nonroot_step_vector`), where `γ_u = κ ν_u / (1000 (R_{b_u,k} + 1))`
  (`Parameters.nodeGamma`, with `R_{b,k} = Recurrence.returnExponent b k`), and
* c:inherited-leading at `v`: for `D_v = D_u l_v`, `‖a' α_* C_g D_v^s‖ ≥ N^{-ν_v/2}` for all
  `0 < |a'| ≤ N^{ν_v/(100 d)}`, `a' ∈ ℤ^{d_*}`,

from c:inherited-leading at `u` (scale `ν_u`). The multiplier is chosen by the data `c_j`,
`α_* C_g`, `D_u` only (no future variable is used). The proof weights `l ∈ [J]`,
`J = ⌊N^{ν_u}⌋`, by the return tents of radius `N^{-γ_u}` (mean `≥ N^{-κν_u/400}`), tests the
target characters `r a' α_* C_g D_u^s l^s` for `1 ≤ |r| < N^{κ ν_u/100}` by Weyl differences
through `N^{λ ν_u}` (the off-root tent phase has degree `k < s` and disappears), and pays the
Fejér failure proportion. The exponents are those of the paper: any `λ` with
`λ s ≤ 1/(1000 d)` (the paper takes `λ = υ/(100 d s)`, `υ ≤ 1/10`), `κ = λ/2^s`, and any child
scale `ν_v ≤ κ ν_u / 10^6` (the paper takes `ν_v = γ_u/(1000 s²)`).

The integer-base template is `Parameters.exists_nonroot_step`; the new point is the family of
targets indexed by integral rows `a' ∈ ℤ^{d_*}` of growing size, in place of a fixed number of
scalar groups.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Drawing GelfondSarnak.Parameters Filter
open scoped BigOperators
open Classical

/-- Decoding the finite box `[-M, M]^{d_*}` of integral rows. -/
def cupDecode {dstar M : ℕ} (a : Fin dstar → Fin (2 * M + 1)) : Fin dstar → ℤ :=
  fun m => ((a m).val : ℤ) - M

theorem cupDecode_surj {dstar M : ℕ} (a : Fin dstar → ℤ) (ha : ∀ m, |a m| ≤ (M : ℤ)) :
    ∃ b : Fin dstar → Fin (2 * M + 1), cupDecode b = a := by
  refine ⟨fun m => ⟨(a m + M).toNat, ?_⟩, ?_⟩
  · have := abs_le.mp (ha m); omega
  · funext m
    have := abs_le.mp (ha m)
    simp only [cupDecode]
    omega

/-- The box of nonzero integral rows has at most `3^d N^{τ/100}` elements. -/
theorem cup_card_rows_le {d dstar : ℕ} (hdstar : dstar ≤ d) {N τ : ℝ} (hN : 1 ≤ N)
    (hτ : 0 ≤ τ) (hd : 1 ≤ d) :
    (Fintype.card {b : Fin dstar → Fin (2 * ⌊N ^ (τ / (100 * d))⌋₊ + 1) //
        cupDecode b ≠ 0} : ℝ) ≤ (3 : ℝ) ^ d * N ^ (τ / 100) := by
  set X : ℝ := N ^ (τ / (100 * d)) with hX
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hX1 : 1 ≤ X := Real.one_le_rpow hN (by positivity)
  have hcard : (Fintype.card {b : Fin dstar → Fin (2 * ⌊X⌋₊ + 1) // cupDecode b ≠ 0} : ℝ) ≤
      ((2 * ⌊X⌋₊ + 1 : ℕ) : ℝ) ^ dstar := by
    have h1 := Fintype.card_subtype_le (fun b : Fin dstar → Fin (2 * ⌊X⌋₊ + 1) => cupDecode b ≠ 0)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hbase : ((2 * ⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * X := by
    push_cast
    have := Nat.floor_le (show 0 ≤ X by linarith)
    linarith
  calc _ ≤ ((2 * ⌊X⌋₊ + 1 : ℕ) : ℝ) ^ dstar := hcard
    _ ≤ (3 * X) ^ dstar := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (3 * X) ^ d := pow_le_pow_right₀ (by linarith) hdstar
    _ = (3 : ℝ) ^ d * N ^ (τ / 100) := by
        rw [mul_pow, hX, Parameters.rpow_nat_power (by linarith)]
        congr 2
        field_simp

/-- Paper: c:adaptive-return and c:inherited-leading at a nonroot node of order `k`. -/
theorem cup_nonroot_step {d dstar s k : ℕ} (hs : 2 ≤ s) (hk2 : 2 ≤ k) (hks : k < s)
    (hd : 1 ≤ d) (hdstar : dstar ≤ d) {lam ν τ : ℝ} (hlam : 0 < lam)
    (hlams : lam * s ≤ 1 / (1000 * d)) (hν : 0 < ν) (hτ : 0 < τ)
    (hτsmall : τ ≤ lam / 2 ^ s * ν / 1000000) (M : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (coefficients : Fin M → ℝ) (αC : Fin dstar → ℝ) (Du : ℤ),
      CUpInheritedLeading d s N ν αC Du →
        ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ^ ν ∧
          (∀ j, circleNorm (coefficients j * (l : ℝ) ^ k) ≤
            N ^ (-nodeGamma (lam / 2 ^ s) ν M k)) ∧
          CUpInheritedLeading d s N τ αC (Du * l) := by
  set κ : ℝ := lam / 2 ^ s with hκdef
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hκ : 0 < κ := by positivity
  have hpow2 : (4 : ℝ) ≤ 2 ^ s := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hκlam : κ ≤ lam / 4 := div_le_div_of_nonneg_left hlam.le (by norm_num) hpow2
  have hlam1 : lam ≤ 1 / 2000 := by
    have h1 : lam * 2 ≤ lam * s := mul_le_mul_of_nonneg_left hsR hlam.le
    have h2 : 1 / (1000 * (d : ℝ)) ≤ 1 / 1000 := by
      apply one_div_le_one_div_of_le (by norm_num); nlinarith
    linarith
  have hκone : κ ≤ 1 := by linarith
  have hκpow : κ * ((2 ^ (s - 1) : ℕ) : ℝ) = lam / 2 := by
    have : (2 : ℝ) ^ s = 2 ^ (s - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [hκdef]; push_cast; rw [this]; field_simp
  have ha : 0 < κ * ν := mul_pos hκ hν
  have hgamma := nodeGamma_pos hκ hν M k
  have hcut : 0 < κ * ν / 100 := by positivity
  have hdiff : 0 < ν * lam := mul_pos hν hlam
  have hτ10 : τ / 10 ≤ (κ * ν / 100) / 10000 := by
    have : τ ≤ κ * ν / 1000000 := by rw [hκdef]; simpa [mul_div_assoc] using hτsmall
    linarith
  -- the frequency margin
  have hmargin : ν * lam * (s - 1 : ℕ) + κ * ν / 100 + τ / (100 * d) < ν / (100 * d) := by
    have hs1 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
    have h1 : ν * lam * (s - 1 : ℕ) ≤ ν / (1000 * d) := by
      calc ν * lam * (s - 1 : ℕ) ≤ ν * (lam * s) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hs1 hlam.le) hν.le
        _ ≤ ν * (1 / (1000 * d)) := mul_le_mul_of_nonneg_left hlams hν.le
        _ = ν / (1000 * d) := by ring
    have h2 : κ * ν / 100 ≤ ν / (400000 * d) := by
      have hlamd : lam ≤ 1 / (2000 * d) := by
        have h1 : lam * 2 ≤ lam * s := mul_le_mul_of_nonneg_left hsR hlam.le
        have h2 : lam * 2 ≤ 1 / (1000 * d) := h1.trans hlams
        calc lam = lam * 2 / 2 := by ring
          _ ≤ (1 / (1000 * d)) / 2 := by gcongr
          _ = 1 / (2000 * d) := by field_simp; ring
      have : κ ≤ 1 / (8000 * d) := by
        calc κ ≤ lam / 4 := hκlam
          _ ≤ (1 / (2000 * d)) / 4 := by gcongr
          _ = 1 / (8000 * d) := by field_simp; ring
      calc κ * ν / 100 ≤ (1 / (8000 * d)) * ν / 100 := by gcongr
        _ ≤ ν / (400000 * d) := by
          rw [show (1 / (8000 * (d : ℝ))) * ν / 100 = ν / (800000 * d) by field_simp; ring]
          gcongr <;> norm_num
    have h3 : τ / (100 * d) ≤ ν / (400000 * d) := by
      have : τ ≤ ν / 4000 := by
        have : τ ≤ κ * ν / 1000000 := by rw [hκdef]; simpa [mul_div_assoc] using hτsmall
        nlinarith
      calc τ / (100 * d) ≤ (ν / 4000) / (100 * d) := by gcongr
        _ = ν / (400000 * d) := by field_simp; ring
    have h4 : ν / (1000 * d) + ν / (400000 * d) + ν / (400000 * d) < ν / (100 * d) := by
      have hdpos : (0 : ℝ) < d := by linarith
      rw [show ν / (1000 * d) + ν / (400000 * d) + ν / (400000 * d) = ν / d * (1 / 1000 + 2 / 400000)
        by field_simp; ring, show ν / (100 * (d : ℝ)) = ν / d * (1 / 100) by field_simp]
      apply mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    linarith
  have hfreq := eventually_differenceFrequency_bound s hmargin
  have hweyl := eventually_weylBudget_le s (eta := lam / 2) hν hlam (by linarith) (by linarith)
    (by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_floor_rpow_bounds hν,
    eventually_floor_rpow_bounds hcut, eventually_floor_rpow_bounds hdiff, hweyl,
    eventually_node_stepWeight_mass hκ hκone hν k hk2 M,
    eventually_rpow_neg_le hgamma (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_rpow_neg_le (show 0 < τ / 2 by positivity) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_selection_failure_budget hcut (show 0 < τ / 10 by positivity) hτ10 (3 ^ d),
    hfreq]
    with N hN hL hK hB hbudget hmass hradiusHalf hdeltaHalf hfailure hfreqN
  intro coefficients αC Du hparent
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let L : ℕ := ⌊N ^ ν⌋₊
  let Mx : ℕ := ⌊N ^ (τ / (100 * d))⌋₊
  let K : ℕ := ⌊N ^ (κ * ν / 100)⌋₊
  let ι := {b : Fin dstar → Fin (2 * Mx + 1) // cupDecode b ≠ 0}
  let targets (i : ι) (p : Fin L) : ℝ :=
    (cupRow (cupDecode i.val) αC * (Du : ℝ) ^ s) * positiveSample p ^ s
  let radius : ℝ := N ^ (-nodeGamma κ ν M k)
  let meanBound : ℝ := N ^ (-(κ * ν / 400))
  let modeBound : ℝ := N ^ (-(κ * ν))
  have hradius : 0 < radius := Real.rpow_pos_of_pos hNpos _
  have hmeanBound : 0 < meanBound := Real.rpow_pos_of_pos hNpos _
  have hmodeBound : 0 ≤ modeBound := Real.rpow_nonneg hNpos.le _
  have hbudget' : weylBudget s ⌊N ^ (ν * lam)⌋₊ ⌊N ^ ν⌋₊ (N ^ (-ν / 2)) ≤
      modeBound ^ (2 ^ (s - 1)) := by
    refine hbudget.trans (le_of_eq ?_)
    rw [Parameters.rpow_nat_power hNpos.le]
    congr 1
    linear_combination ν * hκpow
  have hfourier (i : ι) (n : ℤ) (hn : n ≠ 0) (hnK : |n| < (K : ℤ)) :
      ‖sampleMean (fun p : Fin L => (stepWeight radius k coefficients p : ℂ) *
        e ((n : ℝ) * targets i p))‖ ≤ modeBound := by
    have hnreal : |(n : ℝ)| ≤ N ^ (κ * ν / 100) := by
      have hh : |(n : ℝ)| < (K : ℝ) := by exact_mod_cast hnK
      exact hh.le.trans hK.2.2
    have hsep (h : Fin (s - 1) → ℕ) (hh : ∀ j, 1 ≤ h j ∧ h j ≤ ⌊N ^ (ν * lam)⌋₊) :
        N ^ (-ν / 2) ≤ circleNorm ((s.factorial : ℝ) *
          ((n : ℝ) * (cupRow (cupDecode i.val) αC * (Du : ℝ) ^ s)) * ∏ j, (h j : ℝ)) := by
      let a : Fin dstar → ℤ := fun m => (differenceFactor s h : ℤ) * n * cupDecode i.val m
      have ha : a ≠ 0 := by
        intro h0
        apply i.property
        funext m
        have := congrFun h0 m
        simp only [a, Pi.zero_apply] at this
        have hf : (differenceFactor s h : ℤ) * n ≠ 0 := mul_ne_zero
          (by exact_mod_cast (differenceFactor_pos s h (fun j => (hh j).1)).ne') hn
        simpa [mul_assoc, hf] using (mul_eq_zero.mp this).resolve_left hf
      have habound : ∀ m, |(a m : ℝ)| ≤ N ^ (ν / (100 * d)) := by
        intro m
        apply hfreqN h (fun j => (hh j).2) n (cupDecode i.val m) hnreal
        have hM : |cupDecode i.val m| ≤ (Mx : ℤ) := by
          simp only [cupDecode]
          have := (i.val m).isLt
          rw [abs_le]; constructor <;> omega
        have hMx : (Mx : ℝ) ≤ N ^ (τ / (100 * d)) := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
        have : ((|cupDecode i.val m| : ℤ) : ℝ) ≤ Mx := by exact_mod_cast hM
        rw [Int.cast_abs] at this
        linarith
      have hp := hparent a ha habound
      rw [neg_div]
      convert hp using 2
      simp only [a, cupRow, differenceFactor, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
        Nat.cast_prod, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      push_cast
      ring
    have hh := stepWeight_nonroot_fourier hs hks hB.1 hL.1 hradius hradiusHalf coefficients
      ((n : ℝ) * (cupRow (cupDecode i.val) αC * (Du : ℝ) ^ s))
      (N ^ (-ν / 2)) modeBound (Real.rpow_pos_of_pos hNpos _) hmodeBound hbudget' hsep
    simpa only [targets, mul_assoc] using hh
  have hnorm : meanBound⁻¹ * modeBound ≤ N ^ (-4 * (κ * ν / 100)) := by
    have h := normalized_nonroot_budget hN ha.le
    simp only [meanBound, modeBound]
    convert h using 2 <;> ring_nf
  have hcount : (Fintype.card ι : ℝ) ≤ (3 : ℝ) ^ d * N ^ (τ / 100) :=
    cup_card_rows_le hdstar hN hτ.le hd
  have hfail : (Fintype.card ι : ℝ) *
      (2 * N ^ (-(τ / 2)) + 2 / Real.sqrt (K : ℝ) + (K : ℝ) * (meanBound⁻¹ * modeBound)) < 1 := by
    have hdel : N ^ (-(τ / 2)) ≤ N ^ (-(τ / 10) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have hinner : 2 * N ^ (-(τ / 2)) + 2 / Real.sqrt (K : ℝ) + (K : ℝ) * (meanBound⁻¹ * modeBound) ≤
        2 * N ^ (-(τ / 10) / 4) + 2 / Real.sqrt (K : ℝ) +
          (K : ℝ) * N ^ (-4 * (κ * ν / 100)) := by
      have := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg K)
      linarith
    have hm := mul_le_mul hcount hinner (by positivity) (by positivity)
    apply hm.trans_lt
    convert hfailure using 2
    · push_cast; congr 1; ring_nf
  obtain ⟨p, hp, htests⟩ := exists_step_from_weighted_fourier hL.1 hK.1 hradius
    (Real.rpow_nonneg hNpos.le _) hdeltaHalf hmeanBound hmodeBound coefficients targets
    (by simpa only [meanBound, neg_div] using hmass coefficients) hfourier hfail
  refine ⟨p.val + 1, (positiveSample_bounds p).1, ?_, ?_, ?_⟩
  · exact (show ((p.val + 1 : ℕ) : ℝ) ≤ (L : ℝ) by
      exact_mod_cast (positiveSample_bounds p).2).trans hL.2.2
  · intro j
    simpa only [positiveSample_eq_natCast] using (hp j).le
  · intro a ha habound
    have haM : ∀ m, |a m| ≤ (Mx : ℤ) := by
      intro m
      have h1 : |(a m : ℝ)| ≤ N ^ (τ / (100 * d)) := habound m
      have h2 : ((|a m| : ℤ) : ℝ) ≤ N ^ (τ / (100 * d)) := by rw [Int.cast_abs]; exact h1
      have : |a m| ≤ ((⌊N ^ (τ / (100 * d))⌋₊ : ℕ) : ℤ) := by
        have h3 := Nat.le_floor (show (((|a m|).toNat : ℕ) : ℝ) ≤ N ^ (τ / (100 * d)) by
          have : (((|a m|).toNat : ℕ) : ℤ) = |a m| := Int.toNat_of_nonneg (abs_nonneg _)
          rw [show (((|a m|).toNat : ℕ) : ℝ) = ((|a m| : ℤ) : ℝ) by exact_mod_cast this]
          exact h2)
        have : (((|a m|).toNat : ℕ) : ℤ) = |a m| := Int.toNat_of_nonneg (abs_nonneg _)
        omega
      exact this
    obtain ⟨b, hb⟩ := cupDecode_surj (M := Mx) a haM
    have hbne : cupDecode b ≠ 0 := by rw [hb]; exact ha
    have hh := htests ⟨b, hbne⟩
    simp only [targets, hb, positiveSample_eq_natCast] at hh
    convert hh using 2
    push_cast
    rw [show (Du : ℝ) * ((p.val : ℝ) + 1) = (Du : ℝ) + Du * p.val by ring]
    rw [show (Du : ℝ) + Du * p.val = Du * (1 + p.val) by ring, mul_pow]
    ring

end GelfondSarnak.PisotNumeration
