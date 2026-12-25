import GelfondSarnak.Supplements.PowerCylindersTools
import GelfondSarnak.PisotNumeration.CTermMarkWeyl
import GelfondSarnak.Transfer.IntervalWeights

/-!
# Paper: `b:power-phase-cylinders`, the Fourier sums

`CylinderFourier q F j`: for some `0 < η ≤ 1/40`, all frequencies `0 < |k| ≤ X^η` and all
subintervals `I ⊆ [X, 2X)`, `|∑_{n ∈ I} e(k F(n+j)/q^{L_X})| ≤ C X^{1-η}` for large `X`.

* Powers `F = λ x^c`: `b:power-phase-single` with `α = λ k / q^{L_X}`, which lies in
  `[X^{-1/5}, X^{1/5}]` since `X^{1/10}/q ≤ q^{L_X} ≤ X^{1/10}` (as in the paper).
* Polynomials of degree `s ≥ 2`: Weyl differencing (`a:weyl`), in the packaged form
  `PisotNumeration.cterm_weyl_small_two` (leading coefficient `k a_s / q^{L_X}` between
  `L^{-1/2}` and `1/(4 s!)`, saving `|k a_s/q^{L_X}|^{1/(s 2^{s-1})}`); short intervals
  (length `< X^{1/2}`) are bounded trivially.
-/

set_option autoImplicit false

noncomputable section

open Filter Set Polynomial
open scoped BigOperators

namespace GelfondSarnak.Supplements

open Targets

/-- The Fourier input for `b:power-phase-cylinders`. -/
def CylinderFourier (q : ℕ) (input : AdmissibleInput) (j : ℝ) : Prop :=
  ∃ η C X₀ : ℝ, 0 < η ∧ η ≤ 1 / 40 ∧ 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (I : Arithmetic.SummationInterval X) (k : ℤ), k ≠ 0 → |(k : ℝ)| ≤ X ^ η →
      ‖∑ n ∈ I.indices,
          e ((k : ℝ) * (input.eval ((n : ℝ) + j) / (q : ℝ) ^ cylinderLevel q X))‖ ≤
        C * X ^ (1 - η)

/-- `1 ≤ |k|` for a nonzero integer. -/
theorem pp_one_le_abs_int {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hk

/-- Paper: `b:power-phase-cylinders`, proof (powers). -/
theorem cylinderFourier_power {q : ℕ} (hq : 2 ≤ q) (scale c : ℝ) (hs : 0 < scale) (hc : 1 < c)
    (hcz : ∀ z : ℤ, c ≠ (z : ℝ)) (j : ℝ) :
    CylinderFourier q (.power scale c hs hc hcz) j := by
  obtain ⟨δ, hδ, hsingle⟩ := powerPhaseSingleStatement_holds c hc hcz
  obtain ⟨C, hC, hint⟩ := (hsingle j).1
  set η := min δ (1 / 40) with hη
  have hηpos : 0 < η := lt_min hδ (by norm_num)
  have hη40 : η ≤ 1 / 40 := min_le_right _ _
  have hηδ : η ≤ δ := min_le_left _ _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : ∀ᶠ X : ℝ in atTop, X ^ (-(1 / 5 : ℝ)) < scale * X ^ (-(1 / 10 : ℝ)) :=
    pp_eventually_rpow_lt (by norm_num) hs
  have h2 : ∀ᶠ X : ℝ in atTop, (q * scale) * X ^ (η - 1 / 10) ≤ X ^ (1 / 5 : ℝ) :=
    pp_eventually_rpow_le (q * scale) (by linarith)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 : ℝ)).and (h1.and h2))
  refine ⟨η, C, X₀, hηpos, hη40, hC, ?_⟩
  intro X hX I k hk hkX
  obtain ⟨hX2, hX1, hXq⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  set Q : ℝ := (q : ℝ) ^ cylinderLevel q X with hQ
  have hQpos : 0 < Q := cylinderLevel_pow_pos hq X
  have hQle : Q ≤ X ^ (1 / 10 : ℝ) := cylinderLevel_pow_le hq hXone
  have hQge : X ^ (1 / 10 : ℝ) ≤ q * Q := cylinderLevel_pow_ge hq hXone
  set α : ℝ := (k : ℝ) * scale / Q with hα
  have hsum : ∑ n ∈ I.indices,
      e ((k : ℝ) * ((AdmissibleInput.power scale c hs hc hcz).eval ((n : ℝ) + j) / Q)) =
      ∑ n ∈ I.indices, e (α * ((n : ℝ) + j) ^ c) := by
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    simp only [AdmissibleInput.eval, Real.rpow_eq_pow, hα]
    ring
  rw [hsum]
  have habs : |α| = |(k : ℝ)| * scale / Q := by
    rw [hα, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hQpos]
  have hk1 := pp_one_le_abs_int hk
  have hX10 : 0 < X ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hlo : X ^ (-(1 / 5 : ℝ)) ≤ |α| := by
    rw [habs]
    refine hX1.le.trans ?_
    rw [Real.rpow_neg hXpos.le, ← div_eq_mul_inv, le_div_iff₀ hQpos]
    calc scale / X ^ (1 / 10 : ℝ) * Q ≤ scale / X ^ (1 / 10 : ℝ) * X ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hQle (by positivity)
      _ = scale := by field_simp
      _ ≤ |(k : ℝ)| * scale := le_mul_of_one_le_left hs.le hk1
  have hhi : |α| ≤ X ^ (1 / 5 : ℝ) := by
    rw [habs]
    refine le_trans ?_ hXq
    rw [div_le_iff₀ hQpos, Real.rpow_sub hXpos]
    have hQ' : X ^ (1 / 10 : ℝ) / q ≤ Q := by rw [div_le_iff₀ hq0]; linarith
    calc |(k : ℝ)| * scale ≤ X ^ η * scale := mul_le_mul_of_nonneg_right hkX hs.le
      _ = q * scale * (X ^ η / X ^ (1 / 10 : ℝ)) * (X ^ (1 / 10 : ℝ) / q) := by
          field_simp
      _ ≤ q * scale * (X ^ η / X ^ (1 / 10 : ℝ)) * Q :=
          mul_le_mul_of_nonneg_left hQ' (by positivity)
  have h := hint X hX2 α hlo hhi I
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow_of_exponent_le hXone (by linarith)

/-- The polynomial `p(x + j)`. -/
theorem pp_comp_shift (p : ℝ[X]) (j : ℝ) :
    (p.comp (X + C j)).natDegree = p.natDegree ∧
      (p.comp (X + C j)).leadingCoeff = p.leadingCoeff := by
  constructor
  · rw [natDegree_comp, natDegree_X_add_C, mul_one]
  · rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; norm_num), leadingCoeff_X_add_C, one_pow,
      mul_one]

/-- Paper: `b:power-phase-cylinders`, proof (polynomials). -/
theorem cylinderFourier_polynomial {q : ℕ} (hq : 2 ≤ q) (p : ℝ[X]) (hdeg : 2 ≤ p.natDegree)
    (hlc : 0 < p.leadingCoeff) (j : ℝ) :
    CylinderFourier q (.polynomial p hdeg hlc) j := by
  set s := p.natDegree with hsdef
  set a := p.leadingCoeff with hadef
  set N : ℕ := 2 ^ (s - 1) with hNdef
  have hNpos : 0 < N := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hdeg
  set ηp : ℝ := 3 / (40 * s) * (N : ℝ)⁻¹ with hηp
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hηppos : 0 < ηp := by positivity
  have hηp40 : ηp ≤ 3 / (40 * s) := by
    rw [hηp]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hNR)
  set η := min (1 / 40) ηp with hη
  have hηpos : 0 < η := lt_min (by norm_num) hηppos
  have hη40 : η ≤ 1 / 40 := min_le_left _ _
  have hηηp : η ≤ ηp := min_le_right _ _
  set K₁ : ℝ := 8 * s * s.factorial * (a * q) ^ (1 / (s : ℝ)) + (6 * 2 ^ s + 1) with hK₁
  have hK₁pos : 0 < K₁ := by positivity
  set Cst : ℝ := 2 * K₁ ^ ((N : ℝ)⁻¹) + 1 with hCdef
  have hCpos : 0 < Cst := by positivity
  have h1 : ∀ᶠ X : ℝ in atTop, X ^ (-(1 / 4 : ℝ)) < a * X ^ (-(1 / 10 : ℝ)) :=
    pp_eventually_rpow_lt (by norm_num) hlc
  have h2 : ∀ᶠ X : ℝ in atTop, (4 * s.factorial * (a * q)) * X ^ (-(3 / 40 : ℝ)) ≤
      X ^ (0 : ℝ) := pp_eventually_rpow_le _ (by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 : ℝ)).and (h1.and h2))
  refine ⟨η, Cst, X₀, hηpos, hη40, hCpos, ?_⟩
  intro X hX I k hk hkX
  obtain ⟨hX2, hX1, hXf⟩ := hX₀ X hX
  rw [Real.rpow_zero] at hXf
  have hXpos : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  set Q : ℝ := (q : ℝ) ^ cylinderLevel q X with hQ
  have hQpos : 0 < Q := cylinderLevel_pow_pos hq X
  have hQle : Q ≤ X ^ (1 / 10 : ℝ) := cylinderLevel_pow_le hq hXone
  have hQge : X ^ (1 / 10 : ℝ) ≤ q * Q := cylinderLevel_pow_ge hq hXone
  set P : ℝ[X] := Polynomial.C ((k : ℝ) / Q) * p.comp (Polynomial.X + Polynomial.C j) with hP
  obtain ⟨hPdeg, hPlc⟩ := pp_comp_shift p j
  have hPnat : P.natDegree ≤ s := by
    rw [hP]
    exact (natDegree_C_mul_le _ _).trans hPdeg.le
  have hPcoeff : P.coeff s = (k : ℝ) / Q * a := by
    rw [hP, coeff_C_mul]
    congr 1
    rw [show s = (p.comp (Polynomial.X + Polynomial.C j)).natDegree from hPdeg.symm,
      coeff_natDegree]
    exact hPlc
  have hsum : ∑ n ∈ I.indices,
      e ((k : ℝ) * ((AdmissibleInput.polynomial p hdeg hlc).eval ((n : ℝ) + j) / Q)) =
      ∑ n ∈ I.indices, e (P.eval (((n : ℤ) : ℝ))) := by
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    simp only [AdmissibleInput.eval, hP, eval_mul, eval_C, eval_comp, eval_add, eval_X,
      Int.cast_natCast]
    ring
  rw [hsum]
  have hηhalf : η ≤ 1 / 2 := by linarith
  have hXη : X ^ (1 / 2 : ℝ) ≤ X ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
  have hXηpos : 0 < X ^ (1 - η) := Real.rpow_pos_of_pos hXpos _
  by_cases hne : I.indices.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    positivity
  rw [pp_sum_eq_intervalSum I.indices I.orderConnected hne (fun y : ℤ => e (P.eval (y : ℝ)))]
  set A₀ : ℤ := (I.indices.min' hne : ℤ)
  set L : ℕ := I.indices.max' hne + 1 - I.indices.min' hne with hL
  have hLcast := pp_length_cast I.indices hne
  have hamin := I.lower _ (Finset.min'_mem _ hne)
  have hbmax := I.upper _ (Finset.max'_mem _ hne)
  have hLX : (L : ℝ) ≤ X + 1 := by rw [hLcast]; linarith
  have hLX2 : (L : ℝ) ≤ 2 * X := by linarith
  by_cases hshort : (L : ℝ) < X ^ (1 / 2 : ℝ)
  · have htriv := Transfer.norm_intervalSum_le_const A₀ L (fun y : ℤ => e (P.eval (y : ℝ)))
      (M := 1) (fun y => (norm_e _).le)
    rw [mul_one] at htriv
    have hK : 0 ≤ K₁ ^ ((N : ℝ)⁻¹) := Real.rpow_nonneg hK₁pos.le _
    have hC1 : 1 ≤ Cst := by rw [hCdef]; linarith
    calc _ ≤ (L : ℝ) := htriv
      _ ≤ X ^ (1 - η) := hshort.le.trans hXη
      _ ≤ Cst * X ^ (1 - η) := le_mul_of_one_le_left hXηpos.le hC1
  have hlong : X ^ (1 / 2 : ℝ) ≤ L := le_of_not_gt hshort
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := (Real.rpow_pos_of_pos hXpos _).trans_le hlong
    exact_mod_cast this
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  -- coefficient bounds
  have hk1 := pp_one_le_abs_int hk
  have hcoeffabs : |P.coeff s| = |(k : ℝ)| * a / Q := by
    rw [hPcoeff, abs_mul, abs_div, abs_of_pos hQpos, abs_of_pos hlc]
    ring
  have hLhalf : (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ X ^ (-(1 / 4 : ℝ)) := by
    calc (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (X ^ (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hXpos _) hlong (by norm_num)
      _ = X ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_mul hXpos.le]; norm_num
  have hcoeff_lo : a * X ^ (-(1 / 10 : ℝ)) ≤ |P.coeff s| := by
    rw [hcoeffabs, Real.rpow_neg hXpos.le, le_div_iff₀ hQpos]
    calc a * (X ^ (1 / 10 : ℝ))⁻¹ * Q ≤ a * (X ^ (1 / 10 : ℝ))⁻¹ * X ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hQle (by positivity)
      _ = a := by field_simp
      _ ≤ |(k : ℝ)| * a := le_mul_of_one_le_left hlc.le hk1
  have hcoeff_hi : |P.coeff s| ≤ (a * q) * X ^ (-(3 / 40 : ℝ)) := by
    rw [hcoeffabs, div_le_iff₀ hQpos]
    have hkX' : |(k : ℝ)| ≤ X ^ (1 / 40 : ℝ) :=
      hkX.trans (Real.rpow_le_rpow_of_exponent_le hXone hη40)
    have hQ' : X ^ (1 / 10 : ℝ) / q ≤ Q := by rw [div_le_iff₀ hq0]; linarith
    have hsplit : X ^ (1 / 40 : ℝ) = X ^ (-(3 / 40 : ℝ)) * X ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    calc |(k : ℝ)| * a ≤ X ^ (1 / 40 : ℝ) * a := mul_le_mul_of_nonneg_right hkX' hlc.le
      _ = a * q * X ^ (-(3 / 40 : ℝ)) * (X ^ (1 / 10 : ℝ) / q) := by
          rw [hsplit]; field_simp
      _ ≤ a * q * X ^ (-(3 / 40 : ℝ)) * Q := mul_le_mul_of_nonneg_left hQ' (by positivity)
  have hfact : (0 : ℝ) < 4 * s.factorial := by positivity
  have hW1 : (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |P.coeff s| := hLhalf.trans (hX1.le.trans hcoeff_lo)
  have hW2 : |P.coeff s| ≤ 1 / (4 * s.factorial) := by
    rw [le_div_iff₀ hfact]
    have := mul_le_mul_of_nonneg_left hcoeff_hi hfact.le
    linarith
  have hweyl := PisotNumeration.cterm_weyl_small_two hdeg hLpos A₀ P hPnat hW1 hW2
  rw [← hNdef] at hweyl
  -- the right side is at most `K₁ X^{-3/(40 s)}`
  set ν : ℝ := 3 / (40 * s) with hν
  have hνpos : 0 < ν := by positivity
  have hν4 : ν ≤ 1 / 4 := by
    rw [hν, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hB1 : |P.coeff s| ^ (1 / (s : ℝ)) ≤ (a * q) ^ (1 / (s : ℝ)) * X ^ (-ν) := by
    calc |P.coeff s| ^ (1 / (s : ℝ)) ≤ ((a * q) * X ^ (-(3 / 40 : ℝ))) ^ (1 / (s : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) hcoeff_hi (by positivity)
      _ = (a * q) ^ (1 / (s : ℝ)) * X ^ (-ν) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le, hν]
          congr 2
          field_simp
  have hB2 : (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ X ^ (-ν) :=
    hLhalf.trans (Real.rpow_le_rpow_of_exponent_le hXone (by linarith))
  have hXν : 0 ≤ X ^ (-ν) := Real.rpow_nonneg hXpos.le _
  have hB : ‖intervalMean A₀ L (fun y => e (P.eval (y : ℝ)))‖ ^ N ≤ K₁ * X ^ (-ν) := by
    refine hweyl.trans ?_
    have e1 := mul_le_mul_of_nonneg_left hB1 (by positivity : (0 : ℝ) ≤ 8 * s * s.factorial)
    have e2 := mul_le_mul_of_nonneg_left hB2 (by positivity : (0 : ℝ) ≤ 6 * 2 ^ s + 1)
    calc _ ≤ 8 * s * s.factorial * ((a * q) ^ (1 / (s : ℝ)) * X ^ (-ν)) +
          (6 * 2 ^ s + 1) * X ^ (-ν) := add_le_add e1 e2
      _ = K₁ * X ^ (-ν) := by rw [hK₁]; ring
  have hmean : ‖intervalMean A₀ L (fun y => e (P.eval (y : ℝ)))‖ ≤
      K₁ ^ ((N : ℝ)⁻¹) * X ^ (-ηp) := by
    have hroot := Real.rpow_le_rpow (by positivity) hB (inv_nonneg.mpr (Nat.cast_nonneg N))
    rw [Real.pow_rpow_inv_natCast (norm_nonneg _) hNpos.ne',
      Real.mul_rpow hK₁pos.le hXν, ← Real.rpow_mul hXpos.le] at hroot
    rw [hηp, ← neg_mul]
    exact hroot
  have hsumL : intervalSum A₀ L (fun y : ℤ => e (P.eval (y : ℝ))) =
      (L : ℂ) * intervalMean A₀ L (fun y => e (P.eval (y : ℝ))) := by
    unfold intervalMean
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hLpos.ne'), one_mul]
  rw [hsumL, norm_mul, Complex.norm_natCast]
  have hXηp : X ^ (-ηp) ≤ X ^ (-η) := Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
  have hsplit : X * X ^ (-η) = X ^ (1 - η) := by
    rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]
  calc (L : ℝ) * ‖intervalMean A₀ L (fun y => e (P.eval (y : ℝ)))‖
      ≤ (2 * X) * (K₁ ^ ((N : ℝ)⁻¹) * X ^ (-ηp)) :=
        mul_le_mul hLX2 hmean (norm_nonneg _) (by linarith)
    _ ≤ (2 * X) * (K₁ ^ ((N : ℝ)⁻¹) * X ^ (-η)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXηp (by positivity))
          (by linarith)
    _ = 2 * K₁ ^ ((N : ℝ)⁻¹) * (X * X ^ (-η)) := by ring
    _ = 2 * K₁ ^ ((N : ℝ)⁻¹) * X ^ (1 - η) := by rw [hsplit]
    _ ≤ Cst * X ^ (1 - η) := mul_le_mul_of_nonneg_right (by linarith) hXηpos.le

/-- Every admissible input has the Fourier input of `b:power-phase-cylinders`. -/
theorem cylinderFourier_holds {q : ℕ} (hq : 2 ≤ q) (input : AdmissibleInput) (j : ℝ) :
    CylinderFourier q input j := by
  cases input with
  | polynomial p hdeg hlc => exact cylinderFourier_polynomial hq p hdeg hlc j
  | power scale c hs hc hcz => exact cylinderFourier_power hq scale c hs hc hcz j

end GelfondSarnak.Supplements
