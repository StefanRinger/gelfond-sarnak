import GelfondSarnak.PisotNumeration.CUpStep

/-!
# The conditional return at the root

Paper: c:upper-tree, "The conditional return" at the root `o` (order `s ≥ 2`, `ν_o = 1`,
`A_o = R₀`): for a child `v` with coordinate `q_{b(v)}` of group `i`, a multiplier
`l_v ∈ [1, N]` with

* c:adaptive-return at the root: `‖q_{b(v)}(R₀^s C_i l_v^s)‖ ≤ N^{-γ_o}` (only `R₀^s C_i` is
  listed; its `d` coordinates are returned simultaneously), `γ_o = nodeGamma κ 1 d s`;
* c:inherited-leading at `v` for `D_v = R₀ l_v`,

from the root test c:upper-root alone. The `d` return tents are truncated through
`N^{κ/20}`; differences through `N^λ` give the root frequency
`s! h_1 ⋯ h_{s-1} R₀^s (k' q_b(C_i) + r a' α_* C_g)`, whose rows lie in the root test since
`λ (s-1) + κ/20 + ν_v/(100 d) < υ`.

* `cup_phase_tents_bound`: `d` tents along one real phase, truncated, against a bounded test;
* `cup_root_step`: the root step.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Drawing GelfondSarnak.Parameters Fourier Filter
open scoped BigOperators
open Classical

/-- Products of `m` tents along one sampled phase, truncated through `I`: the error is
`m · 2/(ρ I)` and only the twists at the frequencies `∑ n_j c_j`, `|n_j| ≤ I`, enter. -/
theorem cup_phase_tents_bound {L I : ℕ} (hL : 0 < L) (hI : 1 ≤ I) {ρ : ℝ} (hρ : 0 < ρ)
    (hhalf : ρ ≤ 1 / 2) (phase : Fin L → ℝ) :
    ∀ (m : ℕ) (c : Fin m → ℝ) (H : Fin L → ℂ), (∀ p, ‖H p‖ ≤ 1) → ∀ C : ℝ, 0 ≤ C →
      (∀ n : Fin m → ℤ, (∀ j, |n j| ≤ (I : ℤ)) →
        ‖phaseSampleMean phase H (∑ j, (n j : ℝ) * c j)‖ ≤ C) →
      ‖sampleMean (fun p => (∏ j, (circleTent ρ ((c j * phase p : ℝ) : UnitAddCircle) : ℂ)) *
        H p)‖ ≤ C + m * (2 / (ρ * I)) := by
  intro m
  induction m with
  | zero =>
    intro c H _ C _ hC
    have h := hC (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    simpa [phaseSampleMean] using h
  | succ m ih =>
    intro c H hH C hC0 hC
    set err : ℝ := 2 / (ρ * I) with herr
    have herr0 : 0 ≤ err := by positivity
    let G : Fin L → ℂ := fun p =>
      (∏ j : Fin m, (circleTent ρ ((c j.succ * phase p : ℝ) : UnitAddCircle) : ℂ)) * H p
    have hG : ∀ p, ‖G p‖ ≤ 1 := by
      intro p
      simp only [G, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
      calc (∏ j : Fin m, |circleTent ρ ((c j.succ * phase p : ℝ) : UnitAddCircle)|) * ‖H p‖
          ≤ 1 * 1 := by
            apply mul_le_mul _ (hH p) (norm_nonneg _) (by norm_num)
            exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => by
              rw [abs_of_nonneg (circleTent_nonneg _ _)]; exact circleTent_le_one hρ _)
        _ = 1 := by norm_num
    have hsplit : (fun p => (∏ j, (circleTent ρ ((c j * phase p : ℝ) : UnitAddCircle) : ℂ)) *
        H p) = fun p => (circleTent ρ ((c 0 * phase p : ℝ) : UnitAddCircle) : ℂ) * G p := by
      funext p
      simp only [Fin.prod_univ_succ, G]
      ring
    rw [hsplit]
    have h := phase_single_tent_bound hL hI hρ hhalf phase (c 0) G hG (C + m * err)
      (by positivity) (by
        intro n0 hn0
        have hrew : phaseSampleMean phase G ((n0 : ℝ) * c 0) =
            sampleMean (fun p => (∏ j : Fin m,
              (circleTent ρ ((c j.succ * phase p : ℝ) : UnitAddCircle) : ℂ)) *
                (H p * e (((n0 : ℝ) * c 0) * phase p))) := by
          simp only [phaseSampleMean, G, mul_assoc]
        rw [hrew]
        apply ih (fun j => c j.succ)
        · intro p; rw [norm_mul, norm_e, mul_one]; exact hH p
        · exact hC0
        · intro n hn
          have h := hC (Fin.cons n0 n) (fun j => by
            refine Fin.cases ?_ (fun j => ?_) j
            · simpa using hn0
            · simpa using hn j)
          rw [phaseSampleMean_twist]
          convert h using 3
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ])
    calc _ ≤ C + m * err + 2 / (ρ * I) := h
      _ = C + ((m + 1 : ℕ) : ℝ) * err := by push_cast; ring

/-- Paper: c:adaptive-return and c:inherited-leading at the root, from c:upper-root. -/
theorem cup_root_step {d dstar s : ℕ} (hs : 2 ≤ s) (hd : 1 ≤ d) (hdstar : dstar ≤ d)
    {lam υ τ : ℝ} (hlam : 0 < lam) (hυ : 0 < υ) (hlams : lam * s ≤ υ / 100)
    (hυ1 : υ ≤ 1 / 10) (hτ : 0 < τ) (hτsmall : τ ≤ lam / 2 ^ s / 1000000) :
    ∀ᶠ N : ℝ in atTop, ∀ (R₀ : ℕ) (qC : Fin d → ℝ) (αC : Fin dstar → ℝ),
      CUpRootTest s R₀ N υ qC αC →
        ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ∧
          (∀ m, circleNorm ((R₀ : ℝ) ^ s * qC m * (l : ℝ) ^ s) ≤
            N ^ (-nodeGamma (lam / 2 ^ s) 1 d s)) ∧
          CUpInheritedLeading d s N τ αC ((R₀ : ℤ) * l) := by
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
    linarith
  have hκone : κ ≤ 1 := by linarith
  have hκpow : κ * ((2 ^ (s - 1) : ℕ) : ℝ) = lam / 2 := by
    have : (2 : ℝ) ^ s = 2 ^ (s - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [hκdef]; push_cast; rw [this]; field_simp
  have hgamma := nodeGamma_pos hκ (by norm_num : (0 : ℝ) < 1) d s
  have hgammaSmall : nodeGamma κ 1 d s ≤ κ / 1000 := by
    simpa only [mul_one] using nodeGamma_le_kappa_nu hκ.le (by norm_num : (0 : ℝ) ≤ 1) d s
  have hcut : 0 < κ / 100 := by positivity
  have htrunc : 0 < κ / 20 := by positivity
  have hτ10 : τ / 10 ≤ (κ / 100) / 10000 := by
    have : τ ≤ κ / 1000000 := hτsmall
    linarith
  -- one frequency margin covers both root rows
  have hmargin : 1 * lam * (s - 1 : ℕ) + κ / 20 + τ / (100 * d) < υ := by
    have hs1 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
    have h1 : 1 * lam * (s - 1 : ℕ) ≤ υ / 100 := by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left hs1 hlam.le).trans hlams
    have hlamυ : lam ≤ υ / 200 := by
      have h1 : lam * 2 ≤ lam * s := mul_le_mul_of_nonneg_left hsR hlam.le
      linarith
    have h2 : κ / 20 ≤ υ / 16000 := by
      have : κ ≤ υ / 800 := by linarith
      linarith
    have h3 : τ / (100 * d) ≤ υ / 1000 := by
      have hτυ : τ ≤ υ / 10 := by
        have : τ ≤ κ / 1000000 := hτsmall
        linarith
      calc τ / (100 * d) ≤ τ / 100 := by
            apply div_le_div_of_nonneg_left hτ.le (by norm_num); nlinarith
        _ ≤ υ / 1000 := by linarith
    linarith
  have hfreq := eventually_differenceFrequency_bound s hmargin
  have hweyl := eventually_weylBudget_le s (eta := lam / 2) (by norm_num : (0 : ℝ) < 1) hlam
    (by linarith) (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_floor_rpow_bounds (by norm_num : (0 : ℝ) < 1),
    eventually_floor_rpow_bounds hcut, eventually_floor_rpow_bounds htrunc,
    eventually_floor_rpow_bounds hlam, hweyl,
    eventually_node_stepWeight_mass hκ hκone (by norm_num : (0 : ℝ) < 1) s hs d,
    eventually_rpow_neg_le hgamma (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_rpow_neg_le (show 0 < τ / 2 by positivity) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_selection_failure_budget hcut (show 0 < τ / 10 by positivity) hτ10 (3 ^ d * d),
    eventually_normalized_root_budget hκ hgammaSmall, hfreq]
    with N hN hL hK hI hB hbudget hmass hradiusHalf hdeltaHalf hfailure hnormalized hfreqN
  simp only [Real.rpow_one, one_mul] at hL hbudget hmass hfreqN
  intro R₀ qC αC hroot
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let L : ℕ := ⌊N⌋₊
  let Mx : ℕ := ⌊N ^ (τ / (100 * d))⌋₊
  let K : ℕ := ⌊N ^ (κ / 100)⌋₊
  let I : ℕ := ⌊N ^ (κ / 20)⌋₊
  let ι := {b : Fin dstar → Fin (2 * Mx + 1) // cupDecode b ≠ 0}
  let coefficients : Fin d → ℝ := fun m => (R₀ : ℝ) ^ s * qC m
  let targets (i : ι) (p : Fin L) : ℝ :=
    (cupRow (cupDecode i.val) αC * (R₀ : ℝ) ^ s) * positiveSample p ^ s
  let radius : ℝ := N ^ (-nodeGamma κ 1 d s)
  let meanBound : ℝ := N ^ (-(κ / 400))
  let modeBound : ℝ := N ^ (-κ) + d * (2 / (radius * I))
  have hradius : 0 < radius := Real.rpow_pos_of_pos hNpos _
  have hmeanBound : 0 < meanBound := Real.rpow_pos_of_pos hNpos _
  have hmodeBound : 0 ≤ modeBound := by positivity
  have hbudget' : weylBudget s ⌊N ^ lam⌋₊ ⌊N⌋₊ (N ^ (-(1 : ℝ) / 2)) ≤
      (N ^ (-κ)) ^ (2 ^ (s - 1)) := by
    have hb : weylBudget s ⌊N ^ lam⌋₊ ⌊N⌋₊ (N ^ (-(1 : ℝ) / 2)) ≤ N ^ (-(lam / 2)) := by
      simpa using hbudget
    refine hb.trans (le_of_eq ?_)
    rw [Parameters.rpow_nat_power hNpos.le]
    congr 1
    linear_combination hκpow
  have hfourier (i : ι) (n : ℤ) (hn : n ≠ 0) (hnK : |n| < (K : ℤ)) :
      ‖sampleMean (fun p : Fin L => (stepWeight radius s coefficients p : ℂ) *
        e ((n : ℝ) * targets i p))‖ ≤ modeBound := by
    have hnreal : |(n : ℝ)| ≤ N ^ (κ / 20) := by
      have hh : |(n : ℝ)| < (K : ℝ) := by exact_mod_cast hnK
      exact hh.le.trans (hK.2.2.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))
    have hM : ∀ m, |((cupDecode i.val m : ℤ) : ℝ)| ≤ N ^ (τ / (100 * d)) := by
      intro m
      have hM : |cupDecode i.val m| ≤ (Mx : ℤ) := by
        simp only [cupDecode]
        have := (i.val m).isLt
        rw [abs_le]; constructor <;> omega
      have hMx : (Mx : ℝ) ≤ N ^ (τ / (100 * d)) := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
      have : ((|cupDecode i.val m| : ℤ) : ℝ) ≤ Mx := by exact_mod_cast hM
      rw [Int.cast_abs] at this
      linarith
    have hone : |((1 : ℤ) : ℝ)| ≤ N ^ (τ / (100 * d)) := by
      simpa only [Int.cast_one, abs_one] using Real.one_le_rpow hN (by positivity)
    let β : ℝ := (n : ℝ) * (cupRow (cupDecode i.val) αC * (R₀ : ℝ) ^ s)
    have hh := cup_phase_tents_bound hL.1 hI.1 hradius hradiusHalf
      (fun p : Fin L => positiveSample p ^ s) d coefficients
      (fun p => e (β * positiveSample p ^ s)) (fun p => by rw [norm_e]) (N ^ (-κ))
      (Real.rpow_nonneg hNpos.le _) (by
        intro k' hk'
        have hrew : phaseSampleMean (fun p : Fin L => positiveSample p ^ s)
            (fun p => e (β * positiveSample p ^ s)) (∑ j, (k' j : ℝ) * coefficients j) =
            sampleMean (fun p : Fin L =>
              e ((β + ∑ j, (k' j : ℝ) * coefficients j) * positiveSample p ^ s)) := by
          unfold phaseSampleMean
          simp only [add_mul, e_add]
        rw [hrew]
        have hw := positive_monomial_weyl hs hB.1 hL.1 (β + ∑ j, (k' j : ℝ) * coefficients j)
          (N ^ (-(1 : ℝ) / 2)) (Real.rpow_pos_of_pos hNpos _) (by
            intro h hh
            let D : ℤ := differenceFactor s h
            let kk : Fin d → ℤ := fun m => D * k' m * 1
            let ll : Fin dstar → ℤ := fun m => D * n * cupDecode i.val m
            have hll : ll ≠ 0 := by
              intro h0
              apply i.property
              funext m
              have := congrFun h0 m
              simp only [ll, Pi.zero_apply] at this
              have hD : D ≠ 0 := by
                simp only [D]; exact_mod_cast (differenceFactor_pos s h (fun j => (hh j).1)).ne'
              have hf : D * n ≠ 0 := mul_ne_zero hD hn
              simpa [mul_assoc, hf] using (mul_eq_zero.mp this).resolve_left hf
            have hkk : ∀ m, |(kk m : ℝ)| ≤ N ^ υ := by
              intro m
              apply hfreqN h (fun j => (hh j).2) (k' m) 1 _ hone
              have : ((|k' m| : ℤ) : ℝ) ≤ I := by exact_mod_cast hk' m
              rw [Int.cast_abs] at this
              exact this.trans hI.2.2
            have hlb : ∀ m, |(ll m : ℝ)| ≤ N ^ υ := fun m =>
              hfreqN h (fun j => (hh j).2) n (cupDecode i.val m) hnreal (hM m)
            have hr := hroot kk hkk ll hll hlb
            rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring]
            convert hr using 2
            simp only [β, kk, ll, coefficients, cupRow, D, differenceFactor, Int.cast_mul,
              Int.cast_natCast, Int.cast_one, Nat.cast_mul, Nat.cast_prod, Finset.mul_sum,
              Finset.sum_mul, mul_add, add_mul]
            push_cast
            rw [add_comm]
            congr 1
            · apply Finset.sum_congr rfl; intro m _; ring
            · apply Finset.sum_congr rfl; intro m _; ring)
        exact le_of_pow_le_pow_left₀ (by positivity) (Real.rpow_nonneg hNpos.le _)
          (hw.trans hbudget'))
    have heq : (fun p : Fin L => (stepWeight radius s coefficients p : ℂ) *
        e ((n : ℝ) * targets i p)) = fun p =>
          (∏ j, (circleTent radius ((coefficients j * positiveSample p ^ s : ℝ) :
            UnitAddCircle) : ℂ)) * e (β * positiveSample p ^ s) := by
      funext p
      simp only [stepWeight, targets, β, Complex.ofReal_prod, mul_assoc]
    rw [heq]
    exact hh
  have hnorm : meanBound⁻¹ * modeBound ≤ d * N ^ (-4 * (κ / 100)) := by
    have hnorm0 : meanBound⁻¹ * (N ^ (-κ) + 2 / (radius * I)) ≤ N ^ (-4 * (κ / 100)) := by
      have := hnormalized
      simp only [meanBound, radius]
      rw [show -(κ / 400) = -κ / 400 by ring, show -4 * (κ / 100) = -κ / 25 by ring]
      exact this
    have hA : meanBound⁻¹ * N ^ (-κ) ≤ d * (meanBound⁻¹ * N ^ (-κ)) :=
      le_mul_of_one_le_left (by positivity) hdR
    calc meanBound⁻¹ * modeBound
        = meanBound⁻¹ * N ^ (-κ) + d * (meanBound⁻¹ * (2 / (radius * I))) := by
          simp only [modeBound]; ring
      _ ≤ d * (meanBound⁻¹ * N ^ (-κ)) + d * (meanBound⁻¹ * (2 / (radius * I))) := by linarith
      _ = d * (meanBound⁻¹ * (N ^ (-κ) + 2 / (radius * I))) := by ring
      _ ≤ d * N ^ (-4 * (κ / 100)) := mul_le_mul_of_nonneg_left hnorm0 (Nat.cast_nonneg d)
  have hcount : (Fintype.card ι : ℝ) ≤ (3 : ℝ) ^ d * N ^ (τ / 100) :=
    cup_card_rows_le hdstar hN hτ.le hd
  have hfail : (Fintype.card ι : ℝ) *
      (2 * N ^ (-(τ / 2)) + 2 / Real.sqrt (K : ℝ) + (K : ℝ) * (meanBound⁻¹ * modeBound)) < 1 := by
    set Y : ℝ := N ^ (-(τ / 10) / 4) with hYdef
    set S : ℝ := 2 / Real.sqrt (K : ℝ) with hSdef
    set Z : ℝ := N ^ (-4 * (κ / 100)) with hZdef
    have hdel : N ^ (-(τ / 2)) ≤ Y :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have hS : 0 ≤ S := by positivity
    have hZ : 0 ≤ Z := by positivity
    have hY : 0 ≤ Y := by positivity
    have hKZ : (K : ℝ) * (meanBound⁻¹ * modeBound) ≤ d * ((K : ℝ) * Z) := by
      have := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg K)
      linarith
    have h2Y : 2 * Y ≤ d * (2 * Y) := le_mul_of_one_le_left (by positivity) hdR
    have hS' : S ≤ d * S := le_mul_of_one_le_left hS hdR
    have hinner : 2 * N ^ (-(τ / 2)) + S + (K : ℝ) * (meanBound⁻¹ * modeBound) ≤
        (d : ℝ) * (2 * Y + S + (K : ℝ) * Z) := by
      have : (d : ℝ) * (2 * Y + S + (K : ℝ) * Z) = d * (2 * Y) + d * S + d * ((K : ℝ) * Z) := by
        ring
      rw [this]
      linarith
    have hm := mul_le_mul hcount hinner (by positivity) (by positivity)
    apply hm.trans_lt
    have heq : (3 : ℝ) ^ d * N ^ (τ / 100) * ((d : ℝ) * (2 * Y + S + (K : ℝ) * Z)) =
        ((3 ^ d * d : ℕ) : ℝ) * N ^ (τ / 10 / 10) * (2 * Y + S + (K : ℝ) * Z) := by
      rw [show τ / 10 / 10 = τ / 100 by ring]
      push_cast; ring
    rw [heq]
    exact hfailure
  have hmassL : meanBound ≤ weightMean (B := L) (stepWeight radius s coefficients) := by
    calc meanBound ≤ weightMean (B := ⌊N ^ (1 : ℝ)⌋₊) (stepWeight radius s coefficients) := by
          simpa only [meanBound, radius, mul_one] using hmass coefficients
      _ = weightMean (B := L) (stepWeight radius s coefficients) :=
          congrArg (fun M : ℕ => weightMean (B := M) (stepWeight radius s coefficients))
            (show ⌊N ^ (1 : ℝ)⌋₊ = L by simp only [Real.rpow_one, L])
  obtain ⟨p, hp, htests⟩ := exists_step_from_weighted_fourier hL.1 hK.1 hradius
    (Real.rpow_nonneg hNpos.le _) hdeltaHalf hmeanBound hmodeBound coefficients targets
    hmassL hfourier hfail
  refine ⟨p.val + 1, (positiveSample_bounds p).1, ?_, ?_, ?_⟩
  · exact (show ((p.val + 1 : ℕ) : ℝ) ≤ (L : ℝ) by
      exact_mod_cast (positiveSample_bounds p).2).trans hL.2.2
  · intro m
    simpa only [coefficients, positiveSample_eq_natCast] using (hp m).le
  · intro a ha habound
    have haM : ∀ m, |a m| ≤ (Mx : ℤ) := by
      intro m
      have h2 : ((|a m| : ℤ) : ℝ) ≤ N ^ (τ / (100 * d)) := by rw [Int.cast_abs]; exact habound m
      have : (((|a m|).toNat : ℕ) : ℤ) = |a m| := Int.toNat_of_nonneg (abs_nonneg _)
      have h3 := Nat.le_floor (show (((|a m|).toNat : ℕ) : ℝ) ≤ N ^ (τ / (100 * d)) by
        rw [show (((|a m|).toNat : ℕ) : ℝ) = ((|a m| : ℤ) : ℝ) by exact_mod_cast this]
        exact h2)
      omega
    obtain ⟨b, hb⟩ := cupDecode_surj (M := Mx) a haM
    have hbne : cupDecode b ≠ 0 := by rw [hb]; exact ha
    have hh := htests ⟨b, hbne⟩
    simp only [targets, hb, positiveSample_eq_natCast] at hh
    convert hh using 2
    push_cast
    rw [mul_pow]
    ring

end GelfondSarnak.PisotNumeration
