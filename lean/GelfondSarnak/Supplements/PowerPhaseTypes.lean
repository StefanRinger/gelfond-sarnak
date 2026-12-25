import GelfondSarnak.Supplements.PowerPhaseDifference
import GelfondSarnak.Arithmetic.WeightTransfer
import GelfondSarnak.Arithmetic.Bilinear

/-!
# Paper: `b:power-phase-single`, Type I and Type II estimates for primes

For fixed nonintegral `c > 1`, `α ≠ 0` and `j`, the phase `f(n) = e(α (n + j)^c)` satisfies the
Type-I and Type-II inputs of the common weight transfer (`a:weight-transfer`) with
`U = X^{1/4}`, `E = X^{-κ/16}`, `C = 4`, where `κ = largeDerivativeKappa r`, `r = ⌊4c⌋ + 2`.

* Type I (`m ≤ U²`): the phase `n ↦ α (m n + j)^c` on `[X/m, 2X/m)` has `k`-th derivative of size
  `|α| X^c (X/m)^{-k}`; the derivative estimate `pp_jet_estimate` with `Y = X/m ≥ X^{1/2}` applies.
* Type II: the correlation of rows `m₁ ≠ m₂` has phase `D_{m₁} - D_{m₂}`, whose derivatives have
  fixed sign and size `|α| |m₁ - m₂| X^c / (M Y^k)` (`pp_diff_signedBounds`); diagonal pairs have
  relative number `1/M`. Then `a:l2-bilinear` (`Arithmetic.bilinear_l2_normalization`).

This is the proof in the paper with `r = ⌊4c⌋ + 2` in place of `⌈8(c+1)⌉ + 2` (the boxes satisfy
`M, Y ≥ X^{1/4}/2`, so `X ≤ 16 Y^4`).
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Supplements

open PowerTransfer

/-! ## Parameters -/

/-- The maximal derivative order `r = ⌊4c⌋ + 2`. -/
def ppOrder (c : ℝ) : ℕ := ⌊4 * c⌋₊ + 2

/-- The saving `κ = largeDerivativeKappa r` of the derivative estimate. -/
def ppKappa (c : ℝ) : ℝ := largeDerivativeKappa (ppOrder c)

/-- The phase `n ↦ e(α (n + j)^c)`. -/
def ppPhase (c α j : ℝ) (n : ℕ) : ℂ := e (α * ((n : ℝ) + j) ^ c)

theorem ppOrder_two_le (c : ℝ) : 2 ≤ ppOrder c := by unfold ppOrder; omega

theorem ppOrder_gt (c : ℝ) : 4 * c + 1 < (ppOrder c : ℝ) := by
  unfold ppOrder
  have h := Nat.lt_floor_add_one (4 * c)
  push_cast
  linarith

theorem ppKappa_pos (c : ℝ) : 0 < ppKappa c := by
  unfold ppKappa largeDerivativeKappa
  have : (0 : ℝ) < ppOrder c := by exact_mod_cast (by have := ppOrder_two_le c; omega)
  positivity

theorem ppKappa_le (c : ℝ) : ppKappa c ≤ 1 / 1000 :=
  (largeDerivative_exponent_margins (n := 1) le_rfl (by have := ppOrder_two_le c; omega)
    false).2.2.1

theorem norm_ppPhase (c α j : ℝ) (n : ℕ) : ‖ppPhase c α j n‖ = 1 := norm_e _

/-! ## Elementary eventual inequalities -/

/-- `X^a < A X^b` eventually, for `a < b`, `A > 0`. -/
theorem pp_eventually_rpow_lt {a b A : ℝ} (hab : a < b) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, X ^ a < A * X ^ b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_gt_atTop (1 / A)] with X hX hXb
  have hsplit : X ^ b = X ^ a * X ^ (b - a) := by rw [← Real.rpow_add hX]; ring_nf
  rw [hsplit]
  have hXa : 0 < X ^ a := Real.rpow_pos_of_pos hX a
  have h1 : 1 < A * X ^ (b - a) := by
    rw [div_lt_iff₀ hA] at hXb; linarith
  nlinarith

/-- `A X^a ≤ X^b` eventually, for `a < b`. -/
theorem pp_eventually_rpow_le {a b : ℝ} (A : ℝ) (hab : a < b) :
    ∀ᶠ X : ℝ in atTop, A * X ^ a ≤ X ^ b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop A] with X hX hXb
  have hsplit : X ^ b = X ^ (b - a) * X ^ a := by rw [← Real.rpow_add hX]; ring_nf
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hXb (Real.rpow_nonneg hX.le a)

/-- A sum of unimodular terms is bounded by the number of terms. -/
theorem pp_norm_sum_le_card {ι : Type*} (S : Finset ι) (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ S, f i‖ ≤ S.card := by
  calc ‖∑ i ∈ S, f i‖ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hf i)
    _ = S.card := by simp

/-! ## Type I -/

/-- The scale identity `|α| m^k P X^{c-k} = P (|α| X^c) / (X/m)^k`. -/
theorem pp_typeI_scale (c α P X m : ℝ) (k : ℕ) (hX : 0 < X) (hm : 0 < m) :
    |α| * m ^ k * P * X ^ (c - k) = P * (|α| * X ^ c) / (X / m) ^ k := by
  rw [Real.rpow_sub hX, Real.rpow_natCast, div_pow]
  field_simp

/-- Paper: `b:power-phase-single`, proof (Type I). -/
theorem pp_typeI {c : ℝ} (hc : 1 < c) (hnon : c ∉ Set.range (Int.cast : ℤ → ℝ)) (α j : ℝ)
    (hα : α ≠ 0) :
    ∀ᶠ X : ℝ in atTop, Arithmetic.TypeIEstimate X (X ^ (1 / 4 : ℝ))
      (X ^ (-(ppKappa c / 16))) 4 (ppPhase c α j) := by
  set r := ppOrder c with hrdef
  have hr : 2 ≤ r := ppOrder_two_le c
  have hrc : 4 * c + 1 < (r : ℝ) := ppOrder_gt c
  set κ := ppKappa c with hκ
  have hκpos : 0 < κ := ppKappa_pos c
  have hαpos : 0 < |α| := abs_pos.mpr hα
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (pp_jet_estimate r hr (powerDerivativeLower c)
    (powerDerivativeUpper c) (fun k _ => powerDerivativeLower_pos hnon k)
    (powerDerivativeUpper_nonneg c))
  have h1 : ∀ᶠ X : ℝ in atTop, Y₀ ≤ X ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Y₀
  have h2 : ∀ᶠ X : ℝ in atTop, X ^ (3 / 4 : ℝ) < |α| * X ^ c :=
    pp_eventually_rpow_lt (by linarith) hαpos
  have h3 : ∀ᶠ X : ℝ in atTop, |α| * X ^ c ≤ X ^ (1 / 2 * ((r : ℝ) - 1 / 4)) :=
    pp_eventually_rpow_le |α| (by linarith)
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (2 * |j|), h1, h2, h3]
    with X hX4 hXj hX1 hX2 hX3
  intro I m hm1 hmU
  have hX : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hj' := abs_le.mp (le_refl |j|)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsqrt : (X ^ (1 / 4 : ℝ)) ^ 2 = X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
  rw [hsqrt] at hmU
  have hhalf : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
    rw [← Real.rpow_add hX]; norm_num
  have hhalf_pos : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  have hYlow : X ^ (1 / 2 : ℝ) ≤ X / m := by
    rw [le_div_iff₀ hm0]
    calc X ^ (1 / 2 : ℝ) * m ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hmU hhalf_pos.le
      _ = X := hhalf
  have hhalf_one : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hXone (by norm_num)
  have hmX : (m : ℝ) ≤ X := by
    calc (m : ℝ) ≤ X ^ (1 / 2 : ℝ) := hmU
      _ ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hhalf_pos.le hhalf_one
      _ = X := hhalf
  set Y : ℝ := X / m with hYdef
  have hYpos : 0 < Y := div_pos hX hm0
  have hYone : 1 ≤ Y := hhalf_one.trans hYlow
  have hE : (0 : ℝ) ≤ 4 * Y * X ^ (-(κ / 16)) := by positivity
  unfold Arithmetic.typeISum
  rw [← Finset.sum_filter]
  set S := (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => m * n ∈ I.indices) with hSdef
  by_cases hne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    exact hE
  have hS : Set.OrdConnected (S : Set ℕ) := by
    constructor
    intro x hx y hy n hn
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨le_trans (Finset.mem_Icc.mp hx'.1).1 hn.1,
      le_trans hn.2 (Finset.mem_Icc.mp hy'.1).2⟩, ?_⟩
    exact I.orderConnected.out hx'.2 hy'.2
      ⟨Nat.mul_le_mul_left m hn.1, Nat.mul_le_mul_left m hn.2⟩
  have hmem : ∀ n ∈ S, X ≤ (m : ℝ) * n ∧ (m : ℝ) * n < 2 * X := by
    intro n hn
    have h := (Finset.mem_filter.mp hn).2
    have hl := I.lower _ h
    have hu := I.upper _ h
    push_cast at hl hu
    exact ⟨hl, hu⟩
  set a := S.min' hne with hadef
  set b := S.max' hne with hbdef
  set L : ℕ := b + 1 - a with hLdef
  have hLcast : (L : ℝ) = (b : ℝ) + 1 - a := pp_length_cast S hne
  have ha := hmem a (Finset.min'_mem S hne)
  have hb := hmem b (Finset.max'_mem S hne)
  have haY : Y ≤ (a : ℝ) := by rw [hYdef, div_le_iff₀ hm0]; linarith [ha.1]
  have hbY : (b : ℝ) < 2 * Y := by rw [hYdef, ← mul_div_assoc, lt_div_iff₀ hm0]; linarith [hb.2]
  have hsum : ∑ n ∈ S, ppPhase c α j (m * n) =
      intervalSum (a : ℤ) L (fun y : ℤ => e (ppJet c α j m 0 (y : ℝ))) := by
    rw [← pp_sum_eq_intervalSum S hS hne]
    apply Finset.sum_congr rfl
    intro n _
    simp only [ppPhase, ppJet_zero, Int.cast_natCast, Nat.cast_mul]
  rw [hsum]
  -- the interval domain
  have hAcast : ((a : ℤ) : ℝ) = (a : ℝ) := Int.cast_natCast a
  have hdom : ∀ y ∈ Icc ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + L),
      X / 2 ≤ (m : ℝ) * y + j ∧ (m : ℝ) * y + j ≤ 4 * X := by
    intro y hy
    rw [hAcast, hLcast] at hy
    have hy1 : (m : ℝ) * a ≤ m * y := mul_le_mul_of_nonneg_left hy.1 hm0.le
    have hy2 : (m : ℝ) * y ≤ m * (b + 1) := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hm0.le
    have hj1 := neg_abs_le j
    have hj2 := le_abs_self j
    constructor
    · linarith [ha.1]
    · nlinarith [hb.2]
  have hVlo : Y ^ (3 / 4 : ℝ) < |α| * X ^ c := by
    refine lt_of_le_of_lt ?_ hX2
    exact Real.rpow_le_rpow hYpos.le (div_le_self hX.le hm1') (by norm_num)
  have hVhi : |α| * X ^ c ≤ Y ^ ((r : ℝ) - 1 / 4) := by
    refine hX3.trans ?_
    rw [Real.rpow_mul hX.le]
    exact Real.rpow_le_rpow hhalf_pos.le hYlow (by linarith)
  have hLY : (L : ℝ) ≤ 2 * Y := by rw [hLcast]; linarith
  have hchain : DerivativeChainOn (ppJet c α j m) (r + 1) ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + L) :=
    ppJet_chain c α j m (r + 1) (fun y hy => by linarith [(hdom y hy).1])
  have hsigned : ∀ k, 1 ≤ k → k ≤ r + 1 →
      SignedBoundsOn (ppJet c α j m k) (Ioo ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + L))
        (powerDerivativeLower c k * (|α| * X ^ c) / Y ^ k)
        (powerDerivativeUpper c k * (|α| * X ^ c) / Y ^ k) := by
    intro k _ _
    have h := ppJet_signedBounds c α j m X k hm0.le hX _
      (fun y hy => hdom y (Ioo_subset_Icc_self hy))
    rwa [pp_typeI_scale c α _ X m k hX hm0, pp_typeI_scale c α _ X m k hX hm0] at h
  have hbound := hY₀ Y (le_trans hX1 hYlow) (|α| * X ^ c) (a : ℤ) L (ppJet c α j m) hVlo hVhi
    hLY hchain hsigned
  refine hbound.trans ?_
  -- 3 Y^{1-κ} ≤ 4 Y X^{-κ/16}
  have hsplit : Y ^ (1 - κ) = Y * Y ^ (-κ) := by
    rw [sub_eq_add_neg, Real.rpow_add hYpos, Real.rpow_one]
  have hYk : Y ^ (-κ) ≤ X ^ (-(κ / 16)) := by
    calc Y ^ (-κ) ≤ (X ^ (1 / 2 : ℝ)) ^ (-κ) :=
          Real.rpow_le_rpow_of_nonpos hhalf_pos hYlow (by linarith)
      _ = X ^ (-(κ / 2)) := by rw [← Real.rpow_mul hX.le]; ring_nf
      _ ≤ X ^ (-(κ / 16)) := Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
  have hκr : largeDerivativeKappa r = κ := rfl
  rw [hκr, hsplit]
  have hXk : 0 ≤ X ^ (-(κ / 16)) := Real.rpow_nonneg hX.le _
  calc 3 * (Y * Y ^ (-κ)) ≤ 3 * (Y * X ^ (-(κ / 16))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYk hYpos.le) (by norm_num)
    _ ≤ 4 * Y * X ^ (-(κ / 16)) := by nlinarith [mul_nonneg hYpos.le hXk]

/-! ## Type II -/

/-- The lower constants of the Type-II derivative bounds, `|(c)_k| ℓ_k`. -/
def ppLowerII' (c : ℝ) (k : ℕ) : ℝ := |fallingCoefficient c k| * ppLowerII c k

/-- The upper constants of the Type-II derivative bounds, `|(c)_k| u_k`. -/
def ppUpperII' (c : ℝ) (k : ℕ) : ℝ := |fallingCoefficient c k| * ppUpperII c k

/-- Distinct naturals differ by at least one. -/
theorem pp_one_le_abs_sub {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) : (1 : ℝ) ≤ |(m₁ : ℝ) - m₂| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  · have h' : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith

/-- Paper: `b:power-phase-single`, proof (Type II, one off-diagonal correlation). -/
theorem pp_typeII_correlation {c : ℝ} (hc : 1 < c) (α j : ℝ) (hα : α ≠ 0) {X Y₀ : ℝ}
    (hjetY : ∀ Y : ℝ, Y₀ ≤ Y → ∀ (V : ℝ) (A : ℤ) (L : ℕ) (F : ℕ → ℝ → ℝ),
      Y ^ (3 / 4 : ℝ) < V → V ≤ Y ^ ((ppOrder c : ℝ) - 1 / 4) → (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (ppOrder c + 1) A ((A : ℝ) + L) →
      (∀ k, 1 ≤ k → k ≤ ppOrder c + 1 → SignedBoundsOn (F k) (Ioo (A : ℝ) ((A : ℝ) + L))
        (ppLowerII' c k * V / Y ^ k) (ppUpperII' c k * V / Y ^ k)) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤ 3 * Y ^ (1 - ppKappa c))
    (hXone : 1 ≤ X) (hXj : 8 * ((ppOrder c : ℝ) + 1) * |j| / c ≤ X) (hXj' : 8 * |j| ≤ X)
    (I : Arithmetic.SummationInterval X) (M Y : ℕ) (hM1 : 1 ≤ M) (hY1 : 1 ≤ Y)
    (hYY₀ : Y₀ ≤ Y) (hYα : 2 / |α| ≤ (Y : ℝ) ^ (1 / 4 : ℝ))
    (hY16 : |α| * 16 ^ c ≤ (Y : ℝ) ^ ((ppOrder c : ℝ) - 1 / 4 - 4 * c))
    (hX16 : X ≤ 16 * (Y : ℝ) ^ 4)
    (hMY1 : X / 4 < (M : ℝ) * Y) (hMY2 : (M : ℝ) * Y < 2 * X)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Finset.Ico M (2 * M)) (hm₂ : m₂ ∈ Finset.Ico M (2 * M))
    (hne : m₁ ≠ m₂) :
    ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
        (fun m n => if m * n ∈ I.indices then ppPhase c α j (m * n) else 0) m₁ m₂‖ ≤
      3 * (Y : ℝ) ^ (1 - ppKappa c) := by
  set r := ppOrder c with hrdef
  have hc0 : 0 < c := by linarith
  have hX : 0 < X := by linarith
  have hαpos : 0 < |α| := abs_pos.mpr hα
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hYone : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  have hj := abs_le.mp (le_refl |j|)
  have hj8 : |j| ≤ X / 8 := by linarith
  have hm₁' := Finset.mem_Ico.mp hm₁
  have hm₂' := Finset.mem_Ico.mp hm₂
  have hm₁l : (M : ℝ) ≤ m₁ := by exact_mod_cast hm₁'.1
  have hm₁u : (m₁ : ℝ) < 2 * M := by exact_mod_cast hm₁'.2
  have hm₂l : (M : ℝ) ≤ m₂ := by exact_mod_cast hm₂'.1
  have hm₂u : (m₂ : ℝ) < 2 * M := by exact_mod_cast hm₂'.2
  have hne' : (m₁ : ℝ) ≠ m₂ := by exact_mod_cast hne
  set T := (Finset.Ico Y (2 * Y)).filter (fun n => m₁ * n ∈ I.indices ∧ m₂ * n ∈ I.indices)
    with hTdef
  have hcorr : Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
      (fun m n => if m * n ∈ I.indices then ppPhase c α j (m * n) else 0) m₁ m₂ =
      ∑ n ∈ T, ppPhase c α j (m₁ * n) * conj (ppPhase c α j (m₂ * n)) := by
    unfold Arithmetic.rowCorrelation
    rw [hTdef, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h1 : m₁ * n ∈ I.indices <;> by_cases h2 : m₂ * n ∈ I.indices <;> simp [h1, h2]
  rw [hcorr]
  have hpos3 : (0 : ℝ) ≤ 3 * (Y : ℝ) ^ (1 - ppKappa c) := by positivity
  by_cases hTne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, Finset.sum_empty, norm_zero]
    exact hpos3
  have hT : Set.OrdConnected (T : Set ℕ) := by
    constructor
    intro x hx y hy n hn
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hxI := Finset.mem_Ico.mp hx'.1
    have hyI := Finset.mem_Ico.mp hy'.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨le_trans hxI.1 hn.1, lt_of_le_of_lt hn.2 hyI.2⟩, ?_, ?_⟩
    · exact I.orderConnected.out hx'.2.1 hy'.2.1
        ⟨Nat.mul_le_mul_left m₁ hn.1, Nat.mul_le_mul_left m₁ hn.2⟩
    · exact I.orderConnected.out hx'.2.2 hy'.2.2
        ⟨Nat.mul_le_mul_left m₂ hn.1, Nat.mul_le_mul_left m₂ hn.2⟩
  set D : ℕ → ℝ → ℝ := fun k y => ppJet c α j m₁ k y - ppJet c α j m₂ k y with hDdef
  set a := T.min' hTne with hadef
  set b := T.max' hTne with hbdef
  set L : ℕ := b + 1 - a with hLdef
  have hLcast : (L : ℝ) = (b : ℝ) + 1 - a := pp_length_cast T hTne
  have haT := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem T hTne)).1
  have hbT := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem T hTne)).1
  have haY : (Y : ℝ) ≤ a := by exact_mod_cast haT.1
  have hbY : (b : ℝ) + 1 ≤ 2 * Y := by exact_mod_cast hbT.2
  have hsum : ∑ n ∈ T, ppPhase c α j (m₁ * n) * conj (ppPhase c α j (m₂ * n)) =
      intervalSum (a : ℤ) L (fun y : ℤ => e (D 0 (y : ℝ))) := by
    rw [← pp_sum_eq_intervalSum T hT hTne]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hDdef, ppPhase, ppJet_zero, Int.cast_natCast, Nat.cast_mul]
    rw [← e_neg, ← e_add]
    congr 1
  rw [hsum]
  have hAcast : ((a : ℤ) : ℝ) = (a : ℝ) := Int.cast_natCast a
  have hdomY : ∀ y ∈ Icc ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + L), (Y : ℝ) ≤ y ∧ y ≤ 2 * Y := by
    intro y hy
    rw [hAcast, hLcast] at hy
    constructor <;> linarith [hy.1, hy.2]
  -- the size `V`
  set V : ℝ := |α| * |(m₁ : ℝ) - m₂| * X ^ c / M with hVdef
  have hd1 : (1 : ℝ) ≤ |(m₁ : ℝ) - m₂| := pp_one_le_abs_sub hne
  have hd2 : |(m₁ : ℝ) - m₂| ≤ M := by
    rw [abs_le]; constructor <;> linarith
  have hXc : X ≤ X ^ c := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXone hc.le
  have hXcpos : 0 < X ^ c := Real.rpow_pos_of_pos hX c
  have hVlo : (Y : ℝ) ^ (3 / 4 : ℝ) < V := by
    have hstep1 : (Y : ℝ) ^ (3 / 4 : ℝ) ≤ |α| * Y / 2 := by
      have hsplit : (Y : ℝ) = (Y : ℝ) ^ (3 / 4 : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hYpos]; norm_num
      have h2 : 2 ≤ |α| * (Y : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ hαpos] at hYα; linarith
      have hY34 : 0 ≤ (Y : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hYpos.le _
      conv_rhs => rw [hsplit]
      nlinarith
    have hstep2 : |α| * Y / 2 < |α| * X / M := by
      rw [div_lt_div_iff₀ (by norm_num) hMpos]
      have := mul_lt_mul_of_pos_left hMY2 hαpos
      nlinarith
    have hstep3 : |α| * X / M ≤ V := by
      rw [hVdef]
      apply div_le_div_of_nonneg_right _ hMpos.le
      calc |α| * X = |α| * 1 * X := by ring
        _ ≤ |α| * |(m₁ : ℝ) - m₂| * X ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd1 hαpos.le) hXc hX.le (by positivity)
    linarith
  have hVhi : V ≤ (Y : ℝ) ^ ((r : ℝ) - 1 / 4) := by
    have hstep1 : V ≤ |α| * X ^ c := by
      rw [hVdef, div_le_iff₀ hMpos]
      have := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hαpos.le hXcpos.le)
      nlinarith
    have hstep2 : X ^ c ≤ 16 ^ c * (Y : ℝ) ^ (4 * c) := by
      calc X ^ c ≤ (16 * (Y : ℝ) ^ 4) ^ c := Real.rpow_le_rpow hX.le hX16 hc0.le
        _ = 16 ^ c * (Y : ℝ) ^ (4 * c) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hYpos.le]
          norm_num
    have hsplit : (Y : ℝ) ^ ((r : ℝ) - 1 / 4) =
        (Y : ℝ) ^ ((r : ℝ) - 1 / 4 - 4 * c) * (Y : ℝ) ^ (4 * c) := by
      rw [← Real.rpow_add hYpos]; ring_nf
    rw [hsplit]
    calc V ≤ |α| * X ^ c := hstep1
      _ ≤ |α| * (16 ^ c * (Y : ℝ) ^ (4 * c)) := mul_le_mul_of_nonneg_left hstep2 hαpos.le
      _ = (|α| * 16 ^ c) * (Y : ℝ) ^ (4 * c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hY16 (Real.rpow_nonneg hYpos.le _)
  have hLY : (L : ℝ) ≤ 2 * Y := by rw [hLcast]; linarith
  have hposμ : ∀ μ : ℝ, (M : ℝ) ≤ μ → ∀ y ∈ Icc ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + L),
      0 < μ * y + j := by
    intro μ hμ y hy
    have hyY := hdomY y hy
    have : (M : ℝ) * Y ≤ μ * y := mul_le_mul hμ hyY.1 hYpos.le (hMpos.le.trans hμ)
    linarith
  have hchain : DerivativeChainOn D (r + 1) ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + L) :=
    pp_chain_sub (ppJet_chain c α j m₁ (r + 1) (hposμ _ hm₁l))
      (ppJet_chain c α j m₂ (r + 1) (hposμ _ hm₂l))
  have hsigned : ∀ k, 1 ≤ k → k ≤ r + 1 →
      SignedBoundsOn (D k) (Ioo ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + L))
        (ppLowerII' c k * V / (Y : ℝ) ^ k) (ppUpperII' c k * V / (Y : ℝ) ^ k) := by
    intro k hk hkr
    have hkj : (k : ℝ) * |j| ≤ c * X / 8 := by
      have hk' : (k : ℝ) ≤ r + 1 := by exact_mod_cast hkr
      have h8 : 8 * ((r : ℝ) + 1) * |j| ≤ c * X := by
        rw [div_le_iff₀ hc0] at hXj; linarith
      have := mul_le_mul_of_nonneg_right hk' (abs_nonneg j)
      linarith
    have hMY1' : X ≤ 4 * ((M : ℝ) * Y) := by linarith
    have h := pp_diff_signedBounds (c := c) (α := α) (j := j) (X := X) (M := M) (Y := Y)
      (m₁ := m₁) (m₂ := m₂) k hk hc0 hX hMpos hYpos hMY1' hMY2.le hj8 hkj hm₁l hm₁u.le hm₂l
      hm₂u.le hne' (Ioo ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + L))
      (fun y hy => hdomY y (Ioo_subset_Icc_self hy))
    have hl : ppLowerII' c k * V / (Y : ℝ) ^ k = |fallingCoefficient c k| * ppLowerII c k *
        (|α| * |(m₁ : ℝ) - m₂| * X ^ c / M) / (Y : ℝ) ^ k := by rw [hVdef, ppLowerII']
    have hu : ppUpperII' c k * V / (Y : ℝ) ^ k = |fallingCoefficient c k| * ppUpperII c k *
        (|α| * |(m₁ : ℝ) - m₂| * X ^ c / M) / (Y : ℝ) ^ k := by rw [hVdef, ppUpperII']
    rw [hl, hu]
    exact h
  exact hjetY Y hYY₀ V (a : ℤ) L D hVlo hVhi hLY hchain hsigned

/-- Paper: `b:power-phase-single`, proof (Type II). -/
theorem pp_typeII {c : ℝ} (hc : 1 < c) (hnon : c ∉ Set.range (Int.cast : ℤ → ℝ)) (α j : ℝ)
    (hα : α ≠ 0) :
    ∀ᶠ X : ℝ in atTop, Arithmetic.TypeIIEstimate X (X ^ (1 / 4 : ℝ))
      (X ^ (-(ppKappa c / 16))) 4 (ppPhase c α j) := by
  set r := ppOrder c with hrdef
  have hr : 2 ≤ r := ppOrder_two_le c
  have hrc : 4 * c + 1 < (r : ℝ) := ppOrder_gt c
  set κ := ppKappa c with hκ
  have hκpos : 0 < κ := ppKappa_pos c
  have hκle : κ ≤ 1 / 1000 := ppKappa_le c
  have hαpos : 0 < |α| := abs_pos.mpr hα
  have hc0 : 0 < c := by linarith
  have hjet := pp_jet_estimate r hr (ppLowerII' c) (ppUpperII' c)
    (fun k _ => mul_pos (abs_pos.mpr (fallingCoefficient_ne_zero hnon k)) (ppLowerII_pos hc0 k))
    (fun k => mul_nonneg (abs_nonneg _) (ppUpperII_nonneg hc0 k))
  have hYa : ∀ᶠ Y : ℝ in atTop, 2 / |α| ≤ Y ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have hYb : ∀ᶠ Y : ℝ in atTop, |α| * 16 ^ c ≤ Y ^ ((r : ℝ) - 1 / 4 - 4 * c) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((hjet.and hYa).and hYb)
  have hjetAll := fun (Y' : ℝ) (h : Y₀ ≤ Y') => (hY₀ Y' h).1.1
  have hX1 : ∀ᶠ X : ℝ in atTop, 2 * |Y₀| ≤ X ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have hX2 : ∀ᶠ X : ℝ in atTop, 2 * X ^ (κ / 8) ≤ X ^ (1 / 4 : ℝ) :=
    pp_eventually_rpow_le 2 (by linarith)
  have hX3 : ∀ᶠ X : ℝ in atTop, 2 * X ^ (1 / 8 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
    pp_eventually_rpow_le 2 (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (8 * ((r : ℝ) + 1) * |j| / c), eventually_ge_atTop (8 * |j|),
    hX1, hX2, hX3] with X hXone hXj hXj' hX1 hX2 hX3
  intro I M Y hM1 hY1 hMU hYU hMY1 hMY2 a b ha
  have hX : 0 < X := by linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hYY₀ : Y₀ ≤ (Y : ℝ) := by
    have := le_abs_self Y₀; linarith
  obtain ⟨⟨_, hYα⟩, hY16⟩ := hY₀ Y hYY₀
  have hX16 : X ≤ 16 * (Y : ℝ) ^ 4 := by
    have h4 : (X ^ (1 / 4 : ℝ)) ^ 4 = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
    have hlt : X ^ (1 / 4 : ℝ) ≤ 2 * Y := by linarith
    calc X = (X ^ (1 / 4 : ℝ)) ^ 4 := h4.symm
      _ ≤ (2 * (Y : ℝ)) ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hX.le _) hlt 4
      _ = 16 * (Y : ℝ) ^ 4 := by ring
  set K : ℕ → ℕ → ℂ := fun m n => if m * n ∈ I.indices then ppPhase c α j (m * n) else 0
    with hK
  have hKn : ∀ m n, ‖K m n‖ ≤ 1 := by
    intro m n
    simp only [hK]
    split_ifs
    · rw [norm_ppPhase]
    · simp
  have hcard : ((Finset.Ico Y (2 * Y)).card : ℝ) = Y := by
    rw [Nat.card_Ico]; congr 1; omega
  have hcardM : ((Finset.Ico M (2 * M)).card : ℝ) = M := by
    rw [Nat.card_Ico]; congr 1; omega
  have hall : ∀ m₁ m₂, ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y)) K m₁ m₂‖ ≤ Y := by
    intro m₁ m₂
    unfold Arithmetic.rowCorrelation
    rw [← hcard]
    apply pp_norm_sum_le_card
    intro n
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hKn m₁ n) (hKn m₂ n) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hoff : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), m₁ ≠ m₂ →
      ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y)) K m₁ m₂‖ ≤ 3 * (Y : ℝ) ^ (1 - κ) :=
    fun m₁ hm₁ m₂ hm₂ hne => pp_typeII_correlation hc α j hα hjetAll hXone hXj hXj' I M Y hM1
      hY1 hYY₀ hYα hY16 hX16 hMY1 hMY2 hm₁ hm₂ hne
  have hY3 : (0 : ℝ) ≤ 3 * (Y : ℝ) ^ (1 - κ) := by positivity
  have hrow : ∀ m₁ ∈ Finset.Ico M (2 * M),
      ∑ m₂ ∈ Finset.Ico M (2 * M), ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y)) K m₁ m₂‖ ≤
        Y + M * (3 * (Y : ℝ) ^ (1 - κ)) := by
    intro m₁ hm₁
    calc ∑ m₂ ∈ Finset.Ico M (2 * M), ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y)) K m₁ m₂‖
        ≤ ∑ m₂ ∈ Finset.Ico M (2 * M), ((if m₂ = m₁ then (Y : ℝ) else 0) +
            3 * (Y : ℝ) ^ (1 - κ)) := by
          apply Finset.sum_le_sum
          intro m₂ hm₂
          by_cases h : m₂ = m₁
          · simp only [h, ↓reduceIte]
            have := hall m₁ m₁
            linarith
          · simp only [h, ↓reduceIte, zero_add]
            exact hoff m₁ hm₁ m₂ hm₂ (Ne.symm h)
      _ = Y + M * (3 * (Y : ℝ) ^ (1 - κ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.Ico M (2 * M)) m₁,
            Finset.sum_const, nsmul_eq_mul, hcardM]
          simp only [hm₁, ↓reduceIte]
  set E : ℝ := X ^ (-(κ / 16)) with hE
  have hE2 : E ^ 2 = X ^ (-(κ / 8)) := by
    rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul hX.le]; ring_nf
  have hXk8 : 0 < X ^ (κ / 8) := Real.rpow_pos_of_pos hX _
  have hMk : X ^ (κ / 8) ≤ M := by linarith
  have hY8 : X ^ (1 / 8 : ℝ) ≤ Y := by linarith
  have hMone : 1 ≤ (M : ℝ) * X ^ (-(κ / 8)) := by
    rw [Real.rpow_neg hX.le, ← div_eq_mul_inv, le_div_iff₀ hXk8, one_mul]
    exact hMk
  have hYpow : (Y : ℝ) ^ (1 - κ) ≤ Y * X ^ (-(κ / 8)) := by
    rw [sub_eq_add_neg, Real.rpow_add hYpos, Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ hYpos.le
    calc (Y : ℝ) ^ (-κ) ≤ (X ^ (1 / 8 : ℝ)) ^ (-κ) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX _) hY8 (by linarith)
      _ = X ^ (-(κ / 8)) := by rw [← Real.rpow_mul hX.le]; ring_nf
  have htotal : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y)) K m₁ m₂‖ ≤ 4 * (M : ℝ) ^ 2 * Y * E ^ 2 := by
    calc ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
        ‖Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y)) K m₁ m₂‖
        ≤ ∑ _m₁ ∈ Finset.Ico M (2 * M), ((Y : ℝ) + M * (3 * (Y : ℝ) ^ (1 - κ))) :=
          Finset.sum_le_sum hrow
      _ = (M : ℝ) * Y + 3 * (M : ℝ) ^ 2 * (Y : ℝ) ^ (1 - κ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardM]; ring
      _ ≤ (M : ℝ) * Y * ((M : ℝ) * X ^ (-(κ / 8))) +
            3 * (M : ℝ) ^ 2 * (Y * X ^ (-(κ / 8))) := by
          apply add_le_add
          · exact le_mul_of_one_le_right (by positivity) hMone
          · exact mul_le_mul_of_nonneg_left hYpow (by positivity)
      _ = 4 * (M : ℝ) ^ 2 * Y * E ^ 2 := by rw [hE2]; ring
  unfold Arithmetic.typeIISum
  exact Arithmetic.bilinear_l2_normalization (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y)) K a b
    4 M Y E (by norm_num) hMpos.le hYpos.le (Real.rpow_nonneg hX.le _) ha htotal

end GelfondSarnak.Supplements
