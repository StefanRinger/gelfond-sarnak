import GelfondSarnak.Supplements.Statements
import GelfondSarnak.Power.LargeAmplitudeOriginalInterval
import GelfondSarnak.Power.PowerJet

/-!
# Paper: `b:power-phase-single`, the derivative estimate

The derivative estimate used in the proof of `b:power-phase-single` (the estimate "established in
the proof of `b:sp-count`"): if a phase has derivatives through order `r + 1` of fixed sign and
size comparable to `V Y^{-k}`, with `Y^{3/4} < V ≤ Y^{r - 1/4}`, then the exponential sum over any
integer interval of length at most `2Y` is `≤ 3 Y^{1-κ}`, `κ = largeDerivativeKappa r`. This is a
repackaging of `PowerTransfer.eventual_largeDerivative_all_orders`: the derivative order is chosen
from `V`, monotonicity comes from the next derivative.

Also: sums over order-connected finite sets of naturals as `intervalSum`, and the jet of
`y ↦ α (μ y + j)^c`.
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped BigOperators

namespace GelfondSarnak.Supplements

open PowerTransfer

/-! ## Signed bounds and monotonicity -/

/-- Signed bounds may be weakened. -/
theorem pp_signedBounds_weaken {f : ℝ → ℝ} {s : Set ℝ} {lo up lo' up' : ℝ}
    (h : SignedBoundsOn f s lo up) (hlo : lo' ≤ lo) (hup : up ≤ up') :
    SignedBoundsOn f s lo' up' := by
  rcases h with h | h
  · left
    intro x hx
    exact ⟨hlo.trans (h x hx).1, (h x hx).2.trans hup⟩
  · right
    intro x hx
    exact ⟨(neg_le_neg hup).trans (h x hx).1, (h x hx).2.trans (neg_le_neg hlo)⟩

/-- A derivative of fixed sign gives monotonicity in one direction. -/
theorem pp_monotone_of_signedBounds {F : ℕ → ℝ → ℝ} {k : ℕ} {a b lo up : ℝ}
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt (F k) (F (k + 1) x) x)
    (hb : SignedBoundsOn (F (k + 1)) (Ioo a b) lo up) (hlo : 0 ≤ lo) :
    MonotoneOn (F k) (Ioo a b) ∨ AntitoneOn (F k) (Ioo a b) := by
  have hcont : ContinuousOn (F k) (Ioo a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (F k) (interior (Ioo a b)) := by
    rw [interior_Ioo]
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  rcases hb with hb | hb
  · left
    apply monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont hdiff
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hderiv x hx).deriv]
    linarith [(hb x hx).1]
  · right
    apply antitoneOn_of_deriv_nonpos (convex_Ioo a b) hcont hdiff
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hderiv x hx).deriv]
    linarith [(hb x hx).2]

/-! ## The derivative estimate -/

/-- Paper: `b:power-phase-single`, proof (the derivative estimate of `b:sp-count`). Fix `r ≥ 2`
and constants `ℓ k > 0`, `u k ≥ 0`. For large `Y`, every phase `F 0` on an integer interval
`[A, A + L)`, `L ≤ 2Y`, whose derivatives of orders `1, …, r + 1` have fixed signs and sizes
between `ℓ k V / Y^k` and `u k V / Y^k`, with `Y^{3/4} < V ≤ Y^{r - 1/4}`, satisfies
`|∑ e(F 0 (y))| ≤ 3 Y^{1 - κ}`, `κ = largeDerivativeKappa r`. -/
theorem pp_jet_estimate (r : ℕ) (hr : 2 ≤ r) (ℓ u : ℕ → ℝ) (hℓ : ∀ k ≤ r + 1, 0 < ℓ k)
    (hu : ∀ k, 0 ≤ u k) :
    ∀ᶠ Y : ℝ in atTop, ∀ (V : ℝ) (A : ℤ) (L : ℕ) (F : ℕ → ℝ → ℝ),
      Y ^ (3 / 4 : ℝ) < V → V ≤ Y ^ ((r : ℝ) - 1 / 4) → (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (r + 1) A ((A : ℝ) + L) →
      (∀ k, 1 ≤ k → k ≤ r + 1 → SignedBoundsOn (F k) (Ioo (A : ℝ) ((A : ℝ) + L))
        (ℓ k * V / Y ^ k) (u k * V / Y ^ k)) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤ 3 * Y ^ (1 - largeDerivativeKappa r) := by
  set C : ℝ := ∑ k ∈ Finset.range (r + 2), u k with hCdef
  have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ => hu k)
  have huC : ∀ k ≤ r + 1, u k ≤ C := by
    intro k hk
    exact Finset.single_le_sum (fun i _ => hu i) (Finset.mem_range.mpr (by omega))
  have hℓev : ∀ᶠ Y : ℝ in atTop, ∀ k ∈ Finset.range (r + 2), Y ^ (-(1 / 100 : ℝ)) < ℓ k := by
    apply (eventually_all_finset (Finset.range (r + 2))).mpr
    intro k hk
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually
      (gt_mem_nhds (hℓ k (by have := Finset.mem_range.mp hk; omega)))
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventual_largeDerivative_all_orders r C hC, hℓev]
    with Y hY hlarge hℓY
  intro V A L F hVlo hVhi hL hF hb
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hVpos : 0 < V := (Real.rpow_pos_of_pos hYpos _).trans hVlo
  set w : ℝ := Real.log V / Real.log Y with hw
  have hYw : Y ^ w = V := by
    rw [Real.rpow_def_of_pos hYpos, hw, mul_div_cancel₀ _ hlogY.ne', Real.exp_log hVpos]
  have hw34 : 3 / 4 < w := by
    have h := hVlo
    rw [← hYw] at h
    exact (Real.rpow_lt_rpow_left_iff hY).mp h
  have hwr : w ≤ (r : ℝ) - 1 / 4 := by
    have h := hVhi
    rw [← hYw] at h
    exact (Real.rpow_le_rpow_left_iff hY).mp h
  set k : ℕ := ⌈w + 1 / 4⌉₊ with hk
  have hk2 : 1 < k := Nat.lt_ceil.mpr (by push_cast; linarith)
  have hkr : k ≤ r := Nat.ceil_le.mpr (by linarith)
  have hkw : w + 1 / 4 ≤ (k : ℝ) := Nat.le_ceil _
  have hkw' : (k : ℝ) < w + 1 / 4 + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hnr : n + 1 ≤ r := by omega
  set alpha : ℝ := (k : ℝ) - w with halpha
  have hVY : ∀ t : ℝ, t * V / Y ^ k = t * Y ^ (-alpha) := by
    intro t
    rw [halpha, neg_sub, Real.rpow_sub hYpos, hYw, Real.rpow_natCast]
    ring
  have hsigned : SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
      (1 * Y ^ (-alpha - 1 / 100)) (1 * C * Y ^ (-alpha)) := by
    have h := hb (n + 1) (by omega) (by omega)
    rw [← hn, hVY, hVY] at h
    rw [← hn]
    apply pp_signedBounds_weaken h
    · rw [one_mul, sub_eq_add_neg, Real.rpow_add hYpos, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hℓY k (Finset.mem_range.mpr (by omega))).le (Real.rpow_nonneg hYpos.le _)
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_right (huC k (by omega)) (Real.rpow_nonneg hYpos.le _)
  have hmono : MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
      AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) := by
    apply pp_monotone_of_signedBounds (fun x hx => hF.derivative (n + 1) (by omega) x hx)
      (hb (n + 2) (by omega) (by omega))
    exact div_nonneg (mul_nonneg (hℓ (n + 2) (by omega)).le hVpos.le) (by positivity)
  have hamp : (1 : ℝ) ≤ Y ^ (4 * largeDerivativeKappa r) := by
    apply Real.one_le_rpow hY.le
    unfold largeDerivativeKappa
    positivity
  exact hlarge n hn1 hnr alpha 1 A L F (by linarith) (by linarith) le_rfl hamp hL
    (hF.mono_order (by omega)) hsigned hmono

/-! ## Sums over order-connected sets of naturals -/

/-- A nonempty order-connected finite set of naturals is the interval between its extrema. -/
theorem pp_finset_eq_Icc (S : Finset ℕ) (hS : Set.OrdConnected (S : Set ℕ)) (hne : S.Nonempty) :
    S = Finset.Icc (S.min' hne) (S.max' hne) := by
  apply Finset.Subset.antisymm
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
  · intro n hn
    exact hS.out (Finset.min'_mem S hne) (Finset.max'_mem S hne) (Finset.mem_Icc.mp hn)

/-- The sum over a nonempty order-connected finite set of naturals is an `intervalSum` starting
at its minimum, of length `max + 1 - min`. -/
theorem pp_sum_eq_intervalSum (S : Finset ℕ) (hS : Set.OrdConnected (S : Set ℕ))
    (hne : S.Nonempty) (V : ℤ → ℂ) :
    ∑ n ∈ S, V (n : ℤ) =
      intervalSum (S.min' hne : ℤ) (S.max' hne + 1 - S.min' hne) V := by
  conv_lhs => rw [pp_finset_eq_Icc S hS hne, ← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sum_range]
  unfold intervalSum
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  rfl

/-- The real length of the interval of `pp_sum_eq_intervalSum`. -/
theorem pp_length_cast (S : Finset ℕ) (hne : S.Nonempty) :
    ((S.max' hne + 1 - S.min' hne : ℕ) : ℝ) = (S.max' hne : ℝ) + 1 - (S.min' hne : ℝ) := by
  have h : S.min' hne ≤ S.max' hne + 1 :=
    (Finset.min'_le S _ (Finset.max'_mem S hne)).trans (Nat.le_succ _)
  rw [Nat.cast_sub h]
  push_cast
  ring

/-- The number of naturals in `[X, 2X)` is at most `X + 1`. -/
theorem pp_card_le {X : ℝ} (hX : 0 ≤ X) (I : Arithmetic.SummationInterval X) :
    (I.indices.card : ℝ) ≤ X + 1 := by
  by_cases hne : I.indices.Nonempty
  · have hcard : I.indices.card = I.indices.max' hne + 1 - I.indices.min' hne := by
      conv_lhs => rw [pp_finset_eq_Icc I.indices I.orderConnected hne]
      rw [Nat.card_Icc]
    rw [hcard, pp_length_cast]
    have h1 := I.lower _ (Finset.min'_mem _ hne)
    have h2 := I.upper _ (Finset.max'_mem _ hne)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

/-! ## The jet of `α (μ y + j)^c` -/

/-- The derivative jet of `y ↦ α (μ y + j)^c`: `α μ^k (c)_k (μ y + j)^{c - k}`. -/
def ppJet (c α j μ : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  α * μ ^ k * fallingCoefficient c k * (μ * y + j) ^ (c - k)

theorem ppJet_zero (c α j μ y : ℝ) : ppJet c α j μ 0 y = α * (μ * y + j) ^ c := by
  simp [ppJet, fallingCoefficient]

theorem ppJet_hasDerivAt (c α j μ : ℝ) (k : ℕ) {y : ℝ} (hpos : 0 < μ * y + j) :
    HasDerivAt (ppJet c α j μ k) (ppJet c α j μ (k + 1) y) y := by
  have hlin : HasDerivAt (fun x : ℝ => μ * x + j) μ y := by
    simpa using ((hasDerivAt_id y).const_mul μ).add_const j
  have hd := (hlin.rpow_const (p := c - k) (Or.inl hpos.ne')).const_mul
    (α * μ ^ k * fallingCoefficient c k)
  have he : c - ((k + 1 : ℕ) : ℝ) = c - k - 1 := by push_cast; ring
  have hfun : ppJet c α j μ k =
      fun x => α * μ ^ k * fallingCoefficient c k * (μ * x + j) ^ (c - k) := rfl
  rw [hfun]
  convert hd using 1
  rw [ppJet, fallingCoefficient_succ, he, pow_succ]
  ring

/-- The jet is a derivative chain wherever `μ y + j > 0`. -/
theorem ppJet_chain (c α j μ : ℝ) (r : ℕ) {a b : ℝ}
    (hpos : ∀ y ∈ Icc a b, 0 < μ * y + j) : DerivativeChainOn (ppJet c α j μ) r a b := by
  constructor
  · intro k _ y hy
    exact (ppJet_hasDerivAt c α j μ k (hpos y hy)).continuousAt.continuousWithinAt
  · intro k _ y hy
    exact ppJet_hasDerivAt c α j μ k (hpos y (Ioo_subset_Icc_self hy))

/-- The difference of two derivative chains is a derivative chain. -/
theorem pp_chain_sub {F G : ℕ → ℝ → ℝ} {r : ℕ} {a b : ℝ} (hF : DerivativeChainOn F r a b)
    (hG : DerivativeChainOn G r a b) : DerivativeChainOn (fun k y => F k y - G k y) r a b := by
  constructor
  · intro k hk
    exact (hF.continuous k hk).sub (hG.continuous k hk)
  · intro k hk x hx
    exact (hF.derivative k hk x hx).sub (hG.derivative k hk x hx)

/-- Two-sided bounds for the jet when `μ y + j` lies in `[X/2, 4X]`. -/
theorem ppJet_signedBounds (c α j μ X : ℝ) (k : ℕ) (hμ : 0 ≤ μ) (hX : 0 < X) (s : Set ℝ)
    (hbox : ∀ y ∈ s, X / 2 ≤ μ * y + j ∧ μ * y + j ≤ 4 * X) :
    SignedBoundsOn (ppJet c α j μ k) s
      (|α| * μ ^ k * powerDerivativeLower c k * X ^ (c - k))
      (|α| * μ ^ k * powerDerivativeUpper c k * X ^ (c - k)) := by
  have hrew : ∀ y, ppJet c α j μ k y =
      (α * fallingCoefficient c k) * (μ ^ k * (μ * y + j) ^ (c - k)) := by
    intro y; unfold ppJet; ring
  have hlow : ∀ y ∈ s, |α * fallingCoefficient c k| * (μ ^ k * (min ((1 / 2 : ℝ) ^ (c - k))
      ((4 : ℝ) ^ (c - k)) * X ^ (c - k))) ≤
      |α * fallingCoefficient c k| * (μ ^ k * (μ * y + j) ^ (c - k)) := by
    intro y hy
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (rpow_in_box_lower hX (hbox y hy).1 (hbox y hy).2 _) (pow_nonneg hμ k)) (abs_nonneg _)
  have hup : ∀ y ∈ s, |α * fallingCoefficient c k| * (μ ^ k * (μ * y + j) ^ (c - k)) ≤
      |α * fallingCoefficient c k| * (μ ^ k * (max ((1 / 2 : ℝ) ^ (c - k))
      ((4 : ℝ) ^ (c - k)) * X ^ (c - k))) := by
    intro y hy
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (rpow_in_box_bound hX (hbox y hy).1 (hbox y hy).2 _) (pow_nonneg hμ k)) (abs_nonneg _)
  have heqL : |α| * μ ^ k * powerDerivativeLower c k * X ^ (c - k) =
      |α * fallingCoefficient c k| * (μ ^ k * (min ((1 / 2 : ℝ) ^ (c - k))
      ((4 : ℝ) ^ (c - k)) * X ^ (c - k))) := by
    unfold powerDerivativeLower; rw [abs_mul]; ring
  have heqU : |α| * μ ^ k * powerDerivativeUpper c k * X ^ (c - k) =
      |α * fallingCoefficient c k| * (μ ^ k * (max ((1 / 2 : ℝ) ^ (c - k))
      ((4 : ℝ) ^ (c - k)) * X ^ (c - k))) := by
    unfold powerDerivativeUpper; rw [abs_mul]; ring
  rw [heqL, heqU]
  have hpos : ∀ y ∈ s, 0 ≤ μ ^ k * (μ * y + j) ^ (c - k) := fun y hy =>
    mul_nonneg (pow_nonneg hμ k) (Real.rpow_nonneg (by linarith [(hbox y hy).1]) _)
  by_cases hcoef : 0 ≤ α * fallingCoefficient c k
  · left
    have habs : |α * fallingCoefficient c k| = α * fallingCoefficient c k := abs_of_nonneg hcoef
    intro y hy
    have h1 := hlow y hy
    have h2 := hup y hy
    rw [habs] at h1 h2
    rw [hrew y, habs]
    exact ⟨h1, h2⟩
  · right
    have habs : |α * fallingCoefficient c k| = -(α * fallingCoefficient c k) :=
      abs_of_neg (lt_of_not_ge hcoef)
    intro y hy
    have h1 := hlow y hy
    have h2 := hup y hy
    rw [habs] at h1 h2
    rw [hrew y, habs]
    constructor <;> linarith

end GelfondSarnak.Supplements
