import GelfondSarnak.AutomaticOrbits.NormalPositionsIrrational
import GelfondSarnak.Power.OriginalShiftedPowerCounting
import GelfondSarnak.Power.OriginalTaylorErrors
import GelfondSarnak.Power.PolynomialModels
import GelfondSarnak.Power.LevelCounting

/-!
# Positions for power inputs

Paper: proof of `b:automatic-normality`, necessity: "For powers use Lemma `b:power-phase-single`
at each fixed `j` and each fixed nonzero frequency, for integers and primes. The mean of
`|I(n)|/l` on the interval tends to `1/R`; consequently at least `1/(4R)` of those starts have
ratio at least `1/(2R)`. There are only `l^{O(1)}` possible sets `I(n)`, after discarding an
`o(1)` proportion for a power input. Indeed a power on a fixed word is its Taylor polynomial in
`j` of degree `⌊c⌋` with error `O_l(X^{c-⌊c⌋-1})`."

* The equidistribution of `F(n+j)/R` at each fixed `j` (integers and primes) is the
  `Supplements.PowerResidueArcsStatement` (`b:power-phase-cylinders`, power case with fixed `R`); this is
  the only hypothesis.
* The starts near a floor boundary are discarded with the proved power-saving count
  `PowerTransfer.eventually_original_shifted_power_near_integer_count` (instead of the paper's
  `ε`-neighbourhood argument; this is stronger). Outside them the residue word is that of the
  Taylor polynomial (`normal_power_word_mem`, after the private
  `PowerTransfer.power_word_outside_polyFamily_near_integer`,
  `Power/PowerNormalityCriterion.lean`).

Main result: `normPositionsPower_of : Supplements.PowerResidueArcsStatement → NormPositionsPowerStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology Polynomial
open GelfondSarnak.Targets
open scoped BigOperators

theorem mem_normalHitSet {R l : ℕ} (w : Fin l → ZMod R) (c : ZMod R) (j : Fin l) :
    j ∈ normalHitSet w c ↔ w j = c := by
  simp [normalHitSet]

/-- Paper: proof of `b:automatic-normality`: if every position `j` is hit on at least
`#W/R − e` starts of `W`, then at least `#W/(2R) − e` starts have `≥ l/(2R)` hits. -/
theorem normal_good_count_of_hits {l : ℕ} (hl : 0 < l) {R : ℝ} (hR : 0 < R) (W : Finset ℕ)
    (hits : ℕ → Finset (Fin l)) (e : ℝ)
    (hj : ∀ j : Fin l, (W.card : ℝ) / R - e ≤ ((W.filter fun n => j ∈ hits n).card : ℝ)) :
    (W.card : ℝ) / (2 * R) - e ≤
      ((W.filter fun n => (l : ℝ) ≤ 2 * R * ((hits n).card : ℝ)).card : ℝ) := by
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  set good := W.filter fun n => (l : ℝ) ≤ 2 * R * ((hits n).card : ℝ) with hgood
  have hsum : ∑ n ∈ W, ((hits n).card : ℝ) =
      ∑ j : Fin l, ((W.filter fun n => j ∈ hits n).card : ℝ) := by
    have h1 : ∀ n ∈ W, ((hits n).card : ℝ) = ∑ j : Fin l, if j ∈ hits n then (1 : ℝ) else 0 := by
      intro n _
      rw [Finset.sum_boole]
      congr 2
      ext j; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_boole]
  have hlow : (l : ℝ) * ((W.card : ℝ) / R - e) ≤ ∑ n ∈ W, ((hits n).card : ℝ) := by
    rw [hsum]
    calc (l : ℝ) * ((W.card : ℝ) / R - e) = ∑ _j : Fin l, ((W.card : ℝ) / R - e) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hj j
  have hup : ∑ n ∈ W, ((hits n).card : ℝ) ≤
      (l : ℝ) * (good.card : ℝ) + (l : ℝ) / (2 * R) * (W.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not W
      (fun n => (l : ℝ) ≤ 2 * R * ((hits n).card : ℝ))]
    apply add_le_add
    · calc _ ≤ ∑ n ∈ good, (l : ℝ) := by
            apply Finset.sum_le_sum
            intro n _
            have : (hits n).card ≤ l := by
              simpa using Finset.card_le_univ (hits n)
            exact_mod_cast this
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    · calc _ ≤ ∑ n ∈ W.filter (fun n => ¬ (l : ℝ) ≤ 2 * R * ((hits n).card : ℝ)),
            (l : ℝ) / (2 * R) := by
            apply Finset.sum_le_sum
            intro n hn
            have h := (Finset.mem_filter.mp hn).2
            push Not at h
            rw [le_div_iff₀ (by positivity)]
            linarith
        _ ≤ ∑ n ∈ W, (l : ℝ) / (2 * R) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h := hlow.trans hup
  have hfinal : (l : ℝ) * ((W.card : ℝ) / (2 * R) - e) ≤ (l : ℝ) * (good.card : ℝ) := by
    have : (l : ℝ) * ((W.card : ℝ) / R - e) - (l : ℝ) / (2 * R) * (W.card : ℝ) =
        (l : ℝ) * ((W.card : ℝ) / (2 * R) - e) := by field_simp; ring
    linarith
  exact le_of_mul_le_mul_left hfinal hlr

/-- Paper: proof of `b:automatic-normality`: away from the floor boundaries the residue word of
a power input is that of its Taylor polynomial of degree `⌊c⌋` (after the private
`PowerTransfer.power_word_outside_polyFamily_near_integer`). -/
theorem normal_power_word_mem (scale c : ℝ) (hscale : 0 < scale) (hc : 1 < c)
    (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) (R : ℕ) [NeZero R] (l n : ℕ) {Y τ : ℝ} (hY : 0 < Y)
    (hlY : (l : ℝ) ≤ Y / 2)
    (hrem : scale * PowerTransfer.taylorRemainderConstant c ⌊c⌋₊ * (l : ℝ) ^ (⌊c⌋₊ + 1) *
      Y ^ (c - (⌊c⌋₊ + 1 : ℕ)) ≤ Y ^ (-τ))
    (hlo : Y ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 3 * Y)
    (hfar : ∀ j : Fin l, Y ^ (-τ) < circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c)) :
    normalResidueWord (.power scale c hscale hc hnot) R l n ∈
      Transfer.polynomialResidueWordFinset R ⌊c⌋₊ l := by
  set d := ⌊c⌋₊ with hd
  set Q : Polynomial ℝ := Polynomial.C scale * PowerTransfer.powerTaylorPolynomial c d (n : ℝ)
    with hQ
  have hQdeg : Q.natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (PowerTransfer.powerTaylorPolynomial_natDegree_le c d (n : ℝ))
  rw [Transfer.mem_polynomialResidueWordFinset]
  refine ⟨Q, hQdeg, fun j => ?_⟩
  -- the floors agree
  have hCnn := PowerTransfer.taylorRemainderConstant_nonneg c d
  have hjsize : |(j.val : ℝ)| ≤ Y / 2 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have : (j.val : ℝ) ≤ l := by exact_mod_cast j.isLt.le
    linarith
  have htay := PowerTransfer.powerTaylor_remainder_bound (c := c) (Y := Y) (x := (n : ℝ))
    (z := (j.val : ℝ)) d hY hlo hhi hjsize
  have hpowLe : |(j.val : ℝ)| ^ (d + 1) ≤ (l : ℝ) ^ (d + 1) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast j.isLt.le) (d + 1)
  have hQeval : Q.eval (j.val : ℝ) = scale * PowerTransfer.powerTaylor c d (n : ℝ) (j.val : ℝ) := by
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_C, PowerTransfer.powerTaylorPolynomial_eval]
  have hremBound : |scale * ((n : ℝ) + (j.val : ℝ)) ^ c - Q.eval (j.val : ℝ)| ≤ Y ^ (-τ) := by
    rw [hQeval, ← mul_sub, abs_mul, abs_of_pos hscale]
    calc scale * |((n : ℝ) + (j.val : ℝ)) ^ c - PowerTransfer.powerTaylor c d (n : ℝ) (j.val : ℝ)|
        ≤ scale * (PowerTransfer.taylorRemainderConstant c d * Y ^ (c - (d + 1 : ℕ)) *
            |(j.val : ℝ)| ^ (d + 1)) := mul_le_mul_of_nonneg_left htay hscale.le
      _ ≤ scale * (PowerTransfer.taylorRemainderConstant c d * Y ^ (c - (d + 1 : ℕ)) *
            (l : ℝ) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpowLe (mul_nonneg hCnn (Real.rpow_nonneg hY.le _)))
            hscale.le
      _ = scale * PowerTransfer.taylorRemainderConstant c d * (l : ℝ) ^ (d + 1) *
            Y ^ (c - (d + 1 : ℕ)) := by ring
      _ ≤ Y ^ (-τ) := hrem
  have hfloor : Int.floor (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) =
      Int.floor (Q.eval (j.val : ℝ)) := by
    by_contra hne
    have := PowerTransfer.circleNorm_le_of_floor_ne hne
    linarith [hfar j]
  show ((Int.floor (Q.eval (j.val : ℝ)) : ℤ) : ZMod R) =
    ((Int.floor (scale * Real.rpow ((n + j.val : ℕ) : ℝ) c) : ℤ) : ZMod R)
  rw [← hfloor]
  congr 3
  push_cast
  rfl

/-- Paper: proof of `b:automatic-normality`: the starts with some `F(n+j)` within `Y^{-τ}` of an
integer (`Y = uX`) are a power-saving minority, and the Taylor remainder is below `Y^{-τ}`.
Input: `PowerTransfer.eventually_original_shifted_power_near_integer_count`. -/
theorem normal_power_exceptions (scale c : ℝ) (hscale : 0 < scale) (hc : 1 < c)
    (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv32 : v ≤ 3 / 2 * u)
    (l : ℕ) :
    ∃ τ θ K : ℝ, 0 < θ ∧ 0 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
      ((((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n : ℕ => ∃ j : Fin l,
          circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ (u * X) ^ (-τ)).card : ℕ) : ℝ) ≤
        K * (u * X) ^ (1 - θ) ∧
      (l : ℝ) ≤ u * X / 2 ∧
      scale * PowerTransfer.taylorRemainderConstant c ⌊c⌋₊ * (l : ℝ) ^ (⌊c⌋₊ + 1) *
        (u * X) ^ (c - (⌊c⌋₊ + 1 : ℕ)) ≤ (u * X) ^ (-τ) := by
  set d := ⌊c⌋₊ with hd
  have hcd : c < (d : ℝ) + 1 := Nat.lt_floor_add_one c
  have hdc : (d : ℝ) ≤ c := Nat.floor_le (by linarith)
  set δc := (d : ℝ) + 1 - c with hδc
  have hδc0 : 0 < δc := by rw [hδc]; linarith
  have hδc1 : δc ≤ 1 := by rw [hδc]; linarith
  set ε₁ := δc / (4 * ((d : ℝ) + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ < 1 := by
    rw [hε₁, div_lt_one (by positivity)]; nlinarith
  set g := δc / 4 with hg
  have hg0 : 0 < g := by positivity
  set r := d + 3 with hr
  have hnonint : c ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, hz⟩; exact hnot z hz.symm
  have hbudget : c - ((d + 1 : ℕ) : ℝ) + ε₁ * ((d + 1 : ℕ) : ℝ) + g < 0 := by
    have : ε₁ * ((d : ℝ) + 1) = δc / 4 := by rw [hε₁]; field_simp
    push_cast
    rw [this, hg]; rw [hδc]; linarith
  have hdeg : c * 1 < (r : ℝ) - 1 := by rw [hr]; push_cast; linarith
  have hκ : 0 < PowerTransfer.largeDerivativeKappa r := by
    unfold PowerTransfer.largeDerivativeKappa; positivity
  set τ := min g (PowerTransfer.largeDerivativeKappa r / 200) with hτ
  have hτ0 : 0 < τ := lt_min hg0 (by positivity)
  have hτκ : τ < PowerTransfer.largeDerivativeKappa r / 100 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hτg : τ ≤ g := min_le_left _ _
  set θ := τ / (4 * (r : ℝ)) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨C', hC'⟩ : ∃ C', C' = PowerTransfer.originalShiftedPowerCountConstant c r := ⟨_, rfl⟩
  have hC'0 : 0 < C' := hC' ▸ PowerTransfer.originalShiftedPowerCountConstant_pos c r
  refine ⟨τ, θ, l * C', hθ0, by positivity, ?_⟩
  have hnear := PowerTransfer.eventually_original_shifted_power_near_integer_count
    (rhoUpper := 1) hc hnonint hscale hε₁1 hg0 r (by omega) (by omega) hdeg (by
      have := hbudget; push_cast at this ⊢; linarith)
  have hYtend : Tendsto (fun X : ℝ => u * X) atTop atTop := tendsto_id.const_mul_atTop hu
  -- the Taylor remainder is eventually below `Y^{-τ}`
  set KT := scale * PowerTransfer.taylorRemainderConstant c d * (l : ℝ) ^ (d + 1) with hKT
  have hKT0 : 0 ≤ KT := by
    have := PowerTransfer.taylorRemainderConstant_nonneg c d; positivity
  have hexpo : c - ((d + 1 : ℕ) : ℝ) + τ < 0 := by
    push_cast; have : τ ≤ δc / 4 := hτg; rw [hδc] at this; linarith
  have htaylor : ∀ᶠ Y : ℝ in atTop, KT * Y ^ (c - ((d + 1 : ℕ) : ℝ)) ≤ Y ^ (-τ) := by
    have hlim : Tendsto (fun Y : ℝ => KT * Y ^ (c - ((d + 1 : ℕ) : ℝ) + τ)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := -(c - ((d + 1 : ℕ) : ℝ) + τ)) (by linarith))
      simp only [neg_neg] at this
      simpa using this.const_mul KT
    filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_gt_atTop (0 : ℝ)] with Y hY hY0
    have hsplit : Y ^ (c - ((d + 1 : ℕ) : ℝ)) =
        Y ^ (c - ((d + 1 : ℕ) : ℝ) + τ) * Y ^ (-τ) := by
      rw [← Real.rpow_add hY0]; ring_nf
    rw [hsplit, ← mul_assoc]
    calc KT * Y ^ (c - ((d + 1 : ℕ) : ℝ) + τ) * Y ^ (-τ) ≤ 1 * Y ^ (-τ) :=
          mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (-τ) := one_mul _
  have hpos : ∀ᶠ Y : ℝ in atTop, (l : ℝ) ≤ Y ^ ε₁ := by
    have := (tendsto_rpow_atTop hε₁0).eventually (eventually_ge_atTop (l : ℝ))
    exact this
  filter_upwards [hYtend.eventually hnear, hYtend.eventually htaylor, hYtend.eventually hpos,
    hYtend.eventually (eventually_ge_atTop (2 * (l : ℝ))),
    eventually_gt_atTop (0 : ℝ)] with X hXnear hXtay hXpos hXl hX0
  set Y := u * X with hYdef
  have hY0 : 0 < Y := by positivity
  refine ⟨?_, by linarith, by simpa [hKT] using hXtay⟩
  -- the count of exceptional starts
  set S := Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊ with hS
  set sample : Finset ℤ := Finset.Icc ((⌈u * X⌉₊ : ℕ) : ℤ) ((⌊v * X⌋₊ : ℕ) : ℤ) with hsample
  have hsampleOC : Set.OrdConnected (sample : Set ℤ) := by
    rw [hsample, Finset.coe_Icc]; exact Set.ordConnected_Icc
  have hsampleBox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Set.Icc (1 : ℝ) 3 := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have h1' : Y ≤ (n : ℝ) := by
      have : ((⌈u * X⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      exact (Nat.le_ceil _).trans this
    have h2' : (n : ℝ) ≤ v * X := by
      have : (n : ℝ) ≤ ((⌊v * X⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
      exact this.trans (Nat.floor_le (by nlinarith))
    constructor
    · rw [le_div_iff₀ hY0]; linarith
    · rw [div_le_iff₀ hY0]; nlinarith
  have hj : ∀ j : Fin l, ((S.filter fun n : ℕ =>
      circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ)).card : ℝ) ≤ C' * Y ^ (1 - θ) := by
    intro j
    have h := hXnear Y 1 1 (j.val : ℝ) sample τ (Real.rpow_one Y).symm le_rfl le_rfl one_pos
      (by unfold PowerTransfer.normalizedPowerMultiplier; rw [one_mul, div_self hY0.ne']; norm_num)
      (by unfold PowerTransfer.normalizedPowerMultiplier; rw [one_mul, div_self hY0.ne']; norm_num)
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]
          have : (j.val : ℝ) ≤ l := by exact_mod_cast j.isLt.le
          linarith)
      hsampleOC hsampleBox hτ0 hτκ hτg
    rw [div_le_iff₀ hY0, ← hC'] at h
    have hcard : ((S.filter fun n : ℕ =>
        circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ)).card : ℝ) ≤
        ((sample.filter fun n : ℤ =>
          circleNorm (scale * (1 * (n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ)).card : ℝ) := by
      have : (S.filter fun n : ℕ =>
          circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ)).card ≤
          (sample.filter fun n : ℤ =>
            circleNorm (scale * (1 * (n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ)).card := by
        apply Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ))
        · intro n hn
          obtain ⟨hnS, hnb⟩ := Finset.mem_filter.mp hn
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnS
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · show ((⌈u * X⌉₊ : ℕ) : ℤ) ≤ (n : ℤ); exact_mod_cast h1
          · show (n : ℤ) ≤ ((⌊v * X⌋₊ : ℕ) : ℤ); exact_mod_cast h2
          · simpa using hnb
        · intro a _ b _ hab
          have hab' : (a : ℤ) = (b : ℤ) := hab
          exact_mod_cast hab'
      exact_mod_cast this
    have hYθ : C' * Y ^ (-(τ / (4 * (r : ℝ)))) * Y = C' * Y ^ (1 - θ) := by
      rw [hθ, show 1 - τ / (4 * (r : ℝ)) = 1 + (-(τ / (4 * (r : ℝ)))) by ring,
        Real.rpow_add hY0, Real.rpow_one]; ring
    rw [hYθ] at h
    exact hcard.trans h
  have hsub : (S.filter fun n : ℕ => ∃ j : Fin l,
      circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ)) ⊆
      Finset.univ.biUnion fun j : Fin l => S.filter fun n : ℕ =>
        circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ) := by
    intro n hn
    obtain ⟨hnS, j, hj⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hnS, hj⟩⟩
  calc _ ≤ (((Finset.univ.biUnion fun j : Fin l => S.filter fun n : ℕ =>
          circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ j : Fin l, ((S.filter fun n : ℕ =>
          circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-τ)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin l, C' * Y ^ (1 - θ) := Finset.sum_le_sum fun j _ => hj j
    _ = l * C' * Y ^ (1 - θ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Paper: proof of `b:automatic-normality`: by `Supplements.PowerResidueArcsStatement`, at each fixed
position `j` the tested residue is hit on `#W/R − ε·base(uX)` starts of the window `W`
(integers, or primes). -/
theorem normal_power_arc_hits (harcs : Supplements.PowerResidueArcsStatement) (scale c : ℝ)
    (hscale : 0 < scale) (hc : 1 < c) (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) (R : ℕ) [NeZero R] (r : ℕ)
    (b : Bool) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv32 : v ≤ 3 / 2 * u) (l : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ j : Fin l,
      ((((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n : ℕ => b = true → Nat.Prime n).card :
          ℕ) : ℝ) / R - ε * normalScaleBase (u * X) b ≤
        (((((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n : ℕ => b = true → Nat.Prime n).filter
          fun n : ℕ => j ∈ normalHitSet (normalResidueWord (.power scale c hscale hc hnot) R l n)
            (r : ZMod R)).card : ℕ) : ℝ) := by
  have hRpos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hRr : (0 : ℝ) < R := by exact_mod_cast hRpos
  rw [Filter.eventually_all]
  intro j
  obtain ⟨X₀, hX₀⟩ := harcs scale c hscale hc hnot (j.val : ℝ) R hRpos ε hε
  have hYtend : Tendsto (fun X : ℝ => u * X) atTop atTop := tendsto_id.const_mul_atTop hu
  filter_upwards [hYtend.eventually (eventually_ge_atTop X₀), eventually_gt_atTop (0 : ℝ)]
    with X hX hX0
  set Y := u * X with hY
  have hY0 : 0 < Y := by positivity
  -- the window as a summation interval in `[Y, 2Y)`
  let I : Arithmetic.SummationInterval Y :=
    { indices := Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊
      orderConnected := by rw [Finset.coe_Icc]; exact Set.ordConnected_Icc
      lower := by
        intro n hn
        exact (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      upper := by
        intro n hn
        have h2 : (n : ℝ) ≤ v * X :=
          (Nat.le_floor_iff (by nlinarith)).mp (Finset.mem_Icc.mp hn).2
        nlinarith }
  set A : ArcSet := (CircleArc.mk ((r : ℝ) / R) (1 / R) (by positivity)
    (by rw [div_le_one hRr]; exact_mod_cast hRpos)).asArcSet with hA
  have hAlen : A.length = 1 / R := rfl
  have hmem : ∀ n : ℕ, (((AdmissibleInput.power scale c hscale hc hnot).eval
      ((n : ℝ) + (j.val : ℝ)) / (R : ℝ) : ℝ) : UnitAddCircle) ∈ A.carrier ↔
      j ∈ normalHitSet (normalResidueWord (.power scale c hscale hc hnot) R l n) (r : ZMod R) := by
    intro n
    rw [hA]
    simp only [CircleArc.asArcSet, CircleArc.coe_mem_toSet_iff]
    rw [normal_arc_contains_iff R hRpos r, mem_normalHitSet]
    simp only [normalResidueWord]
    push_cast
    rfl
  obtain ⟨hint, hprime⟩ := hX₀ Y hX I A
  cases b
  · simp only [Bool.false_eq_true, IsEmpty.forall_iff, Finset.filter_true, normalScaleBase,
      ite_false]
    have hcount : Supplements.arcCount I.indices (fun n => (AdmissibleInput.power scale c hscale hc
        hnot).eval ((n : ℝ) + (j.val : ℝ)) / (R : ℝ)) A =
        ((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n : ℕ =>
          j ∈ normalHitSet (normalResidueWord (.power scale c hscale hc hnot) R l n)
            (r : ZMod R)).card := by
      unfold Supplements.arcCount
      congr 1
      exact Finset.filter_congr fun n _ => hmem n
    rw [hcount, hAlen] at hint
    rw [abs_le] at hint
    have : (I.indices.card : ℝ) = ((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).card : ℝ) := rfl
    rw [this] at hint
    have h1 := hint.1
    rw [div_eq_mul_inv, mul_comm] at h1 ⊢
    · linarith
  · simp only [forall_const, normalScaleBase, ite_true]
    have hcount : Supplements.arcCount (I.indices.filter Nat.Prime) (fun n => (AdmissibleInput.power scale
        c hscale hc hnot).eval ((n : ℝ) + (j.val : ℝ)) / (R : ℝ)) A =
        ((I.indices.filter Nat.Prime).filter fun n : ℕ =>
          j ∈ normalHitSet (normalResidueWord (.power scale c hscale hc hnot) R l n)
            (r : ZMod R)).card := by
      unfold Supplements.arcCount
      congr 1
      exact Finset.filter_congr fun n _ => hmem n
    rw [hcount, hAlen] at hprime
    rw [abs_le] at hprime
    have h1 := hprime.1
    have hε' : ε * (Y / Real.log Y) = ε * Y / Real.log Y := by ring
    have hgoal : (((I.indices.filter Nat.Prime).card : ℕ) : ℝ) / R - ε * (Y / Real.log Y) ≤
        ((((I.indices.filter Nat.Prime).filter fun n : ℕ =>
          j ∈ normalHitSet (normalResidueWord (.power scale c hscale hc hnot) R l n)
            (r : ZMod R)).card : ℕ) : ℝ) := by
      rw [hε', div_eq_mul_inv, mul_comm]
      simp only [one_div] at h1
      linarith
    exact hgoal

/-- The scale comparisons for the error terms. -/
theorem normal_scale_compare {u : ℝ} (hu : 0 < u) (b : Bool) {κ : ℝ} (hκ : 0 < κ) {ε : ℝ}
    (hε : 0 ≤ ε) (hεu : 2 * ε * u ≤ κ) :
    ∀ᶠ X : ℝ in atTop, ε * normalScaleBase (u * X) b ≤ κ * normalScaleBase X b := by
  cases b
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    simp only [normalScaleBase, Bool.false_eq_true, ite_false]
    nlinarith
  · filter_upwards [eventually_ge_atTop ((u⁻¹) ^ 2), eventually_gt_atTop (1 : ℝ),
      eventually_ge_atTop (u⁻¹ ^ 2 + 1)] with X hX hX1 hX2
    simp only [normalScaleBase, ite_true]
    have hX0 : 0 < X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos hX1
    have hsX : u⁻¹ ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by positivity) hX0.le]; exact hX
    have huX : Real.sqrt X ≤ u * X := by
      have hs : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
      have h1 : 1 ≤ u * Real.sqrt X := by
        have := mul_le_mul_of_nonneg_left hsX hu.le
        rwa [mul_inv_cancel₀ hu.ne'] at this
      nlinarith [Real.sqrt_nonneg X]
    have hsqrt1 : 1 < Real.sqrt X := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) hX1
    have hloguX : Real.log X / 2 ≤ Real.log (u * X) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr hX0) huX
      rw [Real.log_sqrt hX0.le] at h
      exact h
    have hloguX0 : 0 < Real.log (u * X) := by linarith
    calc ε * (u * X / Real.log (u * X)) ≤ ε * (u * X / (Real.log X / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hε
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hloguX
      _ = (2 * ε * u) * (X / Real.log X) := by field_simp
      _ ≤ κ * (X / Real.log X) := mul_le_mul_of_nonneg_right hεu (by positivity)

/-- A power-saving error is eventually below any fixed proportion of the scale base. -/
theorem normal_power_saving_le_base {u : ℝ} (hu : 0 < u) (b : Bool) {θ K κ : ℝ} (hθ : 0 < θ)
    (hK : 0 ≤ K) (hκ : 0 < κ) :
    ∀ᶠ X : ℝ in atTop, K * (u * X) ^ (1 - θ) ≤ κ * normalScaleBase X b := by
  have hlim : Tendsto (fun X : ℝ => Real.log X / X ^ θ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hθ).tendsto_div_nhds_zero
  set M := K * u ^ (1 - θ) with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < κ / (M + 1) by positivity)),
    eventually_ge_atTop (Real.exp 1), eventually_gt_atTop (1 : ℝ)] with X hX hXe hX1
  have hX0 : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  have hXθ : 0 < X ^ θ := Real.rpow_pos_of_pos hX0 θ
  have hbase : X / Real.log X ≤ normalScaleBase X b := by
    cases b
    · simp only [normalScaleBase, Bool.false_eq_true, ite_false]
      exact div_le_self hX0.le hlogX
    · simp [normalScaleBase]
  have hsplit : K * (u * X) ^ (1 - θ) = M * (X / X ^ θ) := by
    rw [hM, Real.mul_rpow hu.le hX0.le, Real.rpow_sub hX0, Real.rpow_one]; ring
  rw [hsplit]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase hκ.le)
  -- `M X / X^θ ≤ κ X / log X` from `log X / X^θ ≤ κ/(M+1)`
  have hlog0 : 0 < Real.log X := by linarith
  have h1 : M * Real.log X / X ^ θ ≤ κ := by
    have : M * (Real.log X / X ^ θ) ≤ (M + 1) * (κ / (M + 1)) :=
      mul_le_mul (by linarith) hX (div_nonneg hlog0.le hXθ.le) (by linarith)
    rw [mul_div_assoc]
    calc M * (Real.log X / X ^ θ) ≤ (M + 1) * (κ / (M + 1)) := this
      _ = κ := by field_simp
  rw [div_le_iff₀ hXθ] at h1
  rw [show M * (X / X ^ θ) = (M * Real.log X) * X / (X ^ θ * Real.log X) by field_simp,
    show κ * (X / Real.log X) = κ * X ^ θ * X / (X ^ θ * Real.log X) by field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right h1 hX0.le

/-- Paper: proof of `b:automatic-normality`, positions for power inputs, from the
`Supplements.PowerResidueArcsStatement`. -/
theorem normPositionsPower_of (harcs : Supplements.PowerResidueArcsStatement) :
    NormPositionsPowerStatement := by
  intro scale c hscale hc hnot R _ r b u v hu huv hv32
  have hRpos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hRr : (0 : ℝ) < R := by exact_mod_cast hRpos
  obtain ⟨γ₀, hγ₀, hcount⟩ := normal_window_count hu huv b
  refine ⟨γ₀ / (4 * R), 2 * (R : ℝ), ⌊c⌋₊, 1, by positivity, by positivity, fun l hl => ?_⟩
  have hl0 : 0 < l := hl
  set κ := γ₀ / (8 * R) with hκ
  have hκ0 : 0 < κ := by positivity
  set ε := γ₀ / (16 * R * (u + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hεu : 2 * ε * u ≤ κ := by
    rw [hε, hκ]
    rw [show 2 * (γ₀ / (16 * R * (u + 1))) * u = γ₀ / (8 * R) * (u / (u + 1)) by field_simp; ring]
    have : u / (u + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc γ₀ / (8 * R) * (u / (u + 1)) ≤ γ₀ / (8 * R) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = γ₀ / (8 * R) := mul_one _
  obtain ⟨τ, θ, K, hθ, hK, hexc⟩ := normal_power_exceptions scale c hscale hc hnot hu huv hv32 l
  have harc := normal_power_arc_hits harcs scale c hscale hc hnot R r b hu huv hv32 l ε hεpos
  filter_upwards [hcount, hexc, harc, normal_scale_compare hu b hκ0 hεpos.le hεu,
    normal_power_saving_le_base hu b hθ hK hκ0, eventually_gt_atTop (0 : ℝ)]
    with X hX hE hA hb1 hb2 hX0
  obtain ⟨hbad, hlY, hrem⟩ := hE
  have hY0 : 0 < u * X := by positivity
  set W := (Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n : ℕ => b = true → Nat.Prime n with hW
  set hits : ℕ → Finset (Fin l) := fun n =>
    normalHitSet (normalResidueWord (.power scale c hscale hc hnot) R l n) (r : ZMod R) with hhits
  have hgood := normal_good_count_of_hits hl0 hRr W hits (ε * normalScaleBase (u * X) b) hA
  set good := W.filter fun n : ℕ => (l : ℝ) ≤ 2 * R * ((hits n).card : ℝ) with hgooddef
  set bad := (Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n : ℕ => ∃ j : Fin l,
    circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) ≤ (u * X) ^ (-τ) with hbaddef
  have hsub : good.filter (fun n : ℕ => n ∉ bad) ⊆
      (Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n : ℕ => (b = true → Nat.Prime n) ∧
        normalResidueWord (.power scale c hscale hc hnot) R l n ∈
          Transfer.polynomialResidueWordFinset R ⌊c⌋₊ l ∧
        (l : ℝ) ≤ 2 * (R : ℝ) * ((normalHitSet (normalResidueWord (.power scale c hscale hc hnot)
          R l n) (r : ZMod R)).card : ℝ) := by
    intro n hn
    obtain ⟨hngood, hnbad⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnW, hnsize⟩ := Finset.mem_filter.mp hngood
    obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hnW
    refine Finset.mem_filter.mpr ⟨hnI, hnp, ?_, hnsize⟩
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnI
    have hlo : u * X ≤ (n : ℝ) := Nat.ceil_le.mp hn1
    have hhi : (n : ℝ) ≤ 3 * (u * X) := by
      have : (n : ℝ) ≤ v * X := (Nat.le_floor_iff (by nlinarith)).mp hn2
      nlinarith
    have hfar : ∀ j : Fin l, (u * X) ^ (-τ) < circleNorm (scale * ((n : ℝ) + (j.val : ℝ)) ^ c) := by
      intro j
      by_contra hle
      push Not at hle
      exact hnbad (Finset.mem_filter.mpr ⟨hnI, j, hle⟩)
    exact normal_power_word_mem scale c hscale hc hnot R l n hY0 hlY hrem hlo hhi hfar
  have hsplitcard : (good.card : ℝ) ≤ ((good.filter fun n : ℕ => n ∉ bad).card : ℝ) +
      (bad.card : ℝ) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := good) (fun n : ℕ => n ∈ bad)
    have h2 : (good.filter fun n : ℕ => n ∈ bad).card ≤ bad.card :=
      Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
    have : good.card ≤ (good.filter fun n : ℕ => n ∉ bad).card + bad.card := by omega
    exact_mod_cast this
  have hfinal := Finset.card_le_card hsub
  have hWge : γ₀ * normalScaleBase X b ≤ (W.card : ℝ) := hX
  have : γ₀ / (4 * R) * normalScaleBase X b ≤
      ((good.filter fun n : ℕ => n ∉ bad).card : ℝ) := by
    have e1 : γ₀ / (4 * R) * normalScaleBase X b =
        (γ₀ * normalScaleBase X b) / (2 * R) - 2 * (κ * normalScaleBase X b) := by
      rw [hκ]; field_simp; ring
    rw [e1]
    have hWR : (γ₀ * normalScaleBase X b) / (2 * R) ≤ (W.card : ℝ) / (2 * R) :=
      div_le_div_of_nonneg_right hWge (by positivity)
    linarith
  exact this.trans (by exact_mod_cast hfinal)

end GelfondSarnak.AutomaticOrbits
