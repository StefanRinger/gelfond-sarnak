import GelfondSarnak.Power.PowerNormality
import GelfondSarnak.Power.OriginalShiftedPowerCounting
import GelfondSarnak.Power.Taylor
import GelfondSarnak.Power.LevelCounting
import GelfondSarnak.Transfer.PolynomialWordCount
import GelfondSarnak.Transfer.DigitCongruenceProjection

/-! # The nonintegral-power digit-normality criterion in both directions

The sufficient direction uses the nonintegral-power main theorem (`power_digit_normality`). The
necessary direction lifts a word missing from the real-polynomial residue-word family via the
surjective gcd projection. Whenever a block of `⌊λ (n + j)^c⌋` produces that lifted word, its floor
disagrees with the degree-`⌊c⌋` Taylor polynomial at some offset `j`, forcing `scale * (n + j)^c`
close to an integer. Dyadic application of `eventually_original_shifted_power_near_integer_count`
gives a power-saving upper bound on the word's occurrences, so its relative frequency tends to zero
at both integer starts and prime starts.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter
open scoped BigOperators Topology

namespace GelfondSarnak.PowerTransfer
open Targets

private def powerTaylorPoly (scale c : ℝ) (d : ℕ) (x : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (scale * powerBinomial c k * x ^ (c - k)) * Polynomial.X ^ k

private theorem powerTaylorPoly_natDegree_le (scale c : ℝ) (d : ℕ) (x : ℝ) :
    (powerTaylorPoly scale c d x).natDegree ≤ d := by
  unfold powerTaylorPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem powerTaylorPoly_eval (scale c : ℝ) (d : ℕ) (x z : ℝ) :
    (powerTaylorPoly scale c d x).eval z = scale * powerTaylor c d x z := by
  unfold powerTaylorPoly powerTaylor
  rw [Polynomial.eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem power_word_outside_polyFamily_near_integer
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    {q modulus L : ℕ} (hq : 2 ≤ q) [NeZero modulus]
    (w₀ : Fin L → ZMod (modulus.gcd (q - 1)))
    (hw₀ : letI : NeZero (modulus.gcd (q - 1)) :=
      ⟨(Nat.gcd_pos_of_pos_left (q - 1) (NeZero.pos modulus)).ne'⟩
      w₀ ∉ Transfer.polynomialResidueWordFinset (modulus.gcd (q - 1)) ⌊c⌋₊ L)
    (W₀ : Fin L → ZMod modulus)
    (hlift : ∀ j : Fin L, reducedResidue modulus (q - 1) (W₀ j) = w₀ j)
    {Y tau : ℝ} (hY : 0 < Y)
    (hLhalf : (L : ℝ) ≤ Y / 2)
    (hrem : scale * taylorRemainderConstant c ⌊c⌋₊ * (L : ℝ) ^ (⌊c⌋₊ + 1) *
      Y ^ (c - (⌊c⌋₊ + 1 : ℕ)) ≤ Y ^ (-tau))
    {n : ℕ} (hlo : Y ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 3 * Y)
    (hmatch : ∀ j : Fin L,
      Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q modulus (n + j.val) = W₀ j) :
    ∃ j : Fin L, circleNorm (scale * (1 * ((n : ℤ) : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-tau) := by
  letI : NeZero (modulus.gcd (q - 1)) :=
    ⟨(Nat.gcd_pos_of_pos_left (q - 1) (NeZero.pos modulus)).ne'⟩
  let d := ⌊c⌋₊
  let P := powerTaylorPoly scale c d (n : ℝ)
  have hPmem : (fun j : Fin L => (Int.floor (P.eval (j.val : ℝ)) : ZMod (modulus.gcd (q - 1)))) ∈
      Transfer.polynomialResidueWordFinset (modulus.gcd (q - 1)) d L :=
    (Transfer.mem_polynomialResidueWordFinset _ _ _ _).mpr
      ⟨P, powerTaylorPoly_natDegree_le scale c d (n : ℝ), fun _ => rfl⟩
  have hneFun : (fun j : Fin L => (Int.floor (P.eval (j.val : ℝ)) : ZMod (modulus.gcd (q - 1)))) ≠ w₀ :=
    fun heq => hw₀ (heq ▸ hPmem)
  obtain ⟨j, hj⟩ : ∃ j : Fin L,
      (Int.floor (P.eval (j.val : ℝ)) : ZMod (modulus.gcd (q - 1))) ≠ w₀ j := by
    by_contra hall
    exact hneFun (funext fun j => not_not.mp (not_exists.mp hall j))
  refine ⟨j, ?_⟩
  have hnonneg : nonnegativeArgument (fun x => scale * Real.rpow x c) (n + j.val) := by
    unfold nonnegativeArgument
    exact Int.floor_nonneg.mpr (mul_nonneg hscale.le (Real.rpow_nonneg (Nat.cast_nonneg _) c))
  have hred : (Int.floor (scale * ((n + j.val : ℕ) : ℝ) ^ c) : ZMod (modulus.gcd (q - 1))) = w₀ j := by
    have h1 := Transfer.reduced_floorDigitSum_eq_floor (fun x => scale * Real.rpow x c) q modulus
      hq (n + j.val) hnonneg
    have h2 : ((floorDigitSum q (fun x => scale * Real.rpow x c) (n + j.val) : ℕ) : ZMod modulus) = W₀ j :=
      hmatch j
    rw [h2, hlift j] at h1
    dsimp only [Transfer.floorResidueSequence] at h1
    exact h1.symm
  have hfloorNe : Int.floor (scale * ((n + j.val : ℕ) : ℝ) ^ c) ≠ Int.floor (P.eval (j.val : ℝ)) := by
    intro heq
    apply hj
    rw [← heq, hred]
  have hdist := circleNorm_le_of_floor_ne hfloorNe
  have harg : ((n + j.val : ℕ) : ℝ) = (n : ℝ) + (j.val : ℝ) := by push_cast; ring
  have hargZ : ((n + j.val : ℕ) : ℝ) = 1 * ((n : ℤ) : ℝ) + (j.val : ℝ) := by push_cast; ring
  have hjsize : |(j.val : ℝ)| ≤ Y / 2 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hjle : (j.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast j.isLt.le
    exact hjle.trans hLhalf
  have hpowLe : |(j.val : ℝ)| ^ (d + 1) ≤ (L : ℝ) ^ (d + 1) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast j.isLt.le) (d + 1)
  have htay := powerTaylor_remainder_bound (c := c) (Y := Y) (x := (n : ℝ)) (z := (j.val : ℝ))
    d hY hlo hhi hjsize
  have hCnn : 0 ≤ taylorRemainderConstant c d := by
    unfold taylorRemainderConstant
    have hpos : (0 : ℝ) < (d + 1).factorial := by exact_mod_cast Nat.factorial_pos (d + 1)
    have hmax : 0 ≤ max ((1 / 2 : ℝ) ^ (c - (d + 1 : ℕ))) ((4 : ℝ) ^ (c - (d + 1 : ℕ))) :=
      (Real.rpow_nonneg (by norm_num) _).trans (le_max_left _ _)
    positivity
  have hremBound : |scale * ((n + j.val : ℕ) : ℝ) ^ c - P.eval (j.val : ℝ)| ≤ Y ^ (-tau) := by
    rw [harg, powerTaylorPoly_eval, ← mul_sub, abs_mul, abs_of_pos hscale]
    calc scale * |((n : ℝ) + (j.val : ℝ)) ^ c - powerTaylor c d (n : ℝ) (j.val : ℝ)|
        ≤ scale * (taylorRemainderConstant c d * Y ^ (c - (d + 1 : ℕ)) * |(j.val : ℝ)| ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left htay hscale.le
      _ ≤ scale * (taylorRemainderConstant c d * Y ^ (c - (d + 1 : ℕ)) * (L : ℝ) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpowLe
              (mul_nonneg hCnn (Real.rpow_nonneg hY.le _))) hscale.le
      _ = scale * taylorRemainderConstant c d * (L : ℝ) ^ (d + 1) * Y ^ (c - (d + 1 : ℕ)) := by ring
      _ ≤ Y ^ (-tau) := hrem
  rw [← hargZ]
  exact hdist.trans hremBound

private theorem power_missing_word_count_bound
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    {q modulus L : ℕ} (hq : 2 ≤ q) [NeZero modulus]
    (w₀ : Fin L → ZMod (modulus.gcd (q - 1)))
    (hw₀ : letI : NeZero (modulus.gcd (q - 1)) :=
      ⟨(Nat.gcd_pos_of_pos_left (q - 1) (NeZero.pos modulus)).ne'⟩
      w₀ ∉ Transfer.polynomialResidueWordFinset (modulus.gcd (q - 1)) ⌊c⌋₊ L)
    (W₀ : Fin L → ZMod modulus)
    (hlift : ∀ j : Fin L, reducedResidue modulus (q - 1) (W₀ j) = w₀ j) :
    ∃ (eta A B : ℝ), 0 < eta ∧ eta < 1 / 2 ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ N : ℕ, 2 ≤ N →
        (wordCount (Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q modulus)
          W₀ N false : ℝ) ≤ A + B * (N : ℝ) ^ (1 - eta) := by
  let d : ℕ := ⌊c⌋₊
  have hdLeC : (d : ℝ) ≤ c := Nat.floor_le (by linarith)
  have hcLtD1 : c < (d : ℝ) + 1 := Nat.lt_floor_add_one c
  have hgapPos : 0 < (d : ℝ) + 1 - c := by linarith
  let gap : ℝ := (d : ℝ) + 1 - c
  let r : ℕ := d + 3
  have hr2 : 2 ≤ r := by omega
  have horders : d + 1 ≤ r := by omega
  have hdeg : c * 1 < (r : ℝ) - 1 := by
    have hrCast : (r : ℝ) = (d : ℝ) + 3 := by dsimp only [r]; push_cast; ring
    linarith [hcLtD1, hrCast]
  let gain : ℝ := gap / 4
  have hgainPos : 0 < gain := by dsimp only [gain]; positivity
  let epsilon : ℝ := min (1 / 2) (gap / (4 * ((d + 1 : ℕ) : ℝ)))
  have hepsPos : 0 < epsilon := by dsimp only [epsilon]; positivity
  have hepsLt1 : epsilon < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have herrorBudget : c - ((d + 1 : ℕ) : ℝ) + epsilon * ((d + 1 : ℕ) : ℝ) + gain < 0 := by
    have hmin : epsilon ≤ gap / (4 * ((d + 1 : ℕ) : ℝ)) := min_le_right _ _
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((d + 1 : ℕ) : ℝ))).mp hmin
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1 ⊢
    dsimp only [gap, gain] at h1 ⊢
    linarith
  let tau : ℝ := min (gap / 4) (largeDerivativeKappa r / 200)
  have hkappaPos : 0 < largeDerivativeKappa r := by unfold largeDerivativeKappa; positivity
  have htauPos : 0 < tau := by dsimp only [tau]; positivity
  have htauLt : tau < largeDerivativeKappa r / 100 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have htauGain : tau ≤ gain := min_le_left _ _
  let eta : ℝ := tau / (4 * (r : ℝ))
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hetaPos : 0 < eta := by dsimp only [eta]; positivity
  have hetaLtHalf : eta < 1 / 2 := by
    have hfit := finitePower_counting_tau_bounds hr2 htauPos htauLt
    have h1 : largeDerivativeKappa r ≤ 1 := by
      unfold largeDerivativeKappa
      have hden : (1 : ℝ) ≤ 1000 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 1000 * r * 2 ^ r by
          have := Nat.one_le_pow r 2 (by norm_num); nlinarith)
      exact (div_le_one (by positivity)).mpr hden
    have h2 : tau ≤ 1 / 200 := (min_le_right _ _).trans (by linarith)
    dsimp only [eta]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ))]
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hEvNear := eventually_original_shifted_power_near_integer_count
    (c := c) (scale := scale) (epsilon := epsilon) (rhoUpper := 1) (gain := gain)
    hc hnonint hscale hepsLt1 hgainPos r hr2 horders hdeg herrorBudget
  have hEvRem : ∀ᶠ Y : ℝ in atTop,
      scale * taylorRemainderConstant c d * (L : ℝ) ^ (d + 1) * Y ^ (c - (d + 1 : ℕ)) ≤
        Y ^ (-tau) := by
    have hexpPos : 0 < gap - tau := by
      have : tau ≤ gap / 4 := min_le_left _ _
      linarith
    have hlim : Tendsto (fun Y : ℝ =>
        (scale * taylorRemainderConstant c d * (L : ℝ) ^ (d + 1)) * Y ^ (-(gap - tau)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop hexpPos).const_mul
          (scale * taylorRemainderConstant c d * (L : ℝ) ^ (d + 1))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (eventually_le_nhds one_pos)]
      with Y hY hle
    have hYpos : 0 < Y := by linarith
    have hsplit : c - ((d + 1 : ℕ) : ℝ) = -tau + (-(gap - tau)) := by
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      rw [hcast]; dsimp only [gap]; ring
    calc scale * taylorRemainderConstant c d * (L : ℝ) ^ (d + 1) * Y ^ (c - (d + 1 : ℕ))
        = (scale * taylorRemainderConstant c d * (L : ℝ) ^ (d + 1) * Y ^ (-(gap - tau))) *
            Y ^ (-tau) := by rw [hsplit, Real.rpow_add hYpos]; ring
      _ ≤ 1 * Y ^ (-tau) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (-tau) := one_mul _
  have hEvEps : ∀ᶠ Y : ℝ in atTop, (L : ℝ) ≤ Y ^ epsilon :=
    (tendsto_rpow_atTop hepsPos).eventually (eventually_ge_atTop (L : ℝ))
  have hEvHalf : ∀ᶠ Y : ℝ in atTop, (L : ℝ) ≤ Y / 2 := by
    filter_upwards [eventually_ge_atTop (2 * (L : ℝ))] with Y hY
    linarith
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hEvNear.and (hEvRem.and (hEvEps.and hEvHalf)))
  let M₀ : ℕ := max 2 ⌈Y₀⌉₊
  have hM0ge2 : 2 ≤ M₀ := le_max_left _ _
  have hM0geY0 : Y₀ ≤ (M₀ : ℝ) :=
    (Nat.le_ceil Y₀).trans (by exact_mod_cast le_max_right 2 ⌈Y₀⌉₊)
  let seq := Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q modulus
  let Ccnt := originalShiftedPowerCountConstant c r
  have hCcntPos : 0 < Ccnt := originalShiftedPowerCountConstant_pos c r
  let q_geom : ℝ := (2 : ℝ) ^ (1 - eta)
  have hqGt1 : 1 < q_geom := Real.one_lt_rpow (by norm_num) (by linarith)
  let B : ℝ := (L : ℝ) * Ccnt * (q_geom / (q_geom - 1))
  have hBnn : 0 ≤ B := by
    have : 0 < q_geom - 1 := by linarith
    positivity
  refine ⟨eta, (2 * M₀ : ℝ), B, hetaPos, hetaLtHalf, by positivity, hBnn, ?_⟩
  intro N hN
  have hblock (k : ℕ) (hk : M₀ ≤ 2 ^ k) :
      (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)).card : ℝ) ≤
        (L : ℝ) * Ccnt * q_geom ^ k := by
    let Y : ℝ := ((2 ^ k : ℕ) : ℝ)
    have hYgeM0 : (M₀ : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hk
    have hYgeY0 : Y₀ ≤ Y := hM0geY0.trans hYgeM0
    have hYpos : 0 < Y := by
      have : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM0ge2
      linarith
    obtain ⟨hNear, hRem, hEps, hHalf⟩ := hY₀ Y hYgeY0
    let S_Z : Finset ℤ := Finset.Ico ((2 ^ k : ℕ) : ℤ) (2 * ((2 ^ k : ℕ) : ℤ))
    have hOrd : Set.OrdConnected (S_Z : Set ℤ) := by
      rw [show (S_Z : Set ℤ) = Set.Ico ((2 ^ k : ℕ) : ℤ) (2 * ((2 ^ k : ℕ) : ℤ)) by
        simp [S_Z]]
      exact Set.ordConnected_Ico
    have hbox : ∀ m ∈ S_Z, (m : ℝ) / Y ∈ Set.Icc (1 : ℝ) 3 := by
      intro m hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp hm
      have hloR : Y ≤ (m : ℝ) := by dsimp only [Y]; exact_mod_cast hmlo
      have hhiR : (m : ℝ) ≤ 2 * Y := by
        have : (m : ℝ) < 2 * Y := by dsimp only [Y]; exact_mod_cast hmhi
        linarith
      exact ⟨(one_le_div hYpos).mpr hloR, (div_le_iff₀ hYpos).mpr (by linarith)⟩
    have hsub : ((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)).card ≤
        ∑ j : Fin L, (S_Z.filter (fun m : ℤ =>
          circleNorm (scale * (1 * (m : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-tau))).card := by
      calc ((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)).card
          ≤ (Finset.univ.biUnion (fun j : Fin L => S_Z.filter (fun m : ℤ =>
              circleNorm (scale * (1 * (m : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-tau)))).card := by
            apply Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ))
            · intro n hn
              obtain ⟨hnI, hmatch⟩ := Finset.mem_filter.mp hn
              obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ico.mp hnI
              have hloR : Y ≤ (n : ℝ) := by dsimp only [Y]; exact_mod_cast hnlo
              have hhiR : (n : ℝ) ≤ 3 * Y := by
                have : (n : ℝ) < 2 * Y := by dsimp only [Y]; exact_mod_cast hnhi
                linarith
              obtain ⟨j, hj⟩ := power_word_outside_polyFamily_near_integer hscale hc hq w₀ hw₀ W₀ hlift
                hYpos hHalf hRem hloR hhiR hmatch
              refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨?_, hj⟩⟩
              exact Finset.mem_Ico.mpr ⟨by dsimp only; exact_mod_cast hnlo, by dsimp only; exact_mod_cast hnhi⟩
            · intro a _ b _ hab
              exact Int.ofNat.inj hab
        _ ≤ ∑ j : Fin L, (S_Z.filter (fun m : ℤ =>
              circleNorm (scale * (1 * (m : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-tau))).card :=
            Finset.card_biUnion_le
    have hsubR : (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter
          (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)).card : ℝ) ≤
        ∑ j : Fin L, ((S_Z.filter (fun m : ℤ =>
          circleNorm (scale * (1 * (m : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-tau))).card : ℝ) := by
      exact_mod_cast hsub
    have hterm (j : Fin L) :
        ((S_Z.filter (fun m : ℤ =>
          circleNorm (scale * (1 * (m : ℝ) + (j.val : ℝ)) ^ c) ≤ Y ^ (-tau))).card : ℝ) ≤
          Ccnt * q_geom ^ k := by
      have hposJ : |(j.val : ℝ)| ≤ Y ^ epsilon := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (by exact_mod_cast j.isLt.le : (j.val : ℝ) ≤ (L : ℝ)).trans hEps
      have hnorm : normalizedPowerMultiplier Y Y 1 = 1 := by
        unfold normalizedPowerMultiplier; field_simp [hYpos.ne']
      have h1 := hNear Y 1 1 (j.val : ℝ) S_Z tau (Real.rpow_one Y).symm le_rfl le_rfl one_pos
        (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num) hposJ hOrd hbox htauPos htauLt htauGain
      have h2 := (div_le_iff₀ hYpos).mp h1
      have hpowEq : Y ^ (-(tau / (4 * (r : ℝ)))) * Y = q_geom ^ k := by
        have hYeq : Y = (2 : ℝ) ^ k := by dsimp only [Y]; push_cast; rfl
        have hmul : Y ^ (-(tau / (4 * (r : ℝ)))) * Y = Y ^ (1 - eta) := by
          rw [show (1 - eta : ℝ) = -(tau / (4 * (r : ℝ))) + 1 by dsimp only [eta]; ring,
            Real.rpow_add hYpos, Real.rpow_one]
        rw [hmul, hYeq, show q_geom = (2 : ℝ) ^ (1 - eta) from rfl,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (1 - eta)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      calc _ ≤ Ccnt * Y ^ (-(tau / (4 * (r : ℝ)))) * Y := h2
        _ = Ccnt * (Y ^ (-(tau / (4 * (r : ℝ)))) * Y) := by ring
        _ = Ccnt * q_geom ^ k := by rw [hpowEq]
    calc (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter
            (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)).card : ℝ)
        ≤ ∑ _j : Fin L, (Ccnt * q_geom ^ k) :=
          hsubR.trans (Finset.sum_le_sum fun j _ => hterm j)
      _ = (L : ℝ) * Ccnt * q_geom ^ k := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  let P : ℕ → Prop := fun n => (false = true → Nat.Prime n) ∧ ∀ j : Fin L, seq (n + j.val) = W₀ j
  have hcover : (Finset.Icc 1 N).filter P ⊆
      Finset.range (2 * M₀) ∪
        (Finset.range (Nat.log 2 N + 1)).biUnion (fun k =>
          if M₀ ≤ 2 ^ k then (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)
          else ∅) := by
    intro n hn
    obtain ⟨hnI, _, hmatch⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    by_cases hsmall : n < 2 * M₀
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsmall)
    · apply Finset.mem_union_right
      let k := Nat.log 2 n
      have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hhi : n < 2 * 2 ^ k := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        rw [pow_succ'] at this
        exact this
      have hkM0 : M₀ ≤ 2 ^ k := by omega
      have hkLog : k < Nat.log 2 N + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hnN)
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkLog, ?_⟩
      rw [ite_eq_left hkM0]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hmatch⟩
  have hcardNat : wordCount seq W₀ N false ≤
      (2 * M₀) + ∑ k ∈ Finset.range (Nat.log 2 N + 1),
        (if M₀ ≤ 2 ^ k then ((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)).card else 0) := by
    have hEq : wordCount seq W₀ N false = ((Finset.Icc 1 N).filter P).card := by
      unfold wordCount positivePredicateCount
      congr 1; ext n; simp [P]
    rw [hEq]
    calc ((Finset.Icc 1 N).filter P).card
        ≤ (Finset.range (2 * M₀)).card +
            ((Finset.range (Nat.log 2 N + 1)).biUnion (fun k =>
              if M₀ ≤ 2 ^ k then (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)
              else ∅)).card := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      _ ≤ (2 * M₀) + ∑ k ∈ Finset.range (Nat.log 2 N + 1),
            (if M₀ ≤ 2 ^ k then (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)
              else ∅).card := by
            rw [Finset.card_range]
            exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ = _ := by
            congr 1; apply Finset.sum_congr rfl; intro k _
            by_cases hk : M₀ ≤ 2 ^ k <;> simp [hk]
  have hcardR : (wordCount seq W₀ N false : ℝ) ≤
      (2 * M₀ : ℝ) + ∑ k ∈ Finset.range (Nat.log 2 N + 1), (L : ℝ) * Ccnt * q_geom ^ k := by
    have h1 : (wordCount seq W₀ N false : ℝ) ≤
        (2 * M₀ : ℝ) + ∑ k ∈ Finset.range (Nat.log 2 N + 1),
          ((if M₀ ≤ 2 ^ k then ((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => ∀ j : Fin L, seq (n + j.val) = W₀ j)).card else 0 : ℕ) : ℝ) := by
      exact_mod_cast hcardNat
    refine h1.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_))
    split_ifs with hk
    · exact hblock k hk
    · rw [Nat.cast_zero]; positivity
  have hgeom : ∑ k ∈ Finset.range (Nat.log 2 N + 1), q_geom ^ k ≤
      (q_geom / (q_geom - 1)) * (N : ℝ) ^ (1 - eta) := by
    have hden : 0 < q_geom - 1 := by linarith
    have hlogPow : q_geom ^ Nat.log 2 N ≤ (N : ℝ) ^ (1 - eta) := by
      have hnat : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      calc q_geom ^ Nat.log 2 N
          = ((2 : ℝ) ^ Nat.log 2 N) ^ (1 - eta) := by
            dsimp only [q_geom]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - eta)) _, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast (2 : ℝ) _, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
        _ ≤ (N : ℝ) ^ (1 - eta) :=
            Real.rpow_le_rpow (by positivity) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat) (by linarith)
    rw [geom_sum_eq hqGt1.ne']
    calc (q_geom ^ (Nat.log 2 N + 1) - 1) / (q_geom - 1)
        ≤ q_geom ^ (Nat.log 2 N + 1) / (q_geom - 1) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
      _ = (q_geom / (q_geom - 1)) * q_geom ^ Nat.log 2 N := by rw [pow_succ']; ring
      _ ≤ (q_geom / (q_geom - 1)) * (N : ℝ) ^ (1 - eta) :=
          mul_le_mul_of_nonneg_left hlogPow (div_nonneg (by linarith) hden.le)
  calc (wordCount seq W₀ N false : ℝ)
      ≤ (2 * M₀ : ℝ) + (L : ℝ) * Ccnt * ∑ k ∈ Finset.range (Nat.log 2 N + 1), q_geom ^ k := by
        rw [Finset.mul_sum]; exact hcardR
    _ ≤ (2 * M₀ : ℝ) + (L : ℝ) * Ccnt * ((q_geom / (q_geom - 1)) * (N : ℝ) ^ (1 - eta)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = (2 * M₀ : ℝ) + B * (N : ℝ) ^ (1 - eta) := by dsimp only [B]; ring

private theorem wordFrequency_tendsto_zero_of_power_bound {alphabet : Type*}
    (seq : ℕ → alphabet) {length : ℕ} (word : Fin length → alphabet)
    {eta A B : ℝ} (heta : 0 < eta) (hetaHalf : eta < 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ N : ℕ, 2 ≤ N → (wordCount seq word N false : ℝ) ≤ A + B * (N : ℝ) ^ (1 - eta))
    (primeStarts : Bool) :
    Tendsto (fun N => wordFrequency seq word N primeStarts) atTop (𝓝 (0 : ℝ)) := by
  have hhalf : 0 < eta / 2 := by positivity
  have hlim1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(eta / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hhalf).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 - eta / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlogBound (N : ℕ) : Real.log (N : ℝ) ≤ (2 / eta) * (N : ℝ) ^ (eta / 2) := by
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (eta / 2) / (eta / 2) :=
          Real.log_le_rpow_div (Nat.cast_nonneg N) hhalf
      _ = (2 / eta) * (N : ℝ) ^ (eta / 2) := by ring
  have hprimeMono (N : ℕ) : (wordCount seq word N true : ℝ) ≤ (wordCount seq word N false : ℝ) := by
    exact_mod_cast (by
      unfold wordCount positivePredicateCount
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, (fun h => by cases h), hn.2.2⟩)
  have hdivEq (N : ℕ) (hNpos : (0 : ℝ) < (N : ℝ)) :
      A * (N : ℝ) ^ (-1 : ℝ) + B * (N : ℝ) ^ (-eta) =
        (A + B * (N : ℝ) ^ (1 - eta)) / (N : ℝ) := by
    rw [Real.rpow_neg_one (N : ℝ), show (-eta : ℝ) = (1 - eta) - 1 by ring,
      Real.rpow_sub hNpos, Real.rpow_one]
    field_simp [hNpos.ne']
  cases primeStarts with
  | false =>
      have hlim : Tendsto (fun N : ℕ => A * (N : ℝ) ^ (-(1 - eta / 2)) + B * (N : ℝ) ^ (-(eta / 2)))
          atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (hlim2.const_mul A).add (hlim1.const_mul B)
      apply squeeze_zero' (Eventually.of_forall fun N => by
        unfold wordFrequency; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ hlim
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      simp only [wordFrequency, wordSamplingCount, Bool.false_eq_true, ite_false]
      calc (wordCount seq word N false : ℝ) / (N : ℝ)
          ≤ (A + B * (N : ℝ) ^ (1 - eta)) / (N : ℝ) :=
            div_le_div_of_nonneg_right (hbound N (by omega)) hNpos.le
        _ = A * (N : ℝ) ^ (-1 : ℝ) + B * (N : ℝ) ^ (-eta) := (hdivEq N hNpos).symm
        _ ≤ A * (N : ℝ) ^ (-(1 - eta / 2)) + B * (N : ℝ) ^ (-(eta / 2)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hA)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hB)
  | true =>
      let K : ℝ := (3 / Real.log 2) * (2 / eta)
      have hlim : Tendsto (fun N : ℕ =>
          K * (A * (N : ℝ) ^ (-(1 - eta / 2)) + B * (N : ℝ) ^ (-(eta / 2))))
          atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          ((hlim2.const_mul A).add (hlim1.const_mul B)).const_mul K
      apply squeeze_zero' (Eventually.of_forall fun N => by
        unfold wordFrequency; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ hlim
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlogPos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlow : (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) ≤ (primeCount N : ℝ) :=
        Arithmetic.primeCount_lower N hN
      have hsmallPos : 0 < (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) := by positivity
      simp only [wordFrequency, wordSamplingCount, ite_true]
      calc (wordCount seq word N true : ℝ) / (primeCount N : ℝ)
          ≤ (A + B * (N : ℝ) ^ (1 - eta)) / ((Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ)) :=
            div_le_div₀ (by positivity) ((hprimeMono N).trans (hbound N (by omega))) hsmallPos hlow
        _ = (3 / Real.log 2) * Real.log (N : ℝ) *
              (A * (N : ℝ) ^ (-1 : ℝ) + B * (N : ℝ) ^ (-eta)) := by
            rw [hdivEq N hNpos]
            field_simp [hNpos.ne', hlogPos.ne', hlog2Pos.ne']
        _ ≤ (3 / Real.log 2) * ((2 / eta) * (N : ℝ) ^ (eta / 2)) *
              (A * (N : ℝ) ^ (-1 : ℝ) + B * (N : ℝ) ^ (-eta)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hlogBound N) (by positivity))
              (by positivity)
        _ = K * (A * (N : ℝ) ^ (-(1 - eta / 2)) + B * (N : ℝ) ^ (-(eta / 2))) := by
            dsimp only [K]
            have h1 : (N : ℝ) ^ (eta / 2) * (N : ℝ) ^ (-1 : ℝ) = (N : ℝ) ^ (-(1 - eta / 2)) := by
              rw [← Real.rpow_add hNpos]; congr 1; ring
            have h2 : (N : ℝ) ^ (eta / 2) * (N : ℝ) ^ (-eta) = (N : ℝ) ^ (-(eta / 2)) := by
              rw [← Real.rpow_add hNpos]; congr 1; ring
            rw [show (3 / Real.log 2) * ((2 / eta) * (N : ℝ) ^ (eta / 2)) *
                (A * (N : ℝ) ^ (-1 : ℝ) + B * (N : ℝ) ^ (-eta)) =
                (3 / Real.log 2) * (2 / eta) *
                  (A * ((N : ℝ) ^ (eta / 2) * (N : ℝ) ^ (-1 : ℝ)) +
                    B * ((N : ℝ) ^ (eta / 2) * (N : ℝ) ^ (-eta))) by ring, h1, h2]

/-- Paper: b:cor-digit-normality, `b:cor-digit-normality`.
If the output modulus and `q - 1` are not coprime, the nonintegral-power
digit sequence is neither word-normal nor normal at prime starts. -/
theorem power_digit_nonnormality_of_not_coprime
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (q modulus : ℕ) (hq : 2 ≤ q) (hmodulus : 2 ≤ modulus)
    (hcoprime : ¬ Nat.Coprime modulus (q - 1)) :
    letI : NeZero modulus := ⟨by omega⟩
    ¬ WordNormal (Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q modulus) ∧
      ¬ PrimeWordNormal (Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q modulus) := by
  letI : NeZero modulus := ⟨by omega⟩
  have hnonint' : c ∉ Set.range (Int.cast : ℤ → ℝ) := fun ⟨z, hz⟩ => hnonint z hz.symm
  have hgcdPos : 0 < modulus.gcd (q - 1) :=
    Nat.gcd_pos_of_pos_left (q - 1) (by omega)
  have hgcd : 2 ≤ modulus.gcd (q - 1) := by
    by_contra hsmall
    apply hcoprime
    change modulus.gcd (q - 1) = 1
    omega
  letI : NeZero (modulus.gcd (q - 1)) := ⟨hgcdPos.ne'⟩
  obtain ⟨length, hlength, hcard⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and
      (Transfer.eventually_polynomialResidueWordFinset_card_lt
        (modulus.gcd (q - 1)) ⌊c⌋₊ hgcd)).exists
  obtain ⟨w₀, hw₀⟩ := exists_word_not_mem_of_card_lt
    (Transfer.polynomialResidueWordFinset (modulus.gcd (q - 1)) ⌊c⌋₊ length)
    (by simpa only [ZMod.card] using hcard)
  choose W₀ hlift using fun j : Fin length =>
    Transfer.reducedResidue_surjective modulus (q - 1) (w₀ j)
  obtain ⟨eta, A, B, heta, hetaHalf, hA, hB, hbound⟩ :=
    power_missing_word_count_bound hscale hc hnonint' hq w₀ hw₀ W₀ hlift
  let seq := Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q modulus
  constructor
  · intro hnormal
    have hzero := wordFrequency_tendsto_zero_of_power_bound seq W₀ heta hetaHalf hA hB hbound false
    have heq : uniformWordDensity (ZMod modulus) length = 0 :=
      tendsto_nhds_unique (hnormal length hlength W₀) hzero
    exact (ne_of_gt (uniformWordDensity_pos (ZMod modulus) length)) heq
  · intro hnormal
    have hzero := wordFrequency_tendsto_zero_of_power_bound seq W₀ heta hetaHalf hA hB hbound true
    have heq : uniformWordDensity (ZMod modulus) length = 0 :=
      tendsto_nhds_unique (hnormal length hlength W₀) hzero
    exact (ne_of_gt (uniformWordDensity_pos (ZMod modulus) length)) heq

/-- Paper: b:cor-digit-normality (power case, both directions). For every positive
scale and nonintegral exponent `c > 1`, ordinary word normality of the base-`q`
digit sum modulo `modulus` along `⌊scale * n^c⌋` is equivalent to
`Nat.Coprime modulus (q - 1)`. -/
theorem power_digit_normality_iff
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (q modulus : ℕ) (hq : 2 ≤ q) (hmodulus : 2 ≤ modulus) :
    letI : NeZero modulus := ⟨by omega⟩
    WordNormal (Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q modulus) ↔
      Nat.Coprime modulus (q - 1) := by
  letI : NeZero modulus := ⟨by omega⟩
  constructor
  · intro hnormal
    by_contra hcoprime
    exact (power_digit_nonnormality_of_not_coprime
      hscale hc hnonint q modulus hq hmodulus hcoprime).1 hnormal
  · intro hcoprime
    exact (power_digit_normality hscale hc hnonint q modulus hq hmodulus hcoprime).1

/-- Paper: b:cor-digit-normality (power case, both directions),
`b:cor-digit-normality` (prime-start form). Uniformity of every literal word at
prime starts `p` (with letters read at `p + j` and denominator `primeCount`) is
equivalent to `Nat.Coprime modulus (q - 1)`. -/
theorem power_prime_digit_normality_iff
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (q modulus : ℕ) (hq : 2 ≤ q) (hmodulus : 2 ≤ modulus) :
    letI : NeZero modulus := ⟨by omega⟩
    PrimeWordNormal (Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q modulus) ↔
      Nat.Coprime modulus (q - 1) := by
  letI : NeZero modulus := ⟨by omega⟩
  constructor
  · intro hnormal
    by_contra hcoprime
    exact (power_digit_nonnormality_of_not_coprime
      hscale hc hnonint q modulus hq hmodulus hcoprime).2 hnormal
  · intro hcoprime
    exact (power_digit_normality hscale hc hnonint q modulus hq hmodulus hcoprime).2

end GelfondSarnak.PowerTransfer
