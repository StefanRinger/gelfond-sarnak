import GelfondSarnak.Foundation.CharactersCore
import GelfondSarnak.Power.PrimeGeometry
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Affine and rational near-integer counting for Corollary `b:rational-affine`

Elementary, self-contained counting lemmas implementing `appendices/integer-affine.tex`:
- `affine_near_int_proportion_le`: proportion of `v ∈ [M, M + W)` with `‖u * v + c'‖ ≤ δ`
  is at most `2 * δ + |u| + (2 + 2 / |u|) / W`;
- `rational_near_int_proportion_le`: for a reduced fraction `p / d`, proportion of
  `v ∈ [M, M + W)` with `‖(p / d) * v + c'‖ ≤ δ` is at most
  `6 * δ + 3 / d + 6 * d / W`;
- `rationalAffine_reduced_den_bounds`: reduced denominator bounds
  `T_* / (|A| * m * |l| * U') ≤ d ≤ B * U' * T_*` for
  `u = (A / B) * m * (k / U' + l / T_*)` with `l ≠ 0`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Transfer

open scoped BigOperators

noncomputable section

/-- Paper: `b:rational-affine` (`appendices/integer-affine.tex`). For nonzero `u ∈ ℝ`, `c' ∈ ℝ`,
`0 ≤ δ ≤ 1 / 2`, and `W ≥ 1`, the number of integers `v ∈ [M, M + W)` with
`circleNorm (u * v + c') ≤ δ` is at most `(|u| * W + 2) * (2 * δ / |u| + 1)`. -/
theorem card_affine_near_int_le (M W : ℕ) {u c' δ : ℝ} (hu : u ≠ 0)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (((Finset.Ico M (M + W)).filter
        (fun v : ℕ => circleNorm (u * (v : ℝ) + c') ≤ δ)).card : ℝ) ≤
      (|u| * (W : ℝ) + 2) * (2 * δ / |u| + 1) := by
  classical
  have hpos : ∀ (a b : ℝ), 0 < a →
      (((Finset.Ico M (M + W)).filter
          (fun v : ℕ => circleNorm (a * (v : ℝ) + b) ≤ δ)).card : ℝ) ≤
        (a * (W : ℝ) + 2) * (2 * δ / a + 1) := by
    intro a b ha
    let lo : ℤ := ⌈a * (M : ℝ) + b - δ⌉
    let hi : ℤ := ⌊a * ((M + W : ℕ) : ℝ) + b + δ⌋
    let S := (Finset.Ico M (M + W)).filter (fun v : ℕ => circleNorm (a * (v : ℝ) + b) ≤ δ)
    let fib (z : ℤ) : Finset ℕ :=
      S.filter (fun v : ℕ => round (a * (v : ℝ) + b) = z)
    have hcov : S ⊆ (Finset.Icc lo hi).biUnion fib := by
      intro v hv
      have hvm := (Finset.mem_filter.mp hv).1
      have hvc := (Finset.mem_filter.mp hv).2
      rw [circleNorm_eq_abs_sub_round, abs_le] at hvc
      have h1 : (M : ℝ) ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hvm).1
      have h2 : (v : ℝ) ≤ ((M + W : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hvm).2.le
      refine Finset.mem_biUnion.mpr ⟨round (a * (v : ℝ) + b), ?_, ?_⟩
      · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Int.ceil_le.mpr (by nlinarith)
        · exact Int.le_floor.mpr (by nlinarith)
      · exact Finset.mem_filter.mpr ⟨hv, rfl⟩
    have hfib_card (z : ℤ) : ((fib z).card : ℝ) ≤ 2 * δ / a + 1 := by
      let vlo : ℤ := ⌈((z : ℝ) - b - δ) / a⌉
      let vhi : ℤ := ⌊((z : ℝ) - b + δ) / a⌋
      have hsub : (fib z).image (fun v : ℕ => (v : ℤ)) ⊆ Finset.Icc vlo vhi := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have hvc := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hvr := (Finset.mem_filter.mp hv).2
        rw [circleNorm_eq_abs_sub_round, hvr, abs_le] at hvc
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Int.ceil_le.mpr (by rw [div_le_iff₀ ha]; push_cast; linarith)
        · exact Int.le_floor.mpr (by rw [le_div_iff₀ ha]; push_cast; linarith)
      have hcard_img : (fib z).card ≤ (Finset.Icc vlo vhi).card := by
        rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))]
        exact Finset.card_le_card hsub
      have hIcc : ((Finset.Icc vlo vhi).card : ℝ) ≤ 2 * δ / a + 1 := by
        rw [Int.card_Icc]
        by_cases hle : vlo ≤ vhi
        · have hcast : (((vhi + 1 - vlo).toNat : ℕ) : ℝ) = ((vhi : ℝ) + 1) - (vlo : ℝ) := by
            have hnn : 0 ≤ vhi + 1 - vlo := by omega
            have h := Int.toNat_of_nonneg hnn
            have hR : (((vhi + 1 - vlo).toNat : ℤ) : ℝ) = (vhi + 1 - vlo : ℝ) := by exact_mod_cast h
            push_cast at hR ⊢; linarith
          rw [hcast]
          have h1 : (vhi : ℝ) ≤ ((z : ℝ) - b + δ) / a := Int.floor_le _
          have h2 : ((z : ℝ) - b - δ) / a ≤ (vlo : ℝ) := Int.le_ceil _
          have hdiff : ((z : ℝ) - b + δ) / a - ((z : ℝ) - b - δ) / a = 2 * δ / a := by
            field_simp [ha.ne']; ring
          linarith
        · have : (vhi + 1 - vlo).toNat = 0 := by omega
          simp only [this, Nat.cast_zero]; positivity
      exact (by exact_mod_cast hcard_img : ((fib z).card : ℝ) ≤ _).trans hIcc
    have hz_card : ((Finset.Icc lo hi).card : ℝ) ≤ a * (W : ℝ) + 2 := by
      rw [Int.card_Icc]
      by_cases hle : lo ≤ hi
      · have hcast : (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((hi : ℝ) + 1) - (lo : ℝ) := by
          have hnn : 0 ≤ hi + 1 - lo := by omega
          have h := Int.toNat_of_nonneg hnn
          have hR : (((hi + 1 - lo).toNat : ℤ) : ℝ) = (hi + 1 - lo : ℝ) := by exact_mod_cast h
          push_cast at hR ⊢; linarith
        rw [hcast]
        have h1 : (hi : ℝ) ≤ a * ((M + W : ℕ) : ℝ) + b + δ := Int.floor_le _
        have h2 : a * (M : ℝ) + b - δ ≤ (lo : ℝ) := Int.le_ceil _
        push_cast at h1; linarith
      · have : (hi + 1 - lo).toNat = 0 := by omega
        simp only [this, Nat.cast_zero]; positivity
    calc (S.card : ℝ)
        ≤ (((Finset.Icc lo hi).biUnion fib).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
      _ ≤ ∑ z ∈ Finset.Icc lo hi, ((fib z).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Finset.Icc lo hi, (2 * δ / a + 1) := Finset.sum_le_sum fun z _ => hfib_card z
      _ = ((Finset.Icc lo hi).card : ℝ) * (2 * δ / a + 1) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a * (W : ℝ) + 2) * (2 * δ / a + 1) :=
          mul_le_mul_of_nonneg_right hz_card (by positivity)
  rcases lt_or_gt_of_ne hu with hneg | hgt
  · have hfilt : (Finset.Ico M (M + W)).filter (fun v : ℕ => circleNorm (u * (v : ℝ) + c') ≤ δ) =
        (Finset.Ico M (M + W)).filter (fun v : ℕ => circleNorm ((-u) * (v : ℝ) + (-c')) ≤ δ) := by
      apply Finset.filter_congr; intro v _
      rw [show (-u) * (v : ℝ) + (-c') = -(u * (v : ℝ) + c') by ring, circleNorm_neg]
    rw [hfilt, abs_of_neg hneg]
    exact hpos (-u) (-c') (by linarith)
  · rw [abs_of_pos hgt]
    exact hpos u c' hgt

/-- Proportion form of `card_affine_near_int_le`. -/
theorem affine_near_int_proportion_le (M W : ℕ) (hW : 1 ≤ W) {u c' δ : ℝ} (hu : u ≠ 0)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (((Finset.Ico M (M + W)).filter
        (fun v : ℕ => circleNorm (u * (v : ℝ) + c') ≤ δ)).card : ℝ) / (W : ℝ) ≤
      2 * δ + |u| + (2 + 2 / |u|) / (W : ℝ) := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have h := card_affine_near_int_le M W (c' := c') hu hδ0 hδ1
  have habs : 0 < |u| := abs_pos.mpr hu
  have hexp : (|u| * (W : ℝ) + 2) * (2 * δ / |u| + 1) =
      (2 * δ + |u|) * (W : ℝ) + (4 * δ / |u| + 2) := by
    field_simp [habs.ne']; ring
  have hnum : (|u| * (W : ℝ) + 2) * (2 * δ / |u| + 1) ≤
      (2 * δ + |u|) * (W : ℝ) + (2 + 2 / |u|) := by
    rw [hexp]
    have : 4 * δ / |u| ≤ 2 / |u| := div_le_div_of_nonneg_right (by linarith) habs.le
    linarith
  calc _ ≤ ((2 * δ + |u|) * (W : ℝ) + (2 + 2 / |u|)) / (W : ℝ) :=
        div_le_div_of_nonneg_right (h.trans hnum) hWR.le
    _ = 2 * δ + |u| + (2 + 2 / |u|) / (W : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hWR.ne']

/-- Paper: `b:rational-affine` (`appendices/integer-affine.tex`). Complete-period bound for a
reduced fraction `p / d` (`gcd(|p|, d) = 1`, `d ≥ 1`). -/
theorem card_rational_near_int_le (M W : ℕ) {p : ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime p.natAbs d) (c' : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (((Finset.Ico M (M + W)).filter
        (fun v : ℕ => circleNorm ((p : ℝ) / (d : ℝ) * (v : ℝ) + c') ≤ δ)).card : ℝ) ≤
      ((W : ℝ) / (d : ℝ) + 1) * (6 * δ * (d : ℝ) + 3) := by
  classical
  haveI : NeZero d := ⟨by omega⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let fc : ℝ := Int.fract c'
  have hfc0 : 0 ≤ fc := Int.fract_nonneg c'
  have hfc1 : fc < 1 := Int.fract_lt_one c'
  -- Count residues r : ZMod d with circleNorm (r.val / d + fc) ≤ δ
  let badR : Finset (ZMod d) :=
    Finset.univ.filter (fun r : ZMod d => circleNorm ((r.val : ℝ) / (d : ℝ) + fc) ≤ δ)
  have hbadR : (badR.card : ℝ) ≤ 6 * δ * (d : ℝ) + 3 := by
    let fib (j : ℤ) : Finset (ZMod d) :=
      Finset.univ.filter (fun r : ZMod d => |(r.val : ℝ) / (d : ℝ) + fc - (j : ℝ)| ≤ δ)
    have hsub : badR ⊆ (Finset.Icc (0 : ℤ) 2).biUnion fib := by
      intro r hr
      have hc := (Finset.mem_filter.mp hr).2
      rw [circleNorm_eq_abs_sub_round] at hc
      let j := round ((r.val : ℝ) / (d : ℝ) + fc)
      have hr0 : (0 : ℝ) ≤ (r.val : ℝ) / (d : ℝ) := by positivity
      have hr1 : (r.val : ℝ) / (d : ℝ) < 1 :=
        (div_lt_one hdR).mpr (by exact_mod_cast ZMod.val_lt r)
      have hja := abs_le.mp hc
      have hj0 : (0 : ℤ) ≤ j := by
        by_contra hlt; push_neg at hlt
        have : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        linarith
      have hj2 : j ≤ 2 := by
        by_contra hgt; push_neg at hgt
        have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
        linarith
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj0, hj2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    have hfib (j : ℤ) : ((fib j).card : ℝ) ≤ 2 * δ * (d : ℝ) + 1 := by
      let rlo : ℤ := ⌈(d : ℝ) * ((j : ℝ) - fc - δ)⌉
      let rhi : ℤ := ⌊(d : ℝ) * ((j : ℝ) - fc + δ)⌋
      have himg : (fib j).image (fun r : ZMod d => (r.val : ℤ)) ⊆ Finset.Icc rlo rhi := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
        have hc := abs_le.mp (Finset.mem_filter.mp hr).2
        refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
        · have := mul_le_mul_of_nonneg_left hc.1 hdR.le
          have heq : (d : ℝ) * ((r.val : ℝ) / (d : ℝ) + fc - (j : ℝ)) =
              (r.val : ℝ) + (d : ℝ) * (fc - (j : ℝ)) := by field_simp [hdR.ne']; ring
          push_cast; linarith
        · have := mul_le_mul_of_nonneg_left hc.2 hdR.le
          have heq : (d : ℝ) * ((r.val : ℝ) / (d : ℝ) + fc - (j : ℝ)) =
              (r.val : ℝ) + (d : ℝ) * (fc - (j : ℝ)) := by field_simp [hdR.ne']; ring
          push_cast; linarith
      have hinj : Function.Injective (fun r : ZMod d => (r.val : ℤ)) :=
        fun _ _ h => ZMod.val_injective d (Int.ofNat.inj h)
      have hcard_le : (fib j).card ≤ (Finset.Icc rlo rhi).card := by
        rw [← Finset.card_image_of_injective _ hinj]
        exact Finset.card_le_card himg
      have hIcc : ((Finset.Icc rlo rhi).card : ℝ) ≤ 2 * δ * (d : ℝ) + 1 := by
        rw [Int.card_Icc]
        by_cases hle : rlo ≤ rhi
        · have hcast : (((rhi + 1 - rlo).toNat : ℕ) : ℝ) = ((rhi : ℝ) + 1) - (rlo : ℝ) := by
            have h := Int.toNat_of_nonneg (show 0 ≤ rhi + 1 - rlo by omega)
            have hR : (((rhi + 1 - rlo).toNat : ℤ) : ℝ) = (rhi + 1 - rlo : ℝ) := by exact_mod_cast h
            push_cast at hR ⊢; linarith
          rw [hcast]
          have h1 : (rhi : ℝ) ≤ (d : ℝ) * ((j : ℝ) - fc + δ) := Int.floor_le _
          have h2 : (d : ℝ) * ((j : ℝ) - fc - δ) ≤ (rlo : ℝ) := Int.le_ceil _
          linarith
        · have : (rhi + 1 - rlo).toNat = 0 := by omega
          simp only [this, Nat.cast_zero]; positivity
      exact (by exact_mod_cast hcard_le : ((fib j).card : ℝ) ≤ _).trans hIcc
    calc (badR.card : ℝ)
        ≤ (((Finset.Icc (0 : ℤ) 2).biUnion fib).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.Icc (0 : ℤ) 2, ((fib j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc (0 : ℤ) 2, (2 * δ * (d : ℝ) + 1) :=
            Finset.sum_le_sum fun j _ => hfib j
      _ = 3 * (2 * δ * (d : ℝ) + 1) := by
            have hc : (Finset.Icc (0 : ℤ) 2).card = 3 := by decide
            simp only [Finset.sum_const, hc, nsmul_eq_mul]; norm_num
      _ = 6 * δ * (d : ℝ) + 3 := by ring
  -- Cover [M, M + W) by W / d + 1 complete blocks of length d
  let K : ℕ := W / d + 1
  let bad := (Finset.Ico M (M + W)).filter
    (fun v : ℕ => circleNorm ((p : ℝ) / (d : ℝ) * (v : ℝ) + c') ≤ δ)
  let block (t : ℕ) : Finset ℕ :=
    (Finset.Ico (M + t * d) (M + t * d + d)).filter
      (fun v : ℕ => circleNorm ((p : ℝ) / (d : ℝ) * (v : ℝ) + c') ≤ δ)
  have hcov : bad ⊆ (Finset.range K).biUnion block := by
    intro v hv
    have hvm := Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1
    have hvc := (Finset.mem_filter.mp hv).2
    let t := (v - M) / d
    have ht_lt : t < K := by
      have : (v - M) / d ≤ W / d := Nat.div_le_div_right (by omega)
      omega
    have hlo : M + t * d ≤ v := by
      have := Nat.div_mul_le_self (v - M) d; dsimp [t]; omega
    have hhi : v < M + t * d + d := by
      have hm := Nat.mod_lt (v - M) (show 0 < d by omega)
      have hd' := Nat.div_add_mod (v - M) d
      rw [mul_comm] at hd'
      have : v - M < t * d + d := by dsimp [t]; omega
      omega
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hvc⟩⟩
  have hunit : IsUnit (p : ZMod d) := by
    have hgcd : Int.gcd p (d : ℤ) = 1 := by
      simpa [Int.gcd, Int.natAbs_natCast] using hcop.gcd_eq_one
    have hbez : (1 : ℤ) = p * Int.gcdA p (d : ℤ) + (d : ℤ) * Int.gcdB p (d : ℤ) := by
      have := Int.gcd_eq_gcd_ab p (d : ℤ); rwa [hgcd, Nat.cast_one] at this
    refine ⟨⟨(p : ZMod d), (Int.gcdA p (d : ℤ) : ZMod d), ?_, ?_⟩, rfl⟩
    · have := congrArg (fun x : ℤ => (x : ZMod d)) hbez; push_cast at this; simpa using this.symm
    · have := congrArg (fun x : ℤ => (x : ZMod d)) hbez; push_cast at this; simpa [mul_comm] using this.symm
  have hblock (t : ℕ) : (block t).card ≤ badR.card := by
    let φ (v : ℕ) : ZMod d := (p : ZMod d) * (v : ZMod d)
    have hmaps : ∀ v ∈ block t, φ v ∈ badR := by
      intro v hv
      have hvc := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcn_eq : circleNorm ((p : ℝ) / (d : ℝ) * (v : ℝ) + c') =
          circleNorm (((φ v).val : ℝ) / (d : ℝ) + fc) := by
        have h1 : ((φ v).val : ℤ) = (p * (v : ℤ)) % (d : ℤ) := by
          have hφ : φ v = ((p * (v : ℤ) : ℤ) : ZMod d) := by dsimp [φ]; push_cast; rfl
          rw [hφ]; exact ZMod.val_intCast _
        have hdiv := Int.emod_add_mul_ediv (p * (v : ℤ)) (d : ℤ)
        have h1R : ((φ v).val : ℝ) = (((p * (v : ℤ)) % (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
        have hdivR : (((p * (v : ℤ)) % (d : ℤ) : ℤ) : ℝ) +
            (d : ℝ) * (((p * (v : ℤ)) / (d : ℤ) : ℤ) : ℝ) = (p : ℝ) * (v : ℝ) := by
          exact_mod_cast hdiv
        have hsub : (p : ℝ) / (d : ℝ) * (v : ℝ) + c' =
            (((φ v).val : ℝ) / (d : ℝ) + fc) +
              ((((p * (v : ℤ)) / (d : ℤ) + ⌊c'⌋ : ℤ)) : ℝ) := by
          have hfl : c' = fc + (⌊c'⌋ : ℝ) := (Int.fract_add_floor c').symm
          rw [h1R, Int.cast_add, div_mul_eq_mul_div, ← hdivR]
          conv_lhs => rw [hfl]
          field_simp [hdR.ne']
          ring
        rw [hsub, circleNorm_add_int]
      rwa [← hcn_eq]
    have hinj : Set.InjOn φ (block t) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hv₁).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hv₂).1
      have hcancel : (v₁ : ZMod d) = (v₂ : ZMod d) := hunit.mul_left_cancel heq
      have hs1 : v₁ - (M + t * d) < d := by omega
      have hs2 : v₂ - (M + t * d) < d := by omega
      have hc' : ((v₁ - (M + t * d) : ℕ) : ZMod d) = ((v₂ - (M + t * d) : ℕ) : ZMod d) := by
        rw [Nat.cast_sub h1.1, Nat.cast_sub h2.1, hcancel]
      have hmd : (v₁ - (M + t * d)) % d = (v₂ - (M + t * d)) % d := by
        simpa [ZMod.val_natCast] using congrArg ZMod.val hc'
      rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hmd
      omega
    exact Finset.card_le_card_of_injOn φ hmaps hinj
  have hK_le : (K : ℝ) ≤ (W : ℝ) / (d : ℝ) + 1 := by
    dsimp [K]; push_cast
    have : ((W / d : ℕ) : ℝ) ≤ (W : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self W d
    linarith
  calc (bad.card : ℝ)
      ≤ (((Finset.range K).biUnion block).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
    _ ≤ ∑ t ∈ Finset.range K, ((block t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.range K, (badR.card : ℝ) :=
          Finset.sum_le_sum fun t _ => by exact_mod_cast hblock t
    _ = (K : ℝ) * (badR.card : ℝ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((W : ℝ) / (d : ℝ) + 1) * (6 * δ * (d : ℝ) + 3) :=
          mul_le_mul hK_le hbadR (Nat.cast_nonneg _) (by positivity)

/-- Proportion form of `card_rational_near_int_le`. -/
theorem rational_near_int_proportion_le (M W : ℕ) (hW : 1 ≤ W) {p : ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime p.natAbs d) (c' : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (((Finset.Ico M (M + W)).filter
        (fun v : ℕ => circleNorm ((p : ℝ) / (d : ℝ) * (v : ℝ) + c') ≤ δ)).card : ℝ) / (W : ℝ) ≤
      6 * δ + 3 / (d : ℝ) + 6 * (d : ℝ) / (W : ℝ) := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h := card_rational_near_int_le M W hd hcop c' hδ0 hδ1
  have hexp : ((W : ℝ) / (d : ℝ) + 1) * (6 * δ * (d : ℝ) + 3) =
      (6 * δ + 3 / (d : ℝ)) * (W : ℝ) + (6 * δ * (d : ℝ) + 3) := by
    field_simp [hdR.ne']
  have hnum : (6 * δ * (d : ℝ) + 3) ≤ 6 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  calc _ ≤ ((6 * δ + 3 / (d : ℝ)) * (W : ℝ) + 6 * (d : ℝ)) / (W : ℝ) :=
        div_le_div_of_nonneg_right (h.trans (by linarith [hexp])) hWR.le
    _ = 6 * δ + 3 / (d : ℝ) + 6 * (d : ℝ) / (W : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hWR.ne']

/-- Paper: `b:rational-affine` (`appendices/integer-affine.tex`). Exact reduced-denominator
bounds for `u = (A / B) * m * (k / U' + l / T_*)` with `l ≠ 0`. -/
theorem rationalAffine_reduced_den_bounds {A : ℤ} (hA : 0 < A) {B m U' Tstar : ℕ}
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hU : 1 ≤ U') (hT : 1 ≤ Tstar) (k l : ℤ) (hl : l ≠ 0) :
    ∃ (p : ℤ) (d : ℕ), 1 ≤ d ∧ Nat.Coprime p.natAbs d ∧
      (A : ℝ) / (B : ℝ) * (m : ℝ) * ((k : ℝ) / (U' : ℝ) + (l : ℝ) / (Tstar : ℝ)) =
        (p : ℝ) / (d : ℝ) ∧
      (Tstar : ℝ) / ((A : ℝ) * (m : ℝ) * |(l : ℝ)| * (U' : ℝ)) ≤ (d : ℝ) ∧
      d ≤ B * U' * Tstar := by
  let num : ℤ := A * (m : ℤ) * (k * (Tstar : ℤ) + l * (U' : ℤ))
  let den : ℕ := B * U' * Tstar
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  let g : ℕ := Nat.gcd num.natAbs den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hden_pos
  have hg_num : (g : ℤ) ∣ num :=
    (Int.natCast_dvd.mpr (Nat.gcd_dvd_left num.natAbs den))
  have hg_den : g ∣ den := Nat.gcd_dvd_right num.natAbs den
  let p : ℤ := num / (g : ℤ)
  let d : ℕ := den / g
  have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hden_pos hg_den) hg_pos
  have hp_eq : num = (g : ℤ) * p := (Int.mul_ediv_cancel' hg_num).symm
  have hd_eq : den = g * d := (Nat.mul_div_cancel' hg_den).symm
  have hp_natAbs : p.natAbs = num.natAbs / g := by
    have h1 : num.natAbs = g * p.natAbs := by
      rw [hp_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.eq_div_of_mul_eq_right hg_pos.ne' h1.symm)
  have hcop : Nat.Coprime p.natAbs d := by
    rw [hp_natAbs]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  have heq_real :
      (A : ℝ) / (B : ℝ) * (m : ℝ) * ((k : ℝ) / (U' : ℝ) + (l : ℝ) / (Tstar : ℝ)) =
        (p : ℝ) / (d : ℝ) := by
    have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
    have hUR : (U' : ℝ) ≠ 0 := by exact_mod_cast (show U' ≠ 0 by omega)
    have hTR : (Tstar : ℝ) ≠ 0 := by exact_mod_cast (show Tstar ≠ 0 by omega)
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hdenR : (den : ℝ) = (g : ℝ) * (d : ℝ) := by exact_mod_cast hd_eq
    have hnumR : (num : ℝ) = (g : ℝ) * (p : ℝ) := by exact_mod_cast hp_eq
    have hfrac : (num : ℝ) / (den : ℝ) = (p : ℝ) / (d : ℝ) := by
      rw [hnumR, hdenR]; field_simp [hgR, hdR]
    rw [← hfrac]; dsimp [num, den]; push_cast; field_simp [hBR, hUR, hTR]
  have hd_lb : (Tstar : ℝ) / ((A : ℝ) * (m : ℝ) * |(l : ℝ)| * (U' : ℝ)) ≤ (d : ℝ) := by
    have hmul_eq : (d : ℤ) * num = p * (den : ℤ) := by
      have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      apply mul_left_cancel₀ hgZ
      have hdZ : (den : ℤ) = (g : ℤ) * (d : ℤ) := by exact_mod_cast hd_eq
      rw [hp_eq, hdZ]; ring
    have hdvd_num : (Tstar : ℤ) ∣ (d : ℤ) * num := by
      rw [hmul_eq]; exact ⟨p * (B : ℤ) * (U' : ℤ), by dsimp [den]; push_cast; ring⟩
    have hsplit : (d : ℤ) * num =
        (Tstar : ℤ) * ((d : ℤ) * A * (m : ℤ) * k) + (d : ℤ) * (A * (m : ℤ) * l * (U' : ℤ)) := by
      dsimp [num]; ring
    have hdvd_rem : (Tstar : ℤ) ∣ (d : ℤ) * (A * (m : ℤ) * l * (U' : ℤ)) := by
      rw [hsplit] at hdvd_num
      exact (dvd_add_right (dvd_mul_right _ _)).mp hdvd_num
    have hne : (d : ℤ) * (A * (m : ℤ) * l * (U' : ℤ)) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) ?_
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hA.ne' (by exact_mod_cast (show m ≠ 0 by omega))) hl) ?_
      exact_mod_cast (show U' ≠ 0 by omega)
    have hle_abs : Tstar ≤ ((d : ℤ) * (A * (m : ℤ) * l * (U' : ℤ))).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd_rem)
    have hle_R : (Tstar : ℝ) ≤ (d : ℝ) * ((A : ℝ) * (m : ℝ) * |(l : ℝ)| * (U' : ℝ)) := by
      have h : (Tstar : ℝ) ≤ ((((d : ℤ) * (A * (m : ℤ) * l * (U' : ℤ))).natAbs : ℕ) : ℝ) := by
        exact_mod_cast hle_abs
      have hcast : ((((d : ℤ) * (A * (m : ℤ) * l * (U' : ℤ))).natAbs : ℕ) : ℝ) =
          (d : ℝ) * ((A : ℝ) * (m : ℝ) * |(l : ℝ)| * (U' : ℝ)) := by
        rw [Nat.cast_natAbs]
        simp only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, abs_mul,
          abs_of_pos (by exact_mod_cast hd_pos : (0 : ℝ) < d),
          abs_of_pos (by exact_mod_cast hA : (0 : ℝ) < A),
          abs_of_pos (by exact_mod_cast (show 0 < m by omega) : (0 : ℝ) < m),
          abs_of_pos (by exact_mod_cast (show 0 < U' by omega) : (0 : ℝ) < U')]
      linarith
    have hden_pos' : 0 < (A : ℝ) * (m : ℝ) * |(l : ℝ)| * (U' : ℝ) := by
      have hlpos : 0 < |(l : ℝ)| := abs_pos.mpr (by exact_mod_cast hl)
      have hAR : (0 : ℝ) < A := by exact_mod_cast hA
      positivity
    exact (div_le_iff₀ hden_pos').mpr hle_R
  exact ⟨p, d, hd_pos, hcop, heq_real, hd_lb, Nat.div_le_self _ _⟩

end

end GelfondSarnak.Transfer
