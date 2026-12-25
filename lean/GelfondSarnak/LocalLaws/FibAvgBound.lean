import GelfondSarnak.LocalLaws.FibAvgMarkov
import GelfondSarnak.LocalLaws.FibLocA

/-!
# Block averaging: the bound by successful centres

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-block-averaging`, second paragraph
and `cllt:fibonacci-centers`.

* `fibavg_classAvg_norm_le`: by the factorization, the joint class average is bounded by the
  product of the separate class averages; at a centre where all offsets are good and all inputs
  are forced it is at most `1 - γ`;
* `fibavg_point_bound`: for fixed outer data with good centres `K_g`,
  `|∫ G| ≤ (1 - γ ρ^{d+1})^{#K_g}`, `ρ = 1/(4·2^{2B+1})` (centres `k ≥ B + 3`, so that the
  block `[k-B-1, k+B)`, with the prescribed digit `0` at `k-B-1`, carries Ostrowski digits);
* `fibBlockAveragingBound_holds`, `fibBlockAveraging_holds`.

Constants (only the implied constant depends on `M, C₁`): `c = 1/(2r)`, `c' = ρ^{d+1}/2`,
`K₀ = 3 max(M, 0) + 2 r |C₁| + 1`. The centre `k = B + 2` (if present) is not used for the
phase loss; this deviation from the paper only changes constants. The exceptional set is
"some external offset has at least `⌊m/(4r)⌋ + 1` bad centres"; its mass is estimated by the
union over subsets with the binomial bound `C(m, L) t^L ≤ (1+t)^m`, `t = 1/(8r)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Arithmetic -/

lemma fibavg_half_le_exp : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
  have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith

lemma fibavg_exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

lemma fibavg_small_le_exp : (128 : ℝ) / 10 ^ 4 ≤ Real.exp (-4) := by
  have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : 0 < Real.exp 1 := Real.exp_pos _
  have h4 : Real.exp 4 ≤ 10 ^ 4 / 128 := by
    rw [h1]
    have : Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ h3.le h2.le 4
    linarith [show (2.7182818286 : ℝ) ^ 4 ≤ 10 ^ 4 / 128 by norm_num]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  calc Real.exp 4 ≤ 10 ^ 4 / 128 := h4
    _ = ((128 : ℝ) / 10 ^ 4)⁻¹ := by norm_num

lemma fibavg_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(x * n)) := by
  have h := Real.add_one_le_exp (-x)
  calc (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = Real.exp (-(x * n)) := by rw [← Real.exp_nat_mul]; ring_nf

/-! ### The pointwise bound -/

lemma fibavg_avg_norm_le_one {n : ℕ} (s : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) : ‖((s.card : ℂ))⁻¹ * ∑ a ∈ s, f a‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ a ∈ s, f a‖ ≤ s.card := by
    calc ‖∑ a ∈ s, f a‖ ≤ ∑ a ∈ s, ‖f a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s, (1 : ℝ) := sum_le_sum fun a _ => hf a
      _ = s.card := by simp
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [h]; simp
  · have hpos : (0 : ℝ) < s.card := by exact_mod_cast h
    calc (s.card : ℝ)⁻¹ * ‖∑ a ∈ s, f a‖ ≤ (s.card : ℝ)⁻¹ * s.card :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

open Classical in
/-- Paper: cllt:fibonacci-block-averaging. The joint class average is the exterior factor
times the product of the separate class averages; at the good centres it is bounded by
`(1-γ)^{#forced good centres}`. -/
lemma fibavg_classAvg_norm_le {n : ℕ} {K Kg : Finset ℕ} (hKg : Kg ⊆ K)
    {cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ)} {G : (Fin n → ℝ) → ℂ}
    (ext : (Fin n → ℝ) → ℂ) (blk : ℕ → (Fin n → ℝ) → (Fin n → ℤ) → ℂ)
    (hext : ∀ x, ‖ext x‖ ≤ 1) (hblk : ∀ k x a, ‖blk k x a‖ ≤ 1)
    (hfac : ∀ x (a : ∀ k ∈ K, Fin n → ℤ), (∀ k (hk : k ∈ K), a k hk ∈ cls k x) →
      G (fibShift x (∑ k ∈ K.attach, a k.1 k.2)) = ext x * ∏ k ∈ K.attach, blk k.1 x (a k.1 k.2))
    (F : ℕ → Set (Fin n → ℝ)) {γ : ℝ}
    (hforce : ∀ k ∈ Kg, ∀ x ∈ F k,
      ‖((cls k x).card : ℂ)⁻¹ * ∑ a ∈ cls k x, blk k x a‖ ≤ 1 - γ) (x : Fin n → ℝ) :
    ‖fibClassAvg n K cls G x‖ ≤ (1 - γ) ^ (Kg.filter fun k => x ∈ F k).card := by
  set avg : ℕ → ℂ := fun k => ((cls k x).card : ℂ)⁻¹ * ∑ a ∈ cls k x, blk k x a
  have e : fibClassAvg n K cls G x = ext x * ∏ k ∈ K, avg k := by
    unfold fibClassAvg
    rw [sum_congr rfl (fun a ha => hfac x a (fun k hk => mem_pi.mp ha k hk)), ← mul_sum,
      ← prod_sum K (fun k => cls k x) (fun k b => blk k x b)]
    simp only [avg]
    rw [prod_mul_distrib, prod_inv_distrib]; ring
  have hav1 : ∀ k, ‖avg k‖ ≤ 1 := fun k => fibavg_avg_norm_le_one _ _ fun a => hblk k x a
  rw [e, norm_mul, norm_prod]
  have hP : ∏ k ∈ K, ‖avg k‖ ≤ ∏ k ∈ Kg, ‖avg k‖ := by
    rw [← prod_sdiff hKg]
    refine mul_le_of_le_one_left (prod_nonneg fun k _ => norm_nonneg _) ?_
    exact prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => hav1 k
  have hQ : ∏ k ∈ Kg, ‖avg k‖ ≤ ∏ k ∈ Kg, (if x ∈ F k then 1 - γ else 1) :=
    prod_le_prod₀ (fun k _ => norm_nonneg _) fun k hk => by
      split_ifs with hx
      · exact hforce k hk x hx
      · exact hav1 k
  have hR : ∏ k ∈ Kg, (if x ∈ F k then 1 - γ else (1 : ℝ)) =
      (1 - γ) ^ (Kg.filter fun k => x ∈ F k).card := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  calc ‖ext x‖ * ∏ k ∈ K, ‖avg k‖ ≤ 1 * ∏ k ∈ K, ‖avg k‖ :=
        mul_le_mul_of_nonneg_right (hext x) (prod_nonneg fun k _ => norm_nonneg _)
    _ ≤ (1 - γ) ^ (Kg.filter fun k => x ∈ F k).card := by
        rw [one_mul, ← hR]; exact hP.trans hQ

/-- The forcing event of the inputs at the centre `k` (with the digit `0` at `k - B - 1`). -/
def fibavgForced {d : ℕ} (B : ℕ) (force : ℕ → Fin (d + 1) → ℕ → ℕ) (k : ℕ) :
    Set (Fin (d + 1) → ℝ) :=
  {x | ∀ i, COst.costkBlk fibOneA (k - B - 2) (k + B - 1) (fibavgW (force k i)) (x i)}

lemma fibavgForced_measurable {d : ℕ} (B : ℕ) (force : ℕ → Fin (d + 1) → ℕ → ℕ) (k : ℕ) :
    MeasurableSet (fibavgForced B force k) := by
  have : fibavgForced B force k = ⋂ i, (fun x : Fin (d + 1) → ℝ => x i) ⁻¹'
      {y | COst.costkBlk fibOneA (k - B - 2) (k + B - 1) (fibavgW (force k i)) y} := by
    ext x; simp [fibavgForced]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i)
    (COst.costk_blk_measurable fibOneA_bounded _ _ _)

lemma fibavg_rho_le_quarter (B : ℕ) : COst.costkRho 1 B ≤ 1 / 4 := by
  unfold COst.costkRho
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) ^ (2 * B + 1) := one_le_pow₀ (by norm_num)
  linarith

open Classical in
/-- Paper: cllt:fibonacci-block-averaging. For fixed outer data: if at every centre of `K_g`
(all `≥ B + 3`, separated) the forced inputs give class averages of modulus `≤ 1 - γ`, then
`|∫_{[0,1)^{d+1}} G| ≤ (1 - γ ρ^{d+1})^{#K_g}`. -/
theorem fibavg_point_bound {d B : ℕ} {K Kg : Finset ℕ} (hKg : Kg ⊆ K)
    (hKgB : ∀ k ∈ Kg, B + 3 ≤ k) (hsep : ∀ k ∈ K, ∀ k' ∈ K, k < k' → k + 2 * B + 1 ≤ k')
    {cls : ℕ → (Fin (d + 1) → ℝ) → Finset (Fin (d + 1) → ℤ)} (hcls : FibClasses (d + 1) K cls)
    {G : (Fin (d + 1) → ℝ) → ℂ} (hGm : Measurable G) (hG1 : ∀ x, ‖G x‖ ≤ 1)
    (hGp : ∀ x (m : Fin (d + 1) → ℤ), G (x + fibCastZ m) = G x)
    (ext : (Fin (d + 1) → ℝ) → ℂ) (blk : ℕ → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℤ) → ℂ)
    (hext : ∀ x, ‖ext x‖ ≤ 1) (hblk : ∀ k x a, ‖blk k x a‖ ≤ 1)
    (hfac : ∀ x (a : ∀ k ∈ K, Fin (d + 1) → ℤ), (∀ k (hk : k ∈ K), a k hk ∈ cls k x) →
      G (fibShift x (∑ k ∈ K.attach, a k.1 k.2)) = ext x * ∏ k ∈ K.attach, blk k.1 x (a k.1 k.2))
    (force : ℕ → Fin (d + 1) → ℕ → ℕ) (hlegal : ∀ k ∈ K, ∀ i, FibLegalOn (force k i) (k - B) (k + B))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hforce : ∀ k ∈ Kg, ∀ x : Fin (d + 1) → ℝ, (∀ i, fibCircWordOn (k - B) (k + B) (x i) = force k i) →
      ‖((cls k x).card : ℂ)⁻¹ * ∑ a ∈ cls k x, blk k x a‖ ≤ 1 - γ) :
    ‖∫ x in fibCube (d + 1), G x‖ ≤ (1 - γ * COst.costkRho 1 B ^ (d + 1)) ^ Kg.card := by
  set F := fibavgForced B force
  have hforce' : ∀ k ∈ Kg, ∀ x ∈ F k,
      ‖((cls k x).card : ℂ)⁻¹ * ∑ a ∈ cls k x, blk k x a‖ ≤ 1 - γ := by
    intro k hk x hx
    refine hforce k hk x fun i => ?_
    exact fibavg_blk_word (hlegal k (hKg hk) i) (by have := hKgB k hk; omega) (hx i)
  rw [fibBlockAveragingIdentity_holds (d + 1) K cls G hcls hGm hGp ⟨1, hG1⟩]
  have hpt := fibavg_classAvg_norm_le hKg ext blk hext hblk hfac F hforce'
  have hγ'0 : 0 ≤ 1 - γ := by linarith
  have hmF := fibavg_pow_card_measurable Kg (fun k x => x ∈ F k)
    (fun k => fibavgForced_measurable B force k) (1 - γ)
  have hint : Integrable (fun x => (1 - γ) ^ (Kg.filter fun k => x ∈ F k).card)
      (volume.restrict (fibCube (d + 1))) :=
    Integrable.of_bound hmF.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ'0 _)]
      exact pow_le_one₀ hγ'0 (by linarith))
  have hmulti := fibavg_oneD_multi (fun k => k - B - 2) (fun k => k + B - 1)
    (COst.costk_rho_pos 1 B).le ((fibavg_rho_le_quarter B).trans (by norm_num)) (d + 1)
    (fun k i => fibavgW (force k i)) (1 - γ) hγ'0 (by linarith) Kg
    (fun k hk => ⟨fun i => fibavg_blkWord (hlegal k (hKg hk) i)
        (by have := hKgB k hk; omega) (by have := hKgB k hk; omega), by
      have h := COst.costk_rho_le fibOneA_bounded (k := k - 1) (B := B)
        (by have := hKgB k hk; omega)
      rwa [show k - 1 - B - 1 = k - B - 2 by omega, show k - 1 + B = k + B - 1 by
        have := hKgB k hk; omega] at h⟩)
    (fun k hk k' hk' hl => by
      have := hsep k (hKg hk) k' (hKg hk') hl; have := hKgB k hk; omega)
  calc ‖∫ x in fibCube (d + 1), fibClassAvg (d + 1) K cls G x‖
      ≤ ∫ x in fibCube (d + 1), ‖fibClassAvg (d + 1) K cls G x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in fibCube (d + 1), (1 - γ) ^ (Kg.filter fun k => x ∈ F k).card :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hint (ae_of_all _ hpt)
    _ = ∫ x in fibCube (d + 1), (1 - γ) ^ (Kg.filter fun k =>
          ∀ i, COst.costkBlk fibOneA (k - B - 2) (k + B - 1) (fibavgW (force k i)) (x i)).card := by
        congr 1; funext x; congr 2
        exact filter_congr_decidable _ _ _ |>.symm.trans (filter_congr fun k _ => Iff.rfl)
    _ ≤ (1 - (1 - (1 - γ)) * COst.costkRho 1 B ^ (d + 1)) ^ Kg.card := hmulti
    _ = (1 - γ * COst.costkRho 1 B ^ (d + 1)) ^ Kg.card := by ring_nf

/-! ### Auxiliary facts -/

lemma fibavg_blk_nonempty {lo hi : ℕ} {W : ℕ → ℕ} (hW : COst.CostkBlkWord fibOneA lo hi W) :
    ∃ y, COst.costkBlk fibOneA lo hi W y := by
  by_contra h
  push_neg at h
  have hcond := COst.costk_cond_ge fibOneA_bounded hW (f := fun _ => (1 : ℝ))
    (fun _ => ⟨zero_le_one, le_rfl⟩)
  have he : {x | COst.costkBlk fibOneA lo hi W x} = ∅ := Set.eq_empty_of_forall_notMem h
  rw [he] at hcond
  have h1 := COst.cost_q_pos_real fibOneA_bounded lo
  have h2 := COst.cost_q_pos_real fibOneA_bounded hi
  simp only [Set.indicator_empty, mul_zero, integral_zero, integral_const, MeasurableSet.univ,
    Measure.restrict_apply, Set.univ_inter, Real.volume_Ico, smul_eq_mul, mul_one] at hcond
  have : (0 : ℝ) < COst.q fibOneA lo / (4 * COst.q fibOneA hi) := by positivity
  simp [Measure.real] at hcond
  linarith

lemma fibavg_wordOn_measurable' (lo hi : ℕ) (S : Set (ℕ → ℕ)) :
    MeasurableSet {y : ℝ | fibCircWordOn lo hi y ∈ S} := by
  by_cases hhi : 2 ≤ hi
  · exact fibavg_wordOn_measurable hhi S
  · have e : ∀ y : ℝ, fibCircWordOn lo hi y = fun _ => 0 := fun y => by
      funext i
      unfold fibCircWordOn
      split_ifs with h
      · unfold fibCircDigit; exact fibDigit_small (by omega)
      · rfl
    simp_rw [e]
    exact MeasurableSet.const _

/-! ### Counting the good centres -/

lemma fibavg_count {r B : ℕ} {K : Finset ℕ} (hK : ∀ k ∈ K, B + 2 ≤ k)
    (bad : Fin r → ℕ → Prop) [∀ j, DecidablePred (bad j)] (Kg : Finset ℕ)
    (hKg : ∀ k ∈ K, B + 3 ≤ k → (∀ j : Fin r, j.val ≠ 0 → ¬ bad j k) → k ∈ Kg)
    (hbad : ∀ j : Fin r, j.val ≠ 0 →
      (K.filter fun k => bad j k).card < K.card / (4 * r) + 1) :
    K.card ≤ Kg.card + 1 + K.card / 4 := by
  classical
  set m := K.card
  set J := (univ : Finset (Fin r)).filter fun j => j.val ≠ 0
  have hsub : K ⊆ Kg ∪ K.filter (fun k => k < B + 3) ∪
      J.biUnion fun j => K.filter fun k => bad j k := by
    intro k hk
    by_cases h1 : B + 3 ≤ k
    · by_cases h2 : ∀ j : Fin r, j.val ≠ 0 → ¬ bad j k
      · exact mem_union_left _ (mem_union_left _ (hKg k hk h1 h2))
      · push_neg at h2
        obtain ⟨j, hj, hjb⟩ := h2
        exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩,
          mem_filter.mpr ⟨hk, hjb⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk, by omega⟩))
  have hc1 : (K.filter fun k => k < B + 3).card ≤ 1 := by
    refine (card_le_card (show K.filter (fun k => k < B + 3) ⊆ {B + 2} from fun k hk => ?_)).trans
      (by simp)
    obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
    have := hK k hk1
    rw [mem_singleton]; omega
  have hc2 : (J.biUnion fun j => K.filter fun k => bad j k).card ≤ r * (m / (4 * r)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ j ∈ J, (K.filter fun k => bad j k).card ≤ ∑ j ∈ J, (m / (4 * r)) :=
          sum_le_sum fun j hj => by have := hbad j (mem_filter.mp hj).2; omega
      _ = J.card * (m / (4 * r)) := by rw [sum_const, smul_eq_mul]
      _ ≤ r * (m / (4 * r)) := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp))
  have hc3 : r * (m / (4 * r)) ≤ m / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc r * (m / (4 * r)) * 4 = m / (4 * r) * (4 * r) := by ring
      _ ≤ m := Nat.div_mul_le_self _ _
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) le_rfl))
  omega

/-! ### Arithmetic of the exceptional mass -/

lemma fibavg_exc_arith {r m W L₁ : ℕ} (hr : 1 ≤ r) (hmW : m ≤ W) (hW : 1 ≤ W)
    (hL : (m : ℝ) < 4 * r * L₁) :
    (1 + 1 / (8 * (r : ℝ))) ^ m * (16 * (1 / (10 ^ 4 * (r : ℝ))) / (1 / (8 * (r : ℝ)))) ^ L₁ +
      (COst.q fibOneA (W - 1) : ℝ) * (φ ^ W) ^ (-3 : ℝ) ≤
      2 * Real.exp (-(1 / (2 * (r : ℝ)) * m)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hr0.ne'
  have hA : (1 + 1 / (8 * (r : ℝ))) ^ m ≤ Real.exp (m * (1 / (8 * r))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (8 * (r : ℝ)))]) m
  have hB16 : 16 * (1 / (10 ^ 4 * (r : ℝ))) / (1 / (8 * (r : ℝ))) = 128 / 10 ^ 4 := by
    field_simp; ring
  have hB : (16 * (1 / (10 ^ 4 * (r : ℝ))) / (1 / (8 * (r : ℝ)))) ^ L₁ ≤ Real.exp (L₁ * (-4)) := by
    rw [hB16, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) fibavg_small_le_exp L₁
  have hAB : (1 + 1 / (8 * (r : ℝ))) ^ m * (16 * (1 / (10 ^ 4 * (r : ℝ))) / (1 / (8 * (r : ℝ)))) ^ L₁
      ≤ Real.exp (-(1 / (2 * (r : ℝ)) * m)) := by
    calc (1 + 1 / (8 * (r : ℝ))) ^ m * (16 * (1 / (10 ^ 4 * (r : ℝ))) / (1 / (8 * (r : ℝ)))) ^ L₁
        ≤ Real.exp (m * (1 / (8 * r))) * Real.exp (L₁ * (-4)) :=
          mul_le_mul hA hB (by positivity) (Real.exp_pos _).le
      _ = Real.exp (m * (1 / (8 * r)) + L₁ * (-4)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / (2 * (r : ℝ)) * m)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (m : ℝ) / r < 4 * L₁ := by
            rw [div_lt_iff₀ hr0]; linarith
          have h2 : (m : ℝ) * (1 / (8 * r)) = (m / r) / 8 := by field_simp
          have h3 : 1 / (2 * (r : ℝ)) * m = (m / r) / 2 := by field_simp
          rw [h2, h3]
          have : 0 ≤ (m : ℝ) / r := by positivity
          linarith
  have hq : (COst.q fibOneA (W - 1) : ℝ) * (φ ^ W) ^ (-3 : ℝ) ≤
      Real.exp (-(1 / (2 * (r : ℝ)) * m)) := by
    rw [fib_q, show W - 1 + 1 = W by omega]
    have e : ((φ ^ W : ℝ)) ^ (-3 : ℝ) = (φ ^ (3 * W))⁻¹ := by
      rw [Real.rpow_neg (by positivity), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← pow_mul, mul_comm]
    rw [e]
    have hφ := fib_le_phi_pow W
    have hφpos : 0 < φ := Real.goldenRatio_pos
    have h1 : (Nat.fib W : ℝ) * (φ ^ (3 * W))⁻¹ ≤ φ ^ W * (φ ^ (3 * W))⁻¹ :=
      mul_le_mul_of_nonneg_right hφ (by positivity)
    have h2 : φ ^ W * (φ ^ (3 * W))⁻¹ = ((φ ^ 2) ^ W)⁻¹ := by
      rw [← pow_mul, show 3 * W = W + 2 * W by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, mul_comm 2 W, pow_mul]
    have h3 : Real.exp (1 / 2) ≤ φ ^ 2 := by
      rw [Real.goldenRatio_sq]; linarith [fibavg_exp_half_le_two, Real.one_lt_goldenRatio]
    have h4 : ((φ ^ 2) ^ W)⁻¹ ≤ (Real.exp (1 / 2) ^ W)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le h3 W)
    have h5 : (Real.exp (1 / 2) ^ W)⁻¹ = Real.exp (-(W / 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
    have h6 : Real.exp (-(W / 2 : ℝ)) ≤ Real.exp (-(1 / (2 * (r : ℝ)) * m)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmW' : (m : ℝ) ≤ W := by exact_mod_cast hmW
      have : 1 / (2 * (r : ℝ)) * (m : ℝ) ≤ m / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    calc (Nat.fib W : ℝ) * (φ ^ (3 * W))⁻¹ ≤ ((φ ^ 2) ^ W)⁻¹ := h1.trans (le_of_eq h2)
      _ ≤ (Real.exp (1 / 2) ^ W)⁻¹ := h4
      _ = Real.exp (-(W / 2)) := h5
      _ ≤ _ := h6
  linarith

lemma fibavg_L_lt (m r : ℕ) (hr : 1 ≤ r) : (m : ℝ) < 4 * r * ((m / (4 * r) + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := m) (show 0 < 4 * r by omega)
  have : m < (m / (4 * r) + 1) * (4 * r) := by
    calc m < m / (4 * r) * (4 * r) + 4 * r := h
      _ = (m / (4 * r) + 1) * (4 * r) := by ring
  have h' : (m : ℝ) < ((m / (4 * r) + 1 : ℕ) : ℝ) * (4 * r) := by exact_mod_cast this
  linarith

/-! ### The exceptional mass of one external offset -/

open Classical in
lemma fibavg_exc_one {r B W : ℕ} (hr : 1 ≤ r) {K : Finset ℕ} (hK : ∀ k ∈ K, B + 2 ≤ k ∧ k + B ≤ W)
    (hsep : ∀ k ∈ K, ∀ k' ∈ K, k < k' → k + 2 * B + 1 ≤ k') (hm2 : 2 ≤ K.card)
    {Θ : Type} [MeasurableSpace Θ] {η : Measure Θ} {X : Θ → ℝ} {C₁ : ℝ}
    (harc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      η {ϑ | Int.fract (X ϑ - b) < ℓ} ≤ ENNReal.ofReal (C₁ * (ℓ + (φ ^ (3 * W))⁻¹)))
    (good : ℕ → Set (ℕ → ℕ))
    (hgood : ∀ k ∈ K, volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWordOn (k - B) (k + B) y ∉ good k}
      ≤ ENNReal.ofReal (1 / (10 ^ 4 * r))) :
    η {ϑ | K.card / (4 * r) + 1 ≤ (K.filter fun k => fibCircWordOn (k - B) (k + B) (X ϑ) ∉ good k).card}
      ≤ ENNReal.ofReal (max C₁ 0 * (2 * Real.exp (-(1 / (2 * (r : ℝ)) * K.card)))) := by
  set m := K.card
  set L₁ := m / (4 * r) + 1
  set 𝒰 : ℕ → Finset ℕ := fun k => (range (COst.q fibOneA (k + B - 1))).filter
    fun u => fibavgPhi (k - B) (k + B) u ∉ good k with h𝒰
  have hKW : ∀ k ∈ K, 2 ≤ k + B := fun k hk => by have := (hK k hk).1; omega
  have hmW : m ≤ W := by
    have hsubI : K ⊆ Icc 2 W := fun k hk => by
      have := hK k hk; rw [mem_Icc]; omega
    have := card_le_card hsubI
    rw [Nat.card_Icc] at this
    omega
  have hW1 : 1 ≤ W := by omega
  have hX : COst.CostkArc η X (max C₁ 0) (φ ^ W) := by
    intro b ℓ hℓ0 hℓ1
    refine (harc b ℓ hℓ0 hℓ1).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : ((φ ^ W : ℝ)) ^ (-3 : ℝ) = (φ ^ (3 * W))⁻¹ := by
      rw [Real.rpow_neg (by positivity), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← pow_mul, mul_comm]
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hτ : (0 : ℝ) ≤ 1 / (10 ^ 4 * r) := by positivity
  have ht : (0 : ℝ) < 1 / (8 * r) := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  have hdev := fibavg_dev_law (le_max_right C₁ 0) (by positivity) hX (fun k => k - B - 1)
    (fun k => k + B - 1) 𝒰 hτ ht K (W - 1) (fun k hk => by
      have hkK := hK k hk
      refine ⟨by omega, by omega, by omega, ⟨filter_subset _ _, fun u hu u' hu' hd => ?_⟩, ?_⟩
      · simp only [h𝒰, mem_filter, mem_range] at hu ⊢
        refine ⟨hu', fun hg => hu.2 ?_⟩
        have : fibavgPhi (k - B) (k + B) u' = fibavgPhi (k - B) (k + B) u := by
          funext i
          unfold fibavgPhi
          split_ifs with hi
          · have h1 := hd (i - 1) (by omega)
            rw [fib_digit, fib_digit, show i - 1 + 1 = i by omega] at h1
            exact h1
          · rfl
        rwa [← this]
      · refine le_trans (le_of_eq ?_) (hgood k hk)
        congr 1
        ext y
        simp only [Set.mem_setOf_eq, h𝒰, mem_filter, mem_range,
          (COst.cost_cellIndex_spec fibOneA_bounded _ _).1, true_and]
        rw [fibavg_wordOn_eq (hKW k hk)])
    (fun k hk k' hk' hl => by have := hsep k hk k' hk' hl; omega) L₁
  have e : {ϑ | L₁ ≤ (K.filter fun k => fibCircWordOn (k - B) (k + B) (X ϑ) ∉ good k).card} =
      {ϑ | L₁ ≤ (K.filter fun k => COst.cellIndex fibOneA (k + B - 1) (X ϑ) ∈ 𝒰 k).card} := by
    ext ϑ
    simp only [Set.mem_setOf_eq]
    rw [filter_congr fun k hk => (show (fibCircWordOn (k - B) (k + B) (X ϑ) ∉ good k ↔
        COst.cellIndex fibOneA (k + B - 1) (X ϑ) ∈ 𝒰 k) by
      simp only [h𝒰, mem_filter, mem_range, (COst.cost_cellIndex_spec fibOneA_bounded _ _).1,
        true_and]
      rw [fibavg_wordOn_eq (hKW k hk)])]
  rw [e]
  refine hdev.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)))
  exact fibavg_exc_arith hr hmW hW1 (fibavg_L_lt m r hr)

/-! ### The bound -/

lemma fibavg_trivial_arith {M C₁ a b : ℝ} {r : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 / 2 ≤ a ∨ 1 ≤ b) :
    max M 0 ≤ (3 * max M 0 + 2 * r * |C₁| + 1) * (a + b) := by
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hK : 0 ≤ 2 * (r : ℝ) * |C₁| := by positivity
  rcases h with h | h <;> nlinarith

lemma fibavg_final_arith {M C₁ a b E η₁ : ℝ} {r : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE : E ≤ 2 * r * |C₁| * a) (hη : η₁ ≤ max M 0) (hη0 : 0 ≤ η₁) :
    E + Real.exp 1 * b * η₁ ≤ (3 * max M 0 + 2 * r * |C₁| + 1) * (a + b) := by
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hK : 0 ≤ 2 * (r : ℝ) * |C₁| := by positivity
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h1 : Real.exp 1 * b * η₁ ≤ 3 * b * max M 0 := by
    have := mul_le_mul he3 hη hη0 (by norm_num)
    nlinarith
  nlinarith

open Classical in
/-- Paper: cllt:fibonacci-block-averaging (second paragraph) and cllt:fibonacci-centers. -/
theorem fibBlockAveragingBound_holds : FibBlockAveragingBound := by
  intro d r B hr
  have hρpos : 0 < COst.costkRho 1 B ^ (d + 1) := pow_pos (COst.costk_rho_pos 1 B) _
  have hρ1 : COst.costkRho 1 B ^ (d + 1) ≤ 1 :=
    pow_le_one₀ (COst.costk_rho_pos 1 B).le ((fibavg_rho_le_quarter B).trans (by norm_num))
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨1 / (2 * r), COst.costkRho 1 B ^ (d + 1) / 2, by positivity, by positivity,
    fun M C₁ => ⟨3 * max M 0 + 2 * r * |C₁| + 1, ?_⟩⟩
  intro W K hK hsep Θ _ η _ hη off hoff harc G hGm hG1 hGp cls hcls ext blk hext hblk hfac
    good force γ hgood hlegal hforce
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hGϑ : ∀ ϑ, Measurable (G ϑ) := fun ϑ => hGm.comp measurable_prodMk_left
  have hf0 : ∀ ϑ, 0 ≤ ‖∫ x in fibCube (d + 1), G ϑ x‖ := fun ϑ => norm_nonneg _
  have hf1 : ∀ ϑ, ‖∫ x in fibCube (d + 1), G ϑ x‖ ≤ 1 := fun ϑ => by
    have := norm_integral_le_of_norm_le_const (μ := volume.restrict (fibCube (d + 1)))
      (ae_of_all _ (hG1 ϑ))
    simpa using this
  have hηuniv : (η Set.univ).toReal ≤ max M 0 :=
    ENNReal.toReal_le_of_le_ofReal hM0 (hη.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hE1 : 0 ≤ Real.exp (-(1 / (2 * r) * K.card)) := (Real.exp_pos _).le
  have hE2 : 0 ≤ Real.exp (-(COst.costkRho 1 B ^ (d + 1) / 2 * γ * K.card)) :=
    (Real.exp_pos _).le
  have hm0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  by_cases hcase : γ < 0 ∨ K.card ≤ 1
  · have htriv : ∫ ϑ, ‖∫ x in fibCube (d + 1), G ϑ x‖ ∂η ≤ max M 0 := by
      calc ∫ ϑ, ‖∫ x in fibCube (d + 1), G ϑ x‖ ∂η ≤ ∫ _, (1 : ℝ) ∂η :=
            integral_mono_of_nonneg (ae_of_all _ hf0) (integrable_const 1) (ae_of_all _ hf1)
        _ = (η Set.univ).toReal := by simp [measureReal_def]
        _ ≤ max M 0 := hηuniv
    refine htriv.trans (fibavg_trivial_arith hE1 hE2 ?_)
    rcases hcase with hγ | hm1
    · right
      refine Real.one_le_exp ?_
      have : COst.costkRho 1 B ^ (d + 1) / 2 * γ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hγ.le
      nlinarith
    · left
      refine fibavg_half_le_exp.trans (Real.exp_le_exp.mpr ?_)
      have hm' : (K.card : ℝ) ≤ 1 := by exact_mod_cast hm1
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have : 1 / (2 * r) * (K.card : ℝ) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; nlinarith
      linarith
  push_neg at hcase
  obtain ⟨hγ0, hm2⟩ := hcase
  -- the exceptional set
  set E : Set Θ := {ϑ | ∃ j : Fin r, j.val ≠ 0 ∧ K.card / (4 * r) + 1 ≤
    (K.filter fun k => fibCircWordOn (k - B) (k + B) (off ϑ j) ∉ good k j).card} with hEdef
  -- the bound off the exceptional set
  have hpoint : ∀ ϑ, ϑ ∉ E → ‖∫ x in fibCube (d + 1), G ϑ x‖ ≤
      Real.exp 1 * Real.exp (-(COst.costkRho 1 B ^ (d + 1) / 2 * γ * K.card)) := by
    intro ϑ hϑ
    simp only [hEdef, Set.mem_setOf_eq, not_exists, not_and, not_le] at hϑ
    set Kg := K.filter fun k => B + 3 ≤ k ∧ ∀ j : Fin r, j.val ≠ 0 →
      fibCircWordOn (k - B) (k + B) (off ϑ j) ∈ good k j with hKgdef
    have htot := fibavg_count (fun k hk => (hK k hk).1)
      (fun j k => fibCircWordOn (k - B) (k + B) (off ϑ j) ∉ good k j) Kg
      (fun k hk h1 h2 => mem_filter.mpr ⟨hk, h1, fun j hj => not_not.mp (h2 j hj)⟩) hϑ
    have hKgK : Kg ⊆ K := filter_subset _ _
    have hKgB : ∀ k ∈ Kg, B + 3 ≤ k := fun k hk => (mem_filter.mp hk).2.1
    have hforce' : ∀ k ∈ Kg, ∀ x : Fin (d + 1) → ℝ,
        (∀ i, fibCircWordOn (k - B) (k + B) (x i) = force k i) →
        ‖((cls k ϑ x).card : ℂ)⁻¹ * ∑ a ∈ cls k ϑ x, blk k ϑ x a‖ ≤ 1 - γ := fun k hk x hx =>
      hforce k (hKgK hk) ϑ (mem_filter.mp hk).2.2 x hx
    have hγ1 : γ ≤ 1 := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < Kg.card)
      have hy : ∀ i : Fin (d + 1), ∃ y,
          COst.costkBlk fibOneA (k - B - 2) (k + B - 1) (fibavgW (force k i)) y := fun i =>
        fibavg_blk_nonempty (fibavg_blkWord (hlegal k (hKgK hk) i)
          (by have := hKgB k hk; omega) (by omega))
      choose y hy using hy
      have := hforce' k hk y fun i =>
        fibavg_blk_word (hlegal k (hKgK hk) i) (by have := hKgB k hk; omega) (hy i)
      linarith [norm_nonneg (((cls k ϑ y).card : ℂ)⁻¹ * ∑ a ∈ cls k ϑ y, blk k ϑ y a)]
    have hb := fibavg_point_bound hKgK hKgB hsep (hcls ϑ) (hGϑ ϑ) (hG1 ϑ) (hGp ϑ) (ext ϑ)
      (fun k => blk k ϑ) (hext ϑ) (fun k => hblk k ϑ) (hfac ϑ) force hlegal hγ0 hγ1 hforce'
    set ρ := COst.costkRho 1 B ^ (d + 1)
    have hx0 : 0 ≤ γ * ρ := mul_nonneg hγ0 hρpos.le
    have hx1 : γ * ρ ≤ 1 := by nlinarith
    have hcnt : (K.card : ℝ) / 2 - 1 ≤ Kg.card := by
      have h4 : ((K.card / 4 : ℕ) : ℝ) ≤ (K.card : ℝ) / 4 := Nat.cast_div_le
      have : (K.card : ℝ) ≤ Kg.card + 1 + ((K.card / 4 : ℕ) : ℝ) := by exact_mod_cast htot
      linarith
    calc ‖∫ x in fibCube (d + 1), G ϑ x‖ ≤ (1 - γ * ρ) ^ Kg.card := hb
      _ ≤ Real.exp (-(γ * ρ * Kg.card)) := fibavg_one_sub_pow_le hx0 hx1 _
      _ ≤ Real.exp (-(γ * ρ * ((K.card : ℝ) / 2 - 1))) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (γ * ρ) * Real.exp (-(ρ / 2 * γ * K.card)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 1 * Real.exp (-(ρ / 2 * γ * K.card)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx1) hE2
  -- the mass of the exceptional set
  have hEsub : E ⊆ ⋃ j ∈ (univ.filter fun j : Fin r => j.val ≠ 0),
      {ϑ | K.card / (4 * r) + 1 ≤
        (K.filter fun k => fibCircWordOn (k - B) (k + B) (off ϑ j) ∉ good k j).card} := by
    rintro ϑ ⟨j, hj, hL⟩
    simp only [Set.mem_iUnion]
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, hL⟩
  have hEmass : (η E).toReal ≤ 2 * r * |C₁| * Real.exp (-(1 / (2 * r) * K.card)) := by
    have h2 := sum_le_sum (s := univ.filter fun j : Fin r => j.val ≠ 0) fun j hj =>
      fibavg_exc_one hr hK hsep hm2 (X := fun ϑ => off ϑ j) (harc j (mem_filter.mp hj).2)
        (fun k => good k j) (fun k hk => hgood k hk j (mem_filter.mp hj).2)
    rw [sum_const, nsmul_eq_mul] at h2
    have hcard : (((univ.filter fun j : Fin r => j.val ≠ 0).card : ℕ) : ℝ) ≤ r := by
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      (((measure_mono hEsub).trans (measure_biUnion_finset_le _ _)).trans (h2.trans ?_))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax : max C₁ 0 ≤ |C₁| := max_le (le_abs_self _) (abs_nonneg _)
    calc (((univ.filter fun j : Fin r => j.val ≠ 0).card : ℕ) : ℝ) *
          (max C₁ 0 * (2 * Real.exp (-(1 / (2 * r) * K.card))))
        ≤ r * (|C₁| * (2 * Real.exp (-(1 / (2 * r) * K.card)))) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right hmax (by positivity)) (by positivity)
            (by positivity)
      _ = 2 * r * |C₁| * Real.exp (-(1 / (2 * r) * K.card)) := by ring
  have hEmeas : MeasurableSet E := by
    have e : E = ⋃ j : Fin r, {ϑ | j.val ≠ 0 ∧ K.card / (4 * r) + 1 ≤
        (K.filter fun k => fibCircWordOn (k - B) (k + B) (off ϑ j) ∉ good k j).card} := by
      ext ϑ; simp [hEdef]
    rw [e]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases hj : j.val ≠ 0
    · have hmc : Measurable fun ϑ =>
          (K.filter fun k => fibCircWordOn (k - B) (k + B) (off ϑ j) ∉ good k j).card := by
        convert fibavg_card_measurable K
          (fun k ϑ => fibCircWordOn (k - B) (k + B) (off ϑ j) ∉ good k j)
          (fun k => ((measurable_pi_apply j).comp hoff)
            (fibavg_wordOn_measurable' (k - B) (k + B) (good k j)ᶜ))
      have : {ϑ | j.val ≠ 0 ∧ K.card / (4 * r) + 1 ≤
          (K.filter fun k => fibCircWordOn (k - B) (k + B) (off ϑ j) ∉ good k j).card} =
          (fun ϑ => (K.filter fun k => fibCircWordOn (k - B) (k + B) (off ϑ j) ∉
            good k j).card) ⁻¹' {n | K.card / (4 * r) + 1 ≤ n} := by
        ext ϑ; simp [hj]
      rw [this]
      exact hmc (Set.to_countable _).measurableSet
    · simp [hj]
  -- assembly
  set b := Real.exp (-(COst.costkRho 1 B ^ (d + 1) / 2 * γ * K.card)) with hb
  have hg_int : Integrable (fun ϑ => E.indicator (fun _ => (1 : ℝ)) ϑ + Real.exp 1 * b) η :=
    ((integrable_const (1 : ℝ)).indicator hEmeas).add (integrable_const _)
  have hfg : ∀ ϑ, ‖∫ x in fibCube (d + 1), G ϑ x‖ ≤
      E.indicator (fun _ => (1 : ℝ)) ϑ + Real.exp 1 * b := by
    intro ϑ
    have hpos : 0 ≤ Real.exp 1 * b := mul_nonneg (Real.exp_pos 1).le hE2
    by_cases hϑ : ϑ ∈ E
    · rw [Set.indicator_of_mem hϑ]; linarith [hf1 ϑ]
    · rw [Set.indicator_of_notMem hϑ, zero_add]; exact hpoint ϑ hϑ
  have hint_g : ∫ ϑ, (E.indicator (fun _ => (1 : ℝ)) ϑ + Real.exp 1 * b) ∂η =
      (η E).toReal + Real.exp 1 * b * (η Set.univ).toReal := by
    rw [integral_add ((integrable_const _).indicator hEmeas) (integrable_const _),
      integral_indicator_const _ hEmeas, integral_const, smul_eq_mul, smul_eq_mul, mul_one,
      measureReal_def, measureReal_def, mul_comm ((η Set.univ).toReal)]
  calc ∫ ϑ, ‖∫ x in fibCube (d + 1), G ϑ x‖ ∂η
      ≤ ∫ ϑ, (E.indicator (fun _ => (1 : ℝ)) ϑ + Real.exp 1 * b) ∂η :=
        integral_mono_of_nonneg (ae_of_all _ hf0) hg_int (ae_of_all _ hfg)
    _ = (η E).toReal + Real.exp 1 * b * (η Set.univ).toReal := hint_g
    _ ≤ _ := fibavg_final_arith hE1 hE2 hEmass hηuniv ENNReal.toReal_nonneg

/-- Paper: cllt:fibonacci-block-averaging (Lemma "Block classes and successful centers"). -/
theorem fibBlockAveraging_holds : FibBlockAveragingStatement :=
  ⟨fibCylinderReplacement_holds, fibBlockAveragingIdentity_holds, fibBlockAveragingBound_holds⟩

end GelfondSarnak.LocalLaws
