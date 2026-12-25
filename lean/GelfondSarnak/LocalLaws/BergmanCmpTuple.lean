import GelfondSarnak.LocalLaws.BergmanCmpMaster

/-!
# Tuples of central pairs and the expansion of the moments

Paper, `pisot-laws.tex`, proof of Lemma `cllt:bgcompare`: "Expand `Z^j` into `m^j` products of
centred pair costs at tuples of pairs; for each tuple compare the sample with the chain."

* `bgcf_pairs`: the central pairs are the arithmetic progression `i_top − 2k`, `k < m`;
* `bgcf_sample_expand`, `bgcf_model_expand`: `E_X Z^j` and `E (Z_m^*)^j` as `3^j` times sums over
  tuples `t : Fin j → [0, m)` of products of the normalized costs `(g − 2μ_*)/3`;
* `bgcf_tuple`: for one tuple, the sample mean of the product against the model chain, with the
  failure of the detection rule bounded on both sides.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ## The central pairs -/

/-- Paper: `cllt:bgcentral`. The central pairs form the progression `i_top − 2k`, `k < m`. -/
theorem bgcf_pairs (L : ℝ) {m : ℕ} (hm : (bgCentralPairs L).card = m) (hm1 : 1 ≤ m) :
    ∃ itop : ℕ, Even itop ∧ 2 * (m - 1) ≤ itop ∧ bgW L + 1 ≤ itop - 2 * (m - 1) ∧
      (itop : ℝ) ≤ L - bgW L ∧
      bgCentralPairs L = (range m).image fun k => itop - 2 * k := by
  set I := bgCentralPairs L with hI
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  have mem : ∀ i, i ∈ I ↔ i < ⌊L⌋₊ + 1 ∧ (Even i ∧ bgW L + 1 ≤ i ∧ (i : ℝ) ≤ L - bgW L) := by
    intro i; simp [hI, bgCentralPairs, Finset.mem_filter, Finset.mem_range]
  set itop := I.max' hne with hitop
  set ibot := I.min' hne with hibot
  have htop := (mem itop).mp (Finset.max'_mem I hne)
  have hbot := (mem ibot).mp (Finset.min'_mem I hne)
  obtain ⟨a, ha⟩ := htop.2.1
  obtain ⟨b, hb⟩ := hbot.2.1
  have hbt : ibot ≤ itop := Finset.min'_le_max' I hne
  have key : ∀ i, i ∈ I ↔ Even i ∧ ibot ≤ i ∧ i ≤ itop := by
    intro i
    constructor
    · intro hi
      exact ⟨((mem i).mp hi).2.1, Finset.min'_le I i hi, Finset.le_max' I i hi⟩
    · rintro ⟨he, h1, h2⟩
      refine (mem i).mpr ⟨by have := htop.1; omega, he, by have := hbot.2.2.1; omega, ?_⟩
      have : (i : ℝ) ≤ itop := by exact_mod_cast h2
      linarith [htop.2.2.2]
  set M := (itop - ibot) / 2 + 1 with hM
  have himg : I = (range M).image fun k => itop - 2 * k := by
    ext i
    rw [key, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hc⟩, h1, h2⟩
      refine ⟨(itop - i) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine ⟨⟨a - k, by omega⟩, by omega, by omega⟩
  have hinj : Set.InjOn (fun k => itop - 2 * k) (range M : Set ℕ) := by
    intro k hk k' hk' h
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    simp only at h
    omega
  have hMm : M = m := by
    rw [← hm, himg, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← hMm]
  refine ⟨itop, ⟨a, ha⟩, by omega, ?_, htop.2.2.2, himg⟩
  have := hbot.2.2.1
  omega

/-! ## The expansion of the moments -/

theorem bgcf_digit_le (v : ℕ) (i : ℤ) : bgDigit v i ≤ 1 := by
  have h := cqDig_le Real.one_lt_goldenRatio (Nat.cast_nonneg v) i
  have h1 : ⌊φ⌋₊ = 1 := by
    rw [Nat.floor_eq_iff Real.goldenRatio_pos.le]
    exact ⟨by norm_num; exact Real.one_lt_goldenRatio.le, by
      norm_num; exact Real.goldenRatio_lt_two⟩
  rw [h1] at h
  exact h

theorem bgcf_cost_le (v i : ℕ) : bgPairCostAt v i ≤ 4 := by
  unfold bgPairCostAt
  have := bgcf_digit_le v i
  have := bgcf_digit_le v (-(i : ℤ))
  have := bgcf_digit_le v ((i : ℤ) - 1)
  have := bgcf_digit_le v (-((i : ℤ) - 1))
  omega

theorem bgcf_G3_cost (v i : ℕ) : |bgcG3 (bgPairCostAt v i)| ≤ 1 :=
  bgcG3_abs (Nat.cast_nonneg _) (by exact_mod_cast bgcf_cost_le v i)

theorem bgcf_rule_le (R : ℕ) (ws : List Bool) (σ : ZMod 5) : bgcRule R ws σ ≤ 4 := by
  unfold bgcRule
  split_ifs
  · unfold bgcPairCost bgcBit; split_ifs <;> omega
  · omega

theorem bgcf_G3_rule (R : ℕ) (ws : List Bool) (σ : ZMod 5) : |bgcG3 (bgcRule R ws σ)| ≤ 1 :=
  bgcG3_abs (Nat.cast_nonneg _) (by exact_mod_cast bgcf_rule_le R ws σ)

/-- `(∑_{k<m} a_k)^j = ∑_{t : [0,m)^j} ∏_l a_{t_l}`. -/
theorem bgcf_pow_sum (m j : ℕ) (a : ℕ → ℝ) :
    (∑ k ∈ range m, a k) ^ j =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin j => range m), ∏ l, a (t l) := by
  rw [← Finset.prod_univ_sum (fun _ : Fin j => range m) (fun _ k => a k), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Paper: `cllt:bgcompare`, proof: `E_X Z^j = 3^j ∑_t E_X ∏_l (g_{i_l} − 2μ_*)/3`. -/
theorem bgcf_sample_expand (P : Polynomial ℚ) (primes : Bool) (X : ℝ) (j m itop : ℕ)
    (hI : bgCentralPairs (bgL P X) = (range m).image fun k => itop - 2 * k)
    (hinj : Set.InjOn (fun k => itop - 2 * k) (range m : Set ℕ)) :
    bgSampleMoment P primes X j = 3 ^ j *
      ∑ t ∈ Fintype.piFinset (fun _ : Fin j => range m),
        (∑ n ∈ bgSample primes X, ∏ l,
          bgcG3 (bgPairCostAt (intEval P n).toNat (itop - 2 * t l))) / bgSampleSize primes X := by
  unfold bgSampleMoment
  have hZ : ∀ n, bgCentralZ P X n = ∑ k ∈ range m,
      3 * bgcG3 (bgPairCostAt (intEval P n).toNat (itop - 2 * k)) := by
    intro n
    unfold bgCentralZ
    rw [hI, Finset.sum_image hinj, Finset.card_image_of_injOn hinj, Finset.card_range]
    have e : ∀ x : ℝ, 3 * bgcG3 x = x - 2 * bgMu := fun x => by unfold bgcG3; ring
    simp only [e]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simp only [hZ, bgcf_pow_sum]
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem bgcf_list_sum (l : List BgPairEdge) :
    ((bgcCost l : ℕ) : ℝ) = ∑ k ∈ range l.length, ((l.getD k bgcDefEdge).cost : ℝ) := by
  induction l with
  | nil => simp [bgcCost]
  | cons e l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    unfold bgcCost
    simp only [List.map_cons, List.sum_cons]
    push_cast; ring

/-- Paper: `cllt:bgcompare`, proof: `E (Z_m^*)^j = 3^j ∑_t E ∏_l (g_{t_l}^* − 2μ_*)/3`. -/
theorem bgcf_model_expand (m j : ℕ) :
    bgModelMoment m j = 3 ^ j *
      ∑ t ∈ Fintype.piFinset (fun _ : Fin j => range m),
        bgcPES m (fun l => ∏ i, bgcG3 ((l.getD (t i) bgcDefEdge).cost)) := by
  unfold bgModelMoment
  rw [bgcc_modelExpect]
  have h1 : bgcPES m (fun l => ((bgcCost l : ℝ) - 2 * bgMu * m) ^ j) =
      bgcPES m (fun l => 3 ^ j * ∑ t ∈ Fintype.piFinset (fun _ : Fin j => range m),
        ∏ i, bgcG3 ((l.getD (t i) bgcDefEdge).cost)) := by
    unfold bgcPES bgcPESu
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    refine bgcPE_congr fun l _ hlen => ?_
    dsimp only
    rw [bgcf_list_sum, hlen]
    have : ∑ k ∈ range m, ((l.getD k bgcDefEdge).cost : ℝ) - 2 * bgMu * m =
        ∑ k ∈ range m, 3 * bgcG3 ((l.getD k bgcDefEdge).cost) := by
      have e : ∀ x : ℝ, 3 * bgcG3 x = x - 2 * bgMu := fun x => by unfold bgcG3; ring
      simp only [e]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [this, bgcf_pow_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1]
  unfold bgcPES
  rw [bgcPESu_smul (F := fun _ l => ∑ t ∈ Fintype.piFinset (fun _ : Fin j => range m),
    ∏ i, bgcG3 ((l.getD (t i) bgcDefEdge).cost))]
  rw [bgcPESu_finset_sum]

/-! ## One tuple -/

/-- The error of `bgcm_master` for `j` factors. -/
def bgcErr (C₀ B₁ : ℝ) (P : Polynomial ℚ) (primes : Bool) (X : ℝ) (j R m itop K : ℕ) (η : ℝ) :
    ℝ :=
  j * C₀ * (B₁ * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) +
    (2 * (K : ℝ) + 1) ^ (2 * j) * η + (φ ^ 2)⁻¹ ^ (itop + 2 - 2 * m - R) +
    2 * bgcNeg P primes X / bgSampleSize primes X

/-- Paper: `cllt:bgcompare`, proof, one tuple of central pairs: "on the complement of the
failure events the sample cost is the rule applied to the lifted cell; the rule applied to the
chain window is the chain cost; the failure probabilities are `O(exp(−c₁R))`". -/
theorem bgcf_tuple : ∃ C₀ B₁ : ℝ, 0 ≤ C₀ ∧ 1 ≤ B₁ ∧
    ∀ (P : Polynomial ℚ) (primes : Bool) (X : ℝ) {j : ℕ} (R m itop K : ℕ) (η : ℝ)
      (t : Fin j → ℕ),
      1 ≤ j → Even R → 2 ≤ R → 1 ≤ m → 2 * m + R ≤ itop + 1 → Even itop → (∀ l, t l < m) →
      (bgSample primes X).Nonempty → 2 ≤ K → 0 ≤ η →
      2 * j * K * φ ^ (-((itop + R + 1 - 2 * (m - 1) : ℕ) : ℤ)) < 1 →
      (∀ a b : ℤ, 1 ≤ |b| → (|b| : ℝ) ≤ j * K * φ ^ (itop + R + 2) →
        ‖blockMean primes X (fun n => eR ((a + b * φ) / 5 * (intEval P n : ℝ)))‖ ≤ η) →
      |(∑ n ∈ bgSample primes X, ∏ l,
            bgcG3 (bgPairCostAt (intEval P n).toNat (itop - 2 * t l))) / bgSampleSize primes X -
          bgcPES m (fun l => ∏ i, bgcG3 ((l.getD (t i) bgcDefEdge).cost))| ≤
        bgcErr C₀ B₁ P primes X j R m itop K η + 2 * j * bgcErr C₀ B₁ P primes X 1 R m itop K η +
          8 * j * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1) := by
  obtain ⟨C₀, B₁, hC₀, hB₁, hmaster⟩ := bgcm_master
  refine ⟨C₀, B₁, hC₀, hB₁, ?_⟩
  intro P primes X j R m itop K η t hj hR hR2 hm hitop heven ht hS hK hη hsmall hmode
  set S := bgSample primes X with hSdef
  set v : ℕ → ℕ := fun n => (intEval P n).toNat with hv
  set q := (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1) with hq
  have hsize : (0 : ℝ) < bgSampleSize primes X := by
    unfold bgSampleSize; exact_mod_cast hS.card_pos
  set N := R / 2 + m + (R / 2 - 1) with hN
  -- the rule on the sample
  set Rl : ℕ → Fin j → ℝ := fun n l =>
    bgcG3 (bgcRule R (bgcZWin (v n) (itop - 2 * t l + R) R)
      (bgcSheetAt (v n) (itop - 2 * t l + R + 1))) with hRl
  set Gl : ℕ → Fin j → ℝ := fun n l => bgcG3 (bgPairCostAt (v n) (itop - 2 * t l)) with hGl
  set Fl : ℕ → Fin j → ℝ := fun n l =>
    bgcFailInd R (bgcZWin (v n) (itop - 2 * t l + R) R) with hFl
  have hper : ∀ n, |∏ l, Gl n l - ∏ l, Rl n l| ≤ 2 * ∑ l, Fl n l := by
    intro n
    by_cases hall : ∀ l, BgcSucc R (bgcZWin (v n) (itop - 2 * t l + R) R)
    · have : ∀ l, Gl n l = Rl n l := by
        intro l
        simp only [hGl, hRl]
        have hi : Even (itop - 2 * t l) := by
          obtain ⟨a, ha⟩ := heven; exact ⟨a - t l, by have := ht l; omega⟩
        rw [bgc_rule_sample hi hR (by have := ht l; omega) (by have := ht l; omega) (hall l)]
      simp only [this, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => bgcFailInd_nonneg _ _)
    · push_neg at hall
      obtain ⟨l0, hl0⟩ := hall
      have h1 : |∏ l, Gl n l| ≤ 1 := bgcc_prod_abs_le _ fun l => bgcf_G3_cost _ _
      have h2 : |∏ l, Rl n l| ≤ 1 := bgcc_prod_abs_le _ fun l => bgcf_G3_rule _ _ _
      have h3 : 1 ≤ ∑ l, Fl n l := by
        have : Fl n l0 = 1 := by simp only [hFl]; unfold bgcFailInd; rw [if_neg hl0]
        rw [← this]
        exact Finset.single_le_sum (f := fun l => Fl n l)
          (fun l _ => bgcFailInd_nonneg _ _) (Finset.mem_univ l0)
      calc _ ≤ |∏ l, Gl n l| + |∏ l, Rl n l| := abs_sub _ _
        _ ≤ 2 := by linarith
        _ ≤ _ := by linarith
  -- failure averages
  have hfail : ∀ l, (∑ n ∈ S, Fl n l) / bgSampleSize primes X ≤
      bgcErr C₀ B₁ P primes X 1 R m itop K η + 2 * q := by
    intro l
    have hm1 := hmaster P primes X (j := 1) R m itop K η (fun _ => t l)
      (fun _ w _ => bgcFailInd R w) hR hR2 hm hitop (fun _ => ht l)
      (fun _ w _ => by
        rw [abs_of_nonneg (bgcFailInd_nonneg _ _)]; exact bgcFailInd_le_one _ _)
      hS hK hη
      (by
        refine lt_of_le_of_lt ?_ hsmall
        have : (0 : ℝ) ≤ K * φ ^ (-((itop + R + 1 - 2 * (m - 1) : ℕ) : ℤ)) := by positivity
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
        push_cast
        nlinarith)
      (fun a b hb1 hb2 => hmode a b hb1 (by
        refine hb2.trans ?_
        have : (0 : ℝ) ≤ K * φ ^ (itop + R + 2) := by positivity
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
        push_cast
        nlinarith))
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hm1
    have hchain : ∑ ws ∈ bgcLen (2 * N), ∑ σ : ZMod 5,
        bgcPB ws / 5 * bgcFailInd R ((ws.drop (2 * t l)).take (2 * R)) ≤ 2 * q := by
      have hs : ∀ ws : List Bool, ∑ σ : ZMod 5, bgcPB ws / 5 *
          bgcFailInd R ((ws.drop (2 * t l)).take (2 * R)) =
          bgcPB ws * bgcFailInd R ((ws.drop (2 * t l)).take (2 * R)) := by
        intro ws
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
      simp only [hs]
      exact bgcb_fail_stat hR (by have := ht l; obtain ⟨r, hr⟩ := hR; simp only [hN]; omega)
    have := (abs_le.mp hm1).2
    simp only [hFl, hv]
    unfold bgcErr
    push_cast at this ⊢
    linarith
  -- the rule against the chain
  have hrule := hmaster P primes X (j := j) R m itop K η t
    (fun l w σ => bgcG3 (bgcRule R w σ)) hR hR2 hm hitop ht
    (fun l w σ => bgcf_G3_rule _ _ _) hS hK hη hsmall hmode
  have htup := bgcc_tuple hR hR2 t ht
  have hRW : ∀ ws σ, ∏ l, bgcG3 (bgcRule R ((ws.drop (2 * t l)).take (2 * R))
      (bgSheetRec σ (ws.take (2 * t l)))) = ∏ l, bgcG3 (bgcRW R ws σ (t l)) := fun ws σ => rfl
  simp only [hRW] at hrule
  -- combination
  have hA : |(∑ n ∈ S, ∏ l, Gl n l) / bgSampleSize primes X -
      (∑ n ∈ S, ∏ l, Rl n l) / bgSampleSize primes X| ≤
      2 * j * (bgcErr C₀ B₁ P primes X 1 R m itop K η + 2 * q) := by
    rw [← sub_div, abs_div, abs_of_pos hsize, div_le_iff₀ hsize, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ S, |∏ l, Gl n l - ∏ l, Rl n l| ≤ ∑ n ∈ S, 2 * ∑ l, Fl n l :=
          Finset.sum_le_sum fun n _ => hper n
      _ = 2 * ∑ l, (∑ n ∈ S, Fl n l) / bgSampleSize primes X * bgSampleSize primes X := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [div_mul_cancel₀ _ hsize.ne']
      _ ≤ 2 * ∑ _l : Fin j, (bgcErr C₀ B₁ P primes X 1 R m itop K η + 2 * q) *
            bgSampleSize primes X := by
          gcongr with l
          exact hfail l
      _ = 2 * j * (bgcErr C₀ B₁ P primes X 1 R m itop K η + 2 * q) * bgSampleSize primes X := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hB := hrule
  simp only [hRl, hv] at hA
  simp only [hGl, hv] at hA
  have hq0 : 0 ≤ q := by
    have : (φ ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ Real.one_lt_goldenRatio.le)
    exact pow_nonneg (by linarith) _
  unfold bgcErr at hA ⊢
  have e1 := abs_sub_le ((∑ n ∈ S, ∏ l, bgcG3 (bgPairCostAt (intEval P n).toNat
    (itop - 2 * t l))) / bgSampleSize primes X)
    ((∑ n ∈ S, ∏ l, bgcG3 (bgcRule R (bgcZWin (intEval P n).toNat (itop - 2 * t l + R) R)
      (bgcSheetAt (intEval P n).toNat (itop - 2 * t l + R + 1)))) / bgSampleSize primes X)
    (bgcPES m (fun l => ∏ i, bgcG3 ((l.getD (t i) bgcDefEdge).cost)))
  have e2 := abs_sub_le ((∑ n ∈ S, ∏ l, bgcG3 (bgcRule R (bgcZWin (intEval P n).toNat
      (itop - 2 * t l + R) R) (bgcSheetAt (intEval P n).toNat (itop - 2 * t l + R + 1)))) /
      bgSampleSize primes X)
    (∑ ws ∈ bgcLen (2 * (R / 2 + m + (R / 2 - 1))), ∑ σ : ZMod 5,
      bgcPB ws / 5 * ∏ l, bgcG3 (bgcRW R ws σ (t l)))
    (bgcPES m (fun l => ∏ i, bgcG3 ((l.getD (t i) bgcDefEdge).cost)))
  rw [abs_sub_comm] at htup
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  push_cast at hA hB ⊢
  nlinarith

end GelfondSarnak.LocalLaws
