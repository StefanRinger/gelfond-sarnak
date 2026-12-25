import GelfondSarnak.PisotResidues.RankCongruence

/-!
# The arithmetic criterion of `c:rank-resonance`

Paper, Proposition `c:rank-resonance`, the arithmetic criterion, in the standard convention
with (c:rank-trace) from `i₀ = 0`:

1. `H₀ = gcd_{i≥0}(G_i − 1)` (`rk_dvd_iff`);
2. `z_G(v) ≡ v (mod H₀)` (`rk_score_modEq`);
3. (c:rank-congruence) as weighted counts for the five weights over intervals `[lo, up] ⊆ [1, X]`,
   uniformly in `b` and `r` (`rcr_weighted`);
4. "The modulus condition is automatic for units".

The final statement is `crankCriterion_holds : CRankCriterionStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A sum over `[lo, up]` as the difference of two initial sums. -/
theorem rcr_sum_Icc (f : ℕ → ℂ) {lo up : ℕ} (hlo : 1 ≤ lo) (h : lo ≤ up + 1) :
    ∑ n ∈ Icc lo up, f n = ∑ n ∈ Icc 1 up, f n - ∑ n ∈ Icc 1 (lo - 1), f n := by
  obtain ⟨l, rfl⟩ : ∃ l, lo = l + 1 := ⟨lo - 1, by omega⟩
  have hl : l ≤ up := by omega
  rw [Nat.add_sub_cancel, Finset.Icc_add_one_left_eq_Ioc,
    show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc, Finset.Icc_add_one_left_eq_Ioc,
    ← Finset.sum_Ioc_consecutive f (Nat.zero_le l) hl]
  ring

/-- Every weight has `‖h(n)‖ ≤ 2` for `n ≤ 1`. -/
theorem rcr_weight_small (wt : Targets.ArithmeticWeight) {n : ℕ} (hn : n ≤ 1) :
    ‖(wt.value n : ℂ)‖ ≤ 2 := by
  have h := cterm_weight_norm_le (le_refl (1 : ℝ)) wt n (by
    have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    linarith)
  have hlog : Real.log (2 * 1) < 1 := by
    rw [mul_one]
    have := Real.log_two_lt_d9
    linarith
  linarith

/-- From initial sums to sums over intervals `[lo, up] ⊆ [1, X]`. -/
theorem rcr_interval (e : ℕ → ℕ → ℂ) (he : ∀ b n, ‖e b n‖ ≤ 1) {η K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ X : ℝ, 2 ≤ X → ∀ (wt : Targets.ArithmeticWeight) (b : ℕ),
      ‖∑ n ∈ Icc 1 ⌊X⌋₊, (wt.value n : ℂ) * e b n‖ ≤ K * X ^ (1 - η)) :
    ∀ X : ℝ, 2 ≤ X → ∀ (wt : Targets.ArithmeticWeight) (lo up : ℕ), 1 ≤ lo → (up : ℝ) ≤ X →
      ∀ b : ℕ, ‖∑ n ∈ Icc lo up, (wt.value n : ℂ) * e b n‖ ≤
        2 * (K + 2) * X ^ (1 - min η 1) := by
  intro X hX wt lo up hlo hup b
  set η' := min η 1 with hη'
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  have hX1 : 1 ≤ X := by linarith
  have hXp : 1 ≤ X ^ (1 - η') := Real.one_le_rpow hX1 (by linarith)
  have hinit : ∀ N : ℕ, (N : ℝ) ≤ X →
      ‖∑ n ∈ Icc 1 N, (wt.value n : ℂ) * e b n‖ ≤ (K + 2) * X ^ (1 - η') := by
    intro N hN
    by_cases hN2 : 2 ≤ N
    · have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have h := hb N hN2' wt b
      rw [Nat.floor_natCast] at h
      have hN1 : (1 : ℝ) ≤ N := by linarith
      calc _ ≤ K * (N : ℝ) ^ (1 - η) := h
        _ ≤ K * X ^ (1 - η') := by
            refine mul_le_mul_of_nonneg_left ?_ hK
            calc (N : ℝ) ^ (1 - η) ≤ (N : ℝ) ^ (1 - η') :=
                  Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
              _ ≤ X ^ (1 - η') := Real.rpow_le_rpow (by positivity) hN (by linarith)
        _ ≤ (K + 2) * X ^ (1 - η') := by nlinarith
    · have hsub : Icc 1 N ⊆ {1} := by
        intro n hn
        rw [mem_Icc] at hn
        rw [mem_singleton]
        omega
      calc _ ≤ ∑ n ∈ Icc 1 N, ‖(wt.value n : ℂ) * e b n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ ({1} : Finset ℕ), ‖(wt.value n : ℂ) * e b n‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
        _ = ‖(wt.value 1 : ℂ)‖ * ‖e b 1‖ := by rw [sum_singleton, norm_mul]
        _ ≤ 2 * 1 := mul_le_mul (rcr_weight_small wt le_rfl) (he b 1) (norm_nonneg _)
            (by norm_num)
        _ ≤ (K + 2) * X ^ (1 - η') := by nlinarith
  by_cases hlu : lo ≤ up + 1
  · rw [rcr_sum_Icc _ hlo hlu]
    have h1 := hinit up hup
    have h2 := hinit (lo - 1) (by
      have : ((lo - 1 : ℕ) : ℝ) ≤ up := by exact_mod_cast (show lo - 1 ≤ up by omega)
      linarith)
    calc _ ≤ ‖∑ n ∈ Icc 1 up, (wt.value n : ℂ) * e b n‖ +
          ‖∑ n ∈ Icc 1 (lo - 1), (wt.value n : ℂ) * e b n‖ := norm_sub_le _ _
      _ ≤ (K + 2) * X ^ (1 - η') + (K + 2) * X ^ (1 - η') := add_le_add h1 h2
      _ = 2 * (K + 2) * X ^ (1 - η') := by ring
  · have : Icc lo up = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, sum_empty, norm_zero]
    have : 0 ≤ X ^ (1 - η') := by positivity
    nlinarith

/-- Paper: c:rank-resonance, criterion (c:rank-congruence), weighted counts for the five
weights over intervals `[lo, up] ⊆ [1, X]`, uniformly in `b` and `r`. -/
theorem rcr_weighted (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (c : Fld β)
    (hc : 0 < (c : ℝ))
    (htr : ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    {m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime (Nat.gcd m (resonanceD β)) (calgNβ β))
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ c' C : ℝ, 0 < c' ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (wt : Targets.ArithmeticWeight) (lo up : ℕ), 1 ≤ lo → (up : ℝ) ≤ X → ∀ (b : ℕ) (r : ℤ),
        |∑ n ∈ Finset.Icc lo up, wt.value n *
            (if crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) ≡ r [ZMOD m]
              then (1 : ℝ) else 0) -
          ((Nat.gcd m (rankH0Std β) : ℝ) / m) * ∑ n ∈ Finset.Icc lo up, wt.value n *
            (if intEval P n + b ≡ r [ZMOD (Nat.gcd m (rankH0Std β))] then (1 : ℝ) else 0)| ≤
          C * X ^ (1 - c') := by
  classical
  have hβ : 1 < β := hP.2.1
  obtain ⟨η, K, hη, hK, hbound⟩ := rc_freq_bound hP hβZ c hc htr hm hcop P hPint hP1 hlead
  obtain ⟨n0, hn0⟩ := crank_eventually_nonneg hP1 hlead
  set H₀ := rankH0Std β with hH₀
  set g₁ := Nat.gcd m H₀ with hg₁
  set η' := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  set L : ℝ := 1 + Real.log (2 * ((n0 : ℝ) + 1)) with hL
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log (2 * ((n0 : ℝ) + 1)) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
      linarith)
    linarith
  set z : ℕ → ℕ → ℤ := fun b n =>
    crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) with hz
  -- the interval bound for every remaining frequency
  have hfreq : ∀ k : ℕ, ¬ (m : ℤ) ∣ (H₀ : ℤ) * k →
      ∀ X : ℝ, 2 ≤ X → ∀ (wt : Targets.ArithmeticWeight) (lo up : ℕ), 1 ≤ lo →
        (up : ℝ) ≤ X → ∀ b : ℕ,
          ‖∑ n ∈ Icc lo up, (wt.value n : ℂ) * eR ((k : ℝ) * (z b n : ℝ) / m)‖ ≤
            2 * (K + 2) * X ^ (1 - η') := by
    intro k hk
    exact rcr_interval (fun b n => eR ((k : ℝ) * (z b n : ℝ) / m))
      (fun b n => le_of_eq (cchar_norm_eR _)) hK (fun X hX wt b => hbound k hk X hX wt b)
  set C : ℝ := n0 * L + 2 * (K + 2) with hC
  refine ⟨η', C, hη'0, fun X hX wt lo up hlo hup b r => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hXp : 1 ≤ X ^ (1 - η') := Real.one_le_rpow hX1 (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hg₁m : (g₁ : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm (Nat.gcd_dvd_left m H₀)
  set I := Icc lo up with hI
  set wv : ℕ → ℝ := wt.value with hwv
  set Count1 : ℝ := ∑ n ∈ I, wv n *
      (if z b n ≡ r [ZMOD m] then (1 : ℝ) else 0) with hC1
  set Count2 : ℝ := ∑ n ∈ I, wv n *
      (if intEval P n + b ≡ r [ZMOD g₁] then (1 : ℝ) else 0) with hC2
  have hc1 : (Count1 : ℂ) = ∑ n ∈ I, (wv n : ℂ) * costrInd m (z b n) r := by
    rw [hC1]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold costrInd
    by_cases h : z b n ≡ r [ZMOD (m : ℤ)] <;> simp [h]
  have hc2 : (Count2 : ℂ) = ∑ n ∈ I, (wv n : ℂ) * costrInd g₁ (intEval P n + b) r := by
    rw [hC2]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold costrInd
    by_cases h : intEval P n + b ≡ r [ZMOD (g₁ : ℤ)] <;> simp [h]
  set E1 : ℂ := ((g₁ : ℂ) / m) * ∑ n ∈ I, (wv n : ℂ) *
    (costrInd g₁ (z b n) r - costrInd g₁ (intEval P n + b) r) with hE1
  set E2 : ℂ := (m : ℂ)⁻¹ * ∑ k ∈ range m \ costrRes m H₀,
    ∑ n ∈ I, (wv n : ℂ) * eR ((k : ℝ) * ((z b n - r : ℤ) : ℝ) / m) with hE2
  have hE2' : E2 = ∑ n ∈ I, (m : ℂ)⁻¹ * ((wv n : ℂ) *
      ∑ k ∈ range m \ costrRes m H₀, eR ((k : ℝ) * ((z b n - r : ℤ) : ℝ) / m)) := by
    rw [hE2, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum]
  have hd1 : (Count1 : ℂ) - ((g₁ : ℂ) / m) * (Count2 : ℂ) = ∑ n ∈ I,
      ((wv n : ℂ) * costrInd m (z b n) r -
        (g₁ : ℂ) / m * ((wv n : ℂ) * costrInd g₁ (intEval P n + b) r)) := by
    rw [hc1, hc2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hd2 : E1 + E2 = ∑ n ∈ I,
      ((g₁ : ℂ) / m * ((wv n : ℂ) *
          (costrInd g₁ (z b n) r - costrInd g₁ (intEval P n + b) r)) +
        (m : ℂ)⁻¹ * ((wv n : ℂ) *
          ∑ k ∈ range m \ costrRes m H₀, eR ((k : ℝ) * ((z b n - r : ℤ) : ℝ) / m))) := by
    rw [hE2', hE1, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hdecomp : (Count1 : ℂ) - ((g₁ : ℂ) / m) * (Count2 : ℂ) = E1 + E2 := by
    rw [hd1, hd2]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [rc_ind_split hm H₀, ← hg₁]
    ring
  -- the low inputs
  have hE1b : ‖E1‖ ≤ n0 * L := by
    have hterm : ∀ n, n0 ≤ n →
        costrInd g₁ (z b n) r - costrInd g₁ (intEval P n + b) r = 0 := by
      intro n hn
      have hv0 : 0 ≤ intEval P n + b := by
        have := hn0 n hn
        positivity
      have hmod := rk_score_modEq hβ c htr (intEval P n + b).toNat
      rw [Int.toNat_of_nonneg hv0] at hmod
      have hmod' : z b n ≡ intEval P n + b [ZMOD (g₁ : ℤ)] :=
        Int.ModEq.of_dvd (by exact_mod_cast Nat.gcd_dvd_right m H₀) hmod
      have hiff : z b n ≡ r [ZMOD (g₁ : ℤ)] ↔ intEval P n + b ≡ r [ZMOD (g₁ : ℤ)] :=
        ⟨fun h => hmod'.symm.trans h, fun h => hmod'.trans h⟩
      unfold costrInd
      rw [if_congr hiff rfl rfl, sub_self]
    have hsplit : ∑ n ∈ I, (wv n : ℂ) *
        (costrInd g₁ (z b n) r - costrInd g₁ (intEval P n + b) r) =
        ∑ n ∈ I.filter (fun n => n < n0),
          (wv n : ℂ) * (costrInd g₁ (z b n) r - costrInd g₁ (intEval P n + b) r) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with h
      · rfl
      · rw [hterm n (by omega), mul_zero]
    have hind : ∀ y w : ℤ, ‖costrInd g₁ y r - costrInd g₁ w r‖ ≤ 1 := by
      intro y w
      unfold costrInd
      split_ifs <;> simp
    have hsum : ‖∑ n ∈ I.filter (fun n => n < n0),
        (wv n : ℂ) * (costrInd g₁ (z b n) r - costrInd g₁ (intEval P n + b) r)‖ ≤ n0 * L := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _n ∈ I.filter (fun n => n < n0), L := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul]
            have hnl : n < n0 := (mem_filter.1 hn).2
            have h1 : ‖(wv n : ℂ)‖ ≤ L := cterm_weight_norm_le (by
              have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
              linarith) wt n (by
              have : (n : ℝ) ≤ n0 := by exact_mod_cast hnl.le
              have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
              linarith)
            have h2 := hind (z b n) (intEval P n + b)
            calc ‖(wv n : ℂ)‖ * ‖costrInd g₁ (z b n) r - costrInd g₁ (intEval P n + b) r‖ ≤
                L * 1 := mul_le_mul h1 h2 (norm_nonneg _) hL0
              _ = L := mul_one L
        _ = ((I.filter (fun n => n < n0)).card : ℝ) * L := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n0 * L := by
            refine mul_le_mul_of_nonneg_right ?_ hL0
            have : (I.filter (fun n => n < n0)).card ≤ n0 := by
              calc _ ≤ (range n0).card := Finset.card_le_card fun n hn =>
                    mem_range.2 (mem_filter.1 hn).2
                _ = n0 := card_range n0
            exact_mod_cast this
    rw [hE1, norm_mul, hsplit]
    have hgm : ‖((g₁ : ℂ) / m)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact (div_le_one hmR).2 hg₁m
    have h0 : 0 ≤ (n0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL0
    calc ‖((g₁ : ℂ) / m)‖ * _ ≤ 1 * (n0 * L) := mul_le_mul hgm hsum (norm_nonneg _) zero_le_one
      _ = n0 * L := one_mul _
  -- the remaining frequencies
  have hE2b : ‖E2‖ ≤ 2 * (K + 2) * X ^ (1 - η') := by
    have hk : ∀ k ∈ range m \ costrRes m H₀,
        ‖∑ n ∈ I, (wv n : ℂ) * eR ((k : ℝ) * ((z b n - r : ℤ) : ℝ) / m)‖ ≤
          2 * (K + 2) * X ^ (1 - η') := by
      intro k hk
      have hk' : ¬ (m : ℤ) ∣ (H₀ : ℤ) * k := by
        intro h
        rw [Finset.mem_sdiff] at hk
        exact hk.2 (mem_filter.2 ⟨hk.1, h⟩)
      have hb := hfreq k hk' X hX wt lo up hlo hup b
      have e : ∑ n ∈ I, (wv n : ℂ) * eR ((k : ℝ) * ((z b n - r : ℤ) : ℝ) / m) =
          eR (-((k : ℝ) * r / m)) * ∑ n ∈ I, (wv n : ℂ) * eR ((k : ℝ) * (z b n : ℝ) / m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_left_comm, ← ts_eR_add]
        congr 2
        push_cast
        ring
      rw [e, norm_mul, cchar_norm_eR, one_mul]
      exact hb
    rw [hE2, norm_mul, norm_inv, Complex.norm_natCast]
    have hcard : ((range m \ costrRes m H₀).card : ℝ) ≤ m := by
      have : (range m \ costrRes m H₀).card ≤ m :=
        (Finset.card_le_card Finset.sdiff_subset).trans (card_range m).le
      exact_mod_cast this
    have hpos : 0 ≤ 2 * (K + 2) * X ^ (1 - η') := by positivity
    calc (m : ℝ)⁻¹ * ‖∑ k ∈ range m \ costrRes m H₀, _‖ ≤
        (m : ℝ)⁻¹ * ∑ _k ∈ range m \ costrRes m H₀, 2 * (K + 2) * X ^ (1 - η') :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hk))
            (by positivity)
      _ = (m : ℝ)⁻¹ * ((range m \ costrRes m H₀).card * (2 * (K + 2) * X ^ (1 - η'))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ)⁻¹ * (m * (2 * (K + 2) * X ^ (1 - η'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpos) (by positivity)
      _ = 2 * (K + 2) * X ^ (1 - η') := by field_simp
  have hdiff : |Count1 - (g₁ : ℝ) / m * Count2| ≤ n0 * L + 2 * (K + 2) * X ^ (1 - η') := by
    have h : ((Count1 - (g₁ : ℝ) / m * Count2 : ℝ) : ℂ) = E1 + E2 := by
      rw [← hdecomp]; push_cast; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h]
    exact (norm_add_le _ _).trans (add_le_add hE1b hE2b)
  have h0 : 0 ≤ (n0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL0
  calc _ = |Count1 - (g₁ : ℝ) / m * Count2| := rfl
    _ ≤ n0 * L + 2 * (K + 2) * X ^ (1 - η') := hdiff
    _ ≤ C * X ^ (1 - η') := by rw [hC]; nlinarith

/-- Paper: Proposition `c:rank-resonance`, the arithmetic criterion (formal form: standard
convention, (c:rank-trace) from `i₀ = 0`, `H₀` by the finite gcd formula `LocalLaws.rankH0`). -/
theorem crankCriterion_holds : CRankCriterionStatement := by
  intro β _ hP hβZ c hc htr
  have hβ : 1 < β := hP.2.1
  refine ⟨rk_dvd_iff hβ c htr, rk_score_modEq hβ c htr, ?_, ?_⟩
  · intro m hm hcop P hPint hP1 hlead
    exact rcr_weighted hP hβZ c hc htr hm hcop P hPint hP1 hlead
  · intro h1 m
    rw [h1]
    exact Nat.coprime_one_right _

end GelfondSarnak.PisotResidues
