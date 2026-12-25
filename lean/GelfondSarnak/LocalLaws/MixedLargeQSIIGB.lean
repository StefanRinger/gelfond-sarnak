import GelfondSarnak.LocalLaws.MixedLargeQSIISlope

/-!
# Case Q, Type II: the averaged grid-bad error

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, Type II (as in the
proof of `c:ostrowski-sampling`, Type II): the grid-bad points `y` of a pair `(m₁, m₂)` are
points where `P(m_i y)` is grid-bad for the single copy (multiplier one); summing over the pairs
costs a factor `2M` (`csmp4_pair_sum`), the representations `n = m y ∈ [MY, 4MY)` cost the
divisor bound (`csmp4_pairs_GB`), and the single copy on `[MY, 4MY)` is counted by
`mixedQ_gridbad_card`. The result is `≪ M² Y^{-c}`. Modelled on `PisotNumeration.COst.costs_gbII_sum`
(file `PisotNumeration/COstSTypeIIg.lean`); the arithmetic `mixedQII_gb_err` is the case-Q variant of
`PisotNumeration.COst.costs_gbII_err` (here `Y^c/q ≤ Q ≤ Y^c` instead of `Q = Y^c`).

* `mixedQPP1`, `mixedQIIGB1`: the single copy and its grid-bad predicate;
* `mixedQII_gb_pair`: a grid-bad point of a pair is a grid-bad point of the single copy at
  `m₁ y` or `m₂ y`;
* `mixedQII_gb_count`: the sum over the pairs of the single-copy counts;
* `mixedQII_gb_err`: the arithmetic.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The single copy of case Q: `R(z) = P(z)` (one group, multiplier one). -/
def mixedQPP1 {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree) {q : ℕ} (hq : 2 ≤ q)
    (cs : MixedShapeConsts) (ε N : ℝ) :
    MixedQSPoly (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) :=
  mixedQPP hP1 hq 1 (Or.inl rfl) cs ε N (fun _ => 1) (fun _ => one_ne_zero)

/-- The grid-bad predicate of the single copy. -/
def mixedQIIGB1 {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree) {q : ℕ} (hq : 2 ≤ q)
    (cs : MixedShapeConsts) (Lstar ε N : ℝ) (Jz : ℕ) (n : ℤ) : Prop :=
  mixedQGridBad (mixedQPP1 hP1 hq cs ε N) Lstar ε N Jz n

/-- A grid-bad point `y` of the pair `(m₁, m₂)` is a grid-bad point of the single copy at
`m₁ y` or at `m₂ y`. -/
theorem mixedQII_gb_pair {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree) {q : ℕ} (hq : 2 ≤ q)
    (cs : MixedShapeConsts) (Lstar ε N : ℝ) (Jz : ℕ) (m₁ m₂ : ℕ)
    (pp : MixedQSPoly (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs)) (hPP : pp.P = P)
    (hm1 : pp.mm ⟨0, by show 0 < 2; norm_num⟩ = m₁)
    (hm2 : pp.mm ⟨1, by show 1 < 2; norm_num⟩ = m₂) (y : ℕ)
    (h : mixedQGridBad pp Lstar ε N Jz (y : ℤ)) :
    mixedQIIGB1 hP1 hq cs Lstar ε N Jz ((m₁ * y : ℕ) : ℤ) ∨
      mixedQIIGB1 hP1 hq cs Lstar ε N Jz ((m₂ * y : ℕ) : ℤ) := by
  obtain ⟨i, k, hk, hin⟩ := h
  have hVN : ∀ j (m : ℕ), pp.mm j = m →
      mixedQVN pp j (y : ℤ) = mixedQVN (mixedQPP1 hP1 hq cs ε N) ⟨0, by show 0 < 1; norm_num⟩
        ((m * y : ℕ) : ℤ) := by
    intro j m hm
    unfold mixedQVN mixedQVR
    congr 1
    rw [mixedQPoly_eval, mixedQPoly_eval, hm, hPP]
    change (P.map (algebraMap ℚ ℝ)).eval _ = (P.map (algebraMap ℚ ℝ)).eval
      (((1 : ℤ) : ℝ) * ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (((m * y : ℕ) : ℤ) : ℝ))
    congr 1
    push_cast; ring
  rcases i with ⟨i, hi⟩
  have hi2 : i < 2 := hi
  interval_cases i
  · left
    refine ⟨⟨0, by show 0 < 1; norm_num⟩, k, hk, ?_⟩
    rw [← hVN _ m₁ hm1]
    exact hin
  · right
    refine ⟨⟨0, by show 0 < 1; norm_num⟩, k, hk, ?_⟩
    rw [← hVN _ m₂ hm2]
    exact hin

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: `c:ostrowski-sampling`, Type II, for case Q: the sum over the pairs of the
single-copy grid-bad counts, by the pair sum, the divisor bound and the single-copy count on
`[MY, 4MY)`. -/
theorem mixedQII_gb_count {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (cs : MixedShapeConsts)
    {η κ L₀ : ℝ} (hGB : MixedQGB P.natDegree η κ L₀) {x₀ : ℝ}
    (hR0 : ∀ x : ℝ, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    {ξ Cdiv : ℝ} (hξ : 0 < ξ)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ ξ)
    (Lstar ε N : ℝ) (Jz : ℕ) (hQ2 : (2 : ℝ) < mixedQRadix q ε N)
    (hH4 : 4 ≤ mixedQHz q P.natDegree ε N) (M Yn : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Yn)
    (hL₀ : L₀ ≤ ((3 * M * Yn : ℕ) : ℝ)) (hx₀ : x₀ ≤ (Yn : ℝ))
    (hup : (⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ : ℝ) * (P.leadingCoeff : ℝ) ≤
      4 * (mixedQRadix q ε N : ℝ) ^ (mixedQHz q P.natDegree ε N + 1) *
        ((3 * M * Yn : ℕ) : ℝ) ^ (-η))
    (hlow : 4 * (mixedQRadix q ε N : ℝ) ^ Jz * ⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ * csmp4Bp P ≤
      ((3 * M * Yn : ℕ) : ℝ) ^ ((P.natDegree : ℝ) - η)) :
    (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
        mixedQIIGB1 hP1 hq cs Lstar ε N Jz ((m₁ * y : ℕ) : ℤ) ∨
        mixedQIIGB1 hP1 hq cs Lstar ε N Jz ((m₂ * y : ℕ) : ℤ))).card : ℝ)) ≤
      2 * M * (((1 * mixedQnZ q P.natDegree Lstar ε N : ℕ) : ℝ) *
        (costsCA 1 * (2 * (mixedQRadix q ε N : ℝ)) *
          (((3 * M * Yn : ℕ) : ℝ) / ⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ +
            ⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ * ((3 * M * Yn : ℕ) : ℝ) ^ (1 - κ))) *
        (Cdiv * ((4 * M * Yn : ℕ) : ℝ) ^ ξ)) := by
  set pp1 := mixedQPP1 hP1 hq cs ε N with hpp1
  set GBn : ℤ → Prop := fun w => mixedQIIGB1 hP1 hq cs Lstar ε N Jz w with hGBn
  -- the single copy on `[MY, 4MY)`
  have hVN : ∀ i (z : ℤ), ((M * Yn : ℕ) : ℤ) ≤ z →
      ((mixedQVN pp1 i z : ℕ) : ℝ) = mixedQVR pp1 i z := by
    intro i z hz
    refine mixedQ_VN_eq pp1 hP i z ?_
    rw [mixedQVR_eq_R]
    refine hR0 _ ?_
    have h1 : (((M * Yn : ℕ) : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have h2 : (Yn : ℝ) ≤ ((M * Yn : ℕ) : ℝ) := by
      have : Yn ≤ M * Yn := Nat.le_mul_of_pos_left _ (by omega)
      exact_mod_cast this
    have hm : (pp1.mm i : ℝ) = 1 := by
      show ((1 : ℤ) : ℝ) = 1; norm_num
    rw [hm, one_mul]
    push_cast at h1 h2
    linarith
  have hΛ : ∀ i, |(pp1.P.leadingCoeff : ℝ) * (pp1.mm i : ℝ) ^
      (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs).s| ≤ (P.leadingCoeff : ℝ) := by
    intro i
    have hm : (pp1.mm i : ℝ) = 1 := by
      show ((1 : ℤ) : ℝ) = 1; norm_num
    rw [hm, one_pow, mul_one]
    have : (0 : ℝ) ≤ (P.leadingCoeff : ℝ) := by exact_mod_cast hlead.le
    exact (abs_of_nonneg this).le
  have hcount := hGB pp1 rfl hlead (by
      show ((csmp4Bp P : ℚ) * P.leadingCoeff).den = 1
      exact mixedQ_Bp_den P P.natDegree) Lstar ε N Jz hQ2 hH4
    (3 * M * Yn) hL₀ ((M * Yn : ℕ) : ℤ) hVN (P.leadingCoeff : ℝ) hΛ hup hlow
  -- the divisor bound
  have hpairs := csmp4_pairs_GB (fun x : ℝ => GBn ⌊x⌋) M Yn hM hY hξ hCdiv
  have hfl1 : ∀ m y : ℕ, (⌊(m : ℝ) * (y : ℝ)⌋ : ℤ) = ((m * y : ℕ) : ℤ) := fun m y => by
    rw [← Nat.cast_mul, Int.floor_natCast]
  have hfl2 : ∀ n : ℕ, (⌊((M * Yn + n : ℕ) : ℝ)⌋ : ℤ) = ((M * Yn : ℕ) : ℤ) + n := fun n => by
    rw [Int.floor_natCast]; push_cast; ring
  simp only [hfl1, hfl2] at hpairs
  -- the pairs
  have hps := csmp4_pair_sum (fun m y => GBn ((m * y : ℕ) : ℤ)) (Ico M (2 * M))
    (Ico Yn (2 * Yn))
  have hIc : (Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
  rw [hIc] at hps
  refine hps.trans (mul_le_mul_of_nonneg_left (hpairs.trans ?_) (by positivity))
  refine mul_le_mul_of_nonneg_right hcount ?_
  have h1 := hCdiv 1 le_rfl
  simp at h1
  exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The averaged grid-bad error of Type II, case Q (variant of `PisotNumeration.COst.costs_gbII_err`
with `Y^c/q ≤ Q ≤ Y^c`). -/
theorem mixedQII_gb_err {Y Λ M R B CAA Cdiv κ κ' c b S GBc Q qq : ℝ} (hY1 : 1 ≤ Y)
    (hYΛ : Y ≤ Λ) (hΛ : Λ ≤ 2 * (2 * Y) ^ (1 / b)) (hΛM : Λ = M * Y) (hb0 : 0 < b)
    (hb1 : b ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (hQ1 : 1 ≤ Q)
    (hQlo : Y ^ c ≤ qq * Q) (hQhi : Q ≤ Y ^ c) (hR5 : Q ^ 5 ≤ R) (hR2 : R ≤ 2 * Q ^ 5)
    (hκ' : κ' ≤ κ) (hκ'1 : κ' ≤ 1) (h8 : 8 * c ≤ κ') (hB : 0 ≤ B)
    (hCAA : 0 ≤ CAA) (hCdiv : 0 ≤ Cdiv)
    (hGBc : GBc ≤ B * (CAA * (2 * Q) * (3 * Λ / R + R * (3 * Λ) ^ (1 - κ))))
    (hS : S ≤ 2 * M * (GBc * (Cdiv * (4 * Λ) ^ (b * c)))) :
    2 * S / Y ≤ 384 * (qq ^ 4 + 2) * B * CAA * Cdiv * M ^ 2 * Y ^ (-c) := by
  have hY0 : 0 < Y := by linarith
  have hΛ1 : 1 ≤ Λ := hY1.trans hYΛ
  have hΛ0 : 0 < Λ := by linarith
  have hM0 : 0 < M := by
    rw [hΛM] at hΛ0; exact pos_of_mul_pos_left hΛ0 hY0.le
  have hQ0 : 0 < Q := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR5
  set yc := Y ^ c with hyc
  have hyc1 : 1 ≤ yc := Real.one_le_rpow hY1 hc.le
  -- the divisor factor
  have hbc1 : b * c ≤ 1 := by nlinarith
  have hbc : b * c / b = c := by field_simp
  have hW : (4 * Λ) ^ (b * c) ≤ 16 * yc := by
    have h1 := costs_scale_pow hY1 hΛ0.le hΛ hb0 (by positivity) hbc1 (by rw [hbc]; exact hc1)
    rw [hbc] at h1
    have h2 : (4 : ℝ) ^ (b * c) ≤ 4 := by
      calc (4 : ℝ) ^ (b * c) ≤ 4 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hbc1
        _ = 4 := Real.rpow_one 4
    rw [Real.mul_rpow (by norm_num) hΛ0.le]
    calc (4 : ℝ) ^ (b * c) * Λ ^ (b * c) ≤ 4 * (4 * yc) :=
          mul_le_mul h2 h1 (by positivity) (by norm_num)
      _ = 16 * yc := by ring
  -- the bracket
  have hκ1' : (3 * Λ) ^ (1 - κ) ≤ 3 * (Λ * Y ^ (-κ')) := by
    have h1 : (3 * Λ) ^ (1 - κ) ≤ (3 * Λ) ^ (1 - κ') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hΛ0.le (z := 1 - κ')] at h1
    have h2 : (3 : ℝ) ^ (1 - κ') ≤ 3 := by
      calc (3 : ℝ) ^ (1 - κ') ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one 3
    have h3 : Λ ^ (1 - κ') = Λ * Λ ^ (-κ') := by
      rw [Real.rpow_sub hΛ0, Real.rpow_one, Real.rpow_neg hΛ0.le, div_eq_mul_inv]
    have h4 : Λ ^ (-κ') ≤ Y ^ (-κ') := Real.rpow_le_rpow_of_nonpos hY0 hYΛ (by linarith)
    calc (3 * Λ) ^ (1 - κ) ≤ 3 ^ (1 - κ') * Λ ^ (1 - κ') := h1
      _ ≤ 3 * (Λ * Y ^ (-κ')) := by
          rw [h3]
          exact mul_le_mul h2 (mul_le_mul_of_nonneg_left h4 hΛ0.le) (by positivity)
            (by norm_num)
  have hbr : 3 * Λ / R + R * (3 * Λ) ^ (1 - κ) ≤
      3 * Λ * (1 / Q ^ 5 + 2 * Q ^ 5 * Y ^ (-κ')) := by
    have h1 : 3 * Λ / R ≤ 3 * Λ / Q ^ 5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hR5
    have h2 : R * (3 * Λ) ^ (1 - κ) ≤ 2 * Q ^ 5 * (3 * (Λ * Y ^ (-κ'))) :=
      mul_le_mul hR2 hκ1' (by positivity) (by positivity)
    calc 3 * Λ / R + R * (3 * Λ) ^ (1 - κ) ≤
        3 * Λ / Q ^ 5 + 2 * Q ^ 5 * (3 * (Λ * Y ^ (-κ'))) := add_le_add h1 h2
      _ = 3 * Λ * (1 / Q ^ 5 + 2 * Q ^ 5 * Y ^ (-κ')) := by ring
  have hS' : S ≤ 2 * M * (B * (CAA * (2 * Q) * (3 * Λ * (1 / Q ^ 5 + 2 * Q ^ 5 * Y ^ (-κ')))) *
      (Cdiv * (16 * yc))) := by
    refine hS.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left hW hCdiv) (by positivity) (by positivity)
    exact hGBc.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbr (by positivity)) hB)
  -- the two powers
  have hinv : Y ^ (-c) = yc⁻¹ := by rw [hyc, Real.rpow_neg hY0.le]
  have he1 : yc * (1 / Q ^ 4) ≤ qq ^ 4 * Y ^ (-c) := by
    have hq4 : yc ^ 4 ≤ (qq * Q) ^ 4 := pow_le_pow_left₀ (by positivity) hQlo 4
    rw [hinv, mul_one_div, div_le_iff₀ (by positivity)]
    have h3 : yc ≤ yc ^ 3 := le_self_pow₀ hyc1 (by norm_num)
    have e : qq ^ 4 * yc⁻¹ * Q ^ 4 = (qq * Q) ^ 4 * yc⁻¹ := by ring
    rw [e]
    calc yc ≤ yc ^ 3 := h3
      _ = yc ^ 4 * yc⁻¹ := by field_simp
      _ ≤ (qq * Q) ^ 4 * yc⁻¹ := mul_le_mul_of_nonneg_right hq4 (by positivity)
  have he2 : yc * (Q ^ 6 * Y ^ (-κ')) ≤ Y ^ (-c) := by
    have hQ6 : Q ^ 6 ≤ yc ^ 6 := pow_le_pow_left₀ hQ0.le hQhi 6
    have h7 : yc * yc ^ 6 = Y ^ (7 * c) := by
      rw [hyc, ← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num; ring_nf
    calc yc * (Q ^ 6 * Y ^ (-κ')) ≤ yc * (yc ^ 6 * Y ^ (-κ')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ6 (by positivity))
            (by positivity)
      _ = Y ^ (7 * c) * Y ^ (-κ') := by rw [← h7]; ring
      _ = Y ^ (7 * c + -κ') := by rw [Real.rpow_add hY0]
      _ ≤ Y ^ (-c) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hfin : 2 * (2 * M * (B * (CAA * (2 * Q) * (3 * Λ * (1 / Q ^ 5 + 2 * Q ^ 5 * Y ^ (-κ')))) *
      (Cdiv * (16 * yc)))) / Y =
      384 * B * CAA * Cdiv * M ^ 2 * (yc * (1 / Q ^ 4) + 2 * (yc * (Q ^ 6 * Y ^ (-κ')))) := by
    rw [hΛM]; field_simp; ring
  have hK : 0 ≤ 384 * B * CAA * Cdiv * M ^ 2 := by positivity
  calc 2 * S / Y ≤ 2 * (2 * M * (B * (CAA * (2 * Q) * (3 * Λ * (1 / Q ^ 5 + 2 * Q ^ 5 *
        Y ^ (-κ')))) * (Cdiv * (16 * yc)))) / Y := by
        apply div_le_div_of_nonneg_right _ hY0.le; linarith
    _ = 384 * B * CAA * Cdiv * M ^ 2 * (yc * (1 / Q ^ 4) + 2 * (yc * (Q ^ 6 * Y ^ (-κ')))) :=
        hfin
    _ ≤ 384 * B * CAA * Cdiv * M ^ 2 * (qq ^ 4 * Y ^ (-c) + 2 * Y ^ (-c)) := by
        apply mul_le_mul_of_nonneg_left _ hK; linarith
    _ = 384 * (qq ^ 4 + 2) * B * CAA * Cdiv * M ^ 2 * Y ^ (-c) := by ring

end GelfondSarnak.LocalLaws
