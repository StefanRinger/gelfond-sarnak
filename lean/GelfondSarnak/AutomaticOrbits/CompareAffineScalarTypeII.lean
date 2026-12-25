import GelfondSarnak.AutomaticOrbits.CompareAffineScalarTypeI
import GelfondSarnak.AutomaticOrbits.CompareAffineTypeII

/-!
# The scalar clause for affine inputs: Type II

Paper, `b:z1-comparison`, scalar clause, with §`b:affine-models`, Type II: `L = 1`, the two-group
template of the scalar data, `v = m₂` varying, `m₁` fixed. The bad pairs are those for which
`v = m₂` fails a test, at most `M² X^{-ρ}`; for every other pair and every inner interval the pair
sum `∑ f(m₁ n) conj f(m₂ n)` is the signed window product of `b:def-window-product` at every
translated point of the upper part of the interval, and the local window theorem bounds it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter PisotNumeration Automata Arithmetic

set_option maxHeartbeats 1600000 in
/-- Paper: `b:z1-comparison`, scalar clause, §`b:affine-models`, Type II. The bad pairs of the
scalar sequence along affine inputs and the pair sums of the good pairs, uniformly in the shift
`|b| ≤ X^{B₀}` and the twist of degree at most `k`. -/
theorem cmp_scalar_affine_typeII_pairs (q : ℕ) (hq : 2 ≤ q) (wt : ℕ → ℝ) (hw0 : wt 0 = 0)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hdeg : P.natDegree = 1)
    (hlc : 0 < P.leadingCoeff) (B₀ : ℝ) (hB₀ : 0 < B₀) (k : ℕ) :
    ∃ c₂ Cm eta X₀ : ℝ, 0 < c₂ ∧ 0 ≤ Cm ∧ 0 < eta ∧ eta ≤ 1 / 4 ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ → ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
      ∀ (Mb Y : ℕ), 1 ≤ Mb → 1 ≤ Y → X ^ cmpAffineC / 2 < (Mb : ℝ) →
        X ^ cmpAffineC / 2 < (Y : ℝ) → X / 4 < (Mb : ℝ) * (Y : ℝ) →
        (Mb : ℝ) * (Y : ℝ) < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ (Mb : ℝ) ^ 2 * (1 * X ^ (-eta)) ∧
        ∀ first ∈ Finset.Ico Mb (2 * Mb), ∀ second ∈ Finset.Ico Mb (2 * Mb),
          (first, second) ∉ bad → ∀ inner : SummationInterval (Y : ℝ),
          ‖∑ n ∈ inner.indices, cmpScalarSeq q wt P b Q (first * n) *
              conj (cmpScalarSeq q wt P b Q (second * n))‖ ≤
            Cm * Y * X ^ (-c₂ * carryDefect q wt) + 4 * Y * X ^ (-eta) := by
  let data := cmpScalarData q hq k
  let shape := globalLocalShape data 1 2 le_rfl (Or.inr rfl)
  have hs : shape.degree = 1 := rfl
  have hpositions : ∀ a, shape.positionCount a = 1 := fun _ => rfl
  let star := cmpScalarStar q hq k 2 (Or.inr rfl)
  let w := cmpAffineWindow B₀
  have hw : 11 < w := cmpAffineWindow_gt hB₀.le
  have hA : 0 < P.leadingCoeff.num := Rat.num_pos.mpr hlc
  have hB : 1 ≤ P.leadingCoeff.den := P.leadingCoeff.den_pos
  obtain ⟨ε₀, lam, hlam, cLoc, CLoc, hε₀, hε₀small, hlamEq, hcLoc, hCLoc, hev⟩ :=
    cmp_scalar_setup q hq k 2 (Or.inr rfl) hw hA hB
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  let fixed₁ := cmpAffineFixed shape star w hw lam hlam
  let alpha : ℝ := (P.leadingCoeff : ℝ)
  have halpha : 0 < alpha := Rat.cast_pos.mpr hlc
  have halphaEq : alpha = (P.leadingCoeff.num : ℝ) / (P.leadingCoeff.den : ℝ) := Rat.cast_def _
  let β₀ : ℝ := (P.coeff 0 : ℝ)
  let τ : ℝ := 1 / 100000000
  have hτ : 0 < τ := by norm_num
  have hlampos : 0 < lam := by linarith
  let c : ℝ := cmpAffineC
  have hc : 0 < c := by norm_num [c, cmpAffineC]
  let K : ℝ := 2 * (8 * alpha) + |β₀| + 2
  let sp : ℝ := c / 2 * τ * lam⁻¹
  have hsp : 0 < sp := by positivity
  let errP : ℝ := c / 2 * (1 - 2 * τ)
  have herrP : 0 < errP := by norm_num [errP, c, cmpAffineC, τ]
  let ρ : ℝ := c / 2 * τ * (ε₀ / 2)
  have hρ : 0 < ρ := by positivity
  have hρle : ρ ≤ errP := by
    simp only [ρ, errP, c, τ, cmpAffineC]
    nlinarith
  have hρ4 : ρ ≤ 1 / 4 := by
    simp only [ρ, c, τ, cmpAffineC]
    nlinarith
  let c₂ : ℝ := ρ * cLoc
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (16 : ℝ)).and
    ((eventually_ge_atTop K).and
      (((tendsto_rpow_atTop (show 0 < c / 2 by positivity)).eventually
        (eventually_ge_atTop 2)).and
      (((tendsto_rpow_atTop (show 0 < c / 2 * τ by positivity)).eventually
        (eventually_ge_atTop N₁)).and
        ((tendsto_rpow_atTop hsp).eventually (eventually_ge_atTop 2))))))
  refine ⟨c₂, CLoc, ρ, X₀, hc₂, hCLoc.le, hρ, hρ4, ?_⟩
  intro X hX b hb Q hQ Mb Y hMb hY hMbc hYc hlow hup
  obtain ⟨hX16, hXK, hXc2, hXN₁, hXsp⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hYR1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hMbR : (0 : ℝ) < Mb := by exact_mod_cast hMb
  have hXcc : X ^ (c / 2) ≤ X ^ c / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc X ^ (c / 2) * 2 ≤ X ^ (c / 2) * X ^ (c / 2) :=
          mul_le_mul_of_nonneg_left hXc2 (by positivity)
      _ = X ^ c := by rw [← Real.rpow_add hXpos]; congr 1; ring
  have hYlow : X ^ (c / 2) ≤ (Y : ℝ) := hXcc.trans hYc.le
  have hMblow : X ^ (c / 2) ≤ (Mb : ℝ) := hXcc.trans hMbc.le
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Y : ℝ) ^ τ := ⟨_, rfl⟩
  have hNlow : X ^ (c / 2 * τ) ≤ N := by
    rw [hNdef, Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow (by positivity) hYlow hτ.le
  obtain ⟨⟨hN1, grid, hQub, hQlb, hQa2, hbadProp⟩, hLocal⟩ := hN₁ N (hXN₁.trans hNlow)
  have hN0 : 0 < N := by linarith
  set Qr : ℕ := localRadix (rationalAffineLocalFixed shape star w hw) ε₀ N
  have hMbN : N ^ (100 : ℝ) ≤ (Mb : ℝ) := by
    calc N ^ (100 : ℝ) = (Y : ℝ) ^ (100 * τ) := by
          rw [hNdef, ← Real.rpow_mul hYR.le]
          ring_nf
      _ ≤ (X ^ (2 : ℝ)) ^ (100 * τ) := by
          apply Real.rpow_le_rpow hYR.le _ (by positivity)
          have hMb1 : (1 : ℝ) ≤ Mb := by exact_mod_cast hMb
          have hYle : (Y : ℝ) ≤ (Mb : ℝ) * (Y : ℝ) := by nlinarith
          rw [Real.rpow_two]
          nlinarith
      _ = X ^ (2 * (100 * τ)) := by rw [← Real.rpow_mul hXpos.le]
      _ ≤ X ^ (c / 2) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [c, cmpAffineC, τ])
      _ ≤ (Mb : ℝ) := hMblow
  have hQ_lb : X ^ ρ ≤ (Qr : ℝ) := by
    calc X ^ ρ = (X ^ (c / 2 * τ)) ^ (ε₀ / 2) := by
          rw [← Real.rpow_mul hXpos.le]
        _ ≤ N ^ (ε₀ / 2) := Real.rpow_le_rpow (by positivity) hNlow (by positivity)
        _ ≤ (Qr : ℝ) := hQlb
  -- the bad pairs
  let bad : Finset (ℕ × ℕ) :=
    ((Finset.Ico Mb (2 * Mb)) ×ˢ (Finset.Ico Mb (2 * Mb))).filter fun p =>
      rationalAffineBadParam (shape := shape) star w hw grid P.leadingCoeff.num
        P.leadingCoeff.den 1 (fun _ => p.1) p.2
  refine ⟨bad, ?_, ?_⟩
  · have hQ_inv : ((Qr : ℝ))⁻¹ ≤ X ^ (-ρ) := by
      rw [Real.rpow_neg hXpos.le]
      exact inv_anti₀ (by positivity) hQ_lb
    have hrow (m1 : ℕ) : (((Finset.Ico Mb (Mb + Mb)).filter fun m2 =>
        rationalAffineBadParam (shape := shape) star w hw grid P.leadingCoeff.num
          P.leadingCoeff.den 1 (fun _ => m1) m2).card : ℝ) ≤ (Mb : ℝ) * ((Qr : ℝ))⁻¹ := by
      have hp := hbadProp 1 le_rfl
        (by simpa using Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 / 10))
        (fun _ => m1) Mb Mb hMb hMbN
      have := (div_le_iff₀ hMbR).mp hp
      linarith
    have hsum_eq : (bad.card : ℝ) = ∑ m1 ∈ Finset.Ico Mb (2 * Mb),
        (((Finset.Ico Mb (Mb + Mb)).filter fun m2 =>
          rationalAffineBadParam (shape := shape) star w hw grid P.leadingCoeff.num
            P.leadingCoeff.den 1 (fun _ => m1) m2).card : ℝ) := by
      have heq_nat : bad.card = ∑ m1 ∈ Finset.Ico Mb (2 * Mb),
          ((Finset.Ico Mb (Mb + Mb)).filter fun m2 =>
            rationalAffineBadParam (shape := shape) star w hw grid P.leadingCoeff.num
              P.leadingCoeff.den 1 (fun _ => m1) m2).card := by
        simp only [bad, Finset.card_filter, Finset.sum_product, two_mul]
      exact_mod_cast heq_nat
    rw [hsum_eq]
    calc _ ≤ ∑ _m1 ∈ Finset.Ico Mb (2 * Mb), (Mb : ℝ) * ((Qr : ℝ))⁻¹ :=
          Finset.sum_le_sum fun m1 _ => hrow m1
      _ = (Mb : ℝ) * ((Mb : ℝ) * ((Qr : ℝ))⁻¹) := by
          simp [Nat.card_Ico, show 2 * Mb - Mb = Mb by omega]
      _ ≤ (Mb : ℝ) * ((Mb : ℝ) * X ^ (-ρ)) := by gcongr
      _ = (Mb : ℝ) ^ 2 * (1 * X ^ (-ρ)) := by ring
  · intro m₁ hm₁ m₂ hm₂ hgood inner
    have hnotBad : ¬ rationalAffineBadParam (shape := shape) star w hw grid P.leadingCoeff.num
        P.leadingCoeff.den 1 (fun _ => m₁) m₂ := fun hbad' =>
      hgood (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂⟩, hbad'⟩)
    have hm₁1 : 1 ≤ m₁ := by have := (Finset.mem_Ico.mp hm₁).1; omega
    have hm₂1 : 1 ≤ m₂ := by have := (Finset.mem_Ico.mp hm₂).1; omega
    let mult : Fin 2 → ℕ := fun g => twoGroupMultiplier m₁ m₂ g
    have hmult : ∀ g, 1 ≤ mult g := by
      intro g
      simp only [mult, twoGroupMultiplier]
      split_ifs <;> assumption
    have hmult0 : mult 0 = m₁ := by simp [mult, twoGroupMultiplier]
    have hmult1 : mult 1 = m₂ := by simp [mult, twoGroupMultiplier]
    have hmult_lt : ∀ g, (mult g : ℝ) ≤ 2 * Mb := by
      intro g
      have h1 := (Finset.mem_Ico.mp hm₁).2
      have h2 := (Finset.mem_Ico.mp hm₂).2
      have : mult g ≤ 2 * Mb := by
        simp only [mult, twoGroupMultiplier]
        split_ifs <;> omega
      exact_mod_cast this
    have href : (rationalAffineLocalFixed shape star w hw).reference.1 = (1 : Fin 2) := rfl
    have hlead : ∀ g : Fin shape.groups, alpha * (mult g : ℝ) * ((1 : ℕ) : ℝ) =
        (P.leadingCoeff.num : ℝ) / (P.leadingCoeff.den : ℝ) *
          (if g = (rationalAffineLocalFixed shape star w hw).reference.1 then
            (((1 : ℕ) : ℝ) * (m₂ : ℝ)) else (((fun _ => m₁) g : ℕ) : ℝ)) := by
      intro g
      rw [href, ← halphaEq]
      fin_cases g <;> simp [mult, twoGroupMultiplier]
    -- the canonical inner interval and its upper part
    obtain ⟨hcanon, hcanonRange⟩ := summationInterval_canonical_Ico inner
    set A := naturalIntervalStart inner.indices
    set L := inner.indices.card
    let f := cmpScalarSeq q wt P b Q
    let G : ℕ → ℂ := fun n => f (m₁ * n) * conj (f (m₂ * n))
    have hG : ∀ n, ‖G n‖ ≤ 1 := by
      intro n
      simp only [G, norm_mul, Complex.norm_conj]
      have h1 := cmp_norm_scalarSeq_le q wt P b Q (m₁ * n)
      have h2 := cmp_norm_scalarSeq_le q wt P b Q (m₂ * n)
      nlinarith [norm_nonneg (f (m₁ * n)), norm_nonneg (f (m₂ * n))]
    have hthr₁ := cmp_scalar_threshold hPint hdeg hlc b hm₁1
    have hthr₂ := cmp_scalar_threshold hPint hdeg hlc b hm₂1
    set T₁ : ℕ := ⌈-(β₀ + (b : ℝ)) / (alpha * (m₁ : ℝ))⌉₊
    set T₂ : ℕ := ⌈-(β₀ + (b : ℝ)) / (alpha * (m₂ : ℝ))⌉₊
    have hzero : ∀ n < max T₁ T₂, G n = 0 := by
      intro n hn
      rcases lt_max_iff.mp hn with h | h
      · have hneg := (hthr₁ n).1 h
        simp only [G, f, cmpScalarSeq, digitCharZ,
          ite_eq_right_iff.mpr (fun h' => absurd h' (not_le.mpr hneg)), zero_mul]
      · have hneg := (hthr₂ n).1 h
        simp only [G, f, cmpScalarSeq, digitCharZ,
          ite_eq_right_iff.mpr (fun h' => absurd h' (not_le.mpr hneg)), zero_mul, map_zero,
          mul_zero]
    have hsumEq : ∑ n ∈ inner.indices, f (m₁ * n) * conj (f (m₂ * n)) =
        ∑ n ∈ Finset.range L, G (A + n) := by
      rw [hcanon, Finset.sum_Ico_eq_sum_range, show A + L - A = L by omega]
    have hupper := cmp_sum_upper_part G A L (max T₁ T₂) hzero
    set A' := max A (max T₁ T₂)
    set L' := A + L - A'
    have hL' : (L' : ℝ) ≤ 6 * (Y : ℝ) := by
      have hLL : L' ≤ L := by omega
      have : (L' : ℝ) ≤ L := by exact_mod_cast hLL
      rcases Nat.eq_zero_or_pos L with hL0 | hL0
      · have : L' = 0 := by omega
        rw [this, Nat.cast_zero]
        positivity
      · have h0 := (hcanonRange A (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).1
        have h1 := (hcanonRange (A + L - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
        have hcast : ((A + L - 1 : ℕ) : ℝ) = (A : ℝ) + (L : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [hcast] at h1
        linarith
    -- the scale, lengths and the error
    have hNscale : X ^ sp ≤ N ^ lam⁻¹ := by
      calc X ^ sp = (X ^ (c / 2 * τ)) ^ lam⁻¹ := by rw [← Real.rpow_mul hXpos.le]
        _ ≤ N ^ lam⁻¹ := Real.rpow_le_rpow (by positivity) hNlow (by positivity)
    obtain ⟨hZ, hT⟩ := cmp_affine_lengths_le hs star hw hlam hlamEq hN1 hε₀small hQub
    have hN2 : N ^ 2 = (Y : ℝ) ^ (2 * τ) := by
      rw [hNdef, ← Real.rpow_natCast, ← Real.rpow_mul hYR.le]
      norm_num
    have hN2Y : N ^ 2 ≤ (Y : ℝ) := by
      rw [hN2]
      calc (Y : ℝ) ^ (2 * τ) ≤ (Y : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hYR1 (by norm_num [τ])
        _ = Y := Real.rpow_one _
    have herror : 2 * ((1 * (localOuterLength (N ^ lam⁻¹) +
        localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) / (Y : ℝ) ≤
        4 * X ^ (-ρ) := by
      push_cast
      have hsum : (localOuterLength (N ^ lam⁻¹) : ℝ) +
          (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ) ≤
          2 * (Y : ℝ) ^ (2 * τ) := by
        rw [← hN2]
        linarith
      calc 2 * (1 * ((localOuterLength (N ^ lam⁻¹) : ℝ) +
            (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ))) / (Y : ℝ)
          ≤ 2 * (1 * (2 * (Y : ℝ) ^ (2 * τ))) / (Y : ℝ) := by gcongr
        _ = 4 * (Y : ℝ) ^ (2 * τ - 1) := by
            rw [Real.rpow_sub_one hYR.ne']
            ring
        _ ≤ 4 * (X ^ (c / 2)) ^ (2 * τ - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hYlow
              (by norm_num [τ])) (by norm_num)
        _ = 4 * X ^ (-errP) := by
            rw [← Real.rpow_mul hXpos.le]
            have he : c / 2 * (2 * τ - 1) = -errP := by
              simp only [errP]
              ring
            rw [he]
        _ ≤ 4 * X ^ (-ρ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
              (by norm_num)
    -- the window identity on the upper part
    have hQa : ∀ a, 2 ≤ localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a := by
      intro a
      rw [cmp_affine_baseRadix_eq hs star hw hlam hlamEq hN0 a]
      exact hQa2 a
    have hNw : X ^ (B₀ + 2) ≤ N ^ w := by
      calc X ^ (B₀ + 2) ≤ X ^ (c / 2 * τ * w) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by
              simp only [c, τ, w, cmpAffineWindow, cmpAffineC]
              norm_num
              linarith)
        _ = (X ^ (c / 2 * τ)) ^ w := by rw [← Real.rpow_mul hXpos.le]
        _ ≤ N ^ w := Real.rpow_le_rpow (by positivity) hNlow (by linarith)
    let twistAt : ℕ → Polynomial ℝ := fun n =>
      Q.comp (C ((m₁ : ℝ)) * Polynomial.X + C ((m₁ : ℝ) * (n : ℝ))) -
        Q.comp (C ((m₂ : ℝ)) * Polynomial.X + C ((m₂ : ℝ) * (n : ℝ)))
    have htwistDeg : ∀ n, (twistAt n).natDegree ≤ shape.twistDegree := by
      intro n
      have hlin (m : ℕ) : (C ((m : ℝ)) * Polynomial.X + C ((m : ℝ) * (n : ℝ))).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
          (by rw [natDegree_C]; omega))
      have hcomp (m : ℕ) :
          (Q.comp (C ((m : ℝ)) * Polynomial.X + C ((m : ℝ) * (n : ℝ)))).natDegree ≤ k :=
        natDegree_comp_le.trans ((Nat.mul_le_mul hQ (hlin m)).trans (by omega))
      refine (natDegree_sub_le _ _).trans ((max_le (hcomp m₁) (hcomp m₂)).trans ?_)
      change k ≤ max k 1
      omega
    have hwindow : ∀ n x t : ℕ, A' ≤ n → n < A' + L' →
        x < localOuterLength (N ^ lam⁻¹) →
        t < localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) →
        G (n + 1 * (x + t)) =
          e ((twistAt n).eval ((x : ℝ) + ((1 : ℕ) : ℝ) * (t : ℝ))) *
            localWindowProduct fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) (fun _ _ => wt)
              (cmpAffineDatum shape hs alpha halpha mult hmult (n : ℝ) 1 le_rfl
                (fun _ => β₀ + (b : ℝ)) (twistAt n) (htwistDeg n)) x t := by
      intro n x t hn1 hn2 hx ht
      have hnT : max T₁ T₂ ≤ n + 1 * (x + t) :=
        le_trans (le_max_right A (max T₁ T₂)) (hn1.trans (by omega))
      have hnn : ∀ g, 0 ≤ intEval P (mult g * (n + 1 * (x + t))) + b := by
        intro g
        have hg : g = 0 ∨ g = 1 := by
          rcases Fin.exists_fin_two.mp ⟨g, rfl⟩ with h | h <;> simp [h]
        rcases hg with hg | hg
        · rw [hg, hmult0]
          exact (hthr₁ _).2 (le_trans (le_max_left _ _) hnT)
        · rw [hg, hmult1]
          exact (hthr₂ _).2 (le_trans (le_max_right _ _) hnT)
      have hup : ∀ (g : Fin 2) a, intEval P (mult g * (n + 1 * (x + t))) + b <
          (localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) ^
            localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a := by
        intro g a
        have hrange := cmp_affine_upper_range hs star hw hlam hlamEq hN1 hQa2 a
        have hval : ((intEval P (mult g * (n + 1 * (x + t))) + b : ℤ) : ℝ) < N ^ w := by
          have h := cmp_eval_map_natCast hPint (mult g * (n + 1 * (x + t)))
          rw [cmp_affine_eval P hdeg] at h
          have hnR : (n : ℝ) < 2 * (Y : ℝ) := by
            have := (hcanonRange n (Finset.mem_Ico.mpr ⟨le_trans (le_max_left A _) hn1,
              by omega⟩)).2
            exact this
          have hxtR : ((x + t : ℕ) : ℝ) ≤ 2 * (Y : ℝ) := by
            have hxt : x + t ≤ localOuterLength (N ^ lam⁻¹) +
                localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) := by omega
            have hxt' : ((x + t : ℕ) : ℝ) ≤ (localOuterLength (N ^ lam⁻¹) : ℝ) +
                (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ) := by
              exact_mod_cast hxt
            linarith
          have hpR : (((n + 1 * (x + t)) : ℕ) : ℝ) ≤ 4 * (Y : ℝ) := by
            have : (((n + 1 * (x + t)) : ℕ) : ℝ) = (n : ℝ) + ((x + t : ℕ) : ℝ) := by
              push_cast
              ring
            rw [this]
            linarith
          have hpt : (((mult g * (n + 1 * (x + t))) : ℕ) : ℝ) ≤ 16 * X := by
            have hcast : (((mult g * (n + 1 * (x + t))) : ℕ) : ℝ) =
                (mult g : ℝ) * (((n + 1 * (x + t)) : ℕ) : ℝ) := by push_cast; ring
            rw [hcast]
            calc (mult g : ℝ) * (((n + 1 * (x + t)) : ℕ) : ℝ) ≤ (2 * Mb) * (4 * (Y : ℝ)) :=
                  mul_le_mul (hmult_lt g) hpR (by positivity) (by positivity)
              _ = 8 * ((Mb : ℝ) * (Y : ℝ)) := by ring
              _ ≤ 16 * X := by linarith
          have hb' : (b : ℝ) ≤ X ^ B₀ := (le_abs_self _).trans hb
          have hβ : β₀ ≤ |β₀| := le_abs_self _
          have hlt := cmp_affine_input_lt hX1 (by positivity : 0 < 8 * alpha) hB₀.le hXK
          have h3 : alpha * (((mult g * (n + 1 * (x + t))) : ℕ) : ℝ) ≤ 2 * (8 * alpha) * X := by
            calc alpha * (((mult g * (n + 1 * (x + t))) : ℕ) : ℝ) ≤ alpha * (16 * X) :=
                  mul_le_mul_of_nonneg_left hpt halpha.le
              _ = 2 * (8 * alpha) * X := by ring
          have hval' : ((intEval P (mult g * (n + 1 * (x + t))) : ℤ) : ℝ) =
              alpha * (((mult g * (n + 1 * (x + t))) : ℕ) : ℝ) + β₀ := h.symm
          rw [Int.cast_add, hval']
          linarith
        have hcast : (((localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) ^
              localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) : ℝ) =
            (localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℝ) ^
              localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a := by
          rw [Int.cast_pow, Int.cast_natCast]
        have hfin : ((intEval P (mult g * (n + 1 * (x + t))) + b : ℤ) : ℝ) <
            (((localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) ^
              localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) a : ℤ) : ℝ) := by
          rw [hcast]
          exact hval.trans_le hrange
        exact_mod_cast hfin
      have hwin := cmp_scalar_window_eq q hq k 2 (Or.inr rfl) hPint hdeg halpha b Q wt hw0 hQa
        mult hmult 1 le_rfl n x t (twistAt n) (htwistDeg n)
        (by
          simp only [twistAt, eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X,
            Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
            hmult0, hmult1]
          push_cast
          ring_nf)
        hnn hup
      have hG' : G (n + 1 * (x + t)) = ∏ g : Fin 2,
          conjugatePow g.val (cmpScalarSeq q wt P b Q (mult g * (n + 1 * (x + t)))) := by
        simp only [Fin.prod_univ_two, conjugatePow, hmult0, hmult1, G,
          f]
      exact hG'.trans hwin.symm
    have hbound := cmp_affine_scalar_bound hs hpositions star hw hlam hlamEq hN1 grid hnotBad alpha
      halpha mult hmult 1 le_rfl hlead (fun _ => β₀ + (b : ℝ)) twistAt htwistDeg
      (fun _ _ => wt) (fun _ _ => hw0) hLocal G hG A' L' hYR hL' hwindow
    -- the radix bound `Q^{-cΓ} ≤ X^{-c₂Γ}`
    have hΓ0 : 0 ≤ carryDefect q wt := carryDefect_nonneg q wt
    have hQlbX : X ^ ρ ≤ (localRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ) := by
      rw [cmp_affine_radix_eq hs star hw hlam hlamEq hN0]
      exact hQ_lb
    have hQpow : Real.rpow (localRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ)
        (-cLoc * carryDefect q wt) ≤ X ^ (-c₂ * carryDefect q wt) := by
      calc Real.rpow (localRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ)
            (-cLoc * carryDefect q wt)
          ≤ (X ^ ρ) ^ (-cLoc * carryDefect q wt) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hQlbX
              (by nlinarith [hcLoc.le])
        _ = X ^ (-c₂ * carryDefect q wt) := by
            rw [← Real.rpow_mul hXpos.le]
            congr 1
            simp only [c₂]
            ring
    -- assembling
    change ‖∑ n ∈ inner.indices, f (m₁ * n) * conj (f (m₂ * n))‖ ≤ _
    rw [hsumEq, hupper]
    have hnorm : ‖∑ n ∈ Finset.range L', G (A' + n)‖ =
        (Y : ℝ) * ‖(((Y : ℝ) : ℂ))⁻¹ * ∑ n ∈ Finset.range L', G (A' + n)‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYR]
      field_simp
    rw [hnorm]
    calc (Y : ℝ) * ‖(((Y : ℝ) : ℂ))⁻¹ * ∑ n ∈ Finset.range L', G (A' + n)‖
        ≤ (Y : ℝ) * (4 * X ^ (-ρ) + CLoc * X ^ (-c₂ * carryDefect q wt)) := by
          apply mul_le_mul_of_nonneg_left _ hYR.le
          refine hbound.trans (add_le_add herror ?_)
          exact mul_le_mul_of_nonneg_left hQpow hCLoc.le
      _ = CLoc * Y * X ^ (-c₂ * carryDefect q wt) + 4 * Y * X ^ (-ρ) := by ring

end GelfondSarnak.AutomaticOrbits
