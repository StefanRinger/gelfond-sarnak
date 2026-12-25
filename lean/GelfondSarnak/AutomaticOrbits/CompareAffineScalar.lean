import GelfondSarnak.AutomaticOrbits.CompareAffineSetup
import GelfondSarnak.AutomaticOrbits.CompareClosing
import GelfondSarnak.Local.AffineSmallerEpsilon

/-!
# The scalar clause for affine inputs: local bound and window identity

Paper, §`b:comparison-reduction`: "Scalar characters use the exact signed factorization
`(b:def-window-product)`." A single active digit character `χ_w(P(n) + b)` is, at every translated
point with nonnegative input below the full window range, literally the signed window product
of `b:local-window` with weight `w` in the one label of each group. The local window theorem
(with digit weights) then bounds the translated means.

* `cmp_nat_translation_le`: the translation bound for sequences on `ℕ`;
* `cmp_sum_upper_part`: an interval sum of a sequence vanishing below `T₀` is the sum over the
  upper part `[max A T₀, A + L)`;
* `cmp_affine_scalar_bound`: from the paper's grid, a parameter off `rationalAffineBadParam` and
  the local estimate of the rescaled template, the normalized interval sum of any unit-bounded
  `G` that equals the twisted window product at all translated points is at most
  `2 L_d (Z + T)/Y + C Q^{-c Γ}`;
* `cmp_scalar_window_eq`: for the single-base data, the twisted window product of the affine
  datum is the product over the groups of the (conjugated) scalar sequence.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter PisotNumeration Automata

/-- The translation bound for a sequence on `ℕ`. -/
theorem cmp_nat_translation_le (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) (A L Z T : ℕ)
    (hZ : 1 ≤ Z) (hT : 1 ≤ T) {Y : ℝ} (hY : 0 < Y) (s : Fin Z → Fin T → ℕ) (H : ℕ)
    (hs : ∀ x t, s x t ≤ H) :
    ‖((Y : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.range L, G (A + n) -
      ∑ index : Fin L, ((Y⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (A + index.val + s x t)) /
          ((Z : ℂ) * (T : ℂ)))‖ ≤ 2 * (H : ℝ) / Y := by
  let G' : ℤ → ℂ := fun z => G z.toNat
  have hG' : ∀ z, ‖G' z‖ ≤ 1 := fun z => hG _
  have h := cmp_interval_translation_le G' hG' (A : ℤ) L Z T hZ hT hY s H hs
  have hsum : intervalSum (A : ℤ) L G' = ∑ n ∈ Finset.range L, G (A + n) := by
    unfold intervalSum
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [G']
    congr 1
  have hpoint : ∀ (index : Fin L) (x : Fin Z) (t : Fin T),
      G' ((A : ℤ) + (index.val : ℤ) + ((s x t : ℕ) : ℤ)) = G (A + index.val + s x t) := by
    intro index x t
    simp only [G']
    congr 1
  rw [hsum] at h
  simp only [hpoint] at h
  exact h

/-- The sum over `[A, A + L)` of a sequence vanishing below `T₀` is the sum over the upper part
`[max A T₀, A + L)`. -/
theorem cmp_sum_upper_part (G : ℕ → ℂ) (A L T₀ : ℕ) (hzero : ∀ n < T₀, G n = 0) :
    ∑ n ∈ Finset.range L, G (A + n) =
      ∑ n ∈ Finset.range (A + L - max A T₀), G (max A T₀ + n) := by
  have hIco : ∀ a c : ℕ, ∑ n ∈ Finset.range c, G (a + n) = ∑ n ∈ Finset.Ico a (a + c), G n := by
    intro a c
    rw [Finset.sum_Ico_eq_sum_range, show a + c - a = c by omega]
  rw [hIco, hIco]
  rcases le_or_gt (max A T₀) (A + L) with hle | hgt
  · rw [show max A T₀ + (A + L - max A T₀) = A + L by omega]
    rw [← Finset.sum_Ico_consecutive G (le_max_left A T₀) hle]
    have hlow : ∑ n ∈ Finset.Ico A (max A T₀), G n = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      have h := Finset.mem_Ico.mp hn
      apply hzero
      by_contra hcon
      push Not at hcon
      have : max A T₀ ≤ n := max_le h.1 hcon
      omega
    rw [hlow, zero_add]
  · rw [show A + L - max A T₀ = 0 by omega, add_zero, Finset.Ico_self, Finset.sum_empty]
    refine Finset.sum_eq_zero (fun n hn => ?_)
    have h := Finset.mem_Ico.mp hn
    apply hzero
    by_contra hcon
    push Not at hcon
    have : max A T₀ ≤ n := max_le h.1 hcon
    omega

section Bound

variable {shape : LocalShape} (hs : shape.degree = 1) (hpositions : ∀ a, shape.positionCount a = 1)
  (star : Fin shape.baseCount) {w : ℝ} (hw : 11 < w) {lam : ℝ} (hlam : 1 ≤ lam) {ε₀ : ℝ}
  (hlamEq : lam * ε₀ = cmpAffineEps)

include hs hpositions hlamEq in
/-- Paper: §`b:affine-models` with the local window theorem: the scalar local bound. For a
unit-bounded `G` that equals the twisted window product of the affine datum at every translated
point of every origin of `[A, A + L)`, the normalized interval sum is at most the translation
error plus the local estimate. -/
theorem cmp_affine_scalar_bound {N : ℝ} (hN1 : 1 ≤ N)
    (grid : LocalGrid (rationalAffineLocalFixed shape star w hw) ε₀ N)
    {As : ℤ} {Bs : ℕ} {mFixed : ℕ} {mConst : Fin shape.groups → ℕ} {v : ℕ}
    (hgood : ¬ rationalAffineBadParam star w hw grid As Bs mFixed mConst v)
    (alpha : ℝ) (halpha : 0 < alpha) (mult : Fin shape.groups → ℕ) (hmult : ∀ g, 1 ≤ mult g)
    (Ld : ℕ) (hLd : 1 ≤ Ld)
    (hlead : ∀ g, alpha * (mult g : ℝ) * (Ld : ℝ) = (As : ℝ) / (Bs : ℝ) *
      (if g = (rationalAffineLocalFixed shape star w hw).reference.1 then
        ((mFixed : ℝ) * (v : ℝ)) else (mConst g : ℝ)))
    (beta : Fin shape.baseCount → ℝ)
    (twistAt : ℕ → Polynomial ℝ) (htwistDeg : ∀ n, (twistAt n).natDegree ≤ shape.twistDegree)
    (weights : LocalWeights shape) (hw0 : ∀ a j, weights a j 0 = 0) {cLoc CLoc : ℝ}
    (hlocal : LocalEstimateAt (cmpAffineFixed shape star w hw lam hlam)
      (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) cLoc CLoc (N ^ lam⁻¹))
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) (A L : ℕ) {Y : ℝ} (hY : 0 < Y) (hL : (L : ℝ) ≤ 6 * Y)
    (hwindow : ∀ n x t : ℕ, A ≤ n → n < A + L →
      x < localOuterLength (N ^ lam⁻¹) →
      t < localInnerLength (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) →
      G (n + Ld * (x + t)) =
        e ((twistAt n).eval ((x : ℝ) + ((1 : ℕ) : ℝ) * (t : ℝ))) *
          localWindowProduct (cmpAffineFixed shape star w hw lam hlam)
            (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) weights
            (cmpAffineDatum shape hs alpha halpha mult hmult (n : ℝ) Ld hLd beta (twistAt n)
              (htwistDeg n)) x t) :
    ‖((Y : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.range L, G (A + n)‖ ≤
      2 * ((Ld * (localOuterLength (N ^ lam⁻¹) +
        localInnerLength (cmpAffineFixed shape star w hw lam hlam)
          (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹)) : ℕ) : ℝ) / Y +
      CLoc * Real.rpow (localRadix (cmpAffineFixed shape star w hw lam hlam)
          (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) : ℝ)
        (-cLoc * carryDefect (shape.base (cmpAffineFixed shape star w hw lam hlam).reference.2.1)
          (weights (cmpAffineFixed shape star w hw lam hlam).reference.2.1
            (cmpAffineFixed shape star w hw lam hlam).reference.2.2)) := by
  have hN0 : 0 < N := by linarith
  let fixed₁ := cmpAffineFixed shape star w hw lam hlam
  let grid₁ := cmpAffineGrid hs star hw hlam hlamEq hN0 grid
  let datum (i : Fin L) : LocalDatum shape :=
    cmpAffineDatum shape hs alpha halpha mult hmult ((A + i.val : ℕ) : ℝ) Ld hLd beta
      (twistAt (A + i.val)) (htwistDeg _)
  let data : LocalData shape L :=
    { mass := fun _ => Y⁻¹
      mass_nonneg := fun _ => inv_nonneg.mpr hY.le
      datum := datum }
  have hmass : ∑ i, data.mass i ≤ 6 := by
    simp only [data, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hY]
    exact hL
  have htests : LocalHypotheses grid₁ data :=
    cmp_affine_localHypotheses hs hpositions star hw hlam hlamEq hN0 hN1 grid hgood data hmass
      (fun _ => rfl) (fun _ => rfl)
      (fun i label z => by
        simp only [data, datum, cmpAffineDatum, eval_add, eval_mul, eval_C, eval_X]
        ring)
      (fun i g => hlead g)
  have hloc := hlocal grid₁ weights hw0 L data htests (fun _ => 1) (fun _ => by simp)
  let Z := localOuterLength (N ^ lam⁻¹)
  let T := localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)
  have hZ1 : 1 ≤ Z := by
    change 1 ≤ (Int.floor ((N ^ lam⁻¹) ^ 2)).toNat
    have hN'1 : 1 ≤ N ^ lam⁻¹ := Real.one_le_rpow hN1 (inv_nonneg.mpr (by linarith))
    have h1R : (1 : ℝ) ≤ (N ^ lam⁻¹) ^ 2 := by nlinarith
    have h1 : (1 : ℤ) ≤ Int.floor ((N ^ lam⁻¹) ^ 2) := Int.le_floor.mpr (by simpa using h1R)
    omega
  have hT1 : 1 ≤ T := by
    change 1 ≤ localRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) ^ 300
    apply Nat.one_le_pow
    have h2 := (shape.base_ge_two fixed₁.reference.2.1)
    unfold localRadix
    exact Nat.pow_pos (by omega)
  let shift : Fin Z → Fin T → ℕ := fun x t => Ld * (x.val + t.val)
  have htrans := cmp_nat_translation_le G hG A L Z T hZ1 hT1 hY shift (Ld * (Z + T))
    (fun x t => Nat.mul_le_mul_left Ld (Nat.add_le_add x.isLt.le t.isLt.le))
  have hmean : ∀ i : Fin L,
      localInnerMean fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) weights (data.datum i) =
        (∑ x : Fin Z, ∑ t : Fin T, G (A + i.val + shift x t)) / ((Z : ℂ) * (T : ℂ)) := by
    intro i
    unfold localInnerMean
    congr 1
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun t _ => ?_))
    exact (hwindow (A + i.val) x.val t.val (Nat.le_add_right _ _) (by omega) x.isLt t.isLt).symm
  have hquant : localContractionQuantity fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) weights data
      (fun _ => 1) = ∑ i : Fin L, Y⁻¹ *
        ‖(∑ x : Fin Z, ∑ t : Fin T, G (A + i.val + shift x t)) / ((Z : ℂ) * (T : ℂ))‖ := by
    unfold localContractionQuantity
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [one_mul, hmean i]
  rw [hquant] at hloc
  have hsplit : ‖∑ index : Fin L, ((Y⁻¹ : ℝ) : ℂ) *
      ((∑ x : Fin Z, ∑ t : Fin T, G (A + index.val + shift x t)) / ((Z : ℂ) * (T : ℂ)))‖ ≤
      ∑ i : Fin L, Y⁻¹ *
        ‖(∑ x : Fin Z, ∑ t : Fin T, G (A + i.val + shift x t)) / ((Z : ℂ) * (T : ℂ))‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hY.le)]
  calc ‖((Y : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.range L, G (A + n)‖
      ≤ ‖((Y : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.range L, G (A + n) -
          ∑ index : Fin L, ((Y⁻¹ : ℝ) : ℂ) *
            ((∑ x : Fin Z, ∑ t : Fin T, G (A + index.val + shift x t)) /
              ((Z : ℂ) * (T : ℂ)))‖ +
        ‖∑ index : Fin L, ((Y⁻¹ : ℝ) : ℂ) *
            ((∑ x : Fin Z, ∑ t : Fin T, G (A + index.val + shift x t)) /
              ((Z : ℂ) * (T : ℂ)))‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add htrans (hsplit.trans hloc)

end Bound

/-- Paper: `b:def-window-product` for one base. For the single-base data, at a point whose
inputs `P(m_g p) + b` are nonnegative and below the full window range, the twisted window product
of the affine datum with weight `w` is the product over the groups of the scalar sequence, the
second group conjugated. -/
theorem cmp_scalar_window_eq (q : ℕ) (hq : 2 ≤ q) (k groups : ℕ) (hgroups : groups = 1 ∨ groups = 2)
    {P : Polynomial ℚ} (hP : IntegerValued P) (hdeg : P.natDegree = 1)
    (hlc : (0 : ℝ) < (P.leadingCoeff : ℝ)) (b : ℤ) (Q : Polynomial ℝ) (wt : ℕ → ℝ)
    (hw0 : wt 0 = 0)
    {fixed : LocalFixed (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups)}
    {eps N : ℝ} (hQa : ∀ a, 2 ≤ localBaseRadix fixed eps N a)
    (mult : Fin groups → ℕ) (hmult : ∀ g, 1 ≤ mult g) (Ld : ℕ) (hLd : 1 ≤ Ld) (n x t : ℕ)
    (twist : Polynomial ℝ)
    (htwist : twist.natDegree ≤
      (globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups).twistDegree)
    (htwistEval : twist.eval ((x : ℝ) + ((1 : ℕ) : ℝ) * (t : ℝ)) =
      ∑ g : Fin groups, (-1 : ℝ) ^ g.val *
        Q.eval (((mult g * (n + Ld * (x + t)) : ℕ) : ℝ)))
    (hnn : ∀ g, 0 ≤ intEval P (mult g * (n + Ld * (x + t))) + b)
    (hup : ∀ (g : Fin groups) a, intEval P (mult g * (n + Ld * (x + t))) + b <
      (localBaseRadix fixed eps N a : ℤ) ^ localUpperHeight fixed eps N a) :
    e (twist.eval ((x : ℝ) + ((1 : ℕ) : ℝ) * (t : ℝ))) *
        localWindowProduct fixed eps N (fun _ _ => wt)
          (cmpAffineDatum _ rfl (P.leadingCoeff : ℝ) hlc mult hmult (n : ℝ) Ld hLd
            (fun _ => (P.coeff 0 : ℝ) + (b : ℝ)) twist htwist) x t =
      ∏ g : Fin groups, conjugatePow g.val
        (cmpScalarSeq q wt P b Q (mult g * (n + Ld * (x + t)))) := by
  let shape := globalLocalShape (cmpScalarData q hq k) 1 groups le_rfl hgroups
  let datum := cmpAffineDatum shape rfl (P.leadingCoeff : ℝ) hlc mult hmult (n : ℝ) Ld hLd
    (fun _ => (P.coeff 0 : ℝ) + (b : ℝ)) twist htwist
  have heval : ∀ label : LocalLabel shape,
      (datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)) =
        ((intEval P (mult label.1 * (n + Ld * (x + t))) + b : ℤ) : ℝ) := by
    intro label
    change (datum.polynomial label).eval ((x : ℝ) + ((1 : ℕ) : ℝ) * (t : ℝ)) = _
    rw [cmpAffineDatum_eval]
    have h := cmp_eval_map_natCast hP (mult label.1 * (n + Ld * (x + t)))
    rw [cmp_affine_eval P hdeg] at h
    push_cast at h ⊢
    linear_combination h
  have hwin := localWindowProduct_eq_floorCharacters fixed eps N (fun _ _ => wt) datum x t hQa
    (fun _ _ => hw0)
    (fun label => by rw [heval, Int.floor_intCast]; exact hnn label.1)
    (fun label => by rw [heval, Int.floor_intCast]; exact hup label.1 label.2.1)
  change e (twist.eval ((x : ℝ) + ((1 : ℕ) : ℝ) * (t : ℝ))) *
    localWindowProduct fixed eps N (fun _ _ => wt) datum x t = _
  rw [hwin]
  simp_rw [heval, Int.floor_intCast]
  rw [htwistEval, e_sum, Fintype.prod_prod_type]
  let y0 : (Σ a : Fin shape.baseCount, Fin (shape.positionCount a)) :=
    ⟨⟨0, by change 0 < 1; omega⟩, ⟨0, by change 0 < 1; omega⟩⟩
  have hunique : ∀ y : (Σ a : Fin shape.baseCount, Fin (shape.positionCount a)), y = y0 := by
    rintro ⟨a, j⟩
    have ha : a = y0.1 := Fin.ext (by have := a.isLt; change a.val < 1 at this; change a.val = 0; omega)
    subst ha
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    have := j.isLt
    change j.val < 1 at this
    change j.val = 0
    omega
  have hrhs : ∀ g : Fin groups,
      conjugatePow g.val (cmpScalarSeq q wt P b Q (mult g * (n + Ld * (x + t)))) =
        e ((-1 : ℝ) ^ g.val * Q.eval (((mult g * (n + Ld * (x + t)) : ℕ) : ℝ))) *
          ∏ y : (Σ a : Fin shape.baseCount, Fin (shape.positionCount a)),
            conjugatePow g.val (digitCharacter (shape.base y.1) wt
              (intEval P (mult g * (n + Ld * (x + t))) + b).toNat) := by
    intro g
    rw [Fintype.prod_eq_single y0 (fun y hy => absurd (hunique y) hy)]
    have hval : 0 ≤ intEval P (mult g * (n + Ld * (x + t))) + b := hnn g
    have hchar : digitCharacter (shape.base y0.1) wt
        (intEval P (mult g * (n + Ld * (x + t))) + b).toNat =
        digitCharZ q wt (intEval P (mult g * (n + Ld * (x + t))) + b) := by
      rw [digitCharZ, ite_eq_left hval]
      rfl
    rw [hchar]
    unfold cmpScalarSeq
    have hg : g.val = 0 ∨ g.val = 1 := by have := g.isLt; rcases hgroups with h | h <;> omega
    rcases hg with hg | hg
    · rw [hg]
      simp only [pow_zero, one_mul, conjugatePow]
      rw [mul_comm]
    · rw [hg]
      simp only [pow_one, neg_one_mul, conjugatePow, e_neg, map_mul]
      rw [mul_comm]
  rw [Finset.prod_congr rfl (fun g _ => hrhs g), Finset.prod_mul_distrib]
  rfl

end GelfondSarnak.AutomaticOrbits
