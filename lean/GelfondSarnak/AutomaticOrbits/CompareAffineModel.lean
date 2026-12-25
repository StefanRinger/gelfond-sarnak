import GelfondSarnak.AutomaticOrbits.CompareAffineGrid

/-!
# The affine local models

Paper, §`b:comparison-reduction`: "For `s = 1` use the unweighted translation
`n ↦ n + L(x + dt)` of §`b:affine-models`, with each origin of mass `1/Y` and normalized error
`O(L(Z + dT)/Y)`." Here `d = 1`.

* `cmp_interval_translation_le`: the elementary translation bound for every unit-bounded `G`;
* `cmp_affine_lengths_le`: `Z, T ≤ N²` for the rescaled lengths;
* `cmp_affine_upper_range`: the full window range `Q_a^{m'_a}` is at least `N^{L_*}`;
* `cmp_affine_model`: from the paper's grid at `(ε₀, N)` and a parameter off
  `rationalAffineBadParam`, a `CmpModel` for the rescaled template at scale `N^{1/λ}` with inputs
  `α m_g n + β_a`, any twist family and source `Y⁻¹ Σ_{n ∈ [A, A+L)} G(n)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter

/-- The unweighted translation: shifting every origin of an interval by at most `H` changes the
normalized interval sum by at most `2H/Y`, uniformly in unit-bounded `G`. -/
theorem cmp_interval_translation_le (G : ℤ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) (A : ℤ)
    (L Z T : ℕ) (hZ : 1 ≤ Z) (hT : 1 ≤ T) {Y : ℝ} (hY : 0 < Y)
    (s : Fin Z → Fin T → ℕ) (H : ℕ) (hs : ∀ x t, s x t ≤ H) :
    ‖((Y : ℝ) : ℂ)⁻¹ * intervalSum A L G -
      ∑ index : Fin L, ((Y⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (A + (index.val : ℤ) + ((s x t : ℕ) : ℤ))) /
          ((Z : ℂ) * (T : ℂ)))‖ ≤ 2 * (H : ℝ) / Y := by
  have hZT : ((Z : ℂ) * (T : ℂ)) ≠ 0 := by
    have hZ' : (Z : ℂ) ≠ 0 := by exact_mod_cast (show Z ≠ 0 by omega)
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
    exact mul_ne_zero hZ' hT'
  have hshift (x : Fin Z) (t : Fin T) :
      ∑ index : Fin L, G (A + (index.val : ℤ) + ((s x t : ℕ) : ℤ)) =
        intervalSum (A + ((s x t : ℕ) : ℤ)) L G := by
    rw [intervalSum, ← Fin.sum_univ_eq_sum_range (fun n => G (A + ((s x t : ℕ) : ℤ) + (n : ℤ)))]
    exact Finset.sum_congr rfl (fun index _ => by congr 1; ring)
  have hrewrite : ∑ index : Fin L, ((Y⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (A + (index.val : ℤ) + ((s x t : ℕ) : ℤ))) /
          ((Z : ℂ) * (T : ℂ))) =
      ((Y : ℝ) : ℂ)⁻¹ * ((∑ x : Fin Z, ∑ t : Fin T, intervalSum (A + ((s x t : ℕ) : ℤ)) L G) /
        ((Z : ℂ) * (T : ℂ))) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    push_cast
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun t _ => hshift x t)
  have hconst : intervalSum A L G =
      (∑ _x : Fin Z, ∑ _t : Fin T, intervalSum A L G) / ((Z : ℂ) * (T : ℂ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [eq_div_iff hZT]
    ring
  rw [hrewrite, hconst, ← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [norm_mul, norm_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  have hnorm : ‖(Z : ℂ) * (T : ℂ)‖ = (Z : ℝ) * (T : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [hnorm]
  have hZTpos : (0 : ℝ) < (Z : ℝ) * (T : ℝ) := by
    have : (0 : ℝ) < Z := by exact_mod_cast hZ
    have : (0 : ℝ) < T := by exact_mod_cast hT
    positivity
  have hsum : ‖∑ x : Fin Z, ∑ t : Fin T,
      (intervalSum A L G - intervalSum (A + ((s x t : ℕ) : ℤ)) L G)‖ ≤
        (Z : ℝ) * (T : ℝ) * (2 * (H : ℝ)) := by
    calc _ ≤ ∑ x : Fin Z, ∑ t : Fin T,
          ‖intervalSum A L G - intervalSum (A + ((s x t : ℕ) : ℤ)) L G‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
      _ ≤ ∑ _x : Fin Z, ∑ _t : Fin T, 2 * (H : ℝ) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun t _ => ?_
          rw [norm_sub_rev]
          refine (norm_intervalSum_shift_nat_le A L (s x t) G hG).trans ?_
          have : ((s x t : ℕ) : ℝ) ≤ H := by exact_mod_cast hs x t
          linarith
      _ = (Z : ℝ) * (T : ℝ) * (2 * (H : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc Y⁻¹ * (‖∑ x : Fin Z, ∑ t : Fin T,
        (intervalSum A L G - intervalSum (A + ((s x t : ℕ) : ℤ)) L G)‖ /
          ((Z : ℝ) * (T : ℝ)))
      ≤ Y⁻¹ * ((Z : ℝ) * (T : ℝ) * (2 * (H : ℝ)) / ((Z : ℝ) * (T : ℝ))) := by
        gcongr
    _ = 2 * (H : ℝ) / Y := by
        field_simp

section Model

variable {shape : LocalShape} (hs : shape.degree = 1) (hpositions : ∀ a, shape.positionCount a = 1)
  (star : Fin shape.baseCount) {w : ℝ} (hw : 11 < w) {lam : ℝ} (hlam : 1 ≤ lam) {ε₀ : ℝ}
  (hlamEq : lam * ε₀ = cmpAffineEps)

include hs hlamEq in
/-- Both lengths of the rescaled template at `N^{1/λ}` are at most `N²`, when `Q ≤ N^{ε₀}` and
`ε₀ ≤ 1/150`. -/
theorem cmp_affine_lengths_le {N : ℝ} (hN1 : 1 ≤ N) (hε₀ : ε₀ ≤ 1 / 150)
    (hQub : (localRadix (rationalAffineLocalFixed shape star w hw) ε₀ N : ℝ) ≤ N ^ ε₀) :
    (localOuterLength (N ^ lam⁻¹) : ℝ) ≤ N ^ 2 ∧
      (localInnerLength (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) : ℝ) ≤ N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hlaminv : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have hlaminv0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr (by linarith)
  have hN' : N ^ lam⁻¹ ≤ N := by
    calc N ^ lam⁻¹ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hlaminv
      _ = N := Real.rpow_one N
  have hN'1 : 1 ≤ N ^ lam⁻¹ := Real.one_le_rpow hN1 hlaminv0
  have hε₀pos : 0 < ε₀ := by
    have h1 : 0 < lam * ε₀ := by rw [hlamEq]; exact cmpAffineEps_pos
    exact pos_of_mul_pos_right h1 (by linarith)
  constructor
  · unfold localOuterLength
    have h0 : 0 ≤ Int.floor ((N ^ lam⁻¹) ^ 2) := Int.floor_nonneg.mpr (by positivity)
    have h1 : ((Int.floor ((N ^ lam⁻¹) ^ 2)).toNat : ℝ) = (Int.floor ((N ^ lam⁻¹) ^ 2) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [h1]
    calc (Int.floor ((N ^ lam⁻¹) ^ 2) : ℝ) ≤ (N ^ lam⁻¹) ^ 2 := Int.floor_le _
      _ ≤ N ^ 2 := by gcongr
  · rw [cmp_affine_innerLength_eq hs star hw hlam hlamEq hN0]
    unfold localInnerLength
    rw [Nat.cast_pow]
    calc (localRadix (rationalAffineLocalFixed shape star w hw) ε₀ N : ℝ) ^ 300
        ≤ (N ^ ε₀) ^ 300 := pow_le_pow_left₀ (by positivity) hQub 300
      _ = N ^ (300 * ε₀) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
          congr 1
          push_cast
          ring
      _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N ^ 2 := by norm_cast

include hs hlamEq in
/-- The full window range of the rescaled template contains `[0, N^{L_*})`. -/
theorem cmp_affine_upper_range {N : ℝ} (hN1 : 1 ≤ N)
    (hQa2 : ∀ a, 2 ≤ localBaseRadix (rationalAffineLocalFixed shape star w hw) ε₀ N a)
    (a : Fin shape.baseCount) :
    N ^ w ≤ (localBaseRadix (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) a : ℝ) ^
      localUpperHeight (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) a := by
  have hN0 : 0 < N := by linarith
  rw [cmp_affine_baseRadix_eq hs star hw hlam hlamEq hN0 a,
    cmp_affine_upperHeight_eq hs star hw hlam hlamEq hN0 a]
  set Qa := localBaseRadix (rationalAffineLocalFixed shape star w hw) ε₀ N a
  have hQaPos : (0 : ℝ) < Qa := by have := hQa2 a; positivity
  have hlogQa : 0 < Real.log (Qa : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) (hQa2 a))
  have hceil_le : w * (Real.log N / Real.log (Qa : ℝ)) ≤
      (localUpperHeight (rationalAffineLocalFixed shape star w hw) ε₀ N a : ℝ) := by
    unfold localUpperHeight
    let x : ℝ := w * (Real.log N / Real.log (Qa : ℝ))
    have h0 : 0 ≤ Int.ceil x := Int.ceil_nonneg (mul_nonneg (by linarith)
      (div_nonneg (Real.log_nonneg hN1) hlogQa.le))
    have hc : ((Int.ceil x).toNat : ℝ) = (Int.ceil x : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    change x ≤ ((Int.ceil x).toNat : ℝ)
    rw [hc]
    exact Int.le_ceil x
  rw [Real.rpow_def_of_pos hN0, ← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hceil_le hlogQa.le
  have heq : Real.log (Qa : ℝ) * (w * (Real.log N / Real.log (Qa : ℝ))) = Real.log N * w := by
    field_simp
  linarith

include hs hpositions hlamEq in
/-- Paper: §`b:affine-models`. The affine local model. The paper's grid at `(ε₀, N)` and a
parameter `v` off `rationalAffineBadParam` give, for every interval `[A, A + L)` of length at
most `6Y`, a `CmpModel` of the rescaled template at scale `N^{1/λ}`: origins `n ∈ [A, A + L)`
of mass `1/Y`, translation `n ↦ n + L_d (x + t)`, models `α m_g (n + L_d z) + β_a`, and the
twist family `twistAt n`. The error is `2 L_d (Z + T)/Y`. -/
theorem cmp_affine_model {N : ℝ} (hN1 : 1 ≤ N) (hN'2 : 2 ≤ N ^ lam⁻¹)
    (grid : LocalGrid (rationalAffineLocalFixed shape star w hw) ε₀ N)
    {As : ℤ} {Bs : ℕ} {mFixed : ℕ} {mConst : Fin shape.groups → ℕ} {v : ℕ}
    (hgood : ¬ rationalAffineBadParam star w hw grid As Bs mFixed mConst v)
    (alpha : ℝ) (halpha : 0 < alpha) (mult : Fin shape.groups → ℕ) (hmult : ∀ g, 1 ≤ mult g)
    (Ld : ℕ) (hLd : 1 ≤ Ld)
    (hlead : ∀ g, alpha * (mult g : ℝ) * (Ld : ℝ) = (As : ℝ) / (Bs : ℝ) *
      (if g = (rationalAffineLocalFixed shape star w hw).reference.1 then
        ((mFixed : ℝ) * (v : ℝ)) else (mConst g : ℝ)))
    (beta : Fin shape.baseCount → ℝ) (input : LocalLabel shape → ℤ → ℝ)
    (hinput : ∀ label n, input label n = alpha * (mult label.1 : ℝ) * (n : ℝ) + beta label.2.1)
    (twistAt : ℤ → Polynomial ℝ) (htwistDeg : ∀ n, (twistAt n).natDegree ≤ shape.twistDegree)
    (phase : ℤ → ℝ)
    (htwistEval : ∀ (n : ℤ) (x t : ℕ),
      (twistAt n).eval ((x : ℝ) + (t : ℝ)) = phase (n + ((Ld * (x + t) : ℕ) : ℤ)))
    {X scalePower : ℝ} (hscale : X ^ scalePower ≤ N ^ lam⁻¹)
    (A : ℤ) (L : ℕ) {Y : ℝ} (hY : 0 < Y) (hL : (L : ℝ) ≤ 6 * Y) {error : ℝ}
    (herror : 2 * ((Ld * (localOuterLength (N ^ lam⁻¹) +
      localInnerLength (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹)) : ℕ) : ℝ) / Y ≤
      error) :
    ∃ model : CmpModel ⟨shape, cmpAffineFixed shape star w hw lam hlam⟩ X scalePower input phase
        (fun G => ((Y : ℝ) : ℂ)⁻¹ * intervalSum A L G) error,
      model.configuration.scale = N ^ lam⁻¹ := by
  have hN0 : 0 < N := by linarith
  let fixed₁ := cmpAffineFixed shape star w hw lam hlam
  let grid₁ := cmpAffineGrid hs star hw hlam hlamEq hN0 grid
  let datum (i : Fin L) : LocalDatum shape :=
    cmpAffineDatum shape hs alpha halpha mult hmult ((A : ℝ) + (i.val : ℝ)) Ld hLd beta
      (twistAt (A + (i.val : ℤ))) (htwistDeg _)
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
  let configuration : CmpConfiguration ⟨shape, fixed₁⟩ X scalePower :=
    ⟨N ^ lam⁻¹, hN'2, hscale, grid₁, L, data, htests⟩
  let Z := localOuterLength (N ^ lam⁻¹)
  let T := localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)
  have hZ1 : 1 ≤ Z := by
    change 1 ≤ (Int.floor ((N ^ lam⁻¹) ^ 2)).toNat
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
  refine ⟨⟨configuration, fun index x t => A + (index.val : ℤ) + ((shift x t : ℕ) : ℤ),
    ?_, ?_, ?_⟩, rfl⟩
  · intro index x t label
    change ((datum index).polynomial label).eval ((x.val : ℝ) + ((1 : ℕ) : ℝ) * (t.val : ℝ)) = _
    rw [cmpAffineDatum_eval, hinput]
    simp only [shift]
    push_cast
    ring
  · intro index x t
    change (twistAt (A + (index.val : ℤ))).eval ((x.val : ℝ) + ((1 : ℕ) : ℝ) * (t.val : ℝ)) = _
    rw [Nat.cast_one, one_mul, htwistEval]
  · intro G hG
    have h := cmp_interval_translation_le G hG A L Z T hZ1 hT1 hY shift (Ld * (Z + T))
      (fun x t => Nat.mul_le_mul_left Ld (Nat.add_le_add x.isLt.le t.isLt.le))
    exact h.trans herror

end Model

end GelfondSarnak.AutomaticOrbits
