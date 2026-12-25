module

public import GelfondSarnak.Transfer.TranslationBudget
public import GelfondSarnak.Transfer.RowDraw

@[expose] public section

/-! The actual common weighted translation, retaining every original sample and exceptional point.
-/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters Classical

/-- Paper: b:sp-small, b:sp-move, b:sp-trans.
The true product of row tents gives the weighted translation formula with
error at most `N^(-1)`. Its only analytic inputs are the original row tests
outside the original exceptional set and coordinate movement on the union
of the two genuine supports. All numerical budgets and mean estimates are
proved. The uniform variable, independent auxiliary law, original dyadic
normalization and the unchanged original exceptional count are explicit. -/
theorem eventually_common_weight_translation {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν]
    {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) (hcard : Fintype.card ι ≤ B)
    {tau zeta badConstant moveConstant : ℝ}
    (htau : 0 < tau) (htau_small : tau ≤ 1 / (100 * r)) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF r B))
    (hbad : 0 ≤ badConstant) (hmoveConstant : 0 ≤ moveConstant) :
    ∀ᶠ Y : ℝ in atTop, ∀ (U : ℕ) [NeZero U], U = ⌊Y ^ (2 * tau)⌋₊ →
      ∀ auxiliary : FiniteLaw ν,
      ∀ data : RowCoordinates ι κ, (∀ i, data.order i ≤ r) →
        (∀ i, (data.multiplier i : ℝ) ≤ (Y ^ zeta) ^ (((weightC r : ℝ) + 3) * r)) →
      ∀ radius : ι → ℝ, (∀ i, (Y ^ zeta) ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i) →
        (∀ i, radius i ≤ 1 / 4) →
      ∀ value : ℤ → κ → ℝ, ∀ target : ℤ → ι → ℝ,
      ∀ (A : ℤ) (L : ℕ), (L : ℝ) ≤ 2 * Y → ∀ bad : Finset ℕ,
        ((Finset.range L ∩ bad).card : ℝ) ≤ badConstant * Y * (Y ^ zeta) ^ (-(10 * (weightG r B : ℝ))) →
        (∀ n ∈ Finset.range L, n ∉ bad →
          RowNonresonance (value (A + n)) ((Y ^ zeta) ^ (weightF r B : ℝ)) (Y ^ (-tau))) →
      ∀ shift : Fin U × ν → ℤ,
        (∀ sample, ((shift sample).natAbs : ℝ) ≤ Y ^ (3 * tau)) →
        (∀ n ∈ Finset.range L, ∀ sample,
          data.drawWeight radius value target (A + n) sample ≠ 0 ∨
            data.drawWeight radius value target (A + n + shift sample) sample ≠ 0 →
          ∀ i, ‖data.coordinate (value (A + n + shift sample)) (target (A + n + shift sample))
              (1 + sample.1.val) i -
            data.coordinate (value (A + n)) (target (A + n)) (1 + sample.1.val) i‖ ≤
              (moveConstant * (Y ^ zeta) ^ (-(3 : ℝ))) * radius i) →
      ∀ G : ℤ → ℂ, (∀ n, ‖G n‖ ≤ 1) →
        ‖(Y : ℂ)⁻¹ * intervalSum A L G - (Y : ℂ)⁻¹ *
          intervalSum A L (fun n => ((FiniteLaw.uniform (Fin U)).prod auxiliary).complex
            (fun sample => (data.drawWeight radius value target n sample : ℂ) * G (n + shift sample)))‖ ≤
          (Y ^ zeta) ^ (-(1 : ℝ)) := by
  let effectiveMove : ℝ := (B : ℝ) * (6 : ℝ) ^ B * moveConstant
  have heffective : 0 ≤ effectiveMove := by dsimp [effectiveMove]; positivity
  have heps : ∀ᶠ Y : ℝ in atTop, moveConstant * (Y ^ zeta) ^ (-(3 : ℝ)) ≤ 1 / 3 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_const_mul_rpow_le (3 * moveConstant) (by linarith : zeta * (-(3 : ℝ)) < 0)]
      with Y hY h
    rw [Real.rpow_zero] at h
    rw [← Real.rpow_mul (zero_le_one.trans hY)]
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_paper_weight_means (κ := κ) hr hB hcard htau hzeta hsmall,
    eventually_commonTranslationError hr hB htau_small hzeta hsmall badConstant effectiveMove,
    heps]
    with Y hY hmeans htotal heps U instU hU auxiliary data horder hmultiplier radius hradius hrquarter
      value target A L hL bad hbadCount tests shift hshift hmovement G hG
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hNpos : 0 < Y ^ zeta := Real.rpow_pos_of_pos hYpos _
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have hrpositive (i : ι) : 0 < radius i := (Real.rpow_pos_of_pos hNpos _).trans_le (hradius i)
  have hdoubleLower (i : ι) : (Y ^ zeta) ^ (-(weightH r * r : ℕ) : ℝ) ≤ 2 * radius i := by
    have := hradius i
    have := hrpositive i
    linarith
  let p := (FiniteLaw.uniform (Fin U)).prod auxiliary
  let W : ℤ → Fin U × ν → ℝ := data.drawWeight radius value target
  let W₂ : ℤ → Fin U × ν → ℝ := data.drawWeight (fun i => 2 * radius i) value target
  have hW (n : ℤ) (sample : Fin U × ν) : 0 ≤ W n sample :=
    (data.drawWeight_bounds hr hB hcard hN radius hradius value target n sample).1
  have hWbound (n : ℤ) (sample : Fin U × ν) : W n sample ≤ (Y ^ zeta) ^ (weightG r B : ℝ) :=
    (data.drawWeight_bounds hr hB hcard hN radius hradius value target n sample).2
  have hW₂bound (n : ℤ) (sample : Fin U × ν) : W₂ n sample ≤ (Y ^ zeta) ^ (weightG r B : ℝ) :=
    (data.drawWeight_bounds hr hB hcard hN (fun i => 2 * radius i) hdoubleLower value target n sample).2
  have hmovement' : ∀ n ∈ Finset.range L, ∀ sample,
      |W (A + n + shift sample) sample - W (A + n) sample| ≤
        (effectiveMove * (Y ^ zeta) ^ (-(3 : ℝ))) * W₂ (A + n) sample := by
    intro n hn sample
    have hh := data.drawWeight_move hcard radius hrpositive value target
      (A + n) (A + n + shift sample) sample (mul_nonneg hmoveConstant (by positivity)) heps
      (hmovement n hn sample)
    simpa only [W, W₂, effectiveMove, mul_assoc] using hh
  have hmean : ∀ n ∈ Finset.range L, n ∉ bad →
      |p.real (W (A + n)) - 1| ≤ 2 * (Y ^ zeta) ^ (-(10 * (weightG r B : ℝ))) := by
    intro n hn hnb
    rw [show p.real (W (A + n)) = ((FiniteLaw.uniform (Fin U)).prod auxiliary).real
      (data.drawWeight radius value target (A + n)) by rfl,
      data.drawWeight_mean_error radius value target auxiliary (A + n)]
    have hh := (hmeans data horder hmultiplier radius hradius hrquarter (value (A + n))
      (tests n hn hnb) (target (A + n)) 1).1
    simpa only [← hU] using hh
  have hmean₂ : ∀ n ∈ Finset.range L, n ∉ bad →
      p.real (W₂ (A + n)) ≤ 1 + 2 * (Y ^ zeta) ^ (-(10 * (weightG r B : ℝ))) := by
    intro n hn hnb
    have hh := (hmeans data horder hmultiplier radius hradius hrquarter (value (A + n))
      (tests n hn hnb) (target (A + n)) 1).2
    rw [← hU] at hh
    rw [← data.drawWeight_mean_error (fun i => 2 * radius i) value target auxiliary (A + n)] at hh
    have hh' : |p.real (W₂ (A + n)) - 1| ≤ 2 * (Y ^ zeta) ^ (-(10 * (weightG r B : ℝ))) := by
      simpa only [p, W₂, ← hU] using hh
    have := (le_abs_self (p.real (W₂ (A + n)) - 1)).trans hh'
    linarith
  have hraw := weighted_translation_with_exceptions_local p A L W W₂ G shift bad
    (Real.rpow_nonneg hNpos.le _) (mul_nonneg heffective (by positivity)) (by positivity)
    hW hWbound hW₂bound hG hshift hmovement' hmean hmean₂
  have hraw' : ‖intervalSum A L G -
      intervalSum A L (fun n => p.complex (fun sample => (W n sample : ℂ) * G (n + shift sample)))‖ ≤
      commonTranslationError Y (Y ^ zeta) (weightG r B) tau badConstant effectiveMove := by
    apply hraw.trans
    unfold commonTranslationError
    gcongr
  exact (normalized_weighted_translation p A L W G shift hYpos hraw').trans htotal

end
end GelfondSarnak.Transfer
