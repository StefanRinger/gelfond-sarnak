module

public import GelfondSarnak.Transfer.PolynomialRows.SelectedConstraintMeans
public import GelfondSarnak.Transfer.CommonWeightTranslation

@[expose] public section

/-! # The polynomial translation with its original three uniform variables -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GelfondSarnak.Transfer.PolynomialRows

open Classical Filter Parameters Polynomial
open scoped BigOperators

/-- The actual shift at the unchanged samples `u=1,...,U`, `x=0,...,X-1`, and `t=0,...,T-1`. -/
def originalPolynomialShift (degree denominator D : ℕ) {U X T : ℕ}
    (point : Fin U × (Fin X × Fin T)) : ℤ :=
  (point.2.1.val : ℤ) +
    ((constraintDenominator degree denominator * D * (1 + point.1.val) : ℕ) : ℤ) * point.2.2.val

/-- Paper: b:sp-trans. Passing from original centers to their interval indices does not enlarge the
original exceptional set. -/
theorem original_bad_interval_card (A : ℤ) (L : ℕ) (exceptional : Finset ℤ) :
    ((Finset.range L).filter (fun n : ℕ => A + (n : ℤ) ∈ exceptional)).card ≤ exceptional.card := by
  apply Finset.card_le_card_of_injOn (f := fun n : ℕ => A + (n : ℤ))
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro n hn m hm he
    exact_mod_cast add_left_cancel he

/-- Paper: b:sp-trans. The complete numerical polynomial translation uses the actual selected
original rows and the unchanged uniform `U × X × T` law. Its only exceptional-count input is the
exact output of original row selection; movement, both weight means, shift sizes and all endpoint
budgets are proved. -/
theorem eventually_actual_polynomial_translation {Position Group : Type*}
    [Fintype Position] [Fintype Group] (degree B : ℕ)
    (hdegree : 2 ≤ degree) (hB : degree + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel Position Group degree, originalOrder degree a ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (htauSmall : tau ≤ 1 / (100 * degree))
    (hzeta : 0 < zeta) (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (polynomial : Position → ℝ[X]) (constant : Group → ℝ),
      (∀ i, (polynomial i).natDegree ≤ degree) →
      ∀ (active : Finset (OriginalLabel Position Group degree))
        (representation : RowRepresentation (originalRows degree polynomial constant) (originalOrder degree) active),
      RepresentationControl representation degree Y ((Y ^ zeta) ^ (rowOmega degree ^ 4))
        (Y ^ (-40 * degree * tau)) →
      ∀ (D M R : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hR : 1 ≤ R) (hMD : M ∣ D ^ 2),
      M = D * R → (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) → (R : ℝ) ≤ Y ^ zeta →
      ∀ (U X T : ℕ) [NeZero U] [NeZero X] [NeZero T], U = ⌊Y ^ (2 * tau)⌋₊ →
      (X : ℝ) ≤ (Y ^ zeta) ^ 2 → (T : ℝ) ≤ (Y ^ zeta) ^ 2 →
      ∀ (sample : Finset ℤ) (A : ℤ) (L : ℕ),
      (∀ n ∈ Finset.range L, A + (n : ℤ) ∈ sample) →
      (∀ n ∈ Finset.range L, Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) →
      (L : ℝ) ≤ 2 * Y →
      let exceptional := originalBadSet (originalRows degree polynomial constant) active sample
        ⌊(Y ^ zeta) ^ (weightF degree B : ℝ)⌋₊ (Y ^ (-tau))
      (exceptional.card : ℝ) ≤ (3 : ℝ) ^ B * Y * (Y ^ zeta) ^ (-(10 * (weightG degree B : ℝ))) →
      ∀ G : ℤ → ℂ, (∀ n, ‖G n‖ ≤ 1) →
      let order : active → ℕ := fun a => originalOrder degree a.val
      let data := constraintCoordinates order degree representation.denominator D M
        representation.denominator_pos hD hM (fun a => (originalOrder_bounds hdegree a.val).2) hMD
      let radius := constraintRadius order degree (Y ^ zeta)
      let value := fun (n : ℤ) (a : active) => (originalRows degree polynomial constant a.val).eval (n : ℝ)
      let law := (FiniteLaw.uniform (Fin U)).prod
        ((FiniteLaw.uniform (Fin X)).prod (FiniteLaw.uniform (Fin T)))
      ‖(Y : ℂ)⁻¹ * intervalSum A L G - (Y : ℂ)⁻¹ *
        intervalSum A L (fun n => law.complex (fun point =>
          (data.drawWeight radius value (fun _ _ => 0) n point : ℂ) *
            G (n + originalPolynomialShift degree representation.denominator D point)))‖ ≤
        (Y ^ zeta) ^ (-(1 : ℝ)) := by
  have hdegree1 : 1 ≤ degree := by omega
  have htau100 : tau ≤ 1 / 100 := htauSmall.trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 100 ≤ 100 * degree by omega)))
  have horders (active : Finset (OriginalLabel Position Group degree)) :
      ∑ a : active, originalOrder degree a.val ≤ B := by
    rw [Finset.sum_coe_sort]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ active) (fun _ _ _ => Nat.zero_le _)).trans hcount
  have hmeans := eventually_all.mpr (fun active : Finset (OriginalLabel Position Group degree) =>
    eventually_paper_constraint_means (fun a : active => originalOrder degree a.val) degree B
      hdegree1 hB (fun a => (originalOrder_bounds hdegree a.val).1)
      (fun a => (originalOrder_bounds hdegree a.val).2) (horders active) htau hzeta hsmall)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmeans,
    eventually_actual_weight_movement degree B hdegree hB hcount htau htau100 hzeta hsmall,
    eventually_polynomial_shift_sizes degree B hdegree1 hB htau hzeta hsmall,
    eventually_commonTranslationError hdegree1 hB htauSmall hzeta hsmall
      ((3 : ℝ) ^ B) ((B : ℝ) * (6 : ℝ) ^ B)]
    with Y hY hmeans hmovement hshift herror
  intro polynomial constant hpolynomial active representation control D M R hD hM hR hMD hMR hDbound hRbound
    U X T instU instX instT hU hX hT sample A L hsample hcenters hL
  dsimp only
  intro hbad G hG
  let N := Y ^ zeta
  let order : active → ℕ := fun a => originalOrder degree a.val
  let data := constraintCoordinates order degree representation.denominator D M
    representation.denominator_pos hD hM (fun a => (originalOrder_bounds hdegree a.val).2) hMD
  let radius := constraintRadius order degree N
  let value := fun (n : ℤ) (a : active) => (originalRows degree polynomial constant a.val).eval (n : ℝ)
  let auxiliary := (FiniteLaw.uniform (Fin X)).prod (FiniteLaw.uniform (Fin T))
  let law := (FiniteLaw.uniform (Fin U)).prod auxiliary
  let W : ℤ → Fin U × (Fin X × Fin T) → ℝ := data.drawWeight radius value (fun _ _ => 0)
  let W₂ : ℤ → Fin U × (Fin X × Fin T) → ℝ := data.drawWeight (fun i => 2 * radius i) value (fun _ _ => 0)
  let exceptional := originalBadSet (originalRows degree polynomial constant) active sample
    ⌊N ^ (weightF degree B : ℝ)⌋₊ (Y ^ (-tau))
  let bad : Finset ℕ := (Finset.range L).filter (fun n : ℕ => A + (n : ℤ) ∈ exceptional)
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hNpos : 0 < N := Real.rpow_pos_of_pos hYpos _
  have hN : 1 ≤ N := Real.one_le_rpow hY hzeta.le
  have hcard := originalConstraintLabel_card_le active hcount
  have hradius := constraintRadius_lower order degree hN (fun a => (originalOrder_bounds hdegree a.val).2)
  have hradius₂ (i) : N ^ (-((weightH degree * degree : ℕ) : ℝ)) ≤ 2 * radius i := by
    have hl := hradius i
    have hp := constraintRadius_pos order degree hNpos i
    dsimp only [radius]
    linarith
  have hW (n : ℤ) (point : Fin U × (Fin X × Fin T)) : 0 ≤ W n point :=
    (data.drawWeight_bounds hdegree1 hB hcard hN radius hradius value (fun _ _ => 0) n point).1
  have hWbound (n : ℤ) (point : Fin U × (Fin X × Fin T)) : W n point ≤ N ^ (weightG degree B : ℝ) :=
    (data.drawWeight_bounds hdegree1 hB hcard hN radius hradius value (fun _ _ => 0) n point).2
  have hW₂bound (n : ℤ) (point : Fin U × (Fin X × Fin T)) : W₂ n point ≤ N ^ (weightG degree B : ℝ) :=
    (data.drawWeight_bounds hdegree1 hB hcard hN (fun i => 2 * radius i) hradius₂ value (fun _ _ => 0) n point).2
  have hu (point : Fin U × (Fin X × Fin T)) : (1 + point.1.val : ℝ) ≤ Y ^ (2 * tau) := by
    have hnat : 1 + point.1.val ≤ U := by have := point.1.isLt; omega
    calc
      _ ≤ (U : ℝ) := by exact_mod_cast hnat
      _ ≤ _ := by rw [hU]; exact Nat.floor_le (Real.rpow_nonneg hYpos.le _)
  have hx (point : Fin U × (Fin X × Fin T)) : |((point.2.1.val : ℤ) : ℝ)| ≤ N ^ 2 := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ point.2.1.val)] using
      (show (point.2.1.val : ℝ) ≤ N ^ 2 from
        (show (point.2.1.val : ℝ) ≤ X by exact_mod_cast point.2.1.isLt.le).trans hX)
  have ht (point : Fin U × (Fin X × Fin T)) : |((point.2.2.val : ℤ) : ℝ)| ≤ N ^ 2 := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ point.2.2.val)] using
      (show (point.2.2.val : ℝ) ≤ N ^ 2 from
        (show (point.2.2.val : ℝ) ≤ T by exact_mod_cast point.2.2.isLt.le).trans hT)
  have hshiftBound (point : Fin U × (Fin X × Fin T)) :
      ((originalPolynomialShift degree representation.denominator D point).natAbs : ℝ) ≤ Y ^ (3 * tau) := by
    have hh := (hshift representation.denominator D M (1 + point.1.val) representation.denominator_pos hD
      (by omega) control.height.1 hDbound (by simpa only [Nat.cast_add, Nat.cast_one] using hu point)
      point.2.1.val point.2.2.val (hx point) (ht point)).2.1
    simpa only [originalPolynomialShift, Nat.cast_natAbs, Int.cast_abs] using hh
  have hmove : ∀ n ∈ Finset.range L, ∀ point,
      |W (A + n + originalPolynomialShift degree representation.denominator D point) point - W (A + n) point| ≤
        ((B : ℝ) * (6 : ℝ) ^ B * N ^ (-(3 : ℝ))) * W₂ (A + n) point := by
    intro n hn point
    exact hmovement polynomial constant hpolynomial active representation control D M R (1 + point.1.val)
      hD hM hR (by omega) hMD hMR hDbound hRbound
      (by simpa only [Nat.cast_add, Nat.cast_one] using hu point) (A + n) point.2.1.val point.2.2.val
      (hcenters n hn).1 (hcenters n hn).2 (hx point) (ht point)
  have hmeanBoth (n : ℕ) (hn : n ∈ Finset.range L) (hnb : n ∉ bad) :=
    hmeans active representation.denominator D M representation.denominator_pos hD hM hMD
      control.height.1 hDbound (value (A + n))
      (survivor_nonresonance (originalRows degree polynomial constant) active sample
        (Real.rpow_nonneg hNpos.le _) (Y ^ (-tau)) (A + n) (hsample n hn)
        (by intro he; exact hnb (Finset.mem_filter.mpr ⟨hn, he⟩))) (fun _ => 0) 1
  have hmean : ∀ n ∈ Finset.range L, n ∉ bad → |law.real (W (A + n)) - 1| ≤
      2 * N ^ (-(10 * (weightG degree B : ℝ))) := by
    intro n hn hnb
    rw [show law.real (W (A + n)) = ((FiniteLaw.uniform (Fin U)).prod auxiliary).real
      (data.drawWeight radius value (fun _ _ => 0) (A + n)) by rfl,
      data.drawWeight_mean_error radius value (fun _ _ => 0) auxiliary (A + n)]
    simpa only [← hU] using (hmeanBoth n hn hnb).1
  have hmean₂ : ∀ n ∈ Finset.range L, n ∉ bad → law.real (W₂ (A + n)) ≤
      1 + 2 * N ^ (-(10 * (weightG degree B : ℝ))) := by
    intro n hn hnb
    have hh : |law.real (W₂ (A + n)) - 1| ≤ 2 * N ^ (-(10 * (weightG degree B : ℝ))) := by
      rw [show law.real (W₂ (A + n)) = ((FiniteLaw.uniform (Fin U)).prod auxiliary).real
        (data.drawWeight (fun i => 2 * radius i) value (fun _ _ => 0) (A + n)) by rfl,
        data.drawWeight_mean_error (fun i => 2 * radius i) value (fun _ _ => 0) auxiliary (A + n)]
      simpa only [← hU] using (hmeanBoth n hn hnb).2
    have hh' := (le_abs_self _).trans hh
    linarith
  have hbadCount : ((Finset.range L ∩ bad).card : ℝ) ≤
      (3 : ℝ) ^ B * Y * N ^ (-(10 * (weightG degree B : ℝ))) := by
    have hnat : (Finset.range L ∩ bad).card ≤ exceptional.card :=
      (Finset.card_le_card (show Finset.range L ∩ bad ⊆ bad from Finset.inter_subset_right)).trans
        (original_bad_interval_card A L exceptional)
    have hreal : ((Finset.range L ∩ bad).card : ℝ) ≤ (exceptional.card : ℝ) := by exact_mod_cast hnat
    exact hreal.trans hbad
  have hraw := weighted_translation_with_exceptions_local
    (M := N ^ (weightG degree B : ℝ)) (R := Y ^ (3 * tau))
    (ε := (B : ℝ) * (6 : ℝ) ^ B * N ^ (-(3 : ℝ)))
    (η := 2 * N ^ (-(10 * (weightG degree B : ℝ)))) law A L W W₂ G
    (originalPolynomialShift degree representation.denominator D) bad (Real.rpow_nonneg hNpos.le _)
    (by positivity) (by positivity) hW hWbound hW₂bound hG hshiftBound hmove hmean hmean₂
  have hraw' : ‖intervalSum A L G - intervalSum A L (fun n => law.complex (fun point =>
      (W n point : ℂ) * G (n + originalPolynomialShift degree representation.denominator D point)))‖ ≤
      commonTranslationError Y N (weightG degree B) tau ((3 : ℝ) ^ B) ((B : ℝ) * (6 : ℝ) ^ B) := by
    apply hraw.trans
    unfold commonTranslationError
    gcongr
  exact (normalized_weighted_translation law A L W G _ hYpos hraw').trans herror

end GelfondSarnak.Transfer.PolynomialRows
