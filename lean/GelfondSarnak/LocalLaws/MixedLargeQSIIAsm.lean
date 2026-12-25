import GelfondSarnak.LocalLaws.MixedLargeQSIIEv

/-!
# Case Q, Type II: the pieces of the assembly

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, Type II:

* `mixedQII_mult_eq`: `csmp2Mult M (m₁ − M, m₂ − M) = ![m₁, m₂]`;
* `mixedQII_bad_of`: the bad pairs (translation, root test, slope test) and their count;
* `mixedQII_hup`, `mixedQII_hlow`: the two size conditions of the single-copy grid count on
  `[MY, 4MY)`;
* `mixedQII_E0`: the pair-independent part of the error is `≪ Y^{-ζ ε}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- `csmp2Mult M (m₁ − M, m₂ − M) = ![m₁, m₂]` for `M ≤ m₁, m₂`. -/
theorem mixedQII_mult_eq {M m₁ m₂ : ℕ} (h1 : M ≤ m₁) (h2 : M ≤ m₂) :
    csmp2Mult (M : ℤ) (m₁ - M, m₂ - M) = ![(m₁ : ℤ), (m₂ : ℤ)] := by
  funext i
  fin_cases i
  · simp only [csmp2Mult, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    push_cast [Nat.cast_sub h1]; ring
  · simp only [csmp2Mult, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast [Nat.cast_sub h2]; ring

open Classical in
/-- The bad pairs: those whose shift is not translation-good, fails the root test, or fails
the averaged slope test. -/
theorem mixedQII_bad_of (M : ℕ) (good : Finset (ℕ × ℕ))
    (Tr Rt : (Fin 2 → ℤ) → Prop) (Sl : ℕ × ℕ → Prop)
    (hgood : ∀ n ∈ good, Tr (csmp2Mult (M : ℤ) n)) {A B C : ℝ}
    (hA : (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤ A)
    (hB : (((Finset.range M ×ˢ Finset.range M).filter
      (fun n => ¬ Rt (csmp2Mult (M : ℤ) n))).card : ℝ) ≤ B)
    (hC : (((Finset.Ico M (2 * M) ×ˢ Finset.Ico M (2 * M)).filter Sl).card : ℝ) ≤ C) :
    ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ A + B + C ∧
      ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
        Tr ![(m₁ : ℤ), (m₂ : ℤ)] ∧ Rt ![(m₁ : ℤ), (m₂ : ℤ)] ∧ ¬ Sl (m₁, m₂) := by
  set S1 := ((Finset.range M ×ˢ Finset.range M) \ good) ∪
    (Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ Rt (csmp2Mult (M : ℤ) n)) with hS1
  set S2 := (Finset.Ico M (2 * M) ×ˢ Finset.Ico M (2 * M)).filter Sl with hS2
  refine ⟨S1.image (fun n : ℕ × ℕ => (M + n.1, M + n.2)) ∪ S2, ?_, ?_⟩
  · have h1 := Finset.card_union_le (S1.image (fun n : ℕ × ℕ => (M + n.1, M + n.2))) S2
    have h2 := Finset.card_image_le (s := S1) (f := fun n : ℕ × ℕ => (M + n.1, M + n.2))
    have h3 := Finset.card_union_le ((Finset.range M ×ˢ Finset.range M) \ good)
      ((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ Rt (csmp2Mult (M : ℤ) n)))
    have h4 : ((S1.image (fun n : ℕ × ℕ => (M + n.1, M + n.2)) ∪ S2).card : ℝ) ≤
        (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) +
        (((Finset.range M ×ˢ Finset.range M).filter
          (fun n => ¬ Rt (csmp2Mult (M : ℤ) n))).card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_right (h2.trans h3) _)
    linarith
  · intro m₁ hm₁ m₂ hm₂ hnot
    rw [Finset.mem_Ico] at hm₁ hm₂
    have hn : (m₁ - M, m₂ - M) ∈ Finset.range M ×ˢ Finset.range M := by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    have hback : (M + (m₁ - M, m₂ - M).1, M + (m₁ - M, m₂ - M).2) = (m₁, m₂) := by
      simp only [Prod.mk.injEq]; omega
    have hmult := mixedQII_mult_eq (M := M) hm₁.1 hm₂.1
    have hnS1 : (m₁ - M, m₂ - M) ∉ S1 := fun h => hnot (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, h, hback⟩))
    have hnS2 : (m₁, m₂) ∉ S2 := fun h => hnot (Finset.mem_union_right _ h)
    rw [hS1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter] at hnS1
    push Not at hnS1
    refine ⟨?_, ?_, ?_⟩
    · have := hgood _ (hnS1.1 hn)
      rwa [hmult] at this
    · have := hnS1.2 hn
      rwa [hmult] at this
    · intro h
      exact hnS2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr hm₁, Finset.mem_Ico.mpr hm₂⟩, h⟩)

/-- The upper size condition of the single-copy grid count. -/
theorem mixedQII_hup {Q R lc N L3 η QH NS : ℝ} (hQ : 0 < Q) (hN : 0 < N)
    (hR : R ≤ 2 * Q ^ 5) (hQ4 : Q ^ 4 ≤ N) (hlc : lc ≤ N) (hlc0 : 0 ≤ lc)
    (hL3 : 0 < L3) (hL3η : L3 ^ η ≤ 12 * N) (hNS : 6 * N ^ 3 ≤ NS) (hQH : NS ≤ QH) :
    R * lc ≤ 4 * (QH * Q) * L3 ^ (-η) := by
  have hLη0 : 0 < L3 ^ η := Real.rpow_pos_of_pos hL3 η
  rw [Real.rpow_neg hL3.le]
  have h1 : R * lc ≤ 2 * Q * N ^ 2 := by
    calc R * lc ≤ 2 * Q ^ 5 * N := mul_le_mul hR hlc hlc0 (by positivity)
      _ = 2 * Q * Q ^ 4 * N := by ring
      _ ≤ 2 * Q * N * N := by gcongr
      _ = 2 * Q * N ^ 2 := by ring
  have h2 : 2 * Q * N ^ 2 * (12 * N) ≤ 4 * (QH * Q) := by nlinarith
  rw [← div_eq_mul_inv, le_div_iff₀ hLη0]
  calc R * lc * L3 ^ η ≤ 2 * Q * N ^ 2 * (12 * N) :=
        mul_le_mul h1 hL3η hLη0.le (by positivity)
    _ ≤ 4 * (QH * Q) := h2

/-- The lower size condition of the single-copy grid count. -/
theorem mixedQII_hlow {QJ R Bp N A B L3 η Yc Yi : ℝ} (hN : 0 < N) (hQJ : QJ ≤ A * Yi)
    (hR : R ≤ 2 * N) (hR0 : 0 ≤ R) (hBp : Bp ≤ N) (hBp0 : 0 ≤ Bp)
    (hAB : A ≤ B) (hA0 : 0 ≤ A) (hYi0 : 0 ≤ Yi) (hYcYi : Yc * Yi = 1) (hL3 : 0 < L3 ^ η)
    (hL3η : L3 ^ η ≤ 12 * N) (h96 : 96 * N ^ 3 ≤ Yc) :
    4 * QJ * R * Bp ≤ B / L3 ^ η := by
  rw [le_div_iff₀ hL3]
  have h1 : 4 * QJ * R * Bp ≤ 4 * (A * Yi) * (2 * N) * N := by
    apply mul_le_mul _ hBp hBp0 (by positivity)
    exact mul_le_mul (by linarith) hR hR0 (by positivity)
  have h2 : 4 * QJ * R * Bp * L3 ^ η ≤ 4 * (A * Yi) * (2 * N) * N * (12 * N) :=
    mul_le_mul h1 hL3η hL3.le (by positivity)
  have h3 : 4 * (A * Yi) * (2 * N) * N * (12 * N) = A * Yi * (96 * N ^ 3) := by ring
  have h4 : A * Yi * (96 * N ^ 3) ≤ A * Yi * Yc :=
    mul_le_mul_of_nonneg_left h96 (by positivity)
  have h5 : A * Yi * Yc = A := by rw [mul_assoc, mul_comm Yi, hYcYi, mul_one]
  linarith

/-- The pair-independent part of the error of a retained pair is `≪ Y^{-ζ ε}`. -/
theorem mixedQII_E0 {N Y ζ ε Q c' Ctr T4 C4 As : ℝ} (s : ℝ) (hY : 1 ≤ Y) (hNY : N = Y ^ ζ)
    (hζ : 0 < ζ) (hζ1 : 2 * ζ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hQ : Q ≤ N)
    (hc' : ζ * ε ≤ c') (hCtr : 0 ≤ Ctr) (hAs : s + 5 ≤ As)
    (hT4 : T4 ≤ C4 * Y ^ (-(1 / 2 : ℝ))) (hC4 : 0 ≤ C4) :
    Ctr * N ^ (-2 : ℝ) + 24 * Q * N ^ (s + 3) * N ^ (-As) + 2 * T4 + 1 / Y +
        (Y ^ (1 - c') + 1) / Y ≤
      (Ctr + 24 + 2 * C4 + 3) * Y ^ (-(ζ * ε)) := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hNY]; exact Real.one_le_rpow hY hζ.le
  have hN0 : 0 < N := by linarith
  have hpow : ∀ a : ℝ, N ^ a = Y ^ (ζ * a) := fun a => by
    rw [hNY, ← Real.rpow_mul hY0.le]
  have hYc : ∀ x : ℝ, ζ * ε ≤ x → Y ^ (-x) ≤ Y ^ (-(ζ * ε)) := fun x hx =>
    csmp4_rpow_le_rpow_neg hY hx
  have hζε : ζ * ε ≤ ζ := mul_le_of_le_one_right hζ.le hε1
  have hζε0 : 0 ≤ ζ * ε := by positivity
  have t1 : N ^ (-2 : ℝ) ≤ Y ^ (-(ζ * ε)) := by
    rw [hpow, show ζ * (-2) = -(2 * ζ) by ring]; exact hYc _ (by linarith)
  have t2 : Q * N ^ (s + 3) * N ^ (-As) ≤ Y ^ (-(ζ * ε)) := by
    have h1 : Q * N ^ (s + 3) * N ^ (-As) ≤ N * N ^ (s + 3) * N ^ (-As) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (by positivity)) (by positivity)
    have h2 : N * N ^ (s + 3) * N ^ (-As) = N ^ (1 + (s + 3) + -As) := by
      rw [Real.rpow_add hN0 (1 + (s + 3)) (-As), Real.rpow_add hN0 1 (s + 3), Real.rpow_one]
    have h3 : N ^ (1 + (s + 3) + -As) ≤ N ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h4 : N ^ (-1 : ℝ) ≤ Y ^ (-(ζ * ε)) := by
      rw [hpow, show ζ * (-1) = -ζ by ring]; exact hYc _ hζε
    linarith
  have t3 : T4 ≤ C4 * Y ^ (-(ζ * ε)) := by
    refine hT4.trans (mul_le_mul_of_nonneg_left (hYc _ (by linarith)) hC4)
  have t4 : 1 / Y ≤ Y ^ (-(ζ * ε)) := by
    rw [one_div, ← Real.rpow_neg_one]; exact hYc _ (by linarith)
  have t5 : (Y ^ (1 - c') + 1) / Y ≤ 2 * Y ^ (-(ζ * ε)) := by
    have e1 : (Y ^ (1 - c') + 1) / Y = Y ^ (-c') + 1 / Y := by
      rw [add_div, Real.rpow_sub hY0, Real.rpow_one, Real.rpow_neg hY0.le]
      field_simp
    rw [e1]
    have := hYc c' hc'
    linarith
  have hYp : 0 ≤ Y ^ (-(ζ * ε)) := by positivity
  nlinarith

end GelfondSarnak.LocalLaws
