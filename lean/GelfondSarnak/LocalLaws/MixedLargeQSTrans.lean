import GelfondSarnak.LocalLaws.MixedLargeSTrans

/-!
# Mixed character bounds, case Q: the weighted translation

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, paragraphs "The mixed
weight and its mean" and "Translation": "In case Q constrain *all* rows."

The weighted translation of `mixeds_translation_of_count` is stated for an
arbitrary degree parameter `s'`; its reserved rows are those with multiplier power `l = s'`
and `y`-degree `s' − 1`. We apply it with `s' = s + 1` and a set of powers `lset ⊆ [0, s]`
(`{s}` in Type I, `[1, s]` in Type II): then no row is reserved, and the weight
`mixedsW g (s+1) lset` is the product over **all** rows of `ℬ_g`, with radii
`N^{-100(s+6) j}` instead of `N^{-100(s+5) j}` and with `K' = mixedK r (s+1)` in place of
`K = mixedK r s`.

Deviation from the paper: the smaller radii and the larger `K'` are a strengthening of the
paper's weight; every bound of the paper used later holds with them.

* `mixedQRowEquiv`: the rows of `ℬ` for the degree parameters `s` and `s + 1` coincide;
* `mixedQ_rowIndep_lift`: the row independence transfers from `s` to `s + 1`;
* `mixedQ_typeI_translation`, `mixedQ_typeII_translation`: as
  `mixeds_typeI_translation`/`mixeds_typeII_translation`, with `s' = s + 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Transfer

/-- `mixedK r s ≤ mixedK r (s + 1)`. -/
theorem mixedQ_K_mono (r s : ℕ) : mixedK r s ≤ mixedK r (s + 1) := by
  unfold mixedK
  have h1 : (s + r + 1) ^ 6 ≤ (s + 1 + r + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 4 ^ s ≤ 4 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2

/-- The Liouville-type input of the row independence at `s` holds for `K' = mixedK r (s+1)`. -/
theorem mixedQ_K_indep (r s : ℕ) : 10 ^ 6 * (1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ mixedK r (s + 1) :=
  (mixeds_K_facts r s).2.2.trans (mixedQ_K_mono r s)

variable {g r s : ℕ} {lset : Finset ℕ}

/-- The rows of `ℬ` with powers in `lset ⊆ [0, s]` for the degree parameter `s` are the rows for
the parameter `s + 1`. -/
def mixedQRowEquiv (hl : ∀ l ∈ lset, l ≤ s) :
    CSampRowIdx g r s lset ≃ CSampRowIdx g r (s + 1) lset where
  toFun R := ⟨(R.1.1, R.1.2.1, Fin.castSucc R.1.2.2.1, Fin.castSucc R.1.2.2.2), R.2.1, R.2.2⟩
  invFun R := ⟨(R.1.1, R.1.2.1,
      ⟨R.1.2.2.1, Nat.lt_succ_of_le (hl _ R.2.1)⟩,
      ⟨R.1.2.2.2, Nat.lt_succ_of_le ((Nat.le_of_lt R.2.2).trans (hl _ R.2.1))⟩), R.2.1, R.2.2⟩
  left_inv R := by rfl
  right_inv R := by rfl

theorem mixedQRowEquiv_value (hl : ∀ l ∈ lset, l ≤ s) (α : Fin r → ℝ) (mm : Fin g → ℤ)
    (R : CSampRowIdx g r s lset) (y : ℝ) :
    csampRowValue α mm (mixedQRowEquiv hl R) y = csampRowValue α mm R y := rfl

/-- Paper: `c:row-independence`. The row independence at the parameter `s` gives the row
independence at `s + 1` (the same rows). -/
theorem mixedQ_rowIndep_lift (hl : ∀ l ∈ lset, l ≤ s) (α : Fin r → ℝ) (mm : Fin g → ℤ)
    (N : ℝ) (K : ℕ) (y : ℝ) (h : CSampRowIndep g r s lset α mm N K y) :
    CSampRowIndep g r (s + 1) lset α mm N K y := by
  intro f hf hb
  set e := mixedQRowEquiv (g := g) (r := r) hl with he
  have hf' : (fun R => f (e R)) ≠ 0 := by
    intro h0
    apply hf
    funext R'
    have := congr_fun h0 (e.symm R')
    simpa using this
  have hsum : ∑ R, ((f (e R) : ℤ) : ℝ) * csampRowValue α mm R y =
      ∑ R', ((f R' : ℤ) : ℝ) * csampRowValue α mm R' y :=
    Equiv.sum_comp e (fun R' => ((f R' : ℤ) : ℝ) * csampRowValue α mm R' y)
  have := h (fun R => f (e R)) hf' (fun R => hb (e R))
  rw [hsum] at this
  exact this

theorem mixedQ_lset_I (s : ℕ) : ∀ l ∈ ({s} : Finset ℕ), l ≤ s := by
  intro l hl; rw [Finset.mem_singleton.mp hl]

theorem mixedQ_lset_II (s : ℕ) : ∀ l ∈ Finset.Icc 1 s, l ≤ s := by
  intro l hl; exact (Finset.mem_Icc.mp hl).2

open Classical in
/-- Paper: `c:row-independence` and `cllt:jointtrans`, case Q, Type I: all rows
`ℬ_1 = {α y^v : v < s}` constrained (`s' = s + 1`, `lset = {s}`). -/
theorem mixedQ_typeI_translation (r s : ℕ) (hs : 1 ≤ s) {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ),
      N ^ ((mixedK r (s + 1) : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∀ U T Bp D₀ : ℕ, N ^ ((mixedK r (s + 1) : ℝ) ^ 11) ≤ U → 1 ≤ T → (Bp : ℝ) ≤ N ^ 2 →
        (T : ℝ) ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + (s + 1) + 3 : ℕ) : ℝ) →
        N ^ (mixedK r (s + 1) : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) ≤
          Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (mixedK r (s + 1) : ℝ))) ∧
        (∀ n < L, A₀ + n ∉ bad → CSampRowIndep 1 1 (s + 1) {s} (costsAlpha mixedZeckA)
          (fun _ => (1 : ℤ)) N (mixedK r (s + 1)) ((A₀ + n : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T (Bp * D₀)
                  (fun u => mixedsW 1 (s + 1) {s} 1 N D₀ (costsAlpha mixedZeckA)
                    (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) F (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
            cupRealMean U (fun u => mixedsW 1 (s + 1) {s} 1 N D₀ (costsAlpha mixedZeckA)
              (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, -, htr⟩ := mixeds_translation_of_count r (s + 1) (by omega) hCt
  obtain ⟨N₂, hind⟩ := csamp_row_independence_typeI 1 s (mixedK r (s + 1)) hs
    (mixedQ_K_indep r s) (costsAlpha mixedZeckA)
    (by positivity : (0 : ℝ) < 1 / (4 * ((1 : ℕ) + 1 : ℝ))) mixeds_liouville
  refine ⟨C, max N₁ N₂, hC, fun N hN Y A₀ L hLN hLY U T Bp D₀ hU hT hBpN hTN hD1 hD hbud => ?_⟩
  have hcount := hind N (le_of_max_le_right hN) L hLN A₀
  have hsub : (Finset.range L).filter (fun n : ℕ =>
      ¬ CSampRowIndep 1 1 (s + 1) {s} (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) N
        (mixedK r (s + 1)) ((A₀ + n : ℤ) : ℝ)) ⊆
      (Finset.range L).filter (fun n : ℕ =>
      ¬ CSampRowIndep 1 1 s {s} (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) N
        (mixedK r (s + 1)) ((A₀ + n : ℤ) : ℝ)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun h => hn.2 (mixedQ_rowIndep_lift (mixedQ_lset_I s) _ _ _ _ _ h)⟩
  have hcount' := (show ((((Finset.range L).filter (fun n : ℕ =>
      ¬ CSampRowIndep 1 1 (s + 1) {s} (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) N
        (mixedK r (s + 1)) ((A₀ + n : ℤ) : ℝ))).card : ℕ) : ℝ) ≤ _ by
    exact_mod_cast Finset.card_le_card hsub).trans hcount
  exact htr N (le_of_max_le_left hN) 1 (by norm_num) {s} (costsAlpha mixedZeckA)
    (fun _ => (1 : ℤ)) Y A₀ L hLY hcount' U T Bp D₀ hU hT hBpN hTN hD1 hD hbud

open Classical in
/-- Paper: `c:row-independence` and `cllt:jointtrans`, case Q, Type II: all rows
`ℬ_2 = {α m_i^l y^v : 1 ≤ l ≤ s, v < l}` constrained (`s' = s + 1`, `lset = [1, s]`). For
`M ≥ N^{K'^{11}}` all but `M² N^{−10K'}` of the pairs `(n₁, n₂) ∈ [0, M)²` are good, and at a
good pair every interval has an exceptional set of at most `Y N^{−10K'}` integers off which the
rows are independent and the weighted translation holds. -/
theorem mixedQ_typeII_translation (r s : ℕ) (hs : 1 ≤ s) {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ ((mixedK r (s + 1) : ℝ) ^ 11) ≤ M →
      ∀ Bm : ℤ,
      ∃ good : Finset (ℕ × ℕ), good ⊆ Finset.range M ×ˢ Finset.range M ∧
        (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(10 * (mixedK r (s + 1) : ℝ))) ∧
      ∀ n ∈ good, ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ), N ^ ((mixedK r (s + 1) : ℝ) ^ 11) ≤ L →
        (L : ℝ) ≤ Y →
      ∀ U T Bp D₀ : ℕ, N ^ ((mixedK r (s + 1) : ℝ) ^ 11) ≤ U → 1 ≤ T → (Bp : ℝ) ≤ N ^ 2 →
        (T : ℝ) ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + (s + 1) + 3 : ℕ) : ℝ) →
        N ^ (mixedK r (s + 1) : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) ≤
          Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (mixedK r (s + 1) : ℝ))) ∧
        (∀ n' < L, A₀ + n' ∉ bad →
          CSampRowIndep 2 1 (s + 1) (Finset.Icc 1 s) (costsAlpha mixedZeckA) (csmp2Mult Bm n) N
            (mixedK r (s + 1)) ((A₀ + n' : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T (Bp * D₀)
                  (fun u => mixedsW 2 (s + 1) (Finset.Icc 1 s) 1 N D₀ (costsAlpha mixedZeckA)
                    (csmp2Mult Bm n) ((A₀ + n' : ℤ) : ℝ) u) F (A₀ + n')‖ ≤
                C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
            cupRealMean U (fun u => mixedsW 2 (s + 1) (Finset.Icc 1 s) 1 N D₀
              (costsAlpha mixedZeckA) (csmp2Mult Bm n) ((A₀ + n' : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, -, htr⟩ := mixeds_translation_of_count r (s + 1) (by omega) hCt
  obtain ⟨N₂, hind⟩ := csmp2_row_independence_typeII 1 s (mixedK r (s + 1)) hs
    (mixedQ_K_indep r s) (costsAlpha mixedZeckA)
    (by positivity : (0 : ℝ) < 1 / (4 * ((1 : ℕ) + 1 : ℝ))) mixeds_liouville
  refine ⟨C, max N₁ N₂, hC, fun N hN M hM Bm => ?_⟩
  set sq := Finset.range M ×ˢ Finset.range M
  refine ⟨sq.filter (fun n => ∀ L : ℕ, N ^ ((mixedK r (s + 1) : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      (((Finset.range L).filter (fun n' : ℕ =>
        ¬ CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha mixedZeckA)
          (csmp2Mult Bm n) N (mixedK r (s + 1)) ((A₀ + n' : ℤ) : ℝ))).card : ℝ) ≤
        L * N ^ (-(10 * (mixedK r (s + 1) : ℝ)))), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← Finset.filter_not]
    exact hind N (le_of_max_le_right hN) M hM Bm
  · intro n hn Y A₀ L hLN hLY U T Bp D₀ hU hT hBpN hTN hD1 hD hbud
    have hcount := (Finset.mem_filter.mp hn).2 L hLN A₀
    have hsub : (Finset.range L).filter (fun n' : ℕ =>
        ¬ CSampRowIndep 2 1 (s + 1) (Finset.Icc 1 s) (costsAlpha mixedZeckA) (csmp2Mult Bm n)
          N (mixedK r (s + 1)) ((A₀ + n' : ℤ) : ℝ)) ⊆
        (Finset.range L).filter (fun n' : ℕ =>
        ¬ CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha mixedZeckA) (csmp2Mult Bm n)
          N (mixedK r (s + 1)) ((A₀ + n' : ℤ) : ℝ)) := by
      intro n' hn'
      rw [Finset.mem_filter] at hn' ⊢
      exact ⟨hn'.1, fun h => hn'.2 (mixedQ_rowIndep_lift (mixedQ_lset_II s) _ _ _ _ _ h)⟩
    have hcount' := (show ((((Finset.range L).filter (fun n' : ℕ =>
        ¬ CSampRowIndep 2 1 (s + 1) (Finset.Icc 1 s) (costsAlpha mixedZeckA) (csmp2Mult Bm n)
          N (mixedK r (s + 1)) ((A₀ + n' : ℤ) : ℝ))).card : ℕ) : ℝ) ≤ _ by
      exact_mod_cast Finset.card_le_card hsub).trans hcount
    exact htr N (le_of_max_le_left hN) 2 le_rfl (Finset.Icc 1 s) (costsAlpha mixedZeckA)
      (csmp2Mult Bm n) Y A₀ L hLY hcount' U T Bp D₀ hU hT hBpN hTN hD1 hD hbud

end GelfondSarnak.LocalLaws
