import GelfondSarnak.AutomaticOrbits.DilationF1Model

/-!
# Test (iii) of `F1` from the valuation key and the root count

Paper, `appendices/integer-fixed.tex`: "We discard at most
`|S|s(N^2/ℓ_0^{⌊(ρ/(4s))log_{ℓ_0}N⌋}+1)` values `x`, where `S` is the set of tests. For every
remaining `x` the denominator of `G(x)/R_0` is at least `N^{ρ/2}/ℓ_0`."

* `dilF1_slopeTests_of_bounds`: the set `S` of all tests (the near tests `(2,*)`, heights within
  eight of the selected one, `|k| ≤ Q^{30}`, `l = 0`; the mixed tests, all labels, heights up to a
  uniform bound, `|k|,|l| ≤ Q^8`), the exceptional outer samples (some valid test of `S` whose
  integer numerator is divisible by `ℓ_0^{v_0}`), their count by `dilF1_union_root_count`
  (coefficient bounds from `dilF1_key`), and test (iii) by `dilF1_slopeTests`.
-/

set_option autoImplicit false

noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets Transfer

/-- An integer of real absolute value at most `n` lies in `[-n, n]`. -/
theorem dilF1_mem_Icc_of_abs {k : ℤ} {n : ℕ} (h : |(k : ℝ)| ≤ (n : ℝ)) :
    k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  have h' : ((|k| : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; exact h
  exact Finset.mem_Icc.mpr (abs_le.mp (Int.cast_le.mp h'))

/-- `(⌊Z/W⌋ + 1)/Z ≤ 1/W + 1/Z`. -/
theorem dilF1_floor_fraction_le {Z W : ℕ} (hZ : 0 < Z) (hW : 0 < W) :
    (((Z / W : ℕ) : ℝ) + 1) / (Z : ℝ) ≤ 1 / (W : ℝ) + 1 / (Z : ℝ) := by
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hdiv : ((Z / W : ℕ) : ℝ) ≤ (Z : ℝ) / W := Nat.cast_div_le
  rw [add_div]
  have h1 : ((Z / W : ℕ) : ℝ) / Z ≤ 1 / (W : ℝ) := by
    rw [div_le_iff₀ hZR]
    calc ((Z / W : ℕ) : ℝ) ≤ (Z : ℝ) / W := hdiv
      _ = 1 / (W : ℝ) * Z := by ring
  linarith

/-- Paper: `integer-fixed.tex`, test (iii) for `F1`: with the set of all tests, the
outer samples at which some valid test has a numerator divisible by `ℓ_0^{v_0}` are discarded
(at most `|S| s (Z/ℓ_0^{w}+1)` of them, `dilF1_union_root_count`); outside them every numerator is
nonzero with `ℓ_0`-part below `ℓ_0^{v_0}`, and `dilF1_slopeTests` gives test (iii). The slopes
are `D'(u_0+1) m_g F'(m_g(n_0+i+x))`. -/
theorem dilF1_slopeTests_of_bounds {shape : LocalShape} (fixed : LocalFixed shape) {ε N : ℝ}
    (grid : LocalGrid fixed ε N) (hretained : fixed.retained = {fixed.reference})
    (hlabel : ∀ label : LocalLabel shape, label.2.1 = fixed.reference.2.1 →
      label.2 = fixed.reference.2)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓq : ℓ ∣ shape.base fixed.reference.2.1)
    (r w c Hmax : ℕ) (hw : ¬ ℓ ∣ w) (hQ2 : 2 ≤ localRadix fixed ε N)
    (hQsel : localBaseRadix fixed ε N fixed.reference.2.1 = localRadix fixed ε N)
    (hM : grid.commonModulus =
      w * localRadix fixed ε N ^ grid.lowerHeight fixed.reference.2.1)
    (hc : grid.retainedHeight + c = grid.lowerHeight fixed.reference.2.1)
    (hforeign : ∀ a, a ≠ fixed.reference.2.1 →
      ℓ ^ r * localBaseRadix fixed ε N a ^ grid.lowerHeight a ∣ grid.commonModulus)
    (hsize : (localRadix fixed ε N : ℝ) ^ 8 * (localRadix fixed ε N : ℝ) ^ c <
      ((ℓ ^ r : ℕ) : ℝ))
    (hRM : ℓ ^ r ∣ grid.commonModulus) (hHmax : ∀ a, grid.lowerHeight a ≤ Hmax)
    (mult : Fin shape.groups → ℕ) (hmultℓ : ∀ g, ¬ ℓ ∣ mult g)
    (hmultle : ∀ g, mult g ≤ mult fixed.reference.1)
    (hmultne : ∀ g, g ≠ fixed.reference.1 → mult g ≠ mult fixed.reference.1)
    (F : Polynomial ℤ) {s j₁ : ℕ} (hF : F.natDegree = s) (hj₁ : 1 ≤ j₁) (hj₁s : j₁ < s)
    (hFj : F.coeff j₁ ≠ 0) (hFs : F.coeff s ≠ 0)
    (Cf : ℝ) (hCf : ∀ j, j ≤ s → F.coeff j * (j : ℤ) ≠ 0 →
      (ℓ : ℝ) ^ padicValInt ℓ (F.coeff j * (j : ℤ)) ≤ Cf)
    (v₀ prec : ℕ) (hprec : 1 ≤ prec)
    (hthreshold : Cf * (2 * (mult fixed.reference.1 : ℝ) ^ s *
          (localRadix fixed ε N : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) *
          (localRadix fixed ε N : ℝ) ^ c) * (ℓ : ℝ) ^ ((prec - 1) * (s - 1)) < (ℓ : ℝ) ^ v₀)
    {K : ℕ} {X : ℝ} (hX : 0 < X) (hKX : (K : ℝ) ≤ X)
    (data : LocalData shape (K * ℓ ^ r))
    (hmass : ∀ index, data.mass index = (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹)
    (n₀ : ℤ) (slopes : LocalSlopes shape (K * ℓ ^ r) N)
    (hslopes : ∀ (i : Fin K) (u : Fin (ℓ ^ r)) x label,
      slopes (finProdFinEquiv (i, u)) x label =
        ((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
          ((((mult label.1 : ℕ) : ℤ) * (derivative F).eval (((mult label.1 : ℕ) : ℤ) *
            (n₀ + (i.val : ℤ) + (x.val : ℤ))) : ℤ) : ℝ))
    (hZ : 1 ≤ localOuterLength N)
    (hfinal : (17 * (2 * (localRadix fixed ε N : ℝ) ^ 30 + 1) +
          (Fintype.card (LocalLabel shape) : ℝ) * ((Hmax : ℝ) + 1) *
            (2 * (localRadix fixed ε N : ℝ) ^ 8 + 1) ^ 2) *
        ((s : ℝ) * (1 / ((ℓ ^ prec : ℕ) : ℝ) + 1 / (localOuterLength N : ℝ))) +
      (17 * (2 * (localRadix fixed ε N : ℝ) ^ 30 + 1) +
          (Fintype.card (LocalLabel shape) : ℝ) * ((Hmax : ℝ) + 1) *
            (2 * (localRadix fixed ε N : ℝ) ^ 8 + 1) ^ 2) *
        (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ +
          6 * ((ℓ ^ v₀ : ℕ) : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) ≤
      fixed.badBound / (localRadix fixed ε N : ℝ)) :
    LocalSlopeTests grid data slopes := by
  set Q : ℕ := localRadix fixed ε N with hQdef
  set Z : ℕ := localOuterLength N with hZdef
  let V : Fin K → Fin Z → Fin shape.groups → ℤ := fun i x g =>
    ((mult g : ℕ) : ℤ) * (derivative F).eval (((mult g : ℕ) : ℤ) *
      (n₀ + (i.val : ℤ) + (x.val : ℤ)))
  -- the tests
  let S₁ : Finset (LocalLabel shape × ℕ × ℤ × ℤ) :=
    ({fixed.reference} : Finset (LocalLabel shape)) ×ˢ
      (Finset.Icc (grid.retainedHeight - 8) (grid.retainedHeight + 8) ×ˢ
        (Finset.Icc (-((Q ^ 30 : ℕ) : ℤ)) ((Q ^ 30 : ℕ) : ℤ) ×ˢ ({0} : Finset ℤ)))
  let S₂ : Finset (LocalLabel shape × ℕ × ℤ × ℤ) :=
    (Finset.univ : Finset (LocalLabel shape)) ×ˢ (Finset.range (Hmax + 1) ×ˢ
      (Finset.Icc (-((Q ^ 8 : ℕ) : ℤ)) ((Q ^ 8 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((Q ^ 8 : ℕ) : ℤ)) ((Q ^ 8 : ℕ) : ℤ)))
  let S := S₁ ∪ S₂
  let caseP : LocalLabel shape → ℕ → ℤ → ℤ → Prop := fun label h k l =>
    (LocalNear grid label h ∧ l = 0 ∧ 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 30) ∨
      (¬ LocalNear grid label h ∧ 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
        1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 8)
  let valid : LocalLabel shape × ℕ × ℤ × ℤ → Prop := fun τ =>
    τ.2.1 ≤ grid.lowerHeight τ.1.2.1 ∧ caseP τ.1 τ.2.1 τ.2.2.1 τ.2.2.2
  let a : LocalLabel shape × ℕ × ℤ × ℤ → ℕ := fun τ => mult τ.1.1
  let b : LocalLabel shape × ℕ × ℤ × ℤ → ℕ := fun _ => mult fixed.reference.1
  let A : LocalLabel shape × ℕ × ℤ × ℤ → ℤ := fun τ =>
    τ.2.2.1 * ((grid.commonModulus / localBaseRadix fixed ε N τ.1.2.1 ^ τ.2.1 : ℕ) : ℤ)
  let B : LocalLabel shape × ℕ × ℤ × ℤ → ℤ := fun τ =>
    τ.2.2.2 * ((grid.commonModulus / grid.targetModulus : ℕ) : ℤ)
  let exc : Fin K → Fin Z → Prop := fun i x => ∃ τ ∈ S, valid τ ∧
    (ℓ : ℤ) ^ v₀ ∣ A τ * ((a τ : ℤ) * (derivative F).eval ((a τ : ℤ) *
        (n₀ + (i.val : ℤ) + (x.val : ℤ)))) +
      B τ * ((b τ : ℤ) * (derivative F).eval ((b τ : ℤ) * (n₀ + (i.val : ℤ) + (x.val : ℤ))))
  set Scard : ℝ := 17 * (2 * (Q : ℝ) ^ 30 + 1) +
    (Fintype.card (LocalLabel shape) : ℝ) * ((Hmax : ℝ) + 1) * (2 * (Q : ℝ) ^ 8 + 1) ^ 2
    with hScard
  let E : ℝ := (S.card : ℝ) * ((s : ℝ) * (((Z / ℓ ^ prec : ℕ) : ℝ) + 1))
  -- the key bounds for every valid test
  have hkey : ∀ τ : LocalLabel shape × ℕ × ℤ × ℤ, valid τ → _ := fun τ hτ =>
    dilF1_key fixed grid hretained hlabel hℓq r w c hw hQ2 hQsel hM hc hforeign hsize mult
      hmultℓ hmultle hmultne s τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 hτ.1 hτ.2
  -- the number of tests
  have hS : (S.card : ℝ) ≤ Scard := by
    have h1 : S₁.card ≤ 17 * (2 * Q ^ 30 + 1) := by
      simp only [S₁, Finset.card_product, Finset.card_singleton, dil_card_Icc_sym, Nat.card_Icc]
      have : grid.retainedHeight + 8 + 1 - (grid.retainedHeight - 8) ≤ 17 := by omega
      calc 1 * ((grid.retainedHeight + 8 + 1 - (grid.retainedHeight - 8)) *
            ((2 * Q ^ 30 + 1) * 1)) ≤ 1 * (17 * ((2 * Q ^ 30 + 1) * 1)) := by gcongr
        _ = 17 * (2 * Q ^ 30 + 1) := by ring
    have h2 : S₂.card = Fintype.card (LocalLabel shape) * ((Hmax + 1) *
        ((2 * Q ^ 8 + 1) * (2 * Q ^ 8 + 1))) := by
      simp only [S₂, Finset.card_product, Finset.card_univ, Finset.card_range, dil_card_Icc_sym]
    have h3 : S.card ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    have h4 : (S.card : ℝ) ≤ ((17 * (2 * Q ^ 30 + 1) + Fintype.card (LocalLabel shape) *
        ((Hmax + 1) * ((2 * Q ^ 8 + 1) * (2 * Q ^ 8 + 1))) : ℕ) : ℝ) := by
      exact_mod_cast h3.trans (by rw [h2]; omega)
    refine h4.trans (le_of_eq ?_)
    rw [hScard]
    push_cast
    ring
  have hE0 : 0 ≤ E := by positivity
  have hBV0 : (0 : ℝ) ≤ ((ℓ ^ v₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the exceptional outer samples
  have hexc : ∀ i, ((Finset.univ.filter (exc i)).card : ℝ) ≤ E := by
    intro i
    have h := dilF1_union_root_count F hF hj₁ hj₁s hFj hFs S valid a b A B
      (fun τ _ hv => (hkey τ hv).2 j₁ s hj₁s) _ (fun τ _ hv j hj hne => (hkey τ hv).1 j hj hne)
      Cf hCf v₀ prec Z hprec hthreshold (n₀ + (i.val : ℤ))
    refine le_trans ?_ h
    exact Nat.cast_le.mpr (Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact hx))
  -- off the exceptional samples
  have hnum : ∀ i x, ¬ exc i x → ∀ (label : LocalLabel shape) (h : ℕ) (k l : ℤ),
      h ≤ grid.lowerHeight label.2.1 → caseP label h k l →
      dilF1Num grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
          k l (V i x label.1) (V i x fixed.reference.1) ≠ 0 ∧
        (ℓ : ℝ) ^ padicValInt ℓ (dilF1Num grid.commonModulus
          (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
          k l (V i x label.1) (V i x fixed.reference.1)) ≤ ((ℓ ^ v₀ : ℕ) : ℝ) := by
    intro i x hx label h k l hh hcase
    have hτS : (label, h, k, l) ∈ S := by
      rcases hcase with ⟨⟨hmem, habs⟩, hl0, _, hk30⟩ | ⟨_, _, hk8, _, hl8⟩
      · apply Finset.mem_union_left
        rw [hretained, Finset.mem_singleton] at hmem
        have hk : |(k : ℝ)| ≤ ((Q ^ 30 : ℕ) : ℝ) := by push_cast; exact hk30
        have habs' := abs_le.mp habs
        refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hmem,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
            Finset.mem_product.mpr ⟨dilF1_mem_Icc_of_abs hk, Finset.mem_singleton.mpr hl0⟩⟩⟩
      · apply Finset.mem_union_right
        have hk : |(k : ℝ)| ≤ ((Q ^ 8 : ℕ) : ℝ) := by push_cast; exact hk8
        have hl : |(l : ℝ)| ≤ ((Q ^ 8 : ℕ) : ℝ) := by push_cast; exact hl8
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := hHmax label.2.1; dsimp only; omega),
            Finset.mem_product.mpr ⟨dilF1_mem_Icc_of_abs hk, dilF1_mem_Icc_of_abs hl⟩⟩⟩
    have hndvd : ¬ (ℓ : ℤ) ^ v₀ ∣ dilF1Num grid.commonModulus
        (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
        k l (V i x label.1) (V i x fixed.reference.1) := fun hd => hx ⟨_, hτS, ⟨hh, hcase⟩, hd⟩
    have hne : dilF1Num grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h)
        grid.targetModulus k l (V i x label.1) (V i x fixed.reference.1) ≠ 0 := by
      intro h0
      rw [h0] at hndvd
      exact hndvd (dvd_zero _)
    refine ⟨hne, ?_⟩
    have hlt : padicValInt ℓ (dilF1Num grid.commonModulus
        (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
        k l (V i x label.1) (V i x fixed.reference.1)) < v₀ := by
      by_contra hge
      push Not at hge
      exact hndvd ((pow_dvd_pow (ℓ : ℤ) hge).trans (padicValInt_dvd _))
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.one_lt.le
    calc (ℓ : ℝ) ^ padicValInt ℓ (dilF1Num grid.commonModulus
          (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
          k l (V i x label.1) (V i x fixed.reference.1)) ≤ (ℓ : ℝ) ^ v₀ :=
          pow_le_pow_right₀ hℓ1 hlt.le
      _ = ((ℓ ^ v₀ : ℕ) : ℝ) := by push_cast; ring
  -- the final inequality
  have hfinal' : E / (Z : ℝ) + Scard * (12 * ((Q : ℝ) ^ 40)⁻¹ +
      6 * ((ℓ ^ v₀ : ℕ) : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) ≤ fixed.badBound / (Q : ℝ) := by
    have hWpos : 0 < ℓ ^ prec := pow_pos hℓ.out.pos prec
    have hfrac := dilF1_floor_fraction_le (by omega : 0 < Z) hWpos
    have hEZ : E / (Z : ℝ) ≤ Scard * ((s : ℝ) * (1 / ((ℓ ^ prec : ℕ) : ℝ) + 1 / (Z : ℝ))) := by
      have hZR : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
      calc E / (Z : ℝ) = (S.card : ℝ) * ((s : ℝ) * ((((Z / ℓ ^ prec : ℕ) : ℝ) + 1) / Z)) := by
            simp only [E]; ring
        _ ≤ Scard * ((s : ℝ) * (1 / ((ℓ ^ prec : ℕ) : ℝ) + 1 / (Z : ℝ))) := by
            gcongr
    linarith
  refine dilF1_slopeTests fixed grid hretained r Hmax hQ2 hQsel hRM hHmax hX hKX data hmass V
    slopes hslopes exc E ((ℓ ^ v₀ : ℕ) : ℝ) hE0 hBV0 ?_ ?_ hZ hfinal'
  · intro i
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx => ?_))) (hexc i)
    simp only [Finset.mem_filter] at hx ⊢
    exact hx
  · intro i x hx label h k l hh hcase
    exact hnum i x hx label h k l hh hcase

end GelfondSarnak.AutomaticOrbits
