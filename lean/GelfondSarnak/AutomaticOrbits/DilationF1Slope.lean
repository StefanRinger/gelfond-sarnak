import GelfondSarnak.AutomaticOrbits.DilationF1Roots

/-!
# Test (iii) of `F1` with two slopes

Paper, `appendices/integer-fixed.tex`: "Up to the unit `M_0/M_*` modulo `R_0`, the
numerator of every tested phase is `u_0` times the integer polynomial
`G(x) = kΔ_{a,h}F_i'(x) + lΔ_*F_2'(x)`. […] For every remaining `x` the denominator of `G(x)/R_0`
is at least `N^{ρ/2}/ℓ_0`. Thus the independent uniform `u_0` gives mass `O(Q^{-40}+N^{-ρ/2})` to
the violation of the marginal threshold `Q^{-40}` or of the mixed threshold `Q^{-50}`. The sum
over `O(Q^{30})` tests including the exceptional `x` is `O(Q^{-1})`. This is the original data
measure and uses no conditioning on the upper draws."

The data are indexed by pairs `(i, u_0)` (`finProdFinEquiv`), with slope `D'(u_0 + 1) V_g` in the
group `g`, `D' = M_0/R_0`, where `V_g = m_g F'(m_g(n+x))` is an integer. The tested phase is
`(u_0 + 1) G / R_0` with `G = k (M_0/U') V_g + l (M_0/T_*) V_2` (`dilF1_phase_eq`, `dilF1Num`).

* `dilF1_slopeTests`: test (iii) (`LocalSlopeTests`) for the event of all pairs at which some
  lower test fails, by the union bound over the near and the mixed tests (`dil_union_u_count`)
  and the averaging over `u_0` (`dil_event_mass_le`). This is `dil_pure_slopeTests`
  (`AutomaticOrbits/DilationPureSlope.lean`) with one integer `V_g` per group in place of one common
  `V`; the valuation of the full numerator off the exceptional outer samples and the final
  numerical inequality are hypotheses.
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets Transfer

/-- Paper: the numerator `k (M/U) V_g + l (M/T) V_2` of a tested phase. -/
def dilF1Num (M U T : ℕ) (k l Vg V1 : ℤ) : ℤ :=
  k * ((M / U : ℕ) : ℤ) * Vg + l * ((M / T : ℕ) : ℤ) * V1

/-- Paper: "the numerator of every tested phase is `u_0` times the integer polynomial `G(x)`",
with two slopes `(M/R)(u + 1) V_g` and `(M/R)(u + 1) V_2`. -/
theorem dilF1_phase_eq {M R U T : ℕ} (hR : 0 < R) (hU : 0 < U) (hT : 0 < T) (hRM : R ∣ M)
    (hUM : U ∣ M) (hTM : T ∣ M) (u : ℕ) (Vg V1 k l : ℤ) :
    (k : ℝ) * (((M / R : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) * (Vg : ℝ)) / (U : ℝ) +
        (l : ℝ) * (((M / R : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) * (V1 : ℝ)) / (T : ℝ) =
      ((dilF1Num M U T k l Vg V1 : ℤ) : ℝ) / (R : ℝ) * (u : ℝ) +
        ((dilF1Num M U T k l Vg V1 : ℤ) : ℝ) / (R : ℝ) := by
  have hRR : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hUR : (U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hTR : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hMR : ((M / R : ℕ) : ℝ) = (M : ℝ) / R := Nat.cast_div hRM hRR
  have hMU : ((M / U : ℕ) : ℝ) = (M : ℝ) / U := Nat.cast_div hUM hUR
  have hMT : ((M / T : ℕ) : ℝ) = (M : ℝ) / T := Nat.cast_div hTM hTR
  simp only [dilF1Num, Int.cast_mul, Int.cast_add, Int.cast_natCast, hMR, hMU, hMT,
    Nat.cast_add, Nat.cast_one]
  field_simp

/-- Paper: `integer-fixed.tex`, test (iii) for `F1`: the event of all data pairs and
outer samples at which some lower test fails has mass at most `badBound/Q`, given the valuation
of the tested numerators outside the exceptional outer samples and the final numerical
inequality. (`dil_pure_slopeTests` with two slopes.) -/
theorem dilF1_slopeTests {shape : LocalShape} (fixed : LocalFixed shape) {ε N : ℝ}
    (grid : LocalGrid fixed ε N) (hretained : fixed.retained = {fixed.reference})
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (r Hmax : ℕ) (hQ2 : 2 ≤ localRadix fixed ε N)
    (hQsel : localBaseRadix fixed ε N fixed.reference.2.1 = localRadix fixed ε N)
    (hRM : ℓ ^ r ∣ grid.commonModulus)
    (hHmax : ∀ a, grid.lowerHeight a ≤ Hmax)
    {K : ℕ} {X : ℝ} (hX : 0 < X) (hKX : (K : ℝ) ≤ X)
    (data : LocalData shape (K * ℓ ^ r))
    (hmass : ∀ index, data.mass index = (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹)
    (V : Fin K → Fin (localOuterLength N) → Fin shape.groups → ℤ)
    (slopes : LocalSlopes shape (K * ℓ ^ r) N)
    (hslopes : ∀ (i : Fin K) (u : Fin (ℓ ^ r)) x label,
      slopes (finProdFinEquiv (i, u)) x label =
        ((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) * (V i x label.1 : ℝ))
    (exc : Fin K → Fin (localOuterLength N) → Prop) (E BV : ℝ) (hE : 0 ≤ E) (hBV : 0 ≤ BV)
    (hexc : ∀ i, ((Finset.univ.filter (exc i)).card : ℝ) ≤ E)
    (hnum : ∀ i x, ¬ exc i x → ∀ (label : LocalLabel shape) (h : ℕ) (k l : ℤ),
      h ≤ grid.lowerHeight label.2.1 →
      ((LocalNear grid label h ∧ l = 0 ∧ 1 ≤ |(k : ℝ)| ∧
          |(k : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 30) ∨
        (¬ LocalNear grid label h ∧ 1 ≤ |(k : ℝ)| ∧
          |(k : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8 ∧
          1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8)) →
      dilF1Num grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
          k l (V i x label.1) (V i x fixed.reference.1) ≠ 0 ∧
        (ℓ : ℝ) ^ padicValInt ℓ (dilF1Num grid.commonModulus
          (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
          k l (V i x label.1) (V i x fixed.reference.1)) ≤ BV)
    (hZ : 1 ≤ localOuterLength N)
    (hfinal : E / (localOuterLength N : ℝ) +
        (17 * (2 * (localRadix fixed ε N : ℝ) ^ 30 + 1) +
          (Fintype.card (LocalLabel shape) : ℝ) * ((Hmax : ℝ) + 1) *
            (2 * (localRadix fixed ε N : ℝ) ^ 8 + 1) ^ 2) *
        (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ + 6 * BV / ((ℓ ^ r : ℕ) : ℝ)) ≤
      fixed.badBound / (localRadix fixed ε N : ℝ)) :
    LocalSlopeTests grid data slopes := by
  classical
  have hQpos : 0 < localRadix fixed ε N := by omega
  have hQR : (2 : ℝ) ≤ (localRadix fixed ε N : ℝ) := by exact_mod_cast hQ2
  have hQ1 : (1 : ℝ) ≤ (localRadix fixed ε N : ℝ) := by linarith
  have hRpos : 0 < ℓ ^ r := pow_pos hℓ.out.pos r
  have hRR : (0 : ℝ) < ((ℓ ^ r : ℕ) : ℝ) := by exact_mod_cast hRpos
  have hTpos : 0 < grid.targetModulus := by
    unfold LocalGrid.targetModulus; exact pow_pos hQpos _
  have hTM : grid.targetModulus ∣ grid.commonModulus := by
    unfold LocalGrid.targetModulus
    refine (pow_dvd_pow _ grid.retainedHeight_le).trans ?_
    have := grid.lowerModulus_dvd fixed.reference.2.1
    rwa [hQsel] at this
  have hUpos : ∀ (a : Fin shape.baseCount) (h : ℕ), 0 < localBaseRadix fixed ε N a ^ h := by
    intro a h
    unfold localBaseRadix
    exact pow_pos (pow_pos (by have := shape.base_ge_two a; omega) _) _
  have hUM : ∀ (a : Fin shape.baseCount) (h : ℕ), h ≤ grid.lowerHeight a →
      localBaseRadix fixed ε N a ^ h ∣ grid.commonModulus :=
    fun a h hh => (pow_dvd_pow _ hh).trans (grid.lowerModulus_dvd a)
  -- the good pairs
  let good : Fin (K * ℓ ^ r) → Fin (localOuterLength N) → Prop := fun index x =>
    ∀ (label : LocalLabel shape) (height : ℕ),
      1 ≤ height → height ≤ grid.lowerHeight label.2.1 →
      (LocalNear grid label height → ∀ k : ℤ,
        1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 30 →
        ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ ≤
          circleNorm ((k : ℝ) * slopes index x label /
            (localBaseRadix fixed ε N label.2.1 : ℝ) ^ height)) ∧
      (¬ LocalNear grid label height → ∀ k l : ℤ,
        1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8 →
        1 ≤ |(l : ℝ)| → |(l : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8 →
        ((localRadix fixed ε N : ℝ) ^ 50)⁻¹ ≤
          circleNorm ((k : ℝ) * slopes index x label /
              (localBaseRadix fixed ε N label.2.1 : ℝ) ^ height +
            (l : ℝ) * slopes index x fixed.reference / (grid.targetModulus : ℝ)))
  refine ⟨Finset.univ.filter (fun p => ¬ good p.1 p.2), ?_, ?_⟩
  swap
  · intro index _ x hx label h hh1 hh2
    have hg : good index x := by
      by_contra hng
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hng⟩)
    exact hg label h hh1 hh2
  let Scard : ℝ := 17 * (2 * (localRadix fixed ε N : ℝ) ^ 30 + 1) +
    (Fintype.card (LocalLabel shape) : ℝ) * ((Hmax : ℝ) + 1) *
      (2 * (localRadix fixed ε N : ℝ) ^ 8 + 1) ^ 2
  let β : ℝ := Scard * (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ + 6 * BV / ((ℓ ^ r : ℕ) : ℝ))
  have hβ : 0 ≤ β := mul_nonneg (by positivity) (add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (by norm_num) hBV) hRR.le))
  refine (dil_event_mass_le (R := ℓ ^ r) hRpos hX hKX data hmass good _
    (fun index x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) exc E β hE hβ
    hZ hexc ?_).trans hfinal
  intro i x hx
  have hnumx := hnum i x hx
  -- the tests
  let n30 : ℕ := localRadix fixed ε N ^ 30
  let n8 : ℕ := localRadix fixed ε N ^ 8
  let Snear : Finset (LocalLabel shape × ℕ × ℤ × ℤ) :=
    {fixed.reference} ×ˢ (Finset.Icc (grid.retainedHeight - 8) (grid.retainedHeight + 8) ×ˢ
      (Finset.Icc (-(n30 : ℤ)) (n30 : ℤ) ×ˢ {0}))
  let Smix : Finset (LocalLabel shape × ℕ × ℤ × ℤ) :=
    Finset.univ ×ˢ (Finset.range (Hmax + 1) ×ˢ
      (Finset.Icc (-(n8 : ℤ)) (n8 : ℤ) ×ˢ Finset.Icc (-(n8 : ℤ)) (n8 : ℤ)))
  let S := Snear ∪ Smix
  let valid : LocalLabel shape × ℕ × ℤ × ℤ → Prop := fun τ =>
    τ.2.1 ≤ grid.lowerHeight τ.1.2.1 ∧
      ((LocalNear grid τ.1 τ.2.1 ∧ τ.2.2.2 = 0 ∧ 1 ≤ |(τ.2.2.1 : ℝ)| ∧
          |(τ.2.2.1 : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 30) ∨
        (¬ LocalNear grid τ.1 τ.2.1 ∧ 1 ≤ |(τ.2.2.1 : ℝ)| ∧
          |(τ.2.2.1 : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8 ∧
          1 ≤ |(τ.2.2.2 : ℝ)| ∧ |(τ.2.2.2 : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8))
  let g : LocalLabel shape × ℕ × ℤ × ℤ → ℤ := fun τ =>
    dilF1Num grid.commonModulus (localBaseRadix fixed ε N τ.1.2.1 ^ τ.2.1) grid.targetModulus
      τ.2.2.1 τ.2.2.2 (V i x τ.1.1) (V i x fixed.reference.1)
  let δ : LocalLabel shape × ℕ × ℤ × ℤ → ℝ := fun τ =>
    if LocalNear grid τ.1 τ.2.1 then ((localRadix fixed ε N : ℝ) ^ 40)⁻¹
    else ((localRadix fixed ε N : ℝ) ^ 50)⁻¹
  let Pu : ℕ → Prop := fun u => ∃ τ ∈ S, valid τ ∧
    circleNorm ((g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ) * (u : ℝ) + (g τ : ℝ) / ((ℓ ^ r : ℕ) : ℝ)) < δ τ
  -- every failing `u_0` fails one of the tests
  have hfail : ∀ u : Fin (ℓ ^ r), ¬ good (finProdFinEquiv (i, u)) x → Pu u.val := by
    intro u hng
    by_contra hP
    apply hng
    intro label h hh1 hh2
    have hph := fun k l : ℤ => dilF1_phase_eq hRpos (hUpos label.2.1 h) hTpos hRM
      (hUM label.2.1 h hh2) hTM u.val (V i x label.1) (V i x fixed.reference.1) k l
    constructor
    · intro hnear k hk1 hk2
      by_contra hlt
      push Not at hlt
      apply hP
      have hlab : label = fixed.reference := by
        have := hnear.1
        rwa [hretained, Finset.mem_singleton] at this
      refine ⟨(label, h, k, 0), Finset.mem_union_left _ ?_, ⟨hh2, Or.inl ⟨hnear, rfl, hk1, hk2⟩⟩,
        ?_⟩
      · have hd := hnear.2
        rw [abs_le] at hd
        refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hlab,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
            ⟨(by show grid.retainedHeight - 8 ≤ h; omega),
              (by show h ≤ grid.retainedHeight + 8; omega)⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (dil_int_abs_le hk2),
              Finset.mem_singleton_self _⟩⟩⟩
      · have hδ : δ (label, h, k, 0) = ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ := by
          simp only [δ, hnear, ↓reduceIte]
        rw [hδ]
        have heq := hph k 0
        rw [hslopes] at hlt
        have hz : (k : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x label.1 : ℝ)) / (localBaseRadix fixed ε N label.2.1 : ℝ) ^ h =
            (k : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x label.1 : ℝ)) / ((localBaseRadix fixed ε N label.2.1 ^ h : ℕ) : ℝ) +
            ((0 : ℤ) : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x fixed.reference.1 : ℝ)) / (grid.targetModulus : ℝ) := by
          push_cast; ring
        rw [hz, heq] at hlt
        exact hlt
    · intro hnot k l hk1 hk2 hl1 hl2
      by_contra hlt
      push Not at hlt
      apply hP
      refine ⟨(label, h, k, l), Finset.mem_union_right _ ?_,
        ⟨hh2, Or.inr ⟨hnot, hk1, hk2, hl1, hl2⟩⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
            (hh2.trans (hHmax _))),
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (dil_int_abs_le hk2),
              Finset.mem_Icc.mpr (dil_int_abs_le hl2)⟩⟩⟩
      · have hδ : δ (label, h, k, l) = ((localRadix fixed ε N : ℝ) ^ 50)⁻¹ := by
          simp only [δ, hnot, ↓reduceIte]
        rw [hδ]
        have heq := hph k l
        rw [hslopes, hslopes] at hlt
        have hz : (k : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x label.1 : ℝ)) / (localBaseRadix fixed ε N label.2.1 : ℝ) ^ h +
            (l : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x fixed.reference.1 : ℝ)) / (grid.targetModulus : ℝ) =
            (k : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x label.1 : ℝ)) / ((localBaseRadix fixed ε N label.2.1 ^ h : ℕ) : ℝ) +
            (l : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x fixed.reference.1 : ℝ)) / (grid.targetModulus : ℝ) := by
          push_cast; ring
        rw [hz, heq] at hlt
        exact hlt
  -- the union bound
  let bad : Finset ℕ := (Finset.range (ℓ ^ r)).filter Pu
  have hunion := dil_union_u_count r S valid g δ ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ BV
    (fun τ _ hv => (hnumx τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 hv.1 hv.2).1)
    (fun τ _ => by simp only [δ]; split_ifs <;> positivity)
    (fun τ _ => by
      simp only [δ]
      split_ifs
      · exact le_rfl
      · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hQ1 (by norm_num)))
    (by positivity)
    (by
      have h40 : (2 : ℝ) ≤ (localRadix fixed ε N : ℝ) ^ 40 :=
        hQR.trans (le_self_pow₀ hQ1 (by norm_num))
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h40
      linarith)
    hBV
    (fun τ _ hv => (hnumx τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 hv.1 hv.2).2)
    bad (fun u hu => by
      obtain ⟨hur, hP⟩ := Finset.mem_filter.mp hu
      exact ⟨Finset.mem_range.mp hur, hP⟩)
  -- the number of tests
  have hcardS : (S.card : ℝ) ≤ Scard := by
    have h1 : S.card ≤ Snear.card + Smix.card := Finset.card_union_le _ _
    have h2 : Snear.card ≤ 17 * (2 * n30 + 1) := by
      simp only [Snear, Finset.card_product, Finset.card_singleton, dil_card_Icc_sym, one_mul,
        mul_one, Nat.card_Icc]
      apply Nat.mul_le_mul_right
      omega
    have h3 : Smix.card = Fintype.card (LocalLabel shape) * ((Hmax + 1) *
        ((2 * n8 + 1) * (2 * n8 + 1))) := by
      simp only [Smix, Finset.card_product, Finset.card_univ, Finset.card_range,
        dil_card_Icc_sym]
    have h4 : (S.card : ℝ) ≤ ((17 * (2 * n30 + 1) + Fintype.card (LocalLabel shape) *
        ((Hmax + 1) * ((2 * n8 + 1) * (2 * n8 + 1))) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans (by rw [h3]; omega)
    refine h4.trans (le_of_eq ?_)
    simp only [Scard, n30, n8]
    push_cast
    ring
  calc _ ≤ (bad.card : ℝ) := by
        refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn Fin.val (fun u hu => ?_)
          Fin.val_injective.injOn)
        have hu' : ¬ good (finProdFinEquiv (i, u)) x := by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
          exact hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, hfail u hu'⟩
    _ ≤ S.card * (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ * ((ℓ ^ r : ℕ) : ℝ) + 6 * BV) := hunion
    _ ≤ Scard * (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ * ((ℓ ^ r : ℕ) : ℝ) + 6 * BV) :=
        mul_le_mul_of_nonneg_right hcardS (by positivity)
    _ = β * ((ℓ ^ r : ℕ) : ℝ) := by
        have hR0 : ((ℓ ^ r : ℕ) : ℝ) ≠ 0 := hRR.ne'
        simp only [β]
        field_simp

end GelfondSarnak.AutomaticOrbits
