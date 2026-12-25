import GelfondSarnak.AutomaticOrbits.DilationPowerSlope

/-!
# Test (iii) for the pure power `P = A n^s + C`, `s ≥ 2`

Paper, `appendices/integer-fixed.tex` ("For (iii) the multiplier in `G` now reduces to
`kΔ_{a,h} + lΔ_*` with the same ranges and the same valuation bound. We may and do average `u_0`
as before, replacing `d_0` and the slope by `u_0` times these quantities. The interpolation and
residue counts prove (iii) with mass `O(Q^{-1})`"), with the valuation bound of `:131–150`.

The data are indexed by pairs `(i, u_0)` (`finProdFinEquiv`), with step `D'(u_0 + 1)`,
`D' = M_0/R_0`, and slope `D'(u_0 + 1) V` where `V = U'(x)` is an integer. The tested phase
is `(u_0 + 1) g / R_0` with `g = V (k M_0/U' + l M_0/T_*)` (`dil_phase_eq`).

* `dil_pure_key`: the multiplier `k M_0/U' + l M_0/T_*` is nonzero with `ℓ_0`-part at most
  `2 Q^{40+8q_*} Q^{c}` (`c = H_* - h_*`). For the selected base this is `dil_key_star` after
  factoring the unit `M_0/M_*`; for a foreign base `R_0 ∣ M_0/U'` and the target dominates
  (`dil_key_foreign`).
* `dil_pure_slopeTests`: test (iii) (`LocalSlopeTests`) for the event of all pairs at which some
  lower test fails, from the union bound over the near and the mixed tests (`dil_union_u_count`)
  and the averaging over `u_0` (`dil_event_mass_le`). The exceptional outer samples (where the
  `ℓ_0`-part of `V` is large) are a hypothesis `exc`; the final numerical inequality is a
  hypothesis `hfinal`.
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets Transfer

/-- Paper: `integer-fixed.tex` with multiplier one ("the multiplier in `G` now reduces
to `kΔ_{a,h} + lΔ_*` with the same ranges and the same valuation bound"). -/
theorem dil_pure_key {shape : LocalShape} (fixed : LocalFixed shape) {ε N : ℝ}
    (grid : LocalGrid fixed ε N) (hretained : fixed.retained = {fixed.reference})
    (hlabel : ∀ label : LocalLabel shape, label.2.1 = fixed.reference.2.1 →
      label = fixed.reference)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓq : ℓ ∣ shape.base fixed.reference.2.1)
    (r w c : ℕ) (hw : ¬ ℓ ∣ w) (hQ2 : 2 ≤ localRadix fixed ε N)
    (hQsel : localBaseRadix fixed ε N fixed.reference.2.1 = localRadix fixed ε N)
    (hM : grid.commonModulus =
      w * localRadix fixed ε N ^ grid.lowerHeight fixed.reference.2.1)
    (hc : grid.retainedHeight + c = grid.lowerHeight fixed.reference.2.1)
    (hforeign : ∀ a, a ≠ fixed.reference.2.1 →
      ℓ ^ r * localBaseRadix fixed ε N a ^ grid.lowerHeight a ∣ grid.commonModulus)
    (hsize : (localRadix fixed ε N : ℝ) ^ 8 * (localRadix fixed ε N : ℝ) ^ c <
      ((ℓ ^ r : ℕ) : ℝ))
    (label : LocalLabel shape) (h : ℕ) (k l : ℤ)
    (hh2 : h ≤ grid.lowerHeight label.2.1)
    (hcase : (LocalNear grid label h ∧ l = 0 ∧ 1 ≤ |(k : ℝ)| ∧
        |(k : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 30) ∨
      (¬ LocalNear grid label h ∧ 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8 ∧
        1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8)) :
    k * ((grid.commonModulus / localBaseRadix fixed ε N label.2.1 ^ h : ℕ) : ℤ) +
        l * ((grid.commonModulus / grid.targetModulus : ℕ) : ℤ) ≠ 0 ∧
      (ℓ : ℝ) ^ padicValInt ℓ
          (k * ((grid.commonModulus / localBaseRadix fixed ε N label.2.1 ^ h : ℕ) : ℤ) +
            l * ((grid.commonModulus / grid.targetModulus : ℕ) : ℤ)) ≤
        2 * (localRadix fixed ε N : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) *
          (localRadix fixed ε N : ℝ) ^ c := by
  have hQpos : 0 < localRadix fixed ε N := by omega
  have hQR : (2 : ℝ) ≤ (localRadix fixed ε N : ℝ) := by exact_mod_cast hQ2
  have hQ1 : (1 : ℝ) ≤ (localRadix fixed ε N : ℝ) := by linarith
  -- the target quotient `M/T_* = w Q^c`
  have hT : grid.commonModulus / grid.targetModulus = w * localRadix fixed ε N ^ c := by
    unfold LocalGrid.targetModulus
    rw [hM, ← hc, pow_add, mul_comm (localRadix fixed ε N ^ grid.retainedHeight)
      (localRadix fixed ε N ^ c), ← mul_assoc]
    exact Nat.mul_div_cancel _ (pow_pos hQpos _)
  have hwZ : ¬ (ℓ : ℤ) ∣ (w : ℤ) := by
    intro hdiv; exact hw (Int.natCast_dvd_natCast.mp hdiv)
  have hw0 : (w : ℤ) ≠ 0 := by
    intro h0; apply hwZ; rw [h0]; exact dvd_zero _
  by_cases ha : label.2.1 = fixed.reference.2.1
  · -- the selected base: factor the unit `w`
    have hlab : label = fixed.reference := hlabel label ha
    have hhH : h ≤ grid.lowerHeight fixed.reference.2.1 := by rw [← ha]; exact hh2
    have hU : grid.commonModulus / localBaseRadix fixed ε N label.2.1 ^ h =
        w * localRadix fixed ε N ^ (grid.lowerHeight fixed.reference.2.1 - h) := by
      rw [ha, hQsel, hM]
      have : localRadix fixed ε N ^ grid.lowerHeight fixed.reference.2.1 =
          localRadix fixed ε N ^ (grid.lowerHeight fixed.reference.2.1 - h) *
            localRadix fixed ε N ^ h := by
        rw [← pow_add]; congr 1; omega
      rw [this, ← mul_assoc]
      exact Nat.mul_div_cancel _ (pow_pos hQpos _)
    rw [hU, hT]
    have hfactor : k * (((w * localRadix fixed ε N ^
          (grid.lowerHeight fixed.reference.2.1 - h) : ℕ) : ℤ)) +
        l * ((w * localRadix fixed ε N ^ c : ℕ) : ℤ) =
        (w : ℤ) * (k * ((localRadix fixed ε N : ℕ) : ℤ) ^
          (grid.lowerHeight fixed.reference.2.1 - h) +
          l * ((localRadix fixed ε N : ℕ) : ℤ) ^ c) := by
      push_cast; ring
    rw [hfactor]
    have hcase' : (l = 0 ∧ 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ ((localRadix fixed ε N : ℕ) : ℝ) ^ 30 ∧
          grid.lowerHeight fixed.reference.2.1 - h ≤ c + 8) ∨
        (1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ ((localRadix fixed ε N : ℕ) : ℝ) ^ 8 ∧
          1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ ((localRadix fixed ε N : ℕ) : ℝ) ^ 8 ∧
          (grid.lowerHeight fixed.reference.2.1 - h + 9 ≤ c ∨
            c + 9 ≤ grid.lowerHeight fixed.reference.2.1 - h)) := by
      rcases hcase with ⟨hnear, hl, hk1, hk2⟩ | ⟨hnot, hk1, hk2, hl1, hl2⟩
      · left
        refine ⟨hl, hk1, hk2, ?_⟩
        have := hnear.2
        rw [abs_le] at this
        omega
      · right
        refine ⟨hk1, hk2, hl1, hl2, ?_⟩
        have hfar : ¬ |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8 := by
          intro hd
          apply hnot
          refine ⟨?_, hd⟩
          rw [hlab, hretained]
          exact Finset.mem_singleton_self _
        rw [abs_le] at hfar
        omega
    have hQform : localRadix fixed ε N = shape.base fixed.reference.2.1 ^
        (Int.floor (ε * (Real.log N / Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat :=
      rfl
    have key := dil_key_star (ℓ := ℓ) (q := shape.base fixed.reference.2.1)
      (e := (Int.floor (ε * (Real.log N /
        Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat) hℓq
      (by rw [← hQform]; exact hQ2) k l (grid.lowerHeight fixed.reference.2.1 - h) c
      (by rw [← hQform]; exact hcase')
    rw [← hQform] at key
    obtain ⟨hne, hle⟩ := key
    refine ⟨mul_ne_zero hw0 hne, ?_⟩
    rw [dil_pow_padicValInt_mul hw0 hne, padicValInt.eq_zero_of_not_dvd hwZ, pow_zero, one_mul]
    exact hle
  · -- a foreign base: only mixed tests, and `R ∣ M/U'`
    have hnot : ¬ LocalNear grid label h := by
      intro hnear
      apply ha
      have := hnear.1
      rw [hretained, Finset.mem_singleton] at this
      rw [this]
    rcases hcase with ⟨hnear, _⟩ | ⟨_, hk1, hk2, hl1, hl2⟩
    · exact absurd hnear hnot
    obtain ⟨f, hf⟩ := hforeign label.2.1 ha
    have hQa : 0 < localBaseRadix fixed ε N label.2.1 := by
      unfold localBaseRadix
      exact pow_pos (by have := shape.base_ge_two label.2.1; omega) _
    have hU : grid.commonModulus / localBaseRadix fixed ε N label.2.1 ^ h =
        ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^ (grid.lowerHeight label.2.1 - h) * f) := by
      rw [hf]
      have : localBaseRadix fixed ε N label.2.1 ^ grid.lowerHeight label.2.1 =
          localBaseRadix fixed ε N label.2.1 ^ (grid.lowerHeight label.2.1 - h) *
            localBaseRadix fixed ε N label.2.1 ^ h := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      have : ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^ (grid.lowerHeight label.2.1 - h) *
            localBaseRadix fixed ε N label.2.1 ^ h) * f =
          ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^ (grid.lowerHeight label.2.1 - h) * f) *
            localBaseRadix fixed ε N label.2.1 ^ h := by ring
      rw [this]
      exact Nat.mul_div_cancel _ (pow_pos hQa _)
    rw [hU, hT]
    have hl0 : l ≠ 0 := by
      intro h0; rw [h0] at hl1; simp at hl1; linarith
    have hY : ((localRadix fixed ε N : ℕ) : ℤ) ^ c ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast hQpos.ne')
    have hxdvd : (ℓ : ℤ) ^ r ∣ k * ((ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^
        (grid.lowerHeight label.2.1 - h) * f) : ℕ) : ℤ) := by
      apply Dvd.dvd.mul_left
      push_cast
      exact Dvd.intro _ rfl
    have hlY : |((l * ((localRadix fixed ε N : ℕ) : ℤ) ^ c : ℤ) : ℝ)| ≤
        (localRadix fixed ε N : ℝ) ^ 8 * (localRadix fixed ε N : ℝ) ^ c := by
      push_cast
      rw [abs_mul, abs_pow, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right hl2 (by positivity)
    have hsize' : |((l * ((localRadix fixed ε N : ℕ) : ℤ) ^ c : ℤ) : ℝ)| <
        (ℓ : ℝ) ^ r := by
      have h2 := hsize
      push_cast at h2
      linarith
    have key := dil_key_foreign r _ l w (((localRadix fixed ε N : ℕ) : ℤ) ^ c) hxdvd hwZ hl0 hY
      hsize'
    have hform : k * ((ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^
          (grid.lowerHeight label.2.1 - h) * f) : ℕ) : ℤ) +
        l * ((w * localRadix fixed ε N ^ c : ℕ) : ℤ) =
        k * ((ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^
          (grid.lowerHeight label.2.1 - h) * f) : ℕ) : ℤ) +
          l * (w : ℤ) * ((localRadix fixed ε N : ℕ) : ℤ) ^ c := by
      push_cast; ring
    rw [hform]
    refine ⟨key.1, key.2.trans (hlY.trans ?_)⟩
    have h2 : (localRadix fixed ε N : ℝ) ^ 8 ≤
        (localRadix fixed ε N : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) :=
      pow_le_pow_right₀ hQ1 (by omega)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity :
      (0 : ℝ) ≤ (localRadix fixed ε N : ℝ) ^ c)
    have h4 : (0 : ℝ) ≤ (localRadix fixed ε N : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) *
        (localRadix fixed ε N : ℝ) ^ c := by positivity
    linarith

/-- A real bound `|k| ≤ n^e` for an integer `k` as an integer interval. -/
theorem dil_int_abs_le {k : ℤ} {n e : ℕ} (h : |(k : ℝ)| ≤ (n : ℝ) ^ e) :
    -((n ^ e : ℕ) : ℤ) ≤ k ∧ k ≤ ((n ^ e : ℕ) : ℤ) := by
  have h' : ((|k| : ℤ) : ℝ) ≤ (((n ^ e : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_abs]; push_cast; exact h
  exact abs_le.mp (by exact_mod_cast h')

/-- The number of integers in `[-n, n]`. -/
theorem dil_card_Icc_sym (n : ℕ) : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
  rw [Int.card_Icc]; omega

/-- Paper: `integer-fixed.tex`, test (iii) for the pure power: the event of all data
pairs and outer samples at which some lower test fails has mass at most `badBound/Q`, given the
valuation bound outside the exceptional outer samples and the final numerical inequality. -/
theorem dil_pure_slopeTests {shape : LocalShape} (fixed : LocalFixed shape) {ε N : ℝ}
    (grid : LocalGrid fixed ε N) (hretained : fixed.retained = {fixed.reference})
    (hlabel : ∀ label : LocalLabel shape, label.2.1 = fixed.reference.2.1 →
      label = fixed.reference)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓq : ℓ ∣ shape.base fixed.reference.2.1)
    (r w c Hmax : ℕ) (hw : ¬ ℓ ∣ w) (hQ2 : 2 ≤ localRadix fixed ε N)
    (hQsel : localBaseRadix fixed ε N fixed.reference.2.1 = localRadix fixed ε N)
    (hM : grid.commonModulus =
      w * localRadix fixed ε N ^ grid.lowerHeight fixed.reference.2.1)
    (hRM : ℓ ^ r ∣ grid.commonModulus)
    (hc : grid.retainedHeight + c = grid.lowerHeight fixed.reference.2.1)
    (hforeign : ∀ a, a ≠ fixed.reference.2.1 →
      ℓ ^ r * localBaseRadix fixed ε N a ^ grid.lowerHeight a ∣ grid.commonModulus)
    (hsize : (localRadix fixed ε N : ℝ) ^ 8 * (localRadix fixed ε N : ℝ) ^ c <
      ((ℓ ^ r : ℕ) : ℝ))
    (hHmax : ∀ a, grid.lowerHeight a ≤ Hmax)
    {K : ℕ} {X : ℝ} (hX : 0 < X) (hKX : (K : ℝ) ≤ X)
    (data : LocalData shape (K * ℓ ^ r))
    (hmass : ∀ index, data.mass index = (X * ((ℓ ^ r : ℕ) : ℝ))⁻¹)
    (V : Fin K → Fin (localOuterLength N) → ℤ)
    (slopes : LocalSlopes shape (K * ℓ ^ r) N)
    (hslopes : ∀ (i : Fin K) (u : Fin (ℓ ^ r)) x label,
      slopes (finProdFinEquiv (i, u)) x label =
        ((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) * (V i x : ℝ))
    (exc : Fin K → Fin (localOuterLength N) → Prop) (E BV : ℝ) (hE : 0 ≤ E) (hBV : 0 ≤ BV)
    (hexc : ∀ i, ((Finset.univ.filter (exc i)).card : ℝ) ≤ E)
    (hV : ∀ i x, ¬ exc i x → V i x ≠ 0 ∧ (ℓ : ℝ) ^ padicValInt ℓ (V i x) ≤ BV)
    (hZ : 1 ≤ localOuterLength N)
    (hfinal : E / (localOuterLength N : ℝ) +
        (17 * (2 * (localRadix fixed ε N : ℝ) ^ 30 + 1) +
          (Fintype.card (LocalLabel shape) : ℝ) * ((Hmax : ℝ) + 1) *
            (2 * (localRadix fixed ε N : ℝ) ^ 8 + 1) ^ 2) *
        (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ +
          6 * (BV * (2 * (localRadix fixed ε N : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) *
            (localRadix fixed ε N : ℝ) ^ c)) / ((ℓ ^ r : ℕ) : ℝ)) ≤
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
  -- the bound on the `ℓ_0`-parts of the tested numerators
  let Bc : ℝ := 2 * (localRadix fixed ε N : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) *
    (localRadix fixed ε N : ℝ) ^ c
  have hBc : 0 ≤ Bc := by positivity
  let Scard : ℝ := 17 * (2 * (localRadix fixed ε N : ℝ) ^ 30 + 1) +
    (Fintype.card (LocalLabel shape) : ℝ) * ((Hmax : ℝ) + 1) *
      (2 * (localRadix fixed ε N : ℝ) ^ 8 + 1) ^ 2
  let β : ℝ := Scard * (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ +
    6 * (BV * Bc) / ((ℓ ^ r : ℕ) : ℝ))
  have hβ : 0 ≤ β := mul_nonneg (by positivity) (add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hBV hBc)) hRR.le))
  refine (dil_event_mass_le (R := ℓ ^ r) hRpos hX hKX data hmass good _
    (fun index x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) exc E β hE hβ
    hZ hexc ?_).trans hfinal
  intro i x hx
  obtain ⟨hV0, hVle⟩ := hV i x hx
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
    V i x * (τ.2.2.1 * ((grid.commonModulus / localBaseRadix fixed ε N τ.1.2.1 ^ τ.2.1 : ℕ) : ℤ) +
      τ.2.2.2 * ((grid.commonModulus / grid.targetModulus : ℕ) : ℤ))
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
    have hph := fun k l : ℤ => dil_phase_eq hRpos (hUpos label.2.1 h) hTpos hRM
      (hUM label.2.1 h hh2) hTM u.val (V i x) k l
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
              (V i x : ℝ)) / (localBaseRadix fixed ε N label.2.1 : ℝ) ^ h =
            (k : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x : ℝ)) / ((localBaseRadix fixed ε N label.2.1 ^ h : ℕ) : ℝ) +
            ((0 : ℤ) : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x : ℝ)) / (grid.targetModulus : ℝ) := by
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
              (V i x : ℝ)) / (localBaseRadix fixed ε N label.2.1 : ℝ) ^ h +
            (l : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x : ℝ)) / (grid.targetModulus : ℝ) =
            (k : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x : ℝ)) / ((localBaseRadix fixed ε N label.2.1 ^ h : ℕ) : ℝ) +
            (l : ℝ) * (((grid.commonModulus / ℓ ^ r : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ) *
              (V i x : ℝ)) / (grid.targetModulus : ℝ) := by
          push_cast; ring
        rw [hz, heq] at hlt
        exact hlt
  -- the union bound
  let bad : Finset ℕ := (Finset.range (ℓ ^ r)).filter Pu
  have hunion := dil_union_u_count r S valid g δ ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ (BV * Bc)
    (fun τ _ hv => by
      obtain ⟨hne, _⟩ := dil_pure_key fixed grid hretained hlabel hℓq r w c hw hQ2 hQsel hM hc
        hforeign hsize τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 hv.1 hv.2
      exact mul_ne_zero hV0 hne)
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
    (by positivity)
    (fun τ _ hv => by
      obtain ⟨hne, hle⟩ := dil_pure_key fixed grid hretained hlabel hℓq r w c hw hQ2 hQsel hM hc
        hforeign hsize τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 hv.1 hv.2
      change (ℓ : ℝ) ^ padicValInt ℓ (V i x * _) ≤ BV * Bc
      rw [dil_pow_padicValInt_mul hV0 hne]
      exact mul_le_mul hVle hle (by positivity) hBV)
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
    _ ≤ S.card * (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ * ((ℓ ^ r : ℕ) : ℝ) +
          6 * (BV * Bc)) := hunion
    _ ≤ Scard * (12 * ((localRadix fixed ε N : ℝ) ^ 40)⁻¹ * ((ℓ ^ r : ℕ) : ℝ) +
          6 * (BV * Bc)) := mul_le_mul_of_nonneg_right hcardS (by positivity)
    _ = β * ((ℓ ^ r : ℕ) : ℝ) := by
        have hR0 : ((ℓ ^ r : ℕ) : ℝ) ≠ 0 := hRR.ne'
        simp only [β]
        field_simp

end GelfondSarnak.AutomaticOrbits
