import GelfondSarnak.Automata.TwoSlopes

/-!
# `b:two-slopes` on the grid: Cauchy–Schwarz to the full cube

Paper, Appendix B, proof of Lemma `b:two-slopes`, first sentence: "Cauchy–Schwarz in the
increments bounds `𝒜(B)²` by the full `a`-dimensional cube average, adding an independent
difference between the two base points." On the grid `ZMod Q` with normalized counting measure the
full cube average is the finite average `gridCubeAverage` over `(u₂, u₀, u₁) ∈ (ZMod Q)³`.

* `integral_doubledFunctionCube_grid`: the doubled cube integral is the finite average;
* `functionWindowCorrelation_grid_sq_le`: `𝒜(B)² ≤ Re(cube average)` for `‖B‖ ≤ 1`;
* `twoSlopeTable`: the pair table of `b:two-slopes` (slope `c`, centred, offset `0`; slope `d`,
  offset `β`);
* `TwoSlopesCubeGrid` (the statement after the first sentence of the proof) and
  `twoSlopesGrid_of_cube`: `TwoSlopesGrid` from the cube bound.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open MeasureTheory

/-- The full cube average on the grid: `Q^{-3}∑_{u₂,u₀,u₁}∏_{ω ⊆ {0,1}} C^{|ω|}f(u₀ + ω·(u₁,u₂))`
(the coordinate order of `doubledFunctionCube`). -/
def gridCubeAverage {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ) : ℂ :=
  ((Q : ℂ) ^ 3)⁻¹ *
    ∑ p : (Fin 1 → ZMod Q) × (ZMod Q × ZMod Q), doubledFunctionCube (n := 1) f p

theorem gridHaarMeasure_real_singleton (Q : ℕ) [NeZero Q] (x : ZMod Q) :
    (gridHaarMeasure Q).real {x} = (Q : ℝ)⁻¹ := by
  have h := integral_gridHaarMeasure Q (fun y => if y = x then (1 : ℂ) else 0)
  have hl : (∫ y, (if y = x then (1 : ℂ) else 0) ∂gridHaarMeasure Q) =
      ((gridHaarMeasure Q).real {x} : ℂ) := by
    rw [show (fun y : ZMod Q => if y = x then (1 : ℂ) else 0) =
      Set.indicator {x} (fun _ => (1 : ℂ)) by
        funext y; by_cases hy : y = x <;> simp [hy]]
    rw [integral_indicator (measurableSet_singleton x), setIntegral_const]
    simp
  rw [hl] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one] at h
  have h' : (((gridHaarMeasure Q).real {x} : ℝ) : ℂ) = (((Q : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [h]; push_cast; rfl
  exact_mod_cast h'

theorem pi_gridHaarMeasure_real_singleton (Q : ℕ) [NeZero Q] (z : Fin 1 → ZMod Q) :
    (Measure.pi fun _ : Fin 1 => gridHaarMeasure Q).real {z} = (Q : ℝ)⁻¹ := by
  rw [measureReal_def, show ({z} : Set (Fin 1 → ZMod Q)) = Set.univ.pi fun i => {z i} by
    ext y; simp [funext_iff, Fin.forall_fin_one], Measure.pi_pi]
  rw [Fin.prod_univ_one, ← measureReal_def, gridHaarMeasure_real_singleton]

/-- The doubled cube integral on the grid is the finite cube average. -/
theorem integral_doubledFunctionCube_grid {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ) :
    (∫ p, doubledFunctionCube (n := 1) f p
      ∂((Measure.pi fun _ : Fin 1 => gridHaarMeasure Q).prod
        ((gridHaarMeasure Q).prod (gridHaarMeasure Q)))) = gridCubeAverage f := by
  rw [integral_fintype]
  unfold gridCubeAverage
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : ({p} : Set ((Fin 1 → ZMod Q) × (ZMod Q × ZMod Q))) =
      {p.1} ×ˢ ({p.2.1} ×ˢ {p.2.2}) := by
    ext y; simp [Prod.ext_iff]
  rw [measureReal_def, hs, Measure.prod_prod, Measure.prod_prod]
  have h1 := pi_gridHaarMeasure_real_singleton Q p.1
  have h2 := gridHaarMeasure_real_singleton Q p.2.1
  have h3 := gridHaarMeasure_real_singleton Q p.2.2
  rw [measureReal_def] at h1 h2 h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, h1, h2, h3, Complex.real_smul]
  push_cast
  ring
  exact Integrable.of_finite

/-- Paper, proof of `b:two-slopes`, first sentence (grid, cube dimension two): Cauchy–Schwarz
in the increments, `𝒜(B)² ≤ Re(full cube average)`. -/
theorem functionWindowCorrelation_grid_sq_le {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    functionWindowCorrelation (gridHaarMeasure Q) f 1 ^ 2 ≤ (gridCubeAverage f).re := by
  let _ : MeasurableAdd (ZMod Q) :=
    ⟨fun _ => measurable_of_countable _, fun _ => measurable_of_countable _⟩
  let _ : MeasurableAdd₂ (ZMod Q) := ⟨measurable_of_countable _⟩
  have h := functionWindowCorrelation_sq_le (n := 1) (gridHaarMeasure Q) f
    (measurable_of_countable _) hf
  rwa [integral_doubledFunctionCube_grid] at h

variable {q : ℕ} (hq : 2 ≤ q) {S : Type} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- The pair table of `b:two-slopes` on the grid: a centred entry at slope `c` (offset zero)
times an entry at slope `d` and offset `β`. -/
def twoSlopeTable (c d length : ℕ) [NeZero (q ^ length)] (centered : Bool) (parity : ℕ)
    (incoming outgoing incoming' outgoing' : Automaton.ImageState (S := S))
    (β : ZMod (q ^ length)) (x : ZMod (q ^ length)) : ℂ :=
  (M.resetFrame (by omega)).windowEntryTable hq true 0 incoming outgoing
      length ((c : ZMod (q ^ length)) * x).val *
    (M.resetFrame (by omega)).windowEntryTable hq centered parity
      incoming' outgoing' length ((d : ZMod (q ^ length)) * x + β).val

theorem norm_twoSlopeTable_le_one (c d length : ℕ) [NeZero (q ^ length)] (centered : Bool)
    (parity : ℕ) (incoming outgoing incoming' outgoing' : Automaton.ImageState (S := S))
    (β x : ZMod (q ^ length)) :
    ‖twoSlopeTable hq M c d length centered parity incoming outgoing incoming' outgoing' β x‖ ≤
      1 := by
  unfold twoSlopeTable
  rw [norm_mul]
  have h1 := (M.resetFrame (by omega)).norm_windowEntryTable_le_one hq true 0 incoming outgoing
    length ((c : ZMod (q ^ length)) * x).val
  have h2 := (M.resetFrame (by omega)).norm_windowEntryTable_le_one hq centered parity incoming'
    outgoing' length ((d : ZMod (q ^ length)) * x + β).val
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The cube form of `TwoSlopesBound`: the real part of the full cube average of the pair table
is at most `C Q^{-ζ}`. -/
def TwoSlopesCubeBound (c d : ℕ) (ζ C : ℝ) : Prop :=
  ∀ (length : ℕ) [NeZero (q ^ length)] (centered : Bool) (parity : ℕ)
    (incoming outgoing incoming' outgoing' : Automaton.ImageState (S := S)),
    M.HasImageHistory incoming → M.HasImageHistory incoming' →
    ∀ β : ZMod (q ^ length),
      (gridCubeAverage (twoSlopeTable hq M c d length centered parity incoming outgoing
        incoming' outgoing' β)).re ≤ C * ((q : ℝ) ^ length) ^ (-ζ)

/-- From the cube bound with exponent `2ζ` to `TwoSlopesBound` with exponent `ζ`. -/
theorem twoSlopesBound_of_cubeBound {c d : ℕ} {ζ C : ℝ} (hC : 0 ≤ C)
    (h : TwoSlopesCubeBound hq M c d (2 * ζ) C) :
    TwoSlopesBound hq M c d ζ (Real.sqrt C) := by
  intro length _ centered parity incoming outgoing incoming' outgoing' h₁ h₂ β
  have hsq := functionWindowCorrelation_grid_sq_le _
    (norm_twoSlopeTable_le_one hq M c d length centered parity incoming outgoing incoming'
      outgoing' β)
  have hb := h length centered parity incoming outgoing incoming' outgoing' h₁ h₂ β
  have hnn := functionWindowCorrelation_nonneg (gridHaarMeasure (q ^ length))
    (twoSlopeTable hq M c d length centered parity incoming outgoing incoming' outgoing' β) 1
  have hQ : (0 : ℝ) < (q : ℝ) ^ length := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have e : C * ((q : ℝ) ^ length) ^ (-(2 * ζ)) = (Real.sqrt C * ((q : ℝ) ^ length) ^ (-ζ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC, ← Real.rpow_natCast (((q : ℝ) ^ length) ^ (-ζ)) 2,
      ← Real.rpow_mul hQ.le]
    congr 2
    push_cast
    ring
  rw [e] at hb
  have h2 := hsq.trans hb
  have hr : 0 ≤ Real.sqrt C * ((q : ℝ) ^ length) ^ (-ζ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hQ.le _)
  exact (pow_le_pow_iff_left₀ hnn hr two_ne_zero).1 h2

end

/-- Paper, Lemma `b:two-slopes` after the Cauchy–Schwarz step (grid, cube dimension two, two
slopes): the form of `TwoSlopesGrid` for the full cube average. Proved as
`twoSlopesCubeGrid_holds` in `Automata/SlopeBlockGapProof.lean`. -/
def TwoSlopesCubeGrid : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S : Type) [Fintype S] [DecidableEq S] (M : Automaton q S),
    ∃ p₀ : ℕ, ∀ c d : ℕ, d < c → 1 ≤ d → Nat.Coprime c q → Nat.Coprime d q →
      Nat.Coprime c d → (∀ l : ℕ, l.Prime → l ∣ c → p₀ < l) →
      ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧ TwoSlopesCubeBound hq M c d ζ C

/-- Paper, proof of `b:two-slopes`, first sentence: `TwoSlopesGrid` from the full cube
bound (Cauchy–Schwarz in the increments). -/
theorem twoSlopesGrid_of_cube (h : TwoSlopesCubeGrid) : TwoSlopesGrid := by
  intro q hq S _ _ M
  obtain ⟨p₀, hp₀⟩ := h q hq S M
  refine ⟨p₀, fun c d hdc hd hcq hdq hcd hfac => ?_⟩
  obtain ⟨ζ, C, hζ, hC, hb⟩ := hp₀ c d hdc hd hcq hdq hcd hfac
  refine ⟨ζ / 2, Real.sqrt C, half_pos hζ, Real.sqrt_nonneg _, ?_⟩
  refine twoSlopesBound_of_cubeBound hq M hC ?_
  rw [show 2 * (ζ / 2) = ζ by ring]
  exact hb

end GelfondSarnak.Automata
