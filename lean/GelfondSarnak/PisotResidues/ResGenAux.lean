import GelfondSarnak.PisotResidues.ResGenPiece
import GelfondSarnak.PisotResidues.Statements
import GelfondSarnak.PisotNumeration.CFPrmAssembly

/-!
# Auxiliary estimates for the formula (c:pisot-resonance-formula)

* `rg_exists_min`: a positive lower bound of finitely many positive numbers;
* `rg_shiftPoly`: `P(· + j)` is integer valued of the same degree and leading coefficient;
* `rg_T_bound`: the common-torus modulus `T = s!C_{β,c}D₀N_β^R` is `≤ H^{C_T}`, `H = β^w`;
* `rg_resW_le`, `rg_resW_ge`: `H = β^w`, `w = ⌊ε log_β X⌋`, satisfies `X^ε/β < H ≤ X^ε`;
* `rg_classProb_le`: the class probabilities lie in `[0, 1]`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration MeasureTheory Finset Polynomial

/-- A positive lower bound of finitely many positive numbers. -/
theorem rg_exists_min (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ j ∈ S, 0 < f j) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ j ∈ S, c ≤ f j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert j S hj ih =>
    obtain ⟨c, hc, hc1, hcS⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min c (f j), lt_min hc (hf j (Finset.mem_insert_self j S)),
      (min_le_left _ _).trans hc1, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcS i hi)

/-- `P(· + j)`. -/
def rgShift (P : Polynomial ℚ) (j : ℕ) : Polynomial ℚ := P.comp (X + C (j : ℚ))

theorem rg_shift_eval (P : Polynomial ℚ) (j n : ℕ) :
    (rgShift P j).eval (n : ℚ) = P.eval ((n + j : ℕ) : ℚ) := by
  simp [rgShift, eval_comp]

theorem rg_shift_intEval (P : Polynomial ℚ) (j n : ℕ) :
    intEval (rgShift P j) n = intEval P (n + j) := by
  unfold intEval
  rw [rg_shift_eval]

theorem rg_shift_intValued {P : Polynomial ℚ} (hP : IntegerValued P) (j : ℕ) :
    IntegerValued (rgShift P j) := fun n => by
  rw [rg_shift_eval]
  exact hP (n + j)

theorem rg_shift_natDegree (P : Polynomial ℚ) (j : ℕ) :
    (rgShift P j).natDegree = P.natDegree := by
  unfold rgShift
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem rg_shift_leading (P : Polynomial ℚ) (j : ℕ) :
    (rgShift P j).leadingCoeff = P.leadingCoeff := by
  unfold rgShift
  rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero), leadingCoeff_X_add_C,
    one_pow, mul_one]

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The common-torus modulus is polynomial in `H = β^w`. -/
theorem rg_T_bound (hP : IsPisot β) (s D₀ Cβc : ℕ) (hD₀ : 0 < D₀) (hC : 0 < Cβc) :
    ∃ CT : ℕ, ∀ w : ℕ, 1 ≤ w →
      ((resT β s D₀ Cβc (cTermR β s w) : ℕ) : ℝ) ≤ (β ^ w) ^ CT := by
  have hβ : 1 < β := hP.2.1
  have hN : 1 ≤ cTermNβ β := cfprmNβ_pos hP
  set K₀ : ℕ := s.factorial * Cβc * D₀ * cTermNβ β ^ (cTermA3 β s + 1) with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have h1 := Nat.factorial_pos s
    have h2 : 1 ≤ cTermNβ β ^ (cTermA3 β s + 1) := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ s.factorial * Cβc * D₀ := Nat.mul_pos (Nat.mul_pos h1 hC) hD₀
    calc 1 ≤ s.factorial * Cβc * D₀ * 1 := by omega
      _ ≤ K₀ := Nat.mul_le_mul_left _ h2
  obtain ⟨CT, hCT⟩ := pow_unbounded_of_one_lt (K₀ : ℝ) hβ
  refine ⟨CT, fun w hw => ?_⟩
  have hT : resT β s D₀ Cβc (cTermR β s w) ≤ K₀ ^ w := by
    unfold resT resM cTermR
    rw [hK₀, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (cTermA3 β s + 1) w, pow_mul]
    have e1 : s.factorial ≤ s.factorial ^ w := Nat.le_self_pow (by omega) _
    have e2 : Cβc ≤ Cβc ^ w := Nat.le_self_pow (by omega) _
    have e3 : D₀ ≤ D₀ ^ w := Nat.le_self_pow (by omega) _
    have e4 : (cTermNβ β ^ (cTermA3 β s + 1)) ^ w = (cTermNβ β ^ w) ^ (cTermA3 β s + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [← e4]
    calc s.factorial * (Cβc * D₀ * (cTermNβ β ^ (cTermA3 β s + 1)) ^ w)
        = s.factorial * Cβc * D₀ * (cTermNβ β ^ (cTermA3 β s + 1)) ^ w := by ring
      _ ≤ s.factorial ^ w * Cβc ^ w * D₀ ^ w * (cTermNβ β ^ (cTermA3 β s + 1)) ^ w := by
          gcongr
  calc ((resT β s D₀ Cβc (cTermR β s w) : ℕ) : ℝ) ≤ ((K₀ ^ w : ℕ) : ℝ) := by exact_mod_cast hT
    _ = (K₀ : ℝ) ^ w := by push_cast; ring
    _ ≤ (β ^ CT) ^ w := pow_le_pow_left₀ (by positivity) hCT.le w
    _ = (β ^ w) ^ CT := by rw [← pow_mul, ← pow_mul, mul_comm]

omit [Fact (IsIntegral ℤ β)] in
/-- `H = β^w ≤ X^ε` for `w = ⌊ε log_β X⌋`. -/
theorem rg_resW_le (hβ : 1 < β) {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    β ^ resW β ε X ≤ X ^ ε := by
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ ε * Real.logb β X := mul_nonneg hε.le (Real.logb_nonneg hβ hX)
  have h1 : (resW β ε X : ℝ) ≤ ε * Real.logb β X := Nat.floor_le hlog
  calc β ^ resW β ε X = β ^ ((resW β ε X : ℕ) : ℝ) := (Real.rpow_natCast β _).symm
    _ ≤ β ^ (ε * Real.logb β X) := Real.rpow_le_rpow_of_exponent_le hβ.le h1
    _ = X ^ ε := by
        rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hβ.ne' hX0]

omit [Fact (IsIntegral ℤ β)] in
/-- `X^ε < β^{w+1}` for `w = ⌊ε log_β X⌋`. -/
theorem rg_resW_ge (hβ : 1 < β) {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    X ^ ε < β ^ (resW β ε X + 1) := by
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ ε * Real.logb β X := mul_nonneg hε.le (Real.logb_nonneg hβ hX)
  have h1 : ε * Real.logb β X < (resW β ε X : ℝ) + 1 := Nat.lt_floor_add_one _
  calc X ^ ε = β ^ (ε * Real.logb β X) := by
        rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hβ.ne' hX0]
    _ < β ^ (((resW β ε X + 1 : ℕ) : ℝ)) := by
        apply Real.rpow_lt_rpow_of_exponent_lt hβ
        push_cast
        exact h1
    _ = β ^ (resW β ε X + 1) := Real.rpow_natCast β _

theorem rg_cube_volume (ι : Type) [Fintype ι] : volume (cTermCube ι) = 1 := by
  unfold cTermCube
  rw [volume_pi_pi]
  simp

/-- The class probabilities lie in `[0, 1]`. -/
theorem rg_classProb_le (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w u : ℕ) :
    0 ≤ resClassProb Rd Cβc a U P S b g tgt w u ∧ resClassProb Rd Cβc a U P S b g tgt w u ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold resClassProb
  have h : volume {t | t ∈ cTermCube (Fin P.natDegree × Fin (dimP β - 1)) ∧
      ∀ j ∈ S, ((Rd.read P.natDegree w
        (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val : ℤ) ≡ tgt j
      [ZMOD g]} ≤ 1 := by
    calc _ ≤ volume (cTermCube (Fin P.natDegree × Fin (dimP β - 1))) :=
          measure_mono fun t ht => ht.1
      _ = 1 := rg_cube_volume _
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa using h'

end GelfondSarnak.PisotResidues
