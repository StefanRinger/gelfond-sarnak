import GelfondSarnak.AutomaticOrbits.TwoReadoutValues
import GelfondSarnak.AutomaticOrbits.TwoReadoutStrongAffine
import GelfondSarnak.Local.UpperCellTwistSupport
import GelfondSarnak.Local.UpperCellSelectedTwist

/-!
# Upper elimination for the two readouts of one model

Paper, `integer-fixed.tex` ("Changes to local elimination for two readouts", upper
elimination): "One direction is drawn for the product of the two readouts of a discarded label,
with the law of the model slope `v`. For `e ∈ {c,d}` the true affine part has slope `ev`, the
draw returns `‖b e v‖ ≤ e ‖b v‖`, the tolerance is `max(2emQ_aQ^{-2}, Q_a^{-1})` and the
perturbation is `e` times the model perturbation."

The population step `two_population_twist_list` applies the generic step
`Local.upper_cell_population_elimination_twist_support` to the readout family indexed by
`κ × Fin 2` (window, readout): the readout `(j,e)` has the phase `e·φ_j + σ_{j,e}`, the slope
`e·v`, the perturbation `e·g`, the monomial count `e·m` and the direction of `(copy, j)`.
`two_population_selected_twist` uses the unchanged model laws
(`Local.upperPopulationLawFamily`, `Local.allocatedUpperDirection`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Local

/-- The readout support: the model law returns `‖b v‖ ≤ 2m/Q^2`, hence `‖b e v‖ ≤ 2em/Q^2`. -/
theorem circleNorm_mul_multiplier_le {b v : ℝ} {m Q : ℝ} (e : ℕ)
    (h : circleNorm (b * v) ≤ 2 * m / Q ^ 2) :
    circleNorm (b * ((e : ℝ) * v)) ≤ 2 * ((e : ℝ) * m) / Q ^ 2 := by
  have h1 := circleNorm_nat_mul_le e (b * v)
  rw [show (e : ℝ) * (b * v) = b * ((e : ℝ) * v) by ring] at h1
  calc _ ≤ (e : ℝ) * circleNorm (b * v) := h1
    _ ≤ (e : ℝ) * (2 * m / Q ^ 2) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg e)
    _ = _ := by ring

/-- Paper, `integer-fixed.tex`: one upper stage for the two readouts of an actual
population, for an arbitrary nonempty list of draw laws. The draw of `(copy, j)` serves both
readouts of `j`; the support hypothesis is the model support `‖b v‖ ≤ 2m/Q^2`; the model
perturbation is at most `Q^{-20}` and `c ≤ Q^{10}`. The error is the pair error of
every readout `(j,e)`, with the monomial count `e·m`. -/
theorem two_population_twist_list {κ ι : Type*} [Fintype ι] {vars degree B Q : ℕ}
    (length : Fin vars → ℕ) (hpos : ∀ j, 0 < length j)
    (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copies : ι → UpperCopy) (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ)
    (Qa base : κ → ℕ) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ) (phase : κ → ℤ → ℝ)
    (hQretained : ∀ j ∈ remainingUpperWindows windows owner (stage + 1), 0 < Qa j)
    (hbound : ∀ j ∈ remainingUpperWindows windows owner (stage + 1),
      ∀ v, v < Qa j → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (hunit : ∀ j ∈ assignedUpperWindows windows owner stage,
      ∀ v, v < Qa j → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1)
    (hQ : 4 ≤ Q) (hB : 0 < B) (hL : Q ^ 6 * B ≤ length current) (hdegree : 1 ≤ degree)
    (laws : List (FiniteLaw (Fin B))) (hne : laws ≠ [])
    (twist : Polynomial ℝ) (htwist : twist.natDegree < laws.length)
    (hmargin : (laws.length + 1) * B ≤ length current)
    (m : ι × κ → ℕ)
    (c₀ v : ι × κ → UpperUniformPool length → ℝ)
    (g : ι × κ → UpperUniformPool length → Polynomial ℝ)
    (hQa : ∀ j ∈ assignedUpperWindows windows owner stage, 4 ≤ Qa j)
    (hsmall : ∀ j ∈ assignedUpperWindows windows owner stage, Qa j ≤ Q)
    (hlarge : ∀ j ∈ assignedUpperWindows windows owner stage, Q ≤ base j * Qa j)
    (hsize : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      2 * (c * m pair) + base pair.2 ≤ Q)
    (hcQ : (c : ℝ) ≤ (Q : ℝ) ^ 10)
    (hgdeg : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x, (g pair x).natDegree ≤ degree)
    (hform : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x (y : ℤ), |(y : ℝ)| ≤ 3 * length current → ∃ n : ℤ,
        phase pair.2 ((state.fix current 0).eval (upperPoolInput length x) +
            state.coefficient current * y + (copies pair.1).offset) =
          c₀ pair x + v pair x * (y : ℝ) + (g pair x).eval (y : ℝ) + n)
    (hg : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x (y : ℝ), |y| ≤ 3 * length current → |(g pair x).eval y| ≤ 1 / (Q : ℝ) ^ 20)
    (direction : ι × κ → Fin laws.length)
    (hsupport : ∀ draw : DrawSamples B laws.length, (drawProductLaw laws).weight draw ≠ 0 →
      ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x : UpperUniformPool length,
        circleNorm ((drawVector draw (direction pair) : ℝ) * v pair x) ≤
          2 * (m pair : ℝ) / (Q : ℝ) ^ 2) :
    ‖(upperUniformLaw length hpos).complex (fun x =>
      e (twist.eval (state.eval (upperPoolInput length x) : ℝ)) *
        upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage,
          twoReadoutWindow Qa c d tableC tableD shiftC shiftD phase j z)
          (state.eval (upperPoolInput length x)))‖ ^ (2 ^ laws.length) ≤
      (drawProductLaw laws).real (fun draw => (upperUniformLaw length hpos).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          upperCopyProduct (expandedUpperCopies copies (state.coefficient current) (drawVector draw))
            (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1),
              twoReadoutWindow Qa c d tableC tableD shiftC shiftD phase j z)
            ((state.fix current ((y current).val : ℤ)).eval (upperPoolInput length x)))‖)) +
      (∑ pair ∈ (Finset.univ : Finset ι).product
          (assignedUpperWindows windows owner stage ×ˢ (Finset.univ : Finset (Fin 2))),
        (2 : ℝ) ^ (laws.length - 1) *
          (160 * ((degree : ℝ) + 1) *
            (2 * (twoReadoutMultiplier c d pair.2.2 * m (pair.1, pair.2.1)) + base pair.2.1) / Q)) +
      vdError laws.length B (length current) := by
  cases laws with
  | nil => exact False.elim (hne rfl)
  | cons p ps =>
  -- the readout family indexed by `κ × Fin 2`
  let windows2 := windows ×ˢ (Finset.univ : Finset (Fin 2))
  let owner2 : κ × Fin 2 → ℕ := fun j => owner j.1
  let Qa2 : κ × Fin 2 → ℕ := fun j => Qa j.1
  let base2 : κ × Fin 2 → ℕ := fun j => base j.1
  let table2 := twoReadoutTable tableC tableD
  let phase2 := twoReadoutPhase c d shiftC shiftD phase
  let mult (j : κ × Fin 2) : ℕ := twoReadoutMultiplier c d j.2
  let m2 : ι × (κ × Fin 2) → ℕ := fun pair => mult pair.2 * m (pair.1, pair.2.1)
  let c2 : ι × (κ × Fin 2) → UpperUniformPool length → ℝ := fun pair x =>
    (mult pair.2 : ℝ) * c₀ (pair.1, pair.2.1) x + twoReadoutShift shiftC shiftD pair.2
  let v2 : ι × (κ × Fin 2) → UpperUniformPool length → ℝ := fun pair x =>
    (mult pair.2 : ℝ) * v (pair.1, pair.2.1) x
  let g2 : ι × (κ × Fin 2) → UpperUniformPool length → Polynomial ℝ := fun pair x =>
    Polynomial.C (mult pair.2 : ℝ) * g (pair.1, pair.2.1) x
  let direction2 : ι × (κ × Fin 2) → Fin (p :: ps).length := fun pair =>
    direction (pair.1, pair.2.1)
  have hrem (n : ℕ) : remainingUpperWindows windows2 owner2 n =
      remainingUpperWindows windows owner n ×ˢ (Finset.univ : Finset (Fin 2)) :=
    remainingUpperWindows_two windows owner n
  have hass : assignedUpperWindows windows2 owner2 stage =
      assignedUpperWindows windows owner stage ×ˢ (Finset.univ : Finset (Fin 2)) :=
    assignedUpperWindows_two windows owner stage
  have hmem (pair : ι × (κ × Fin 2))
      (hp : pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows2 owner2 stage)) :
      (pair.1, pair.2.1) ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage) := by
    rw [hass] at hp
    exact Finset.mem_product.2 ⟨Finset.mem_univ _,
      (Finset.mem_product.1 (Finset.mem_product.1 hp).2).1⟩
  have hmemw (j : κ × Fin 2) (hj : j ∈ assignedUpperWindows windows2 owner2 stage) :
      j.1 ∈ assignedUpperWindows windows owner stage := by
    rw [hass] at hj
    exact (Finset.mem_product.1 hj).1
  have hmultle (j : κ × Fin 2) : (mult j : ℝ) ≤ c := by
    exact_mod_cast twoReadoutMultiplier_le hdc j.2
  have hmultpos (j : κ × Fin 2) : (1 : ℝ) ≤ mult j := by
    exact_mod_cast twoReadoutMultiplier_pos hd hdc j.2
  have hstep := upper_cell_population_elimination_twist_support (κ := κ × Fin 2) length hpos
    state current copies windows2 owner2 stage Qa2 base2 table2 phase2
    (by
      intro j hj
      rw [hrem] at hj
      exact hQretained j.1 (Finset.mem_product.1 hj).1)
    (by
      intro j hj
      rw [hrem] at hj
      exact twoReadoutTable_bound Qa tableC tableD j.1
        (hbound j.1 (Finset.mem_product.1 hj).1) j.2)
    (by
      intro j hj
      exact twoReadoutTable_unit Qa tableC tableD j.1 (hunit j.1 (hmemw j hj)) j.2)
    hQ hB hL hdegree p ps twist htwist hmargin m2 c2 v2 g2
    (fun j hj => hQa j.1 (hmemw j hj)) (fun j hj => hsmall j.1 (hmemw j hj))
    (fun j hj => hlarge j.1 (hmemw j hj))
    (by
      intro pair hp
      have h : 2 * (c * m (pair.1, pair.2.1)) + base pair.2.1 ≤ Q := hsize _ (hmem pair hp)
      have hle : mult pair.2 * m (pair.1, pair.2.1) ≤ c * m (pair.1, pair.2.1) :=
        Nat.mul_le_mul_right _ (twoReadoutMultiplier_le hdc pair.2.2)
      change 2 * (mult pair.2 * m (pair.1, pair.2.1)) + base pair.2.1 ≤ Q
      omega)
    (by
      intro pair hp x
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hgdeg _ (hmem pair hp) x))
    (by
      intro pair hp x y hy
      obtain ⟨n, hn⟩ := hform _ (hmem pair hp) x y hy
      refine ⟨(mult pair.2 : ℤ) * n, ?_⟩
      have h := twoReadoutPhase_affine c d shiftC shiftD phase pair.2
        ((state.fix current 0).eval (upperPoolInput length x) + state.coefficient current * y +
          (copies pair.1).offset) (c₀ (pair.1, pair.2.1) x) (v (pair.1, pair.2.1) x) (y : ℝ)
        (g (pair.1, pair.2.1) x) n hn
      change phase2 pair.2 _ = c2 pair x + v2 pair x * (y : ℝ) + (g2 pair x).eval (y : ℝ) +
        (((mult pair.2 : ℤ) * n : ℤ) : ℝ)
      rw [show phase2 pair.2 = twoReadoutPhase c d shiftC shiftD phase pair.2 from rfl, h])
    (by
      intro pair hp x y hy
      have h := hg _ (hmem pair hp) x y hy
      change |(Polynomial.C (mult pair.2 : ℝ) * g (pair.1, pair.2.1) x).eval y| ≤ _
      rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hQr : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
      calc (mult pair.2 : ℝ) * |(g (pair.1, pair.2.1) x).eval y| ≤
            (c : ℝ) * (1 / (Q : ℝ) ^ 20) :=
          mul_le_mul (hmultle pair.2) h (abs_nonneg _) (Nat.cast_nonneg c)
        _ ≤ (Q : ℝ) ^ 10 * (1 / (Q : ℝ) ^ 20) :=
          mul_le_mul_of_nonneg_right hcQ (by positivity)
        _ = 1 / (Q : ℝ) ^ 10 := by
          field_simp)
    direction2
    (by
      intro draw hdraw pair hp x
      have h := hsupport draw hdraw _ (hmem pair hp) x
      have h2 := circleNorm_mul_multiplier_le (mult pair.2) h
      change circleNorm ((drawVector draw (direction (pair.1, pair.2.1)) : ℝ) *
        ((mult pair.2 : ℝ) * v (pair.1, pair.2.1) x)) ≤ 2 * ((m2 pair : ℕ) : ℝ) / (Q : ℝ) ^ 2
      simpa only [m2, Nat.cast_mul] using h2)
  -- rewrite the readout family products as two-readout window products
  have hprod (n : ℕ) (z : ℤ) :
      ∏ j ∈ remainingUpperWindows windows2 owner2 n,
          upperOriginalCellWindow Qa2 table2 phase2 j z =
        ∏ j ∈ remainingUpperWindows windows owner n,
          twoReadoutWindow Qa c d tableC tableD shiftC shiftD phase j z := by
    rw [hrem, prod_twoReadoutWindow]
  simp only [hprod] at hstep
  rw [hass] at hstep
  simpa only [m2, base2, mult, Nat.cast_mul] using hstep

/-- Paper, `integer-fixed.tex`: the actual model laws (`upperPopulationLawFamily` on
the model slopes, `allocatedUpperDirection`) advance the two-readout population by one stage.
The family, allocation, future inputs and `List.ofFn` law are those of the model; the model
affine form has perturbation at most `Q^{-20}` (`UpperPolynomialAffineAt20`). -/
theorem two_population_selected_twist {κ ι : Type*} [Fintype ι] {vars degree B Q a : ℕ}
    (length : Fin vars → ℕ) (hpos : ∀ j, 0 < length j)
    (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copies : ι → UpperCopy) (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ)
    (Qa base : κ → ℕ) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c)
    (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ)
    (hQretained : ∀ j ∈ remainingUpperWindows windows owner (stage + 1), 0 < Qa j)
    (hbound : ∀ j ∈ remainingUpperWindows windows owner (stage + 1),
      ∀ v, v < Qa j → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (hunit : ∀ j ∈ assignedUpperWindows windows owner stage,
      ∀ v, v < Qa j → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1)
    (P : κ → Polynomial ℝ) (hP : ∀ j, (P j).natDegree ≤ degree) (M : κ → ℝ)
    (hQ : 4 ≤ Q) (hB : 0 < B) (hL : Q ^ 6 * B ≤ length current) (hdegree : 1 ≤ degree)
    (twist : Polynomial ℝ) (htwist : twist.natDegree < a)
    (ha : 0 < a)
    (hcard : ((Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)).card ≤ a)
    (hmargin : (a + 1) * B ≤ length current) (U : ℝ) (hU : 1 ≤ U)
    (hfuture : ∀ j, (state.fix current 0).coefficient j ≠ 0 → (length j : ℝ) ≤ U)
    (hQa : ∀ j ∈ assignedUpperWindows windows owner stage, 4 ≤ Qa j)
    (hsmall : ∀ j ∈ assignedUpperWindows windows owner stage, Qa j ≤ Q)
    (hlarge : ∀ j ∈ assignedUpperWindows windows owner stage, Q ≤ base j * Qa j)
    (hsize : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      2 * (c * (upperPrefixSlope state current (copies pair.1) (P pair.2) (M pair.2)).support.card) +
        base pair.2 ≤ Q)
    (hcQ : (c : ℝ) ≤ (Q : ℝ) ^ 10)
    (haffine : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x : UpperUniformPool length, UpperPolynomialAffineAt20 (P pair.2) (M pair.2)
        ((state.fix current 0).eval (upperPoolInput length x) + (copies pair.1).offset)
        (state.coefficient current) degree (length current) Q) :
    let assigned := (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)
    let family := upperPopulationLawFamily assigned a state current copies P hP M hB hQ U hU
    let laws := List.ofFn family
    let phase := fun j (z : ℤ) => (P j).eval (z : ℝ) / M j
    ‖(upperUniformLaw length hpos).complex (fun x =>
      e (twist.eval (state.eval (upperPoolInput length x) : ℝ)) *
        upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage,
          twoReadoutWindow Qa c d tableC tableD shiftC shiftD phase j z)
          (state.eval (upperPoolInput length x)))‖ ^ (2 ^ laws.length) ≤
      (drawProductLaw laws).real (fun draw => (upperUniformLaw length hpos).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          upperCopyProduct (expandedUpperCopies copies (state.coefficient current) (drawVector draw))
            (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1),
              twoReadoutWindow Qa c d tableC tableD shiftC shiftD phase j z)
            ((state.fix current ((y current).val : ℤ)).eval (upperPoolInput length x)))‖)) +
      (∑ pair ∈ (Finset.univ : Finset ι).product
          (assignedUpperWindows windows owner stage ×ˢ (Finset.univ : Finset (Fin 2))),
        (2 : ℝ) ^ (laws.length - 1) *
          (160 * ((degree : ℝ) + 1) *
            (2 * (twoReadoutMultiplier c d pair.2.2 *
              (upperPrefixSlope state current (copies pair.1) (P pair.2.1) (M pair.2.1)).support.card) +
              base pair.2.1) / Q)) +
      vdError laws.length B (length current) := by
  dsimp only
  let assigned := (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)
  let slope (pair : ι × κ) := upperPrefixSlope state current (copies pair.1) (P pair.2) (M pair.2)
  let family := upperPopulationLawFamily assigned a state current copies P hP M hB hQ U hU
  let laws := List.ofFn family
  have hlen : laws.length = a := List.length_ofFn
  have hne : laws ≠ [] := by
    intro hh
    have := congrArg List.length hh
    simp only [hlen, List.length_nil] at this
    omega
  let origin (pair : ι × κ) (x : UpperUniformPool length) :=
    (state.fix current 0).eval (upperPoolInput length x) + (copies pair.1).offset
  let inputs (x : UpperUniformPool length) := (state.fix current 0).activeInput (upperPoolInput length x)
  have hinputs : ∀ x j, |(inputs x j : ℝ)| ≤ U := fun x j =>
    (state.fix current 0).activeInput_bound length (zero_le_one.trans hU) hfuture x j
  let c₀ (pair : ι × κ) (x : UpperUniformPool length) := (P pair.2).eval (origin pair x : ℝ) / M pair.2
  let v (pair : ι × κ) (x : UpperUniformPool length) :=
    (state.coefficient current : ℝ) * (P pair.2).derivative.eval (origin pair x : ℝ) / M pair.2
  let g (pair : ι × κ) (x : UpperUniformPool length) : Polynomial ℝ :=
    if hp : pair ∈ assigned then (haffine pair hp x).choose else 0
  let direction (pair : ι × κ) : Fin laws.length :=
    Fin.cast hlen.symm (allocatedUpperDirection assigned ha hcard pair)
  have hlaws (pair : ι × κ) (hp : pair ∈ assigned) :
      laws.get (direction pair) = selectedUpperLaw hB hQ U hU (slope pair)
        (upperPrefixSlope_degree state current (copies pair.1) (P pair.2) (hP pair.2) (M pair.2)) := by
    change laws.get (Fin.cast hlen.symm (allocatedUpperDirection assigned ha hcard pair)) = _
    have heq : laws.get (Fin.cast hlen.symm (allocatedUpperDirection assigned ha hcard pair)) =
        family (allocatedUpperDirection assigned ha hcard pair) := by
      simp only [laws, List.get_ofFn]
      congr 1
    rw [heq]
    exact upperPopulationLawFamily_assigned assigned ha hcard state current copies P hP M hB hQ U hU
      pair hp
  have hvalues (pair : ι × κ) (x : UpperUniformPool length) :
      v pair x = MvPolynomial.eval (fun j => (inputs x j : ℝ)) (slope pair) :=
    (upperPrefixSlope_eval state current (copies pair.1) (P pair.2) (M pair.2)
      (upperPoolInput length x)).symm
  refine two_population_twist_list length hpos state current copies windows owner stage
    Qa base c d hd hdc tableC tableD shiftC shiftD (fun j z => (P j).eval (z : ℝ) / M j)
    hQretained hbound hunit hQ hB hL hdegree laws hne twist (by simpa only [hlen] using htwist)
    (by simpa only [hlen] using hmargin)
    (fun pair => (slope pair).support.card) c₀ v g hQa hsmall hlarge hsize hcQ ?_ ?_ ?_ direction ?_
  · intro pair hp x
    have hp' : pair ∈ assigned := hp
    change (g pair x).natDegree ≤ degree
    dsimp only [g]
    rw [dif_pos hp']
    exact (haffine pair hp' x).choose_spec.1
  · intro pair hp x y hy
    have hp' : pair ∈ assigned := hp
    obtain ⟨m, hm⟩ := (haffine pair hp' x).choose_spec.2.1 y hy
    refine ⟨m, ?_⟩
    change (P pair.2).eval
      (((state.fix current 0).eval (upperPoolInput length x) + state.coefficient current * y +
        (copies pair.1).offset : ℤ) : ℝ) / M pair.2 = _
    rw [show (state.fix current 0).eval (upperPoolInput length x) + state.coefficient current * y +
      (copies pair.1).offset = origin pair x + state.coefficient current * y by
        dsimp only [origin]; ring]
    change _ = c₀ pair x + v pair x * (y : ℝ) + (g pair x).eval (y : ℝ) + m
    dsimp only [g]
    rw [dif_pos hp']
    exact hm
  · intro pair hp x y hy
    have hp' : pair ∈ assigned := hp
    change |(g pair x).eval y| ≤ _
    dsimp only [g]
    rw [dif_pos hp']
    exact (haffine pair hp' x).choose_spec.2.2 y hy
  · intro draw hdraw pair hp x
    have hp' : pair ∈ assigned := hp
    rw [hvalues pair x]
    exact selectedUpperLaw_product_support hB hQ U hU (slope pair)
      (upperPrefixSlope_degree state current (copies pair.1) (P pair.2) (hP pair.2) (M pair.2))
      laws (direction pair) (hlaws pair hp') draw hdraw (inputs x) (hinputs x)

end GelfondSarnak.AutomaticOrbits
