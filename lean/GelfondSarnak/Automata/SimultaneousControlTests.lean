import GelfondSarnak.Automata.SimultaneousControlFamily

/-!
# Original tests for the actual simultaneous control family

The small parameter uses a bound for the number of families independent
of the color-proximity threshold. Progression positions, subcubes and
comparison sides do not create more original offset tests. Each actual
family has its own lower cut and original band, at one total block length.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical
open scoped BigOperators

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- A bound fixed before the color scale, reset length and block length. -/
def controlFamilyCap : ℕ :=
  q * Fintype.card F.transitionGroup * ((Fintype.card (Image (M := M))) ^ 2 + 1)

/-- The paper's small parameter, independent of the proximity scale. -/
def controlDelta (s : ℕ) : ℝ := automataControlDelta s F.controlFamilyCap

/-- Paper: b:finite-window. The scale-independent control parameter
is positive for every nonempty collection of offset machines. -/
theorem controlDelta_pos {s : ℕ} (hs : 0 < s) : 0 < F.controlDelta s :=
  automataControlDelta_pos hs F.controlFamilyCap

/-- Paper: b:finite-window. The actual family count is bounded by
the number used before choosing the proximity scale. -/
theorem card_controlFamily_le_cap (epsilon : ℝ) :
    Fintype.card (F.ControlFamily epsilon) ≤ F.controlFamilyCap :=
  F.card_controlFamily_le epsilon

namespace ControlGeometry

variable {F} {a : ℕ} {epsilon : ℝ} (geometry : F.ControlGeometry a epsilon)

/-- A fixed positive size budget for all progression and carry errors. -/
def middleBudget (_geometry : F.ControlGeometry a epsilon) : ℝ :=
  ((a * (a + 2) + a + 2 : ℕ) : ℝ)

/-- The lower-word length for an original family, independent of its
progression index, active subcube, flat choice or comparison side. -/
def familyLowerLength (hq : 2 ≤ q) (b m : ℕ) (family : F.ControlFamily epsilon) : ℕ :=
  b - m - match family.1 with
    | none => geometry.carryUpperLength family.2.2
    | some _ => geometry.imageUpperLength hq family.2.2

/-- The original common lower band of a color or carry family. -/
def familyBand (hq : 2 ≤ q) (b m : ℕ) (family : F.ControlFamily epsilon) : ℕ :=
  let Z := q ^ geometry.familyLowerLength hq b m family
  match family.1 with
  | none => Z - a * (a + 2)
  | some edge => (⌊(Z : ℝ) * geometry.start edge⌋).toNat

/-- Paper: b:finite-window. Every actual lower word accommodates
the full middle reset buffer, despite different upper-control lengths. -/
theorem familyLowerLength_ge (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (family : F.ControlFamily epsilon) :
    L ≤ geometry.familyLowerLength hq b m family := by
  rcases family with ⟨edge, digit, sigma⟩
  cases edge with
  | none => exact (hblock.1 sigma).1
  | some edge => exact (hblock.2 edge sigma).1

/-- Paper: b:finite-window. The original middle band budget holds
for every family, uniformly over all the choices within that family. -/
theorem family_middle_budget (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (family : F.ControlFamily epsilon) :
    target < delta * (q ^ (geometry.familyLowerLength hq b m family - L) : ℕ) := by
  rcases family with ⟨edge, digit, sigma⟩
  cases edge with
  | none => exact (hblock.1 sigma).2.2.2.2
  | some edge => exact (hblock.2 edge sigma).2.2.1

/-- The original high test and one middle test for each original family. -/
def originalTests (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b) :
    Option (F.ControlFamily epsilon) → OriginalResetTest (q ^ b) q L :=
  originalControlTests q b L (by omega)
    (by have h := (hblock.1 1).1; omega)
    (fun family => geometry.familyLowerLength hq b m family - L)
    (geometry.familyBand hq b m)
    (by
      intro family
      have h := geometry.familyLowerLength_ge hq b m L delta target hblock family
      have hupper : geometry.familyLowerLength hq b m family ≤ b := by
        unfold familyLowerLength
        omega
      omega)
    delta

/-- Paper: b:finite-window. The actual original tests satisfy the
one-offset failure budget with the scale-independent parameter. This
avoids a circular choice of the proximity threshold and family count. -/
theorem originalTests_moment_budget {r s : ℕ} (hq : 2 ≤ q) (hs : 0 < s)
    (b m L : ℕ) (target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L (F.controlDelta s) target b)
    (z : DigitBlock q r) (hreset : resetProbability q r L ≤ F.controlDelta s) :
    ((originalResetBadSet
      (geometry.originalTests hq b m L (F.controlDelta s) target hblock) (by omega) z).card : ℝ) /
        (q ^ b : ℕ) ≤ 1 / (8 * (s : ℝ)) := by
  have hcard : (Fintype.card (F.ControlFamily epsilon) : ℝ) ≤ F.controlFamilyCap := by
    exact_mod_cast F.card_controlFamily_le_cap epsilon
  have hdelta := F.controlDelta_pos hs
  have h := originalControlTests_failure_fraction
    (by omega : 0 < q) (by have h := (hblock.1 1).1; omega : L ≤ b)
    (fun family : F.ControlFamily epsilon => geometry.familyLowerLength hq b m family - L)
    (geometry.familyBand hq b m)
    (by
      intro family
      have hlow := geometry.familyLowerLength_ge hq b m L (F.controlDelta s) target hblock family
      have hupper : geometry.familyLowerLength hq b m family ≤ b := by
        unfold familyLowerLength
        omega
      omega)
    (F.controlDelta s) hdelta z hreset
  apply h.trans
  calc
    (2 + 3 * (Fintype.card (F.ControlFamily epsilon) : ℝ)) * F.controlDelta s ≤
        (2 + 3 * (F.controlFamilyCap : ℝ)) * F.controlDelta s := by
          exact mul_le_mul_of_nonneg_right (by linarith) hdelta.le
    _ ≤ 1 / (8 * (s : ℝ)) := automataControlDelta_budget hs F.controlFamilyCap

/-- Paper: b:finite-window. Every color-family subcube, including
its flat choice and every incoming carry, lies in the one original
middle protection band. The span is used once for the entire family. -/
theorem image_middle_band (hq : 2 ≤ q) (b m L : ℕ) (delta : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hscale : epsilon * (q ^ L : ℕ) ≤ delta)
    (edge : F.OrientedColorEdge epsilon) (sigma : F.transitionGroup)
    (p : Fin (geometry.count edge + 1)) (hp : a ≤ p.val)
    (selection vertex : CubeVertex a) (flat : Bool)
    (carry : ℕ) (hcarry : carry ≤ a + 1) :
    let ell := b - m - geometry.imageUpperLength hq sigma
    let A := (⌊((q ^ ell : ℕ) : ℝ) *
      (geometry.start edge + ((p.val - selection.card : ℕ) : ℝ) * geometry.step edge)⌋).toNat
    let B := (⌊((q ^ ell : ℕ) : ℝ) * geometry.start edge⌋).toNat
    let P := (⌊((q ^ ell : ℕ) : ℝ) * geometry.step edge⌋).toNat
    B ≤ A ∧ ((A - B + (if flat then 0 else (selection ∩ vertex).card) * P + carry : ℕ) : ℝ) <
      2 * delta * (q ^ (ell - L) : ℕ) := by
  let ell := b - m - geometry.imageUpperLength hq sigma
  have hL : L ≤ ell := (hblock.2 edge sigma).1
  have hsize : selection.card ≤ a := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ selection
  have hinter : (selection ∩ vertex).card ≤ selection.card :=
    Finset.card_le_card Finset.inter_subset_left
  have hjk : p.val - selection.card + (if flat then 0 else (selection ∩ vertex).card) ≤
      geometry.count edge := by
    have hpupper := p.isLt
    split_ifs <;> omega
  have hpower : ((q ^ ell : ℕ) : ℝ) =
      (q ^ (ell - L) : ℕ) * (q ^ L : ℕ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hL]
  have hspan : ((q ^ ell : ℕ) : ℝ) * ((geometry.count edge : ℝ) * geometry.step edge) ≤
      delta * (q ^ (ell - L) : ℕ) := by
    calc
      _ ≤ ((q ^ ell : ℕ) : ℝ) * epsilon :=
        mul_le_mul_of_nonneg_left (geometry.span_lt edge).le (Nat.cast_nonneg _)
      _ = (q ^ (ell - L) : ℕ) * (epsilon * (q ^ L : ℕ)) := by rw [hpower]; ring
      _ ≤ (q ^ (ell - L) : ℕ) * delta := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have hbudget : (carry : ℝ) + 1 ≤ delta * (q ^ (ell - L) : ℕ) := by
    have hc : carry + 1 ≤ a * (a + 2) + a + 2 := by omega
    have hcr : (carry : ℝ) + 1 ≤ geometry.middleBudget := by
      unfold middleBudget
      exact_mod_cast hc
    exact hcr.trans ((hblock.2 edge sigma).2.2.1).le
  exact naturalFloor_progression_protected_band (q ^ ell) (q ^ (ell - L))
    (geometry.count edge) (p.val - selection.card)
    (if flat then 0 else (selection ∩ vertex).card) carry
    (geometry.start edge) (geometry.step edge) delta (geometry.start_pos hq edge).le
    (geometry.step_pos edge).le hjk hspan hbudget

/-- Paper: b:finite-window. All carry-family vertices and flat
choices use the same original band and fit its protected middle margin. -/
theorem carry_middle_band (hq : 2 ≤ q) (b m L : ℕ) (delta : ℝ)
    (hdelta : 0 < delta)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (sigma : F.transitionGroup) (vertex : CubeVertex a) (flat : Bool)
    (carry : ℕ) (hcarry : carry ≤ a + 1) :
    (((if flat then 0 else vertex.card * (a + 2)) + carry : ℕ) : ℝ) <
      2 * delta * (q ^ (b - m - geometry.carryUpperLength sigma - L) : ℕ) := by
  have hvertex : vertex.card ≤ a := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ vertex
  have hmul := Nat.mul_le_mul_right (a + 2) hvertex
  have hnat : (if flat then 0 else vertex.card * (a + 2)) + carry < a * (a + 2) + a + 2 := by
    split_ifs <;> omega
  have hr : (((if flat then 0 else vertex.card * (a + 2)) + carry : ℕ) : ℝ) <
      geometry.middleBudget := by
    unfold middleBudget
    exact_mod_cast hnat
  have hbudget := (hblock.1 sigma).2.2.2.2
  have hpos : 0 < delta * (q ^ (b - m - geometry.carryUpperLength sigma - L) : ℕ) := by
    positivity
  linarith

end ControlGeometry
end
end GelfondSarnak.Automata.ResetFrame
