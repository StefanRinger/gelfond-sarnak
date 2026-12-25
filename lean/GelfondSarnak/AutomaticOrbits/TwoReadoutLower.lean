import GelfondSarnak.AutomaticOrbits.TwoReadoutValues
import GelfondSarnak.Local.LowerCellData
import GelfondSarnak.Local.LowerCellPadding
import GelfondSarnak.Local.CellRetainedHaar

/-!
# The lower elimination for two readouts

Paper, `integer-fixed.tex`: after the upper elimination, the surviving lower windows
of the model `U` carry two readouts `cU`, `dU`. The lower drawing laws are the unchanged laws of
`Local.exists_lower_drawing_family` (one direction for every discarded window, drawn against the
model slopes). In the direction of a discarded window both readouts are removed together: the
readout `e ∈ {c, d}` has slope `e·v_j`, its return is at most `e` times the original return, and
the pair estimate (`Local.lower_affine_cellValue_pair`) is used at the noise scale `e·σ`.

The retained factor is a product of `c`-readouts and `d`-readouts of the same affine base point;
it is written as a cell product at the common radix `c·Q·d` (`windowReadout_two_refine`), so that
the Haar replacement (`Local.interval_retained_cellCube_le_haar`) and the noise comparison
(`Local.independent_cellCubeNorm_le_haar`) apply literally. The resulting Haar function is the
two-slope product of `b:two-slopes` (`twoRetained_haarCellProduct`).

The affine data are exact (zero residuals; `DilTwoExactAffineForm`), so the residual fields
of the record `Local.LowerAffineDatum` are ignored here.
-/

set_option autoImplicit false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Local Drawing

/-! ## Readouts at the common radix -/

/-- The readout of `e·y + s` at radix `Q` is read off the readout of `y + s/e` at radix `e·Q·M`. -/
theorem windowReadout_two_refine {Q e M : ℕ} (hQ : 0 < Q) (he : 0 < e) (hM : 0 < M) (y s : ℝ) :
    windowReadout Q ((e : ℝ) * y + s) = (windowReadout (e * Q * M) (y + s / e) / M) % Q := by
  have her : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have h1 : (e : ℝ) * y + s = (e : ℝ) * (y + s / e) := by field_simp
  rw [h1, windowReadout_mul_eq_mod hQ he, windowReadout_div_refine (Nat.mul_pos he hQ) hM]

/-- The retained tables at the common radix `c·Q·d`: first the `c`-readouts, then the
`d`-readouts. -/
def twoRetainedTables {r : ℕ} (Q c d : ℕ) (TC TD : Fin r → ℕ → ℂ) : Fin (r + r) → ℕ → ℂ :=
  Fin.append (fun j k => TC j ((k / d) % Q)) (fun j k => TD j ((k / c) % Q))

/-- The retained offsets at the common radix. -/
def twoRetainedOffsets {r : ℕ} (c d : ℕ) (sC sD ρ : Fin r → ℝ) : Fin (r + r) → ℝ :=
  Fin.append (fun j => ρ j + sC j / c) (fun j => ρ j + sD j / d)

theorem twoRetainedTables_bound {r Q c d : ℕ} (hQ : 0 < Q) (TC TD : Fin r → ℕ → ℂ)
    (hTC : ∀ j v, v < Q → ‖TC j v‖ ≤ 1) (hTD : ∀ j v, v < Q → ‖TD j v‖ ≤ 1) :
    ∀ k v, ‖twoRetainedTables Q c d TC TD k v‖ ≤ 1 := by
  intro k v
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [twoRetainedTables, Fin.append_left]
    exact hTC j _ (Nat.mod_lt _ hQ)
  · simp only [twoRetainedTables, Fin.append_right]
    exact hTD j _ (Nat.mod_lt _ hQ)

/-- The retained two-readout product is a cell product at the common radix. -/
theorem twoRetained_cellWindowProduct {r Q c d : ℕ} (hQ : 0 < Q) (hc : 0 < c) (hd : 0 < d)
    (TC TD : Fin r → ℕ → ℂ) (sC sD ρ : Fin r → ℝ) (y : ℝ) :
    Automata.cellWindowProduct (c * Q * d) (twoRetainedTables Q c d TC TD)
        (twoRetainedOffsets c d sC sD ρ) y =
      ∏ j, TC j (windowReadout Q ((c : ℝ) * (y + ρ j) + sC j)) *
        TD j (windowReadout Q ((d : ℝ) * (y + ρ j) + sD j)) := by
  unfold Automata.cellWindowProduct
  rw [Fin.prod_univ_add, Finset.prod_mul_distrib]
  simp only [twoRetainedTables, twoRetainedOffsets, Fin.append_left, Fin.append_right]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    rw [windowReadout_two_refine hQ hc hd, show y + (ρ j + sC j / c) = y + ρ j + sC j / c by ring]
  · apply Finset.prod_congr rfl
    intro j _
    rw [windowReadout_two_refine hQ hd hc, show d * Q * c = c * Q * d by ring,
      show y + (ρ j + sD j / d) = y + ρ j + sD j / d by ring]

/-- The Haar cell function at the common radix is the two-slope product of `b:two-slopes`. -/
theorem twoRetained_haarCellProduct {r Q c d : ℕ} (hQ : 0 < Q) (hc : 0 < c) (hd : 0 < d)
    (TC TD : Fin r → ℕ → ℂ) (sC sD ρ : Fin r → ℝ) (x : UnitAddCircle) :
    Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) (c * Q * d)
        (twoRetainedTables Q c d TC TD) (twoRetainedOffsets c d sC sD ρ) x =
      ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
        (fun j => (c : ℝ) * ρ j + sC j) (fun j => (d : ℝ) * ρ j + sD j) x := by
  rw [Automata.haarCellProduct, twoRetained_cellWindowProduct hQ hc hd,
    ArithmeticTools.twoSlopeProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [show (c : ℝ) * (circleRepresentative ((AddMonoidHom.id UnitAddCircle) x) + ρ j) + sC j =
      (c : ℝ) * circleRepresentative ((AddMonoidHom.id UnitAddCircle) x) + ((c : ℝ) * ρ j + sC j)
      by ring,
    show (d : ℝ) * (circleRepresentative ((AddMonoidHom.id UnitAddCircle) x) + ρ j) + sD j =
      (d : ℝ) * circleRepresentative ((AddMonoidHom.id UnitAddCircle) x) + ((d : ℝ) * ρ j + sD j)
      by ring]

/-! ## The two-readout lower quantity -/

/-- Paper, `integer-fixed.tex`: the lower interval mean after the upper elimination,
for the exact affine lower data (residual fields of `data` unused): retained windows read
`c(x + v₀t + ρ_j) + σ_j` and `d(x + v₀t + ρ_j) + σ'_j` at radix `Q`, discarded windows read
`c(o_j + w_j t) + τ_j` and `d(o_j + w_j t) + τ'_j` at their own radix. -/
def twoLowerQuantity {a r : ℕ} (Q L c d : ℕ) (TC TD : Fin r → ℕ → ℂ) (sC sD : Fin r → ℝ)
    (grid : Fin a → ℕ) (UC UD : Fin a → ℕ → ℂ) (uC uD : Fin a → ℝ)
    (data : LowerAffineDatum a r) : ℝ :=
  ‖intervalMean 0 L (fun t =>
    (∏ j, TC j (windowReadout Q
        ((c : ℝ) * (data.retainedOrigin + data.retainedSlope * (t : ℝ) + data.retainedOffsets j) +
          sC j)) *
      TD j (windowReadout Q
        ((d : ℝ) * (data.retainedOrigin + data.retainedSlope * (t : ℝ) + data.retainedOffsets j) +
          sD j))) *
    ∏ j, UC j (windowReadout (grid j)
        ((c : ℝ) * (data.discardedOffsets j + data.discardedSlopes j * (t : ℝ)) + uC j)) *
      UD j (windowReadout (grid j)
        ((d : ℝ) * (data.discardedOffsets j + data.discardedSlopes j * (t : ℝ)) + uD j)))‖

theorem twoLowerQuantity_nonneg {a r : ℕ} (Q L c d : ℕ) (TC TD : Fin r → ℕ → ℂ)
    (sC sD : Fin r → ℝ) (grid : Fin a → ℕ) (UC UD : Fin a → ℕ → ℂ) (uC uD : Fin a → ℝ)
    (data : LowerAffineDatum a r) :
    0 ≤ twoLowerQuantity Q L c d TC TD sC sD grid UC UD uC uD data := norm_nonneg _

theorem twoLowerQuantity_le_one {a r Q : ℕ} (hQ : 0 < Q) (L c d : ℕ) (TC TD : Fin r → ℕ → ℂ)
    (hTC : ∀ j v, v < Q → ‖TC j v‖ ≤ 1) (hTD : ∀ j v, v < Q → ‖TD j v‖ ≤ 1)
    (sC sD : Fin r → ℝ) (grid : Fin a → ℕ) (hgrid : ∀ j, 0 < grid j) (UC UD : Fin a → ℕ → ℂ)
    (hUC : ∀ j v, v < grid j → ‖UC j v‖ ≤ 1) (hUD : ∀ j v, v < grid j → ‖UD j v‖ ≤ 1)
    (uC uD : Fin a → ℝ) (data : LowerAffineDatum a r) :
    twoLowerQuantity Q L c d TC TD sC sD grid UC UD uC uD data ≤ 1 := by
  apply norm_intervalMean_le
  intro t
  rw [norm_mul, norm_prod, norm_prod]
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      ‖TC j (windowReadout Q
        ((c : ℝ) * (data.retainedOrigin + data.retainedSlope * (t : ℝ) + data.retainedOffsets j) +
          sC j)) *
      TD j (windowReadout Q
        ((d : ℝ) * (data.retainedOrigin + data.retainedSlope * (t : ℝ) + data.retainedOffsets j) +
          sD j))‖ ≤ 1 := by
    intro j _
    rw [norm_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (norm_cellValue_le_one hQ _ (hTC j) _)
          (norm_cellValue_le_one hQ _ (hTD j) _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin a)),
      ‖UC j (windowReadout (grid j)
        ((c : ℝ) * (data.discardedOffsets j + data.discardedSlopes j * (t : ℝ)) + uC j)) *
      UD j (windowReadout (grid j)
        ((d : ℝ) * (data.discardedOffsets j + data.discardedSlopes j * (t : ℝ)) + uD j))‖ ≤ 1 := by
    intro j _
    rw [norm_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (norm_cellValue_le_one (hgrid j) _ (hUC j) _)
          (norm_cellValue_le_one (hgrid j) _ (hUD j) _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ 1 * 1 := mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h1)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h2)
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

/-- A neutral discarded coordinate (unit tables) does not change the two-readout quantity
(analogue of `Local.lowerCellAffineQuantity_pad`). -/
theorem twoLowerQuantity_pad {a r : ℕ} (Q L c d : ℕ) (TC TD : Fin r → ℕ → ℂ)
    (sC sD : Fin r → ℝ) (grid : Fin a → ℕ) (UC UD : Fin a → ℕ → ℂ) (uC uD : Fin a → ℝ)
    (data : LowerAffineDatum a r) :
    twoLowerQuantity Q L c d TC TD sC sD (Fin.cons Q grid) (Fin.cons (fun _ => 1) UC)
        (Fin.cons (fun _ => 1) UD) (Fin.cons 0 uC) (Fin.cons 0 uD) data.pad =
      twoLowerQuantity Q L c d TC TD sC sD grid UC UD uC uD data := by
  unfold twoLowerQuantity
  congr 2
  funext t
  simp only [LowerAffineDatum.pad, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]

/-! ## The elimination -/

/-- Paper, `integer-fixed.tex`: the lower elimination for two readouts. The unchanged
lower laws remove every discarded window in its own direction, both readouts at once; the retained
product is replaced by its Haar two-slope correlation. Adapted copy of
`Local.lower_affine_cellValue_elimination` (exact affine data, two readouts per window, common
radix `c·Q·d` for the retained Haar replacement). -/
theorem two_lower_elimination {a r Q W L c d : ℕ}
    (ha : 0 < a) (hQ : 4 ≤ Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d) (hdc : d ≤ c)
    (TC TD : Fin r → ℕ → ℂ) (hTC : ∀ j v, v < Q → ‖TC j v‖ ≤ 1)
    (hTD : ∀ j v, v < Q → ‖TD j v‖ ≤ 1) (sC sD : Fin r → ℝ)
    (grid : Fin a → ℕ) (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    (UC UD : Fin a → ℕ → ℂ) (hUC : ∀ j v, v < grid j → ‖UC j v‖ = 1)
    (hUD : ∀ j v, v < grid j → ‖UD j v‖ = 1) (uC uD : Fin a → ℝ)
    (data : LowerAffineDatum a r)
    {sigma : ℝ} (hsigma : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma) (hcsigma : (c : ℝ) * sigma ≤ 1)
    (retained : SlopeNonresonance Q 50 data.retainedSlope 30)
    (alternative : ∀ j, LowerSlopeAlternative Q 50 (data.discardedSlopes j) data.retainedSlope) :
    twoLowerQuantity Q L c d TC TD sC sD grid UC UD uC uD data ^ (2 ^ a) ≤
      (24 / sigma) ^ a * Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
          (fun j => (c : ℝ) * data.retainedOffsets j + sC j)
          (fun j => (d : ℝ) * data.retainedOffsets j + sD j)) a +
      4 * ((c * Q * d : ℕ) : ℝ) * ((r + r : ℕ) : ℝ) * 2 ^ a * a * (sigma / Q) +
      (2 + ((r + r : ℕ) : ℝ) * 2 ^ a * ((c * Q * d : ℕ) : ℝ)) * (3 / (Q : ℝ) ^ 15) +
      (∑ k : Fin a × Fin 2, (2 : ℝ) ^ (a - 1) * (160 * (((1 : ℕ) : ℝ) + 1) *
        lowerGridTolerance Q (grid k.1) ((twoReadoutMultiplier c d k.2 : ℝ) * sigma))) +
      vdError a W L := by
  have hQpos : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hc : 0 < c := by omega
  have hdpos : 0 < d := by omega
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hWpos : 0 < W := by
    exact_mod_cast (Real.rpow_pos_of_pos hQr 100).trans_le hW
  have hWL : W ≤ L := (Nat.le_mul_of_pos_left W (by omega : 0 < a + 1)).trans hsize
  have hLpos : 0 < L := hWpos.trans_le hWL
  have hsigmaPos : 0 < sigma := (Real.rpow_pos_of_pos hQr _).trans_le hsigma
  have hsigmaone : sigma ≤ 1 := by nlinarith
  obtain ⟨p, hp, harc⟩ := exists_lower_drawing_family hQ data.discardedSlopes hsigma hsigmaone
    hW retained alternative
  let law := FiniteLaw.independent (fun j => (p j).prod (p j))
  let Rs : ℕ := c * Q * d
  have hRs : 0 < Rs := Nat.mul_pos (Nat.mul_pos hc hQpos) hdpos
  let T := twoRetainedTables Q c d TC TD
  let off := twoRetainedOffsets c d sC sD data.retainedOffsets
  have hT : ∀ k v, v < Rs → ‖T k v‖ ≤ 1 :=
    fun k v _ => twoRetainedTables_bound hQpos TC TD hTC hTD k v
  let R (t : ℤ) : ℂ := Automata.cellWindowProduct Rs T off
    (data.retainedOrigin + data.retainedSlope * (t : ℝ))
  let mult (k : Fin a × Fin 2) : ℕ := twoReadoutMultiplier c d k.2
  let V (k : Fin a × Fin 2) (t : ℤ) : ℂ := twoReadoutTable UC UD k (windowReadout (grid k.1)
    ((Stability.perturbedAffine
      ((mult k : ℝ) * data.discardedOffsets k.1 + twoReadoutShift uC uD k)
      ((mult k : ℝ) * data.discardedSlopes k.1) 0).eval (t : ℝ)))
  let ε (k : Fin a × Fin 2) : ℝ := 160 * (((1 : ℕ) : ℝ) + 1) *
    lowerGridTolerance Q (grid k.1) ((mult k : ℝ) * sigma)
  have hR (t : ℤ) : ‖R t‖ ≤ 1 := by
    dsimp only [R, Automata.cellWindowProduct]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun k _ => norm_cellValue_le_one hRs (T k) (hT k) _)
  have hVtable (k : Fin a × Fin 2) : ∀ v, v < grid k.1 → ‖twoReadoutTable UC UD k v‖ = 1 :=
    twoReadoutTable_unit grid UC UD k.1 (fun v hv => ⟨hUC k.1 v hv, hUD k.1 v hv⟩) k.2
  have hV (k : Fin a × Fin 2) (t : ℤ) : ‖V k t‖ = 1 :=
    hVtable k _ (windowReadout_lt (by have h := (hgrid k.1).1; omega) _)
  have hb (t : Fin a → Fin W × Fin W) (j : Fin a) :
      |(drawDifference (t j) : ℝ)| ≤ W := by
    have h : ((drawDifference (t j)).natAbs : ℝ) ≤ W := by
      exact_mod_cast drawDifference_natAbs_le (t j)
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have hpair (t : Fin a → Fin W × Fin W) (ht : law.weight t ≠ 0)
      (k : Fin a × Fin 2) (vertex : Finset (Fin a)) :
      (L : ℝ)⁻¹ * ∑ n : Fin L,
        ‖V k (0 + n.val + ∑ i ∈ vertex, drawDifference (t i)) -
          V k (0 + n.val + ∑ i ∈ vertex, drawDifference (t i) + drawDifference (t k.1))‖ ≤
            ε k := by
    have hscale : grid k.1 ^ 6 * W ≤ L :=
      (Nat.mul_le_mul_right W (Nat.pow_le_pow_left (hgrid k.1).2 6)).trans hL
    have hmc : (mult k : ℝ) ≤ c := by exact_mod_cast twoReadoutMultiplier_le hdc k.2
    have hm1 : (1 : ℝ) ≤ mult k := by exact_mod_cast twoReadoutMultiplier_pos hd hdc k.2
    have hmsig : (mult k : ℝ) * sigma ≤ 1 :=
      (mul_le_mul_of_nonneg_right hmc hsigmaPos.le).trans hcsigma
    have hret : circleNorm ((drawDifference (t k.1) : ℝ) * ((mult k : ℝ) * data.discardedSlopes k.1)) ≤
        (mult k : ℝ) * sigma / Q := by
      have h1 := lower_product_return p data.discardedSlopes sigma hp t ht k.1
      have h2 := circleNorm_nat_mul_le (mult k) ((drawDifference (t k.1) : ℝ) * data.discardedSlopes k.1)
      rw [show (drawDifference (t k.1) : ℝ) * ((mult k : ℝ) * data.discardedSlopes k.1) =
        (mult k : ℝ) * ((drawDifference (t k.1) : ℝ) * data.discardedSlopes k.1) by ring]
      calc _ ≤ (mult k : ℝ) * circleNorm ((drawDifference (t k.1) : ℝ) * data.discardedSlopes k.1) := h2
        _ ≤ (mult k : ℝ) * (sigma / Q) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (mult k : ℝ) * sigma / Q := by ring
    simpa only [V, zero_add] using lower_affine_cellValue_pair (hgrid k.1).1 (hgrid k.1).2
      hWpos hscale hsize (le_refl 1) (twoReadoutTable UC UD k) (fun v hv => (hVtable k v hv).le)
      ((mult k : ℝ) * data.discardedOffsets k.1 + twoReadoutShift uC uD k)
      ((mult k : ℝ) * data.discardedSlopes k.1) 0 (by simp) (by positivity) hmsig
      (fun i => drawDifference (t i)) (hb t) k.1 hret
      (fun y _ => by simp only [Polynomial.eval_zero, abs_zero]; positivity) vertex
  have hremove := independent_vanDerCorput_remove_factors_of_retained_bound
    ha hLpos p 0 Finset.univ R hR V (fun k _ => hV k) Prod.fst ε
    (fun t ht k _ vertex _ => hpair t ht k vertex)
  have hdisc := lower_base_point_discrepancy (by omega : 1 ≤ Q) hWL hW retained
    data.retainedOrigin
  have hhaar (t : Fin a → Fin W × Fin W) :
      ‖intervalMean 0 L (complexCube R (fun j => drawDifference (t j)))‖ ≤
        cellCubeNorm Rs T off
          (fun j => ((data.retainedSlope * (drawDifference (t j) : ℝ) : ℝ) : UnitAddCircle)) +
          (2 + ((r + r : ℕ) : ℝ) * 2 ^ a * (Rs : ℝ)) * (3 / (Q : ℝ) ^ 15) :=
    interval_retained_cellCube_le_haar hRs hLpos T hT off data.retainedOrigin data.retainedSlope 0
      (fun j => drawDifference (t j)) (by positivity)
      (by simpa only [zero_add, Int.cast_natCast] using hdisc)
  have hav := law.real_mono hhaar
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hav
  have hdeltaone : sigma / (Q : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hQr]
    have : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    nlinarith
  have hnoise := independent_cellCubeNorm_le_haar hRs T hT off
    (fun j => (p j).prod (p j)) (fun _ pp => data.retainedSlope * (drawDifference pp : ℝ))
    (div_pos hsigmaPos hQr) hdeltaone (B := 24 / (Q : ℝ)) (by
      intro j I hI
      have h := harc j I hI
      have heq (pp : Fin W × Fin W) : data.retainedSlope * (drawDifference pp : ℝ) =
          ((pp.1.val : ℝ) - pp.2.val) * data.retainedSlope := by
        simp only [drawDifference, drawStep, Int.cast_sub, Int.cast_add, Int.cast_natCast,
          Int.cast_one]
        ring
      simpa only [heq] using h)
  have hquot : ((24 : ℝ) / Q) / (sigma / Q) = 24 / sigma := by field_simp
  rw [hquot] at hnoise
  have hfun : Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Rs T off =
      ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
        (fun j => (c : ℝ) * data.retainedOffsets j + sC j)
        (fun j => (d : ℝ) * data.retainedOffsets j + sD j) := by
    funext x
    exact twoRetained_haarCellProduct hQpos hc hdpos TC TD sC sD data.retainedOffsets x
  rw [hfun] at hnoise
  have hprod : (fun t : ℤ =>
      (∏ j, TC j (windowReadout Q
          ((c : ℝ) * (data.retainedOrigin + data.retainedSlope * (t : ℝ) + data.retainedOffsets j) +
            sC j)) *
        TD j (windowReadout Q
          ((d : ℝ) * (data.retainedOrigin + data.retainedSlope * (t : ℝ) + data.retainedOffsets j) +
            sD j))) *
      ∏ j, UC j (windowReadout (grid j)
          ((c : ℝ) * (data.discardedOffsets j + data.discardedSlopes j * (t : ℝ)) + uC j)) *
        UD j (windowReadout (grid j)
          ((d : ℝ) * (data.discardedOffsets j + data.discardedSlopes j * (t : ℝ)) + uD j))) =
      fun t => R t * ∏ k ∈ Finset.univ, V k t := by
    funext t
    apply congrArg₂ (· * ·)
    · exact (twoRetained_cellWindowProduct hQpos hc hdpos TC TD sC sD data.retainedOffsets _).symm
    · rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro j _
      rw [Fin.prod_univ_two]
      simp only [V, mult, twoReadoutTable, twoReadoutMultiplier, twoReadoutShift,
        Stability.perturbedAffine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, add_zero]
      simp only [Fin.isValue, if_true, one_ne_zero, if_false]
      congr 3 <;> ring
  have hlhs : twoLowerQuantity Q L c d TC TD sC sD grid UC UD uC uD data =
      ‖intervalMean 0 L (fun t => R t * ∏ k ∈ Finset.univ, V k t)‖ := by
    unfold twoLowerQuantity
    rw [hprod]
  rw [hlhs]
  have hRseq : ((Rs : ℕ) : ℝ) = ((c * Q * d : ℕ) : ℝ) := rfl
  rw [hRseq] at hav hnoise
  dsimp only [law] at hav
  dsimp only [ε, mult] at hremove
  exact hremove.trans (add_le_add (add_le_add
    (hav.trans (add_le_add hnoise le_rfl)) le_rfl) le_rfl)

/-! ## The error budget -/

/-- The numerical two-readout lower error is at most a fixed constant times `σ` (adapted copy of
`Local.lower_error_budget`, with `2cdr` retained entries at the common radix and the tolerance at
the scale `e·σ`). -/
theorem two_lower_error_budget {a r Q W L c d : ℕ} (hQ : 4 ≤ Q) (hW : 0 < W)
    (hL : Q ^ 6 * W ≤ L) (hd : 1 ≤ d) (hdc : d ≤ c) (grid : Fin a → ℕ)
    (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    {C σ : ℝ} (hC : 1 ≤ C) (hcompare : ∀ j, (Q : ℝ) ≤ C * grid j)
    (hσ : 1 / (Q : ℝ) ≤ σ) :
    4 * ((c * Q * d : ℕ) : ℝ) * ((r + r : ℕ) : ℝ) * 2 ^ a * a * (σ / Q) +
      (2 + ((r + r : ℕ) : ℝ) * 2 ^ a * ((c * Q * d : ℕ) : ℝ)) * (3 / (Q : ℝ) ^ 15) +
      (∑ k : Fin a × Fin 2, (2 : ℝ) ^ (a - 1) * (160 * (((1 : ℕ) : ℝ) + 1) *
        lowerGridTolerance Q (grid k.1) ((twoReadoutMultiplier c d k.2 : ℝ) * σ))) +
      vdError a W L ≤
        lowerErrorConstant a (2 * c * d * r) 1 (2 * c * C) * σ := by
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hQpos : (0 : ℝ) < Q := lt_of_lt_of_le zero_lt_one hQone
  have hσnonneg : 0 ≤ σ := (by positivity : 0 ≤ 1 / (Q : ℝ)).trans hσ
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  set r' : ℕ := 2 * c * d * r with hr'
  have hnoise : 4 * ((c * Q * d : ℕ) : ℝ) * ((r + r : ℕ) : ℝ) * 2 ^ a * a * (σ / Q) =
      4 * (r' : ℝ) * 2 ^ a * a * σ := by
    rw [hr']
    push_cast
    field_simp
    ring
  have h15 : 1 / (Q : ℝ) ^ 15 ≤ 1 / (Q : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hQone (by decide))
  have hhaar : (2 + ((r + r : ℕ) : ℝ) * 2 ^ a * ((c * Q * d : ℕ) : ℝ)) * (3 / (Q : ℝ) ^ 15) ≤
      (6 + 3 * (r' : ℝ) * 2 ^ a) * σ := by
    have heq : ((r + r : ℕ) : ℝ) * 2 ^ a * ((c * Q * d : ℕ) : ℝ) = (r' : ℝ) * 2 ^ a * Q := by
      rw [hr']
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ ((2 + (r' : ℝ) * 2 ^ a) * Q) * (3 * (1 / (Q : ℝ) ^ 2)) := by
        apply mul_le_mul
        · nlinarith [(by positivity : (0 : ℝ) ≤ (r' : ℝ) * 2 ^ a)]
        · have h := mul_le_mul_of_nonneg_left h15 (by norm_num : (0 : ℝ) ≤ 3)
          simpa only [mul_one_div] using h
        · positivity
        · positivity
      _ = (6 + 3 * (r' : ℝ) * 2 ^ a) * (1 / (Q : ℝ)) := by field_simp; ring
      _ ≤ (6 + 3 * (r' : ℝ) * 2 ^ a) * σ := mul_le_mul_of_nonneg_left hσ (by positivity)
  have hpair : (∑ k : Fin a × Fin 2, (2 : ℝ) ^ (a - 1) * (160 * (((1 : ℕ) : ℝ) + 1) *
        lowerGridTolerance Q (grid k.1) ((twoReadoutMultiplier c d k.2 : ℝ) * σ))) ≤
      (a : ℝ) * 2 ^ (a - 1) * 160 * (((1 : ℕ) : ℝ) + 1) * (2 * c * C) * σ := by
    calc
      _ ≤ ∑ _k : Fin a × Fin 2, (2 : ℝ) ^ (a - 1) * (160 * (((1 : ℕ) : ℝ) + 1) * (C * (c * σ))) := by
        apply Finset.sum_le_sum
        intro k _
        have hm1 : (1 : ℝ) ≤ twoReadoutMultiplier c d k.2 := by
          exact_mod_cast twoReadoutMultiplier_pos hd hdc k.2
        have hmc : (twoReadoutMultiplier c d k.2 : ℝ) ≤ c := by
          exact_mod_cast twoReadoutMultiplier_le hdc k.2
        have hσ' : 1 / (Q : ℝ) ≤ (twoReadoutMultiplier c d k.2 : ℝ) * σ := by nlinarith
        have htol := lowerGridTolerance_le (lt_of_lt_of_le (by decide : 0 < 4) (hgrid k.1).1)
          (hgrid k.1).2 hσ' hC (hcompare k.1)
        have htol' : lowerGridTolerance Q (grid k.1) ((twoReadoutMultiplier c d k.2 : ℝ) * σ) ≤
            C * (c * σ) :=
          htol.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmc hσnonneg) (by linarith))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htol' (by positivity))
          (by positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
  have hratio := lower_interval_ratio (by omega : 1 ≤ Q) hW hL hσ
  have hpow : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hvd : vdError a W L ≤ 6 * ((2 : ℝ) ^ a - 1) * σ := by
    have h := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 6 * ((2 : ℝ) ^ a - 1))
    simpa only [vdError, mul_div_assoc] using h
  rw [hnoise]
  unfold lowerErrorConstant
  have h5 : (0 : ℝ) ≤ (r' : ℝ) * 2 ^ a * σ := by positivity
  have hsum := add_le_add (add_le_add (add_le_add (le_refl (4 * (r' : ℝ) * 2 ^ a * a * σ)) hhaar)
    hpair) hvd
  refine hsum.trans ((le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) h5)).trans_eq ?_)
  ring

/-- Paper, `integer-fixed.tex`: the two-readout lower moment with one fixed error
constant (the analogue of `Local.lowerCellAffineQuantity_power_le`). For `cσ > 1` the bound is
trivial, since the error constant is at least `640c`. -/
theorem twoLowerQuantity_power_le {a r Q W L c d : ℕ}
    (ha : 0 < a) (hQ : 4 ≤ Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d) (hdc : d ≤ c)
    (TC TD : Fin r → ℕ → ℂ) (hTC : ∀ j v, v < Q → ‖TC j v‖ ≤ 1)
    (hTD : ∀ j v, v < Q → ‖TD j v‖ ≤ 1) (sC sD : Fin r → ℝ)
    (grid : Fin a → ℕ) (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    (UC UD : Fin a → ℕ → ℂ) (hUC : ∀ j v, v < grid j → ‖UC j v‖ = 1)
    (hUD : ∀ j v, v < grid j → ‖UD j v‖ = 1) (uC uD : Fin a → ℝ)
    {C sigma : ℝ} (hC : 1 ≤ C) (hcompare : ∀ j, (Q : ℝ) ≤ C * grid j)
    (hsigma : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma) (hsigmaone : sigma ≤ 1)
    (data : LowerAffineDatum a r)
    (retained : SlopeNonresonance Q 50 data.retainedSlope 30)
    (alternative : ∀ j, LowerSlopeAlternative Q 50 (data.discardedSlopes j) data.retainedSlope) :
    twoLowerQuantity Q L c d TC TD sC sD grid UC UD uC uD data ^ (2 ^ a) ≤
      (24 / sigma) ^ a * Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
          (fun j => (c : ℝ) * data.retainedOffsets j + sC j)
          (fun j => (d : ℝ) * data.retainedOffsets j + sD j)) a +
      lowerErrorConstant a (2 * c * d * r) 1 (2 * c * C) * sigma := by
  have hQpos : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hsigmaPos : 0 < sigma := (Real.rpow_pos_of_pos hQr _).trans_le hsigma
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hcorr := Automata.functionWindowCorrelation_nonneg (volume : Measure UnitAddCircle)
    (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
      (fun j => (c : ℝ) * data.retainedOffsets j + sC j)
      (fun j => (d : ℝ) * data.retainedOffsets j + sD j)) a
  have hfirst : 0 ≤ (24 / sigma) ^ a * Automata.functionWindowCorrelation
      (volume : Measure UnitAddCircle)
      (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
        (fun j => (c : ℝ) * data.retainedOffsets j + sC j)
        (fun j => (d : ℝ) * data.retainedOffsets j + sD j)) a :=
    mul_nonneg (pow_nonneg (by positivity) _) hcorr
  by_cases hcs : (c : ℝ) * sigma ≤ 1
  · have h := two_lower_elimination ha hQ hW hL hsize hd hdc TC TD hTC hTD sC sD grid hgrid
      UC UD hUC hUD uC uD data hsigma hcs retained alternative
    have hWpos : 0 < W := by
      exact_mod_cast (Real.rpow_pos_of_pos hQr 100).trans_le hW
    have hsigmaWeak : 1 / (Q : ℝ) ≤ sigma := by
      apply (div_le_iff₀ hQr).2
      simpa only [mul_comm] using
        Drawing.lowerDraw_linear_budget (by omega : 1 ≤ Q) hsigma hsigmaone
    have herr := two_lower_error_budget (r := r) hQ hWpos hL hd hdc grid hgrid hC hcompare
      hsigmaWeak
    linarith
  · push Not at hcs
    have hq := twoLowerQuantity_le_one hQpos L c d TC TD hTC hTD sC sD grid
      (fun j => by have h := (hgrid j).1; omega) UC UD (fun j v hv => (hUC j v hv).le)
      (fun j v hv => (hUD j v hv).le) uC uD data
    have hpow : twoLowerQuantity Q L c d TC TD sC sD grid UC UD uC uD data ^ (2 ^ a) ≤ 1 :=
      pow_le_one₀ (twoLowerQuantity_nonneg ..) hq
    have hpow1 : (1 : ℝ) ≤ 2 ^ (a - 1) := one_le_pow₀ (by norm_num)
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hconst : 640 * (c : ℝ) ≤ lowerErrorConstant a (2 * c * d * r) 1 (2 * c * C) := by
      unfold lowerErrorConstant
      have h2a : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
      have hmain : 640 * (c : ℝ) ≤ (a : ℝ) * 2 ^ (a - 1) * 160 * (((1 : ℕ) : ℝ) + 1) * (2 * c * C) := by
        push_cast
        have hcC : (c : ℝ) ≤ c * C := le_mul_of_one_le_right (by linarith) hC
        have h12 : (1 : ℝ) ≤ (a : ℝ) * 2 ^ (a - 1) := by nlinarith
        nlinarith
      have h3 : (0 : ℝ) ≤ ((2 * c * d * r : ℕ) : ℝ) * 2 ^ a * a := by positivity
      have h4 : (0 : ℝ) ≤ ((2 * c * d * r : ℕ) : ℝ) * 2 ^ a := by positivity
      linarith
    have hone : (1 : ℝ) ≤ lowerErrorConstant a (2 * c * d * r) 1 (2 * c * C) * sigma := by
      nlinarith
    linarith

/-- The two-readout lower moment integrates over a finite data measure on an event (adapted copy
of `Local.integrated_lowerCellAffineQuantity_power_le`). -/
theorem integrated_twoLowerQuantity_power_le {Omega : Type*} [Fintype Omega]
    [MeasurableSpace Omega] [MeasurableSingletonClass Omega] {a r Q W L c d : ℕ}
    (measure : Measure Omega) [IsFiniteMeasure measure]
    (event : Set Omega) (hevent : MeasurableSet event)
    (ha : 0 < a) (hQ : 4 ≤ Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d) (hdc : d ≤ c)
    (TC TD : Fin r → ℕ → ℂ) (hTC : ∀ j v, v < Q → ‖TC j v‖ ≤ 1)
    (hTD : ∀ j v, v < Q → ‖TD j v‖ ≤ 1) (sC sD : Omega → Fin r → ℝ)
    (grid : Fin a → ℕ) (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    (UC UD : Fin a → ℕ → ℂ) (hUC : ∀ j v, v < grid j → ‖UC j v‖ = 1)
    (hUD : ∀ j v, v < grid j → ‖UD j v‖ = 1) (uC uD : Omega → Fin a → ℝ)
    {C sigma : ℝ} (hC : 1 ≤ C) (hcompare : ∀ j, (Q : ℝ) ≤ C * grid j)
    (hsigma : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma) (hsigmaone : sigma ≤ 1)
    (data : Omega → LowerAffineDatum a r)
    (htests : ∀ point ∈ event, SlopeNonresonance Q 50 (data point).retainedSlope 30 ∧
      ∀ j, LowerSlopeAlternative Q 50 ((data point).discardedSlopes j) (data point).retainedSlope) :
    (∫ point in event, twoLowerQuantity Q L c d TC TD (sC point) (sD point) grid UC UD
        (uC point) (uD point) (data point) ^ (2 ^ a) ∂measure) ≤
      (24 / sigma) ^ a *
        (∫ point in event, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
          (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
            (fun j => (c : ℝ) * (data point).retainedOffsets j + sC point j)
            (fun j => (d : ℝ) * (data point).retainedOffsets j + sD point j)) a ∂measure) +
      lowerErrorConstant a (2 * c * d * r) 1 (2 * c * C) * sigma * measure.real event := by
  let F (point : Omega) := twoLowerQuantity Q L c d TC TD (sC point) (sD point) grid UC UD
    (uC point) (uD point) (data point) ^ (2 ^ a)
  let A (point : Omega) := Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
    (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
      (fun j => (c : ℝ) * (data point).retainedOffsets j + sC point j)
      (fun j => (d : ℝ) * (data point).retainedOffsets j + sD point j)) a
  let M : ℝ := (24 / sigma) ^ a
  let E : ℝ := lowerErrorConstant a (2 * c * d * r) 1 (2 * c * C) * sigma
  have hQpos : 0 < Q := by omega
  have hFnonneg (point : Omega) : 0 ≤ F point :=
    pow_nonneg (twoLowerQuantity_nonneg ..) _
  have hFone (point : Omega) : F point ≤ 1 :=
    pow_le_one₀ (twoLowerQuantity_nonneg ..)
      (twoLowerQuantity_le_one hQpos L c d TC TD hTC hTD _ _ grid
        (fun j => by have h := (hgrid j).1; omega) UC UD (fun j v hv => (hUC j v hv).le)
        (fun j v hv => (hUD j v hv).le) _ _ (data point))
  have hFi : Integrable F measure :=
    Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun point => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hFnonneg point)] using hFone point))
  have hAi : Integrable A measure := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ point, ‖A point‖ ≤ B :=
      ⟨∑ point, ‖A point‖, fun point =>
        Finset.single_le_sum (f := fun point => ‖A point‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ point)⟩
    exact Integrable.of_bound (measurable_of_countable A).aestronglyMeasurable B
      (Filter.Eventually.of_forall hB)
  have hpoint (point : Omega) (hpoint : point ∈ event) : F point ≤ M * A point + E :=
    twoLowerQuantity_power_le ha hQ hW hL hsize hd hdc TC TD hTC hTD (sC point) (sD point)
      grid hgrid UC UD hUC hUD (uC point) (uD point) hC hcompare hsigma hsigmaone (data point)
      (htests point hpoint).1 (htests point hpoint).2
  have hRHS : IntegrableOn (fun x => M * A x + E) event measure :=
    ((hAi.const_mul M).add (integrable_const E)).integrableOn
  have h := setIntegral_mono_on hFi.integrableOn hRHS hevent hpoint
  rw [integral_add (hAi.const_mul M).integrableOn (integrable_const E).integrableOn,
    integral_const_mul, setIntegral_const, smul_eq_mul] at h
  simpa only [F, A, M, E, mul_comm (measure.real event) E] using h

end GelfondSarnak.AutomaticOrbits
