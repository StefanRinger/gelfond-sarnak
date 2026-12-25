import GelfondSarnak.AutomaticOrbits.ComparePolyFamily
import GelfondSarnak.Transfer.RationalAffineTests

/-!
# Affine local data: rescaled fixed parameters, grids and the four tests

Paper, §`b:affine-models`: "`h_{b,a} = 10`, `0 < ε₀ ≤ 10⁻⁶ Λ₀`, `H_a = ⌈10 log_{Q_a} N⌉`,
`h_* = ⌈5 log_Q N⌉`, … Test (ii) is exact, with `Ω_{i,a} = α m_i L` and zero residual on the
entire real range. Test (iv) is empty."

The configurations of `CmpTranslation` carry grids at the prescribed exponent
`localEpsilon fixed` (`= 10⁻⁶` in degree one), while the paper's affine preparation uses the
smaller `ε₀ ≤ 10⁻⁶ Λ₀`. Both descriptions agree after rescaling: with `λ ε₀ = 10⁻⁶`, the fixed
parameters `cmpAffineFixed` have heights `10 λ` and window length `λ L_*`, and at the scale
`N' = N^{1/λ}` they produce exactly the radices `Q, Q_a`, the heights `H_a, h_*, m'_a`, the
modulus `M_0` and the target modulus `T_*` of the paper's grid at `(ε₀, N)`. Only the outer
sample length changes, from `⌊N²⌋` to `⌊N'²⌋`, which the affine tests do not see (zero
residual, slopes independent of the outer sample). The local window theorem and the cell theorem
apply to `cmpAffineFixed` at its own exponent, so no smaller-epsilon cell theorem is needed.

* `cmpAffineFixed`, `cmpAffineFixed_localEpsilon`;
* `cmp_affine_radix_eq`, `cmp_affine_baseRadix_eq`, `cmp_affine_upperHeight_eq`,
  `cmpAffineGrid` (the transported grid), `cmp_affine_targetModulus_eq`;
* `cmpAffineDatum` (the models `α m_g (n + L z) + β_a` with an arbitrary twist);
* `cmp_affine_localHypotheses`: off `rationalAffineBadParam` all four tests hold.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter

/-- The prescribed local exponent in degree one, `10⁻⁶`. -/
def cmpAffineEps : ℝ := 1 / 1000000

theorem cmpAffineEps_pos : 0 < cmpAffineEps := by norm_num [cmpAffineEps]

/-- Paper: §`b:affine-models`. The affine fixed parameters rescaled by `λ ≥ 1`: lower heights
`10 λ`, window length `λ L_*`, retained set `{(groups, *)}`. -/
def cmpAffineFixed (shape : LocalShape) (star : Fin shape.baseCount) (w : ℝ) (hw : 11 < w)
    (lam : ℝ) (hlam : 1 ≤ lam) : LocalFixed shape where
  heightScale := fun _ => 10 * lam
  heightScale_pos := fun _ => by linarith
  windowLength := lam * w
  windowLength_large := fun _ => by nlinarith
  testPower := 1 / 10
  testPower_pos := by norm_num
  testPower_le := le_rfl
  reference := (⟨shape.groups - 1, by have := shape.groups_one_or_two; omega⟩,
    ⟨star, ⟨0, shape.positionCount_pos star⟩⟩)
  reference_last_group := by have := shape.groups_one_or_two; dsimp only; omega
  retained := {(⟨shape.groups - 1, by have := shape.groups_one_or_two; omega⟩,
    ⟨star, ⟨0, shape.positionCount_pos star⟩⟩)}
  reference_mem := Finset.mem_singleton_self _
  retained_group_base := by
    intro label hlabel
    rw [Finset.mem_singleton.mp hlabel]
    exact ⟨rfl, rfl⟩
  massBound := 6
  massBound_pos := by norm_num
  badBound := 1
  badBound_pos := by norm_num
  offsetBound := 6
  offsetBound_pos := by norm_num

theorem cmp_positiveMinimum_eq_one {values : List ℝ} (h : ∀ x ∈ values, 1 ≤ x) :
    positiveMinimum values = 1 := by
  induction values with
  | nil => rfl
  | cons x xs ih =>
    change min x (positiveMinimum xs) = 1
    rw [ih (fun y hy => h y (by simp [hy]))]
    exact min_eq_right (h x (by simp))

/-- In degree one the rescaled parameters have the prescribed exponent `10⁻⁶`. -/
theorem cmpAffineFixed_localEpsilon {shape : LocalShape} (hs : shape.degree = 1)
    (star : Fin shape.baseCount) {w : ℝ} (hw : 11 < w) {lam : ℝ} (hlam : 1 ≤ lam) :
    localEpsilon (cmpAffineFixed shape star w hw lam hlam) = cmpAffineEps := by
  have hmin : minimumHeight (cmpAffineFixed shape star w hw lam hlam) = 1 := by
    apply cmp_positiveMinimum_eq_one
    intro x hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    change 1 ≤ 10 * lam
    linarith
  unfold localEpsilon
  rw [ite_eq_left hs]
  unfold affineEpsilon
  rw [hmin, hs]
  norm_num [cmpAffineEps]

section Transport

variable {shape : LocalShape} (hs : shape.degree = 1) (star : Fin shape.baseCount) {w : ℝ}
  (hw : 11 < w) {lam : ℝ} (hlam : 1 ≤ lam) {ε₀ : ℝ} (hlamEq : lam * ε₀ = cmpAffineEps)
  {N : ℝ} (hN : 0 < N)

include hs hlamEq hN in
/-- The radix of the rescaled parameters at `N^{1/λ}` is the paper's radix at `(ε₀, N)`. -/
theorem cmp_affine_radix_eq :
    localRadix (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) =
      localRadix (rationalAffineLocalFixed shape star w hw) ε₀ N := by
  rw [cmpAffineFixed_localEpsilon hs]
  have hlam0 : lam ≠ 0 := by linarith
  show shape.base star ^ (Int.floor (cmpAffineEps * (Real.log (N ^ lam⁻¹) /
      Real.log (shape.base star : ℝ)))).toNat =
    shape.base star ^ (Int.floor (ε₀ * (Real.log N / Real.log (shape.base star : ℝ)))).toNat
  rw [Real.log_rpow hN, ← hlamEq]
  congr 3
  field_simp

include hs hlamEq hN in
theorem cmp_affine_baseRadix_eq (a : Fin shape.baseCount) :
    localBaseRadix (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) a =
      localBaseRadix (rationalAffineLocalFixed shape star w hw) ε₀ N a := by
  unfold localBaseRadix
  rw [cmp_affine_radix_eq hs star hw hlam hlamEq hN]

include hs hlamEq hN in
theorem cmp_affine_upperHeight_eq (a : Fin shape.baseCount) :
    localUpperHeight (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) a =
      localUpperHeight (rationalAffineLocalFixed shape star w hw) ε₀ N a := by
  unfold localUpperHeight
  rw [cmp_affine_baseRadix_eq hs star hw hlam hlamEq hN a]
  have hlam0 : lam ≠ 0 := by linarith
  show (Int.ceil (lam * w * (Real.log (N ^ lam⁻¹) / _))).toNat =
    (Int.ceil (w * (Real.log N / _))).toNat
  rw [Real.log_rpow hN]
  congr 2
  field_simp

include hs hlamEq hN in
theorem cmp_affine_innerLength_eq :
    localInnerLength (cmpAffineFixed shape star w hw lam hlam)
        (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) =
      localInnerLength (rationalAffineLocalFixed shape star w hw) ε₀ N := by
  unfold localInnerLength
  rw [cmp_affine_radix_eq hs star hw hlam hlamEq hN]

/-- The paper's grid at `(ε₀, N)` as a grid of the rescaled parameters at `N^{1/λ}`: the same
lower heights, retained height and common modulus. -/
def cmpAffineGrid (grid : LocalGrid (rationalAffineLocalFixed shape star w hw) ε₀ N) :
    LocalGrid (cmpAffineFixed shape star w hw lam hlam)
      (localEpsilon (cmpAffineFixed shape star w hw lam hlam)) (N ^ lam⁻¹) where
  lowerHeight := grid.lowerHeight
  lowerHeight_pos := grid.lowerHeight_pos
  lowerHeight_near := by
    intro a
    rw [cmp_affine_baseRadix_eq hs star hw hlam hlamEq hN a]
    have h := grid.lowerHeight_near a
    have hlam0 : lam ≠ 0 := by linarith
    have heq : (cmpAffineFixed shape star w hw lam hlam).heightScale a *
        (Real.log (N ^ lam⁻¹) /
          Real.log (localBaseRadix (rationalAffineLocalFixed shape star w hw) ε₀ N a : ℝ)) =
        (rationalAffineLocalFixed shape star w hw).heightScale a *
          (Real.log N /
            Real.log (localBaseRadix (rationalAffineLocalFixed shape star w hw) ε₀ N a : ℝ)) := by
      show 10 * lam * _ = 10 * _
      rw [Real.log_rpow hN]
      field_simp
    rw [heq]
    exact h
  retainedHeight := grid.retainedHeight
  retainedHeight_pos := grid.retainedHeight_pos
  retainedHeight_le := grid.retainedHeight_le
  commonModulus := grid.commonModulus
  commonModulus_pos := grid.commonModulus_pos
  lowerModulus_dvd := by
    intro a
    rw [cmp_affine_baseRadix_eq hs star hw hlam hlamEq hN a]
    exact grid.lowerModulus_dvd a

theorem cmp_affine_targetModulus_eq
    (grid : LocalGrid (rationalAffineLocalFixed shape star w hw) ε₀ N) :
    (cmpAffineGrid hs star hw hlam hlamEq hN grid).targetModulus = grid.targetModulus := by
  unfold LocalGrid.targetModulus
  rw [cmp_affine_radix_eq hs star hw hlam hlamEq hN]
  rfl

end Transport

/-- Paper: §`b:affine-models`. The affine model `z ↦ α m_g (n + L z) + β_a` in every label
`(g, a, 0)`, with step one, return modulus one and an arbitrary twist of admissible degree. -/
def cmpAffineDatum (shape : LocalShape) (hs : shape.degree = 1) (alpha : ℝ) (halpha : 0 < alpha)
    (mult : Fin shape.groups → ℕ) (hmult : ∀ g, 1 ≤ mult g) (origin : ℝ) (Ld : ℕ)
    (hLd : 1 ≤ Ld) (beta : Fin shape.baseCount → ℝ) (twist : Polynomial ℝ)
    (htwist : twist.natDegree ≤ shape.twistDegree) : LocalDatum shape where
  polynomial := fun label =>
    C (alpha * (mult label.1 : ℝ) * (Ld : ℝ)) * X +
      C (alpha * (mult label.1 : ℝ) * origin + beta label.2.1)
  exactDegree := fun label => by
    have hcoeff : alpha * (mult label.1 : ℝ) * (Ld : ℝ) ≠ 0 := by
      have hmg : (0 : ℝ) < mult label.1 := by exact_mod_cast hmult label.1
      have hst : (0 : ℝ) < Ld := by exact_mod_cast hLd
      positivity
    rw [hs, natDegree_add_C, natDegree_C_mul_X _ hcoeff]
  leading := fun g => alpha * (mult g : ℝ) * (Ld : ℝ)
  leading_eq := fun label => by
    have hcoeff : alpha * (mult label.1 : ℝ) * (Ld : ℝ) ≠ 0 := by
      have hmg : (0 : ℝ) < mult label.1 := by exact_mod_cast hmult label.1
      have hst : (0 : ℝ) < Ld := by exact_mod_cast hLd
      positivity
    rw [leadingCoeff, natDegree_add_C, natDegree_C_mul_X _ hcoeff, coeff_add,
      coeff_C_of_ne_zero one_ne_zero, add_zero, coeff_C_mul, coeff_X_one, mul_one]
  step := 1
  step_pos := le_rfl
  returnModulus := 1
  returnModulus_pos := le_rfl
  twist := twist
  twistDegree_le := htwist

theorem cmpAffineDatum_eval (shape : LocalShape) (hs : shape.degree = 1) (alpha : ℝ)
    (halpha : 0 < alpha) (mult : Fin shape.groups → ℕ) (hmult : ∀ g, 1 ≤ mult g) (origin : ℝ)
    (Ld : ℕ) (hLd : 1 ≤ Ld) (beta : Fin shape.baseCount → ℝ) (twist : Polynomial ℝ)
    (htwist : twist.natDegree ≤ shape.twistDegree) (label : LocalLabel shape) (z : ℝ) :
    ((cmpAffineDatum shape hs alpha halpha mult hmult origin Ld hLd beta twist
        htwist).polynomial label).eval z =
      alpha * (mult label.1 : ℝ) * (origin + (Ld : ℝ) * z) + beta label.2.1 := by
  simp only [cmpAffineDatum, eval_add, eval_mul, eval_C, eval_X]
  ring

/-- Paper: §`b:affine-models`, the four tests. For data of affine models with step one and
return modulus one whose slopes are `α · (m_{fixed} v)` in the reference group and
`α · m_{const}(g)` elsewhere, and for a parameter `v` off `rationalAffineBadParam` at the paper's
grid, the transported grid satisfies all four local tests: (i) the upper root tests, (ii) the
exact affine form, (iii) the near and mixed lower slope tests (empty exceptional event), and
(iv) the empty offset test. -/
theorem cmp_affine_localHypotheses {shape : LocalShape} (hs : shape.degree = 1)
    (hpositions : ∀ a, shape.positionCount a = 1) (star : Fin shape.baseCount) {w : ℝ}
    (hw : 11 < w) {lam : ℝ} (hlam : 1 ≤ lam) {ε₀ : ℝ} (hlamEq : lam * ε₀ = cmpAffineEps)
    {N : ℝ} (hN : 0 < N) (hN1 : 1 ≤ N)
    (grid : LocalGrid (rationalAffineLocalFixed shape star w hw) ε₀ N)
    {As : ℤ} {Bs : ℕ} {mFixed : ℕ} {mConst : Fin shape.groups → ℕ} {v : ℕ}
    (hgood : ¬ rationalAffineBadParam star w hw grid As Bs mFixed mConst v)
    {count : ℕ} (data : LocalData shape count) (hmass : ∑ i, data.mass i ≤ 6)
    (hstep : ∀ i, (data.datum i).step = 1)
    (hreturn : ∀ i, (data.datum i).returnModulus = 1)
    (haff : ∀ i label z, ((data.datum i).polynomial label).eval z =
      ((data.datum i).polynomial label).eval 0 + (data.datum i).leading label.1 * z)
    (hlead : ∀ i g, (data.datum i).leading g = (As : ℝ) / (Bs : ℝ) *
      (if g = (rationalAffineLocalFixed shape star w hw).reference.1 then
        ((mFixed : ℝ) * (v : ℝ)) else (mConst g : ℝ))) :
    LocalHypotheses (cmpAffineGrid hs star hw hlam hlamEq hN grid) data := by
  have hQ := cmp_affine_radix_eq hs star hw hlam hlamEq hN
  have hQa := cmp_affine_baseRadix_eq hs star hw hlam hlamEq hN
  have hup := cmp_affine_upperHeight_eq hs star hw hlam hlamEq hN
  have hT := cmp_affine_targetModulus_eq hs star hw hlam hlamEq hN grid
  have hlam0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨hmass, fun i _ => ⟨?_, ?_⟩,
    ⟨fun i _ label => (data.datum i).leading label.1,
      rationalAffine_localAffineForm _ data hstep haff, ?_⟩, ?_⟩
  · rw [hreturn i, Nat.cast_one]
    exact Real.one_le_rpow (Real.one_le_rpow hN1 hlam0) (by norm_num)
  · rw [LocalRootTests, ite_eq_left hs]
    refine ⟨hreturn i, fun g a h hh1 hh2 k l hk hl1 hl2 => ?_⟩
    rw [hQ] at hk hl2 ⊢
    rw [hup] at hh2
    by_contra hlt
    push Not at hlt
    apply hgood
    left
    refine ⟨g, a, h, hh1, hh2, k, l, hk, hl1, hl2, ?_⟩
    have hexpr : localRootExpression (cmpAffineGrid hs star hw hlam hlamEq hN grid)
        (data.datum i) g a h k l =
        (k : ℝ) * (data.datum i).leading g /
            (localBaseRadix (rationalAffineLocalFixed shape star w hw) ε₀ N a : ℝ) ^ h +
          (l : ℝ) * (data.datum i).leading
              (rationalAffineLocalFixed shape star w hw).reference.1 /
            (grid.targetModulus : ℝ) := by
      unfold localRootExpression
      rw [hreturn i, hQa a, hT]
      simp only [Nat.cast_one, one_pow, one_mul]
      rfl
    rw [hexpr, hlead i g, hlead i _, ite_eq_left rfl] at hlt
    simpa using hlt
  · refine ⟨∅, ?_, fun i _ x _ label h hh1 hh2 => ⟨?_, ?_⟩⟩
    · simp only [localEventMass, Finset.notMem_empty, ite_false, Finset.sum_const_zero,
        zero_div, mul_zero]
      exact div_nonneg (cmpAffineFixed shape star w hw lam hlam).badBound_pos.le
        (Nat.cast_nonneg _)
    · intro hnear k hk1 hk2
      rw [hQ] at hk2 ⊢
      rw [hQa]
      have hg_eq : label.1 = (rationalAffineLocalFixed shape star w hw).reference.1 :=
        ((cmpAffineFixed shape star w hw lam hlam).retained_group_base label hnear.1).1
      have ha_eq : label.2.1 = star :=
        ((cmpAffineFixed shape star w hw lam hlam).retained_group_base label hnear.1).2
      by_contra hlt
      push Not at hlt
      apply hgood
      right
      left
      refine ⟨h, hh1, ha_eq ▸ hh2, hnear.2, k, hk1, hk2, ?_⟩
      rw [hlead i label.1, ite_eq_left hg_eq] at hlt
      simpa [ha_eq] using hlt
    · intro hnot k l hk1 hk2 hl1 hl2
      rw [hQ] at hk2 hl2 ⊢
      rw [hQa, hT]
      by_contra hlt
      push Not at hlt
      apply hgood
      right
      right
      have hnot' : ¬ (label.1 = (rationalAffineLocalFixed shape star w hw).reference.1 ∧
          label.2.1 = star ∧ |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8) := by
        rintro ⟨hg, ha, hd⟩
        apply hnot
        refine ⟨?_, hd⟩
        have hmem : label = (cmpAffineFixed shape star w hw lam hlam).reference := by
          rcases label with ⟨lg, la, lj⟩
          dsimp only at hg ha
          have h1 : lj.val = 0 := by
            have h3 := lj.isLt
            have h4 := hpositions la
            omega
          subst ha
          refine Prod.ext hg (Sigma.ext rfl ?_)
          exact heq_of_eq (Fin.ext h1)
        rw [hmem]
        exact (cmpAffineFixed shape star w hw lam hlam).reference_mem
      refine ⟨label.1, label.2.1, h, hh1, hh2, hnot', k, l, hk1, hk2, hl1, hl2, ?_⟩
      have href : (cmpAffineFixed shape star w hw lam hlam).reference.1 =
          (rationalAffineLocalFixed shape star w hw).reference.1 := rfl
      rw [hlead i label.1, hlead i _, ite_eq_left href] at hlt
      simpa using hlt
  · intro label hmem hne
    exact absurd (Finset.mem_singleton.mp hmem) hne

end GelfondSarnak.AutomaticOrbits
