import GelfondSarnak.PisotResidues.ResOrbOstDigits
import GelfondSarnak.PisotNumeration.CFOrbModes
import GelfondSarnak.PisotNumeration.CFOrbSmooth
import GelfondSarnak.PisotNumeration.COstREquid

/-!
# Theorem `c:residue-orbits`, Ostrowski branch: smoothing on the circle

Paper, proof of Theorem `c:residue-orbits` (Ostrowski digits): "Off this set, the correction
factor is a function of the prefix, constant on at most `q_L` arcs. Smooth it with Fejér order
`q_L^C` and boundary thickness `q_L^{-C/4}` … The same discrepancy through this frequency range,
after decreasing `ε`, bounds its mean approximation error by a power."

The circle variable is `y(n) = {β + ∑_l a_l α n^{l+1}/T₁}` (for `β = αV(0)/D`, `T₁ = s!D`,
`a_l` the integer row coefficients this is `{αV(n)/D}`, `V(n) = P(n) + b`).

* `rooY`, `rooPoly`, `roo_poly_eval`: the modes `e(κ y(n))` are real polynomial phases of
  degree `≤ s`;
* `roo_unit`: the unit modes on a residue class are `O(X^{1-c₀})` (c:ostrowski-detection's
  Diophantine bound, through `costr_class_mode`);
* `roo_smooth`: the Fejér smoothing (`cfOrb_class_smooth_complex`, `C = 1`, one variable) of a
  function bounded by one and constant off `H` points, against arbitrary weights `|W| ≤ 1` whose
  modes are bounded by `M`.

Deviation from the paper: the smoothing is the grid Fejér smoothing of `c:table-modes` at a scale
`H = X^ε` (as in `c:ostrowski-resonance`, `costr_equid`) instead of Fejér order `q_L^C`; the
level `L` is chosen with `q_L ≍ H`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.PisotNumeration GelfondSarnak.Pisot Finset Polynomial
open scoped ComplexConjugate

/-- The circle variable `{β + ∑_l a_l α n^{l+1}/T₁}`. -/
def rooY (α β : ℝ) {s : ℕ} (aco : Fin s → ℤ) (T₁ n : ℕ) : ℝ :=
  Int.fract (β + ∑ l, (aco l : ℝ) * (α * (n : ℝ) ^ ((l : ℕ) + 1) / T₁))

/-- The real polynomial of the mode `κ`: `κβ + ∑_l κ a_l α n^{l+1}/T₁`. -/
def rooPoly (α β : ℝ) {s : ℕ} (aco : Fin s → ℤ) (T₁ : ℕ) (κ : ℤ) : ℝ[X] :=
  C ((κ : ℝ) * β) + ∑ l : Fin s, monomial ((l : ℕ) + 1) ((κ : ℝ) * aco l * α / T₁)

theorem roo_y_mem (α β : ℝ) {s : ℕ} (aco : Fin s → ℤ) (T₁ n : ℕ) :
    (fun _ : Fin 1 => rooY α β aco T₁ n) ∈ cTermCube (Fin 1) := by
  simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, rooY]
  exact fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem roo_poly_natDegree (α β : ℝ) {s : ℕ} (aco : Fin s → ℤ) (T₁ : ℕ) (κ : ℤ) :
    (rooPoly α β aco T₁ κ).natDegree ≤ s := by
  unfold rooPoly
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_monomial_le _).trans ?_
  have := l.2
  omega

theorem roo_ePhase_int (x : ℝ) (k : ℤ) : ePhase (x + k) = ePhase x := by
  rw [cterm_ePhase_eq_e, cterm_ePhase_eq_e, e_add, e_intCast, mul_one]

/-- The mode `e(κ y(n))` is the polynomial phase `e(rooPoly_κ(n))`. -/
theorem roo_poly_eval (α β : ℝ) {s : ℕ} (aco : Fin s → ℤ) (T₁ : ℕ) (κ : ℤ) (n : ℕ) :
    ePhase ((κ : ℝ) * rooY α β aco T₁ n) = eR ((rooPoly α β aco T₁ κ).eval (n : ℝ)) := by
  have hev : (rooPoly α β aco T₁ κ).eval (n : ℝ) =
      (κ : ℝ) * (β + ∑ l, (aco l : ℝ) * (α * (n : ℝ) ^ ((l : ℕ) + 1) / T₁)) := by
    simp only [rooPoly, eval_add, eval_C, eval_finsetSum, eval_monomial, mul_add, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    ring
  have hy : (κ : ℝ) * rooY α β aco T₁ n =
      (κ : ℝ) * (β + ∑ l, (aco l : ℝ) * (α * (n : ℝ) ^ ((l : ℕ) + 1) / T₁)) +
        ((-(κ * ⌊β + ∑ l, (aco l : ℝ) * (α * (n : ℝ) ^ ((l : ℕ) + 1) / T₁)⌋) : ℤ) : ℝ) := by
    rw [rooY, Int.fract]; push_cast; ring
  rw [hy, roo_ePhase_int, hev, eR, ePhase]

/-- The unit mode `e(κ y(n))` is `e(κβ)` times a mode of the exact circle variables. -/
theorem roo_unit_phase (α β : ℝ) {s : ℕ} (aco : Fin s → ℤ) (T₁ : ℕ) (κ : ℤ) (n : ℕ) :
    eR ((rooPoly α β aco T₁ κ).eval (n : ℝ)) =
      eR ((κ : ℝ) * β) * ePhase (dotR (fun l => κ * aco l) (costrParam α s T₁ n)) := by
  rw [← roo_poly_eval]
  have hy : (κ : ℝ) * rooY α β aco T₁ n =
      ((κ : ℝ) * β + dotR (fun l => κ * aco l) (costrParam α s T₁ n)) +
        ((∑ l, κ * aco l * ⌊α * (n : ℝ) ^ ((l : ℕ) + 1) / T₁⌋ -
          κ * ⌊β + ∑ l, (aco l : ℝ) * (α * (n : ℝ) ^ ((l : ℕ) + 1) / T₁)⌋ : ℤ) : ℝ) := by
    rw [rooY, Int.fract, dotR]
    simp only [costrParam, Int.fract]
    push_cast
    rw [mul_sub, mul_add, Finset.mul_sum]
    have : ∑ i, (κ : ℝ) * (aco i : ℝ) *
        (α * (n : ℝ) ^ ((i : ℕ) + 1) / T₁ - ⌊α * (n : ℝ) ^ ((i : ℕ) + 1) / T₁⌋) =
        ∑ i, (κ : ℝ) * ((aco i : ℝ) * (α * (n : ℝ) ^ ((i : ℕ) + 1) / T₁)) -
          ∑ i, (κ : ℝ) * aco i * ⌊α * (n : ℝ) ^ ((i : ℕ) + 1) / T₁⌋ := by
      rw [← Finset.sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  rw [hy, roo_ePhase_int, cterm_ePhase_eq_e, cterm_ePhase_eq_e, e_add, eR_eq_e]

/-- Paper: c:residue-orbits (proof), "polynomial discrepancy of `αP(n)`, proved from its
Diophantine bound as in Proposition c:ostrowski-resonance": the unit modes of the circle variable
on a residue class. -/
theorem roo_unit {α cL : ℝ} (hcL : 0 < cL)
    (hα : ∀ κ : ℤ, κ ≠ 0 → ∀ u : ℤ, cL / |(κ : ℝ)| ≤ |(κ : ℝ) * α - u|) {s : ℕ}
    (aco : Fin s → ℤ) (haco : aco ≠ 0) :
    ∃ (Km c0 : ℝ) (Alog : ℕ), 0 < Km ∧ 0 < c0 ∧ c0 ≤ 1 / 8 ∧
      ∀ (X : ℝ) (T₁ T K : ℕ) (β : ℝ), 2 ≤ X → 0 < T₁ → 0 < T → 1 ≤ K →
        ((K * ∑ l, (aco l).natAbs : ℕ) : ℝ) * T * T * T₁ ≤ X ^ (1 / 8 : ℝ) →
        ∀ (lo up r : ℕ), 1 ≤ lo → (up : ℝ) ≤ X → r < T →
        ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ K →
          ‖∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
              eR ((rooPoly α β aco T₁ κ).eval (n : ℝ))‖ ≤
            Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ Alog := by
  obtain ⟨Km, c0, Alog, hKm, hc0, hc08, hmode⟩ := costr_class_mode hcL hα s
  refine ⟨Km, c0, Alog, hKm, hc0, hc08, ?_⟩
  intro X T₁ T K β hX hT₁ hT hK hTL lo up r hlo hup hr κ hκ hκK
  have hW1 : 1 ≤ ∑ l, (aco l).natAbs := by
    by_contra h0
    push Not at h0
    apply haco
    funext l
    have : (aco l).natAbs ≤ ∑ l, (aco l).natAbs :=
      Finset.single_le_sum (f := fun l => (aco l).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ l)
    simp only [Pi.zero_apply]
    omega
  have hk : (fun l => κ * aco l) ≠ 0 := by
    intro h0
    apply haco
    funext l
    have := congrFun h0 l
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h hκ
    · exact h
  have hkL : ∀ l, |κ * aco l| ≤ ((K * ∑ l, (aco l).natAbs : ℕ) : ℤ) := by
    intro l
    rw [abs_mul]
    have h1 : |aco l| ≤ ∑ x, |aco x| :=
      Finset.single_le_sum (f := fun x => |aco x|) (fun _ _ => abs_nonneg _) (mem_univ l)
    push_cast
    exact mul_le_mul hκK h1 (abs_nonneg _) (by positivity)
  have hmd := hmode X T₁ T (K * ∑ l, (aco l).natAbs) hX hT₁ hT (Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (by omega))) hTL _ hk hkL .unit lo up r hup hr
  have hsum : ∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
      eR ((rooPoly α β aco T₁ κ).eval (n : ℝ)) =
      eR ((κ : ℝ) * β) * ∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
        ((Targets.ArithmeticWeight.unit.value n : ℝ) : ℂ) *
          ePhase (dotR (fun l => κ * aco l) (costrParam α s T₁ n)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by
      have := (mem_Icc.1 (mem_filter.1 hn).1).1; omega
    rw [roo_unit_phase]
    simp [Targets.ArithmeticWeight.value, hn0]
  rw [hsum, norm_mul, cchar_norm_eR, one_mul]
  exact hmd

/-- Paper: c:residue-orbits (proof), the smoothing of a piecewise constant function of the
circle variable against weights `|W| ≤ 1` (`cfOrb_class_smooth_complex` with `C = 1` on the
one-dimensional cube). -/
theorem roo_smooth {H : ℝ} (hH : 2 ≤ H) (α β : ℝ) {s : ℕ} (aco : Fin s → ℤ) (T₁ : ℕ)
    {f : (Fin 1 → ℝ) → ℂ} (hf1 : ∀ t, ‖f t‖ ≤ 1) (hpw : CTermPiecewise f H) (I : Finset ℕ)
    (W : ℕ → ℂ) (hW : ∀ n, ‖W n‖ ≤ 1) {M MU : ℝ} (hM0 : 0 ≤ M) (hMU0 : 0 ≤ MU)
    (hM : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ I, W n * eR ((rooPoly α β aco T₁ κ).eval (n : ℝ))‖ ≤ M)
    (hMc : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ I, conj (W n) * eR ((rooPoly α β aco T₁ κ).eval (n : ℝ))‖ ≤ M)
    (hMU : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ I, eR ((rooPoly α β aco T₁ κ).eval (n : ℝ))‖ ≤ MU) :
    ‖∑ n ∈ I, W n * f (fun _ => rooY α β aco T₁ n) -
        cTermHaar f * ∑ n ∈ I, W n‖ ≤
      2 * (cfOrbCH 1 * (H ^ 6)⁻¹ * (I.card : ℝ) +
        5 * ((((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (M + MU))) := by
  set K := cfOrbK H 1 1 with hK
  have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hfreq : ∀ (K' : ℕ) (j : Fin 1 → Fin (K' + 1) × Fin (K' + 1)), freqF j ≠ 0 →
      freqF j 0 ≠ 0 ∧ |freqF j 0| ≤ K' := by
    intro K' j hj
    refine ⟨fun h0 => hj (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl), ?_⟩
    simp only [freqF]
    have h1 := (j 0).1.2
    have h2 := (j 0).2.2
    rw [abs_le]
    constructor <;> omega
  have hdot : ∀ (K' : ℕ) (j : Fin 1 → Fin (K' + 1) × Fin (K' + 1)) (n : ℕ),
      ePhase (dotR (freqF j) (fun _ : Fin 1 => rooY α β aco T₁ n)) =
        eR ((rooPoly α β aco T₁ (freqF j 0)).eval (n : ℝ)) := by
    intro K' j n
    rw [← roo_poly_eval]
    simp [dotR]
  have hKK : cfOrbK H 1 (Fintype.card (Fin 1)) = K := by rw [hcard]
  have hMU' : 0 ≤ M + MU := by linarith
  have key := cfOrb_class_smooth_complex hH 1 le_rfl (by rw [hcard]) hf1 (by rwa [pow_one]) I W
    (fun _ => 1) (fun n => hW n) (fun n => fun _ => rooY α β aco T₁ n)
    (fun n => roo_y_mem α β aco T₁ n) hMU'
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hfreq _ j hj
      replace h2 := h2.trans (le_of_eq (congrArg (fun x : ℕ => (x : ℤ)) hKK))
      beta_reduce
      simp_rw [hdot _ j]
      exact (hM _ h1 h2).trans (by linarith))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hfreq _ j hj
      replace h2 := h2.trans (le_of_eq (congrArg (fun x : ℕ => (x : ℤ)) hKK))
      beta_reduce
      simp_rw [hdot _ j]
      exact (hMc _ h1 h2).trans (by linarith))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hfreq _ j hj
      replace h2 := h2.trans (le_of_eq (congrArg (fun x : ℕ => (x : ℤ)) hKK))
      beta_reduce
      simp_rw [hdot _ j]
      simp only [Complex.ofReal_one, one_mul]
      exact (hMU _ h1 h2).trans (by linarith))
  rw [hcard, pow_one, mul_one] at key
  simpa only [sum_const, nsmul_eq_mul, mul_one] using key

end GelfondSarnak.PisotResidues
