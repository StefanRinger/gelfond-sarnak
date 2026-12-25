import GelfondSarnak.PisotResidues.ResOrbOstMain
import GelfondSarnak.PisotResidues.ResidueOrbits
import GelfondSarnak.PisotNumeration.CXFasPower
import GelfondSarnak.PisotNumeration.COstRFourier

/-!
# Theorem `c:residue-orbits`, Ostrowski branch

Paper, Appendix `pisot.tex`, Theorem `c:residue-orbits` (Ostrowski digits): for bounded partial
quotients with (c:ostrowski-density) and a fixed `m ≥ 2`, the residues `z_α(v) mod m` satisfy the
power estimate for fixed cylinders on the orbit closure and the qualitative clause for continuous
observables, using Dirichlet GRH.

Proof, as in the paper: "Expand the cylinder indicator into additive characters modulo `m`";
a cylinder `Φ(a(v), …, a(v+h−1))` of `a = z_α mod m` is a finite linear combination of the
characters `e(∑_{j<h} k_j z_α(v+j)/m)`, `0 ≤ k_j < m` (`roo_cyl_fourier`); each character has the
power bound of `ResOrbOstMain` (`roo_main`), uniformly in the shift `b ≥ 0`; finitely many
characters give one exponent (`roo_family`). "For constant `P` use Theorem `a:polynomial-twist`"
(`cxfas_const_power`). "Uniformity in `b ≥ 0` gives all orbit points" (`cfOrb_sum_closure`).
The qualitative clause follows from the power estimate by cylinder approximation
(`ro_qualProg_of_power`).

* `cresidueOrbitsOst_holds : CResidueOrbitsOstStatement`;
* `cresidueOrbits_holds : CResidueOrbitsStatement` (Theorem `c:residue-orbits` in full
  generality, with the branches `z_+` and `z_G` from Main Theorem C (ii)).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Targets Finset

/-! ### Fourier expansion of a residue cylinder -/

/-- For `0 ≤ w < m`: `z ≡ w (mod m)` iff the residue of `z` is `w`. -/
theorem roo_ind_val {m : ℕ} (hm : 1 ≤ m) (z : ℤ) {w : ℕ} (hw : w < m) :
    costrInd m z (w : ℤ) = if ((z : ZMod m).val = w) then 1 else 0 := by
  have : NeZero m := ⟨by omega⟩
  unfold costrInd
  have hiff : z ≡ (w : ℤ) [ZMOD m] ↔ (z : ZMod m).val = w := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
    constructor
    · intro h; rw [h, ZMod.val_natCast_of_lt hw]
    · intro h; rw [← h, ZMod.natCast_zmod_val]
  by_cases h : (z : ZMod m).val = w
  · have h2 : z ≡ (w : ℤ) [ZMOD m] := hiff.2 h
    simp [h, h2]
  · have h2 : ¬ z ≡ (w : ℤ) [ZMOD m] := fun h' => h (hiff.1 h')
    simp [h, h2]

/-- A cylinder of residues is the sum over the residue words `w` of `Φ(w)` times the indicator of
`z ≡ w (mod m)`. -/
theorem roo_cyl_ind {m : ℕ} (hm : 1 ≤ m) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (zs : Fin h → ℤ) :
    Φ (fun i => (((zs i : ZMod m).val : ℕ) : ℂ)) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin h => range m),
        Φ (fun i => ((w i : ℕ) : ℂ)) * ∏ i, costrInd m (zs i) (w i : ℤ) := by
  have : NeZero m := ⟨by omega⟩
  set w₀ : Fin h → ℕ := fun i => (zs i : ZMod m).val with hw₀def
  have hw₀ : w₀ ∈ Fintype.piFinset (fun _ : Fin h => range m) :=
    Fintype.mem_piFinset.2 fun i => mem_range.2 (ZMod.val_lt _)
  rw [Finset.sum_eq_single_of_mem w₀ hw₀]
  · have h1 : ∏ i, costrInd m (zs i) (w₀ i : ℤ) = 1 := Finset.prod_eq_one fun i _ => by
      rw [roo_ind_val hm _ (ZMod.val_lt _)]
      simp
    rw [h1, mul_one]
  · intro w hw hne
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ w₀ i := by
      by_contra hc
      push Not at hc
      exact hne (funext hc)
    have hwi : w i < m := mem_range.1 (Fintype.mem_piFinset.1 hw i)
    have h0 : costrInd m (zs i) (w i : ℤ) = 0 := by
      have hne' : ¬ ((zs i : ZMod m).val = w i) := fun h' => hi h'.symm
      rw [roo_ind_val hm _ hwi]
      simp [hne']
    rw [Finset.prod_eq_zero (mem_univ i) h0, mul_zero]

/-- The product of the indicators `z_i ≡ w_i (mod m)` as a sum of additive characters. -/
theorem roo_prod_ind {m : ℕ} (hm : 1 ≤ m) {h : ℕ} (zs : Fin h → ℤ) (w : Fin h → ℕ) :
    ∏ i, costrInd m (zs i) (w i : ℤ) =
      ∑ kk ∈ Fintype.piFinset (fun _ : Fin h => range m),
        ((m : ℂ)⁻¹) ^ h * eR (-(∑ i, (kk i : ℝ) * (w i : ℝ) / m)) *
          eR (∑ i, ((kk i : ℝ) / m) * (zs i : ℝ)) := by
  simp_rw [costr_ind_fourier hm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_univ_sum, Finset.mul_sum]
  refine sum_congr rfl fun kk _ => ?_
  rw [costs_eR_sum, mul_assoc, ← roo_eR_add]
  congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The coefficient of the character `e(∑_j k_j z_j/m)` in the expansion of the cylinder `Φ`. -/
def rooGam (m : ℕ) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (kk : Fin h → ℕ) : ℂ :=
  ∑ w ∈ Fintype.piFinset (fun _ : Fin h => range m),
    Φ (fun i => ((w i : ℕ) : ℂ)) * (((m : ℂ)⁻¹) ^ h * eR (-(∑ i, (kk i : ℝ) * (w i : ℝ) / m)))

/-- Paper: c:residue-orbits (proof): "Expand the cylinder indicator into additive characters
modulo `m`": `Φ(z_0 mod m, …, z_{h−1} mod m) = ∑_{0 ≤ k_j < m} γ_k e(∑_j k_j z_j/m)`. -/
theorem roo_cyl_fourier {m : ℕ} (hm : 1 ≤ m) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (zs : Fin h → ℤ) :
    Φ (fun i => (((zs i : ZMod m).val : ℕ) : ℂ)) =
      ∑ kk ∈ Fintype.piFinset (fun _ : Fin h => range m),
        rooGam m Φ kk * eR (∑ i, ((kk i : ℝ) / m) * (zs i : ℝ)) := by
  rw [roo_cyl_ind hm Φ zs]
  simp_rw [roo_prod_ind hm, Finset.mul_sum, rooGam, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun kk _ => sum_congr rfl fun w _ => ?_
  ring

/-! ### Finitely many characters -/

variable {a : ℕ → ℕ} {A : ℕ}

/-- Finitely many characters `e(∑_j k_j z_α(v+j)/m)` have a common power bound. -/
theorem roo_family (hb : Bounded a A) (hdens : DensityCondition a A) {m : ℕ} (hm : 1 ≤ m)
    {h : ℕ} {P : Polynomial ℚ} (hPi : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hnn' : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (kd : ℕ) (s : Finset (Fin h → ℕ)) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → ∀ (b : ℕ) (u : ArithmeticWeight),
      (u = .moebius ∨ u = .liouville) → ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ kd → ∀ kk ∈ s,
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            eR (∑ i, ((kk i : ℝ) / m) * (z a (rooV P b n + i) : ℝ))‖ ≤ C * X ^ (1 - η) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, 0, one_pos, le_rfl, fun _ _ _ _ _ _ _ _ _ kk hk => absurd hk (notMem_empty kk)⟩
  | insert k₀ s _ ih =>
    obtain ⟨η₁, C₁, hη₁, hC₁, h1⟩ := ih
    obtain ⟨η₂, C₂, hη₂, h2⟩ := roo_main hb hdens hm k₀ hPi hdeg hnn' kd
    refine ⟨min η₁ η₂, C₁ + max C₂ 0, lt_min hη₁ hη₂, by positivity,
      fun X hX b u hu cut hcut Q₀ hQ₀ kk hk => ?_⟩
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hE0 : 0 ≤ X ^ (1 - min η₁ η₂) := Real.rpow_nonneg (by linarith) _
    have hr1 : X ^ (1 - η₁) ≤ X ^ (1 - min η₁ η₂) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left η₁ η₂])
    have hr2 : X ^ (1 - η₂) ≤ X ^ (1 - min η₁ η₂) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right η₁ η₂])
    rcases mem_insert.1 hk with rfl | hk
    · calc _ ≤ C₂ * X ^ (1 - η₂) := h2 X hX b u hu cut hcut Q₀ hQ₀
        _ ≤ max C₂ 0 * X ^ (1 - η₂) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ max C₂ 0 * X ^ (1 - min η₁ η₂) := mul_le_mul_of_nonneg_left hr2 (le_max_right _ _)
        _ ≤ (C₁ + max C₂ 0) * X ^ (1 - min η₁ η₂) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hE0
    · calc _ ≤ C₁ * X ^ (1 - η₁) := h1 X hX b u hu cut hcut Q₀ hQ₀ kk hk
        _ ≤ C₁ * X ^ (1 - min η₁ η₂) := mul_le_mul_of_nonneg_left hr1 hC₁
        _ ≤ (C₁ + max C₂ 0) * X ^ (1 - min η₁ η₂) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_max_right _ _)) hE0

/-! ### The cylinder estimate on the shifts -/

/-- The cylinder readout along the shifted orbit of the residue sequence. -/
theorem roo_cyl_shift (m : ℕ) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (p b : ℕ) :
    cfOrbCyl Φ (cfOrbShift p (cfOrbShift b (resModSeq m fun v => (z a v : ℤ)))) =
      Φ (fun i => (((((z a (b + p + i) : ℕ) : ℤ) : ZMod m).val : ℕ) : ℂ)) := by
  simp only [cfOrbCyl, cfOrbShift, resModSeq]
  congr 1
  funext j
  rw [Nat.add_assoc]

/-- Paper: c:residue-orbits (proof), Ostrowski digits: for a nonconstant integer-valued `P ≥ 0`
on the positive integers and a fixed cylinder `Φ`, the twisted sums of
`Φ(a(v), …, a(v+h−1))` at `v = P(n) + b`, `a = z_α mod m`, are `O(X^{1−η})`, uniformly in the
shift `b ≥ 0`, `u ∈ {μ, λ}`, cuts in `[1, X]` and real twists of degree `≤ k`. -/
theorem roo_shift_bound (hb : Bounded a A) (hdens : DensityCondition a A) {m : ℕ} (hm : 1 ≤ m)
    {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {P : Polynomial ℚ} (hPi : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hnn' : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (kd : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ArithmeticWeight,
      (u = .moebius ∨ u = .liouville) → ∀ (b : ℕ) (cut : ProgressionCut), cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ kd →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat
              (cfOrbShift b (resModSeq m fun v => (z a v : ℤ))))‖ ≤ C * X ^ (1 - η) := by
  classical
  set S := Fintype.piFinset (fun _ : Fin h => range m) with hSdef
  obtain ⟨η, C, hη, hC, hall⟩ := roo_family hb hdens hm hPi hdeg hnn' kd S
  set G : ℝ := ∑ kk ∈ S, ‖rooGam m Φ kk‖ with hGdef
  have hG : 0 ≤ G := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨η, G * C, hη, fun X hX u hu b cut hcut Q₀ hQ₀ => ?_⟩
  have hpt : ∀ n, cfOrbCyl Φ (cfOrbShift (intEval P n).toNat
      (cfOrbShift b (resModSeq m fun v => (z a v : ℤ)))) =
      ∑ kk ∈ S, rooGam m Φ kk * eR (∑ i, ((kk i : ℝ) / m) * (z a (rooV P b n + i) : ℝ)) := by
    intro n
    rw [roo_cyl_shift, roo_cyl_fourier hm Φ (fun i => ((z a (b + (intEval P n).toNat + i) : ℕ) : ℤ))]
    refine sum_congr rfl fun kk _ => ?_
    simp only [Int.cast_natCast, rooV]
  have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
      cfOrbCyl Φ (cfOrbShift (intEval P n).toNat
        (cfOrbShift b (resModSeq m fun v => (z a v : ℤ)))) =
      ∑ kk ∈ S, rooGam m Φ kk * ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) *
        eR (Q₀.eval (n : ℝ)) * eR (∑ i, ((kk i : ℝ) / m) * (z a (rooV P b n + i) : ℝ)) := by
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun kk _ => sum_congr rfl fun n _ => ?_
    ring
  rw [hsum]
  have hE0 : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg (by linarith) _
  calc _ ≤ ∑ kk ∈ S, ‖rooGam m Φ kk * ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) *
        eR (Q₀.eval (n : ℝ)) * eR (∑ i, ((kk i : ℝ) / m) * (z a (rooV P b n + i) : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ kk ∈ S, ‖rooGam m Φ kk‖ * (C * X ^ (1 - η)) := by
        refine sum_le_sum fun kk hk => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hall X hX b u hu cut hcut Q₀ hQ₀ kk hk) (norm_nonneg _)
    _ = G * C * X ^ (1 - η) := by rw [← Finset.sum_mul, hGdef]; ring

/-! ### The theorem -/

/-- Paper: c:residue-orbits, Ostrowski branch, power clause (form `CXStmtOrbPower`): the residues
`z_α(v) mod m` (`m ≥ 1`) for bounded partial quotients with (c:ostrowski-density). -/
theorem roo_orbPower (hb : Bounded a A) (hdens : DensityCondition a A) {m : ℕ} (hm : 1 ≤ m) :
    CXStmtOrbPower (resModSeq m fun v => (z a v : ℤ)) := by
  have : NeZero m := ⟨by omega⟩
  have ha := ro_range_finite m fun v => (z a v : ℤ)
  intro h Φ P hPi hnn k
  by_cases hdeg : P.natDegree = 0
  · exact cxfas_const_power Unconditional.grhDirichlet ha Φ hdeg k
  have hdeg1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
  obtain ⟨η, C, hη, hsb⟩ := roo_shift_bound hb hdens hm Φ hPi hdeg1 hnn k
  refine ⟨η, C, hη, fun X hX x hx u hu cut hcut Q₀ hQ₀ => ?_⟩
  exact cfOrb_sum_closure ha (cut.indices ⌊X⌋₊)
    (fun n => (u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) (fun n => (intEval P n).toNat) Φ
    (fun b => hsb X hX u hu b cut hcut Q₀ hQ₀) hx

/-- Paper: c:residue-orbits for Ostrowski digit sums (Theorem "Fixed residue cylinders on the
orbit closure", item 3): for bounded partial quotients satisfying (c:ostrowski-density), not
necessarily eventually periodic, and `m ≥ 2`, the residues `z_α(v) mod m` satisfy the power
estimate for fixed cylinders on the orbit closure and the qualitative clause for continuous
observables, using Dirichlet GRH (`Unconditional.grhDirichlet`). -/
theorem cresidueOrbitsOst_holds : CResidueOrbitsOstStatement := by
  intro a A hb hdens m hm
  have : NeZero m := ⟨by omega⟩
  have hpow := roo_orbPower hb hdens (show 1 ≤ m by omega)
  exact ⟨hpow, ro_qualProg_of_power (ro_range_finite m _) hpow⟩

/-- Paper: c:residue-orbits (Theorem "Fixed residue cylinders on the orbit closure") in full
generality: `z_+` in nonintegral Pisot bases, rank sums `z_G` under (c:rank-trace) and Ostrowski
digit sums `z_α` for bounded partial quotients with (c:ostrowski-density), modulo a fixed
`m ≥ 2`. -/
theorem cresidueOrbits_holds : CResidueOrbitsStatement :=
  cresidueOrbits_of_ost cresidueOrbitsOst_holds

end GelfondSarnak.PisotResidues
