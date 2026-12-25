import GelfondSarnak.PisotNumeration.CNegDefs
import GelfondSarnak.PisotNumeration.CLocUnit

/-!
# Case (B): the statement of the lower elimination and its unit-modulus reduction

Paper, Lemma `c:pisot-lower-elimination` ("Discarding the lower windows") in case (B):
the affine condition `c:pisot-affine` is required for `−H_- W ≤ b ≤ M_0`, the discarded
windows are the positive windows `[rW − W, rW)`, `A_1 < r ≤ H`, and the negative windows
`[−(r+1)W, −rW)`, `A_1 ≤ r < H_-`, and the central block is `[−A_1 W, A_1 W)`.

* `CNegLowerHyp`: the hypotheses (`CLocLowerHyp` with `c = 1` and, on data of positive mass,
  the negative slope tests and `c:pisot-affine` at the negative heights);
* `CNegLowerElimStatement`, `CNegLowerElimUnitStatement`: the lemma for bounded, respectively
  unit-modulus, discarded and central factors;
* `cneg_lowerElim_of_unit`: Paper, c:pisot-lower-elimination (proof, first paragraph): the
  pointwise two-term unit-modulus decomposition reduces the lemma to unit-modulus factors.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The hypotheses -/

variable (β) in
/-- The negative slope tests (as `CNegSlopeTests`) for the velocities `v_i` of `ng` groups. -/
def CNegSlopeTestsV {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (vel : Fin ng → Fin (dimP β - 1) → ℝ) : Prop :=
  let Q := csampQ β ε N
  let W := csampW β ε N
  let M₀ := csampM0 β ε N
  let gap := Q ^ (-(10 * (dimP β : ℝ) * csampF1 β))
  (∀ (i : Fin ng) (r : ℕ), r ∈ cnegNegSet β ε N →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
        gap ≤ distZ (cnegRowW β M₀ (r * W - csampU0 β ε N) k (vel i))) ∧
  (∀ (i : Fin ng) (r : ℕ), r ∈ cnegNegSet β ε N →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (cnegRowW β M₀ (r * W - csampU0 β ε N) k (vel i) +
          csampRowW β (1 : Fld β) M₀ (csampRstar β ε N) ℓ (vel g₀)))

theorem cnegSlopeTests_iff (sh : CSampLocalShape β) (ε N : ℝ) (D : CSampLocalDatum sh) :
    CNegSlopeTests sh ε N D ↔ CNegSlopeTestsV β sh.g₀ ε N D.vel := Iff.rfl

variable (β) in
/-- `c:pisot-affine` at the negative heights `−j`, `0 ≤ j ≤ H_- W`, for one copy of an argument
`v(t)` with the velocity `v_i`. -/
def CNegAffineV (ε N : ℝ) (vel : Fin (dimP β - 1) → ℝ) (arg : ℤ → ℝ) : Prop :=
  ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) →
    ∀ jj : ℕ, jj ≤ cnegHm β ε N * csampW β ε N → ∀ m : Fin (dimP β),
      distZ (cnegPt β jj (arg t) m - cnegPt β jj (arg 0) m -
          cnegWv β (csampM0 β ε N) jj vel m * t) ≤ N ^ (-5 : ℝ)

/-- The hypotheses of Lemma `c:pisot-lower-elimination` in case (B): the case-(P) hypotheses
with `c = 1` (bounded mass, positive slope tests, integrality and positive `c:pisot-affine`,
offset domination) and, on data of positive mass, the negative slope tests and
`c:pisot-affine` at the negative heights. -/
structure CNegLowerHyp {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (κ₀ : Cp) (massBound Cdom C₁ CF ε N : ℝ) {Ω : Type} [Fintype Ω] (mass : Ω → ℝ)
    (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ) (arg : Ω → Cp → ℤ → ℝ) : Prop where
  pos : CLocLowerHyp (1 : Fld β) g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg
  nslope : ∀ ω, 0 < mass ω → CNegSlopeTestsV β g₀ ε N (vel ω)
  naffine : ∀ ω, 0 < mass ω → ∀ κ, CNegAffineV β ε N (vel ω (grp κ)) (arg ω κ)

variable (β) in
/-- The integrated absolute lower mean `∑_ω mass(ω) |𝔼_{t ∈ [T]} ∏_κ F_κ(v_κ(t))|`, case (B). -/
def cnegLowerMean {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (F : Cp → CNegFactors) {Ω : Type} [Fintype Ω] (mass : Ω → ℝ) (arg : Ω → Cp → ℤ → ℝ) : ℝ :=
  ∑ ω, mass ω * ‖cupMean (csampT β ε N) fun t =>
    ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (F κ) (arg ω κ t)‖

/-- Lower factors of modulus one (discarded and central functions), case (B). -/
def CNegFactors.Unit (F : CNegFactors) : Prop :=
  (∀ r w, ‖F.disc r w‖ = 1) ∧ (∀ r w, ‖F.ndisc r w‖ = 1) ∧ ∀ w, ‖F.cent w‖ = 1

variable (β) in
/-- Paper: c:pisot-lower-elimination, case (B), scalar retained digit characters: there is
`ε₀ > 0` such that for every `0 < ε < ε₀` and every fixed shape (groups `g ∈ {1,2}`, copies with
the distinguished copy `κ₀ ∈ g₀`, the constants of the mass and of the domination) there are
`C, c₁ > 0, N₀` such that for `N ≥ N₀`, every data measure satisfying `CNegLowerHyp` and all
lower factors bounded by one, the integrated absolute lower mean is at most
`C Q^{-c₁ ‖D θ_{κ₀}‖²}`. -/
def CNegLowerElimStatement : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
      (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
    ∀ (massBound Cdom C₁ CF : ℝ),
      ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
          (arg : Ω → Cp → ℤ → ℝ),
          CNegLowerHyp g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
          ∀ F : Cp → CNegFactors, (∀ κ, (F κ).Bounded) →
            cnegLowerMean β g₀ ε N grp F mass arg ≤
              C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2))

variable (β) in
/-- `CNegLowerElimStatement` for discarded and central factors of modulus one. -/
def CNegLowerElimUnitStatement : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
      (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
    ∀ (massBound Cdom C₁ CF : ℝ),
      ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
          (arg : Ω → Cp → ℤ → ℝ),
          CNegLowerHyp g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
          ∀ F : Cp → CNegFactors, (∀ κ, (F κ).Unit) →
            cnegLowerMean β g₀ ε N grp F mass arg ≤
              C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2))

/-! ### Branches of the lower factors -/

open Classical in
/-- The branch `e` of the factors: unit-modulus branches of the discarded functions of the
positive windows `r ∈ S`, of the negative windows `r ∈ S'` and of the central function. -/
def cnegBranch (S S' : Finset ℕ) (F : CNegFactors) (e : (S → Bool) × (S' → Bool) × Bool) :
    CNegFactors where
  disc := fun r w => if h : r ∈ S then cloc_um (e.1 ⟨r, h⟩) (F.disc r w) else 1
  ndisc := fun r w => if h : r ∈ S' then cloc_um (e.2.1 ⟨r, h⟩) (F.ndisc r w) else 1
  cent := fun w => cloc_um e.2.2 (F.cent w)
  θ := F.θ

theorem cnegBranch_unit (S S' : Finset ℕ) {F : CNegFactors} (hF : F.Bounded)
    (e : (S → Bool) × (S' → Bool) × Bool) : (cnegBranch S S' F e).Unit := by
  refine ⟨fun r w => ?_, fun r w => ?_, fun w => cloc_norm_um _ (hF.2.2 w)⟩
  · simp only [cnegBranch]
    split_ifs
    · exact cloc_norm_um _ (hF.1 r w)
    · simp
  · simp only [cnegBranch]
    split_ifs
    · exact cloc_norm_um _ (hF.2.1 r w)
    · simp

/-- A product of two-term averages is the average over sign vectors. -/
theorem cneg_prod_um {X : Type} [Fintype X] [DecidableEq X] (g : X → ℂ) :
    ∏ x, g x = ∑ s : X → Bool, ∏ x, (1 / 2 : ℂ) * cloc_um (s x) (g x) := by
  rw [← Fintype.prod_sum (fun (x : X) (b : Bool) => (1 / 2 : ℂ) * cloc_um b (g x))]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  exact cloc_um_avg _

/-- The lower value is the average of the values of its branches. -/
theorem cneg_lowerValue_branches {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng) (F : CNegFactors)
    (v : ℝ) :
    cnegLowerValue β g₀ ε N i F v =
      ∑ e : (clocDiscSet β g₀ ε N i → Bool) × (cnegNegSet β ε N → Bool) × Bool,
        (1 / 2 : ℂ) ^ ((clocDiscSet β g₀ ε N i).card + (cnegNegSet β ε N).card + 1) *
          cnegLowerValue β g₀ ε N i
            (cnegBranch (clocDiscSet β g₀ ε N i) (cnegNegSet β ε N) F e) v := by
  classical
  set S := clocDiscSet β g₀ ε N i with hS
  set S' := cnegNegSet β ε N with hS'
  set W := csampW β ε N
  set word : ℕ → List ℕ := fun r => clocWord β v (r * W) W
  set nword : ℕ → List ℕ := fun r => cnegNegWord β v r W
  set cw := cnegCentWord β ε N v
  set ret : ℂ := if i = g₀ then eR (F.θ * ((clocWord β v (csampK β ε N + W) W).sum : ℝ)) else 1
  have hdisc : ∏ r ∈ S, F.disc r (word r) =
      ∑ x : S → Bool, ∏ r : S, (1 / 2 : ℂ) * cloc_um (x r) (F.disc r (word r)) := by
    rw [← Finset.prod_coe_sort]; exact cneg_prod_um _
  have hndisc : ∏ r ∈ S', F.ndisc r (nword r) =
      ∑ x : S' → Bool, ∏ r : S', (1 / 2 : ℂ) * cloc_um (x r) (F.ndisc r (nword r)) := by
    rw [← Finset.prod_coe_sort]; exact cneg_prod_um _
  have hcent : F.cent cw = ∑ b : Bool, (1 / 2 : ℂ) * cloc_um b (F.cent cw) := by
    rw [Fintype.sum_bool]; exact cloc_um_avg _
  have hval : cnegLowerValue β g₀ ε N i F v = (∏ r ∈ S, F.disc r (word r)) *
      (∏ r ∈ S', F.ndisc r (nword r)) * F.cent cw * ret := rfl
  have hbr : ∀ x y b, cnegLowerValue β g₀ ε N i (cnegBranch S S' F (x, y, b)) v =
      (∏ r : S, cloc_um (x r) (F.disc r (word r))) *
        (∏ r : S', cloc_um (y r) (F.ndisc r (nword r))) * cloc_um b (F.cent cw) * ret := by
    intro x y b
    show (∏ r ∈ S, (cnegBranch S S' F (x, y, b)).disc r (word r)) *
      (∏ r ∈ S', (cnegBranch S S' F (x, y, b)).ndisc r (nword r)) *
      (cnegBranch S S' F (x, y, b)).cent cw * ret = _
    congr 3
    · rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [cnegBranch]; rw [dif_pos r.2]
    · rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [cnegBranch]; rw [dif_pos r.2]
  rw [hval, hdisc, hndisc, hcent]
  simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [hbr, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_univ, Fintype.card_coe,
    pow_succ, pow_add]
  ring

/-! ### The reduction -/

/-- Paper, c:pisot-lower-elimination (proof, first paragraph), case (B): the unit-modulus
case implies the statement for bounded factors. -/
theorem cneg_lowerElim_of_unit (h : CNegLowerElimUnitStatement β) : CNegLowerElimStatement β := by
  classical
  obtain ⟨ε₀, hε₀, H⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε hε' ng hng g₀ Cp _ _ grp κ₀ hκ₀ mb Cdom C₁ CF => ?_⟩
  obtain ⟨C, c₁, N₀, hc₁, H'⟩ := H ε hε hε' ng hng g₀ Cp grp κ₀ hκ₀ mb Cdom C₁ CF
  refine ⟨C, c₁, N₀, hc₁, fun N hN Ω _ mass vel arg hyp F hF => ?_⟩
  let Sκ : Cp → Finset ℕ := fun κ => clocDiscSet β g₀ ε N (grp κ)
  let S' : Finset ℕ := cnegNegSet β ε N
  let E : Type := (κ : Cp) → (Sκ κ → Bool) × (S' → Bool) × Bool
  let wκ : Cp → ℝ := fun κ => (1 / 2 : ℝ) ^ ((Sκ κ).card + S'.card + 1)
  let w : ℝ := ∏ κ, wκ κ
  let Fe : E → Cp → CNegFactors := fun e κ => cnegBranch (Sκ κ) S' (F κ) (e κ)
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun κ _ => by positivity
  have hwsum : ∑ _e : E, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [E, w, wκ, Fintype.card_pi, Fintype.card_prod, Fintype.card_bool]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun κ _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, one_div, inv_pow]
    have h2 : (2 : ℝ) ^ (Sκ κ).card * (2 ^ S'.card * 2) = 2 ^ ((Sκ κ).card + S'.card + 1) := by
      ring
    rw [h2, mul_inv_cancel₀ (by positivity)]
  have hexp : ∀ ω t, ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (F κ) (arg ω κ t) =
      ∑ e : E, (w : ℂ) * ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (Fe e κ) (arg ω κ t) := by
    intro ω t
    simp_rw [cneg_lowerValue_branches g₀ ε N (grp _) (F _) (arg ω _ t)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [w, wκ]
    push_cast
    rfl
  have hω : ∀ ω, ‖cupMean (csampT β ε N) fun t =>
      ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (F κ) (arg ω κ t)‖ ≤
      ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
        ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (Fe e κ) (arg ω κ t)‖ := by
    intro ω
    simp_rw [hexp ω, cloc_cupMean_sum, cloc_cupMean_const_mul]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hbound : ∀ e : E, cnegLowerMean β g₀ ε N grp (Fe e) mass arg ≤
      C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2)) := fun e =>
    H' N hN Ω mass vel arg hyp (Fe e) fun κ => cnegBranch_unit _ _ (hF κ) _
  calc cnegLowerMean β g₀ ε N grp F mass arg
      ≤ ∑ ω, mass ω * ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
          ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (Fe e κ) (arg ω κ t)‖ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (hyp.pos.mass_nonneg ω)
    _ = ∑ e : E, w * cnegLowerMean β g₀ ε N grp (Fe e) mass arg := by
        unfold cnegLowerMean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ ∑ _e : E, w * (C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2))) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hbound e) hw0
    _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]

end GelfondSarnak.PisotNumeration
