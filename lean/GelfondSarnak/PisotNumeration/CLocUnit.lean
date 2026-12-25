import GelfondSarnak.PisotNumeration.CLocStatement

/-!
# Reduction of the lower elimination to unit-modulus discarded factors

Paper, c:pisot-lower-elimination (proof, first paragraph): "First apply the pointwise
two-term unit-modulus decomposition … to every discarded function, including the central
function of words and the integer remainder. Each branch is a function of exactly the same
complete readout; retained functions are unchanged. … the integrand is an average of `2^L`
such branches. … It therefore suffices to treat unit-modulus discarded factors."

* `cloc_um b z`: for `‖z‖ ≤ 1`, `z = (u₊ + u₋)/2` with `‖u_±‖ = 1`;
* `CLocLowerElimUnitStatement`: the statement of `c:pisot-lower-elimination` for discarded and
  central factors of modulus one;
* `cloc_lowerElim_of_unit`: the unit-modulus case implies the general statement.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The two-term unit-modulus decomposition -/

/-- The direction `z/‖z‖` (`1` at `z = 0`). -/
def clocDir (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem cloc_norm_dir (z : ℂ) : ‖clocDir z‖ = 1 := by
  unfold clocDir
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 h)]

theorem cloc_eq_norm_mul_dir (z : ℂ) : z = (‖z‖ : ℂ) * clocDir z := by
  unfold clocDir
  split_ifs with h
  · simp [h]
  · rw [mul_div_cancel₀]
    exact_mod_cast norm_ne_zero_iff.2 h

/-- The two unit-modulus branches `u_± = dir(z) (‖z‖ ± i √(1 − ‖z‖²))`. -/
def cloc_um (b : Bool) (z : ℂ) : ℂ :=
  clocDir z * ((‖z‖ : ℂ) + (if b then 1 else -1) * Complex.I * (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ))

theorem cloc_norm_um (b : Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖cloc_um b z‖ = 1 := by
  unfold cloc_um
  rw [norm_mul, cloc_norm_dir, one_mul]
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have e : (‖z‖ : ℂ) + (if b then 1 else -1) * Complex.I * (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) =
      ((‖z‖ : ℝ) : ℂ) + (((if b then 1 else -1) * Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) *
        Complex.I := by
    split_ifs <;> push_cast <;> ring
  rw [e, Complex.norm_add_mul_I, mul_pow, Real.sq_sqrt h1]
  have : ((if b then (1 : ℝ) else -1)) ^ 2 = 1 := by split_ifs <;> norm_num
  rw [this, one_mul, show ‖z‖ ^ 2 + (1 - ‖z‖ ^ 2) = (1 : ℝ) by ring, Real.sqrt_one]

theorem cloc_um_avg (z : ℂ) : z = (1 / 2 : ℂ) * cloc_um true z + (1 / 2 : ℂ) * cloc_um false z := by
  unfold cloc_um
  simp only [if_true, Bool.false_eq_true, if_false]
  conv_lhs => rw [cloc_eq_norm_mul_dir z]
  ring

/-! ### Branches of the lower factors -/

/-- Lower factors of modulus one (discarded and central functions). -/
def CLocFactors.Unit {nτ : ℕ} (F : CLocFactors nτ) : Prop :=
  (∀ r w, ‖F.disc r w‖ = 1) ∧ ∀ ws z, ‖F.cent ws z‖ = 1

open Classical in
/-- The branch `e` of the factors: unit-modulus branches of the discarded functions of the
windows `r ∈ S` and of the central function. -/
def clocBranch {nτ : ℕ} (S : Finset ℕ) (F : CLocFactors nτ) (e : (S → Bool) × Bool) :
    CLocFactors nτ where
  disc := fun r w => if h : r ∈ S then cloc_um (e.1 ⟨r, h⟩) (F.disc r w) else 1
  cent := fun ws z => cloc_um e.2 (F.cent ws z)
  θ := F.θ

theorem clocBranch_unit {nτ : ℕ} (S : Finset ℕ) {F : CLocFactors nτ} (hF : F.Bounded)
    (e : (S → Bool) × Bool) : (clocBranch S F e).Unit := by
  refine ⟨fun r w => ?_, fun ws z => cloc_norm_um _ (hF.2 ws z)⟩
  simp only [clocBranch]
  split_ifs
  · exact cloc_norm_um _ (hF.1 r w)
  · simp

/-- The lower value is the average of the values of its branches. -/
theorem cloc_lowerValue_branches (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (F : CLocFactors nτ) (v : ℝ) :
    clocLowerValue c g₀ ε N τ D₁ L i F v =
      ∑ e : (clocDiscSet β g₀ ε N i → Bool) × Bool,
        (1 / 2 : ℂ) ^ ((clocDiscSet β g₀ ε N i).card + 1) *
          clocLowerValue c g₀ ε N τ D₁ L i (clocBranch (clocDiscSet β g₀ ε N i) F e) v := by
  classical
  set S := clocDiscSet β g₀ ε N i with hS
  set W := csampW β ε N
  set word : ℕ → List ℕ := fun r => clocWord β (v / (c : ℝ)) (r * W) W
  set ws := fun a => clocWord β ((v + (τ a : ℝ)) / (c : ℝ))
    (csampA1 β * csampW β ε N) (csampA1 β * csampW β ε N)
  set z := clocRem β c D₁ L v
  set ret : ℂ := if i = g₀ then eR (F.θ * ((clocWord β (v / (c : ℝ)) (csampK β ε N + W) W).sum
    : ℝ)) else 1
  have hdisc : ∏ r ∈ S, F.disc r (word r) =
      ∑ x : S → Bool, ∏ r : S, (1 / 2 : ℂ) * cloc_um (x r) (F.disc r (word r)) := by
    rw [← Finset.prod_coe_sort, ← Fintype.prod_sum
      (fun (r : S) (b : Bool) => (1 / 2 : ℂ) * cloc_um b (F.disc r (word r)))]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    exact cloc_um_avg _
  have hcent : F.cent ws z = ∑ b : Bool, (1 / 2 : ℂ) * cloc_um b (F.cent ws z) := by
    rw [Fintype.sum_bool]; exact cloc_um_avg _
  have hval : clocLowerValue c g₀ ε N τ D₁ L i F v = (∏ r ∈ S, F.disc r (word r)) *
      F.cent ws z * ret := rfl
  rw [hval, hdisc, hcent, Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hbr : clocLowerValue c g₀ ε N τ D₁ L i (clocBranch S F (x, b)) v =
      (∏ r : S, cloc_um (x r) (F.disc r (word r))) * cloc_um b (F.cent ws z) * ret := by
    show (∏ r ∈ S, (clocBranch S F (x, b)).disc r (word r)) *
      (clocBranch S F (x, b)).cent ws z * ret = _
    congr 2
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [clocBranch, dif_pos r.2]
  rw [hbr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    pow_succ]
  ring

/-! ### The reduction -/

variable (β)

/-- The statement of `c:pisot-lower-elimination` (`CLocLowerElimStatement`) for discarded and
central factors of modulus one. -/
def CLocLowerElimUnitStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
        (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
      ∀ (nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
      ∀ (massBound Cdom C₁ CF : ℝ),
        ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
          ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
          ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
            (arg : Ω → Cp → ℤ → ℝ),
            CLocLowerHyp c g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
            ∀ F : Cp → CLocFactors nτ, (∀ κ, (F κ).Unit) →
              clocLowerMean c g₀ ε N τ D₁ L grp F mass arg ≤
                C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2))

variable {β}

theorem cloc_cupMean_sum {E : Type} [Fintype E] (M : ℕ) (f : E → ℤ → ℂ) :
    cupMean M (fun n => ∑ e, f e n) = ∑ e, cupMean M (f e) := by
  unfold cupMean
  rw [Finset.sum_comm, Finset.mul_sum]

theorem cloc_cupMean_const_mul (M : ℕ) (a : ℂ) (f : ℤ → ℂ) :
    cupMean M (fun n => a * f n) = a * cupMean M f := by
  unfold cupMean
  rw [← Finset.mul_sum]; ring

/-- Paper, c:pisot-lower-elimination (proof, first paragraph): the unit-modulus case implies
the statement for bounded factors. -/
theorem cloc_lowerElim_of_unit (h : CLocLowerElimUnitStatement β) :
    CLocLowerElimStatement β := by
  classical
  intro c hc
  obtain ⟨ε₀, hε₀, H⟩ := h c hc
  refine ⟨ε₀, hε₀, fun ε hε hε' ng hng g₀ Cp _ _ grp κ₀ hκ₀ nτ τ D₁ hD₁ hD₁c mb Cdom C₁ CF => ?_⟩
  obtain ⟨C, c₁, N₀, hc₁, H'⟩ := H ε hε hε' ng hng g₀ Cp grp κ₀ hκ₀ nτ τ D₁ hD₁ hD₁c mb Cdom C₁ CF
  refine ⟨C, c₁, N₀, hc₁, fun N hN L hL Ω _ mass vel arg hyp F hF => ?_⟩
  -- the sign space and the branches
  let Sκ : Cp → Finset ℕ := fun κ => clocDiscSet β g₀ ε N (grp κ)
  let E : Type := (κ : Cp) → (Sκ κ → Bool) × Bool
  let wκ : Cp → ℝ := fun κ => (1 / 2 : ℝ) ^ ((Sκ κ).card + 1)
  let w : ℝ := ∏ κ, wκ κ
  let Fe : E → Cp → CLocFactors nτ := fun e κ => clocBranch (Sκ κ) (F κ) (e κ)
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun κ _ => by positivity
  have hwsum : ∑ _e : E, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [E, w, wκ, Fintype.card_pi, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun κ _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_succ, ← mul_pow]
    norm_num
  have hexp : ∀ ω t, ∏ κ, clocLowerValue c g₀ ε N τ D₁ L (grp κ) (F κ) (arg ω κ t) =
      ∑ e : E, (w : ℂ) * ∏ κ, clocLowerValue c g₀ ε N τ D₁ L (grp κ) (Fe e κ) (arg ω κ t) := by
    intro ω t
    simp_rw [cloc_lowerValue_branches c g₀ ε N τ D₁ L (grp _) (F _) (arg ω _ t)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [w, wκ]
    push_cast
    rfl
  have hω : ∀ ω, ‖cupMean (csampT β ε N) fun t =>
      ∏ κ, clocLowerValue c g₀ ε N τ D₁ L (grp κ) (F κ) (arg ω κ t)‖ ≤
      ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
        ∏ κ, clocLowerValue c g₀ ε N τ D₁ L (grp κ) (Fe e κ) (arg ω κ t)‖ := by
    intro ω
    simp_rw [hexp ω, cloc_cupMean_sum, cloc_cupMean_const_mul]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hbound : ∀ e : E, clocLowerMean c g₀ ε N τ D₁ L grp (Fe e) mass arg ≤
      C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2)) := fun e =>
    H' N hN L hL Ω mass vel arg hyp (Fe e) fun κ => clocBranch_unit _ (hF κ) _
  calc clocLowerMean c g₀ ε N τ D₁ L grp F mass arg
      ≤ ∑ ω, mass ω * ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
          ∏ κ, clocLowerValue c g₀ ε N τ D₁ L (grp κ) (Fe e κ) (arg ω κ t)‖ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (hyp.mass_nonneg ω)
    _ = ∑ e : E, w * clocLowerMean c g₀ ε N τ D₁ L grp (Fe e) mass arg := by
        unfold clocLowerMean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ ∑ _e : E, w * (C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2))) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hbound e) hw0
    _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]

end GelfondSarnak.PisotNumeration
