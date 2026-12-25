import GelfondSarnak.PisotNumeration.CLocUnit
import GelfondSarnak.PisotNumeration.CLowShell

/-!
# The discarded factors as vdC slots

Paper, c:pisot-lower-elimination (proof): "Apply the shifted Cauchy–Schwarz inequality once
per discarded factor with its independent direction law." The product of the lower factors of
all copies of one datum is `R(t) ∏_s U_s(t)`:

* the slots `s = (i, some r)` (the discarded window `r` of group `i`) and `s = (i, none)` (the
  central factor of group `i`), `CLowSlot`;
* `U_s(t)`: the product over the copies of group `i` of the discarded (resp. central) function
  of their readout (`clowU`); unit modulus for unit factors;
* `R(t)`: the product of the retained digit characters of the copies of the distinguished group
  (`clowR`);
* `clow_prod_eq`: `∏_κ F_κ(v_κ(t)) = R(t) ∏_s U_s(t)`;
* `clowSame s v v'`: the readouts of the slot `s` agree at `v` and `v'`; then `U_s` agrees
  (`clowU_eq_of_same`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The vdC slots: a discarded window `r` of group `i`, or the central factor of group `i`. -/
abbrev CLowSlot {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) : Type :=
  Σ i : Fin ng, Option (clocDiscSet β g₀ ε N i)

/-- The central readout of an argument: central words of the translates. -/
def clowCentWords (c : Fld β) {nτ : ℕ} (ε N : ℝ) (τ : Fin nτ → ℕ) (v : ℝ) :
    Fin nτ → List ℕ := fun a => clocWord β ((v + (τ a : ℝ)) / (c : ℝ))
      (csampA1 β * csampW β ε N) (csampA1 β * csampW β ε N)

/-- The readouts of the slot `s` agree at `v` and `v'`. -/
def clowSame (c : Fld β) {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    (s : CLowSlot β g₀ ε N) (v v' : ℝ) : Prop :=
  match s.2 with
  | some r => clocWord β (v / (c : ℝ)) (r.1 * csampW β ε N) (csampW β ε N) =
      clocWord β (v' / (c : ℝ)) (r.1 * csampW β ε N) (csampW β ε N)
  | none => clowCentWords c ε N τ v = clowCentWords c ε N τ v' ∧
      clocRem β c D₁ L v = clocRem β c D₁ L v'

open Classical in
/-- The slot factor `U_s(t)`. -/
def clowU (c : Fld β) {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CLocFactors nτ)
    (arg : Cp → ℤ → ℝ) (s : CLowSlot β g₀ ε N) (t : ℤ) : ℂ :=
  ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = s.1),
    match s.2 with
    | some r => (F κ).disc r.1
        (clocWord β (arg κ t / (c : ℝ)) (r.1 * csampW β ε N) (csampW β ε N))
    | none => (F κ).cent (clowCentWords c ε N τ (arg κ t)) (clocRem β c D₁ L (arg κ t))

/-- The retained digit character of one argument. -/
def clowRet (c : Fld β) (ε N θ v : ℝ) : ℂ :=
  eR (θ * ((clocWord β (v / (c : ℝ)) (csampK β ε N + csampW β ε N) (csampW β ε N)).sum : ℝ))

open Classical in
/-- The retained product `R(t)`. -/
def clowR (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CLocFactors nτ) (arg : Cp → ℤ → ℝ) (t : ℤ) : ℂ :=
  ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = g₀), clowRet c ε N (F κ).θ (arg κ t)

theorem clow_norm_eR (x : ℝ) : ‖eR x‖ = 1 := by
  unfold eR
  rw [show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [Fact (IsIntegral ℤ β)] in
theorem clowR_norm (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CLocFactors nτ) (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ‖clowR c g₀ ε N grp F arg t‖ = 1 := by
  unfold clowR clowRet
  rw [norm_prod]
  exact Finset.prod_eq_one fun κ _ => clow_norm_eR _

theorem clowU_norm (c : Fld β) {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) {F : Cp → CLocFactors nτ}
    (hF : ∀ κ, (F κ).Unit) (arg : Cp → ℤ → ℝ) (s : CLowSlot β g₀ ε N) (t : ℤ) :
    ‖clowU c τ D₁ L grp F arg s t‖ = 1 := by
  unfold clowU
  rw [norm_prod]
  refine Finset.prod_eq_one fun κ _ => ?_
  rcases s with ⟨i, _ | r⟩
  · exact (hF κ).2 _ _
  · exact (hF κ).1 _ _

theorem clowU_eq_of_same (c : Fld β) {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ)
    (D₁ L : ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CLocFactors nτ)
    (arg : Cp → ℤ → ℝ) (s : CLowSlot β g₀ ε N) (t t' : ℤ)
    (h : ∀ κ, grp κ = s.1 → clowSame c τ D₁ L s (arg κ t) (arg κ t')) :
    clowU c τ D₁ L grp F arg s t = clowU c τ D₁ L grp F arg s t' := by
  classical
  unfold clowU
  refine Finset.prod_congr rfl fun κ hκ => ?_
  have hκ' := h κ (Finset.mem_filter.1 hκ).2
  rcases s with ⟨i, _ | r⟩
  · obtain ⟨h1, h2⟩ := hκ'
    simp only [h1, h2]
  · have : clocWord β (arg κ t / (c : ℝ)) (r.1 * csampW β ε N) (csampW β ε N) =
        clocWord β (arg κ t' / (c : ℝ)) (r.1 * csampW β ε N) (csampW β ε N) := hκ'
    simp only [this]

open Classical in
/-- The product of the lower factors of one datum splits into the retained product and the slot
factors. -/
theorem clow_prod_eq (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) (τ : Fin nτ → ℕ)
    (D₁ L : ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CLocFactors nτ)
    (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ∏ κ, clocLowerValue c g₀ ε N τ D₁ L (grp κ) (F κ) (arg κ t) =
      clowR c g₀ ε N grp F arg t *
        ∏ s : CLowSlot β g₀ ε N, clowU c τ D₁ L grp F arg s t := by
  set W := csampW β ε N
  -- the three parts of each copy
  have hval : ∀ κ, clocLowerValue c g₀ ε N τ D₁ L (grp κ) (F κ) (arg κ t) =
      (∏ r ∈ clocDiscSet β g₀ ε N (grp κ),
        (F κ).disc r (clocWord β (arg κ t / (c : ℝ)) (r * W) W)) *
      (F κ).cent (clowCentWords c ε N τ (arg κ t)) (clocRem β c D₁ L (arg κ t)) *
      (if grp κ = g₀ then clowRet c ε N (F κ).θ (arg κ t) else 1) := fun κ => rfl
  simp_rw [hval, Finset.prod_mul_distrib]
  -- the retained part
  have hR : ∏ κ, (if grp κ = g₀ then clowRet c ε N (F κ).θ (arg κ t) else 1) =
      clowR c g₀ ε N grp F arg t := by
    unfold clowR
    rw [Finset.prod_filter]
  -- the slots
  have hslot : ∏ s : CLowSlot β g₀ ε N, clowU c τ D₁ L grp F arg s t =
      ∏ i : Fin ng, ((∏ r : clocDiscSet β g₀ ε N i,
          ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
            (F κ).disc r.1 (clocWord β (arg κ t / (c : ℝ)) (r.1 * W) W)) *
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).cent (clowCentWords c ε N τ (arg κ t)) (clocRem β c D₁ L (arg κ t))) := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_option, mul_comm]
    rfl
  have hdisc : ∏ κ, ∏ r ∈ clocDiscSet β g₀ ε N (grp κ),
        (F κ).disc r (clocWord β (arg κ t / (c : ℝ)) (r * W) W) =
      ∏ i : Fin ng, ∏ r : clocDiscSet β g₀ ε N i,
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).disc r.1 (clocWord β (arg κ t / (c : ℝ)) (r.1 * W) W) := by
    rw [← Finset.prod_fiberwise Finset.univ grp]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine (Finset.prod_congr rfl fun κ hκ => ?_).trans Finset.prod_comm
    rw [(Finset.mem_filter.1 hκ).2, ← Finset.prod_coe_sort]
  have hcent : ∏ κ, (F κ).cent (clowCentWords c ε N τ (arg κ t)) (clocRem β c D₁ L (arg κ t)) =
      ∏ i : Fin ng, ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
        (F κ).cent (clowCentWords c ε N τ (arg κ t)) (clocRem β c D₁ L (arg κ t)) :=
    (Finset.prod_fiberwise Finset.univ grp _).symm
  rw [hR, hslot, Finset.prod_mul_distrib, ← hdisc, ← hcent]
  ring

end GelfondSarnak.PisotNumeration
