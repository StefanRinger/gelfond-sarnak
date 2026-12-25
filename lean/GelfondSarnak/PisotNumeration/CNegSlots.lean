import GelfondSarnak.PisotNumeration.CNegLowHyp
import GelfondSarnak.PisotNumeration.CLowSlots

/-!
# Case (B): the slots of the lower elimination

Paper, c:pisot-lower-elimination (proof), case (B): "Apply the shifted Cauchy–Schwarz
inequality once per discarded factor with its independent direction law." The discarded
factors of one group in case (B) are the positive discarded windows (`clocDiscSet`), the
negative discarded windows `[−(r+1)W, −rW)`, `A_1 ≤ r < H_-` (`cnegNegSet`), and the central
block `[−A_1 W, A_1 W)`.

* `CNegSlot`: the slots `(i, some (inl r))`, `(i, some (inr r))`, `(i, none)`;
* `cnegSame`: the readouts of a slot agree;
* `cnegU`, `cnegR`: the slot factors and the retained product (the retained product is the
  case-(P) retained product `clowR` with `c = 1`, through the factors `cnegRetF`);
* `cneg_prod_eq`: the product of the lower factors of one datum splits into the retained product
  and the slot factors.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The slots of the lower elimination in case (B): for each group `i`, the positive discarded
windows `some (inl r)`, the negative discarded windows `some (inr r)` and the central block
`none`. -/
abbrev CNegSlot {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) : Type :=
  Σ i : Fin ng, Option (clocDiscSet β g₀ ε N i ⊕ cnegNegSet β ε N)

/-- The readouts of the slot `s` agree at `v` and `v'`. -/
def cnegSame {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} (s : CNegSlot β g₀ ε N) (v v' : ℝ) : Prop :=
  match s.2 with
  | some (Sum.inl r) => clocWord β v (r.1 * csampW β ε N) (csampW β ε N) =
      clocWord β v' (r.1 * csampW β ε N) (csampW β ε N)
  | some (Sum.inr r) => cnegNegWord β v r.1 (csampW β ε N) =
      cnegNegWord β v' r.1 (csampW β ε N)
  | none => cnegCentWord β ε N v = cnegCentWord β ε N v'

open Classical in
/-- The slot factor `U_s(t)`, case (B). -/
def cnegU {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (F : Cp → CNegFactors) (arg : Cp → ℤ → ℝ) (s : CNegSlot β g₀ ε N) (t : ℤ) : ℂ :=
  ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = s.1),
    match s.2 with
    | some (Sum.inl r) => (F κ).disc r.1
        (clocWord β (arg κ t) (r.1 * csampW β ε N) (csampW β ε N))
    | some (Sum.inr r) => (F κ).ndisc r.1 (cnegNegWord β (arg κ t) r.1 (csampW β ε N))
    | none => (F κ).cent (cnegCentWord β ε N (arg κ t))

/-- Case-(P) factors carrying only the retained frequencies of the case-(B) factors. -/
def cnegRetF {Cp : Type} (F : Cp → CNegFactors) : Cp → CLocFactors 0 :=
  fun κ => ⟨fun _ _ => 1, fun _ _ => 1, (F κ).θ⟩

variable (β) in
/-- The retained product `R(t)`, case (B): the case-(P) retained product with `c = 1`. -/
def cnegR {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (F : Cp → CNegFactors) (arg : Cp → ℤ → ℝ) (t : ℤ) : ℂ :=
  clowR (1 : Fld β) g₀ ε N grp (cnegRetF F) arg t

omit [Fact (IsIntegral ℤ β)] in
theorem cnegR_norm {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CNegFactors) (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ‖cnegR β g₀ ε N grp F arg t‖ = 1 :=
  clowR_norm _ g₀ ε N grp _ arg t

theorem cnegU_norm {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) {F : Cp → CNegFactors} (hF : ∀ κ, (F κ).Unit) (arg : Cp → ℤ → ℝ)
    (s : CNegSlot β g₀ ε N) (t : ℤ) : ‖cnegU grp F arg s t‖ = 1 := by
  unfold cnegU
  rw [norm_prod]
  refine Finset.prod_eq_one fun κ _ => ?_
  rcases s with ⟨i, _ | r | r⟩
  · exact (hF κ).2.2 _
  · exact (hF κ).1 _ _
  · exact (hF κ).2.1 _ _

theorem cnegU_eq_of_same {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CNegFactors) (arg : Cp → ℤ → ℝ) (s : CNegSlot β g₀ ε N)
    (t t' : ℤ) (h : ∀ κ, grp κ = s.1 → cnegSame s (arg κ t) (arg κ t')) :
    cnegU grp F arg s t = cnegU grp F arg s t' := by
  classical
  unfold cnegU
  refine Finset.prod_congr rfl fun κ hκ => ?_
  have hκ' := h κ (Finset.mem_filter.1 hκ).2
  rcases s with ⟨i, _ | r | r⟩
  · have : cnegCentWord β ε N (arg κ t) = cnegCentWord β ε N (arg κ t') := hκ'
    simp only [this]
  · have : clocWord β (arg κ t) (r.1 * csampW β ε N) (csampW β ε N) =
        clocWord β (arg κ t') (r.1 * csampW β ε N) (csampW β ε N) := hκ'
    simp only [this]
  · have : cnegNegWord β (arg κ t) r.1 (csampW β ε N) =
        cnegNegWord β (arg κ t') r.1 (csampW β ε N) := hκ'
    simp only [this]

omit [Fact (IsIntegral ℤ β)] in
/-- The retained digit character of case (B) is the case-(P) one with `c = 1`. -/
theorem cneg_clowRet_one (ε N θ v : ℝ) :
    clowRet (1 : Fld β) ε N θ v =
      eR (θ * ((clocWord β v (csampK β ε N + csampW β ε N) (csampW β ε N)).sum : ℝ)) := by
  unfold clowRet
  simp

open Classical in
/-- The product of the lower factors of one datum splits into the retained product and the slot
factors, case (B). -/
theorem cneg_prod_eq {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CNegFactors) (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t) =
      cnegR β g₀ ε N grp F arg t * ∏ s : CNegSlot β g₀ ε N, cnegU grp F arg s t := by
  set W := csampW β ε N
  have hval : ∀ κ, cnegLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t) =
      (∏ r ∈ clocDiscSet β g₀ ε N (grp κ), (F κ).disc r (clocWord β (arg κ t) (r * W) W)) *
      (∏ r ∈ cnegNegSet β ε N, (F κ).ndisc r (cnegNegWord β (arg κ t) r W)) *
      (F κ).cent (cnegCentWord β ε N (arg κ t)) *
      (if grp κ = g₀ then clowRet (1 : Fld β) ε N (F κ).θ (arg κ t) else 1) := by
    intro κ
    rw [cneg_clowRet_one]
    rfl
  simp_rw [hval, Finset.prod_mul_distrib]
  have hR : ∏ κ, (if grp κ = g₀ then clowRet (1 : Fld β) ε N (F κ).θ (arg κ t) else 1) =
      cnegR β g₀ ε N grp F arg t := by
    unfold cnegR clowR cnegRetF
    rw [Finset.prod_filter]
  have hslot : ∏ s : CNegSlot β g₀ ε N, cnegU grp F arg s t =
      ∏ i : Fin ng, ((∏ r : clocDiscSet β g₀ ε N i,
          ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
            (F κ).disc r.1 (clocWord β (arg κ t) (r.1 * W) W)) *
        (∏ r : cnegNegSet β ε N, ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
            (F κ).ndisc r.1 (cnegNegWord β (arg κ t) r.1 W)) *
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).cent (cnegCentWord β ε N (arg κ t))) := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_option, Fintype.prod_sum_type, mul_comm]
    rfl
  have hdisc : ∏ κ, ∏ r ∈ clocDiscSet β g₀ ε N (grp κ),
        (F κ).disc r (clocWord β (arg κ t) (r * W) W) =
      ∏ i : Fin ng, ∏ r : clocDiscSet β g₀ ε N i,
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).disc r.1 (clocWord β (arg κ t) (r.1 * W) W) := by
    rw [← Finset.prod_fiberwise Finset.univ grp]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine (Finset.prod_congr rfl fun κ hκ => ?_).trans Finset.prod_comm
    rw [(Finset.mem_filter.1 hκ).2, ← Finset.prod_coe_sort]
  have hndisc : ∏ κ, ∏ r ∈ cnegNegSet β ε N, (F κ).ndisc r (cnegNegWord β (arg κ t) r W) =
      ∏ i : Fin ng, ∏ r : cnegNegSet β ε N,
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).ndisc r.1 (cnegNegWord β (arg κ t) r.1 W) := by
    rw [← Finset.prod_fiberwise Finset.univ grp]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine (Finset.prod_congr rfl fun κ _ => ?_).trans Finset.prod_comm
    rw [← Finset.prod_coe_sort]
  have hcent : ∏ κ, (F κ).cent (cnegCentWord β ε N (arg κ t)) =
      ∏ i : Fin ng, ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
        (F κ).cent (cnegCentWord β ε N (arg κ t)) :=
    (Finset.prod_fiberwise Finset.univ grp _).symm
  rw [hR, hslot, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hdisc, ← hndisc, ← hcent]
  ring

end GelfondSarnak.PisotNumeration
