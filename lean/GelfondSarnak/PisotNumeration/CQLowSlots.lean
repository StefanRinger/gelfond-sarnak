import GelfondSarnak.PisotNumeration.CQLowUnit
import GelfondSarnak.PisotNumeration.CLowCancel

/-!
# Paired lower elimination: the paired factors as vdC slots

Paper, proof of Proposition `c:quadratic-local`: Lemma `c:pisot-lower-elimination` for the
paired factors, with "shifted Cauchy–Schwarz once for each discarded pair and each central
factor, with the weighted draws of that proof". The slots
are those of case (P) (`CLowSlot`): a discarded paired window `r` of group `i`, or the central
factor of group `i`. The product of the paired lower factors of all copies of one datum is
`R(t) ∏_s U_s(t)`:

* `cqlowSame s v v'`: the readout of the slot `s` (word and mirror word of the window `r`, or
  the central word of the digits `|i| < A_1 W`) agrees at `v` and `v'`;
* `cqlowU`, `cqlowRet`, `cqlowR`, `cqlow_prod_eq`;
* `cqlow_datum_vdc`: differencing once per slot, as `clow_datum_vdc`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The readouts of the paired slot `s` agree at `v` and `v'`. -/
def cqlowSame {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} (s : CLowSlot β g₀ ε N) (v v' : ℝ) : Prop :=
  match s.2 with
  | some r => clocWord β v (r.1 * csampW β ε N) (csampW β ε N) =
        clocWord β v' (r.1 * csampW β ε N) (csampW β ε N) ∧
      cqlocMirWord β v r.1 (csampW β ε N) = cqlocMirWord β v' r.1 (csampW β ε N)
  | none => cqlocCentWord β ε N v = cqlocCentWord β ε N v'

open Classical in
/-- The paired slot factor `U_s(t)`. -/
def cqlowU {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (F : Cp → CQLocFactors) (arg : Cp → ℤ → ℝ) (s : CLowSlot β g₀ ε N) (t : ℤ) : ℂ :=
  ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = s.1),
    match s.2 with
    | some r => (F κ).disc r.1 (clocWord β (arg κ t) (r.1 * csampW β ε N) (csampW β ε N))
        (cqlocMirWord β (arg κ t) r.1 (csampW β ε N))
    | none => (F κ).cent (cqlocCentWord β ε N (arg κ t))

variable (β) in
/-- The paired retained digit character of one argument. -/
def cqlowRet (ε N θ v : ℝ) : ℂ :=
  eR (θ * (((clocWord β v (csampK β ε N + csampW β ε N) (csampW β ε N)).sum : ℝ) +
    ((cqlocMirWord β v ((csampK β ε N + csampW β ε N) / csampW β ε N)
      (csampW β ε N)).sum : ℝ)))

open Classical in
variable (β) in
/-- The paired retained product `R(t)`. -/
def cqlowR {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CQLocFactors) (arg : Cp → ℤ → ℝ) (t : ℤ) : ℂ :=
  ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = g₀), cqlowRet β ε N (F κ).θ (arg κ t)

omit [Fact (IsIntegral ℤ β)] in
theorem cqlowR_norm {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CQLocFactors) (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ‖cqlowR β g₀ ε N grp F arg t‖ = 1 := by
  unfold cqlowR cqlowRet
  rw [norm_prod]
  exact Finset.prod_eq_one fun κ _ => clow_norm_eR _

theorem cqlowU_norm {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) {F : Cp → CQLocFactors} (hF : ∀ κ, (F κ).Unit) (arg : Cp → ℤ → ℝ)
    (s : CLowSlot β g₀ ε N) (t : ℤ) : ‖cqlowU grp F arg s t‖ = 1 := by
  unfold cqlowU
  rw [norm_prod]
  refine Finset.prod_eq_one fun κ _ => ?_
  rcases s with ⟨i, _ | r⟩
  · exact (hF κ).2 _
  · exact (hF κ).1 _ _ _

theorem cqlowU_eq_of_same {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CQLocFactors) (arg : Cp → ℤ → ℝ) (s : CLowSlot β g₀ ε N)
    (t t' : ℤ) (h : ∀ κ, grp κ = s.1 → cqlowSame s (arg κ t) (arg κ t')) :
    cqlowU grp F arg s t = cqlowU grp F arg s t' := by
  classical
  unfold cqlowU
  refine Finset.prod_congr rfl fun κ hκ => ?_
  have hκ' := h κ (Finset.mem_filter.1 hκ).2
  rcases s with ⟨i, _ | r⟩
  · have : cqlocCentWord β ε N (arg κ t) = cqlocCentWord β ε N (arg κ t') := hκ'
    simp only [this]
  · obtain ⟨h1, h2⟩ := hκ'
    simp only [h1, h2]

open Classical in
/-- The product of the paired lower factors of one datum splits into the retained product and
the slot factors. -/
theorem cqlow_prod_eq {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CQLocFactors) (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ∏ κ, cqlocLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t) =
      cqlowR β g₀ ε N grp F arg t * ∏ s : CLowSlot β g₀ ε N, cqlowU grp F arg s t := by
  set W := csampW β ε N
  have hval : ∀ κ, cqlocLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t) =
      (∏ r ∈ clocDiscSet β g₀ ε N (grp κ),
        (F κ).disc r (clocWord β (arg κ t) (r * W) W) (cqlocMirWord β (arg κ t) r W)) *
      (F κ).cent (cqlocCentWord β ε N (arg κ t)) *
      (if grp κ = g₀ then cqlowRet β ε N (F κ).θ (arg κ t) else 1) := fun κ => rfl
  simp_rw [hval, Finset.prod_mul_distrib]
  have hR : ∏ κ, (if grp κ = g₀ then cqlowRet β ε N (F κ).θ (arg κ t) else 1) =
      cqlowR β g₀ ε N grp F arg t := by
    unfold cqlowR
    rw [Finset.prod_filter]
  have hslot : ∏ s : CLowSlot β g₀ ε N, cqlowU grp F arg s t =
      ∏ i : Fin ng, ((∏ r : clocDiscSet β g₀ ε N i,
          ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
            (F κ).disc r.1 (clocWord β (arg κ t) (r.1 * W) W)
              (cqlocMirWord β (arg κ t) r.1 W)) *
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).cent (cqlocCentWord β ε N (arg κ t))) := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_option, mul_comm]
    rfl
  have hdisc : ∏ κ, ∏ r ∈ clocDiscSet β g₀ ε N (grp κ),
        (F κ).disc r (clocWord β (arg κ t) (r * W) W) (cqlocMirWord β (arg κ t) r W) =
      ∏ i : Fin ng, ∏ r : clocDiscSet β g₀ ε N i,
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).disc r.1 (clocWord β (arg κ t) (r.1 * W) W) (cqlocMirWord β (arg κ t) r.1 W) := by
    rw [← Finset.prod_fiberwise Finset.univ grp]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine (Finset.prod_congr rfl fun κ hκ => ?_).trans Finset.prod_comm
    rw [(Finset.mem_filter.1 hκ).2, ← Finset.prod_coe_sort]
  have hcent : ∏ κ, (F κ).cent (cqlocCentWord β ε N (arg κ t)) =
      ∏ i : Fin ng, ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
        (F κ).cent (cqlocCentWord β ε N (arg κ t)) :=
    (Finset.prod_fiberwise Finset.univ grp _).symm
  rw [hR, hslot, Finset.prod_mul_distrib, ← hdisc, ← hcent]
  ring

open Classical in
/-- Paper, c:quadratic-local (proof), one datum: differencing once per paired slot, with
cancellation of every slot factor outside the exceptional sets. -/
theorem cqlow_datum_vdc {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CQLocFactors) (hF : ∀ κ, (F κ).Unit) (arg : Cp → ℤ → ℝ)
    {M T : ℕ} (hT : 0 < T)
    (p : CLowSlot β g₀ ε N → FiniteLaw (Fin M)) (Loc : CLowSlot β g₀ ε N → Set (Fin M × Fin M))
    {η η' : ℝ} (hη' : 0 ≤ η')
    (hLoc : ∀ s, ((p s).prod (p s)).real (fun x => if x ∈ Loc s then 0 else 1) ≤ η)
    (hstab : ∀ s κ, grp κ = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CLowSlot β g₀ ε N) : ℝ) * M → ∀ x ∈ Loc s,
      (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ =>
        ¬ cqlowSame s (arg κ (1 + n + σ)) (arg κ (1 + n + σ + drawDifference x))).card ≤ η') :
    let a := Fintype.card (CLowSlot β g₀ ε N)
    let e := Fintype.equivFin (CLowSlot β g₀ ε N)
    ‖cupMean T (fun t => ∏ κ, cqlocLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ a)
      ≤ (FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))).real
          (fun v => ‖intervalMean 1 T (complexCube (cqlowR β g₀ ε N grp F arg)
            (fun j => drawDifference (v j)))‖) +
        2 * (a * 2 ^ a * Fintype.card Cp * (η + η')) + vdError a M T := by
  intro a e
  have ha : 0 < a := Fintype.card_pos_iff.2 ⟨⟨g₀, none⟩⟩
  set U : Fin a → ℤ → ℂ := fun j => cqlowU grp F arg (e.symm j) with hUdef
  have hU : ∀ j y, ‖U j y‖ = 1 := fun j y => cqlowU_norm grp hF arg _ _
  have hprod : (fun t => ∏ κ, cqlocLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t)) =
      fun t => cqlowR β g₀ ε N grp F arg t * ∏ j, U j t := by
    funext t
    rw [cqlow_prod_eq]
    congr 1
    exact (Equiv.prod_comp e.symm (fun s => cqlowU grp F arg s t)).symm
  rw [hprod]
  set Good : (Fin a → ℤ) → ℤ → Prop := fun b y => ∀ (j : Fin a) (ω : Finset (Fin a)), j ∉ ω →
    ∀ κ, grp κ = (e.symm j).1 →
      cqlowSame (e.symm j) (arg κ (y + ∑ i ∈ ω, b i)) (arg κ (y + ∑ i ∈ ω, b i + b j))
    with hGood
  have hGE : ∀ b y, Good b y → CLocEdgeGood U b y := fun b y hg j ω hj =>
    cqlowU_eq_of_same grp F arg _ _ _ (hg j ω hj)
  have hR : ∀ y, ‖cqlowR β g₀ ε N grp F arg y‖ ≤ 1 := fun y =>
    (cqlowR_norm g₀ ε N grp F arg y).le
  refine (clow_vdc ha hT (fun j => p (e.symm j)) _ hR U hU Good hGE).trans ?_
  gcongr
  set P := FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))
  set bad : Fin a → Finset (Fin a) → Cp → (Fin a → Fin M × Fin M) → ℝ := fun j ω κ v =>
    (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ => j ∉ ω ∧ grp κ = (e.symm j).1 ∧
      ¬ cqlowSame (e.symm j)
        (arg κ (1 + n + ∑ i ∈ ω, drawDifference (v i)))
        (arg κ (1 + n + ∑ i ∈ ω, drawDifference (v i) + drawDifference (v j)))).card
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hunion : ∀ v, (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ =>
      ¬ Good (fun j => drawDifference (v j)) (1 + (n : ℤ))).card ≤ ∑ j, ∑ ω, ∑ κ, bad j ω κ v := by
    intro v
    simp only [bad, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT0.le)
    have hsub : ((Finset.range T).filter fun n : ℕ =>
        ¬ Good (fun j => drawDifference (v j)) (1 + (n : ℤ))) ⊆
        (Finset.univ : Finset (Fin a)).biUnion fun j =>
          (Finset.univ : Finset (Finset (Fin a))).biUnion fun ω =>
            (Finset.univ : Finset Cp).biUnion fun κ =>
              (Finset.range T).filter fun n : ℕ => j ∉ ω ∧ grp κ = (e.symm j).1 ∧
                ¬ cqlowSame (e.symm j)
                  (arg κ (1 + n + ∑ i ∈ ω, drawDifference (v i)))
                  (arg κ (1 + n + ∑ i ∈ ω, drawDifference (v i) + drawDifference (v j))) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hn1, hn2⟩ := hn
      simp only [hGood, not_forall] at hn2
      obtain ⟨j, ω, hj, κ, hκ, hs⟩ := hn2
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨j, ω, κ, hn1, hj, hκ, hs⟩
    refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine Finset.sum_le_sum fun ω _ => ?_
    exact_mod_cast Finset.card_biUnion_le
  have hterm : ∀ j ω κ, P.real (bad j ω κ) ≤ η + η' := by
    intro j ω κ
    have h1 : ∀ v, bad j ω κ v ≤ 1 := by
      intro v
      simp only [bad]
      rw [inv_mul_le_iff₀ hT0, mul_one]
      have := Finset.card_filter_le (Finset.range T) (fun n : ℕ => j ∉ ω ∧ grp κ = (e.symm j).1 ∧
        ¬ cqlowSame (e.symm j)
          (arg κ (1 + n + ∑ i ∈ ω, drawDifference (v i)))
          (arg κ (1 + n + ∑ i ∈ ω, drawDifference (v i) + drawDifference (v j))))
      rw [Finset.card_range] at this
      exact_mod_cast this
    have h2 := clow_real_le_of_loc (fun j => (p (e.symm j)).prod (p (e.symm j))) j
      (Loc (e.symm j)) (bad j ω κ) h1 hη' (fun v hv => by
        simp only [bad]
        by_cases hjω : j ∉ ω
        · by_cases hκ : grp κ = (e.symm j).1
          · have := hstab (e.symm j) κ hκ (∑ i ∈ ω, drawDifference (v i))
              (clow_abs_sum_drawDifference_le v ω) (v j) hv
            refine le_trans (le_of_eq ?_) this
            congr 3
            ext n
            simp only [Finset.mem_filter, hjω, hκ, not_false_eq_true, true_and]
          · simp only [hκ, false_and, and_false, Finset.filter_false, Finset.card_empty,
              Nat.cast_zero, mul_zero]
            exact hη'
        · simp only [hjω, false_and, Finset.filter_false, Finset.card_empty,
            Nat.cast_zero, mul_zero]
          exact hη')
    exact h2.trans (by linarith [hLoc (e.symm j)])
  calc P.real (fun v => (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ =>
        ¬ Good (fun j => drawDifference (v j)) (1 + (n : ℤ))).card)
      ≤ P.real (fun v => ∑ j, ∑ ω, ∑ κ, bad j ω κ v) := P.real_mono hunion
    _ = ∑ j, ∑ ω, ∑ κ, P.real (bad j ω κ) := by
        rw [FiniteLaw.real_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [FiniteLaw.real_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [FiniteLaw.real_sum]
    _ ≤ ∑ _j : Fin a, ∑ _ω : Finset (Fin a), ∑ _κ : Cp, (η + η') :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun ω _ =>
          Finset.sum_le_sum fun κ _ => hterm j ω κ
    _ = a * 2 ^ a * Fintype.card Cp * (η + η') := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end GelfondSarnak.PisotNumeration
