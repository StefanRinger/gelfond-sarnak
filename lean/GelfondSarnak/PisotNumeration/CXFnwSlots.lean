import GelfondSarnak.PisotNumeration.CXFnwStatement
import GelfondSarnak.PisotNumeration.CLowCancel
import GelfondSarnak.PisotNumeration.CMatBasic

/-!
# The slots of the lower elimination with the negative retained window

Paper, proof of Lemma `c:negative-window`, "Lower elimination": "apply the shifted
Cauchy–Schwarz inequality once per discarded factor with its independent direction law". The
discarded factors of one group are the positive discarded windows `[rW − W, rW)`, `A_1 < r ≤ H`
(`cxfnwPosSet`, in both groups), the negative discarded windows `[−(r+1)W, −rW)`,
`A_1 ≤ r < H_-`, without the retained window of the distinguished group (`cxfnwNegSet`), and the
central block `[−A_1 W, A_1 W)` (read at the fixed translates).

* `CXFnwSlot`: the slots `(i, some (inl r))`, `(i, some (inr r))`, `(i, none)`;
* `cxfnwSame`: the readouts of a slot agree;
* `cxfnwU`, `cxfnwRet`: the slot factors and the retained product of transition entries;
* `cxfnw_prod_eq`: the product of the lower factors of one datum splits into both;
* `cxfnw_datum_vdc`: differencing once per slot, with cancellation of every slot factor outside
  the exceptional sets (as `cneg_datum_vdc`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The slots with the negative retained window: for each group `i`, the positive discarded
windows `some (inl r)`, the negative discarded windows `some (inr r)` and the central block
`none`. -/
abbrev CXFnwSlot {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) : Type :=
  Σ i : Fin ng, Option (cxfnwPosSet β ε N ⊕ cxfnwNegSet β g₀ ε N i)

/-- The readouts of the slot `s` agree at `v` and `v'` (the central block at every translate). -/
def cxfnwSame {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) (s : CXFnwSlot β g₀ ε N)
    (v v' : ℝ) : Prop :=
  match s.2 with
  | some (Sum.inl r) => clocWord β v (r.1 * csampW β ε N) (csampW β ε N) =
      clocWord β v' (r.1 * csampW β ε N) (csampW β ε N)
  | some (Sum.inr r) => cnegNegWord β v r.1 (csampW β ε N) =
      cnegNegWord β v' r.1 (csampW β ε N)
  | none => ∀ a, cnegCentWord β ε N (v + (τ a : ℝ)) = cnegCentWord β ε N (v' + (τ a : ℝ))

/-- Lower factors of modulus one (discarded and central functions). -/
def CXFnwFactors.Unit {nτ : ℕ} {Q : Type} (F : CXFnwFactors nτ Q) : Prop :=
  (∀ r w, ‖F.disc r w‖ = 1) ∧ (∀ r w, ‖F.ndisc r w‖ = 1) ∧ ∀ ws, ‖F.cent ws‖ = 1

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The slot factor `U_s(t)`. -/
def cxfnwU {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q) (arg : Cp → ℤ → ℝ)
    (s : CXFnwSlot β g₀ ε N) (t : ℤ) : ℂ :=
  ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = s.1),
    match s.2 with
    | some (Sum.inl r) => (F κ).disc r.1
        (clocWord β (arg κ t) (r.1 * csampW β ε N) (csampW β ε N))
    | some (Sum.inr r) => (F κ).ndisc r.1 (cnegNegWord β (arg κ t) r.1 (csampW β ε N))
    | none => (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ)))

/-- The retained product `R(t) = ∏_{κ ∈ g₀} E_κ(e_{[K_-, K_-+W)}(v_κ(t)))`. -/
def cxfnwRet (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q) (arg : Cp → ℤ → ℝ) (t : ℤ) : ℂ :=
  ∏ κ, if grp κ = g₀ then cxfnwEntry Fr ε N (F κ).ent (arg κ t) else 1

theorem cxfnw_entry_norm_le (Fr : PisotFrame Nm β) (ε N : ℝ) (E : Option (CMatEntry Q))
    (v : ℝ) : ‖cxfnwEntry Fr ε N E v‖ ≤ 1 := by
  unfold cxfnwEntry
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact cmat_factor_abs_le Fr _ _

theorem cxfnwRet_norm_le (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type}
    [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q) (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ‖cxfnwRet Fr g₀ ε N grp F arg t‖ ≤ 1 := by
  unfold cxfnwRet
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun κ _ => ?_
  split_ifs
  · exact cxfnw_entry_norm_le Fr ε N _ _
  · simp

theorem cxfnwU_norm {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) {Cp : Type}
    [Fintype Cp] (grp : Cp → Fin ng) {F : Cp → CXFnwFactors nτ Q} (hF : ∀ κ, (F κ).Unit)
    (arg : Cp → ℤ → ℝ) (s : CXFnwSlot β g₀ ε N) (t : ℤ) : ‖cxfnwU τ grp F arg s t‖ = 1 := by
  unfold cxfnwU
  rw [norm_prod]
  refine Finset.prod_eq_one fun κ _ => ?_
  rcases s with ⟨i, _ | r | r⟩
  · exact (hF κ).2.2 _
  · exact (hF κ).1 _ _
  · exact (hF κ).2.1 _ _

theorem cxfnwU_eq_of_same {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) {Cp : Type}
    [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q) (arg : Cp → ℤ → ℝ)
    (s : CXFnwSlot β g₀ ε N) (t t' : ℤ)
    (h : ∀ κ, grp κ = s.1 → cxfnwSame τ s (arg κ t) (arg κ t')) :
    cxfnwU τ grp F arg s t = cxfnwU τ grp F arg s t' := by
  unfold cxfnwU
  refine Finset.prod_congr rfl fun κ hκ => ?_
  have hκ' := h κ (Finset.mem_filter.1 hκ).2
  rcases s with ⟨i, _ | r | r⟩
  · have : (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ))) =
        fun a => cnegCentWord β ε N (arg κ t' + (τ a : ℝ)) := funext hκ'
    simp only [this]
  · have : clocWord β (arg κ t) (r.1 * csampW β ε N) (csampW β ε N) =
        clocWord β (arg κ t') (r.1 * csampW β ε N) (csampW β ε N) := hκ'
    simp only [this]
  · have : cnegNegWord β (arg κ t) r.1 (csampW β ε N) =
        cnegNegWord β (arg κ t') r.1 (csampW β ε N) := hκ'
    simp only [this]

/-- The product of the lower factors of one datum splits into the retained product and the slot
factors. -/
theorem cxfnw_prod_eq (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q)
    (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t) =
      cxfnwRet Fr g₀ ε N grp F arg t * ∏ s : CXFnwSlot β g₀ ε N, cxfnwU τ grp F arg s t := by
  set W := csampW β ε N
  have hval : ∀ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t) =
      (∏ r ∈ cxfnwPosSet β ε N, (F κ).disc r (clocWord β (arg κ t) (r * W) W)) *
      (∏ r ∈ cxfnwNegSet β g₀ ε N (grp κ), (F κ).ndisc r (cnegNegWord β (arg κ t) r W)) *
      (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ))) *
      (if grp κ = g₀ then cxfnwEntry Fr ε N (F κ).ent (arg κ t) else 1) := fun κ => rfl
  simp_rw [hval, Finset.prod_mul_distrib]
  have hslot : ∏ s : CXFnwSlot β g₀ ε N, cxfnwU τ grp F arg s t =
      ∏ i : Fin ng, ((∏ r : cxfnwPosSet β ε N,
          ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
            (F κ).disc r.1 (clocWord β (arg κ t) (r.1 * W) W)) *
        (∏ r : cxfnwNegSet β g₀ ε N i, ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
            (F κ).ndisc r.1 (cnegNegWord β (arg κ t) r.1 W)) *
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ)))) := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_option, Fintype.prod_sum_type, mul_comm]
    rfl
  have hdisc : ∏ κ, ∏ r ∈ cxfnwPosSet β ε N, (F κ).disc r (clocWord β (arg κ t) (r * W) W) =
      ∏ i : Fin ng, ∏ r : cxfnwPosSet β ε N,
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).disc r.1 (clocWord β (arg κ t) (r.1 * W) W) := by
    rw [← Finset.prod_fiberwise Finset.univ grp]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine (Finset.prod_congr rfl fun κ _ => ?_).trans Finset.prod_comm
    rw [← Finset.prod_coe_sort]
  have hndisc : ∏ κ, ∏ r ∈ cxfnwNegSet β g₀ ε N (grp κ),
        (F κ).ndisc r (cnegNegWord β (arg κ t) r W) =
      ∏ i : Fin ng, ∏ r : cxfnwNegSet β g₀ ε N i,
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).ndisc r.1 (cnegNegWord β (arg κ t) r.1 W) := by
    rw [← Finset.prod_fiberwise Finset.univ grp]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine (Finset.prod_congr rfl fun κ hκ => ?_).trans Finset.prod_comm
    rw [(Finset.mem_filter.1 hκ).2, ← Finset.prod_coe_sort]
  have hcent : ∏ κ, (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ))) =
      ∏ i : Fin ng, ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
        (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ))) :=
    (Finset.prod_fiberwise Finset.univ grp _).symm
  rw [hslot, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hdisc, ← hndisc, ← hcent]
  unfold cxfnwRet
  ring

open Classical in
/-- Paper, c:negative-window (lower elimination), one datum: differencing once per slot
(positive and negative discarded windows and the central block), with cancellation of every slot
factor outside the exceptional sets. -/
theorem cxfnw_datum_vdc (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q)
    (hF : ∀ κ, (F κ).Unit) (arg : Cp → ℤ → ℝ) {M T : ℕ} (hT : 0 < T)
    (p : CXFnwSlot β g₀ ε N → FiniteLaw (Fin M))
    (Loc : CXFnwSlot β g₀ ε N → Set (Fin M × Fin M)) {η η' : ℝ} (hη' : 0 ≤ η')
    (hLoc : ∀ s, ((p s).prod (p s)).real (fun x => if x ∈ Loc s then 0 else 1) ≤ η)
    (hstab : ∀ s κ, grp κ = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) * M → ∀ x ∈ Loc s,
      (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ =>
        ¬ cxfnwSame τ s (arg κ (1 + n + σ)) (arg κ (1 + n + σ + drawDifference x))).card
        ≤ η') :
    let a := Fintype.card (CXFnwSlot β g₀ ε N)
    let e := Fintype.equivFin (CXFnwSlot β g₀ ε N)
    ‖cupMean T (fun t => ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ a)
      ≤ (FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))).real
          (fun v => ‖intervalMean 1 T (complexCube (cxfnwRet Fr g₀ ε N grp F arg)
            (fun j => drawDifference (v j)))‖) +
        2 * (a * 2 ^ a * Fintype.card Cp * (η + η')) + vdError a M T := by
  intro a e
  have ha : 0 < a := Fintype.card_pos_iff.2 ⟨⟨g₀, none⟩⟩
  set U : Fin a → ℤ → ℂ := fun j => cxfnwU τ grp F arg (e.symm j) with hUdef
  have hU : ∀ j y, ‖U j y‖ = 1 := fun j y => cxfnwU_norm τ grp hF arg _ _
  have hprod : (fun t => ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t)) =
      fun t => cxfnwRet Fr g₀ ε N grp F arg t * ∏ j, U j t := by
    funext t
    rw [cxfnw_prod_eq]
    congr 1
    exact (Equiv.prod_comp e.symm (fun s => cxfnwU τ grp F arg s t)).symm
  rw [hprod]
  set Good : (Fin a → ℤ) → ℤ → Prop := fun b y => ∀ (j : Fin a) (ω : Finset (Fin a)), j ∉ ω →
    ∀ κ, grp κ = (e.symm j).1 →
      cxfnwSame τ (e.symm j) (arg κ (y + ∑ i ∈ ω, b i)) (arg κ (y + ∑ i ∈ ω, b i + b j))
    with hGood
  have hGE : ∀ b y, Good b y → CLocEdgeGood U b y := fun b y hg j ω hj =>
    cxfnwU_eq_of_same τ grp F arg _ _ _ (hg j ω hj)
  refine (clow_vdc ha hT (fun j => p (e.symm j)) _ (cxfnwRet_norm_le Fr g₀ ε N grp F arg)
    U hU Good hGE).trans ?_
  gcongr
  -- the exceptional proportion
  set P := FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))
  set bad : Fin a → Finset (Fin a) → Cp → (Fin a → Fin M × Fin M) → ℝ := fun j ω κ v =>
    (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ => j ∉ ω ∧ grp κ = (e.symm j).1 ∧
      ¬ cxfnwSame τ (e.symm j)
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
                ¬ cxfnwSame τ (e.symm j)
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
      have := Finset.card_filter_le (Finset.range T) (fun n : ℕ => j ∉ ω ∧
        grp κ = (e.symm j).1 ∧ ¬ cxfnwSame τ (e.symm j)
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
