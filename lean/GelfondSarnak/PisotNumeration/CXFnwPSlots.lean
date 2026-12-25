import GelfondSarnak.PisotNumeration.CXFnwSlots
import GelfondSarnak.PisotNumeration.CXFcmPosStatement
import GelfondSarnak.PisotNumeration.CNegSlots
import GelfondSarnak.PisotNumeration.CXFnwSlotLaw

/-!
# The slots of the case-(B) lower elimination at a positive retained window

Paper, c:pisot-local in case (B) "if a retained centred automaton entry is used", at the
positive retained window `[K, K+W)` (the first term of the proof of `c:full-automata`): the slots
are those of case (B) (`CNegSlot`: positive discarded windows `clocDiscSet`, all negative
discarded windows `cnegNegSet`, the central block), the central block read at the fixed
translates; the retained product is the product of the transition entries `cxfcmPEntry`.
The proofs are those of `CXFnwSlots` (the negative retained window) with the sets exchanged.
The slot laws and localization events are those of case (B) (`cnegSlotLaw`, `cnegSlotLoc`;
positive and negative windows by `cnegF_slot_pos`, `cnegF_slot_neg`); the central block read at
the fixed translates is `cxfnwPF_slot_cent` (the analogue of `cxfnwF_slot_cent` with the
positive target `R_*`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The readouts of the slot `s` agree at `v` and `v'` (the central block at every translate). -/
def cxfnwPSame {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) (s : CNegSlot β g₀ ε N)
    (v v' : ℝ) : Prop :=
  match s.2 with
  | some (Sum.inl r) => clocWord β v (r.1 * csampW β ε N) (csampW β ε N) =
      clocWord β v' (r.1 * csampW β ε N) (csampW β ε N)
  | some (Sum.inr r) => cnegNegWord β v r.1 (csampW β ε N) =
      cnegNegWord β v' r.1 (csampW β ε N)
  | none => ∀ a, cnegCentWord β ε N (v + (τ a : ℝ)) = cnegCentWord β ε N (v' + (τ a : ℝ))

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The slot factor `U_s(t)`. -/
def cxfnwPU {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q) (arg : Cp → ℤ → ℝ)
    (s : CNegSlot β g₀ ε N) (t : ℤ) : ℂ :=
  ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = s.1),
    match s.2 with
    | some (Sum.inl r) => (F κ).disc r.1
        (clocWord β (arg κ t) (r.1 * csampW β ε N) (csampW β ε N))
    | some (Sum.inr r) => (F κ).ndisc r.1 (cnegNegWord β (arg κ t) r.1 (csampW β ε N))
    | none => (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ)))

/-- The retained product `R(t) = ∏_{κ ∈ g₀} E_κ(e_{[K, K+W)}(v_κ(t)))`. -/
def cxfnwPRet (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q) (arg : Cp → ℤ → ℝ) (t : ℤ) : ℂ :=
  ∏ κ, if grp κ = g₀ then cxfcmPEntry Fr ε N (F κ).ent (arg κ t) else 1

theorem cxfnwP_entry_norm_le (Fr : PisotFrame Nm β) (ε N : ℝ) (E : Option (CMatEntry Q))
    (v : ℝ) : ‖cxfcmPEntry Fr ε N E v‖ ≤ 1 := by
  unfold cxfcmPEntry
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact cmat_factor_abs_le Fr _ _

theorem cxfnwPRet_norm_le (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type}
    [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q) (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ‖cxfnwPRet Fr g₀ ε N grp F arg t‖ ≤ 1 := by
  unfold cxfnwPRet
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun κ _ => ?_
  split_ifs
  · exact cxfnwP_entry_norm_le Fr ε N _ _
  · simp

theorem cxfnwPU_norm {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) {Cp : Type}
    [Fintype Cp] (grp : Cp → Fin ng) {F : Cp → CXFnwFactors nτ Q} (hF : ∀ κ, (F κ).Unit)
    (arg : Cp → ℤ → ℝ) (s : CNegSlot β g₀ ε N) (t : ℤ) : ‖cxfnwPU τ grp F arg s t‖ = 1 := by
  unfold cxfnwPU
  rw [norm_prod]
  refine Finset.prod_eq_one fun κ _ => ?_
  rcases s with ⟨i, _ | r | r⟩
  · exact (hF κ).2.2 _
  · exact (hF κ).1 _ _
  · exact (hF κ).2.1 _ _

theorem cxfnwPU_eq_of_same {ng nτ : ℕ} {g₀ : Fin ng} {ε N : ℝ} (τ : Fin nτ → ℕ) {Cp : Type}
    [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q) (arg : Cp → ℤ → ℝ)
    (s : CNegSlot β g₀ ε N) (t t' : ℤ)
    (h : ∀ κ, grp κ = s.1 → cxfnwPSame τ s (arg κ t) (arg κ t')) :
    cxfnwPU τ grp F arg s t = cxfnwPU τ grp F arg s t' := by
  unfold cxfnwPU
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
theorem cxfnwP_prod_eq (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q)
    (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ∏ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t) =
      cxfnwPRet Fr g₀ ε N grp F arg t * ∏ s : CNegSlot β g₀ ε N, cxfnwPU τ grp F arg s t := by
  set W := csampW β ε N
  have hval : ∀ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t) =
      (∏ r ∈ clocDiscSet β g₀ ε N (grp κ), (F κ).disc r (clocWord β (arg κ t) (r * W) W)) *
      (∏ r ∈ cnegNegSet β ε N, (F κ).ndisc r (cnegNegWord β (arg κ t) r W)) *
      (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ))) *
      (if grp κ = g₀ then cxfcmPEntry Fr ε N (F κ).ent (arg κ t) else 1) := fun κ => rfl
  simp_rw [hval, Finset.prod_mul_distrib]
  have hslot : ∏ s : CNegSlot β g₀ ε N, cxfnwPU τ grp F arg s t =
      ∏ i : Fin ng, ((∏ r : clocDiscSet β g₀ ε N i,
          ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
            (F κ).disc r.1 (clocWord β (arg κ t) (r.1 * W) W)) *
        (∏ r : cnegNegSet β ε N, ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
            (F κ).ndisc r.1 (cnegNegWord β (arg κ t) r.1 W)) *
        ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
          (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ)))) := by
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
  have hcent : ∏ κ, (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ))) =
      ∏ i : Fin ng, ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = i),
        (F κ).cent (fun a => cnegCentWord β ε N (arg κ t + (τ a : ℝ))) :=
    (Finset.prod_fiberwise Finset.univ grp _).symm
  rw [hslot, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hdisc, ← hndisc, ← hcent]
  unfold cxfnwPRet
  ring

open Classical in
/-- Paper, c:negative-window (lower elimination), one datum: differencing once per slot
(positive and negative discarded windows and the central block), with cancellation of every slot
factor outside the exceptional sets. -/
theorem cxfnwP_datum_vdc (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ Q)
    (hF : ∀ κ, (F κ).Unit) (arg : Cp → ℤ → ℝ) {M T : ℕ} (hT : 0 < T)
    (p : CNegSlot β g₀ ε N → FiniteLaw (Fin M))
    (Loc : CNegSlot β g₀ ε N → Set (Fin M × Fin M)) {η η' : ℝ} (hη' : 0 ≤ η')
    (hLoc : ∀ s, ((p s).prod (p s)).real (fun x => if x ∈ Loc s then 0 else 1) ≤ η)
    (hstab : ∀ s κ, grp κ = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CNegSlot β g₀ ε N) : ℝ) * M → ∀ x ∈ Loc s,
      (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ =>
        ¬ cxfnwPSame τ s (arg κ (1 + n + σ)) (arg κ (1 + n + σ + drawDifference x))).card
        ≤ η') :
    let a := Fintype.card (CNegSlot β g₀ ε N)
    let e := Fintype.equivFin (CNegSlot β g₀ ε N)
    ‖cupMean T (fun t => ∏ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ a)
      ≤ (FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))).real
          (fun v => ‖intervalMean 1 T (complexCube (cxfnwPRet Fr g₀ ε N grp F arg)
            (fun j => drawDifference (v j)))‖) +
        2 * (a * 2 ^ a * Fintype.card Cp * (η + η')) + vdError a M T := by
  intro a e
  have ha : 0 < a := Fintype.card_pos_iff.2 ⟨⟨g₀, none⟩⟩
  set U : Fin a → ℤ → ℂ := fun j => cxfnwPU τ grp F arg (e.symm j) with hUdef
  have hU : ∀ j y, ‖U j y‖ = 1 := fun j y => cxfnwPU_norm τ grp hF arg _ _
  have hprod : (fun t => ∏ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t)) =
      fun t => cxfnwPRet Fr g₀ ε N grp F arg t * ∏ j, U j t := by
    funext t
    rw [cxfnwP_prod_eq]
    congr 1
    exact (Equiv.prod_comp e.symm (fun s => cxfnwPU τ grp F arg s t)).symm
  rw [hprod]
  set Good : (Fin a → ℤ) → ℤ → Prop := fun b y => ∀ (j : Fin a) (ω : Finset (Fin a)), j ∉ ω →
    ∀ κ, grp κ = (e.symm j).1 →
      cxfnwPSame τ (e.symm j) (arg κ (y + ∑ i ∈ ω, b i)) (arg κ (y + ∑ i ∈ ω, b i + b j))
    with hGood
  have hGE : ∀ b y, Good b y → CLocEdgeGood U b y := fun b y hg j ω hj =>
    cxfnwPU_eq_of_same τ grp F arg _ _ _ (hg j ω hj)
  refine (clow_vdc ha hT (fun j => p (e.symm j)) _ (cxfnwPRet_norm_le Fr g₀ ε N grp F arg)
    U hU Good hGE).trans ?_
  gcongr
  -- the exceptional proportion
  set P := FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))
  set bad : Fin a → Finset (Fin a) → Cp → (Fin a → Fin M × Fin M) → ℝ := fun j ω κ v =>
    (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ => j ∉ ω ∧ grp κ = (e.symm j).1 ∧
      ¬ cxfnwPSame τ (e.symm j)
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
                ¬ cxfnwPSame τ (e.symm j)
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
        grp κ = (e.symm j).1 ∧ ¬ cxfnwPSame τ (e.symm j)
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

section CentLaw

open Finset

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof), case (B), centred finite-state: the central slots
(central block `[−A_1 W, A_1 W)` read at the fixed translates `v + τ_a`), target `R_*`. -/
theorem cxfnwPF_slot_cent (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) {nτ : ℕ}
    (τ : Fin nτ → ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      csampB0 β ε N ≤ csampM0 β ε N →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP β - 1) → ℝ),
      CLocSlopeTests (1 : Fld β) g₀ ε N vel → ∀ i : Fin ng,
      ((clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)).prod
        (clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i))).real
          (fun x => if x ∈ clowFCentLoc (csampQ β ε N ^ (-(csampB1 β : ℝ)))
            (clowFnc β ε N • vel i) then 0 else 1) ≤
        C * csampQ β ε N ^ (-κ) ∧
      (∀ arg : ℤ → ℝ, CLocAffine (1 : Fld β) ε N (vel i) arg →
        ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤
          2 * (csampT β ε N : ℝ) →
        ∀ x : Fin (clowFm β (csampW β ε N) + 1) × Fin (clowFm β (csampW β ε N) + 1),
          x ∈ clowFCentLoc (csampQ β ε N ^ (-(csampB1 β : ℝ))) (clowFnc β ε N • vel i) →
          (csampT β ε N : ℝ)⁻¹ * ((range (csampT β ε N)).filter fun n : ℕ =>
            ¬ ∀ a, cnegCentWord β ε N (arg (1 + n + σ) + (τ a : ℝ)) =
              cnegCentWord β ε N (arg (1 + n + σ + drawDifference x) + (τ a : ℝ))).card ≤
            C * csampQ β ε N ^ (-κ)) ∧
      (∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            csampRowW β (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ)) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨κs, Cs, hκs, Ws, hstab⟩ := cnegF_cent_stab hP hd mk
  obtain ⟨Wl, hloc⟩ := clowF_cent_loc hP hd
  obtain ⟨Wt, htgt⟩ := clowF_cent_target hP hd
  refine ⟨min κs 2, (nτ + 1 : ℝ) * (max Cs 0 + 8), lt_min hκs two_pos, by positivity,
    max Ws (max Wl Wt), ?_⟩
  intro ε N hW hN1 hN5 hB0 ng g₀ vel hT i
  have hTa := hT.1
  have hTd := hT.2.2.1
  have hTg := hT.2.2.2.2
  have hWs : Ws ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWl : Wl ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWt : Wt ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQκ : 0 ≤ csampQ β ε N ^ (-min κs 2) := Real.rpow_nonneg (by linarith) _
  have hnτ : (1 : ℝ) ≤ nτ + 1 := by have := (Nat.cast_nonneg nτ : (0 : ℝ) ≤ nτ); linarith
  have htesta : ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        dZ (dotR k (clowFnc β ε N • vel i)) := by
    intro k hk hkn
    unfold clowFnc
    rw [clow_dotR_smul_cupRow]
    exact hTa i k hk hkn
  refine ⟨?_, ?_, ?_⟩
  · have h := hloc (csampW β ε N) hWl _ htesta
    refine h.trans ?_
    have h2 : csampQ β ε N ^ (-2 : ℝ) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
    have : ((β : ℝ) ^ csampW β ε N) = csampQ β ε N := rfl
    rw [this]
    have h4 : (8 : ℝ) ≤ (nτ + 1 : ℝ) * (max Cs 0 + 8) := by
      nlinarith [le_max_right Cs 0]
    nlinarith
  · intro arg haff σ hσ x hx
    set T := csampT β ε N
    have hT0 : (0 : ℝ) ≤ (T : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hone : ∀ a : Fin nτ, (T : ℝ)⁻¹ * ((range T).filter fun n : ℕ =>
        cnegCentWord β ε N (arg (1 + n + σ) + (τ a : ℝ)) ≠
          cnegCentWord β ε N (arg (1 + n + σ + drawDifference x) + (τ a : ℝ))).card ≤
        Cs * csampQ β ε N ^ (-κs) := fun a =>
      hstab ε N hWs hN1 hN5 hB0 (vel i) (fun t => arg t + (τ a : ℝ))
        (cxfnw_affine_shift haff (τ a)) htesta σ hσ x hx
    have hsub : ((range T).filter fun n : ℕ =>
        ¬ ∀ a, cnegCentWord β ε N (arg (1 + n + σ) + (τ a : ℝ)) =
          cnegCentWord β ε N (arg (1 + n + σ + drawDifference x) + (τ a : ℝ))) ⊆
        (Finset.univ : Finset (Fin nτ)).biUnion fun a => (range T).filter fun n : ℕ =>
          cnegCentWord β ε N (arg (1 + n + σ) + (τ a : ℝ)) ≠
            cnegCentWord β ε N (arg (1 + n + σ + drawDifference x) + (τ a : ℝ)) := by
      intro n hn
      rw [Finset.mem_filter, not_forall] at hn
      obtain ⟨hn1, a, ha⟩ := hn
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨a, hn1, ha⟩
    have hcard := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans
      Finset.card_biUnion_le)
    push_cast at hcard
    have h1 : (T : ℝ)⁻¹ * ((range T).filter fun n : ℕ =>
        ¬ ∀ a, cnegCentWord β ε N (arg (1 + n + σ) + (τ a : ℝ)) =
          cnegCentWord β ε N (arg (1 + n + σ + drawDifference x) + (τ a : ℝ))).card ≤
        ∑ _a : Fin nτ, Cs * csampQ β ε N ^ (-κs) := by
      refine (mul_le_mul_of_nonneg_left hcard hT0).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hone a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans ?_
    have h2 : csampQ β ε N ^ (-κs) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
    have h3 : 0 ≤ csampQ β ε N ^ (-κs) := Real.rpow_nonneg (by linarith) _
    have h5 : Cs * csampQ β ε N ^ (-κs) ≤ (max Cs 0 + 8) * csampQ β ε N ^ (-min κs 2) := by
      nlinarith [le_max_left Cs 0, le_max_right Cs 0]
    have h6 : (nτ : ℝ) ≤ nτ + 1 := by linarith
    have h7 : 0 ≤ (max Cs 0 + 8) * csampQ β ε N ^ (-min κs 2) :=
      mul_nonneg (by linarith [le_max_right Cs 0]) hQκ
    calc (nτ : ℝ) * (Cs * csampQ β ε N ^ (-κs))
        ≤ (nτ + 1 : ℝ) * ((max Cs 0 + 8) * csampQ β ε N ^ (-min κs 2)) := by
          rcases (Nat.cast_nonneg nτ : (0 : ℝ) ≤ nτ).eq_or_lt with h0 | h0
          · rw [← h0, zero_mul]; positivity
          · exact mul_le_mul h6 h5 (by nlinarith) (by linarith)
      _ = _ := by ring
  · intro ℓ hℓ hℓn
    refine htgt (csampW β ε N) hWt _ htesta _ ?_ ?_
    · exact (hTd ℓ hℓ (hℓn.trans (clowF_eta_le hP hd ε N))).2
    · intro k hk hkn
      unfold clowFnc
      rw [clow_dotR_smul_cupRow]
      exact hTg i k hk hkn ℓ hℓ hℓn

end CentLaw

end GelfondSarnak.PisotNumeration
