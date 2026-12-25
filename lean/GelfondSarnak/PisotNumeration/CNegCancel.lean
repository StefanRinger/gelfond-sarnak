import GelfondSarnak.PisotNumeration.CNegSlots
import GelfondSarnak.PisotNumeration.CLowCancel

/-!
# Case (B), one datum: differencing over all slots and the exceptional proportions

Paper, c:pisot-lower-elimination (proof), case (B): as `clow_datum_vdc`, for the slots of
case (B) (`CNegSlot`): if for every slot `s`, copy `κ` of its group, shift `|σ| ≤ aM` and
localized pair the readouts of `s` at `v_κ(t + σ)` and `v_κ(t + σ + b)` disagree for at most a
proportion `η'` of `t ∈ [1, T]`, then (`cneg_datum_vdc`)
`‖𝔼_t ∏_κ F_κ(v_κ(t))‖^{2^a} ≤ 𝔼 ‖𝔼_t cube R‖ + 2 a 2^a |Cp| (η + η') + vdError`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper, c:pisot-lower-elimination (proof), case (B), one datum: differencing once per
slot (positive and negative discarded windows and the central block), with cancellation of
every slot factor outside the exceptional sets. -/
theorem cneg_datum_vdc {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CNegFactors)
    (hF : ∀ κ, (F κ).Unit) (arg : Cp → ℤ → ℝ) {M T : ℕ} (hT : 0 < T)
    (p : CNegSlot β g₀ ε N → FiniteLaw (Fin M)) (Loc : CNegSlot β g₀ ε N → Set (Fin M × Fin M))
    {η η' : ℝ} (hη' : 0 ≤ η')
    (hLoc : ∀ s, ((p s).prod (p s)).real (fun x => if x ∈ Loc s then 0 else 1) ≤ η)
    (hstab : ∀ s κ, grp κ = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CNegSlot β g₀ ε N) : ℝ) * M → ∀ x ∈ Loc s,
      (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ =>
        ¬ cnegSame s (arg κ (1 + n + σ)) (arg κ (1 + n + σ + drawDifference x))).card
        ≤ η') :
    let a := Fintype.card (CNegSlot β g₀ ε N)
    let e := Fintype.equivFin (CNegSlot β g₀ ε N)
    ‖cupMean T (fun t => ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ a)
      ≤ (FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))).real
          (fun v => ‖intervalMean 1 T (complexCube (cnegR β g₀ ε N grp F arg)
            (fun j => drawDifference (v j)))‖) +
        2 * (a * 2 ^ a * Fintype.card Cp * (η + η')) + vdError a M T := by
  intro a e
  have ha : 0 < a := Fintype.card_pos_iff.2 ⟨⟨g₀, none⟩⟩
  set U : Fin a → ℤ → ℂ := fun j => cnegU grp F arg (e.symm j) with hUdef
  have hU : ∀ j y, ‖U j y‖ = 1 := fun j y => cnegU_norm grp hF arg _ _
  have hprod : (fun t => ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t)) =
      fun t => cnegR β g₀ ε N grp F arg t * ∏ j, U j t := by
    funext t
    rw [cneg_prod_eq]
    congr 1
    exact (Equiv.prod_comp e.symm (fun s => cnegU grp F arg s t)).symm
  rw [hprod]
  set Good : (Fin a → ℤ) → ℤ → Prop := fun b y => ∀ (j : Fin a) (ω : Finset (Fin a)), j ∉ ω →
    ∀ κ, grp κ = (e.symm j).1 →
      cnegSame (e.symm j) (arg κ (y + ∑ i ∈ ω, b i)) (arg κ (y + ∑ i ∈ ω, b i + b j))
    with hGood
  have hGE : ∀ b y, Good b y → CLocEdgeGood U b y := fun b y hg j ω hj =>
    cnegU_eq_of_same grp F arg _ _ _ (hg j ω hj)
  have hR : ∀ y, ‖cnegR β g₀ ε N grp F arg y‖ ≤ 1 := fun y => (cnegR_norm g₀ ε N grp F arg y).le
  refine (clow_vdc ha hT (fun j => p (e.symm j)) _ hR U hU Good hGE).trans ?_
  gcongr
  -- the exceptional proportion
  set P := FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))
  set bad : Fin a → Finset (Fin a) → Cp → (Fin a → Fin M × Fin M) → ℝ := fun j ω κ v =>
    (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ => j ∉ ω ∧ grp κ = (e.symm j).1 ∧
      ¬ cnegSame (e.symm j)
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
                ¬ cnegSame (e.symm j)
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
        ¬ cnegSame (e.symm j)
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
