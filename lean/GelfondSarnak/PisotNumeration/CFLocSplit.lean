import GelfondSarnak.PisotNumeration.CFLocStatement
import GelfondSarnak.PisotNumeration.CLowCancel
import GelfondSarnak.PisotNumeration.CMatBasic

/-!
# The centred lower factors split into scalar slots and retained entries

Paper, c:pisot-lower-elimination (proof), centred finite-state case. The discarded and central
factors are those of the scalar case (`CLowSlots`); only the retained factor changes.

* `CFLocFactors.sc`: the scalar factors with frequency `0` (`clocLowerValue` with `θ = 0` has
  retained factor `e(0) = 1`);
* `cfloc_lowerValue_eq`: the centred lower value is the scalar one times the retained entry;
* `cflocR`: the retained product `R(t)` of the entries of the copies of the distinguished group;
* `cfloc_prod_eq`: `∏_κ F_κ(v_κ(t)) = R(t) ∏_s U_s(t)` with the scalar slot factors `U_s`;
* `cfloc_datum_vdc`: one datum, differencing once per slot (the proof of `clow_datum_vdc` for an
  arbitrary retained product bounded by one).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The scalar factors (frequency `0`) of a centred factor. -/
def CFLocFactors.sc {nτ : ℕ} (F : CFLocFactors nτ Q) : CLocFactors nτ :=
  ⟨F.disc, F.cent, 0⟩

/-- Discarded and central functions of modulus one. -/
def CFLocFactors.Unit {nτ : ℕ} (F : CFLocFactors nτ Q) : Prop :=
  (∀ r w, ‖F.disc r w‖ = 1) ∧ ∀ ws z, ‖F.cent ws z‖ = 1

theorem CFLocFactors.sc_unit {nτ : ℕ} {F : CFLocFactors nτ Q} (h : F.Unit) : F.sc.Unit := h

theorem cfloc_entry_norm_le (c : Fld β) (Fr : PisotFrame Nm β) (ε N : ℝ)
    (E : Option (CMatEntry Q)) (v : ℝ) : ‖cflocEntry c Fr ε N E v‖ ≤ 1 := by
  unfold cflocEntry
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact cmat_factor_abs_le Fr E _

/-- The centred lower value is the scalar lower value (frequency `0`) times the retained
entry. -/
theorem cfloc_lowerValue_eq (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng)
    (ε N : ℝ) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (F : CFLocFactors nτ Q) (v : ℝ) :
    cflocLowerValue c Fr g₀ ε N τ D₁ L i F v =
      clocLowerValue c g₀ ε N τ D₁ L i F.sc v *
        (if i = g₀ then cflocEntry c Fr ε N F.ent v else 1) := by
  unfold cflocLowerValue clocLowerValue CFLocFactors.sc
  split_ifs <;> simp [eR]

open Classical in
/-- The retained product `R(t)`: the entries of the copies of the distinguished group. -/
def cflocR (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CFLocFactors nτ Q)
    (arg : Cp → ℤ → ℝ) (t : ℤ) : ℂ :=
  ∏ κ ∈ Finset.univ.filter (fun κ => grp κ = g₀), cflocEntry c Fr ε N (F κ).ent (arg κ t)

theorem cflocR_norm_le (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng)
    (ε N : ℝ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CFLocFactors nτ Q)
    (arg : Cp → ℤ → ℝ) (t : ℤ) : ‖cflocR c Fr g₀ ε N grp F arg t‖ ≤ 1 := by
  unfold cflocR
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun κ _ => cfloc_entry_norm_le _ _ _ _ _ _

theorem cfloc_clowR_sc (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type}
    [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CFLocFactors nτ Q) (arg : Cp → ℤ → ℝ)
    (t : ℤ) : clowR c g₀ ε N grp (fun κ => (F κ).sc) arg t = 1 := by
  unfold clowR clowRet CFLocFactors.sc
  refine Finset.prod_eq_one fun κ _ => ?_
  simp [eR]

open Classical in
/-- The product of the centred lower factors of one datum splits into the retained product and
the scalar slot factors. -/
theorem cfloc_prod_eq (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (F : Cp → CFLocFactors nτ Q) (arg : Cp → ℤ → ℝ) (t : ℤ) :
    ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (F κ) (arg κ t) =
      cflocR c Fr g₀ ε N grp F arg t *
        ∏ s : CLowSlot β g₀ ε N, clowU c τ D₁ L grp (fun κ => (F κ).sc) arg s t := by
  simp_rw [cfloc_lowerValue_eq, Finset.prod_mul_distrib]
  have h1 := clow_prod_eq c g₀ ε N τ D₁ L grp (fun κ => (F κ).sc) arg t
  rw [h1, cfloc_clowR_sc, one_mul, mul_comm]
  congr 1
  unfold cflocR
  rw [Finset.prod_filter]

open Classical in
/-- Paper, c:pisot-lower-elimination (proof), one datum: differencing once per slot, with
cancellation of every slot factor outside the exceptional sets, for an arbitrary retained
product `R` bounded by one (the proof of `clow_datum_vdc`). -/
theorem cfloc_datum_vdc (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) (τ : Fin nτ → ℕ)
    (D₁ L : ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CLocFactors nτ)
    (hF : ∀ κ, (F κ).Unit) (arg : Cp → ℤ → ℝ) (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ ≤ 1) {M T : ℕ}
    (hT : 0 < T)
    (p : CLowSlot β g₀ ε N → FiniteLaw (Fin M)) (Loc : CLowSlot β g₀ ε N → Set (Fin M × Fin M))
    {η η' : ℝ} (hη' : 0 ≤ η')
    (hLoc : ∀ s, ((p s).prod (p s)).real (fun x => if x ∈ Loc s then 0 else 1) ≤ η)
    (hstab : ∀ s κ, grp κ = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CLowSlot β g₀ ε N) : ℝ) * M → ∀ x ∈ Loc s,
      (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ =>
        ¬ clowSame c τ D₁ L s (arg κ (1 + n + σ)) (arg κ (1 + n + σ + drawDifference x))).card
        ≤ η') :
    let a := Fintype.card (CLowSlot β g₀ ε N)
    let e := Fintype.equivFin (CLowSlot β g₀ ε N)
    ‖cupMean T (fun t => R t * ∏ s : CLowSlot β g₀ ε N, clowU c τ D₁ L grp F arg s t)‖ ^ (2 ^ a)
      ≤ (FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))).real
          (fun v => ‖intervalMean 1 T (complexCube R (fun j => drawDifference (v j)))‖) +
        2 * (a * 2 ^ a * Fintype.card Cp * (η + η')) + vdError a M T := by
  intro a e
  have ha : 0 < a := Fintype.card_pos_iff.2 ⟨⟨g₀, none⟩⟩
  set U : Fin a → ℤ → ℂ := fun j => clowU c τ D₁ L grp F arg (e.symm j) with hUdef
  have hU : ∀ j y, ‖U j y‖ = 1 := fun j y => clowU_norm c τ D₁ L grp hF arg _ _
  have hprod : (fun t => R t * ∏ s : CLowSlot β g₀ ε N, clowU c τ D₁ L grp F arg s t) =
      fun t => R t * ∏ j, U j t := by
    funext t
    congr 1
    exact (Equiv.prod_comp e.symm (fun s => clowU c τ D₁ L grp F arg s t)).symm
  rw [hprod]
  set Good : (Fin a → ℤ) → ℤ → Prop := fun b y => ∀ (j : Fin a) (ω : Finset (Fin a)), j ∉ ω →
    ∀ κ, grp κ = (e.symm j).1 →
      clowSame c τ D₁ L (e.symm j) (arg κ (y + ∑ i ∈ ω, b i)) (arg κ (y + ∑ i ∈ ω, b i + b j))
    with hGood
  have hGE : ∀ b y, Good b y → CLocEdgeGood U b y := fun b y hg j ω hj =>
    clowU_eq_of_same c τ D₁ L grp F arg _ _ _ (hg j ω hj)
  refine (clow_vdc ha hT (fun j => p (e.symm j)) R hR U hU Good hGE).trans ?_
  gcongr
  -- the exceptional proportion
  set P := FiniteLaw.independent (fun j => (p (e.symm j)).prod (p (e.symm j)))
  set bad : Fin a → Finset (Fin a) → Cp → (Fin a → Fin M × Fin M) → ℝ := fun j ω κ v =>
    (T : ℝ)⁻¹ * ((Finset.range T).filter fun n : ℕ => j ∉ ω ∧ grp κ = (e.symm j).1 ∧
      ¬ clowSame c τ D₁ L (e.symm j)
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
                ¬ clowSame c τ D₁ L (e.symm j)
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
        ¬ clowSame c τ D₁ L (e.symm j)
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
