import GelfondSarnak.PisotNumeration.CFLocCube
import GelfondSarnak.PisotNumeration.CLowFDatum

/-!
# One datum of the centred lower elimination

Paper, c:pisot-lower-elimination (proof), centred finite-state case, for one datum:
differencing once per slot with the slot laws of `CLowFSlot` (`cfloc_datum_vdc`; the slots,
their laws, localization and stability events are exactly those of the scalar case),
cancellation of all slot factors outside the localization events, and the Haar replacement of
the retained cube of transition entries (`cfloc_ret_haar`):

`‖𝔼_t ∏_κ F_κ(v_κ(t))‖^{2^a} ≤ 𝔼_{δ} ‖∫ ∏_ω 𝒞^{|ω|} F(x + ω·y(δ)) dx‖ + C(a2^a|Cp| + r2^a + 1)Q^{-κ}
  + vdError`,

with the cube product `cmatProd` of `c:matrix-cube`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof), centred finite-state case: one datum. The power
`2^a` of the absolute lower mean (`a` the number of slots) is bounded by the expected
retained-cube integral of `c:matrix-cube` (entries of the copies of the distinguished group,
enumerated by `e`; offsets `π p_R(v_{e j}(0) − v_{κ₀}(0))`, directions `π(δ_i w_R v_{g₀})`) plus
power errors. -/
theorem cfloc_datum (hW : WeakFiniteness) (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β)
    (c : Fld β) (hc : 0 < (c : ℝ)) (D₁ : ℕ) (hD₁c : IsIntegral ℤ ((D₁ : Fld β) * c)) {nτ : ℕ}
    (τ : Fin nτ → ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) → csampB0 β ε N ≤ csampM0 β ε N →
      csampR β ε N ≤ csampM0 β ε N →
      ∀ {St : Type} [Fintype St] [DecidableEq St] {Nm : Automaton (⌊β⌋₊ + 1) St}
        (Fr : PisotFrame Nm β) {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp]
        (grp : Cp → Fin ng) (F : Cp → CFLocFactors nτ St), (∀ κ, (F κ).Unit) →
      ∀ (vel : Fin ng → Fin (dimP β - 1) → ℝ) (arg : Cp → ℤ → ℝ),
      CLocSlopeTests c g₀ ε N vel → (∀ κ, CLocAffine c ε N (vel (grp κ)) (arg κ)) →
      ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
      (Fintype.card (CLowSlot β g₀ ε N) : ℝ) * ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) +
          ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤ 2 * (csampT β ε N : ℝ) →
      ∀ (r : ℕ) (e : Fin r ≃ {κ // grp κ = g₀}) (κ₀ : Cp),
      ‖cupMean (csampT β ε N)
          (fun t => ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (F κ) (arg κ t))‖ ^
          (2 ^ Fintype.card (CLowSlot β g₀ ε N)) ≤
        (FiniteLaw.independent (fun j =>
          (clowFSlotLaw c vel ((Fintype.equivFin (CLowSlot β g₀ ε N)).symm j)).prod
            (clowFSlotLaw c vel ((Fintype.equivFin (CLowSlot β g₀ ε N)).symm j)))).real
          (fun v => ‖∫ x, cmatProd Fr (fun j => (F (e j).1).ent) (cmatCan (csampW β ε N))
            (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv β c (csampM0 β ε N) (csampR β ε N) (vel g₀))) x‖) +
        C * ((Fintype.card (CLowSlot β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CLowSlot β g₀ ε N) *
          Fintype.card Cp + r * 2 ^ Fintype.card (CLowSlot β g₀ ε N) + 1) *
          csampQ β ε N ^ (-κ) +
        vdError (Fintype.card (CLowSlot β g₀ ε N)) (clowFm β (csampW β ε N) + 1)
          (csampT β ε N) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨c₀, hc₀, κo, Co, hκo, hCo, Wo, hord⟩ := clowF_slot_ord hP hd mk c hc
  obtain ⟨κc, Cc, hκc, hCc, Wc, hcent⟩ := clowF_slot_cent hP hd mk c hc D₁ hD₁c τ
  obtain ⟨cR, CR, hcR, hCR, WR, hret⟩ := cfloc_ret_haar hW hP hd c hc
  refine ⟨min (min κo κc) cR, 4 * (Co + Cc) + CR, lt_min (lt_min hκo hκc) hcR,
    by positivity, max Wo (max Wc WR), ?_⟩
  intro ε N hW hN1 hN5 hB0 hRM St _ _ Nm Fr ng g₀ Cp _ grp F hF vel arg hT haff L hL haM r e κ₀
  have hWo : Wo ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWc : Wc ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWR : WR ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  obtain ⟨Q, hQ⟩ : ∃ Q, csampQ β ε N = Q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  set κ := min (min κo κc) cR with hκ
  have hκo' : Q ^ (-κo) ≤ Q ^ (-κ) :=
    clowF_rpow_mono hQ1 (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
  have hκc' : Q ^ (-κc) ≤ Q ^ (-κ) :=
    clowF_rpow_mono hQ1 (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
  have hκR : Q ^ (-cR) ≤ Q ^ (-κ) := clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
  have hQκ : 0 ≤ Q ^ (-κ) := Real.rpow_nonneg hQ0.le _
  have hQo : 0 ≤ Q ^ (-κo) := Real.rpow_nonneg hQ0.le _
  have hQc : 0 ≤ Q ^ (-κc) := Real.rpow_nonneg hQ0.le _
  set η : ℝ := (Co + Cc) * Q ^ (-κ) with hη
  have hη0 : 0 ≤ η := by positivity
  have hCoη : Co * Q ^ (-κo) ≤ η := by
    rw [hη]; nlinarith [mul_le_mul_of_nonneg_left hκo' hCo, mul_nonneg hCc hQκ]
  have hCcη : Cc * Q ^ (-κc) ≤ η := by
    rw [hη]; nlinarith [mul_le_mul_of_nonneg_left hκc' hCc, mul_nonneg hCo hQκ]
  set M : ℕ := clowFm β (csampW β ε N) + 1 with hM
  set a : ℕ := Fintype.card (CLowSlot β g₀ ε N) with ha
  have hMa : ∀ σ : ℤ, |(σ : ℝ)| ≤ (a : ℝ) * M → |(σ : ℝ)| + (M : ℝ) + 1 ≤ 2 * (csampT β ε N : ℝ) :=
    fun σ hσ => by linarith
  have hT0 : 0 < csampT β ε N := by
    have h := (clowF_T_bounds hβ ε N).1
    have : (1 : ℝ) ≤ csampQ β ε N ^ (csampF2 β : ℝ) :=
      Real.one_le_rpow (clowF_Q_ge_one hβ _) (by positivity)
    exact_mod_cast (show (0 : ℝ) < csampT β ε N by linarith)
  -- localization and stability of all slots
  have hLoc : ∀ s : CLowSlot β g₀ ε N, ((clowFSlotLaw c vel s).prod (clowFSlotLaw c vel s)).real
      (fun x => if x ∈ clowFSlotLoc (M := M) c c₀ vel s then 0 else 1) ≤ η := by
    rintro ⟨i, _ | r⟩
    · have h := (hcent ε N hWc hN1 hN5 hB0 g₀ vel hT i).1
      exact h.trans (by rw [hQ]; exact hCcη)
    · have h := (hord ε N hWo hN1 hN5 g₀ vel hT i r).1
      rw [hQ] at h
      exact h.trans hCoη
  have hstab : ∀ (s : CLowSlot β g₀ ε N) κ, grp κ = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CLowSlot β g₀ ε N) : ℝ) * M →
      ∀ x ∈ clowFSlotLoc (M := M) c c₀ vel s,
      (csampT β ε N : ℝ)⁻¹ * ((Finset.range (csampT β ε N)).filter fun n : ℕ =>
        ¬ clowSame c τ D₁ L s (arg κ (1 + n + σ)) (arg κ (1 + n + σ + drawDifference x))).card
        ≤ η := by
    rintro ⟨i, _ | r⟩ κ' hκ' σ hσ x hx
    · have haffκ := haff κ'
      simp only at hκ'
      rw [hκ'] at haffκ
      have h := (hcent ε N hWc hN1 hN5 hB0 g₀ vel hT i).2.1 (arg κ') haffκ L hL σ (hMa σ hσ)
        x hx
      refine le_trans (le_of_eq ?_) (h.trans (by rw [hQ]; exact hCcη))
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
    · have haffκ := haff κ'
      simp only at hκ'
      rw [hκ'] at haffκ
      have h := (hord ε N hWo hN1 hN5 g₀ vel hT i r).2.1 (arg κ') haffκ σ (hMa σ hσ) x hx
      refine le_trans (le_of_eq ?_) (h.trans (by rw [hQ]; exact hCoη))
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
  have hvdc := cfloc_datum_vdc c g₀ ε N τ D₁ L grp (fun κ => (F κ).sc)
    (fun κ => CFLocFactors.sc_unit (hF κ)) arg (cflocR c Fr g₀ ε N grp F arg)
    (cflocR_norm_le c Fr g₀ ε N grp F arg) hT0 (clowFSlotLaw c vel)
    (clowFSlotLoc (M := M) c c₀ vel) hη0 hLoc hstab
  simp only at hvdc
  have hsplit : (fun t => ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (F κ) (arg κ t)) =
      fun t => cflocR c Fr g₀ ε N grp F arg t * ∏ s : CLowSlot β g₀ ε N,
        clowU c τ D₁ L grp (fun κ => (F κ).sc) arg s t := by
    funext t
    exact cfloc_prod_eq c Fr g₀ ε N τ D₁ L grp F arg t
  rw [hsplit]
  refine hvdc.trans ?_
  -- the Haar replacement inside the expectation
  have htestc : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
      Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        distZ (csampRowW β c (csampM0 β ε N) (csampR β ε N) k (vel g₀)) := by
    intro k hk hkn
    rw [← hQ] at hkn ⊢
    exact (hT.2.2.1 k hk hkn).1
  have haff₀ : ∀ κ', grp κ' = g₀ → CLocAffine c ε N (vel g₀) (arg κ') := fun κ' h => by
    have := haff κ'; rwa [h] at this
  set ρ : Fin r → List ℕ → ℂ := fun j w =>
    ((cmatFactor Fr (F (e j).1).ent (cmatLetters β w) : ℝ) : ℂ) with hρ
  have hρ1 : ∀ j w, ‖ρ j w‖ ≤ 1 := fun j w => by
    simp only [hρ]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact cmat_factor_abs_le Fr _ _
  have hV : cflocR c Fr g₀ ε N grp F arg = fun s => ∏ j, ρ j
      (clocWord β (arg (e j).1 s / (c : ℝ)) (csampK β ε N + csampW β ε N) (csampW β ε N)) := by
    funext s
    unfold cflocR cflocEntry
    rw [Finset.prod_subtype (Finset.univ.filter fun κ => grp κ = g₀)
      (p := fun κ => grp κ = g₀) (fun κ => by simp)]
    rw [← Equiv.prod_comp e]
  have hrep : ∀ v : Fin a → Fin M × Fin M,
      ‖intervalMean 1 (csampT β ε N)
          (complexCube (cflocR c Fr g₀ ε N grp F arg) (fun j => drawDifference (v j)))‖ ≤
        ‖∫ x, cmatProd Fr (fun j => (F (e j).1).ent) (cmatCan (csampW β ε N))
            (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv β c (csampM0 β ε N) (csampR β ε N) (vel g₀))) x‖ +
          CR * (r * 2 ^ a + 1) * Q ^ (-cR) := by
    intro v
    have hδ : (∑ i, |((drawDifference (v i) : ℤ) : ℝ)|) + 1 ≤ 2 * (csampT β ε N : ℝ) := by
      have h1 : ∑ i, |((drawDifference (v i) : ℤ) : ℝ)| ≤ ∑ _i : Fin a, (M : ℝ) :=
        Finset.sum_le_sum fun i _ => clow_abs_drawDifference_le (v i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      linarith
    have h : ‖intervalMean 1 (csampT β ε N)
          (complexCube (cflocR c Fr g₀ ε N grp F arg) (fun j => drawDifference (v j))) -
        ∫ x, cmatProd Fr (fun j => (F (e j).1).ent) (cmatCan (csampW β ε N))
            (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv β c (csampM0 β ε N) (csampR β ε N) (vel g₀))) x‖ ≤
          CR * (r * 2 ^ a + 1) * Q ^ (-cR) := by
      have h0 := hret ε N hWR hN1 hN5 hRM (vel g₀) (by rw [hQ]; exact htestc) ρ hρ1
        (fun j => arg (e j).1) (fun j => haff₀ (e j).1 (e j).2) (arg κ₀ 0)
        (fun j => drawDifference (v j)) hδ
      rw [hQ, ← hV] at h0
      exact h0
    have := norm_sub_norm_le (intervalMean 1 (csampT β ε N)
      (complexCube (cflocR c Fr g₀ ε N grp F arg) (fun j => drawDifference (v j))))
      (∫ x, cmatProd Fr (fun j => (F (e j).1).ent) (cmatCan (csampW β ε N))
            (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv β c (csampM0 β ε N) (csampR β ε N) (vel g₀))) x)
    linarith
  have hE := FiniteLaw.real_mono (FiniteLaw.independent (fun j =>
      (clowFSlotLaw c vel ((Fintype.equivFin (CLowSlot β g₀ ε N)).symm j)).prod
        (clowFSlotLaw c vel ((Fintype.equivFin (CLowSlot β g₀ ε N)).symm j)))) hrep
  rw [clowF_real_add_const] at hE
  rw [hQ]
  have hCp : (0 : ℝ) ≤ (a : ℝ) * 2 ^ a * Fintype.card Cp := by positivity
  have hr2 : (0 : ℝ) ≤ r * 2 ^ a := by positivity
  have hfin : 2 * ((a : ℝ) * 2 ^ a * Fintype.card Cp * (η + η)) +
      CR * (r * 2 ^ a + 1) * Q ^ (-cR) ≤
      (4 * (Co + Cc) + CR) * ((a : ℝ) * 2 ^ a * Fintype.card Cp + r * 2 ^ a + 1) * Q ^ (-κ) := by
    rw [hη]
    have h1 : CR * (r * 2 ^ a + 1) * Q ^ (-cR) ≤ CR * (r * 2 ^ a + 1) * Q ^ (-κ) :=
      mul_le_mul_of_nonneg_left hκR (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hCR hCp) hQκ, mul_nonneg (mul_nonneg (add_nonneg hCo hCc)
      hr2) hQκ, mul_nonneg (add_nonneg hCo hCc) hQκ]
  linarith

end GelfondSarnak.PisotNumeration
