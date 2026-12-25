import GelfondSarnak.PisotNumeration.CXFnwCube
import GelfondSarnak.PisotNumeration.CXFnwSlotLaw
import GelfondSarnak.PisotNumeration.CLowFDatum

/-!
# One datum of the lower elimination with the negative retained window

Paper, proof of Lemma `c:negative-window`, "Lower elimination", for one datum: differencing
once per slot with the slot laws of `CXFnwSlotLaw` (`cxfnw_datum_vdc`), cancellation of all slot
factors outside the localization events, and the Haar replacement of the negative retained cube
of transition entries (`cxfnw_ret_haar`):

`‖𝔼_t ∏_κ F_κ(v_κ(t))‖^{2^a} ≤ 𝔼_{δ} ‖∫ ∏_ω 𝒞^{|ω|} F(x + ω·y(δ)) dx‖ + C(a2^a|Cp| + r2^a + 1)Q^{-κ}
  + vdError`,

with the cube product `cmatProd` of `c:matrix-cube`, the offsets `π p_{R_-}(v_j(0) − v_{κ₀}(0))`
and the directions `π(δ_i w_{R_-} v_{g₀})` at the top level `R_-` of the negative window.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:negative-window (lower elimination): one datum. The power `2^a` of the absolute
lower mean (`a` the number of slots) is bounded by the expected retained-cube integral of
`c:matrix-cube` at the top level of the negative window plus power errors. -/
theorem cxfnw_datum (hW : WeakFiniteness) (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β)
    {nτ : ℕ} (τ : Fin nτ → ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) → csampB0 β ε N ≤ csampM0 β ε N →
      2 ≤ cxfnwM β ε N → cxfnwTop β ε N ≤ cnegHm β ε N * csampW β ε N →
      ∀ {St : Type} [Fintype St] [DecidableEq St] {Nm : Automaton (⌊β⌋₊ + 1) St}
        (Fr : PisotFrame Nm β) {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp]
        (grp : Cp → Fin ng) (F : Cp → CXFnwFactors nτ St), (∀ κ, (F κ).Unit) →
      ∀ (vel : Fin ng → Fin (dimP β - 1) → ℝ) (arg : Cp → ℤ → ℝ),
      CXFnwSlopeTests β g₀ ε N vel → (∀ κ, CLocAffine (1 : Fld β) ε N (vel (grp κ)) (arg κ)) →
      (∀ κ, CNegAffineV β ε N (vel (grp κ)) (arg κ)) →
      (Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) * ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) +
          ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤ 2 * (csampT β ε N : ℝ) →
      ∀ (r : ℕ) (e : Fin r ≃ {κ // grp κ = g₀}) (κ₀ : Cp),
      ‖cupMean (csampT β ε N)
          (fun t => ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg κ t))‖ ^
          (2 ^ Fintype.card (CXFnwSlot β g₀ ε N)) ≤
        (FiniteLaw.independent (fun j =>
          (cxfnwSlotLaw vel ((Fintype.equivFin (CXFnwSlot β g₀ ε N)).symm j)).prod
            (cxfnwSlotLaw vel ((Fintype.equivFin (CXFnwSlot β g₀ ε N)).symm j)))).real
          (fun v => ‖∫ x, cmatProd Fr (fun j => (F (e j).1).ent) (cmatCan (csampW β ε N))
            (fun j => ctorProj (cnegPt β (cxfnwTop β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              cnegWv β (csampM0 β ε N) (cxfnwTop β ε N) (vel g₀))) x‖) +
        C * ((Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CXFnwSlot β g₀ ε N) *
          Fintype.card Cp + r * 2 ^ Fintype.card (CXFnwSlot β g₀ ε N) + 1) *
          csampQ β ε N ^ (-κ) +
        vdError (Fintype.card (CXFnwSlot β g₀ ε N)) (clowFm β (csampW β ε N) + 1)
          (csampT β ε N) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨c₀, hc₀, κo, Co, hκo, hCo, Wo, hpos⟩ := cxfnwF_slot_pos hP hd mk
  obtain ⟨c₀', hc₀', κn, Cn, hκn, hCn, Wn, hneg⟩ := cxfnwF_slot_neg hP hd mk
  obtain ⟨κc, Cc, hκc, hCc, Wc, hcent⟩ := cxfnwF_slot_cent hP hd mk τ
  obtain ⟨cR, CR, hcR, hCR, WR, hret⟩ := cxfnw_ret_haar hW hP hd
  refine ⟨min (min κo κn) (min κc cR), 4 * (Co + Cn + Cc) + CR,
    lt_min (lt_min hκo hκn) (lt_min hκc hcR), by positivity, max (max Wo Wn) (max Wc WR), ?_⟩
  intro ε N hW hN1 hN5 hB0 hM2 hTopH St _ _ Nm Fr ng g₀ Cp _ grp F hF vel arg hT haff haffn
    haM r e κ₀
  have hWo : Wo ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hWn : Wn ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
  have hWc : Wc ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWR : WR ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  set Q := csampQ β ε N with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  set κ := min (min κo κn) (min κc cR) with hκ
  have hκo' : Q ^ (-κo) ≤ Q ^ (-κ) :=
    clowF_rpow_mono hQ1 (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
  have hκn' : Q ^ (-κn) ≤ Q ^ (-κ) :=
    clowF_rpow_mono hQ1 (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
  have hκc' : Q ^ (-κc) ≤ Q ^ (-κ) :=
    clowF_rpow_mono hQ1 (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
  have hκR : Q ^ (-cR) ≤ Q ^ (-κ) :=
    clowF_rpow_mono hQ1 (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _)))
  have hQκ : 0 ≤ Q ^ (-κ) := Real.rpow_nonneg hQ0.le _
  set η : ℝ := (Co + Cn + Cc) * Q ^ (-κ) with hη
  have hη0 : 0 ≤ η := by positivity
  have hCoη : Co * Q ^ (-κo) ≤ η := by
    rw [hη]; nlinarith [mul_le_mul_of_nonneg_left hκo' hCo, mul_nonneg hCn hQκ,
      mul_nonneg hCc hQκ]
  have hCnη : Cn * Q ^ (-κn) ≤ η := by
    rw [hη]; nlinarith [mul_le_mul_of_nonneg_left hκn' hCn, mul_nonneg hCo hQκ,
      mul_nonneg hCc hQκ]
  have hCcη : Cc * Q ^ (-κc) ≤ η := by
    rw [hη]; nlinarith [mul_le_mul_of_nonneg_left hκc' hCc, mul_nonneg hCo hQκ,
      mul_nonneg hCn hQκ]
  set M : ℕ := clowFm β (csampW β ε N) + 1 with hM
  set a : ℕ := Fintype.card (CXFnwSlot β g₀ ε N) with ha
  have hMa : ∀ σ : ℤ, |(σ : ℝ)| ≤ (a : ℝ) * M → |(σ : ℝ)| + (M : ℝ) + 1 ≤ 2 * (csampT β ε N : ℝ) :=
    fun σ hσ => by linarith
  have hT0 : 0 < csampT β ε N := by
    have h := (clowF_T_bounds hβ ε N).1
    have : (1 : ℝ) ≤ csampQ β ε N ^ (csampF2 β : ℝ) :=
      Real.one_le_rpow (clowF_Q_ge_one hβ _) (by positivity)
    exact_mod_cast (show (0 : ℝ) < csampT β ε N by linarith)
  -- localization and stability of all slots
  have hLoc : ∀ s : CXFnwSlot β g₀ ε N, ((cxfnwSlotLaw vel s).prod (cxfnwSlotLaw vel s)).real
      (fun x => if x ∈ cxfnwSlotLoc (M := M) c₀ c₀' vel s then 0 else 1) ≤ η := by
    rintro ⟨i, _ | r | r⟩
    · exact (hcent ε N hWc hN1 hN5 hB0 g₀ vel hT i).1.trans hCcη
    · exact (hpos ε N hWo hN1 hN5 g₀ vel hT i r).1.trans hCoη
    · exact (hneg ε N hWn hN1 hN5 g₀ vel hT i r).1.trans hCnη
  have hstab : ∀ (s : CXFnwSlot β g₀ ε N) κ, grp κ = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CXFnwSlot β g₀ ε N) : ℝ) * M →
      ∀ x ∈ cxfnwSlotLoc (M := M) c₀ c₀' vel s,
      (csampT β ε N : ℝ)⁻¹ * ((Finset.range (csampT β ε N)).filter fun n : ℕ =>
        ¬ cxfnwSame τ s (arg κ (1 + n + σ)) (arg κ (1 + n + σ + drawDifference x))).card
        ≤ η := by
    rintro ⟨i, _ | r | r⟩ κ' hκ' σ hσ x hx
    · have haffκ := haff κ'
      simp only at hκ'
      rw [hκ'] at haffκ
      have h := (hcent ε N hWc hN1 hN5 hB0 g₀ vel hT i).2.1 (arg κ') haffκ σ (hMa σ hσ) x hx
      refine le_trans (le_of_eq ?_) (h.trans hCcη)
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
    · have haffκ := haff κ'
      simp only at hκ'
      rw [hκ'] at haffκ
      have h := (hpos ε N hWo hN1 hN5 g₀ vel hT i r).2.1 (arg κ') haffκ σ (hMa σ hσ) x hx
      refine le_trans (le_of_eq ?_) (h.trans hCoη)
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
    · have haffκ := haffn κ'
      have hnn : ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) → 0 ≤ arg κ' t := fun t ht => by
        obtain ⟨m, hm⟩ := (haff κ' t ht).1
        rw [hm]; exact Nat.cast_nonneg _
      simp only at hκ'
      rw [hκ'] at haffκ
      have h := (hneg ε N hWn hN1 hN5 g₀ vel hT i r).2.1 (arg κ') haffκ hnn σ (hMa σ hσ) x hx
      refine le_trans (le_of_eq ?_) (h.trans hCnη)
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
  have hvdc := cxfnw_datum_vdc Fr g₀ ε N τ grp F hF arg hT0 (cxfnwSlotLaw vel)
    (cxfnwSlotLoc (M := M) c₀ c₀' vel) hη0 hLoc hstab
  simp only at hvdc
  refine hvdc.trans ?_
  -- the Haar replacement inside the expectation
  have htestc : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
      Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        distZ (cnegRowW β (csampM0 β ε N) (cxfnwTop β ε N) k (vel g₀)) :=
    fun k hk hkn => (hT.2.2.2.1 k hk hkn).1
  have haff₀ : ∀ κ', grp κ' = g₀ → CLocAffine (1 : Fld β) ε N (vel g₀) (arg κ') := fun κ' h => by
    have := haff κ'; rwa [h] at this
  have haffn₀ : ∀ κ', grp κ' = g₀ → CNegAffineV β ε N (vel g₀) (arg κ') := fun κ' h => by
    have := haffn κ'; rwa [h] at this
  set ρ : Fin r → List ℕ → ℂ := fun j w =>
    ((cmatFactor Fr (F (e j).1).ent (cmatLetters β w) : ℝ) : ℂ) with hρ
  have hρ1 : ∀ j w, ‖ρ j w‖ ≤ 1 := fun j w => by
    simp only [hρ]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact cmat_factor_abs_le Fr _ _
  have hV : cxfnwRet Fr g₀ ε N grp F arg = fun s => ∏ j, ρ j (cxfnwWord β ε N (arg (e j).1 s)) := by
    funext s
    unfold cxfnwRet cxfnwEntry
    rw [← Finset.prod_filter]
    rw [Finset.prod_subtype (Finset.univ.filter fun κ => grp κ = g₀)
      (p := fun κ => grp κ = g₀) (fun κ => by simp)]
    rw [← Equiv.prod_comp e]
  have hrep : ∀ v : Fin a → Fin M × Fin M,
      ‖intervalMean 1 (csampT β ε N)
          (complexCube (cxfnwRet Fr g₀ ε N grp F arg) (fun j => drawDifference (v j)))‖ ≤
        ‖∫ x, cmatProd Fr (fun j => (F (e j).1).ent) (cmatCan (csampW β ε N))
            (fun j => ctorProj (cnegPt β (cxfnwTop β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              cnegWv β (csampM0 β ε N) (cxfnwTop β ε N) (vel g₀))) x‖ +
          CR * (r * 2 ^ a + 1) * Q ^ (-cR) := by
    intro v
    have hδ : (∑ i, |((drawDifference (v i) : ℤ) : ℝ)|) + 1 ≤ 2 * (csampT β ε N : ℝ) := by
      have h1 : ∑ i, |((drawDifference (v i) : ℤ) : ℝ)| ≤ ∑ _i : Fin a, (M : ℝ) :=
        Finset.sum_le_sum fun i _ => clow_abs_drawDifference_le (v i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      linarith
    have h : ‖intervalMean 1 (csampT β ε N)
          (complexCube (cxfnwRet Fr g₀ ε N grp F arg) (fun j => drawDifference (v j))) -
        ∫ x, cmatProd Fr (fun j => (F (e j).1).ent) (cmatCan (csampW β ε N))
            (fun j => ctorProj (cnegPt β (cxfnwTop β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              cnegWv β (csampM0 β ε N) (cxfnwTop β ε N) (vel g₀))) x‖ ≤
          CR * (r * 2 ^ a + 1) * Q ^ (-cR) := by
      have h0 := hret ε N hWR hN1 hN5 hM2 hTopH (vel g₀) htestc ρ hρ1
        (fun j => arg (e j).1) (fun j => haffn₀ (e j).1 (e j).2)
        (fun j t ht => (haff₀ (e j).1 (e j).2 t ht).1) (arg κ₀ 0)
        (fun j => drawDifference (v j)) hδ
      rw [← hV] at h0
      exact h0
    have := norm_sub_norm_le (intervalMean 1 (csampT β ε N)
      (complexCube (cxfnwRet Fr g₀ ε N grp F arg) (fun j => drawDifference (v j))))
      (∫ x, cmatProd Fr (fun j => (F (e j).1).ent) (cmatCan (csampW β ε N))
            (fun j => ctorProj (cnegPt β (cxfnwTop β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              cnegWv β (csampM0 β ε N) (cxfnwTop β ε N) (vel g₀))) x)
    linarith
  have hE := FiniteLaw.real_mono (FiniteLaw.independent (fun j =>
      (cxfnwSlotLaw vel ((Fintype.equivFin (CXFnwSlot β g₀ ε N)).symm j)).prod
        (cxfnwSlotLaw vel ((Fintype.equivFin (CXFnwSlot β g₀ ε N)).symm j)))) hrep
  rw [clowF_real_add_const] at hE
  have hCp : (0 : ℝ) ≤ (a : ℝ) * 2 ^ a * Fintype.card Cp := by positivity
  have hr2 : (0 : ℝ) ≤ r * 2 ^ a := by positivity
  have hfin : 2 * ((a : ℝ) * 2 ^ a * Fintype.card Cp * (η + η)) +
      CR * (r * 2 ^ a + 1) * Q ^ (-cR) ≤
      (4 * (Co + Cn + Cc) + CR) * ((a : ℝ) * 2 ^ a * Fintype.card Cp + r * 2 ^ a + 1) *
        Q ^ (-κ) := by
    rw [hη]
    have h1 : CR * (r * 2 ^ a + 1) * Q ^ (-cR) ≤ CR * (r * 2 ^ a + 1) * Q ^ (-κ) :=
      mul_le_mul_of_nonneg_left hκR (by positivity)
    have hCs : 0 ≤ Co + Cn + Cc := by positivity
    nlinarith [mul_nonneg (mul_nonneg hCR hCp) hQκ, mul_nonneg (mul_nonneg hCs hr2) hQκ,
      mul_nonneg hCs hQκ]
  linarith

end GelfondSarnak.PisotNumeration
