import GelfondSarnak.PisotNumeration.CQLowOrd
import GelfondSarnak.PisotNumeration.CQLowRet
import GelfondSarnak.PisotNumeration.CLowFDatum

/-!
# Paired lower elimination: one datum

Paper, proof of Proposition `c:quadratic-local`, for one datum: differencing once per slot
with the slot laws of case (P) at `c = 1` (`cqlow_datum_vdc`), the paired slots being stable by
`CQuadData.cqlow_slot_ord` (word and mirror word) and `cqlow_slot_cent` (central word), and the
Haar replacement of the retained pair (`CQuadData.cqlow_ret_haar`):

`‖𝔼_t ∏_κ F_κ(v_κ(t))‖^{2^a} ≤ 𝔼_{δ} ‖∫ ∏_ω 𝒞^{|ω|} H(x + ω·y(δ)) dx‖ + C(a2^a|Cp| + r2^a + 1)Q^{-κ}
  + vdError`,

with `H = ∏_j e(θ_j Z₂(· + c_j))`, `Z₂ = cqnPair W ((−1)^K) (ccubeZs W)` (c:quadratic-cube).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Finset

namespace CQuadData

variable (q : CQuadData)

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:quadratic-local (proof): one datum of the paired lower elimination. -/
theorem cqlow_datum (hW : WeakFiniteness) (h : q.σ = -1) (mk : CLowMarker q.β) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW q.β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ q.β ε N ^ (-(csampF2 q.β : ℝ)) → csampB0 q.β ε N ≤ csampM0 q.β ε N →
      csampR q.β ε N ≤ csampM0 q.β ε N →
      ∀ {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
        (F : Cp → CQLocFactors), (∀ κ, (F κ).Unit) →
      ∀ (vel : Fin ng → Fin (dimP q.β - 1) → ℝ) (arg : Cp → ℤ → ℝ),
      CLocSlopeTests (1 : Fld q.β) g₀ ε N vel →
      (∀ κ, CLocAffine (1 : Fld q.β) ε N (vel (grp κ)) (arg κ)) →
      (Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) * ((clowFm q.β (csampW q.β ε N) + 1 : ℕ) : ℝ) +
          ((clowFm q.β (csampW q.β ε N) + 1 : ℕ) : ℝ) + 1 ≤ 2 * (csampT q.β ε N : ℝ) →
      ∀ (r : ℕ) (e : Fin r ≃ {κ // grp κ = g₀}) (κ₀ : Cp),
      ‖cupMean (csampT q.β ε N)
          (fun t => ∏ κ, cqlocLowerValue q.β g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^
          (2 ^ Fintype.card (CLowSlot q.β g₀ ε N)) ≤
        (FiniteLaw.independent (fun j =>
          (clowFSlotLaw (1 : Fld q.β) vel ((Fintype.equivFin (CLowSlot q.β g₀ ε N)).symm j)).prod
            (clowFSlotLaw (1 : Fld q.β) vel
              ((Fintype.equivFin (CLowSlot q.β g₀ ε N)).symm j)))).real
          (fun v => ‖∫ x, ccubeProd (cqnPair q (csampW q.β ε N) ((-1) ^ csampK q.β ε N)
              (ccubeZs (csampW q.β ε N))) (fun j => (F (e j).1).θ)
            (fun j => ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N)
              (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv q.β 1 (csampM0 q.β ε N) (csampR q.β ε N) (vel g₀))) x‖) +
        C * ((Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CLowSlot q.β g₀ ε N) *
          Fintype.card Cp + r * 2 ^ Fintype.card (CLowSlot q.β g₀ ε N) + 1) *
          csampQ q.β ε N ^ (-κ) +
        vdError (Fintype.card (CLowSlot q.β g₀ ε N)) (clowFm q.β (csampW q.β ε N) + 1)
          (csampT q.β ε N) := by
  have hP := q.isPisot
  have hd : 2 ≤ dimP q.β := by rw [q.dimP_eq_two]
  have hβ : 1 < q.β := hP.2.1
  obtain ⟨c₀, hc₀, κo, Co, hκo, hCo, Wo, hord⟩ := q.cqlow_slot_ord h mk
  obtain ⟨κc, Cc, hκc, hCc, Wc, hcent⟩ := cqlow_slot_cent hP hd mk
  obtain ⟨cR, CR, hcR, hCR, WR, hret⟩ := q.cqlow_ret_haar hW h
  refine ⟨min (min κo κc) cR, 4 * (Co + Cc) + CR, lt_min (lt_min hκo hκc) hcR,
    by positivity, max Wo (max Wc WR), ?_⟩
  intro ε N hW hN1 hN5 hB0 hRM ng g₀ Cp _ grp F hF vel arg hT haff haM r e κ₀
  have hWo : Wo ≤ csampW q.β ε N := le_trans (le_max_left _ _) hW
  have hWc : Wc ≤ csampW q.β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWR : WR ≤ csampW q.β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  obtain ⟨Q, hQ⟩ : ∃ Q, csampQ q.β ε N = Q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  set κ := min (min κo κc) cR with hκ
  have hκo' : Q ^ (-κo) ≤ Q ^ (-κ) :=
    clowF_rpow_mono hQ1 (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
  have hκc' : Q ^ (-κc) ≤ Q ^ (-κ) :=
    clowF_rpow_mono hQ1 (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
  have hκR : Q ^ (-cR) ≤ Q ^ (-κ) := clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
  have hQκ : 0 ≤ Q ^ (-κ) := Real.rpow_nonneg hQ0.le _
  set η : ℝ := (Co + Cc) * Q ^ (-κ) with hη
  have hη0 : 0 ≤ η := by positivity
  have hCoη : Co * Q ^ (-κo) ≤ η := by
    rw [hη]; nlinarith [mul_le_mul_of_nonneg_left hκo' hCo, mul_nonneg hCc hQκ]
  have hCcη : Cc * Q ^ (-κc) ≤ η := by
    rw [hη]; nlinarith [mul_le_mul_of_nonneg_left hκc' hCc, mul_nonneg hCo hQκ]
  set M : ℕ := clowFm q.β (csampW q.β ε N) + 1 with hM
  set a : ℕ := Fintype.card (CLowSlot q.β g₀ ε N) with ha
  have hMa : ∀ σ : ℤ, |(σ : ℝ)| ≤ (a : ℝ) * M →
      |(σ : ℝ)| + (M : ℝ) + 1 ≤ 2 * (csampT q.β ε N : ℝ) :=
    fun σ hσ => by linarith
  have hT0 : 0 < csampT q.β ε N := by
    have h' := (clowF_T_bounds hβ ε N).1
    have : (1 : ℝ) ≤ csampQ q.β ε N ^ (csampF2 q.β : ℝ) :=
      Real.one_le_rpow (clowF_Q_ge_one hβ _) (by positivity)
    exact_mod_cast (show (0 : ℝ) < csampT q.β ε N by linarith)
  -- localization and stability of all slots
  have hLoc : ∀ s : CLowSlot q.β g₀ ε N,
      ((clowFSlotLaw (1 : Fld q.β) vel s).prod (clowFSlotLaw (1 : Fld q.β) vel s)).real
      (fun x => if x ∈ clowFSlotLoc (M := M) (1 : Fld q.β) c₀ vel s then 0 else 1) ≤ η := by
    rintro ⟨i, _ | r⟩
    · have h' := (hcent ε N hWc hN1 hN5 hB0 g₀ vel hT i).1
      exact h'.trans (by rw [hQ]; exact hCcη)
    · have h' := (hord ε N hWo hN1 hN5 g₀ vel hT i r).1
      rw [hQ] at h'
      exact h'.trans hCoη
  have hstab : ∀ (s : CLowSlot q.β g₀ ε N) κ', grp κ' = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CLowSlot q.β g₀ ε N) : ℝ) * M →
      ∀ x ∈ clowFSlotLoc (M := M) (1 : Fld q.β) c₀ vel s,
      (csampT q.β ε N : ℝ)⁻¹ * ((Finset.range (csampT q.β ε N)).filter fun n : ℕ =>
        ¬ cqlowSame s (arg κ' (1 + n + σ)) (arg κ' (1 + n + σ + drawDifference x))).card
        ≤ η := by
    rintro ⟨i, _ | r⟩ κ' hκ' σ hσ x hx
    · have haffκ := haff κ'
      simp only at hκ'
      rw [hκ'] at haffκ
      have h' := (hcent ε N hWc hN1 hN5 hB0 g₀ vel hT i).2 (arg κ') haffκ σ (hMa σ hσ) x hx
      refine le_trans (le_of_eq ?_) (h'.trans (by rw [hQ]; exact hCcη))
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
    · have haffκ := haff κ'
      simp only at hκ'
      rw [hκ'] at haffκ
      have h' := (hord ε N hWo hN1 hN5 g₀ vel hT i r).2 (arg κ') haffκ σ (hMa σ hσ) x hx
      refine le_trans (le_of_eq ?_) (h'.trans (by rw [hQ]; exact hCoη))
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
  have hvdc := cqlow_datum_vdc g₀ ε N grp F hF arg hT0 (clowFSlotLaw (1 : Fld q.β) vel)
    (clowFSlotLoc (M := M) (1 : Fld q.β) c₀ vel) hη0 hLoc hstab
  simp only at hvdc
  refine hvdc.trans ?_
  -- the Haar replacement inside the expectation
  have htestc : ∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP q.β) →
      Q ^ (-(10 * (dimP q.β : ℝ) * csampF1 q.β)) ≤
        distZ (csampRowW q.β 1 (csampM0 q.β ε N) (csampR q.β ε N) k (vel g₀)) := by
    intro k hk hkn
    rw [← hQ] at hkn ⊢
    exact (hT.2.2.1 k hk hkn).1
  have haff₀ : ∀ κ', grp κ' = g₀ → CLocAffine (1 : Fld q.β) ε N (vel g₀) (arg κ') :=
    fun κ' h' => by have := haff κ'; rwa [h'] at this
  have hrep : ∀ v : Fin a → Fin M × Fin M,
      ‖intervalMean 1 (csampT q.β ε N)
          (complexCube (cqlowR q.β g₀ ε N grp F arg) (fun j => drawDifference (v j)))‖ ≤
        ‖∫ x, ccubeProd (cqnPair q (csampW q.β ε N) ((-1) ^ csampK q.β ε N)
              (ccubeZs (csampW q.β ε N))) (fun j => (F (e j).1).θ)
            (fun j => ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N)
              (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv q.β 1 (csampM0 q.β ε N) (csampR q.β ε N) (vel g₀))) x‖ +
          CR * (r * 2 ^ a + 1) * Q ^ (-cR) := by
    intro v
    have hδ : (∑ i, |((drawDifference (v i) : ℤ) : ℝ)|) + 1 ≤ 2 * (csampT q.β ε N : ℝ) := by
      have h1 : ∑ i, |((drawDifference (v i) : ℤ) : ℝ)| ≤ ∑ _i : Fin a, (M : ℝ) :=
        Finset.sum_le_sum fun i _ => clow_abs_drawDifference_le (v i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      linarith
    have h' := hret ε N hWR hN1 hN5 hRM (vel g₀) (by rw [hQ]; exact htestc) g₀ grp F arg haff₀
      r e κ₀ (fun j => drawDifference (v j)) hδ
    rw [hQ] at h'
    have := norm_sub_norm_le (intervalMean 1 (csampT q.β ε N)
      (complexCube (cqlowR q.β g₀ ε N grp F arg) (fun j => drawDifference (v j))))
      (∫ x, ccubeProd (cqnPair q (csampW q.β ε N) ((-1) ^ csampK q.β ε N)
              (ccubeZs (csampW q.β ε N))) (fun j => (F (e j).1).θ)
            (fun j => ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N)
              (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv q.β 1 (csampM0 q.β ε N) (csampR q.β ε N) (vel g₀))) x)
    linarith
  have hE := FiniteLaw.real_mono (FiniteLaw.independent (fun j =>
      (clowFSlotLaw (1 : Fld q.β) vel ((Fintype.equivFin (CLowSlot q.β g₀ ε N)).symm j)).prod
        (clowFSlotLaw (1 : Fld q.β) vel ((Fintype.equivFin (CLowSlot q.β g₀ ε N)).symm j))))
    hrep
  rw [clowF_real_add_const] at hE
  rw [hQ]
  have hCp : (0 : ℝ) ≤ (a : ℝ) * 2 ^ a * Fintype.card Cp := by positivity
  have hr2 : (0 : ℝ) ≤ r * 2 ^ a := by positivity
  have hfin : 2 * ((a : ℝ) * 2 ^ a * Fintype.card Cp * (η + η)) +
      CR * (r * 2 ^ a + 1) * Q ^ (-cR) ≤
      (4 * (Co + Cc) + CR) * ((a : ℝ) * 2 ^ a * Fintype.card Cp + r * 2 ^ a + 1) *
        Q ^ (-κ) := by
    rw [hη]
    have h1 : CR * (r * 2 ^ a + 1) * Q ^ (-cR) ≤ CR * (r * 2 ^ a + 1) * Q ^ (-κ) :=
      mul_le_mul_of_nonneg_left hκR (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hCR hCp) hQκ, mul_nonneg (mul_nonneg (add_nonneg hCo hCc)
      hr2) hQκ, mul_nonneg (add_nonneg hCo hCc) hQκ]
  linarith

end CQuadData

end GelfondSarnak.PisotNumeration
