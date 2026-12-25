import GelfondSarnak.PisotNumeration.CNegSlot
import GelfondSarnak.PisotNumeration.CLowFDatum

/-!
# Case (B): one datum of the lower elimination

Paper, c:pisot-lower-elimination (proof), case (B), for one datum: differencing once per slot
(positive and negative discarded windows, central block) with the slot laws of `CNegSlot`
(`cneg_datum_vdc`), cancellation of all slot factors outside the localization events, and the
Haar replacement of the retained cube (`clowF_ret_haar` with `c = 1`):

`‖𝔼_t ∏_κ F_κ(v_κ(t))‖^{2^a} ≤ 𝔼_{δ} ‖∫ ∏_ω 𝒞^{|ω|} F(x + ω·y(δ)) dx‖ + C(a2^a|Cp| + r2^a + 1)Q^{-κ}
  + vdError`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof), case (B): one datum. -/
theorem cnegF_datum (hW : WeakFiniteness) (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (mk : CLowMarker β) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) → csampB0 β ε N ≤ csampM0 β ε N →
      csampR β ε N ≤ csampM0 β ε N →
      ∀ {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
        (F : Cp → CNegFactors), (∀ κ, (F κ).Unit) →
      ∀ (vel : Fin ng → Fin (dimP β - 1) → ℝ) (arg : Cp → ℤ → ℝ),
      CLocSlopeTests (1 : Fld β) g₀ ε N vel → CNegSlopeTestsV β g₀ ε N vel →
      (∀ κ, CLocAffine (1 : Fld β) ε N (vel (grp κ)) (arg κ)) →
      (∀ κ, CNegAffineV β ε N (vel (grp κ)) (arg κ)) →
      (Fintype.card (CNegSlot β g₀ ε N) : ℝ) * ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) +
          ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤ 2 * (csampT β ε N : ℝ) →
      ∀ (r : ℕ) (e : Fin r ≃ {κ // grp κ = g₀}) (κ₀ : Cp),
      ‖cupMean (csampT β ε N)
          (fun t => ∏ κ, cnegLowerValue β g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^
          (2 ^ Fintype.card (CNegSlot β g₀ ε N)) ≤
        (FiniteLaw.independent (fun j =>
          (cnegSlotLaw vel ((Fintype.equivFin (CNegSlot β g₀ ε N)).symm j)).prod
            (cnegSlotLaw vel ((Fintype.equivFin (CNegSlot β g₀ ε N)).symm j)))).real
          (fun v => ‖∫ x, ccubeProd (ccubeZs (csampW β ε N)) (fun j => (F (e j).1).θ)
            (fun j => ctorProj (csampPt β ((1 : Fld β) : ℝ) (csampR β ε N)
              (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv β (1 : Fld β) (csampM0 β ε N) (csampR β ε N) (vel g₀))) x‖) +
        C * ((Fintype.card (CNegSlot β g₀ ε N) : ℝ) * 2 ^ Fintype.card (CNegSlot β g₀ ε N) *
          Fintype.card Cp + r * 2 ^ Fintype.card (CNegSlot β g₀ ε N) + 1) *
          csampQ β ε N ^ (-κ) +
        vdError (Fintype.card (CNegSlot β g₀ ε N)) (clowFm β (csampW β ε N) + 1)
          (csampT β ε N) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨c₀, hc₀, κo', Co', hκo', hCo', Wo, hord⟩ := cnegF_slot_pos hP hd mk
  obtain ⟨c₀', hc₀', κn, Cn, hκn, hCn, Wn, hneg⟩ := cnegF_slot_neg hP hd mk
  obtain ⟨κc, Cc, hκc, hCc, Wc, hcent⟩ := cnegF_slot_cent hP hd mk
  obtain ⟨cR, CR, hcR, hCR, WR, hret⟩ := clowF_ret_haar hW hP hd (1 : Fld β) (by simp)
  set κo := min κo' κn with hκodef
  set Co := Co' + Cn with hCodef
  have hκo : 0 < κo := lt_min hκo' hκn
  have hCo : 0 ≤ Co := add_nonneg hCo' hCn
  refine ⟨min (min κo κc) cR, 4 * (Co + Cc) + CR, lt_min (lt_min hκo hκc) hcR,
    by positivity, max (max Wo Wn) (max Wc WR), ?_⟩
  intro ε N hW hN1 hN5 hB0 hRM ng g₀ Cp _ grp F hF vel arg hT hTn haff haffn haM r e κ₀
  have hWo : Wo ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hWn : Wn ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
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
  set a : ℕ := Fintype.card (CNegSlot β g₀ ε N) with ha
  have hMa : ∀ σ : ℤ, |(σ : ℝ)| ≤ (a : ℝ) * M → |(σ : ℝ)| + (M : ℝ) + 1 ≤ 2 * (csampT β ε N : ℝ) :=
    fun σ hσ => by linarith
  have hT0 : 0 < csampT β ε N := by
    have h := (clowF_T_bounds hβ ε N).1
    have : (1 : ℝ) ≤ csampQ β ε N ^ (csampF2 β : ℝ) :=
      Real.one_le_rpow (clowF_Q_ge_one hβ _) (by positivity)
    exact_mod_cast (show (0 : ℝ) < csampT β ε N by linarith)
  -- localization and stability of all slots
  have hCo'η : Co' * Q ^ (-κo') ≤ η := by
    have : Co' * Q ^ (-κo') ≤ Co * Q ^ (-κo) := by
      have h1 : Q ^ (-κo') ≤ Q ^ (-κo) := clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
      have h2 : 0 ≤ Q ^ (-κo) := Real.rpow_nonneg hQ0.le _
      nlinarith [mul_le_mul_of_nonneg_left h1 hCo']
    exact this.trans hCoη
  have hCnη : Cn * Q ^ (-κn) ≤ η := by
    have : Cn * Q ^ (-κn) ≤ Co * Q ^ (-κo) := by
      have h1 : Q ^ (-κn) ≤ Q ^ (-κo) := clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
      have h2 : 0 ≤ Q ^ (-κo) := Real.rpow_nonneg hQ0.le _
      nlinarith [mul_le_mul_of_nonneg_left h1 hCn]
    exact this.trans hCoη
  have hLoc : ∀ s : CNegSlot β g₀ ε N, ((cnegSlotLaw vel s).prod (cnegSlotLaw vel s)).real
      (fun x => if x ∈ cnegSlotLoc (M := M) c₀ c₀' vel s then 0 else 1) ≤ η := by
    rintro ⟨i, _ | r | r⟩
    · have h := (hcent ε N hWc hN1 hN5 hB0 g₀ vel hT i).1
      exact h.trans (by rw [hQ]; exact hCcη)
    · have h := (hord ε N hWo hN1 hN5 g₀ vel hT i r).1
      rw [hQ] at h
      exact h.trans hCo'η
    · have h := (hneg ε N hWn hN1 hN5 g₀ vel hT hTn i r).1
      rw [hQ] at h
      exact h.trans hCnη
  have hstab : ∀ (s : CNegSlot β g₀ ε N) κ, grp κ = s.1 → ∀ σ : ℤ,
      |(σ : ℝ)| ≤ (Fintype.card (CNegSlot β g₀ ε N) : ℝ) * M →
      ∀ x ∈ cnegSlotLoc (M := M) c₀ c₀' vel s,
      (csampT β ε N : ℝ)⁻¹ * ((Finset.range (csampT β ε N)).filter fun n : ℕ =>
        ¬ cnegSame s (arg κ (1 + n + σ)) (arg κ (1 + n + σ + drawDifference x))).card
        ≤ η := by
    rintro ⟨i, _ | r | r⟩ κ' hκ' σ hσ x hx
    · have haffκ := haff κ'
      simp only at hκ'
      rw [hκ'] at haffκ
      have h := (hcent ε N hWc hN1 hN5 hB0 g₀ vel hT i).2.1 (arg κ') haffκ σ (hMa σ hσ)
        x hx
      refine le_trans (le_of_eq ?_) (h.trans (by rw [hQ]; exact hCcη))
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
    · have haffκ := haff κ'
      simp only at hκ'
      rw [hκ'] at haffκ
      have h := (hord ε N hWo hN1 hN5 g₀ vel hT i r).2.1 (arg κ') haffκ σ (hMa σ hσ) x hx
      refine le_trans (le_of_eq ?_) (h.trans (by rw [hQ]; exact hCo'η))
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
    · have haffκ := haffn κ'
      have hnn : ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) → 0 ≤ arg κ' t := fun t ht => by
        obtain ⟨m, hm⟩ := (haff κ' t ht).1
        rw [hm]; exact Nat.cast_nonneg _
      simp only at hκ'
      rw [hκ'] at haffκ
      have h := (hneg ε N hWn hN1 hN5 g₀ vel hT hTn i r).2.1 (arg κ') haffκ hnn σ (hMa σ hσ)
        x hx
      refine le_trans (le_of_eq ?_) (h.trans (by rw [hQ]; exact hCnη))
      congr 3
      exact Finset.filter_congr fun n _ => Iff.rfl
  have hvdc := cneg_datum_vdc g₀ ε N grp F hF arg hT0 (cnegSlotLaw vel)
    (cnegSlotLoc (M := M) c₀ c₀' vel) hη0 hLoc hstab
  simp only at hvdc
  refine hvdc.trans ?_
  -- the Haar replacement inside the expectation
  have htestc : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
      Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        distZ (csampRowW β (1 : Fld β) (csampM0 β ε N) (csampR β ε N) k (vel g₀)) := by
    intro k hk hkn
    rw [← hQ] at hkn ⊢
    exact (hT.2.2.1 k hk hkn).1
  have haff₀ : ∀ κ', grp κ' = g₀ → CLocAffine (1 : Fld β) ε N (vel g₀) (arg κ') := fun κ' h => by
    have := haff κ'; rwa [h] at this
  have hrep : ∀ v : Fin a → Fin M × Fin M,
      ‖intervalMean 1 (csampT β ε N)
          (complexCube (cnegR β g₀ ε N grp F arg) (fun j => drawDifference (v j)))‖ ≤
        ‖∫ x, ccubeProd (ccubeZs (csampW β ε N)) (fun j => (F (e j).1).θ)
            (fun j => ctorProj (csampPt β ((1 : Fld β) : ℝ) (csampR β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv β (1 : Fld β) (csampM0 β ε N) (csampR β ε N) (vel g₀))) x‖ +
          CR * (r * 2 ^ a + 1) * Q ^ (-cR) := by
    intro v
    have hδ : (∑ i, |((drawDifference (v i) : ℤ) : ℝ)|) + 1 ≤ 2 * (csampT β ε N : ℝ) := by
      have h1 : ∑ i, |((drawDifference (v i) : ℤ) : ℝ)| ≤ ∑ _i : Fin a, (M : ℝ) :=
        Finset.sum_le_sum fun i _ => clow_abs_drawDifference_le (v i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      linarith
    have h := hret ε N hWR hN1 hN5 hRM (vel g₀) (by rw [hQ]; exact htestc) g₀ grp (cnegRetF F)
      arg haff₀ r e κ₀ (fun j => drawDifference (v j)) hδ
    rw [hQ] at h
    have h' : ‖intervalMean 1 (csampT β ε N)
        (complexCube (cnegR β g₀ ε N grp F arg) (fun j => drawDifference (v j))) -
        ∫ x, ccubeProd (ccubeZs (csampW β ε N)) (fun j => (F (e j).1).θ)
          (fun j => ctorProj (csampPt β ((1 : Fld β) : ℝ) (csampR β ε N)
            (arg (e j).1 0 - arg κ₀ 0)))
          (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
            csampWv β (1 : Fld β) (csampM0 β ε N) (csampR β ε N) (vel g₀))) x‖ ≤
        CR * (r * 2 ^ a + 1) * Q ^ (-cR) := h
    have := norm_sub_norm_le (intervalMean 1 (csampT β ε N)
      (complexCube (cnegR β g₀ ε N grp F arg) (fun j => drawDifference (v j))))
      (∫ x, ccubeProd (ccubeZs (csampW β ε N)) (fun j => (F (e j).1).θ)
            (fun j => ctorProj (csampPt β ((1 : Fld β) : ℝ) (csampR β ε N) (arg (e j).1 0 - arg κ₀ 0)))
            (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
              csampWv β (1 : Fld β) (csampM0 β ε N) (csampR β ε N) (vel g₀))) x)
    linarith
  have hE := FiniteLaw.real_mono (FiniteLaw.independent (fun j =>
      (cnegSlotLaw vel ((Fintype.equivFin (CNegSlot β g₀ ε N)).symm j)).prod
        (cnegSlotLaw vel ((Fintype.equivFin (CNegSlot β g₀ ε N)).symm j)))) hrep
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
