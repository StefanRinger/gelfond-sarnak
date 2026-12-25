import GelfondSarnak.PisotNumeration.CNegCentStab
import GelfondSarnak.PisotNumeration.CNegOrdStab
import GelfondSarnak.PisotNumeration.CLowFSlot

/-!
# Case (B): the direction laws of all slots

Paper, c:pisot-lower-elimination (proof), case (B): every vdC slot gets its law:

* a positive discarded window `r` of group `i`: the ladder law `clowFOrdLaw` at
  `α = w_{rW+u_0} v_i` (`c = 1`), localized in the ladder box;
* a negative discarded window `r` of group `i`: the ladder law at `α = w_{−(rW−u_0)} v_i`,
  localized in the ladder box;
* the central block of group `i`: the Fejér law `clowFCentLaw` at `n_c v_i`, localized at
  scale `Q^{-B_1}`.

`cnegF_slot_pos`, `cnegF_slot_neg`, `cnegF_slot_cent`: localization, stability along the affine
arguments and the target means at the retained level `R_*`, each with a power saving, uniformly
in the datum; `cnegF_slot_target`: the target means of all slot laws.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The direction law of a slot, case (B). -/
def cnegSlotLaw {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} (vel : Fin ng → Fin (dimP β - 1) → ℝ) :
    CNegSlot β g₀ ε N → FiniteLaw (Fin (clowFm β (csampW β ε N) + 1))
  | ⟨i, some (Sum.inl r)⟩ => clowFOrdLaw β (csampW β ε N)
      (csampWv β (1 : Fld β) (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N) (vel i))
  | ⟨i, some (Sum.inr r)⟩ => clowFOrdLaw β (csampW β ε N)
      (cnegWv β (csampM0 β ε N) (r.1 * csampW β ε N - csampU0 β ε N) (vel i))
  | ⟨i, none⟩ => clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)

/-- The localization event of a slot, case (B) (ladder box sizes `c₀` for the positive and
`c₀'` for the negative windows). -/
def cnegSlotLoc (c₀ c₀' : ℝ) {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ}
    (vel : Fin ng → Fin (dimP β - 1) → ℝ) {M : ℕ} :
    CNegSlot β g₀ ε N → Set (Fin M × Fin M)
  | ⟨i, some (Sum.inl r)⟩ => clowFOrdLoc c₀ (csampW β ε N)
      (csampWv β (1 : Fld β) (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N) (vel i))
  | ⟨i, some (Sum.inr r)⟩ => clowFOrdLoc c₀' (csampW β ε N)
      (cnegWv β (csampM0 β ε N) (r.1 * csampW β ε N - csampU0 β ε N) (vel i))
  | ⟨i, none⟩ => clowFCentLoc (csampQ β ε N ^ (-(csampB1 β : ℝ))) (clowFnc β ε N • vel i)

theorem cneg_one_div (x : ℝ) : x / ((1 : Fld β) : ℝ) = x := by
  simp

theorem cneg_mem_negSet {ε N : ℝ} (hA : 1 ≤ csampA1 β) (r : cnegNegSet β ε N) :
    1 ≤ r.1 ∧ r.1 < cnegHm β ε N := by
  have h := r.2
  unfold cnegNegSet at h
  rw [Finset.mem_Ico] at h
  exact ⟨hA.trans h.1, h.2⟩

theorem cneg_A1_pos (hP : IsPisot β) (hd : 2 ≤ dimP β) : 1 ≤ csampA1 β := by
  obtain ⟨hA, -⟩ := clowF_exps hP hd
  have hd0 : (0 : ℝ) ≤ dimP β := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 10 ^ 5 * ((dimP β : ℝ) + 1) ^ 2 := by nlinarith
  have : (1 : ℝ) ≤ csampA1 β := le_trans h1 hA
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof), case (B): the positive discarded windows
(the case-(P) ordinary slots with `c = 1`). -/
theorem cnegF_slot_pos (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP β - 1) → ℝ),
      CLocSlopeTests (1 : Fld β) g₀ ε N vel → ∀ (i : Fin ng) (r : clocDiscSet β g₀ ε N i),
      ((clowFOrdLaw β (csampW β ε N) (csampWv β (1 : Fld β) (csampM0 β ε N)
          (r.1 * csampW β ε N + csampU0 β ε N) (vel i))).prod
        (clowFOrdLaw β (csampW β ε N) (csampWv β (1 : Fld β) (csampM0 β ε N)
          (r.1 * csampW β ε N + csampU0 β ε N) (vel i)))).real
          (fun x => if x ∈ clowFOrdLoc c₀ (csampW β ε N) (csampWv β (1 : Fld β) (csampM0 β ε N)
            (r.1 * csampW β ε N + csampU0 β ε N) (vel i)) then 0 else 1) ≤
        C * csampQ β ε N ^ (-κ) ∧
      (∀ arg : ℤ → ℝ, CLocAffine (1 : Fld β) ε N (vel i) arg →
        ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤
          2 * (csampT β ε N : ℝ) →
        ∀ x : Fin (clowFm β (csampW β ε N) + 1) × Fin (clowFm β (csampW β ε N) + 1),
          x ∈ clowFOrdLoc c₀ (csampW β ε N)
            (csampWv β (1 : Fld β) (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N)
              (vel i)) →
          (csampT β ε N : ℝ)⁻¹ * ((range (csampT β ε N)).filter fun n : ℕ =>
            clocWord β (arg (1 + n + σ)) (r.1 * csampW β ε N) (csampW β ε N) ≠
            clocWord β (arg (1 + n + σ + drawDifference x)) (r.1 * csampW β ε N)
              (csampW β ε N)).card ≤ C * csampQ β ε N ^ (-κ)) ∧
      (∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFOrdLaw β (csampW β ε N) (csampWv β (1 : Fld β) (csampM0 β ε N)
          (r.1 * csampW β ε N + csampU0 β ε N) (vel i))).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            csampRowW β (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ)) := by
  obtain ⟨c₀, hc₀, κ, C, hκ, hC, W₀, h⟩ := clowF_slot_ord hP hd mk (1 : Fld β) (by simp)
  refine ⟨c₀, hc₀, κ, C, hκ, hC, W₀, fun ε N hW hN1 hN5 ng g₀ vel hT i r => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ε N hW hN1 hN5 g₀ vel hT i r
  refine ⟨h1, fun arg haff σ hσ x hx => ?_, h3⟩
  have := h2 arg haff σ hσ x hx
  simpa only [cneg_one_div] using this

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof), case (B): the negative discarded windows. -/
theorem cnegF_slot_neg (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP β - 1) → ℝ),
      CLocSlopeTests (1 : Fld β) g₀ ε N vel → CNegSlopeTestsV β g₀ ε N vel →
      ∀ (i : Fin ng) (r : cnegNegSet β ε N),
      ((clowFOrdLaw β (csampW β ε N) (cnegWv β (csampM0 β ε N)
          (r.1 * csampW β ε N - csampU0 β ε N) (vel i))).prod
        (clowFOrdLaw β (csampW β ε N) (cnegWv β (csampM0 β ε N)
          (r.1 * csampW β ε N - csampU0 β ε N) (vel i)))).real
          (fun x => if x ∈ clowFOrdLoc c₀ (csampW β ε N) (cnegWv β (csampM0 β ε N)
            (r.1 * csampW β ε N - csampU0 β ε N) (vel i)) then 0 else 1) ≤
        C * csampQ β ε N ^ (-κ) ∧
      (∀ arg : ℤ → ℝ, CNegAffineV β ε N (vel i) arg →
        (∀ t : ℤ, |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) → 0 ≤ arg t) →
        ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤
          2 * (csampT β ε N : ℝ) →
        ∀ x : Fin (clowFm β (csampW β ε N) + 1) × Fin (clowFm β (csampW β ε N) + 1),
          x ∈ clowFOrdLoc c₀ (csampW β ε N)
            (cnegWv β (csampM0 β ε N) (r.1 * csampW β ε N - csampU0 β ε N) (vel i)) →
          (csampT β ε N : ℝ)⁻¹ * ((range (csampT β ε N)).filter fun n : ℕ =>
            cnegNegWord β (arg (1 + n + σ)) r.1 (csampW β ε N) ≠
            cnegNegWord β (arg (1 + n + σ + drawDifference x)) r.1 (csampW β ε N)).card ≤
            C * csampQ β ε N ^ (-κ)) ∧
      (∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFOrdLaw β (csampW β ε N) (cnegWv β (csampM0 β ε N)
          (r.1 * csampW β ε N - csampU0 β ε N) (vel i))).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            csampRowW β (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ)) := by
  have hβ : 1 < β := hP.2.1
  have hA1 := cneg_A1_pos hP hd
  obtain ⟨c₀, hc₀, κs, Cs, hκs, Ws, hstab⟩ := cnegF_ord_stab hP hd mk
  obtain ⟨Wl, hloc⟩ := clowF_ord_loc hP hd hc₀
  obtain ⟨Wt, htgt⟩ := clowF_ord_target hP hd
  set Cl : ℝ := 8 * (1 / (2 * c₀)) ^ (2 * clowFro β) with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  refine ⟨c₀, hc₀, min κs 2, max Cs 0 + Cl, lt_min hκs two_pos, by positivity,
    max Ws (max Wl Wt), ?_⟩
  intro ε N hW hN1 hN5 ng g₀ vel hT hTn i r
  have hWs : Ws ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWl : Wl ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWt : Wt ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQκ : 0 ≤ csampQ β ε N ^ (-min κs 2) := Real.rpow_nonneg (by linarith) _
  obtain ⟨hr1, hrH⟩ := cneg_mem_negSet hA1 r
  have htestb : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        dZ (dotR k (cnegWv β (csampM0 β ε N) (r.1 * csampW β ε N - csampU0 β ε N)
          (vel i))) := by
    intro k hk hkn
    rw [cneg_dotR_cnegWv]
    exact hTn.1 i r.1 r.2 k hk hkn
  refine ⟨?_, ?_, ?_⟩
  · have h := hloc (csampW β ε N) hWl _ htestb
    refine h.trans ?_
    have h2 : csampQ β ε N ^ (-2 : ℝ) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
    have : ((β : ℝ) ^ csampW β ε N) = csampQ β ε N := rfl
    rw [this]
    nlinarith [le_max_right Cs 0]
  · intro arg haff hnn σ hσ x hx
    have h := hstab ε N hWs hN1 hN5 (vel i) arg haff hnn r.1 hr1 hrH htestb σ hσ x hx
    refine h.trans ?_
    have h2 : csampQ β ε N ^ (-κs) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
    have h3 : 0 ≤ csampQ β ε N ^ (-κs) := Real.rpow_nonneg (by linarith) _
    nlinarith [le_max_left Cs 0, le_max_right Cs 0]
  · intro ℓ hℓ hℓn
    refine htgt ε N hWt _ htestb _ ?_ ?_
    · exact (hT.2.2.1 ℓ hℓ (hℓn.trans (clowF_eta_le hP hd ε N))).2
    · intro k hk
      rw [cneg_dotR_cnegWv]
      exact hTn.2 i r.1 r.2 k hk ℓ hℓ hℓn

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof), case (B): the central slots (central block
`[−A_1 W, A_1 W)`). -/
theorem cnegF_slot_cent (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) :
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
            cnegCentWord β ε N (arg (1 + n + σ)) ≠
              cnegCentWord β ε N (arg (1 + n + σ + drawDifference x))).card ≤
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
  refine ⟨min κs 2, max Cs 0 + 8, lt_min hκs two_pos, by positivity, max Ws (max Wl Wt), ?_⟩
  intro ε N hW hN1 hN5 hB0 ng g₀ vel hT i
  have hWs : Ws ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWl : Wl ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWt : Wt ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQκ : 0 ≤ csampQ β ε N ^ (-min κs 2) := Real.rpow_nonneg (by linarith) _
  have htesta : ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        dZ (dotR k (clowFnc β ε N • vel i)) := by
    intro k hk hkn
    unfold clowFnc
    rw [clow_dotR_smul_cupRow]
    exact hT.1 i k hk hkn
  refine ⟨?_, ?_, ?_⟩
  · have h := hloc (csampW β ε N) hWl _ htesta
    refine h.trans ?_
    have h2 : csampQ β ε N ^ (-2 : ℝ) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
    have : ((β : ℝ) ^ csampW β ε N) = csampQ β ε N := rfl
    rw [this]
    nlinarith [le_max_right Cs 0]
  · intro arg haff σ hσ x hx
    have h := hstab ε N hWs hN1 hN5 hB0 (vel i) arg haff htesta σ hσ x hx
    refine h.trans ?_
    have h2 : csampQ β ε N ^ (-κs) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
    have h3 : 0 ≤ csampQ β ε N ^ (-κs) := Real.rpow_nonneg (by linarith) _
    nlinarith [le_max_left Cs 0, le_max_right Cs 0]
  · intro ℓ hℓ hℓn
    refine htgt (csampW β ε N) hWt _ htesta _ ?_ ?_
    · exact (hT.2.2.1 ℓ hℓ (hℓn.trans (clowF_eta_le hP hd ε N))).2
    · intro k hk hkn
      unfold clowFnc
      rw [clow_dotR_smul_cupRow]
      exact hT.2.2.2.2 i k hk hkn ℓ hℓ hℓn

/-- The slot targets, case (B): every slot law has small target means at `R_*`. -/
theorem cnegF_slot_target {ε N : ℝ} {ng : ℕ} {g₀ : Fin ng}
    (vel : Fin ng → Fin (dimP β - 1) → ℝ)
    (hpos : ∀ (i : Fin ng) (r : clocDiscSet β g₀ ε N i),
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFOrdLaw β (csampW β ε N) (csampWv β (1 : Fld β) (csampM0 β ε N)
          (r.1 * csampW β ε N + csampU0 β ε N) (vel i))).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            csampRowW β (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ))
    (hneg : ∀ (i : Fin ng) (r : cnegNegSet β ε N),
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFOrdLaw β (csampW β ε N) (cnegWv β (csampM0 β ε N)
          (r.1 * csampW β ε N - csampU0 β ε N) (vel i))).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            csampRowW β (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ))
    (hcent : ∀ i : Fin ng,
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            csampRowW β (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ))
    (s : CNegSlot β g₀ ε N) (ℓ : Fin (dimP β) → ℤ) (hℓ : ℓ ≠ 0)
    (hℓn : (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β) :
    ‖(cnegSlotLaw vel s).complex (fun p => ePhase ((drawStep p : ℝ) *
      csampRowW β (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
      csampQ β ε N ^ (-3 : ℝ) := by
  obtain ⟨i, _ | r | r⟩ := s
  · exact hcent i ℓ hℓ hℓn
  · exact hpos i r ℓ hℓ hℓn
  · exact hneg i r ℓ hℓ hℓn

end GelfondSarnak.PisotNumeration
