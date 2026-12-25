import GelfondSarnak.PisotNumeration.CXFnwSlots
import GelfondSarnak.PisotNumeration.CNegSlot

/-!
# The slot laws with the negative target `R_{*,-}`

Paper, proof of Lemma `c:negative-window`, "Lower elimination": the slots, their direction
laws, localization and stability events are those of case (B) (`cnegSlotLaw`), with the central
block read at the fixed translates; only the target changes: every slot law has small Fourier
coefficients at the rows `ℓ w_{R_{*,-}} v_{g₀}` of the negative target level, by the slope tests
`CXFnwSlopeTests` (rows of the slot, the target row, and the mixed rows of
`c:negative-window`, "Nonzero lower rows").

* `cxfnwF_slot_pos`, `cxfnwF_slot_neg`, `cxfnwF_slot_cent`: localization, stability and target
  for the three kinds of slots;
* `cxfnwF_slot_target`: every slot law has small target means.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The direction law of a slot (as in case (B)). -/
def cxfnwSlotLaw {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} (vel : Fin ng → Fin (dimP β - 1) → ℝ) :
    CXFnwSlot β g₀ ε N → FiniteLaw (Fin (clowFm β (csampW β ε N) + 1))
  | ⟨i, some (Sum.inl r)⟩ => clowFOrdLaw β (csampW β ε N)
      (csampWv β (1 : Fld β) (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N) (vel i))
  | ⟨i, some (Sum.inr r)⟩ => clowFOrdLaw β (csampW β ε N)
      (cnegWv β (csampM0 β ε N) (r.1 * csampW β ε N - csampU0 β ε N) (vel i))
  | ⟨i, none⟩ => clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)

/-- The localization event of a slot (ladder box sizes `c₀` for the positive and `c₀'` for the
negative windows). -/
def cxfnwSlotLoc (c₀ c₀' : ℝ) {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ}
    (vel : Fin ng → Fin (dimP β - 1) → ℝ) {M : ℕ} :
    CXFnwSlot β g₀ ε N → Set (Fin M × Fin M)
  | ⟨i, some (Sum.inl r)⟩ => clowFOrdLoc c₀ (csampW β ε N)
      (csampWv β (1 : Fld β) (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N) (vel i))
  | ⟨i, some (Sum.inr r)⟩ => clowFOrdLoc c₀' (csampW β ε N)
      (cnegWv β (csampM0 β ε N) (r.1 * csampW β ε N - csampU0 β ε N) (vel i))
  | ⟨i, none⟩ => clowFCentLoc (csampQ β ε N ^ (-(csampB1 β : ℝ))) (clowFnc β ε N • vel i)

/-- The positive discarded heights `b = rW + u_0 ≤ M_0`, `r ≥ 1`. -/
theorem cxfnw_posSet_facts {ε N : ℝ} {r : ℕ} (hr : r ∈ cxfnwPosSet β ε N) :
    1 ≤ r ∧ r * csampW β ε N + csampU0 β ε N ≤ csampM0 β ε N := by
  unfold cxfnwPosSet at hr
  rw [Finset.mem_Ioc] at hr
  have h1 : r * csampW β ε N ≤ csampH β ε N * csampW β ε N := Nat.mul_le_mul_right _ hr.2
  have h2 : csampU0 β ε N ≤ csampW β ε N := Nat.div_le_self _ _
  have h3 : csampM0 β ε N = csampH β ε N * csampW β ε N + 2 * csampW β ε N := by
    unfold csampM0; ring
  exact ⟨by omega, by omega⟩

/-- The negative discarded windows of a group are negative windows of case (B). -/
theorem cxfnw_negSet_sub {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ} {i : Fin ng} {r : ℕ}
    (hr : r ∈ cxfnwNegSet β g₀ ε N i) : r ∈ cnegNegSet β ε N := by
  unfold cxfnwNegSet at hr
  exact (Finset.mem_filter.1 hr).1

theorem cxfnw_csampPt_add (c : ℝ) (b : ℕ) (z₁ z₂ : ℝ) (m : Fin (dimP β)) :
    csampPt β c b (z₁ + z₂) m = csampPt β c b z₁ m + csampPt β c b z₂ m := by
  unfold csampPt physPoint
  ring

/-- `c:pisot-affine` is invariant under integer translates of the arguments. -/
theorem cxfnw_affine_shift {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ}
    (h : CLocAffine (1 : Fld β) ε N vel arg) (τ : ℕ) :
    CLocAffine (1 : Fld β) ε N vel (fun t => arg t + τ) := by
  intro t ht
  obtain ⟨⟨n, hn⟩, h2⟩ := h t ht
  refine ⟨⟨n + τ, ?_⟩, fun b hb m => ?_⟩
  · show arg t + τ = _
    rw [hn]; push_cast; ring
  have := h2 b hb m
  show distZ (csampPt β _ b (arg t + τ) m - csampPt β _ b (arg 0 + τ) m - _) ≤ _
  rw [cxfnw_csampPt_add, cxfnw_csampPt_add]
  convert this using 2
  ring

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:negative-window (lower elimination): the positive discarded windows. -/
theorem cxfnwF_slot_pos (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP β - 1) → ℝ),
      CXFnwSlopeTests β g₀ ε N vel → ∀ (i : Fin ng) (r : cxfnwPosSet β ε N),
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
            cnegRowW β (csampM0 β ε N) (cxfnwStar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ)) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨c₀, hc₀, κs, Cs, hκs, Ws, hstab⟩ := clowF_ord_stab hP hd mk (1 : Fld β) (by simp)
  obtain ⟨Wl, hloc⟩ := clowF_ord_loc hP hd hc₀
  obtain ⟨Wt, htgt⟩ := clowF_ord_target hP hd
  set Cl : ℝ := 8 * (1 / (2 * c₀)) ^ (2 * clowFro β) with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  refine ⟨c₀, hc₀, min κs 2, max Cs 0 + Cl, lt_min hκs two_pos, by positivity,
    max Ws (max Wl Wt), ?_⟩
  intro ε N hW hN1 hN5 ng g₀ vel hT i r
  obtain ⟨-, hTb, -, hTd, hTe, -, -⟩ := hT
  have hWs : Ws ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWl : Wl ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWt : Wt ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQκ : 0 ≤ csampQ β ε N ^ (-min κs 2) := Real.rpow_nonneg (by linarith) _
  obtain ⟨hr1, hrM⟩ := cxfnw_posSet_facts r.2
  have htestb : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        dZ (dotR k (csampWv β (1 : Fld β) (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N)
          (vel i))) := by
    intro k hk hkn
    rw [clow_dotR_csampWv]
    exact hTb i r.1 r.2 k hk hkn
  refine ⟨?_, ?_, ?_⟩
  · have h := hloc (csampW β ε N) hWl _ htestb
    refine h.trans ?_
    have h2 : csampQ β ε N ^ (-2 : ℝ) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
    have : ((β : ℝ) ^ csampW β ε N) = csampQ β ε N := rfl
    rw [this]
    nlinarith [le_max_right Cs 0]
  · intro arg haff σ hσ x hx
    have h := hstab ε N hWs hN1 hN5 (vel i) arg haff r.1 hr1 hrM htestb σ hσ x hx
    simp only [cneg_one_div] at h
    refine h.trans ?_
    have h2 : csampQ β ε N ^ (-κs) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
    have h3 : 0 ≤ csampQ β ε N ^ (-κs) := Real.rpow_nonneg (by linarith) _
    nlinarith [le_max_left Cs 0, le_max_right Cs 0]
  · intro ℓ hℓ hℓn
    refine htgt ε N hWt _ htestb _ ?_ ?_
    · exact (hTd ℓ hℓ (hℓn.trans (clowF_eta_le hP hd ε N))).2
    · intro k hk
      rw [clow_dotR_csampWv]
      exact hTe i r.1 r.2 k hk ℓ hℓ hℓn

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:negative-window (lower elimination): the negative discarded windows. -/
theorem cxfnwF_slot_neg (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP β - 1) → ℝ),
      CXFnwSlopeTests β g₀ ε N vel → ∀ (i : Fin ng) (r : cxfnwNegSet β g₀ ε N i),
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
            cnegRowW β (csampM0 β ε N) (cxfnwStar β ε N) ℓ (vel g₀)))‖ ≤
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
  intro ε N hW hN1 hN5 ng g₀ vel hT i r
  obtain ⟨-, -, hTc, hTd, -, hTf, -⟩ := hT
  have hWs : Ws ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWl : Wl ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWt : Wt ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQκ : 0 ≤ csampQ β ε N ^ (-min κs 2) := Real.rpow_nonneg (by linarith) _
  have hrN : r.1 ∈ cnegNegSet β ε N := cxfnw_negSet_sub r.2
  obtain ⟨hr1, hrH⟩ := cneg_mem_negSet hA1 ⟨r.1, hrN⟩
  have htestb : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        dZ (dotR k (cnegWv β (csampM0 β ε N) (r.1 * csampW β ε N - csampU0 β ε N)
          (vel i))) := by
    intro k hk hkn
    rw [cneg_dotR_cnegWv]
    exact hTc i r.1 hrN k hk hkn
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
    · exact (hTd ℓ hℓ (hℓn.trans (clowF_eta_le hP hd ε N))).2
    · intro k hk
      rw [cneg_dotR_cnegWv]
      exact hTf i r.1 r.2 k hk ℓ hℓ hℓn

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:negative-window (lower elimination): the central slots (central block
`[−A_1 W, A_1 W)` read at the fixed translates `v + τ_a`). -/
theorem cxfnwF_slot_cent (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) {nτ : ℕ}
    (τ : Fin nτ → ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      csampB0 β ε N ≤ csampM0 β ε N →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP β - 1) → ℝ),
      CXFnwSlopeTests β g₀ ε N vel → ∀ i : Fin ng,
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
            cnegRowW β (csampM0 β ε N) (cxfnwStar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ)) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨κs, Cs, hκs, Ws, hstab⟩ := cnegF_cent_stab hP hd mk
  obtain ⟨Wl, hloc⟩ := clowF_cent_loc hP hd
  obtain ⟨Wt, htgt⟩ := clowF_cent_target hP hd
  refine ⟨min κs 2, (nτ + 1 : ℝ) * (max Cs 0 + 8), lt_min hκs two_pos, by positivity,
    max Ws (max Wl Wt), ?_⟩
  intro ε N hW hN1 hN5 hB0 ng g₀ vel hT i
  obtain ⟨hTa, -, -, hTd, -, -, hTg⟩ := hT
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

/-- The slot targets: every slot law has small target means at `R_{*,-}`. -/
theorem cxfnwF_slot_target {ε N : ℝ} {ng : ℕ} {g₀ : Fin ng}
    (vel : Fin ng → Fin (dimP β - 1) → ℝ)
    (hpos : ∀ (i : Fin ng) (r : cxfnwPosSet β ε N),
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFOrdLaw β (csampW β ε N) (csampWv β (1 : Fld β) (csampM0 β ε N)
          (r.1 * csampW β ε N + csampU0 β ε N) (vel i))).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            cnegRowW β (csampM0 β ε N) (cxfnwStar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ))
    (hneg : ∀ (i : Fin ng) (r : cxfnwNegSet β g₀ ε N i),
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFOrdLaw β (csampW β ε N) (cnegWv β (csampM0 β ε N)
          (r.1 * csampW β ε N - csampU0 β ε N) (vel i))).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            cnegRowW β (csampM0 β ε N) (cxfnwStar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ))
    (hcent : ∀ i : Fin ng,
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            cnegRowW β (csampM0 β ε N) (cxfnwStar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ))
    (s : CXFnwSlot β g₀ ε N) (ℓ : Fin (dimP β) → ℤ) (hℓ : ℓ ≠ 0)
    (hℓn : (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β) :
    ‖(cxfnwSlotLaw vel s).complex (fun p => ePhase ((drawStep p : ℝ) *
      cnegRowW β (csampM0 β ε N) (cxfnwStar β ε N) ℓ (vel g₀)))‖ ≤
      csampQ β ε N ^ (-3 : ℝ) := by
  obtain ⟨i, _ | r | r⟩ := s
  · exact hcent i ℓ hℓ hℓn
  · exact hpos i r ℓ hℓ hℓn
  · exact hneg i r ℓ hℓ hℓn

end GelfondSarnak.PisotNumeration
