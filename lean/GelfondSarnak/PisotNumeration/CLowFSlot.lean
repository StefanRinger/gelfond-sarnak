import GelfondSarnak.PisotNumeration.CLowFOrdStab
import GelfondSarnak.PisotNumeration.CLowFCentStab
import GelfondSarnak.PisotNumeration.CLowCancel

/-!
# The direction laws of all slots

Paper, c:pisot-lower-elimination (proof): "Apply the shifted Cauchy–Schwarz inequality once
per discarded factor with its independent direction law." For one datum (velocities `vel` of
the groups satisfying the slope tests) every vdC slot gets its law:

* a discarded window `r` of group `i`: the ladder law `clowFOrdLaw` at `α = w_{rW+u_0} v_i`,
  localized in the ladder box (`clowFOrdLoc c₀`);
* the central factor of group `i`: the Fejér law `clowFCentLaw` at `n_c v_i`, localized at
  scale `Q^{-B_1}` (`clowFCentLoc`).

`clowF_slot_ord`, `clowF_slot_cent`: localization (`hLoc` of `clow_datum_vdc`), stability along
the affine arguments (`hstab`) and the target means at the retained level `R_*` (for the
direction law of `c:cube`), each with a power saving, uniformly in the datum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- `n_c = N_β^{M₀ − b₀}` as a real number. -/
def clowFnc (ε N : ℝ) : ℝ := (((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ)

/-- The direction law of a slot. -/
def clowFSlotLaw (c : Fld β) {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ}
    (vel : Fin ng → Fin (dimP β - 1) → ℝ) :
    CLowSlot β g₀ ε N → FiniteLaw (Fin (clowFm β (csampW β ε N) + 1))
  | ⟨i, some r⟩ => clowFOrdLaw β (csampW β ε N)
      (csampWv β c (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N) (vel i))
  | ⟨i, none⟩ => clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)

/-- The localization event of a slot. -/
def clowFSlotLoc (c : Fld β) (c₀ : ℝ) {ng : ℕ} {g₀ : Fin ng} {ε N : ℝ}
    (vel : Fin ng → Fin (dimP β - 1) → ℝ) {M : ℕ} :
    CLowSlot β g₀ ε N → Set (Fin M × Fin M)
  | ⟨i, some r⟩ => clowFOrdLoc c₀ (csampW β ε N)
      (csampWv β c (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N) (vel i))
  | ⟨i, none⟩ => clowFCentLoc (csampQ β ε N ^ (-(csampB1 β : ℝ))) (clowFnc β ε N • vel i)

theorem clowF_disc_mem {ng : ℕ} {g₀ i : Fin ng} {ε N : ℝ} (r : clocDiscSet β g₀ ε N i) :
    clocDisc β g₀ ε N i r.1 := by
  have h := r.2
  unfold clocDiscSet at h
  rw [Finset.mem_filter, Finset.mem_Ioc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem clowF_disc_level {ng : ℕ} {g₀ i : Fin ng} {ε N : ℝ} (r : clocDiscSet β g₀ ε N i) :
    1 ≤ r.1 ∧ r.1 * csampW β ε N + csampU0 β ε N ≤ csampM0 β ε N := by
  obtain ⟨h1, h2, -⟩ := clowF_disc_mem r
  refine ⟨by omega, ?_⟩
  unfold csampM0 csampU0
  have : r.1 * csampW β ε N ≤ csampH β ε N * csampW β ε N := Nat.mul_le_mul_right _ h2
  have : csampW β ε N / 10 ≤ csampW β ε N := Nat.div_le_self _ _
  nlinarith

/-- `Q^{η_*} ≤ Q^{200d}`. -/
theorem clowF_eta_le (hP : IsPisot β) (hd : 2 ≤ dimP β) (ε N : ℝ) :
    csampQ β ε N ^ csampEtaStar β ≤ csampQ β ε N ^ (200 * dimP β) := by
  obtain ⟨-, -, -, -, -, hη1, hd2⟩ := clowF_exps hP hd
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hP.2.1 _
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hQ1 (by push_cast; nlinarith)

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof): the ordinary slots. -/
theorem clowF_slot_ord (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) (c : Fld β)
    (hc : 0 < (c : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP β - 1) → ℝ),
      CLocSlopeTests c g₀ ε N vel → ∀ (i : Fin ng) (r : clocDiscSet β g₀ ε N i),
      ((clowFOrdLaw β (csampW β ε N) (csampWv β c (csampM0 β ε N)
          (r.1 * csampW β ε N + csampU0 β ε N) (vel i))).prod
        (clowFOrdLaw β (csampW β ε N) (csampWv β c (csampM0 β ε N)
          (r.1 * csampW β ε N + csampU0 β ε N) (vel i)))).real
          (fun x => if x ∈ clowFOrdLoc c₀ (csampW β ε N) (csampWv β c (csampM0 β ε N)
            (r.1 * csampW β ε N + csampU0 β ε N) (vel i)) then 0 else 1) ≤
        C * csampQ β ε N ^ (-κ) ∧
      (∀ arg : ℤ → ℝ, CLocAffine c ε N (vel i) arg →
        ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤
          2 * (csampT β ε N : ℝ) →
        ∀ x : Fin (clowFm β (csampW β ε N) + 1) × Fin (clowFm β (csampW β ε N) + 1),
          x ∈ clowFOrdLoc c₀ (csampW β ε N)
            (csampWv β c (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N) (vel i)) →
          (csampT β ε N : ℝ)⁻¹ * ((range (csampT β ε N)).filter fun n : ℕ =>
            clocWord β (arg (1 + n + σ) / (c : ℝ)) (r.1 * csampW β ε N) (csampW β ε N) ≠
            clocWord β (arg (1 + n + σ + drawDifference x) / (c : ℝ)) (r.1 * csampW β ε N)
              (csampW β ε N)).card ≤ C * csampQ β ε N ^ (-κ)) ∧
      (∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFOrdLaw β (csampW β ε N) (csampWv β c (csampM0 β ε N)
          (r.1 * csampW β ε N + csampU0 β ε N) (vel i))).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            csampRowW β c (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ)) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨c₀, hc₀, κs, Cs, hκs, Ws, hstab⟩ := clowF_ord_stab hP hd mk c hc
  obtain ⟨Wl, hloc⟩ := clowF_ord_loc hP hd hc₀
  obtain ⟨Wt, htgt⟩ := clowF_ord_target hP hd
  set Cl : ℝ := 8 * (1 / (2 * c₀)) ^ (2 * clowFro β) with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  refine ⟨c₀, hc₀, min κs 2, max Cs 0 + Cl, lt_min hκs two_pos, by positivity,
    max Ws (max Wl Wt), ?_⟩
  intro ε N hW hN1 hN5 ng g₀ vel hT i r
  have hWs : Ws ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWl : Wl ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWt : Wt ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQκ : 0 ≤ csampQ β ε N ^ (-min κs 2) := Real.rpow_nonneg (by linarith) _
  obtain ⟨hr1, hrM⟩ := clowF_disc_level r
  have hdisc := clowF_disc_mem r
  have htestb : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        dZ (dotR k (csampWv β c (csampM0 β ε N) (r.1 * csampW β ε N + csampU0 β ε N)
          (vel i))) := by
    intro k hk hkn
    rw [clow_dotR_csampWv]
    exact hT.2.1 i r.1 hdisc k hk hkn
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
    refine h.trans ?_
    have h2 : csampQ β ε N ^ (-κs) ≤ csampQ β ε N ^ (-min κs 2) :=
      clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
    have h3 : 0 ≤ csampQ β ε N ^ (-κs) := Real.rpow_nonneg (by linarith) _
    nlinarith [le_max_left Cs 0, le_max_right Cs 0]
  · intro ℓ hℓ hℓn
    refine htgt ε N hWt _ htestb _ ?_ ?_
    · exact (hT.2.2.1 ℓ hℓ (hℓn.trans (clowF_eta_le hP hd ε N))).2
    · intro k hk
      rw [clow_dotR_csampWv]
      exact hT.2.2.2.1 i r.1 hdisc k hk ℓ hℓ hℓn

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof): the central slots. -/
theorem clowF_slot_cent (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) (c : Fld β)
    (hc : 0 < (c : ℝ)) (D₁ : ℕ) (hD₁c : IsIntegral ℤ ((D₁ : Fld β) * c)) {nτ : ℕ}
    (τ : Fin nτ → ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      csampB0 β ε N ≤ csampM0 β ε N →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP β - 1) → ℝ),
      CLocSlopeTests c g₀ ε N vel → ∀ i : Fin ng,
      ((clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)).prod
        (clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i))).real
          (fun x => if x ∈ clowFCentLoc (csampQ β ε N ^ (-(csampB1 β : ℝ)))
            (clowFnc β ε N • vel i) then 0 else 1) ≤
        C * csampQ β ε N ^ (-κ) ∧
      (∀ arg : ℤ → ℝ, CLocAffine c ε N (vel i) arg → ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
        ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤
          2 * (csampT β ε N : ℝ) →
        ∀ x : Fin (clowFm β (csampW β ε N) + 1) × Fin (clowFm β (csampW β ε N) + 1),
          x ∈ clowFCentLoc (csampQ β ε N ^ (-(csampB1 β : ℝ))) (clowFnc β ε N • vel i) →
          (csampT β ε N : ℝ)⁻¹ * ((range (csampT β ε N)).filter fun n : ℕ =>
            ¬ (clowCentWords c ε N τ (arg (1 + n + σ)) =
                clowCentWords c ε N τ (arg (1 + n + σ + drawDifference x)) ∧
              clocRem β c D₁ L (arg (1 + n + σ)) =
                clocRem β c D₁ L (arg (1 + n + σ + drawDifference x)))).card ≤
            C * csampQ β ε N ^ (-κ)) ∧
      (∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ‖(clowFCentLaw β (csampW β ε N) (clowFnc β ε N • vel i)).complex
          (fun p => ePhase ((drawStep p : ℝ) *
            csampRowW β c (csampM0 β ε N) (csampRstar β ε N) ℓ (vel g₀)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ)) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨κs, Cs, hκs, Ws, hstab⟩ := clowF_cent_stab hP hd mk c hc D₁ hD₁c τ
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
  · intro arg haff L hL σ hσ x hx
    have h := hstab ε N hWs hN1 hN5 hB0 (vel i) arg haff htesta L hL σ hσ x hx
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

end GelfondSarnak.PisotNumeration
