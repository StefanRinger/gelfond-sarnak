import GelfondSarnak.PisotNumeration.CQLowMirStab
import GelfondSarnak.PisotNumeration.CQLowCentStab
import GelfondSarnak.PisotNumeration.CLowFSlot
import GelfondSarnak.PisotNumeration.CQLocAct

/-!
# Paired lower elimination: the slot laws of the paired slots

Paper, proof of Proposition `c:quadratic-local`: the direction laws of the slots are those of
case (P) with `c = 1` (`clowFSlotLaw 1`); a discarded window `r` of group `i` is now a function
of the pair (word, mirror word), so its readout is stable only in a smaller ladder box
`c₀ ≤ min(c₀^{word}, c₁^{mirror})` (`cqlow_mir_stab`), still localized with a power saving
(`clowF_ord_loc`); the central slot reads the central word of the digits `|i| < A_1 W`
(`cqlow_cent_stab`).

* `clowF_ordLoc_mono`: the ladder box is monotone in `c₀`;
* `cqlow_card_filter_and`: the count of disagreements of a pair of readouts;
* `CQuadData.cqlow_slot_ord`, `cqlow_slot_cent`: localization and stability of the paired
  slots, uniformly in the datum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Finset

theorem clowF_ordLoc_mono {β : ℝ} [Fact (IsIntegral ℤ β)] {c₀ c₀' : ℝ} (h : c₀ ≤ c₀') (W : ℕ)
    (α : Fin (dimP β) → ℝ) {M : ℕ} {x : Fin M × Fin M} (hx : x ∈ clowFOrdLoc c₀ W α) :
    x ∈ clowFOrdLoc c₀' W α :=
  ⟨fun ι => (hx.1 ι).trans h, fun ι => (hx.2 ι).trans h⟩

theorem cqlow_card_filter_and (T : ℕ) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] :
    (((range T).filter fun n => ¬ (A n ∧ B n)).card : ℝ) ≤
      ((range T).filter fun n => ¬ A n).card + ((range T).filter fun n => ¬ B n).card := by
  have h : (range T).filter (fun n => ¬ (A n ∧ B n)) ⊆
      (range T).filter (fun n => ¬ A n) ∪ (range T).filter (fun n => ¬ B n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    tauto
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)

namespace CQuadData

variable (q : CQuadData)

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:quadratic-local (proof): the paired ordinary slots (word and mirror word of a
discarded window). -/
theorem cqlow_slot_ord (h : q.σ = -1) (mk : CLowMarker q.β) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ,
      W₀ ≤ csampW q.β ε N → 1 ≤ N → N ^ (-5 : ℝ) ≤ csampQ q.β ε N ^ (-(csampF2 q.β : ℝ)) →
      ∀ {ng : ℕ} (g₀ : Fin ng) (vel : Fin ng → Fin (dimP q.β - 1) → ℝ),
      CLocSlopeTests (1 : Fld q.β) g₀ ε N vel → ∀ (i : Fin ng) (r : clocDiscSet q.β g₀ ε N i),
      ((clowFOrdLaw q.β (csampW q.β ε N) (csampWv q.β 1 (csampM0 q.β ε N)
          (r.1 * csampW q.β ε N + csampU0 q.β ε N) (vel i))).prod
        (clowFOrdLaw q.β (csampW q.β ε N) (csampWv q.β 1 (csampM0 q.β ε N)
          (r.1 * csampW q.β ε N + csampU0 q.β ε N) (vel i)))).real
          (fun x => if x ∈ clowFOrdLoc c₀ (csampW q.β ε N) (csampWv q.β 1 (csampM0 q.β ε N)
            (r.1 * csampW q.β ε N + csampU0 q.β ε N) (vel i)) then 0 else 1) ≤
        C * csampQ q.β ε N ^ (-κ) ∧
      (∀ arg : ℤ → ℝ, CLocAffine (1 : Fld q.β) ε N (vel i) arg →
        ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm q.β (csampW q.β ε N) + 1 : ℕ) : ℝ) + 1 ≤
          2 * (csampT q.β ε N : ℝ) →
        ∀ x : Fin (clowFm q.β (csampW q.β ε N) + 1) × Fin (clowFm q.β (csampW q.β ε N) + 1),
          x ∈ clowFOrdLoc c₀ (csampW q.β ε N)
            (csampWv q.β 1 (csampM0 q.β ε N) (r.1 * csampW q.β ε N + csampU0 q.β ε N) (vel i)) →
          (csampT q.β ε N : ℝ)⁻¹ * ((range (csampT q.β ε N)).filter fun n : ℕ =>
            ¬ (clocWord q.β (arg (1 + n + σ)) (r.1 * csampW q.β ε N) (csampW q.β ε N) =
                clocWord q.β (arg (1 + n + σ + drawDifference x)) (r.1 * csampW q.β ε N)
                  (csampW q.β ε N) ∧
              cqlocMirWord q.β (arg (1 + n + σ)) r.1 (csampW q.β ε N) =
                cqlocMirWord q.β (arg (1 + n + σ + drawDifference x)) r.1
                  (csampW q.β ε N))).card ≤ C * csampQ q.β ε N ^ (-κ)) := by
  have hP := q.isPisot
  have hd : 2 ≤ dimP q.β := by rw [q.dimP_eq_two]
  have hβ : 1 < q.β := hP.2.1
  have h1pos : (0 : ℝ) < ((1 : Fld q.β) : ℝ) := by simp
  obtain ⟨c₀o, hc₀o, κo, Co, hκo, hCo, Wo, hord⟩ := clowF_slot_ord hP hd mk (1 : Fld q.β) h1pos
  obtain ⟨c₁, hc₁, hmir⟩ := q.cqlow_mir_stab h mk
  set c₀ := min c₀o c₁ with hc₀
  have hc₀0 : 0 < c₀ := lt_min hc₀o hc₁
  obtain ⟨κm, Cm, hκm, Wm, hm⟩ := hmir c₀ hc₀0 (min_le_right _ _)
  obtain ⟨Wl, hloc⟩ := clowF_ord_loc hP hd hc₀0
  set Cl : ℝ := 8 * (1 / (2 * c₀)) ^ (2 * clowFro q.β) with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  refine ⟨c₀, hc₀0, min (min κo κm) 2, Co + max Cm 0 + Cl,
    lt_min (lt_min hκo hκm) two_pos, by positivity, max (max Wo Wm) Wl, ?_⟩
  intro ε N hW hN1 hN5 ng g₀ vel hT i r
  have hWo : Wo ≤ csampW q.β ε N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hWm : Wm ≤ csampW q.β ε N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
  have hWl : Wl ≤ csampW q.β ε N := le_trans (le_max_right _ _) hW
  obtain ⟨Q, hQ⟩ : ∃ Q, csampQ q.β ε N = Q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  have hκ : ∀ t : ℝ, min (min κo κm) 2 ≤ t → Q ^ (-t) ≤ Q ^ (-min (min κo κm) 2) := fun t ht =>
    clowF_rpow_mono hQ1 (neg_le_neg ht)
  have hQκ : 0 ≤ Q ^ (-min (min κo κm) 2) := Real.rpow_nonneg hQ0.le _
  obtain ⟨hr1, hrM⟩ := clowF_disc_level r
  have hdisc := clowF_disc_mem r
  have hr2 : 2 ≤ r.1 := by
    have h1 := hdisc.1
    obtain ⟨hA, -⟩ := clowF_exps hP hd
    have hd0 : (0 : ℝ) ≤ dimP q.β := Nat.cast_nonneg _
    have h5 : (1 : ℝ) ≤ ((dimP q.β : ℝ) + 1) ^ 2 := by nlinarith
    have : (2 : ℝ) ≤ csampA1 q.β := by nlinarith
    have : 2 ≤ csampA1 q.β := by exact_mod_cast this
    omega
  have htestb : ∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 →
      (‖k‖ : ℝ) ≤ csampQ q.β ε N ^ (200 * dimP q.β) →
      csampQ q.β ε N ^ (-(10 * (dimP q.β : ℝ) * csampF1 q.β)) ≤
        dZ (dotR k (csampWv q.β 1 (csampM0 q.β ε N) (r.1 * csampW q.β ε N + csampU0 q.β ε N)
          (vel i))) := by
    intro k hk hkn
    rw [clow_dotR_csampWv]
    exact hT.2.1 i r.1 hdisc k hk hkn
  refine ⟨?_, ?_⟩
  · have h1 := hloc (csampW q.β ε N) hWl _ htestb
    refine h1.trans ?_
    have : ((q.β : ℝ) ^ csampW q.β ε N) = csampQ q.β ε N := rfl
    rw [this, hQ]
    have h2 := hκ 2 (min_le_right _ _)
    have h3 : 0 ≤ Co + max Cm 0 := add_nonneg hCo (le_max_right _ _)
    nlinarith [mul_nonneg h3 hQκ]
  · intro arg haff σ hσ x hx
    have hxo : x ∈ clowFOrdLoc c₀o (csampW q.β ε N) (csampWv q.β 1 (csampM0 q.β ε N)
        (r.1 * csampW q.β ε N + csampU0 q.β ε N) (vel i)) :=
      clowF_ordLoc_mono (min_le_left _ _) _ _ hx
    have hwd := (hord ε N hWo hN1 hN5 g₀ vel hT i r).2.1 arg haff σ hσ x hxo
    simp only [cqloc_one_div] at hwd
    have hmd := hm ε N hWm hN1 hN5 (vel i) arg haff r.1 hr2 hrM htestb σ hσ x hx
    rw [hQ] at hwd hmd ⊢
    have hT0 : (0 : ℝ) ≤ (csampT q.β ε N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hcard := cqlow_card_filter_and (csampT q.β ε N)
      (fun n : ℕ => clocWord q.β (arg (1 + n + σ)) (r.1 * csampW q.β ε N) (csampW q.β ε N) =
        clocWord q.β (arg (1 + n + σ + drawDifference x)) (r.1 * csampW q.β ε N)
          (csampW q.β ε N))
      (fun n : ℕ => cqlocMirWord q.β (arg (1 + n + σ)) r.1 (csampW q.β ε N) =
        cqlocMirWord q.β (arg (1 + n + σ + drawDifference x)) r.1 (csampW q.β ε N))
    have hwd' : (csampT q.β ε N : ℝ)⁻¹ * ((range (csampT q.β ε N)).filter fun n : ℕ =>
        ¬ clocWord q.β (arg (1 + n + σ)) (r.1 * csampW q.β ε N) (csampW q.β ε N) =
          clocWord q.β (arg (1 + n + σ + drawDifference x)) (r.1 * csampW q.β ε N)
            (csampW q.β ε N)).card ≤ Co * Q ^ (-κo) := hwd
    have hmd' : (csampT q.β ε N : ℝ)⁻¹ * ((range (csampT q.β ε N)).filter fun n : ℕ =>
        ¬ cqlocMirWord q.β (arg (1 + n + σ)) r.1 (csampW q.β ε N) =
          cqlocMirWord q.β (arg (1 + n + σ + drawDifference x)) r.1 (csampW q.β ε N)).card ≤
        Cm * Q ^ (-κm) := hmd
    have h1 : Co * Q ^ (-κo) ≤ Co * Q ^ (-min (min κo κm) 2) :=
      mul_le_mul_of_nonneg_left (hκ κo ((min_le_left _ _).trans (min_le_left _ _))) hCo
    have h2 : Cm * Q ^ (-κm) ≤ max Cm 0 * Q ^ (-min (min κo κm) 2) :=
      mul_le_mul (le_max_left _ _) (hκ κm ((min_le_left _ _).trans (min_le_right _ _)))
        (Real.rpow_nonneg hQ0.le _) (le_max_right _ _)
    calc _ ≤ (csampT q.β ε N : ℝ)⁻¹ * (((range (csampT q.β ε N)).filter fun n : ℕ =>
            ¬ clocWord q.β (arg (1 + n + σ)) (r.1 * csampW q.β ε N) (csampW q.β ε N) =
              clocWord q.β (arg (1 + n + σ + drawDifference x)) (r.1 * csampW q.β ε N)
                (csampW q.β ε N)).card +
          ((range (csampT q.β ε N)).filter fun n : ℕ =>
            ¬ cqlocMirWord q.β (arg (1 + n + σ)) r.1 (csampW q.β ε N) =
              cqlocMirWord q.β (arg (1 + n + σ + drawDifference x)) r.1
                (csampW q.β ε N)).card) := mul_le_mul_of_nonneg_left hcard hT0
      _ ≤ Co * Q ^ (-κo) + Cm * Q ^ (-κm) := by rw [mul_add]; exact add_le_add hwd' hmd'
      _ ≤ (Co + max Cm 0 + Cl) * Q ^ (-min (min κo κm) 2) := by
          nlinarith [mul_nonneg hCl0 hQκ]

end CQuadData

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper, c:quadratic-local (proof): the central slots (the central word of the digits
`|i| < A_1 W`). -/
theorem cqlow_slot_cent (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) :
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
            ¬ cqlocCentWord β ε N (arg (1 + n + σ)) =
              cqlocCentWord β ε N (arg (1 + n + σ + drawDifference x))).card ≤
            C * csampQ β ε N ^ (-κ)) := by
  have hβ : 1 < β := hP.2.1
  have h1pos : (0 : ℝ) < ((1 : Fld β) : ℝ) := by simp
  have hD₁ : IsIntegral ℤ (((0 : ℕ) : Fld β) * 1) := by
    rw [Nat.cast_zero, zero_mul]; exact isIntegral_zero
  obtain ⟨κl, Cl, hκl, hCl, Wl, hcent⟩ := clowF_slot_cent hP hd mk (1 : Fld β) h1pos 0 hD₁
    (Fin.elim0 : Fin 0 → ℕ)
  obtain ⟨κs, Cs, hκs, Ws, hstab⟩ := cqlow_cent_stab hP hd mk
  refine ⟨min κl κs, Cl + max Cs 0, lt_min hκl hκs, by positivity, max Wl Ws, ?_⟩
  intro ε N hW hN1 hN5 hB0 ng g₀ vel hT i
  have hWl : Wl ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWs : Ws ≤ csampW β ε N := le_trans (le_max_right _ _) hW
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQκ : 0 ≤ csampQ β ε N ^ (-min κl κs) := Real.rpow_nonneg (by linarith) _
  have hκ1 : csampQ β ε N ^ (-κl) ≤ csampQ β ε N ^ (-min κl κs) :=
    clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
  have hκ2 : csampQ β ε N ^ (-κs) ≤ csampQ β ε N ^ (-min κl κs) :=
    clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
  have htesta : ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
        dZ (dotR k (clowFnc β ε N • vel i)) := by
    intro k hk hkn
    unfold clowFnc
    rw [clow_dotR_smul_cupRow]
    exact hT.1 i k hk hkn
  refine ⟨?_, ?_⟩
  · refine ((hcent ε N hWl hN1 hN5 hB0 g₀ vel hT i).1).trans ?_
    have h3 : 0 ≤ max Cs 0 * csampQ β ε N ^ (-min κl κs) := mul_nonneg (le_max_right _ _) hQκ
    nlinarith [mul_le_mul_of_nonneg_left hκ1 hCl]
  · intro arg haff σ hσ x hx
    refine (hstab ε N hWs hN1 hN5 hB0 (vel i) arg haff htesta σ hσ x hx).trans ?_
    have h3 : 0 ≤ csampQ β ε N ^ (-κs) := Real.rpow_nonneg (by linarith) _
    nlinarith [mul_le_mul (le_max_left Cs 0) hκ2 h3 (le_max_right Cs 0), mul_nonneg hCl hQκ]

end GelfondSarnak.PisotNumeration
