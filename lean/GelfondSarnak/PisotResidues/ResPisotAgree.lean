import GelfondSarnak.PisotResidues.ResGenLimits
import GelfondSarnak.PisotNumeration.CQuadReflect

/-!
# The Pisot and quadratic readings agree with the scores on success

Paper, proof of Proposition `c:pisot-resonance`: "Lemma c:quotient-lift with `D₀ = D` gives the
high word modulo `D𝒪`. Evaluation at `β = 1` counts its digits modulo `D`, so the displayed
reading is exact. [...] The lower digits are read by greedy iteration of the affine remainder
with the specified half-open convention." Corollary `c:quadratic-resonance`: "The identity
`S = 2Z − e_0` in Lemma c:quadratic-reflection shows that `Z mod (a−2)` and the actual `e_0`
determine `S mod 2(a−2)`. The high lift on the larger cover determines the needed high value
modulo `a − 2`, and the marker's lower continuation reads `e_0`."

* `pisot_readZ_actual`, `quad_readW_actual`: the pointwise identities on success;
* `rpis_torus`, `rpis_agrees`, `rquad_torus`, `rquad_agrees`: parts (1) and (2) of
  `ResonanceLaw` for `pisotReading` and `quadReading`, with the marker of `cTermTerminal_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The terminal data of `cTermTerminal` (first clause) for the scale `c = 1` and a cover `D₀`. -/
def RpTerm (β : ℝ) [Fact (IsIntegral ℤ β)] (B : CTermBox β) (t₀ : ℝ) (D₀ s w v : ℕ) : Prop :=
  ∀ l : ℕ, l + B.J₀ ≤ cTermR β s w →
    cTermMarkerTest B D₀ (cTermR β s w) l (cTermPt β 1 D₀ (cTermR β s w) v) →
      Yh β ((v : ℝ) / 1) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec D₀ B.P
        (Amul^[cTermR β s w - l - B.J₀] (cTermPt β 1 D₀ (cTermR β s w) v)) k : ℝ) *
          β ^ (k : ℕ)) ∧
      rh β ((v : ℝ) / 1) l = chartRem β D₀ B.P B.J₀ t₀
        (Amul^[cTermR β s w - l - B.J₀] (cTermPt β 1 D₀ (cTermR β s w) v))

/-- On success the low sum and the high lift of `x_v` are the digit sums of `v` below and above
the first marker. -/
theorem rpis_parts (hβ : 1 < β) (B : CTermBox β) (t₀ : ℝ) (D₀ s w v : ℕ) (hw : 1 ≤ w)
    (hterm : RpTerm β B t₀ D₀ s w v)
    (hsucc : (resMarkers β B D₀ s w (cTermPt β 1 D₀ (cTermR β s w) v)).Nonempty) :
    (resLowSum β B t₀ D₀ s w (cTermPt β 1 D₀ (cTermR β s w) v) : ℤ) =
        ∑ i ∈ range (resFirst β B D₀ s w (cTermPt β 1 D₀ (cTermR β s w) v)),
          (digitAt β (v : ℝ) i : ℤ) ∧
      resHigh β B t₀ D₀ s w (cTermPt β 1 D₀ (cTermR β s w) v) =
        Yh β (v : ℝ) (resFirst β B D₀ s w (cTermPt β 1 D₀ (cTermR β s w) v)) ∧
      ((resLowDigit β B t₀ D₀ s w (cTermPt β 1 D₀ (cTermR β s w) v) 0 : ℕ) : ℤ) =
        (digitAt β (v : ℝ) 0 : ℤ) := by
  set x := cTermPt β 1 D₀ (cTermR β s w) v with hx
  obtain ⟨hlA, hlJ, hmk⟩ := rk_first_mem B D₀ s w x hsucc
  set l := resFirst β B D₀ s w x with hl
  obtain ⟨hY, hr⟩ := hterm l hlJ hmk
  rw [div_one] at hY hr
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hrem : resRem β B t₀ D₀ s w x = rh β (v : ℝ) l := by
    unfold resRem resChartPt
    rw [← hl, hr]
  have hl1 : 1 ≤ l := by
    have hA : 0 < cTermA3 β s := by unfold cTermA3; positivity
    exact le_trans (Nat.mul_pos hA hw) hlA
  refine ⟨?_, ?_, ?_⟩
  · unfold resLowSum resLowDigit
    rw [← hl, hrem]
    push_cast
    exact sum_congr rfl fun i hi => by rw [digitAt_eq_dg hβ hv0 (mem_range.1 hi)]
  · unfold resHigh resChartPt
    rw [← hl, hY]
  · unfold resLowDigit
    rw [← hl, hrem, digitAt_eq_dg hβ hv0 (show 0 < l by omega)]

/-- Paper: c:pisot-resonance, "agrees with `z_+(v) (mod D)` on success". -/
theorem pisot_readZ_actual (hβ : 1 < β) (B : CTermBox β) (t₀ : ℝ) (s w v : ℕ) (hw : 1 ≤ w)
    (hterm : RpTerm β B t₀ (resonanceD β) s w v)
    (hsucc : (resMarkers β B (resonanceD β) s w
      (cTermPt β 1 (resonanceD β) (cTermR β s w) v)).Nonempty) :
    pisotReadZ β B t₀ s w (cTermPt β 1 (resonanceD β) (cTermR β s w) v) =
      (((pisotScore β 1 (v : ℤ) : ℕ) : ℤ) : ZMod (resonanceD β)) := by
  have hβ0 : β ≠ 0 := by positivity
  obtain ⟨hlow, hhigh, -⟩ := rpis_parts hβ B t₀ (resonanceD β) s w v hw hterm hsucc
  set l := resFirst β B (resonanceD β) s w (cTermPt β 1 (resonanceD β) (cTermR β s w) v)
  unfold pisotReadZ
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsucc), hhigh, rk_ev_Yh hβ0]
  have hz : ((pisotScore β 1 (v : ℤ) : ℕ) : ℤ) = ∑ i ∈ range l, (digitAt β (v : ℝ) i : ℤ) +
      ((highDigits β (v : ℝ) l).sum : ℤ) := by
    simp only [pisotScore, Int.natCast_nonneg, ↓reduceIte, Int.cast_natCast, div_one]
    exact rk_posDigitSum_high hβ l
  rw [hz, ← hlow, Int.cast_add, Int.cast_natCast, Int.cast_natCast]

/-- Paper: c:quadratic-resonance, the reading `W_w = 2Z_w − e_0 (mod 2(a − 2))` on the cover
`D₀ = 2D` agrees with `S(v)` on success. -/
theorem quad_readW_actual (q : CQuadData) [Fact (IsIntegral ℤ q.β)] (hσ : q.σ = 1)
    (B : CTermBox q.β) (t₀ : ℝ) (s w v : ℕ) (hw : 1 ≤ w)
    (hterm : RpTerm q.β B t₀ (2 * resonanceD q.β) s w v)
    (hsucc : (resMarkers q.β B (2 * resonanceD q.β) s w
      (cTermPt q.β 1 (2 * resonanceD q.β) (cTermR q.β s w) v)).Nonempty) :
    quadReadW q.β B t₀ s w (cTermPt q.β 1 (2 * resonanceD q.β) (cTermR q.β s w) v) =
      ((cquadS q.β (v : ℤ) : ℤ) : ZMod (2 * resonanceD q.β)) := by
  have hβ := q.one_lt
  have hβ0 : q.β ≠ 0 := by positivity
  obtain ⟨hlow, hhigh, hdig⟩ := rpis_parts hβ B t₀ (2 * resonanceD q.β) s w v hw hterm hsucc
  set l := resFirst q.β B (2 * resonanceD q.β) s w
    (cTermPt q.β 1 (2 * resonanceD q.β) (cTermR q.β s w) v)
  set D := resonanceD q.β with hD
  unfold quadReadW
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsucc), hhigh, rk_ev_Yh hβ0, hlow, hdig,
    CQuadData.cquad_S_eq q hσ v]
  set hs := (highDigits q.β (v : ℝ) l).sum with hhs
  have hz : cquadZ q.β (v : ℤ) = ∑ i ∈ range l, (digitAt q.β (v : ℝ) i : ℤ) + (hs : ℤ) := by
    unfold cquadZ
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Int.natCast_nonneg v))]
    push_cast
    exact rk_posDigitSum_high hβ l
  rw [hz, ZMod.val_natCast]
  have hdm : ((hs : ℕ) : ℤ) = (D : ℤ) * ((hs / D : ℕ) : ℤ) + ((hs % D : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod hs D).symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨((hs / D : ℕ) : ℤ), ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linear_combination 2 * hdm

/-- (1) The Pisot reading and its success set are functions on the torus. -/
theorem rpis_torus (hP : IsPisot β) (B : CTermBox β) {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β) :
    ResTorusReading (pisotReading β B t₀) := by
  have hD := calg_resonanceD_pos hP
  have hβ0 : β ≠ 0 := by have := hP.2.1; positivity
  intro s w x z
  refine ⟨pisot_readZ_int hD hβ0 B ht₀ s w x z, ?_⟩
  show (resMarkers β B (resonanceD β) s w (x + fun k => (z k : ℝ))).Nonempty ↔
    (resMarkers β B (resonanceD β) s w x).Nonempty
  rw [res_succ_int hD]

/-- (1) The quadratic reading and its success set are functions on the torus. -/
theorem rquad_torus (hP : IsPisot β) (B : CTermBox β) {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β) :
    ResTorusReading (quadReading β B t₀) := by
  have hD := calg_resonanceD_pos hP
  have hD2 : 0 < 2 * resonanceD β := by omega
  have hβ0 : β ≠ 0 := by have := hP.2.1; positivity
  intro s w x z
  refine ⟨quad_readW_int hD hβ0 B ht₀ s w x z, ?_⟩
  show (resMarkers β B (2 * resonanceD β) s w (x + fun k => (z k : ℝ))).Nonempty ↔
    (resMarkers β B (2 * resonanceD β) s w x).Nonempty
  rw [res_succ_int hD2]

/-- (2) for the Pisot reading. -/
theorem rpis_agrees (hP : IsPisot β) (B : CTermBox β) (t₀ : ℝ)
    (hterm : ∃ w₀ : ℕ, ∀ s w : ℕ, w₀ ≤ w → ∀ D : ℕ, 0 < D → ∀ v : ℕ, RpTerm β B t₀ D s w v) :
    ResAgrees (pisotReading β B t₀) (fun v => (pisotScore β 1 v : ℤ)) := by
  have hD := calg_resonanceD_pos hP
  obtain ⟨w₀, hw₀⟩ := hterm
  intro s
  refine ⟨w₀ + 1, fun w hw v hsucc => ?_⟩
  exact pisot_readZ_actual hP.2.1 B t₀ s w v (by omega) (hw₀ s w (by omega) _ hD v) hsucc

/-- (2) for the quadratic reading. -/
theorem rquad_agrees (q : CQuadData) [Fact (IsIntegral ℤ q.β)] (hσ : q.σ = 1)
    (hP : IsPisot q.β) (B : CTermBox q.β) (t₀ : ℝ)
    (hterm : ∃ w₀ : ℕ, ∀ s w : ℕ, w₀ ≤ w → ∀ D : ℕ, 0 < D → ∀ v : ℕ, RpTerm q.β B t₀ D s w v) :
    ResAgrees (quadReading q.β B t₀) (cquadS q.β) := by
  have hD := calg_resonanceD_pos hP
  obtain ⟨w₀, hw₀⟩ := hterm
  intro s
  refine ⟨w₀ + 1, fun w hw v hsucc => ?_⟩
  exact quad_readW_actual q hσ B t₀ s w v (by omega) (hw₀ s w (by omega) _ (by omega) v) hsucc

end GelfondSarnak.PisotResidues
