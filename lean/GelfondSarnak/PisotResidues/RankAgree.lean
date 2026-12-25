import GelfondSarnak.PisotResidues.ReadShift

/-!
# The rank reading agrees with the rank score on success

Paper, Lemma `c:rank-reading` with `M₁ = D` and the proof of Proposition `c:rank-resonance`:
"Lemma c:rank-reading shows on success `z_G(v) ≡ Z^G_w(x_v) (mod D)`". On an actual input
`v ≥ 0` with a marker in the band, at the first marker `l`:

* the terminal data identify the lifted high word with `Y_l(v/c)` and the chart remainder with
  `r_l(v/c)` (Section `c:terminal`, `cTermTerminal_holds`);
* `z_G(v) − z_+(v/c) = ψ_l(r_l)` (`crank_read`) and `z_+(v/c) = ∑_{i<l} e_i + ∑_{i≥l} e_i`, so
  `z_G(v) = ∑_{i≥l} e_i + z_G^{low}(round(cβ^l r_l))`;
* `∑_{i≥l} e_i ≡ ev(Y_l) (mod D)` (finite expansions evaluate to their digit sums).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset Filter Topology

variable {β : ℝ}

/-- The sum of a function over `List.range n`. -/
theorem rk_list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    (((List.range n).map f).sum : ℤ) = ∑ i ∈ range n, (f i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih, sum_range_succ]
    simp

/-- `z_+(x) = ∑_{i<l} e_i(x) + ∑_{i≥l} e_i(x)`, the high part being the digit sum of the high
word `Y_l(x)`. -/
theorem rk_posDigitSum_high (hβ : 1 < β) {x : ℝ} (l : ℕ) :
    (posDigitSum β x : ℤ) = ∑ i ∈ range l, (digitAt β x i : ℤ) + ((highDigits β x l).sum : ℤ) := by
  set K := topIdx β x l with hK
  have hlK : l ≤ K := le_max_left _ _
  have hx : x < β ^ (l + (K + 1 - l)) := by
    rw [show l + (K + 1 - l) = K + 1 by omega]
    exact lt_pow_topIdx hβ x l
  rw [crank_posDigitSum_split hβ hx]
  congr 1
  unfold highDigits digitsFromTo
  rw [← hK, rk_list_sum_range, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  congr 3
  omega

variable [Fact (IsIntegral ℤ β)]

/-- `ev(Y_l(x)) = ∑_{i≥l} e_i(x) (mod D)`. -/
theorem rk_ev_Yh (hβ0 : β ≠ 0) (x : ℝ) (l : ℕ) :
    resEv β (Yh β x l) = (((highDigits β x l).sum : ℕ) : ZMod (resonanceD β)) := by
  have hmem : Yh β x l ∈ ZInv β := hornerR_mem_zinv (Fact.out : IsIntegral ℤ β) hβ0 _
  unfold resEv
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  exact calgEv_hornerR hβ0 _

omit [Fact (IsIntegral ℤ β)] in
/-- `round(cβ^l r) ≥ 0` for `r ≥ 0`. -/
theorem rk_round_nonneg {c : ℝ} (hc : 0 < c) (hβ : 0 < β) (l : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ round (c * β ^ l * r) := by
  have : 0 ≤ c * β ^ l * r := by positivity
  rw [round_eq]
  exact Int.floor_nonneg.2 (by linarith)

/-- Paper: c:rank-reading (proof, "`u_l < G_l`"). For large `l` and `0 ≤ r < 2v₀ < 1` the
nearest integer to `cβ^l r` is a rank of a low object: `round(cβ^l r) < G_l`. -/
theorem rk_round_lt (hP : IsPisot β) (mu : ℝ → ℕ) (c : Fld β) (hc : 0 < (c : ℝ))
    (htr : ∀ i : ℕ, (crankG β mu i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    {v₀ : ℝ} (hv₀ : 2 * v₀ < 1) :
    ∃ l₂ : ℕ, ∀ l : ℕ, l₂ ≤ l → ∀ r : ℝ, r < 2 * v₀ →
      round ((c : ℝ) * β ^ l * r) < (crankG β mu l : ℤ) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hβ
  have ev1 := hpow.eventually_gt_atTop (1 / ((c : ℝ) * (1 - 2 * v₀)))
  have ev2 := (crank_E_tendsto hP c).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨l₂, hl₂⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨l₂, fun l hl r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hl₂ l hl
  have hGl := crank_G_lower (m := mu) hP c (i₀ := 0) (fun i _ => htr i) (Nat.zero_le l)
  have hpl : 0 < β ^ l := pow_pos hβ0 l
  have hround := abs_sub_round ((c : ℝ) * β ^ l * r)
  rw [abs_le] at hround
  have h6 : (c : ℝ) * β ^ l * r ≤ (c : ℝ) * β ^ l * (2 * v₀) := by
    have : 0 ≤ (c : ℝ) * β ^ l := by positivity
    exact mul_le_mul_of_nonneg_left hr.le this
  have h7 : 1 < (c : ℝ) * (1 - 2 * v₀) * β ^ l := by
    have hpos : 0 < (c : ℝ) * (1 - 2 * v₀) := mul_pos hc (by linarith)
    rw [div_lt_iff₀ hpos] at h1; linarith
  have e : (c : ℝ) * (1 - 2 * v₀) * β ^ l = (c : ℝ) * β ^ l - (c : ℝ) * β ^ l * (2 * v₀) := by
    ring
  have : ((round ((c : ℝ) * β ^ l * r) : ℤ) : ℝ) < ((crankG β mu l : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-- A marker of the lower band is a marker of the band of the readings. -/
theorem rk_markers_of_lower (B : CTermBox β) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ)
    (hJ : B.J₀ + cTermA3 β s * w + w / 5 ≤ cTermR β s w)
    (h : ∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D₀ (cTermR β s w) l x) :
    (resMarkers β B D₀ s w x).Nonempty := by
  classical
  obtain ⟨l, hl, hmk⟩ := h
  refine ⟨l, ?_⟩
  unfold cTermLowerBand at hl
  rw [mem_Icc] at hl
  unfold resMarkers resBand
  rw [mem_filter, mem_filter, mem_Icc]
  exact ⟨⟨⟨hl.1, by omega⟩, by omega⟩, hmk⟩

/-- The first marker is a marker of the band. -/
theorem rk_first_mem (B : CTermBox β) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ)
    (h : (resMarkers β B D₀ s w x).Nonempty) :
    cTermA3 β s * w ≤ resFirst β B D₀ s w x ∧
      resFirst β B D₀ s w x + B.J₀ ≤ cTermR β s w ∧
      cTermMarkerTest B D₀ (cTermR β s w) (resFirst β B D₀ s w x) x := by
  classical
  have hm := (resMarkers β B D₀ s w x).min'_mem h
  have e : resFirst β B D₀ s w x = (resMarkers β B D₀ s w x).min' h := by
    unfold resFirst; rw [dite_eq_left_of_eq_true (eq_true h)]
  rw [e]
  unfold resMarkers resBand at hm
  rw [mem_filter, mem_filter, mem_Icc] at hm
  exact ⟨hm.1.1.1, hm.1.2, hm.2⟩

/-- Paper: c:rank-reading with `M₁ = D` (the proof of c:rank-resonance): on an actual input
`v ≥ 0` with a marker in the band, the rank reading of `x_v` is `z_G(v) (mod D)`. The hypotheses
are the terminal data (Section `c:terminal`), the reading `crank_read` and `rk_round_lt`. -/
theorem rank_readZ_actual (hβ : 1 < β) (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : Fld β)
    (hc : 0 < (c : ℝ)) (B : CTermBox β) (t₀ : ℝ) {v₀ : ℝ} (s w v : ℕ)
    (hterm : ∀ l : ℕ, l + B.J₀ ≤ cTermR β s w →
      cTermMarkerTest B (resonanceD β) (cTermR β s w) l
          (cTermPt β c (resonanceD β) (cTermR β s w) v) →
        Yh β ((v : ℝ) / c) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec (resonanceD β) B.P
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c (resonanceD β) (cTermR β s w) v)) k : ℝ) *
            β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / c) l = chartRem β (resonanceD β) B.P B.J₀ t₀
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c (resonanceD β) (cTermR β s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < 2 * v₀)
    (hread : ∀ l : ℕ, cTermA3 β s * w ≤ l → v₀ / 2 < rh β ((v : ℝ) / c) l →
      rh β ((v : ℝ) / c) l < 2 * v₀ →
      crankScore β mu bstar v - (pisotScore β c v : ℤ) =
        crankPsi β mu bstar c l (rh β ((v : ℝ) / c) l))
    (hrange : ∀ l : ℕ, cTermA3 β s * w ≤ l → rh β ((v : ℝ) / c) l < 2 * v₀ →
      round ((c : ℝ) * β ^ l * rh β ((v : ℝ) / c) l) < (crankG β mu l : ℤ))
    (hsucc : (resMarkers β B (resonanceD β) s w
      (cTermPt β c (resonanceD β) (cTermR β s w) v)).Nonempty) :
    rankReadZ β mu bstar c B t₀ s w (cTermPt β c (resonanceD β) (cTermR β s w) v) =
      ((crankScore β mu bstar v : ℤ) : ZMod (resonanceD β)) := by
  have hβ0 : 0 < β := by linarith
  set x := cTermPt β c (resonanceD β) (cTermR β s w) v with hx
  obtain ⟨hlA, hlJ, hmk⟩ := rk_first_mem B (resonanceD β) s w x hsucc
  set l := resFirst β B (resonanceD β) s w x with hl
  obtain ⟨hY, hr, h1, h2⟩ := hterm l hlJ hmk
  have hpsi := hread l hlA h1 h2
  have hrg := hrange l hlA h2
  set xc : ℝ := (v : ℝ) / c with hxc
  have hxc0 : 0 ≤ xc := div_nonneg (Nat.cast_nonneg _) hc.le
  have hrem : resRem β B t₀ (resonanceD β) s w x = rh β xc l := by
    unfold resRem resChartPt
    rw [← hl, hr]
  have hhigh : resHigh β B t₀ (resonanceD β) s w x = Yh β xc l := by
    unfold resHigh resChartPt
    rw [← hl, hY]
  have hr0 : 0 ≤ rh β xc l := (rh_mem hβ hxc0 l).1
  have hlow : rankResLow β mu bstar c l (rh β xc l) =
      crankLowScore β mu bstar l (round ((c : ℝ) * β ^ l * rh β xc l)).toNat := by
    unfold rankResLow
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rk_round_nonneg hc hβ0 l hr0, hrg⟩)]
  unfold rankReadZ
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsucc), ← hl, hrem, hhigh, hlow, rk_ev_Yh hβ0.ne']
  have hz : (pisotScore β c (v : ℤ) : ℤ) = ∑ i ∈ range l, (digitAt β xc i : ℤ) +
      ((highDigits β xc l).sum : ℤ) := by
    simp only [pisotScore, Int.natCast_nonneg, ↓reduceIte, Int.cast_natCast]
    exact rk_posDigitSum_high hβ l
  have hdig : ∑ i ∈ range l, (digitAt β xc i : ℤ) =
      ∑ i ∈ range l, (dg β (rh β xc l) (l - 1 - i) : ℤ) :=
    sum_congr rfl fun i hi => by rw [digitAt_eq_dg hβ hxc0 (mem_range.1 hi)]
  have hG : crankScore β mu bstar v = crankLowScore β mu bstar l
      (round ((c : ℝ) * β ^ l * rh β xc l)).toNat + ((highDigits β xc l).sum : ℤ) := by
    have e := hpsi
    unfold crankPsi at e
    rw [hz, hdig] at e
    linarith
  rw [hG, Int.cast_add, Int.cast_natCast]

end GelfondSarnak.PisotResidues
