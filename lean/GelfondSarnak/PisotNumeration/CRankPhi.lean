import GelfondSarnak.PisotNumeration.CRankRead
import GelfondSarnak.PisotNumeration.CTermHyperCard
import GelfondSarnak.PisotNumeration.CTermTableCongr

/-!
# The rank correction as a finite reading on the torus

Paper, Appendix `pisot.tex`, the paragraph after Lemma `c:rank-reading` and the proof of
Theorem `c:rank-character`: "the difference between the rank sum and the real sum is a finite
reading for this `w` [...] Smooth this correction on each common-torus class, using zero on
failure." Here the correction `e(θ(z_G(v) − z_+(v/c)))` is read from the torus point
`x = p_R(v/c)` (`D₀ = 1`):

* `crankPhi`: at the first marker `l` of the lower band, `e(θψ_l(r_l))` with the chart remainder
  `r_l` of the marker (Lemma `c:quotient-lift`), `1` on failure or inconsistent remainder;
* `crank_phi_int`: it is a function on the torus (invariant under `ℤ^d`);
* `crank_phi_read`: on an actual input with a lower marker it is the actual correction
  (`crank_read`);
* `crank_psi_congr`: `ψ_l(r)` only depends on which digit cuts of depth `l` and which
  half-integer cuts of `cβ^l r` lie below `r` ("use the nearest integer to the affine value
  `u_l` [...] only `O(β^l)` half-integer cuts are added").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- The reading at the least element of a set of levels with the remainder function `rf`. -/
def crankPhiAux (β : ℝ) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c θ : ℝ) (L : Finset ℕ)
    (rf : ℕ → ℝ) : ℂ :=
  if h : L.Nonempty then
    if 0 ≤ rf (L.min' h) ∧ rf (L.min' h) < 1 then
      eR (θ * (crankPsi β m bstar c (L.min' h) (rf (L.min' h)) : ℝ))
    else 1
  else 1

omit [Fact (IsIntegral ℤ β)] in
theorem crankPhiAux_norm_le (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c θ : ℝ) (L : Finset ℕ)
    (rf : ℕ → ℝ) : ‖crankPhiAux β m bstar c θ L rf‖ ≤ 1 := by
  unfold crankPhiAux
  split_ifs <;> simp [cchar_norm_eR]

omit [Fact (IsIntegral ℤ β)] in
theorem crankPhiAux_congr (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c θ : ℝ) (L : Finset ℕ)
    (rf rf' : ℕ → ℝ)
    (h1 : ∀ hL : L.Nonempty, (0 ≤ rf (L.min' hL) ∧ rf (L.min' hL) < 1 ↔
      0 ≤ rf' (L.min' hL) ∧ rf' (L.min' hL) < 1))
    (h2 : ∀ hL : L.Nonempty, 0 ≤ rf (L.min' hL) → rf (L.min' hL) < 1 →
      0 ≤ rf' (L.min' hL) → rf' (L.min' hL) < 1 →
      crankPsi β m bstar c (L.min' hL) (rf (L.min' hL)) =
        crankPsi β m bstar c (L.min' hL) (rf' (L.min' hL))) :
    crankPhiAux β m bstar c θ L rf = crankPhiAux β m bstar c θ L rf' := by
  unfold crankPhiAux
  by_cases hL : L.Nonempty
  · rw [dif_pos hL, dif_pos hL]
    by_cases hc : 0 ≤ rf (L.min' hL) ∧ rf (L.min' hL) < 1
    · have hc' := (h1 hL).1 hc
      rw [if_pos hc, if_pos hc', h2 hL hc.1 hc.2 hc'.1 hc'.2]
    · have hc' : ¬ (0 ≤ rf' (L.min' hL) ∧ rf' (L.min' hL) < 1) := fun h => hc ((h1 hL).2 h)
      rw [if_neg hc, if_neg hc']
  · rw [dif_neg hL, dif_neg hL]

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper: c:rank-character (proof). The correction `e(θ(z_G − z_+))` as a finite reading of
the torus point: `e(θψ_l(r_l))` at the first lower marker `l` (with the chart remainder `r_l` of
Lemma `c:quotient-lift`), `1` on failure. -/
def crankPhi (St : CTermSetup β M) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (w : ℕ) (θ : ℝ)
    (x : Fin (dimP β) → ℝ) : ℂ :=
  crankPhiAux β m bstar St.c θ (St.lowerSet w x) fun l => St.chartR w l x

theorem crank_phi_norm_le (St : CTermSetup β M) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (w : ℕ)
    (θ : ℝ) (x : Fin (dimP β) → ℝ) : ‖crankPhi St m bstar w θ x‖ ≤ 1 :=
  crankPhiAux_norm_le _ _ _ _ _ _

/-! ### Invariance under the lattice -/

theorem crank_Amul_iter_int (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) (n : ℕ) :
    Amul^[n] (x + fun k => (z k : ℝ)) = Amul^[n] x + fun k => ((AmulZ^[n] z) k : ℝ) := by
  rw [Amul_iterate_add, Amul_iterate_intCast]

theorem crank_box_int (D : ℕ) (P y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) (k : Fin (dimP β)) :
    (D : ℝ) * (y + fun k => (z k : ℝ)) k - P k = ((D : ℝ) * y k - P k) + ((D * z k : ℤ) : ℝ) := by
  simp only [Pi.add_apply]; push_cast; ring

theorem crank_marker_int (B : CTermBox β) (D R l : ℕ) (x : Fin (dimP β) → ℝ)
    (z : Fin (dimP β) → ℤ) :
    cTermMarkerTest B D R l (x + fun k => (z k : ℝ)) ↔ cTermMarkerTest B D R l x := by
  unfold cTermMarkerTest boxTest
  rw [crank_Amul_iter_int]
  refine forall_congr' fun k => ?_
  rw [crank_box_int, dZ_add_int]

theorem crank_chartRem_int (D : ℕ) (P : Fin (dimP β) → ℝ) (J₀ : ℕ) (t₀ : ℝ)
    (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    chartRem β D P J₀ t₀ (y + fun k => (z k : ℝ)) = chartRem β D P J₀ t₀ y := by
  unfold chartRem
  have e : (fun k => (D : ℝ) * (y + fun k => (z k : ℝ)) k -
      (boxVec D P (y + fun k => (z k : ℝ)) k : ℝ)) =
      fun k => (D : ℝ) * y k - (boxVec D P y k : ℝ) := by
    funext k
    unfold boxVec
    rw [crank_box_int, round_add_intCast]
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [e]

open Classical in
theorem crank_lowerSet_int (St : CTermSetup β M) (w : ℕ) (x : Fin (dimP β) → ℝ)
    (z : Fin (dimP β) → ℤ) :
    St.lowerSet w (x + fun k => (z k : ℝ)) = St.lowerSet w x := by
  unfold CTermSetup.lowerSet
  exact Finset.filter_congr fun l _ => crank_marker_int _ _ _ l x z

theorem crank_chartR_int (St : CTermSetup β M) (w l : ℕ) (x : Fin (dimP β) → ℝ)
    (z : Fin (dimP β) → ℤ) :
    St.chartR w l (x + fun k => (z k : ℝ)) = St.chartR w l x := by
  unfold CTermSetup.chartR CTermSetup.chartPt
  rw [crank_Amul_iter_int, crank_chartRem_int]

/-- The reading is a function on the torus `V/ℤ^d`. -/
theorem crank_phi_int (St : CTermSetup β M) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (w : ℕ) (θ : ℝ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    crankPhi St m bstar w θ (x + fun k => (z k : ℝ)) = crankPhi St m bstar w θ x := by
  unfold crankPhi
  rw [crank_lowerSet_int]
  simp only [crank_chartR_int]

/-! ### The reading on actual inputs -/

open Classical in
/-- Paper: c:rank-reading. On an actual input `v ≥ 0` passing a lower marker, the torus
reading is the actual correction `e(θ(z_G(v) − z_+(v/c)))`, provided the markers read the
remainder through their charts (Section `c:terminal`) and the lower band lies above the reading
threshold `l₁` of `crank_read`. -/
theorem crank_phi_read (St : CTermSetup β M) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : Fld β)
    (hSc : St.c = c) (v₀ : ℝ) (hv₀1 : 2 * v₀ < 1) (w : ℕ) (θ : ℝ) (v : ℕ) {l₁ : ℕ}
    (hl₁ : l₁ ≤ cTermA3 β St.s * w)
    (hpart : ∀ l ∈ cTermLowerBand β St.s w,
      cTermMarkerTest St.B St.D0 (St.R w) l (cTermPt β c St.D0 (St.R w) v) →
        rh β ((v : ℝ) / c) l = St.chartR w l (cTermPt β c St.D0 (St.R w) v) ∧
          v₀ / 2 < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < 2 * v₀)
    (hread : ∀ l : ℕ, l₁ ≤ l → v₀ / 2 < rh β ((v : ℝ) / c) l → rh β ((v : ℝ) / c) l < 2 * v₀ →
      crankScore β m bstar v - (pisotScore β c v : ℤ) =
        crankPsi β m bstar c l (rh β ((v : ℝ) / c) l))
    (hL : (St.lowerSet w (cTermPt β c St.D0 (St.R w) v)).Nonempty) :
    crankPhi St m bstar w θ (cTermPt β c St.D0 (St.R w) v) =
      eR (θ * ((crankScore β m bstar v - (pisotScore β c v : ℤ) : ℤ) : ℝ)) := by
  set x := cTermPt β c St.D0 (St.R w) v
  set l := (St.lowerSet w x).min' hL with hl
  have hlm := (St.lowerSet w x).min'_mem hL
  rw [← hl] at hlm
  have hlm' : l ∈ cTermLowerBand β St.s w ∧ cTermMarkerTest St.B St.D0 (St.R w) l x := by
    unfold CTermSetup.lowerSet at hlm
    exact Finset.mem_filter.1 hlm
  obtain ⟨h1, h2, h3⟩ := hpart l hlm'.1 hlm'.2
  have hlb := hlm'.1
  rw [cTermLowerBand, Finset.mem_Icc] at hlb
  unfold crankPhi crankPhiAux
  rw [dif_pos hL, ← hl, hSc]
  dsimp only
  rw [if_pos (by rw [← h1]; exact ⟨by linarith, by linarith⟩), ← h1,
    hread l (hl₁.trans hlb.1) h2 h3]

/-! ### Cuts of the reading `ψ_l` -/

/-- The half-integer cuts `(m + 1/2)/(cβ^l)` of `round(cβ^l r)` on `[0, 1)`. -/
def crankHalfCuts (β c : ℝ) (l : ℕ) : Finset ℝ :=
  (range (⌈c * β ^ l⌉₊ + 1)).image fun m : ℕ => ((m : ℝ) + 1 / 2) / (c * β ^ l)

/-- All cuts of `ψ_l` on `[0, 1)`: the digit cuts of depth `l`, the ends `0, 1` and the
half-integer cuts. -/
def crankCuts (β c : ℝ) (l : ℕ) : Finset ℝ :=
  cTermCuts β l ∪ {0, 1} ∪ crankHalfCuts β c l

omit [Fact (IsIntegral ℤ β)] in
theorem crank_round_congr {X X' T : ℝ} (hX : 0 ≤ X) (hX' : 0 ≤ X') (hXT : X < T)
    (hX'T : X' < T)
    (h : ∀ m : ℕ, m < ⌈T⌉₊ + 1 → ((m : ℝ) + 1 / 2 ≤ X ↔ (m : ℝ) + 1 / 2 ≤ X')) :
    round X = round X' := by
  have key : ∀ X X' : ℝ, 0 ≤ X → 0 ≤ X' → X < T →
      (∀ m : ℕ, m < ⌈T⌉₊ + 1 → ((m : ℝ) + 1 / 2 ≤ X → (m : ℝ) + 1 / 2 ≤ X')) →
      round X ≤ round X' := by
    intro X X' hX hX' hXT h
    rw [round_eq, round_eq]
    set N := ⌊X + 1 / 2⌋ with hN
    have hN0 : 0 ≤ ⌊X' + 1 / 2⌋ := Int.floor_nonneg.2 (by linarith)
    by_cases hN1 : N ≤ 0
    · linarith
    push Not at hN1
    have hNle : (N : ℝ) ≤ X + 1 / 2 := Int.floor_le _
    set m := (N - 1).toNat with hm
    have hmN : (m : ℤ) = N - 1 := Int.toNat_of_nonneg (by omega)
    have hmR : (m : ℝ) = (N : ℝ) - 1 := by exact_mod_cast hmN
    have hmT : m < ⌈T⌉₊ + 1 := by
      have : (m : ℝ) < T := by linarith
      have := Nat.lt_ceil.2 this
      omega
    have := h m hmT (by rw [hmR]; linarith)
    rw [hmR] at this
    exact Int.le_floor.2 (by linarith)
  exact le_antisymm (key X X' hX hX' hXT fun m hm => (h m hm).1)
    (key X' X hX' hX hX'T fun m hm => (h m hm).2)

omit [Fact (IsIntegral ℤ β)] in
/-- `ψ_l(r)` only depends on the position of `r ∈ [0, 1)` relative to the cuts of depth `l`. -/
theorem crank_psi_congr (hβ : 1 < β) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) {c : ℝ} (hc : 0 < c)
    (l : ℕ) {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hr0' : 0 ≤ r') (hr1' : r' < 1)
    (h : ∀ q ∈ crankCuts β c l, (q ≤ r ↔ q ≤ r')) :
    crankPsi β m bstar c l r = crankPsi β m bstar c l r' := by
  have hβ0 : 0 < β := by linarith
  have hT : 0 < c * β ^ l := by positivity
  have hdig := cterm_digit_cuts hβ l r r' hr0 hr1 hr0' hr1' fun q hq =>
    h q (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
  have hround : round (c * β ^ l * r) = round (c * β ^ l * r') := by
    refine crank_round_congr (T := c * β ^ l) (by positivity) (by positivity)
      (by nlinarith) (by nlinarith) fun k hk => ?_
    have hq : ((k : ℝ) + 1 / 2) / (c * β ^ l) ∈ crankCuts β c l :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
    have := h _ hq
    rw [div_le_iff₀ hT, div_le_iff₀ hT] at this
    rw [mul_comm (c * β ^ l) r, mul_comm (c * β ^ l) r']
    exact this
  unfold crankPsi
  rw [hround]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hdig _ (by have := Finset.mem_range.1 hi; omega)]

omit [Fact (IsIntegral ℤ β)] in
theorem crank_cuts_card (hβ : 1 < β) {c : ℝ} (hc : 0 < c) {l Lmax : ℕ} (hl : l ≤ Lmax) :
    ((crankCuts β c l).card : ℝ) ≤ ((⌈c⌉₊ + 1 : ℕ) + 1 : ℝ) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2) := by
  have hβ0 : 0 < β := by linarith
  have h1 := Finset.card_union_le (cTermCuts β l ∪ {0, 1}) (crankHalfCuts β c l)
  have h2 := Finset.card_union_le (cTermCuts β l) ({0, 1} : Finset ℝ)
  have h3 : (({0, 1} : Finset ℝ).card) ≤ 2 := Finset.card_le_two
  have h4 := cterm_cuts_card β l
  have h5 : (crankHalfCuts β c l).card ≤ ⌈c * β ^ l⌉₊ + 1 := by
    unfold crankHalfCuts
    exact Finset.card_image_le.trans (by rw [card_range])
  have hnat : (crankCuts β c l).card ≤ (⌊β⌋₊ + 3) ^ l + 2 + ⌈c * β ^ l⌉₊ := by
    unfold crankCuts; omega
  have hb : (1 : ℝ) ≤ ⌊β⌋₊ + 3 := by have := (⌊β⌋₊).cast_nonneg (α := ℝ); linarith
  have hβb : β ≤ ⌊β⌋₊ + 3 := by have := Nat.lt_floor_add_one β; linarith
  have hpl : (⌊β⌋₊ + 3 : ℝ) ^ l ≤ (⌊β⌋₊ + 3 : ℝ) ^ Lmax := pow_le_pow_right₀ hb hl
  have hβl : β ^ l ≤ (⌊β⌋₊ + 3 : ℝ) ^ l := pow_le_pow_left₀ hβ0.le hβb l
  have hceil : ((⌈c * β ^ l⌉₊ : ℕ) : ℝ) ≤ c * β ^ l + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hcc : c ≤ ((⌈c⌉₊ : ℕ) : ℝ) := Nat.le_ceil c
  have hcast : ((crankCuts β c l).card : ℝ) ≤ (⌊β⌋₊ + 3 : ℝ) ^ l + 2 + (c * β ^ l + 1) := by
    have : ((crankCuts β c l).card : ℝ) ≤ (((⌊β⌋₊ + 3) ^ l + 2 + ⌈c * β ^ l⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at this
    linarith
  have hP0 : (0 : ℝ) ≤ (⌊β⌋₊ + 3 : ℝ) ^ Lmax := by positivity
  have hcβ : c * β ^ l ≤ ((⌈c⌉₊ : ℕ) : ℝ) * (⌊β⌋₊ + 3 : ℝ) ^ Lmax := by
    have : 0 ≤ ((⌈c⌉₊ : ℕ) : ℝ) := by positivity
    calc c * β ^ l ≤ ((⌈c⌉₊ : ℕ) : ℝ) * (⌊β⌋₊ + 3 : ℝ) ^ l :=
          mul_le_mul hcc hβl (by positivity) this
      _ ≤ _ := mul_le_mul_of_nonneg_left hpl this
  push_cast
  have : (0 : ℝ) ≤ ((⌈c⌉₊ : ℕ) : ℝ) := by positivity
  nlinarith

end GelfondSarnak.PisotNumeration
