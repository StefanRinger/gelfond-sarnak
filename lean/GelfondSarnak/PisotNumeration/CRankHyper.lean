import GelfondSarnak.PisotNumeration.CRankPhi
import GelfondSarnak.PisotNumeration.CTermRayHyper

/-!
# The rank correction is constant off `H^{O(1)}` affine hyperplanes

Paper, Appendix `pisot.tex`, the paragraph after Lemma `c:rank-reading`: "This uses only the
chart remainder [...] and its digit cuts, and uses the nearest integer to the affine value `u_l`.
Thus [...] only `O(β^l)` half-integer cuts are added. The difference between the rank sum and
the real sum is a finite reading for this `w`" (and Lemma `c:ray-tori`, hyperplane statement).

Along an affine family `x(θ) = x₀ + ∑ θ_ι V_ι` the reading `crankPhi` is determined by the
signs of the box hyperplanes of `CTermHyperTable.lean` and the affine functions
`r_{l,e}(θ) − q`, `q` a digit cut, `0`, `1` or a half-integer cut `(m + 1/2)/(cβ^l)`.
On the common torus of Lemma `c:ray-tori` this gives at most `H^C` hyperplanes, `H = β^w`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

variable {ι : Type} [Fintype ι]

/-- The remainder hyperplanes of the reading at all levels `l < L_max`. -/
def crankFam2 (St : CTermSetup β M) (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ)
    (w Lmax : ℕ) : Finset ((ι → ℝ) × ℝ) :=
  (range Lmax).biUnion fun l => (St.famE x0 V w l).biUnion fun e =>
    (crankCuts β St.c l).image fun q => (St.rw' V w l, St.rc x0 w l e - q)

/-- The whole arrangement of the reading. -/
def crankFam (St : CTermSetup β M) (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ)
    (w Lmax : ℕ) : Finset ((ι → ℝ) × ℝ) :=
  St.fam1 x0 V w Lmax ∪ crankFam2 St x0 V w Lmax

open Classical in
/-- Paper: c:rank-character (proof). Points with the same sign pattern on the arrangement have
the same reading. -/
theorem crank_phi_signs (hβ : 1 < β) (St : CTermSetup β M) (hc : 0 < St.c) (m : ℝ → ℕ)
    (bstar : ℝ → ℕ → ℤ) (w : ℕ) (θj : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) {θ θ' : ι → ℝ} (hθ : θ ∈ cTermCube ι) (hθ' : θ' ∈ cTermCube ι)
    (hs : ∀ p ∈ crankFam St x0 V w (cTermA3 β St.s * w + w + 1),
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ')) :
    crankPhi St m bstar w θj (ctermXa x0 V θ) = crankPhi St m bstar w θj (ctermXa x0 V θ') := by
  set Lmax := cTermA3 β St.s * w + w + 1 with hLmax
  have hs1 : ∀ l < Lmax, ∀ k, ∀ p ∈ cTermBoxPlanes (St.bw V w l k) (St.bc x0 w l k) St.B.ε,
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ') := by
    intro l hl k p hp
    refine hs p (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hl,
      Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hp⟩⟩
  have hbox := fun l (hl : l < Lmax) k => cterm_box_signs (St.bw V w l k) (St.bc x0 w l k)
    St.B.ε hθ hθ' (hs1 l hl k)
  have hmk : ∀ l < Lmax, (cTermMarkerTest St.B St.D0 (St.R w) l (ctermXa x0 V θ) ↔
      cTermMarkerTest St.B St.D0 (St.R w) l (ctermXa x0 V θ')) := by
    intro l hl
    rw [St.marker_iff, St.marker_iff]
    exact forall_congr' fun k => (hbox l hl k).2
  have hbv : ∀ l < Lmax, boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ)) =
      boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ')) := by
    intro l hl
    funext k
    unfold boxVec
    rw [St.box_coord, St.box_coord]
    exact (hbox l hl k).1
  have hlow : ∀ l ∈ cTermLowerBand β St.s w, l < Lmax := by
    intro l hl
    unfold cTermLowerBand at hl
    rw [Finset.mem_Icc] at hl
    have : w / 5 ≤ w := Nat.div_le_self _ _
    omega
  have hL : St.lowerSet w (ctermXa x0 V θ) = St.lowerSet w (ctermXa x0 V θ') := by
    unfold CTermSetup.lowerSet
    exact Finset.filter_congr fun l hl => hmk l (hlow l hl)
  have hrem : ∀ l ∈ St.lowerSet w (ctermXa x0 V θ), ∀ q ∈ crankCuts β St.c l,
      SignType.sign (St.chartR w l (ctermXa x0 V θ) - q) =
        SignType.sign (St.chartR w l (ctermXa x0 V θ') - q) := by
    intro l hl q hq
    have hlL : l < Lmax := hlow l (Finset.mem_filter.1 hl).1
    set e := boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ)) with he
    have he' : boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ')) = e := (hbv l hlL).symm
    have heE : e ∈ St.famE x0 V w l := by
      rw [CTermSetup.famE, Fintype.mem_piFinset]
      intro k
      rw [he]
      unfold boxVec
      rw [St.box_coord]
      exact cterm_round_mem_window _ _ hθ
    have hp := hs (St.rw' V w l, St.rc x0 w l e - q)
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hlL,
        Finset.mem_biUnion.2 ⟨e, heE, Finset.mem_image.2 ⟨q, hq, rfl⟩⟩⟩))
    rw [St.chartR_aff, St.chartR_aff, ← he, he']
    convert hp using 2 <;> simp only [cTermAff] <;> ring
  have hq0 : ∀ l, (0 : ℝ) ∈ crankCuts β St.c l := fun l =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  have hq1 : ∀ l, (1 : ℝ) ∈ crankCuts β St.c l := fun l =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  unfold crankPhi
  rw [← hL]
  refine crankPhiAux_congr m bstar St.c θj _ _ _ (fun hne => ?_) (fun hne h0 h1 h0' h1' => ?_)
  · have hl := (St.lowerSet w (ctermXa x0 V θ)).min'_mem hne
    have e0 := cterm_sign_eq_nonneg (hrem _ hl 0 (hq0 _))
    have e1 := cterm_sign_eq_neg (hrem _ hl 1 (hq1 _))
    simp only [sub_zero] at e0
    constructor
    · rintro ⟨a, b⟩
      exact ⟨e0.1 a, by linarith [e1.1 (by linarith)]⟩
    · rintro ⟨a, b⟩
      exact ⟨e0.2 a, by linarith [e1.2 (by linarith)]⟩
  · have hl := (St.lowerSet w (ctermXa x0 V θ)).min'_mem hne
    refine crank_psi_congr hβ m bstar hc _ h0 h1 h0' h1' fun q hq => ?_
    have := cterm_sign_eq_nonneg (hrem _ hl q hq)
    constructor
    · intro h; linarith [this.1 (by linarith)]
    · intro h; linarith [this.2 (by linarith)]

theorem crank_fam2_card (hβ : 1 < β) (St : CTermSetup β M) (hc : 0 < St.c)
    (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax : ℕ) (W : ℝ)
    (hW : ∀ l < Lmax, ∀ k, ∑ i, |St.bw V w l k i| ≤ W) :
    ((crankFam2 St x0 V w Lmax).card : ℝ) ≤
      Lmax * ((2 * W + 7) ^ dimP β *
        ((((⌈St.c⌉₊ + 1 : ℕ) : ℝ) + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2))) := by
  unfold crankFam2
  have h1 : ((((range Lmax).biUnion fun l => (St.famE x0 V w l).biUnion fun e =>
      (crankCuts β St.c l).image fun q => (St.rw' V w l, St.rc x0 w l e - q)).card : ℕ) : ℝ) ≤
      ∑ l ∈ range Lmax, ∑ _e ∈ St.famE x0 V w l, (((crankCuts β St.c l).card : ℕ) : ℝ) := by
    exact_mod_cast card_biUnion_le.trans (Finset.sum_le_sum fun l _ =>
      card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_image_le))
  refine h1.trans ?_
  calc _ ≤ ∑ _l ∈ range Lmax, (2 * W + 7) ^ dimP β *
        ((((⌈St.c⌉₊ + 1 : ℕ) : ℝ) + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' := Finset.mem_range.1 hl
        rw [Finset.sum_const, nsmul_eq_mul]
        have hE : ((St.famE x0 V w l).card : ℝ) ≤ (2 * W + 7) ^ dimP β := by
          unfold CTermSetup.famE
          rw [Fintype.card_piFinset]
          push_cast
          have hW0 : ∀ k, 0 ≤ 2 * W + 7 := fun k => by
            have := hW l hl' k
            have : 0 ≤ ∑ i, |St.bw V w l k i| := by positivity
            linarith
          calc _ ≤ ∏ _k : Fin (dimP β), (2 * W + 7) :=
                Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ =>
                  (cterm_window_card _ _).trans (by linarith [hW l hl' k])
            _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hC := crank_cuts_card hβ hc hl'.le
        have h0 : (0 : ℝ) ≤ ((St.famE x0 V w l).card : ℝ) := by positivity
        have hC0 : (0 : ℝ) ≤ (((⌈St.c⌉₊ + 1 : ℕ) : ℝ) + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2) := by
          positivity
        calc _ ≤ ((St.famE x0 V w l).card : ℝ) *
              ((((⌈St.c⌉₊ + 1 : ℕ) : ℝ) + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2)) :=
              mul_le_mul_of_nonneg_left hC h0
          _ ≤ _ := mul_le_mul_of_nonneg_right hE hC0
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

theorem crank_fam_card (hβ : 1 < β) (St : CTermSetup β M) (hc : 0 < St.c)
    (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax : ℕ) (W : ℝ)
    (hW : ∀ l < Lmax, ∀ k, ∑ i, |St.bw V w l k i| ≤ W) :
    ((crankFam St x0 V w Lmax).card : ℝ) ≤ Lmax * (dimP β * (4 * (2 * W + 7))) +
      Lmax * ((2 * W + 7) ^ dimP β *
        ((((⌈St.c⌉₊ + 1 : ℕ) : ℝ) + 1) * ((⌊β⌋₊ + 3 : ℝ) ^ Lmax + 2))) := by
  unfold crankFam
  have := Finset.card_union_le (St.fam1 x0 V w Lmax) (crankFam2 St x0 V w Lmax)
  have h' : ((St.fam1 x0 V w Lmax ∪ crankFam2 St x0 V w Lmax).card : ℝ) ≤
      (St.fam1 x0 V w Lmax).card + (crankFam2 St x0 V w Lmax).card := by exact_mod_cast this
  linarith [St.fam1_card x0 V w Lmax W hW, crank_fam2_card hβ St hc x0 V w Lmax W hW]

/-- Paper: c:rank-character (proof) with c:ray-tori. On the common torus the reading of each
shifted input is constant off at most `H^C` affine hyperplanes, `H = β^w`, uniformly in the
class, the shift, the frequency `θ_j`, the denominator `M` and the coefficient vectors with
bounded entries. -/
theorem crank_phi_piecewise (hP : IsPisot β) (St : CTermSetup β M) (hc : 0 < St.c)
    (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (Csize Amax : ℝ) (hAmax : 0 ≤ Amax) :
    ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (a : Fin (dimP β) → ℤ)
      (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * St.R w)) →
      ∀ (A : Fin St.s → ℤ), (∀ l, |(A l : ℝ)| ≤ Amax) →
      ∀ (M' : ℕ) (vu vj : ℤ) (θj : ℝ),
        CTermPiecewise (fun t => crankPhi St m bstar w θj (cTermTorusPt a U M' vu vj A t))
          ((β ^ w) ^ C) := by
  have hβ : 1 < β := hP.2.1
  have hd : 1 ≤ dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  obtain ⟨A₀, hA₀1, hA₀⟩ := Amul_iterate_abs_le (β := β)
  set K0 : ℝ := ((St.s * (dimP β - 1) : ℕ) : ℝ) * (St.D0 * (|Csize| * Amax)) with hK0
  set G : ℝ := A₀ * β ^ 2 with hG
  have hG1 : 1 ≤ G := by
    rw [hG]; have : 1 ≤ β ^ 2 := one_le_pow₀ hβ.le; nlinarith
  have hK00 : 0 ≤ K0 := by positivity
  obtain ⟨C, hC⟩ := cterm_card_bound hβ (dimP β) (⌈St.c⌉₊ + 1) (cTermA3 β St.s) ⌊β⌋₊ hd hG1
    hK00
  refine ⟨C, fun w hw a U hUb A hAb M' vu vj θj => ?_⟩
  set x0 : Fin (dimP β) → ℝ := fun k => (a k : ℝ) * (vu : ℝ) / M' +
    (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * (vj : ℝ) / M' with hx0
  set Vv : Fin (dimP β) → (Fin St.s × Fin (dimP β - 1)) → ℝ :=
    fun k lp => (U k lp.2 : ℝ) * (A lp.1 : ℝ) with hVv
  have hx : ∀ θ, cTermTorusPt a U M' vu vj A θ = ctermXa x0 Vv θ := fun θ => rfl
  simp only [hx]
  set Vmax : ℝ := |Csize| * β ^ (2 * St.R w) * Amax with hVmax
  have hVb : ∀ k i, |Vv k i| ≤ Vmax := by
    intro k i
    rw [hVv, hVmax]
    simp only
    rw [abs_mul]
    have h1 : |(U k i.2 : ℝ)| ≤ |Csize| * β ^ (2 * St.R w) :=
      (hUb k i.2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    exact mul_le_mul h1 (hAb i.1) (abs_nonneg _) (by positivity)
  set W : ℝ := (Fintype.card (Fin St.s × Fin (dimP β - 1)) : ℝ) *
    (St.D0 * (A₀ ^ St.R w * Vmax)) with hW
  have hWeq : W = K0 * G ^ ((cTermA3 β St.s + 1) * w) := by
    rw [hW, hK0, hG, hVmax, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hR : St.R w = (cTermA3 β St.s + 1) * w := rfl
    rw [hR, mul_pow, ← pow_mul]
    push_cast
    ring
  refine cterm_piecewise_of_signs _ (crankFam St x0 Vv w (cTermA3 β St.s * w + w + 1)) _ ?_
    fun θ hθ θ' hθ' hs => crank_phi_signs hβ St hc m bstar w θj x0 Vv hθ hθ' hs
  refine (crank_fam_card hβ St hc x0 Vv w _ W
    fun l _ k => St.bw_le hA₀1 hA₀ Vv Vmax hVb w l k).trans ?_
  rw [hWeq]
  have := hC w hw
  push_cast at this ⊢
  exact this

end GelfondSarnak.PisotNumeration
