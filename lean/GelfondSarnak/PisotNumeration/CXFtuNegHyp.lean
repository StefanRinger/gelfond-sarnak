import GelfondSarnak.PisotNumeration.CXFtuNegTab
import GelfondSarnak.PisotNumeration.CTermRayTori

/-!
# Lemma `c:ray-tori` through the finite negative band

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
"On each class … with the negative data fixed, the table is constant off `≤ H^{C₀}` affine
hyperplanes in the common torus parameter … The central band now reaches the negative places
down to `−(A₄+1)w`."

Along an affine family `x(θ) = x₀ + ∑ θ_ι V_ι` the consistent negative table is determined by
the signs of

* the box hyperplanes at the levels `l < L_max` (as for the positive tables), and
* the remainder hyperplanes `r_{l,e}(θ) − q` for the digit cuts `q` of the larger depth
  `L_max + (A₄+1)w + |ρ|` and `q ∈ {0, 1}`.

`cxftu_negTab_piecewise` is the resulting hyperplane statement with `H^C` hyperplanes.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

variable {ι : Type} [Fintype ι]

namespace CTermSetup

variable (St : CTermSetup β M)

/-- The remainder hyperplanes with digit cuts of depth `Dp` at all levels `l < L_max`. -/
def cxftuFam2 (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax Dp : ℕ) :
    Finset ((ι → ℝ) × ℝ) :=
  (range Lmax).biUnion fun l => (St.famE x0 V w l).biUnion fun e =>
    (cTermCuts β Dp ∪ {0, 1}).image fun q => (St.rw' V w l, St.rc x0 w l e - q)

/-- The arrangement of the negative table. -/
def cxftuFam (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax Dp : ℕ) :
    Finset ((ι → ℝ) × ℝ) :=
  St.fam1 x0 V w Lmax ∪ St.cxftuFam2 x0 V w Lmax Dp

theorem cxftu_fam2_card (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax Dp : ℕ)
    (W : ℝ) (hW : ∀ l < Lmax, ∀ k, ∑ i, |St.bw V w l k i| ≤ W) :
    ((St.cxftuFam2 x0 V w Lmax Dp).card : ℝ) ≤
      Lmax * ((2 * W + 7) ^ dimP β * ((⌊β⌋₊ + 3 : ℝ) ^ Dp + 1)) := by
  unfold cxftuFam2
  have h1 : ((((range Lmax).biUnion fun l => (St.famE x0 V w l).biUnion fun e =>
      (cTermCuts β Dp ∪ {0, 1}).image fun q =>
        (St.rw' V w l, St.rc x0 w l e - q)).card : ℕ) : ℝ) ≤
      ∑ l ∈ range Lmax, ∑ _e ∈ St.famE x0 V w l, (((cTermCuts β Dp ∪ {0, 1}).card : ℕ) : ℝ) := by
    exact_mod_cast card_biUnion_le.trans (Finset.sum_le_sum fun l _ =>
      card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_image_le))
  refine h1.trans ?_
  have hcut : (((cTermCuts β Dp ∪ {0, 1}).card : ℕ) : ℝ) ≤ (⌊β⌋₊ + 3 : ℝ) ^ Dp + 1 := by
    have hu := Finset.card_union_le (cTermCuts β Dp) ({0, 1} : Finset ℝ)
    have h2 : (({0, 1} : Finset ℝ).card) ≤ 2 := Finset.card_le_two
    have hc := cterm_cuts_card β Dp
    have : (cTermCuts β Dp ∪ {0, 1}).card ≤ (⌊β⌋₊ + 3) ^ Dp + 1 := by omega
    exact_mod_cast this
  calc _ ≤ ∑ _l ∈ range Lmax, (2 * W + 7) ^ dimP β * ((⌊β⌋₊ + 3 : ℝ) ^ Dp + 1) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' := Finset.mem_range.1 hl
        rw [Finset.sum_const, nsmul_eq_mul]
        have hE : ((St.famE x0 V w l).card : ℝ) ≤ (2 * W + 7) ^ dimP β := by
          unfold famE
          rw [Fintype.card_piFinset]
          push_cast
          calc _ ≤ ∏ _k : Fin (dimP β), (2 * W + 7) :=
                Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ =>
                  (cterm_window_card _ _).trans (by linarith [hW l hl' k])
            _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h0 : (0 : ℝ) ≤ ((St.famE x0 V w l).card : ℝ) := by positivity
        calc _ ≤ ((St.famE x0 V w l).card : ℝ) * ((⌊β⌋₊ + 3 : ℝ) ^ Dp + 1) :=
              mul_le_mul_of_nonneg_left hcut h0
          _ ≤ _ := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

open Classical in
/-- Paper: c:full-automata (quantitative evaluation), with c:ray-tori (proof): points of the
cube with the same sign pattern on the arrangement have the same consistent negative table. -/
theorem cxftu_negTab_signs (hβ : 1 < β) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) (_hw : 1 ≤ w) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) {θ θ' : ι → ℝ} (hθ : θ ∈ cTermCube ι) (hθ' : θ' ∈ cTermCube ι)
    (hs : ∀ p ∈ St.cxftuFam x0 V w (cTermA3 β St.s * w + w + 1)
        (cTermA3 β St.s * w + w + 1 + cxftuDepth St A₄ w),
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ')) :
    cxftuNegTab St rad o A₄ w cls δ s (ctermXa x0 V θ) =
      cxftuNegTab St rad o A₄ w cls δ s (ctermXa x0 V θ') := by
  set Lmax := cTermA3 β St.s * w + w + 1 with hLmax
  set Dp := cTermA3 β St.s * w + w + 1 + cxftuDepth St A₄ w with hDp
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
    rw [marker_iff, marker_iff]
    exact forall_congr' fun k => (hbox l hl k).2
  have hbv : ∀ l < Lmax, boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ)) =
      boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ')) := by
    intro l hl
    funext k
    unfold boxVec
    rw [box_coord, box_coord]
    exact (hbox l hl k).1
  have hupb : ∀ l ∈ cTermUpperBand β St.B.J₀ St.s w, l < Lmax := by
    intro l hl
    unfold cTermUpperBand at hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    omega
  have hU : St.upperSet w (ctermXa x0 V θ') = St.upperSet w (ctermXa x0 V θ) := by
    unfold upperSet
    exact (Finset.filter_congr fun l hl => hmk l (hupb l hl)).symm
  -- the remainder hyperplanes at an upper marker
  have hrem : ∀ l ∈ St.upperSet w (ctermXa x0 V θ), ∀ q ∈ cTermCuts β Dp ∪ {0, 1},
      SignType.sign (St.chartR w l (ctermXa x0 V θ) - q) =
        SignType.sign (St.chartR w l (ctermXa x0 V θ') - q) := by
    intro l hl q hq
    have hlL := hupb l (Finset.mem_filter.1 hl).1
    set e := boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ)) with he
    have he' : boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ')) = e := (hbv l hlL).symm
    have heE : e ∈ St.famE x0 V w l := by
      rw [famE, Fintype.mem_piFinset]
      intro k
      rw [he]
      unfold boxVec
      rw [box_coord]
      exact cterm_round_mem_window _ _ hθ
    have hp := hs (St.rw' V w l, St.rc x0 w l e - q)
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hlL,
        Finset.mem_biUnion.2 ⟨e, heE, Finset.mem_image.2 ⟨q, hq, rfl⟩⟩⟩))
    rw [chartR_aff, chartR_aff, ← he, he']
    convert hp using 2 <;> simp only [cTermAff] <;> ring
  unfold cxftuNegTab
  by_cases hup : (St.upperSet w (ctermXa x0 V θ)).Nonempty
  swap
  · rw [dif_neg hup, dif_neg (by rw [hU]; exact hup)]
  have hup' : (St.upperSet w (ctermXa x0 V θ')).Nonempty := by rw [hU]; exact hup
  rw [dif_pos hup, dif_pos hup']
  have hmin : (St.upperSet w (ctermXa x0 V θ')).min' hup' =
      (St.upperSet w (ctermXa x0 V θ)).min' hup := cterm_min'_congr hU hup' hup
  have hl := Finset.min'_mem _ hup
  have hlL : (St.upperSet w (ctermXa x0 V θ)).min' hup < Lmax :=
    hupb _ (Finset.mem_filter.1 hl).1
  rw [hmin]
  set l := (St.upperSet w (ctermXa x0 V θ)).min' hup with hldef
  have h0 := cterm_sign_eq_nonneg (hrem l hl 0 (by simp))
  have h1 := cterm_sign_eq_neg (hrem l hl 1 (by simp))
  simp only [sub_zero] at h0
  have hc_iff : (0 ≤ St.chartR w l (ctermXa x0 V θ) ∧ St.chartR w l (ctermXa x0 V θ) < 1) ↔
      (0 ≤ St.chartR w l (ctermXa x0 V θ') ∧ St.chartR w l (ctermXa x0 V θ') < 1) := by
    rw [h0]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h; linarith [h1.1 (by linarith)]
    · intro h; linarith [h1.2 (by linarith)]
  by_cases hc : 0 ≤ St.chartR w l (ctermXa x0 V θ) ∧ St.chartR w l (ctermXa x0 V θ) < 1
  swap
  · rw [if_neg hc, if_neg (fun h => hc (hc_iff.2 h))]
  have hc' := hc_iff.1 hc
  rw [if_pos hc, if_pos hc']
  refine (cxftu_negTab_congr St rad o A₄ w cls δ s hU hup ?_ ?_).symm
  · intro i hi
    refine (cterm_digit_cuts hβ Dp _ _ hc.1 hc.2 hc'.1 hc'.2 (fun q hq => ?_) i
      (by omega)).symm
    have := cterm_sign_eq_nonneg (hrem l hl q (Finset.mem_union_left _ hq))
    constructor
    · intro h; linarith [this.1 (by linarith)]
    · intro h; linarith [this.2 (by linarith)]
  · exact (hbv l hlL).symm

end CTermSetup

/-- Paper: c:full-automata (quantitative evaluation): Lemma `c:ray-tori` through the finite
negative band. The consistent negative table, pulled back to the common torus of the negative
frame (`c = 1`), is constant off at most `H^C` affine hyperplanes, `H = β^w`, for a fixed `C`
(independent of `w`, the class, the shift, the residue `cls`, the deep data and the state). -/
theorem cxftu_negTab_piecewise (hP : IsPisot β) (Cβc : ℕ) (Csize : ℝ)
    (hbound : ∀ D R : ℕ, 0 < D → ∀ (a : Fin (dimP β) → ℤ)
      (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k, physPoint β (-((1 / 1) / ((D : ℝ) * β ^ R))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (Cβc * D * cTermNβ β ^ R : ℕ)) →
      ∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R))
    (St : CTermSetup β M) (P : Polynomial ℚ) (hPint : IntegerValued P) (hdeg : P.natDegree = St.s)
    (rad : S → S) (o : S → ℝ → ℂ) (A₄ : ℕ) :
    ∃ C : ℝ, ∀ (w : ℕ), 1 ≤ w → ∀ (a : Fin (dimP β) → ℤ)
      (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k, physPoint β (-((1 / 1) / ((St.D0 : ℝ) * β ^ (St.R w)))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) /
          (Cβc * St.D0 * cTermNβ β ^ (St.R w) : ℕ)) →
      ∀ (A : Fin St.s → ℤ), (∀ n : ℕ, ((St.s.factorial : ℕ) : ℚ) *
          (P.eval (n : ℚ) - P.eval 0) = ∑ l : Fin St.s, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) →
        ∀ (b : ℤ) (u cls : ℕ) (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (q : S),
          CTermPiecewise (fun θ => cxftuNegTab St rad o A₄ w cls δ q
            (cTermTorusPt a U (Cβc * St.D0 * cTermNβ β ^ (St.R w)) (intEval P u + b)
              (intEval P 0 + b) A θ)) ((β ^ w) ^ C) := by
  have hβ : 1 < β := hP.2.1
  have hd : 1 ≤ dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  obtain ⟨A₀, hA₀1, hA₀⟩ := Amul_iterate_abs_le (β := β)
  obtain ⟨Q, -, -, hQ⟩ := cterm_shift_coeffs P hPint 0
  set Amax : ℝ := ∑ l ∈ range St.s, |((Q.coeff (l + 1) : ℤ) : ℝ)| with hAmax
  set K0 : ℝ := ((St.s * (dimP β - 1) : ℕ) : ℝ) * (St.D0 * (|Csize| * Amax)) with hK0
  set G : ℝ := A₀ * β ^ 2 with hG
  have hG1 : 1 ≤ G := by
    rw [hG]; have : 1 ≤ β ^ 2 := one_le_pow₀ hβ.le; nlinarith
  have hK00 : 0 ≤ K0 := by positivity
  set ρl := (cTermRho St.Fr).length with hρl
  set A3' := cTermA3 β St.s + A₄ + 1 + ρl with hA3'
  obtain ⟨C, hC⟩ := cterm_card_bound hβ (dimP β) 0 A3' ⌊β⌋₊ hd hG1 hK00
  refine ⟨C, fun w hw a U hrep A hA b u cls δ q => ?_⟩
  have hQ' : ∀ n : ℕ, ((St.s.factorial : ℕ) : ℚ) * (P.eval (n : ℚ) - P.eval 0) =
      ∑ l : Fin St.s, ((Q.coeff ((l : ℕ) + 1) : ℤ) : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) := by
    intro n
    have h := hQ n
    rw [Fin.sum_univ_eq_sum_range (fun i => ((Q.coeff (i + 1) : ℤ) : ℚ) * (n : ℚ) ^ (i + 1)),
      hdeg] at h
    rw [Fin.sum_univ_eq_sum_range (fun i => ((Q.coeff (i + 1) : ℤ) : ℚ) * (n : ℚ) ^ (i + 1))]
    simpa using h
  have hAeq := cterm_coeffs_unique A (fun l => Q.coeff ((l : ℕ) + 1))
    (fun n => (hA n).symm.trans (hQ' n))
  have hAb : ∀ l : Fin St.s, |(A l : ℝ)| ≤ Amax := by
    intro l
    rw [hAeq]
    exact Finset.single_le_sum (f := fun l : ℕ => |((Q.coeff (l + 1) : ℤ) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 l.2)
  have hD0 : 0 < St.D0 := St.Fr.D0_pos (Nat.succ_pos _)
  have hUb := hbound St.D0 (St.R w) hD0 a U hrep
  set M' : ℕ := Cβc * St.D0 * cTermNβ β ^ (St.R w)
  set x0 : Fin (dimP β) → ℝ := fun k => (a k : ℝ) * ((intEval P u + b : ℤ) : ℝ) / M' +
    (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * ((intEval P 0 + b : ℤ) : ℝ) / M' with hx0
  set Vv : Fin (dimP β) → (Fin St.s × Fin (dimP β - 1)) → ℝ :=
    fun k lp => (U k lp.2 : ℝ) * (A lp.1 : ℝ) with hVv
  have hx : ∀ θ, cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ =
      ctermXa x0 Vv θ := fun θ => rfl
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
  have hW0 : 0 ≤ W := by
    have : 0 ≤ A₀ := by linarith
    positivity
  have hWeq : W = K0 * G ^ ((cTermA3 β St.s + 1) * w) := by
    rw [hW, hK0, hG, hVmax, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hR : St.R w = (cTermA3 β St.s + 1) * w := rfl
    rw [hR, mul_pow, ← pow_mul]
    push_cast
    ring
  set Lmax := cTermA3 β St.s * w + w + 1 with hLmax
  set Dp := cTermA3 β St.s * w + w + 1 + cxftuDepth St A₄ w with hDp
  refine cterm_piecewise_of_signs _ (St.cxftuFam x0 Vv w Lmax Dp) _ ?_
    fun θ hθ θ' hθ' hs => St.cxftu_negTab_signs hβ rad o A₄ w cls δ q hw x0 Vv hθ hθ' hs
  have hbw : ∀ l < Lmax, ∀ k, ∑ i, |St.bw Vv w l k i| ≤ W :=
    fun l _ k => St.bw_le hA₀1 hA₀ Vv Vmax hVb w l k
  have hcard : ((St.cxftuFam x0 Vv w Lmax Dp).card : ℝ) ≤
      Lmax * (dimP β * (4 * (2 * W + 7))) +
        Lmax * ((2 * W + 7) ^ dimP β * ((⌊β⌋₊ + 3 : ℝ) ^ Dp + 1)) := by
    unfold CTermSetup.cxftuFam
    have := Finset.card_union_le (St.fam1 x0 Vv w Lmax) (St.cxftuFam2 x0 Vv w Lmax Dp)
    have h' : ((St.fam1 x0 Vv w Lmax ∪ St.cxftuFam2 x0 Vv w Lmax Dp).card : ℝ) ≤
        (St.fam1 x0 Vv w Lmax).card + (St.cxftuFam2 x0 Vv w Lmax Dp).card := by
      exact_mod_cast this
    linarith [St.fam1_card x0 Vv w Lmax W hbw, St.cxftu_fam2_card x0 Vv w Lmax Dp W hbw]
  refine hcard.trans (le_trans ?_ (hC w hw))
  -- comparison with the bound at the larger band index `A₃' = A₃ + A₄ + 1 + |ρ|`
  set L2 := A3' * w + w + 1 with hL2
  set W' := K0 * G ^ ((A3' + 1) * w) with hW'
  have hLL : (Lmax : ℝ) ≤ (L2 : ℝ) := by
    have : Lmax ≤ L2 := by
      rw [hLmax, hL2, hA3']
      nlinarith
    exact_mod_cast this
  have hDL : Dp ≤ L2 := by
    rw [hDp, hL2, hA3']
    unfold cxftuDepth
    rw [← hρl]
    nlinarith
  have hWW : W ≤ W' := by
    rw [hWeq, hW']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG1 (by rw [hA3']; nlinarith)) hK00
  have hb3 : (1 : ℝ) ≤ (⌊β⌋₊ + 3 : ℝ) := by
    have := (⌊β⌋₊).cast_nonneg (α := ℝ); linarith
  have hpowD : (⌊β⌋₊ + 3 : ℝ) ^ Dp + 1 ≤ ((0 : ℕ) + 1 : ℝ) * ((⌊β⌋₊ + 3 : ℝ) ^ L2 + 2) := by
    have := pow_le_pow_right₀ hb3 hDL
    push_cast
    linarith
  have hd0 : (0 : ℝ) ≤ dimP β := Nat.cast_nonneg _
  have hW70 : 0 ≤ 2 * W + 7 := by linarith
  have hL0 : (0 : ℝ) ≤ Lmax := Nat.cast_nonneg _
  have t1 : (Lmax : ℝ) * (dimP β * (4 * (2 * W + 7))) ≤ (L2 : ℝ) * (dimP β * (4 * (2 * W' + 7))) :=
    mul_le_mul hLL (mul_le_mul_of_nonneg_left (by linarith) hd0) (by positivity) (by positivity)
  have t2 : (Lmax : ℝ) * ((2 * W + 7) ^ dimP β * ((⌊β⌋₊ + 3 : ℝ) ^ Dp + 1)) ≤
      (L2 : ℝ) * ((2 * W' + 7) ^ dimP β * (((0 : ℕ) + 1 : ℝ) * ((⌊β⌋₊ + 3 : ℝ) ^ L2 + 2))) := by
    refine mul_le_mul hLL (mul_le_mul (pow_le_pow_left₀ hW70 (by linarith) _) hpowD
      (by positivity) (by positivity)) (by positivity) (by positivity)
  have e : ((A3' * w + w + 1 : ℕ) : ℝ) = (L2 : ℝ) := rfl
  push_cast at t1 t2 ⊢
  rw [hW'] at t1 t2
  linarith

end GelfondSarnak.PisotNumeration
