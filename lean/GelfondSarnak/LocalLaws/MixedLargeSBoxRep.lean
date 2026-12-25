import GelfondSarnak.LocalLaws.MixedLargeSParams
import GelfondSarnak.LocalLaws.MixedLargeSRep
import GelfondSarnak.PisotNumeration.COstSBoxRep
import GelfondSarnak.PisotNumeration.CCharBox

/-!
# The local representation of case Z in one box

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z, "These
replacements and exclusions are made before adaptive translations" (as in the proof of
`c:ostrowski-sampling`): given the weighted translation with step `B_p D_0 u` and the tests of
case Z on the data measure of the retained points of a box `[A₀, A₀ + L)`, the normalized sum of
the actual summands has the local representation `MixedCharLocalRepZ` with error
`e₀ + 2 #(Zeckendorf grid-bad points)/Y + W_max #(high-word changes)/Y`. The ordinary readout is
exact (no grid-bad points) as long as all values are below `Q_a^{M_a}`.

Modelled on `PisotNumeration.COst.costs_box_rep` (file `PisotNumeration/COstSBoxRep.lean`).

* `mixedsSh`, `mixedsShF`: the data shape (`MixedZShape`) and the frame shape (`COstLShape` with
  the height budget `L_*`) of case Z; `mixedsPPost`: the polynomial data of the frame shape as
  data of the data shape;
* `mixedsAct`: the actual summand of the copies; `mixeds_Gt_eq_act`: off the Zeckendorf grid-bad
  points and below `Q_a^{M_a}` the grid summand is the actual summand;
* `mixeds_box_rep`: the representation in one box.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ## The shapes -/

theorem mixeds_upsilon (s : ℕ) (hs : 1 ≤ s) :
    0 < min (1 / 10 : ℝ) (costsKappa s / 8) ∧ min (1 / 10 : ℝ) (costsKappa s / 8) ≤ 1 / 10 :=
  ⟨lt_min (by norm_num) (by have := costsKappa_pos hs; positivity), min_le_left _ _⟩

theorem mixedsLstar_gt (r s : ℕ) : 2 < mixedsLstar r s := by
  have := mixedsLstar_ge r s; linarith

/-- The data shape of case Z (constants `mixedsCS`). -/
abbrev mixedsSh (s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ)
    (zc : Finset (Fin nS)) (jstar : Fin nS) (r : ℕ) (q : Fin r → ℕ) : MixedZShape :=
  mixedZShapeOf s hs ng hng nS zc jstar (mixedsCS r s hs q)

/-- The frame shape of case Z: the `COst` shape with the height budget `L_*`. -/
abbrev mixedsShF (s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ)
    (jstar : Fin nS) (r : ℕ) : COstLShape :=
  costsShape s hs ng hng nS jstar (min (1 / 10) (costsKappa s / 8)) (mixedsLstar r s) 1 20
    (mixeds_upsilon s hs) (mixedsLstar_gt r s)

/-- The polynomial data of the frame shape as data of the data shape. -/
def mixedsPPost {s : ℕ} {hs : 1 ≤ s} {ng : ℕ} {hng : ng = 1 ∨ ng = 2} {nS : ℕ} {jstar : Fin nS}
    {r : ℕ} (zc : Finset (Fin nS)) (q : Fin r → ℕ)
    (pp : COstSPoly (mixedsShF s hs ng hng nS jstar r)) :
    COstSPoly (mixedsSh s hs ng hng nS zc jstar r q).ost where
  cf := pp.cf
  Bp := pp.Bp
  Bp_pos := pp.Bp_pos
  lead_ne := pp.lead_ne
  jj := pp.jj
  bsh := pp.bsh
  mm := pp.mm
  mm_ne := pp.mm_ne

/-- The frame of case Z. -/
abbrev mixedsFr (s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ)
    (jstar : Fin nS) (r : ℕ) (q : Fin r → ℕ) (ε N : ℝ)
    (hne : 0 < costlUpperCount (mixedsShF s hs ng hng nS jstar r) ε) :
    MixedFrame ng (r + 1) :=
  mixedsFrame (mixedsShF s hs ng hng nS jstar r) r q (mixedsLstar r s) ε N hne

theorem mixeds_distZ_sign {ng : ℕ} (i : Fin ng) (x : ℝ) : distZ (ccharSign i * x) = distZ x := by
  unfold ccharSign
  split_ifs
  · rw [one_mul]
  · rw [neg_one_mul, cchar_distZ_neg]

/-! ## The actual summand -/

section act

variable {sh : COstLShape} (pp : COstSPoly sh) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
  (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (ε N : ℝ) (D : Polynomial ℝ)

/-- The actual summand of the copies: the `COst` summand of the Zeckendorf frequencies times
the ordinary digit characters `e(± ∑_j ∑_a α'_{a,j} s_{q_a}(V_ij))`. -/
def mixedsAct (n : ℤ) : ℂ :=
  costsAct mixedZeckA pp (mixedsThZ Sz θ) D n *
    ∏ i, GelfondSarnak.e (ccharSign i *
      ∑ j, ∑ a, mixedsAlO S α a (pp.jj j) * (ordZ (q a) (costsVN pp i j n : ℤ) : ℝ))

/-- Paper: `cllt:mixed-translation`, "the exact readout": off the Zeckendorf grid-bad points
and for values below `Q_a^{M_a}` the grid summand is the actual summand. -/
theorem mixeds_Gt_eq_act {R : ℕ} (hR : 0 < R) (Jt : ℕ) (hq : ∀ a, 2 ≤ q a)
    (hW : ∀ a, 1 ≤ mixedsOW (q a) ε N)
    (hHM : ∀ a, mixedsOH (q a) ε N ≤ mixedsOM (q a) sh.Lstar ε N)
    (hQ : ((1 : ℕ) : ℝ) + 1 < costlQ ε N) (hH : 1 ≤ costlH ε) (hHJ : costlH ε ≤ Jt)
    (hJ : Jt ≤ costlH ε + costlUpperCount sh ε)
    (n : ℤ) (hVN : ∀ i j, ((costsVN pp i j n : ℕ) : ℝ) = costsVR pp i j n)
    (hgood : ∀ i j (k : Fin (costlUpperCount sh ε)), costlH ε + 1 + (k : ℕ) ≤ Jt →
      ((costsVN pp i j n : ℕ) : ℝ) • bvec mixedZeckA (costlh mixedZeckA ε N (costlH ε + 1 + k)) ∉
        costlNearB mixedZeckA (costlh mixedZeckA ε N (costlH ε + k))
          (costlh mixedZeckA ε N (costlH ε + 1 + k)) (1 / R))
    (hlt : ∀ i j a, ((costsVN pp i j n : ℕ) : ℤ) <
      ((mixedsOQ (q a) ε N : ℕ) : ℤ) ^ mixedsOM (q a) sh.Lstar ε N) :
    mixedsGt pp q Sz S θ α ε N D hR Jt n = mixedsAct pp q Sz S θ α D n := by
  unfold mixedsGt mixedsAct
  rw [costs_Gt_eq_act mixedZeckA pp ε N _ D hR Jt mixedZeckA_bounded hQ hH hHJ hJ n hVN hgood]
  congr 1
  refine mixeds_omega_eq pp q S α ε N hq hW hHM n (fun i j => (costsVN pp i j n : ℤ)) ?_
    (fun i j => Nat.cast_nonneg _) hlt
  intro i j
  rw [← hVN i j]
  push_cast
  rfl

end act

/-! ## The representation in one box -/

open Classical in
/-- Paper: `cllt:mixed-translation`, case Z: the local representation in one box. -/
theorem mixeds_box_rep {s : ℕ} {hs : 1 ≤ s} {ng : ℕ} {hng : ng = 1 ∨ ng = 2} {nS : ℕ}
    {zc : Finset (Fin nS)} {jstar : Fin nS} {r : ℕ} (q : Fin r → ℕ) {ε N : ℝ} {k : ℕ}
    (pp : COstSPoly (mixedsShF s hs ng hng nS jstar r)) (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ)
    (hzc : ∀ j, j ∈ insert jstar zc ↔ pp.jj j ∈ Sz)
    (hq : ∀ a, 2 ≤ q a) (hW : ∀ a, 1 ≤ mixedsOW (q a) ε N)
    (hHM : ∀ a, mixedsOH (q a) ε N ≤ mixedsOM (q a) (mixedsLstar r s) ε N)
    (hQ : ((1 : ℕ) : ℝ) + 1 < costlQ ε N) (hH : 1 ≤ costlH ε) {Jt : ℕ} (hHJ : costlH ε ≤ Jt)
    (hJ : Jt ≤ costlH ε + costlUpperCount (mixedsShF s hs ng hng nS jstar r) ε)
    (hne : 0 < costlUpperCount (mixedsShF s hs ng hng nS jstar r) ε)
    (hfr : MixedFrameOK (mixedsFr s hs ng hng nS jstar r q ε N hne) N (costlQ ε N) ε
      (mixedsCS r s hs q).C₀ (mixedsCS r s hs q).CA (mixedsCS r s hs q).cgrid
      (mixedsCS r s hs q).Lb)
    {Y : ℝ} (hY : 0 ≤ Y) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hyp : MixedLocalHypZ (mixedsSh s hs ng hng nS zc jstar r q)
      (mixedsFr s hs ng hng nS jstar r q ε N hne) ε N
      (mixedsData mixedZeckA (mixedsPPost zc q pp) (csmp3Jg A₀ L bad) U Y hY w hw
        (mixedsD0 q ε N) (mixedsD0_pos hq ε N)))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) (pp.Bp * mixedsD0 q ε N) (w (A₀ + n)) F
            (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈costlQ ε N ^ (5 : ℕ)⌉₊)
    (hVN : ∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z)
    (hlt : ∀ n < L, ∀ i j a, ((costsVN pp i j (A₀ + n) : ℕ) : ℤ) <
      ((mixedsOQ (q a) ε N : ℕ) : ℤ) ^ mixedsOM (q a) (mixedsLstar r s) ε N)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat = mixedsAct pp q Sz S θ α Q₀ (A₀ + n)) :
    MixedCharLocalRepZ (mixedsSh s hs ng hng nS zc jstar r q) ε N k (θ (pp.jj jstar)) Y G
      ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter (fun n : ℕ =>
          costsGridBad mixedZeckA pp ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => costsTermChange mixedZeckA pp
          (costlh mixedZeckA ε N Jt)
          (⌊N ^ 2⌋₊ + pp.Bp * mixedsD0 q ε N * U * costlT ε N) (A₀ + n))).card : ℝ) / Y) := by
  set D₀ := mixedsD0 q ε N with hD₀
  set R := ⌈costlQ ε N ^ (5 : ℕ)⌉₊ with hRd
  set wmax := ⌊N ^ 2⌋₊ + pp.Bp * D₀ * U * costlT ε N with hwmax
  have hmono : Monotone (costlh mixedZeckA ε N) :=
    (costs_h_strictMono mixedZeckA_bounded hQ).monotone
  set Gt : ℤ → ℂ := fun z => mixedsGt pp q Sz S θ α ε N Q₀ hR Jt z with hGtd
  have hGt : ∀ z, ‖Gt z‖ ≤ 1 := fun z => mixedsGt_norm pp q Sz S θ α ε N Q₀ hR Jt hmono hH z
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ =>
    costsTermChange mixedZeckA pp (costlh mixedZeckA ε N Jt) wmax (A₀ + n))).image
      (fun n : ℕ => A₀ + n) with hE
  set F : Fin ng → Fin nS → COstLFactors := fun i j =>
    costsLower (ccharSign i * mixedsThZ Sz θ (pp.jj j)) with hF
  have hθ : mixedsThZ Sz θ (pp.jj jstar) = θ (pp.jj jstar) := by
    unfold mixedsThZ
    rw [if_pos ((hzc jstar).mp (Finset.mem_insert_self _ _))]
  have hFθ : distZ (F (mixedsSh s hs ng hng nS zc jstar r q).g₀ (mixedsSh s hs ng hng nS zc jstar r q).jstar).θ = distZ (θ (pp.jj jstar)) := by
    show distZ (ccharSign (mixedsSh s hs ng hng nS zc jstar r q).g₀ * mixedsThZ Sz θ (pp.jj jstar)) = _
    rw [mixeds_distZ_sign, hθ]
  have hlow : mixedsLow pp q Sz S θ α ε N = mixedZLower (mixedsSh s hs ng hng nS zc jstar r q) ε N F (mixedsOLower pp q S α ε N) := by
    funext i j v
    rw [mixeds_lower_eq pp q Sz S θ α ε N (insert jstar zc) hzc hmono hH i j v]
    rfl
  have hf : MixedUpperOK (mixedsFr s hs ng hng nS jstar r q ε N hne)
      (mixedsUpF pp q Sz S θ α ε N hR Jt) := by
    intro b j
    rcases b with b | b
    · exact ⟨costsFup_grid mixedZeckA ε N hR Jt _ _, costsFup_norm mixedZeckA ε N hR Jt _ _⟩
    · exact ⟨mixedsOUpF_grid pp q S α ε N b j, mixedsOUpF_norm pp q S α ε N b j⟩
  have hcore := mixeds_rep_core (sh := (mixedsSh s hs ng hng nS zc jstar r q)) (k := k) (ϑ := θ (pp.jj jstar)) hY
    (mixedsPPost zc q pp) A₀ hA₀ L bad E U w hw hWmax D₀ (mixedsD0_pos hq ε N)
    (mixedsFr s hs ng hng nS jstar r q ε N hne) hfr hyp Gt hGt (htr Gt hGt)
    (fun y => costsTermC mixedZeckA pp ε N (mixedsThZ Sz θ) Jt y)
    (fun y => costsTermC_norm mixedZeckA pp ε N _ Jt y)
    (fun y u => csmp4Twist Q₀ ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ)
      ((pp.Bp * (D₀ * u) : ℕ) : ℝ))
    (fun y u => (csmp4_twist_degree _ _ _ _ _).trans hQ₀)
    (mixedsUpF pp q Sz S θ α ε N hR Jt) hf F (fun i j => mixeds_costsLower_bounded _) hFθ
    (mixedsOLower pp q S α ε N) (fun i j v => mixedsOLower_norm pp q S α ε N i j v)
    (fun y u => mixeds_OLower_const pp q S α ε N y u (costlT ε N)) ?_ G hG
  · refine mixeds_rep_mono hcore ?_
    have h1 : ((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card ≤
        ((Finset.range L).filter
          (fun n : ℕ => costsGridBad mixedZeckA pp ε N R Jt (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_contra hgb
      apply hn.2
      have hnL := Finset.mem_range.mp hn.1
      rw [hGact n hnL]
      symm
      refine mixeds_Gt_eq_act pp q Sz S θ α ε N Q₀ hR Jt hq hW hHM hQ hH hHJ hJ _
        (fun i j => hVN i j _ (by omega)) ?_ (hlt n hnL)
      intro i j kk hkk hin
      exact hgb ⟨i, j, kk, hkk, hin⟩
    have h2 : ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card ≤
        ((Finset.range L).filter (fun n : ℕ => costsTermChange mixedZeckA pp
          (costlh mixedZeckA ε N Jt) wmax (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      obtain ⟨n', hn', he⟩ := Finset.mem_image.mp hn.2
      rw [Finset.mem_filter] at hn'
      have : n' = n := by omega
      rw [← this]
      exact hn'.2
    have h1' : (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) ≤ (((Finset.range L).filter
          (fun n : ℕ => costsGridBad mixedZeckA pp ε N R Jt (A₀ + n))).card : ℝ) := by
      exact_mod_cast h1
    have h2' : (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) ≤
        (((Finset.range L).filter (fun n : ℕ => costsTermChange mixedZeckA pp
          (costlh mixedZeckA ε N Jt) wmax (A₀ + n))).card : ℝ) := by exact_mod_cast h2
    have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
    have e1 : 2 * (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) / Y ≤ 2 * (((Finset.range L).filter
          (fun n : ℕ => costsGridBad mixedZeckA pp ε N R Jt (A₀ + n))).card : ℝ) / Y := by
      gcongr
    have e2 : Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y ≤
        Wmax * (((Finset.range L).filter (fun n : ℕ => costsTermChange mixedZeckA pp
          (costlh mixedZeckA ε N Jt) wmax (A₀ + n))).card : ℝ) / Y := by
      gcongr
    linarith
  · -- the factorization on retained translates
    intro y hy hyE u hu1 huU x hx1 hxN t ht1 htT
    obtain ⟨n, hnL, -, rfl⟩ := csmp3Jg_mem hy
    have hnot : ¬ costsTermChange mixedZeckA pp (costlh mixedZeckA ε N Jt) wmax (A₀ + n) := by
      intro hc
      exact hyE (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hnL, hc⟩, rfl⟩)
    have hwle : x + pp.Bp * (D₀ * u) * t ≤ wmax := by
      have : pp.Bp * (D₀ * u) * t ≤ pp.Bp * D₀ * U * costlT ε N := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ huU) htT
      omega
    have hz : A₀ + n + (x : ℤ) + ((pp.Bp * D₀ : ℕ) : ℤ) * (u : ℤ) * (t : ℤ) =
        A₀ + n + (x : ℕ) + ((pp.Bp * (D₀ * u) : ℕ) : ℤ) * ((t : ℕ) : ℤ) := by push_cast; ring
    show mixedsGt pp q Sz S θ α ε N Q₀ hR Jt
      (A₀ + n + (x : ℤ) + ((pp.Bp * D₀ : ℕ) : ℤ) * (u : ℤ) * (t : ℤ)) = _
    rw [hz]
    rw [mixeds_Gt_factor pp q Sz S θ α ε N Q₀ hR Jt _ _ _ _ _ ?_ ?_ hne, hlow]
    · rfl
    · rw [csmp4_twist_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      push_cast
      ring
    · intro i j
      refine costs_high_eq mixedZeckA_bounded fun l hl => ?_
      by_contra hne'
      apply hnot
      refine ⟨i, j, x + pp.Bp * (D₀ * u) * t, hwle, l, hl, ?_⟩
      have : A₀ + n + ((x + pp.Bp * (D₀ * u) * t : ℕ) : ℤ) =
          A₀ + n + (x : ℕ) + ((pp.Bp * (D₀ * u) : ℕ) : ℤ) * ((t : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact hne'

end GelfondSarnak.LocalLaws
