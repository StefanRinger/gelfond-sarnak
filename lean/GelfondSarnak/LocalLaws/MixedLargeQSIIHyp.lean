import GelfondSarnak.LocalLaws.MixedLargeQSIIRoot
import GelfondSarnak.LocalLaws.MixedLargeQSLongI

/-!
# Case Q, Type II: the tests on the data measure of one pair

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, case Q, Type II (`g = 2`,
multipliers `m₁, m₂`, reference group the second one): the tests `MixedLocalHypQ` on the data
measure of the retained points of a box, given the outputs of the weighted translation (total
mass at most two), the root tests of the pair, the averaged failure mass of the slope tests and
explicit size conditions at the scale `N`. Modelled on `mixedQ_hyp_typeI` (file
`MixedLargeQSHypI.lean`).

* `mixedQII_slope_of`: the slope field of `MixedLocalHypQ` from a bound on the failure weight
  averaged over the outer variable `x` (variant of `mixedQ_slope_of`, which needs the
  bound at every `x`);
* `mixedQII_fail_mono`: the failure weight is monotone in the set of retained points;
* `mixedQ_hyp_typeII`: the tests of Type II.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open Classical in
/-- The normalized failure weight of the slope tests at the outer variable `x`, for the shape
`sh`, the polynomial `P`, the factors `B₀, D₀`, the multipliers `mm`, the retained set `Gd` and
the weight `w`. -/
def mixedQIIFail (sh : MixedQShape) (P : Polynomial ℚ) (B₀ D₀ : ℕ) (mm : Fin sh.ng → ℤ)
    (ε N Y : ℝ) (U : ℕ) (Gd : Finset ℤ) (w : ℤ → ℤ → ℝ) (x : ℤ) : ℝ :=
  ((Y : ℝ) * U)⁻¹ * ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
    (if MixedQSlopeTests sh ε N (fun i => mixedQOmega P B₀ D₀ u (mm i) y x)
      then 0 else w y u)

/-- The failure weight averaged over `x ∈ [1, ⌊N²⌋]`. -/
def mixedQIIFailAvg (sh : MixedQShape) (P : Polynomial ℚ) (B₀ D₀ : ℕ) (mm : Fin sh.ng → ℤ)
    (ε N Y : ℝ) (U : ℕ) (Gd : Finset ℤ) (w : ℤ → ℤ → ℝ) : ℝ :=
  (⌊N ^ 2⌋₊ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊N ^ 2⌋₊, mixedQIIFail sh P B₀ D₀ mm ε N Y U Gd w (n : ℤ)

section fail

variable (sh : MixedQShape) (P : Polynomial ℚ) (B₀ D₀ : ℕ) (mm : Fin sh.ng → ℤ) (ε N : ℝ)

theorem mixedQIIFail_nonneg {Y : ℝ} (hY : 0 ≤ Y) (U : ℕ) (Gd : Finset ℤ) {w : ℤ → ℤ → ℝ}
    (hw : ∀ y u, 0 ≤ w y u) (x : ℤ) : 0 ≤ mixedQIIFail sh P B₀ D₀ mm ε N Y U Gd w x := by
  unfold mixedQIIFail
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun u _ => ?_)
  split_ifs
  · exact le_rfl
  · exact hw y u

theorem mixedQIIFailAvg_nonneg {Y : ℝ} (hY : 0 ≤ Y) (U : ℕ) (Gd : Finset ℤ)
    {w : ℤ → ℤ → ℝ} (hw : ∀ y u, 0 ≤ w y u) :
    0 ≤ mixedQIIFailAvg sh P B₀ D₀ mm ε N Y U Gd w := by
  unfold mixedQIIFailAvg
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun n _ => mixedQIIFail_nonneg sh P B₀ D₀ mm ε N hY U Gd hw _)

/-- The failure weight is monotone in the retained set. -/
theorem mixedQIIFail_mono {Y : ℝ} (hY : 0 ≤ Y) (U : ℕ) {Gd Gd' : Finset ℤ} (hsub : Gd ⊆ Gd')
    {w : ℤ → ℤ → ℝ} (hw : ∀ y u, 0 ≤ w y u) (x : ℤ) :
    mixedQIIFail sh P B₀ D₀ mm ε N Y U Gd w x ≤ mixedQIIFail sh P B₀ D₀ mm ε N Y U Gd' w x := by
  unfold mixedQIIFail
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun y _ _ => Finset.sum_nonneg fun u _ => ?_) (by positivity)
  split_ifs
  · exact le_rfl
  · exact hw y u

theorem mixedQIIFailAvg_mono {Y : ℝ} (hY : 0 ≤ Y) (U : ℕ) {Gd Gd' : Finset ℤ}
    (hsub : Gd ⊆ Gd') {w : ℤ → ℤ → ℝ} (hw : ∀ y u, 0 ≤ w y u) :
    mixedQIIFailAvg sh P B₀ D₀ mm ε N Y U Gd w ≤ mixedQIIFailAvg sh P B₀ D₀ mm ε N Y U Gd' w := by
  unfold mixedQIIFailAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
    mixedQIIFail_mono sh P B₀ D₀ mm ε N hY U hsub hw _) (by positivity)

end fail

section slope

variable {sh : MixedQShape} (pp : MixedQSPoly sh) (Jg : Finset ℤ) (U : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
  (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)

open Classical in
/-- Paper: `cllt:mixed-tests`, case Q: the slope field of `MixedLocalHypQ` for the data measure
`mixedQDataOf`, from a bound `B` on the normalized failure weight averaged over the outer
variable `x` (variant of `mixedQ_slope_of`). -/
theorem mixedQII_slope_of (ε N B : ℝ)
    (hB : mixedQIIFailAvg sh pp.P pp.B₀ pp.D₀ pp.mm ε N Y U Jg w ≤ B) :
    ∃ bad : Finset (Fin (mixedQDataOf pp Jg U Y hY w hw).count × ℤ),
      mixedQEventMass (mixedQDataOf pp Jg U Y hY w hw) N bad ≤ B ∧
      ∀ ι, 0 < (mixedQDataOf pp Jg U Y hY w hw).mass ι → ∀ x : ℤ, 1 ≤ x →
        x ≤ (⌊N ^ 2⌋₊ : ℤ) → (ι, x) ∉ bad →
        MixedQSlopeTests sh ε N (((mixedQDataOf pp Jg U Y hY w hw).datum ι).slope x) := by
  set D := mixedQDataOf pp Jg U Y hY w hw with hD
  set bad : Finset (Fin D.count × ℤ) := (Finset.univ ×ˢ Finset.Icc (1 : ℤ) (⌊N ^ 2⌋₊ : ℤ)).filter
    (fun p => ¬ MixedQSlopeTests sh ε N ((D.datum p.1).slope p.2)) with hbad
  refine ⟨bad, ?_, fun ι _ x hx1 hx2 hnb => ?_⟩
  · unfold mixedQEventMass cupRealMean
    set M := ⌊N ^ 2⌋₊ with hM
    have hper : ∀ n ∈ Finset.Icc 1 M, ∑ ι, D.mass ι *
        (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0) =
        mixedQIIFail sh pp.P pp.B₀ pp.D₀ pp.mm ε N Y U Jg w (n : ℤ) := by
      intro n hn
      have hnI : (n : ℤ) ∈ Finset.Icc (1 : ℤ) (M : ℤ) := by
        rw [Finset.mem_Icc] at hn ⊢; exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
      set G : ℤ × ℕ → ℝ := fun p => if MixedQSlopeTests sh ε N
        (fun i => mixedQOmega pp.P pp.B₀ pp.D₀ (p.2 : ℤ) (pp.mm i) p.1 n) then 0 else 1 with hGd
      have hG : ∀ ι, (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0) = G (csmp2Atom Jg U ι).1 := by
        intro ι
        have e1 : ((ι, (n : ℤ)) ∈ bad) ↔
            ¬ MixedQSlopeTests sh ε N ((D.datum ι).slope (n : ℤ)) := by
          rw [hbad, Finset.mem_filter, Finset.mem_product]
          exact ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, hnI⟩, h⟩⟩
        simp only [hGd]
        by_cases ht : MixedQSlopeTests sh ε N ((D.datum ι).slope (n : ℤ))
        · have ht' : MixedQSlopeTests sh ε N (fun i => mixedQOmega pp.P pp.B₀ pp.D₀
              (((csmp2Atom Jg U ι).1.2 : ℕ) : ℤ) (pp.mm i) (csmp2Atom Jg U ι).1.1 n) := ht
          rw [if_neg (fun h => (e1.mp h) ht), if_pos ht']
        · have ht' : ¬ MixedQSlopeTests sh ε N (fun i => mixedQOmega pp.P pp.B₀ pp.D₀
              (((csmp2Atom Jg U ι).1.2 : ℕ) : ℤ) (pp.mm i) (csmp2Atom Jg U ι).1.1 n) := ht
          rw [if_pos (e1.mpr ht), if_neg ht']
      rw [show (∑ ι, D.mass ι * (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0)) =
          ∑ ι, D.mass ι * G (csmp2Atom Jg U ι).1 from
        Finset.sum_congr rfl fun ι _ => by rw [hG ι]]
      refine (mixedQ_data_sum_real pp Jg U Y hY w hw G).trans ?_
      unfold cupRealMean mixedQIIFail
      have hy : ∀ y : ℤ, (U : ℝ)⁻¹ * ∑ u ∈ Finset.Icc 1 U, w y (u : ℤ) * G (y, (u : ℤ).toNat) =
          (U : ℝ)⁻¹ * ∑ u ∈ Finset.Icc (1 : ℤ) U, (if MixedQSlopeTests sh ε N
            (fun i => mixedQOmega pp.P pp.B₀ pp.D₀ u (pp.mm i) y n) then 0 else w y u) := by
        intro y
        rw [mixedQ_sum_Icc_int]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [hGd, Int.toNat_natCast]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.mul_sum, mul_inv]
      ring
    calc ∑ ι, D.mass ι * ((M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M,
          (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0))
        = (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, ∑ ι, D.mass ι *
            (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0) := by
          have h1 : ∀ ι, D.mass ι * ((M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M,
              (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0)) = ∑ n ∈ Finset.Icc 1 M,
                (M : ℝ)⁻¹ * (D.mass ι * (if (ι, (n : ℤ)) ∈ bad then (1 : ℝ) else 0)) := by
            intro ι
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by ring
          rw [Finset.sum_congr rfl fun ι _ => h1 ι, Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]
      _ = mixedQIIFailAvg sh pp.P pp.B₀ pp.D₀ pp.mm ε N Y U Jg w := by
          unfold mixedQIIFailAvg
          rw [Finset.sum_congr rfl hper]
      _ ≤ B := hB
  · have hx : x ∈ Finset.Icc (1 : ℤ) (⌊N ^ 2⌋₊ : ℤ) := Finset.mem_Icc.mpr ⟨hx1, hx2⟩
    by_contra hc
    exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, hc⟩)

end slope

/-- The weight of Type II: the weight of all rows `ℬ_2` (`s' = s + 1`, `lset = [1, s]`). -/
def mixedQIIW (s : ℕ) (N : ℝ) (D₀ : ℕ) (mm : Fin 2 → ℤ) (y u : ℤ) : ℝ :=
  mixedsW 2 (s + 1) (Finset.Icc 1 s) 1 N D₀ (costsAlpha mixedZeckA) mm (y : ℝ) u

theorem mixedQIIW_nonneg {s : ℕ} {N : ℝ} (hN : 0 < N) (D₀ : ℕ) (mm : Fin 2 → ℤ) (y u : ℤ) :
    0 ≤ mixedQIIW s N D₀ mm y u :=
  mixedsW_nonneg one_pos hN _ _ _ _ _

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-tests`, case Q, Type II: the tests of case Q on the data measure of the
retained points of a box, with the weight of all rows (`s' = s + 1`, `lset = [1, s]`), given the
root tests of the pair, the total mass and the averaged failure mass of the slope tests. -/
theorem mixedQ_hyp_typeII {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    {q : ℕ} (hq : 2 ≤ q) {υ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 20)
    {CA Lstar : ℝ} (hCA : 0 ≤ CA) (hL : 0 < Lstar + 1) {ε N Y : ℝ} (hY1 : 1 ≤ Y) (hε : 0 < ε)
    (hsc : MixedQScaleOK q ε N) (mm : Fin 2 → ℤ) (hmm : ∀ i, mm i ≠ 0)
    (hne : Nonempty (MixedQLab 2 (mixedQnO q P.natDegree Lstar ε N)
      (mixedQnZ q P.natDegree Lstar ε N)))
    (hroot : ∀ b : (mixedQFrame 2 q P.natDegree Lstar ε N hne).L,
      CUpRootTest P.natDegree (mixedQR0 q P.natDegree ε N) N υ
        (fun m => (P.leadingCoeff : ℝ) *
          (mm ((mixedQFrame 2 q P.natDegree Lstar ε N hne).grp b) : ℝ) ^ P.natDegree *
            (mixedQFrame 2 q P.natDegree Lstar ε N hne).v b m)
        (fun _ : Fin 1 => (P.leadingCoeff : ℝ) * (mm 1 : ℝ) ^ P.natDegree /
          (mixedQTstar q P.natDegree ε N : ℝ)))
    (A₀ : ℤ) (L : ℕ) (bad : Finset ℤ) (U : ℕ)
    (hmass : Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
      cupRealMean U (fun u => mixedsW 2 (P.natDegree + 1) (Finset.Icc 1 P.natDegree) 1 N
        (mixedQD0 q P.natDegree ε N) (costsAlpha mixedZeckA) mm ((A₀ + n : ℤ) : ℝ) u) ≤ 2)
    {Ca : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca)
    (hT : (mixedQT q ε N : ℝ) ≤ N) (hB2 : ((csmp4Bp P * 1 : ℕ) : ℝ) ≤ N ^ 2)
    (hZ : ((P.natDegree : ℝ) + 1) ^ 4 * (Ca * 48 ^ P.natDegree * 1 ^ P.natDegree * 1 * 1 *
        N ^ (1 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ))) ≤ N ^ (-(2 * mixedAstar P.natDegree)))
    (hsl : mixedQIIFailAvg (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) P (csmp4Bp P) (mixedQD0 q P.natDegree ε N) mm
        ε N Y U (csmp3Jg A₀ L bad)
        (mixedQIIW P.natDegree N (mixedQD0 q P.natDegree ε N) mm) ≤
      ((mixedQRadix q ε N : ℝ))⁻¹) :
    MixedLocalHypQ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) (mixedQFrame 2 q P.natDegree Lstar ε N hne) ε N
      (mixedQDataOf (mixedQPP hP1 hq 2 (Or.inr rfl) (mixedQCS υ hυ CA Lstar hCA hL) ε N mm hmm)
        (csmp3Jg A₀ L bad) U Y (by linarith)
        (mixedQIIW P.natDegree N (mixedQD0 q P.natDegree ε N) mm)
        (mixedQIIW_nonneg (by linarith [hsc.N_gt]) _ mm)) := by
  set pp := mixedQPP hP1 hq 2 (Or.inr rfl) (mixedQCS υ hυ CA Lstar hCA hL) ε N mm hmm with hpp
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- mass
    exact mixedQ_mass_le_two pp U Y _ A₀ L bad _ _ hmass
  · -- root
    intro ι _ b
    exact hroot b
  · -- Zeckendorf affine relation
    intro ι hι i j z t hz ht
    have hw := mixedQ_mass_pos pp _ U Y _ _ _ ι hι
    set y := (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.1 with hy
    set u := (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 with hu
    have hW : csampRowWeight 2 1 (P.natDegree + 1) (Finset.Icc 1 P.natDegree) 1 N
        (100 * (P.natDegree + 1 + 5)) (costsAlpha mixedZeckA) mm (y : ℝ)
        ((mixedQD0 q P.natDegree ε N : ℤ) * (u : ℤ)) ≠ 0 := hw
    have hnear := mixedQ_near_typeII hN0 (100 * (P.natDegree + 1 + 5)) (costsAlpha mixedZeckA)
      mm y _ hW i
    have h := mixedQ_zeck_of_near P (by omega) hN1.le hT hB2 hCa zero_le_one (mm i) y
      (mixedQD0 q P.natDegree ε N) u hnear z t hz ht
    exact h.trans hZ
  · -- integrality
    intro ι _ i j z
    exact mixedQPoly_integral_all hP _ _ z
  · -- the exact congruence
    intro ι _ x _ _ i j z _ hzx t _
    obtain ⟨k, hk⟩ := mixedQ_jointlow (csmp4Bp_pos P) (mixedQ_Bp_den P) hε hsc
      ((csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℤ) (mm i)
      (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.1 x z t hzx
    refine ⟨k, ?_⟩
    have e : (((csmp4Bp P * mixedQD0 q P.natDegree ε N *
        (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℕ)) : ℝ) =
        (((csmp4Bp P : ℤ) * mixedQD0 q P.natDegree ε N *
          ((csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℤ) : ℤ) : ℝ) := by push_cast; ring
    change (mixedQPoly P (mm i) (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.1).eval ((z : ℝ) +
      (((csmp4Bp P * mixedQD0 q P.natDegree ε N *
        (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℕ)) : ℝ) * t) =
        _ + ((mixedQOmega P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
          ((csmp2Atom (csmp3Jg A₀ L bad) U ι).1.2 : ℤ) (mm i)
          (csmp2Atom (csmp3Jg A₀ L bad) U ι).1.1 x : ℤ) : ℝ) * t + _
    rw [e]
    exact hk
  · -- slope tests
    obtain ⟨badS, hbadS, hgood⟩ := mixedQII_slope_of pp (csmp3Jg A₀ L bad) U Y (by linarith)
      (mixedQIIW P.natDegree N (mixedQD0 q P.natDegree ε N) mm)
      (mixedQIIW_nonneg hN0 _ mm) ε N _ hsl
    exact ⟨badS, le_of_le_of_eq hbadS (one_mul _).symm, hgood⟩

end GelfondSarnak.LocalLaws
