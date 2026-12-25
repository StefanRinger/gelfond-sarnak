import GelfondSarnak.LocalLaws.MixedLargeSDir
import GelfondSarnak.PisotNumeration.COstSRep

/-!
# The local representation of case Z: abstract assembly

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation` (eq. `cllt:jointtrans`),
case Z: the assembly of one local representation `MixedCharLocalRepZ` from the weighted
translation and a factorization of the grid summand on the retained translates, as in the proof
of Proposition `c:ostrowski-sampling`.

* `mixeds_integrand_sum`: the integrand of the original mean over the frame labels
  `Zeckendorf ⊕ ordinary` with the lower factor `F · O` is the `COst` integrand times the ordinary
  lower factors times the ordinary upper factors;
* `mixeds_rep_mono`, `mixeds_rep_empty`, `mixeds_rep_insert`: enlarging the error, short
  intervals, enlarging the interval;
* `mixeds_rep_core`: copy of `PisotNumeration.COst.costs_rep_core` for `mixedsData`, the step `B_p D₀ u`
  and an arbitrary frame.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The integrand over `Zeckendorf ⊕ ordinary` labels with the lower factor `Fl · O`. -/
theorem mixeds_integrand_sum {ιZ ιO : Type} [Fintype ιZ] [Fintype ιO] {ng nS d : ℕ} (dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ) (grpZ : ιZ → Fin ng)
    (grpO : ιO → Fin ng) (vZ : ιZ → Fin d → ℝ) (vO : ιO → Fin d → ℝ)
    (fZ : ιZ → Fin nS → (Fin d → ℝ) → ℂ) (fO : ιO → Fin nS → (Fin d → ℝ) → ℂ)
    (Fl O : Fin ng → Fin nS → ℝ → ℂ) (x t : ℤ) :
    csmp4Integrand dst tw P (Sum.elim grpZ grpO) (Sum.elim vZ vO) (Sum.elim fZ fO)
        (fun i j v => Fl i j v * O i j v) x t =
      csmp4Integrand dst tw P grpZ vZ fZ Fl x t *
        ((∏ i, ∏ j, O i j ((P i j).eval ((x : ℝ) + dst * t))) *
          ∏ b, ∏ j, fO b j (fun m => (P (grpO b) j).eval ((x : ℝ) + dst * t) * vO b m)) := by
  unfold csmp4Integrand
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp only [Finset.prod_mul_distrib]
  ring

theorem mixeds_rep_mono {sh : MixedZShape} {ε N : ℝ} {k : ℕ} {ϑ Y : ℝ} {G : ℕ → ℂ}
    {J : Finset ℕ} {err err' : ℝ} (h : MixedCharLocalRepZ sh ε N k ϑ Y G J err)
    (hle : err ≤ err') : MixedCharLocalRepZ sh ε N k ϑ Y G J err' := by
  obtain ⟨fr, hfr, data, hd, tw, htw, f, hf, F, hF, hFθ, O, hO, hOc, term, hterm, hb⟩ := h
  exact ⟨fr, hfr, data, hd, tw, htw, f, hf, F, hF, hFθ, O, hO, hOc, term, hterm, hb.trans hle⟩

/-- The lower factors `costsLower ϑ` are bounded. -/
theorem mixeds_costsLower_bounded (ϑ : ℝ) : (costsLower ϑ).Bounded := fun r w => by
  simp only [costsLower]; rw [eR_eq_e, GelfondSarnak.norm_e]

/-- Short intervals: the empty data measure, error `#J/Y` (for any admissible frame and any
reference frequency). -/
theorem mixeds_rep_empty {sh : MixedZShape} {ε N : ℝ} {k : ℕ} {ϑ Y : ℝ} {G : ℕ → ℂ}
    {J : Finset ℕ} (fr : MixedFrame sh.ng sh.cs.nfam)
    (hfr : MixedFrameOK fr N (costlQ ε N) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid sh.cs.Lb)
    (hyp : MixedLocalHypZ sh fr ε N (costsEmpty sh.ost)) (hY : 0 < Y) (hG : ∀ n, ‖G n‖ ≤ 1) :
    MixedCharLocalRepZ sh ε N k ϑ Y G J (J.card / Y) := by
  refine ⟨fr, hfr, costsEmpty sh.ost, hyp, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun _ _ => costsLower ϑ,
    fun _ _ => mixeds_costsLower_bounded ϑ, rfl, fun _ _ _ => 1, fun _ _ _ => by simp,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, ?_⟩
  have h0 : ∀ (F : Fin (costsEmpty sh.ost).count → ℂ), ∑ ι, F ι = 0 := fun F =>
    Finset.sum_eq_zero fun ι _ => Fin.elim0 ι
  rw [h0, sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ y ∈ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hG y))
          (by positivity)
    _ = J.card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

/-- Enlarging the interval. -/
theorem mixeds_rep_insert {sh : MixedZShape} {ε N : ℝ} {k : ℕ} {ϑ Y : ℝ} {G : ℕ → ℂ}
    {J J' : Finset ℕ} {err : ℝ} (h : MixedCharLocalRepZ sh ε N k ϑ Y G J err) (hJ : J ⊆ J')
    (hY : 0 < Y) (hG : ∀ n, ‖G n‖ ≤ 1) :
    MixedCharLocalRepZ sh ε N k ϑ Y G J' (err + (J' \ J).card / Y) := by
  obtain ⟨fr, hfr, data, hd, tw, htw, f, hf, F, hF, hFθ, O, hO, hOc, term, hterm, hb⟩ := h
  refine ⟨fr, hfr, data, hd, tw, htw, f, hf, F, hF, hFθ, O, hO, hOc, term, hterm, ?_⟩
  rw [← Finset.sum_sdiff hJ, mul_add]
  set D := ∑ ι, (data.mass ι : ℂ) * term ι *
    cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι) (data.datum ι).P
      fr.grp fr.v (f ι) (mixedZLower sh ε N F O)
  have h2 : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ ≤ (J' \ J).card / Y := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
    calc Y⁻¹ * ‖∑ y ∈ J' \ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J' \ J, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun y _ => hG y)) (by positivity)
      _ = (J' \ J).card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp
  calc ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y + (Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖
      ≤ ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ + ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖ := by
        rw [add_sub_assoc]; exact norm_add_le _ _
    _ ≤ (J' \ J).card / Y + err := add_le_add h2 hb
    _ = err + (J' \ J).card / Y := add_comm _ _

/-- Paper: `cllt:mixed-translation` (eq. `cllt:jointtrans`), case Z: assembly of one local
representation (copy of `PisotNumeration.COst.costs_rep_core` for the data `mixedsData`, the step
`B_p D₀ u` and the frame `fr`). -/
theorem mixeds_rep_core {sh : MixedZShape} {ε N : ℝ} {k : ℕ} {ϑ Y : ℝ} (hY : 0 ≤ Y)
    (pp : COstSPoly sh.ost) (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad E : Finset ℤ) (U : ℕ)
    (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (D₀ : ℕ) (hD₀ : 1 ≤ D₀) (fr : MixedFrame sh.ng sh.cs.nfam)
    (hfr : MixedFrameOK fr N (costlQ ε N) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid sh.cs.Lb)
    (hyp : MixedLocalHypZ sh fr ε N
      (mixedsData mixedZeckA pp (csmp3Jg A₀ L bad) U Y hY w hw D₀ hD₀))
    (Gt : ℤ → ℂ) (hGt : ∀ z, ‖Gt z‖ ≤ 1) {e₀ : ℝ}
    (htr : ‖(Y : ℂ)⁻¹ * intervalSum A₀ L Gt - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) (pp.Bp * D₀) (w (A₀ + n)) Gt (A₀ + n)‖ ≤ e₀)
    (term : ℤ → ℂ) (hterm : ∀ y, ‖term y‖ ≤ 1)
    (tw : ℤ → ℕ → MvPolynomial (Fin 2) ℝ) (htw : ∀ y u, (tw y u).totalDegree ≤ k)
    (f : fr.L → Fin sh.nS → (Fin 2 → ℝ) → ℂ) (hf : MixedUpperOK fr f)
    (F : Fin sh.ng → Fin sh.nS → COstLFactors) (hF : ∀ i j, (F i j).Bounded)
    (hFθ : distZ (F sh.g₀ sh.jstar).θ = distZ ϑ)
    (O : Fin sh.ng → Fin sh.nS → ℝ → ℂ) (hO : ∀ i j y, ‖O i j y‖ ≤ 1)
    (hOc : ∀ (y : ℤ) (u : ℕ), MixedLowerConst N (costlT ε N) (pp.Bp * (D₀ * u))
      (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y) O)
    (hprod : ∀ y ∈ csmp3Jg A₀ L bad, y ∉ E → ∀ u : ℕ, 1 ≤ u → u ≤ U →
      ∀ x : ℕ, 1 ≤ x → x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, 1 ≤ t → t ≤ costlT ε N →
      Gt (y + (x : ℤ) + ((pp.Bp * D₀ : ℕ) : ℤ) * (u : ℤ) * (t : ℤ)) = term y *
        csmp4Integrand (pp.Bp * (D₀ * u)) (tw y u)
          (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
          fr.grp fr.v f (mixedZLower sh ε N F O) x t)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    MixedCharLocalRepZ sh ε N k ϑ Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y) := by
  classical
  set Jg := csmp3Jg A₀ L bad with hJg
  set D0 := mixedsData mixedZeckA pp Jg U Y hY w hw D₀ hD₀ with hD0
  set keep : Fin D0.count → Prop := fun ι => (csmp2Atom Jg U ι).1.1 ∉ E with hkeep
  set Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ := mixedZLower sh ε N F O with hFl
  set OMf : ℤ → ℕ → ℂ := fun y u => cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (pp.Bp * (D₀ * u))
    (tw y u) (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
    fr.grp fr.v f Fl with hOMf
  set LM : ℤ → ℂ := fun y =>
    csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) (pp.Bp * D₀) (w y) Gt y with hLM
  refine ⟨fr, hfr, costsRestrict D0 keep, mixeds_hypZ_restrict hyp keep,
    fun ι => tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2, fun ι => htw _ _,
    fun _ => f, fun _ => hf, F, hF, hFθ, O, hO, fun ι _ => hOc _ _,
    fun ι => term (csmp2Atom Jg U ι).1.1, fun ι => hterm _, ?_⟩
  -- the data side
  have hS4 : ∑ ι, ((costsRestrict D0 keep).mass ι : ℂ) * term (csmp2Atom Jg U ι).1.1 *
      cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((costsRestrict D0 keep).datum ι).step
        (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((costsRestrict D0 keep).datum ι).P
        fr.grp fr.v f Fl =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y) := by
    have h1 : ∀ ι : Fin D0.count, ((costsRestrict D0 keep).mass ι : ℂ) *
        term (csmp2Atom Jg U ι).1.1 *
        cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((costsRestrict D0 keep).datum ι).step
          (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((costsRestrict D0 keep).datum ι).P
          fr.grp fr.v f Fl =
        (D0.mass ι : ℂ) * (fun p : ℤ × ℕ => if p.1 ∈ E then (0 : ℂ) else term p.1 * OMf p.1 p.2)
          (csmp2Atom Jg U ι).1 := by
      intro ι
      show ((if keep ι then D0.mass ι else 0 : ℝ) : ℂ) * _ * _ = _
      by_cases hι : (csmp2Atom Jg U ι).1.1 ∈ E
      · have : ¬ keep ι := fun h => h hι
        simp only [if_neg this, if_pos hι, Complex.ofReal_zero, zero_mul, mul_zero]
      · have : keep ι := hι
        simp only [if_pos this, if_neg hι]
        rw [mul_assoc]
        rfl
    refine (Finset.sum_congr rfl fun ι _ => h1 ι).trans ?_
    refine (mixeds_data_sum mixedZeckA pp Jg U Y hY w hw D₀ hD₀
      (fun p : ℤ × ℕ => if p.1 ∈ E then (0 : ℂ) else term p.1 * OMf p.1 p.2)).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hyE : y ∈ E
    · simp only [if_pos hyE, mul_zero]
      unfold cupMean
      simp
    · simp only [if_neg hyE]
      simp only [hLM]
      unfold csampLocalMean
      unfold cupMean
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      simp only [Int.toNat_natCast]
      congr 1
      simp only [hOMf]
      erw [csmp4_cupOriginalMean_eq]
      unfold cupMean
      rw [← mul_assoc, mul_comm (term y), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_Icc] at hx
      rw [← mul_assoc, mul_comm (term y), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      rw [hprod y hy hyE u hu.1 hu.2 x hx.1 hx.2 t ht.1 ht.2]
  -- the translation side
  have hS3 : ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
      csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) (pp.Bp * D₀) (w (A₀ + n)) Gt (A₀ + n) =
      ∑ y ∈ Jg, LM y := (csmp3Jg_sum A₀ L bad LM).symm
  have hY0 : ‖(Y : ℂ)⁻¹‖ = Y⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hY]
  -- deletion cost
  have hdel : ‖(Y : ℂ)⁻¹ * ∑ y ∈ Jg, LM y - (Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y)‖ ≤
      Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hY0]
    have he : ∑ y ∈ Jg, (LM y - if y ∈ E then 0 else LM y) = ∑ y ∈ Jg.filter (· ∈ E), LM y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [he]
    have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
    have hcard : (Jg.filter (· ∈ E)).card ≤
        ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card := by
      have hsub : Jg.filter (· ∈ E) ⊆
          ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).image
            (fun n : ℕ => A₀ + n) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨n, hn, -, rfl⟩ := csmp3Jg_mem hy.1
        exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hy.2⟩,
          rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcard' : ((Jg.filter (· ∈ E)).card : ℝ) ≤
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) := by
      exact_mod_cast hcard
    calc Y⁻¹ * ‖∑ y ∈ Jg.filter (· ∈ E), LM y‖
        ≤ Y⁻¹ * ∑ _y ∈ Jg.filter (· ∈ E), Wmax := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun y _ => ?_)) (by positivity)
          exact csmp4_norm_localMean_le (hw y) (hWmax y) hGt y
      _ = Y⁻¹ * (((Jg.filter (· ∈ E)).card : ℝ) * Wmax) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Y⁻¹ * ((((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) *
            Wmax) := by gcongr
      _ = _ := by field_simp
  -- replacement cost
  have hrep : ‖(Y : ℂ)⁻¹ * ∑ y ∈ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat), G y -
      (Y : ℂ)⁻¹ * intervalSum A₀ L Gt‖ ≤ 2 * (((Finset.range L).filter
          (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) / Y := by
    rw [Finset.sum_image (fun a _ b _ h => by
      have : (A₀ + (a : ℤ)).toNat = (A₀ + (b : ℤ)).toNat := h
      omega)]
    unfold intervalSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hY0]
    have he : ∑ n ∈ Finset.range L, (G (A₀ + (n : ℤ)).toNat - Gt (A₀ + n)) =
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n)),
          (G (A₀ + (n : ℤ)).toNat - Gt (A₀ + n)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; rw [h, sub_self]
    rw [he]
    calc Y⁻¹ * ‖∑ n ∈ (Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n)),
          (G (A₀ + (n : ℤ)).toNat - Gt (A₀ + n))‖
        ≤ Y⁻¹ * ∑ _n ∈ (Finset.range L).filter
            (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n)), (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
          calc ‖G (A₀ + (n : ℤ)).toNat - Gt (A₀ + n)‖ ≤ ‖G (A₀ + (n : ℤ)).toNat‖ +
                ‖Gt (A₀ + n)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hG _) (hGt _)
            _ = 2 := by norm_num
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  rw [hS4]
  rw [hS3] at htr
  have t1 := norm_sub_le_norm_sub_add_norm_sub
    ((Y : ℂ)⁻¹ * ∑ y ∈ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat), G y)
    ((Y : ℂ)⁻¹ * intervalSum A₀ L Gt) ((Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y))
  have t2 := norm_sub_le_norm_sub_add_norm_sub ((Y : ℂ)⁻¹ * intervalSum A₀ L Gt)
    ((Y : ℂ)⁻¹ * ∑ y ∈ Jg, LM y) ((Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y))
  linarith [hrep, htr, hdel]



end GelfondSarnak.LocalLaws
