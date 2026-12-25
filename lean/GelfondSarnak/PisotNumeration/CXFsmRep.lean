import GelfondSarnak.PisotNumeration.CXFcmSys
import GelfondSarnak.PisotNumeration.CNegSEmpty

/-!
# Case-(B) local representations of window systems: the abstract assembly

Paper, proof of Theorem `c:full-automata`: "The two cases use the four tests of Proposition
`c:arithmetic-sampling`", once with the positive target (`CXFcmPLocalRep`, the four tests of
case (B), `CNegLocalHyp`) and once with the negative target of Lemma `c:negative-window`
(`CXFnwLocalRep`, `CXFnwLocalHyp`). Both representation predicates have the same shape: data
satisfying a test predicate `Hyp`, a twist, grid functions at the positive and negative upper
coordinates of case (B), terminal constants and arbitrary lower values `Fl`. We state the
assembly steps once for an arbitrary test predicate `Hyp` that is closed under deleting atoms
(`CXFsmRepG`):

* `cxfsm_repP_iff`, `cxfsm_repN_iff`: the two predicates `CXFcmPLocalRep`, `CXFnwLocalRep`
  are instances;
* `cxfsm_hypN_restrict`, `cxfsm_hypN_empty`: deleting atoms keeps `CXFnwLocalHyp`, and the
  empty data measure satisfies it (for `CNegLocalHyp` these are `cnegS_hyp_restrict`,
  `cnegS_hyp_empty`);
* `cxfsm_rep_mono`, `cxfsm_rep_empty`, `cxfsm_rep_insert`, `cxfsm_rep_core`: weakening, short
  intervals, enlarging the interval and the abstract assembly (as `cnegS_rep_core`, with
  arbitrary lower values).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A local representation of `Y^{-1} ∑_{y ∈ J} G(y)` in case (B) for an arbitrary test
predicate `Hyp` on the data, with arbitrary lower values `Fl`. -/
def CXFsmRepG {sh : CSampLocalShape β} (Hyp : CSampLocalData sh → Prop) (ε N : ℝ) (k : ℕ)
    (Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ data : CSampLocalData sh, Hyp data ∧
    ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
    ∃ f : Fin data.count → CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
        ∀ y, ‖f ι b j y‖ ≤ 1) ∧
    ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ ι, (data.mass ι : ℂ) * term ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
              (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι) Fl‖ ≤ err

theorem cxfsm_repP_iff {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ}
    {Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ} {err : ℝ} :
    cxfcmRepP sh k ε N Fl Y G J err ↔ CXFsmRepG (CNegLocalHyp sh ε N) ε N k Fl Y G J err :=
  Iff.rfl

theorem cxfsm_repN_iff {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ}
    {Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ} {err : ℝ} :
    cxfcmRepN sh k ε N Fl Y G J err ↔ CXFsmRepG (CXFnwLocalHyp sh ε N) ε N k Fl Y G J err :=
  Iff.rfl

/-- Deleting atoms keeps the tests with the negative target. -/
theorem cxfsm_hypN_restrict {sh : CSampLocalShape β} {ε N : ℝ}
    {data : CSampLocalData sh} (h : CXFnwLocalHyp sh ε N data)
    (keep : Fin data.count → Prop) [DecidablePred keep] :
    CXFnwLocalHyp sh ε N (csmp4Restrict data keep) where
  mass_le := le_trans (Finset.sum_le_sum fun ι _ => csmp4_restrict_mass_le data keep ι)
    h.mass_le
  root ι hι := h.root ι (csmp4_restrict_pos data keep hι)
  affine ι hι := h.affine ι (csmp4_restrict_pos data keep hι)
  naffine ι hι := h.naffine ι (csmp4_restrict_pos data keep hι)
  slope := by
    obtain ⟨bad, hb, hg⟩ := h.slope
    exact ⟨bad, le_trans (Finset.sum_le_sum fun ι _ => csmp4_restrict_mass_le data keep ι) hb,
      fun ι hι hnb => hg ι (csmp4_restrict_pos data keep hι) hnb⟩
  offset := by
    intro j hj
    obtain ⟨ν, hν, hdom⟩ := h.offset j hj
    refine ⟨ν, hν, fun S hS => le_trans ?_ (hdom S hS)⟩
    unfold cxfnwOffsetMass
    refine Finset.sum_le_sum fun ι _ => ?_
    refine mul_le_mul_of_nonneg_right (csmp4_restrict_mass_le data keep ι) ?_
    unfold cupRealMean
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => ?_)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The empty data measure satisfies the tests with the negative target. -/
theorem cxfsm_hypN_empty (sh : CSampLocalShape β) (ε N : ℝ)
    (hmass : 0 ≤ sh.massBound) (hsl : 0 ≤ sh.slopeBound) (hCdom : 0 ≤ sh.Cdom)
    (hC₁ : 0 ≤ sh.C₁) (hCF : 0 ≤ sh.CF) (hQ : 0 < csampQ β ε N) :
    CXFnwLocalHyp sh ε N (csmp4Empty sh) where
  mass_le := by simpa [csmp4Empty] using hmass
  root ι := ι.elim0
  affine ι := ι.elim0
  naffine ι := ι.elim0
  slope := ⟨∅, by
    simp only [Finset.sum_empty]
    exact mul_nonneg hsl (Real.rpow_nonneg hQ.le _), fun ι => ι.elim0⟩
  offset := by
    intro j _
    refine ⟨volume, ⟨inferInstance, fun k hk _ => ?_⟩, fun S _ => ?_⟩
    · rw [ctorTor_integral_mFourier, if_neg hk, norm_zero]
      exact mul_nonneg hCF (Real.rpow_nonneg hQ.le _)
    · unfold cxfnwOffsetMass
      simp only [csmp4Empty, Finset.univ_eq_empty, Finset.sum_empty]
      exact add_nonneg (mul_nonneg hCdom ENNReal.toReal_nonneg)
        (mul_nonneg hC₁ (Real.rpow_nonneg hQ.le _))

theorem cxfsm_rep_mono {sh : CSampLocalShape β} {Hyp : CSampLocalData sh → Prop} {ε N : ℝ}
    {k : ℕ} {Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ}
    {err err' : ℝ} (h : CXFsmRepG Hyp ε N k Fl Y G J err) (hle : err ≤ err') :
    CXFsmRepG Hyp ε N k Fl Y G J err' := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  exact ⟨data, hd, tw, htw, f, hf, term, hterm, hb.trans hle⟩

/-- Short intervals: the empty data measure, error `#J/Y`. -/
theorem cxfsm_rep_empty {sh : CSampLocalShape β} {Hyp : CSampLocalData sh → Prop} {ε N : ℝ}
    {k : ℕ} {Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ}
    (hplh : Hyp (csmp4Empty sh)) (hY : 0 < Y) (hG : ∀ n, ‖G n‖ ≤ 1) :
    CXFsmRepG Hyp ε N k Fl Y G J (J.card / Y) := by
  refine ⟨csmp4Empty sh, hplh, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, ?_⟩
  have h0 : ∀ (F : Fin (csmp4Empty sh).count → ℂ), ∑ ι, F ι = 0 := fun F =>
    Finset.sum_eq_zero fun ι _ => Fin.elim0 ι
  rw [h0, sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ y ∈ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hG y))
          (by positivity)
    _ = J.card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

/-- Enlarging the interval. -/
theorem cxfsm_rep_insert {sh : CSampLocalShape β} {Hyp : CSampLocalData sh → Prop} {ε N : ℝ}
    {k : ℕ} {Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ} {Y : ℝ} {G : ℕ → ℂ} {J J' : Finset ℕ}
    {err : ℝ} (h : CXFsmRepG Hyp ε N k Fl Y G J err) (hJ : J ⊆ J') (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) :
    CXFsmRepG Hyp ε N k Fl Y G J' (err + (J' \ J).card / Y) := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  refine ⟨data, hd, tw, htw, f, hf, term, hterm, ?_⟩
  rw [← Finset.sum_sdiff hJ, mul_add]
  set D := ∑ ι, (data.mass ι : ℂ) * term ι *
    cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι) (data.datum ι).P
      Prod.fst (cnegUpperV ε N) (f ι) Fl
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

/-- Paper: c:arithmetic-sampling, case (B), assembly of one local representation for an
arbitrary test predicate closed under deleting atoms and arbitrary lower values `Fl` (the
analogue of `cnegS_rep_core`). -/
theorem cxfsm_rep_core {sh : CSampLocalShape β} {Hyp : CSampLocalData sh → Prop}
    (hres : ∀ (data : CSampLocalData sh), Hyp data → ∀ (keep : Fin data.count → Prop)
      [DecidablePred keep], Hyp (csmp4Restrict data keep))
    {ε N : ℝ} {k : ℕ} (Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ)
    {Y : ℝ} (hY : 0 ≤ Y) (hY1 : 0 < Y) (pp : CSmp2Poly sh) (A₀ : ℤ)
    (hA₀ : 0 ≤ A₀) (L : ℕ) (bad E : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : Hyp (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
    (Gt : ℤ → ℂ) (hGt : ∀ z, ‖Gt z‖ ≤ 1) {e₀ : ℝ}
    (htr : ‖(Y : ℂ)⁻¹ * intervalSum A₀ L Gt - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) Gt (A₀ + n)‖ ≤ e₀)
    (term : ℤ → ℂ) (hterm : ∀ y, ‖term y‖ ≤ 1)
    (tw : ℤ → ℕ → MvPolynomial (Fin 2) ℝ) (htw : ∀ y u, (tw y u).totalDegree ≤ k)
    (f : ℤ → CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ)
    (hf : ∀ y b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f y b j) ∧
      ∀ p, ‖f y b j p‖ ≤ 1)
    (hprod : ∀ y ∈ csmp3Jg A₀ L bad, y ∉ E → ∀ u : ℕ, 1 ≤ u → u ≤ U →
      ∀ x : ℕ, 1 ≤ x → x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, 1 ≤ t → t ≤ csampT β ε N →
      Gt (y + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ)) = term y *
        csmp4Integrand (pp.Dst * u) (tw y u)
          (fun i j => csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
          Prod.fst (cnegUpperV ε N) (f y) Fl x t)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    CXFsmRepG Hyp ε N k Fl Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y) := by
  classical
  set Jg := csmp3Jg A₀ L bad with hJg
  set D0 := csmp2Data pp Jg U Y hY w hw with hD0
  set keep : Fin D0.count → Prop := fun ι => (csmp2Atom Jg U ι).1.1 ∉ E with hkeep
  set OMf : ℤ → ℕ → ℂ := fun y u => cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (pp.Dst * u)
    (tw y u) (fun i j => csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
    Prod.fst (cnegUpperV ε N) (f y) Fl with hOMf
  set LM : ℤ → ℂ := fun y =>
    csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w y) Gt y with hLM
  refine ⟨csmp4Restrict D0 keep, hres D0 hPLH keep,
    fun ι => tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2, fun ι => htw _ _,
    fun ι => f (csmp2Atom Jg U ι).1.1, fun ι b j => hf _ b j,
    fun ι => term (csmp2Atom Jg U ι).1.1, fun ι => hterm _, ?_⟩
  -- the data side
  have hS4 : ∑ ι, ((csmp4Restrict D0 keep).mass ι : ℂ) * term (csmp2Atom Jg U ι).1.1 *
      cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) ((csmp4Restrict D0 keep).datum ι).step
        (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((csmp4Restrict D0 keep).datum ι).P
        Prod.fst (cnegUpperV ε N) (f (csmp2Atom Jg U ι).1.1) Fl =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y) := by
    have h1 : ∀ ι : Fin D0.count, ((csmp4Restrict D0 keep).mass ι : ℂ) *
        term (csmp2Atom Jg U ι).1.1 *
        cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) ((csmp4Restrict D0 keep).datum ι).step
          (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((csmp4Restrict D0 keep).datum ι).P
          Prod.fst (cnegUpperV ε N) (f (csmp2Atom Jg U ι).1.1) Fl =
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
    refine (csmp4_data_sum pp Jg U Y hY w hw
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
      rw [csmp4_cupOriginalMean_eq]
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
      csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) Gt (A₀ + n) =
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

end GelfondSarnak.PisotNumeration
