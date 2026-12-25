import GelfondSarnak.LocalLaws.BlockSampGt
import GelfondSarnak.PisotNumeration.COstSRepAux
import GelfondSarnak.PisotNumeration.COstSJt

/-!
# Block sampling: the local representation in one box

Paper, proof of Proposition `c:ostrowski-sampling` and Section `cllt:block-transfer`:
"Prescribe the first and last `m` letters of each piece and expand in their indicators. The
number of prescriptions is bounded independently of `X`." and "These replacements and
exclusions are made before adaptive translations." Every prescription is treated separately:
its grid version is a bounded function, the weighted translation applies to it, and on the
retained translates it factors as the terminal constant times the integrand of the original
mean. The sum over the prescriptions of the grid versions is the actual summand off the
grid-bad points (`bsamp_Gt_sum_eq_act`).

Copies of `PisotNumeration.COst.costs_rep_core`, `costs_rep_mono`, `costs_box_rep`, `costs_rep_empty`,
`costs_rep_insert` and `costs_rep_counted` (files `PisotNumeration/COstSRep.lean`,
`PisotNumeration/COstSBoxRep.lean`, `PisotNumeration/COstSRepAux.lean`) for `BlockLocalRep`:

* `bsamp_rep_core1`: the data side of one prescription (the representation of
  `Y^{-1} ∑ G̃_p` with error `e₀ + W_max #(E ∩ J)/Y`), for arbitrary lower functions;
* `bsamp_rep_mono`, `bsamp_rep_K_mono`, `bsamp_rep_empty`, `bsamp_rep_insert`;
* `bsamp_box_rep`: the representation in one box with at most `K` prescriptions and error
  `(K + 1)(e₀ + 2 #(grid-bad)/Y + W_max #(high-word changes)/Y)`;
* `bsamp_rep_counted`: with counted deletions and one extra point, error
  `(K + 1)(e₀ + 2 G/Y + W_max T/Y + 1/Y)`.

Deviation from `costs_box_rep`: the error is multiplied by `K + 1` (one translation error per
prescription; the replaced points cost `1 + #prescriptions` each), and the box needs the high
words of all values to have length at least `m` (`htop`), `Q > 2^{m+1}` and one copy per group.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- Paper: c:ostrowski-sampling, assembly of one local representation, the data side of one
prescription. Copy of `PisotNumeration.COst.costs_rep_core` without the replacement of the summand, for
arbitrary lower functions `Fl`. -/
theorem bsamp_rep_core1 {sh : COstLShape} {ε N : ℝ} {k : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (pp : COstSPoly sh) (A₀ : ℤ) (L : ℕ) (bad E : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hOLH : OstrowskiLocalHypotheses fibOneA sh ε N
      (costsData fibOneA pp (csmp3Jg A₀ L bad) U Y hY w hw))
    (Gt : ℤ → ℂ) (hGt : ∀ z, ‖Gt z‖ ≤ 1) {e₀ : ℝ}
    (htr : ‖(Y : ℂ)⁻¹ * intervalSum A₀ L Gt - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w (A₀ + n)) Gt (A₀ + n)‖ ≤ e₀)
    (term : ℤ → ℂ) (hterm : ∀ y, ‖term y‖ ≤ 1)
    (tw : ℤ → ℕ → MvPolynomial (Fin 2) ℝ) (htw : ∀ y u, (tw y u).totalDegree ≤ k)
    (f : Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.nS → (Fin 2 → ℝ) → ℂ)
    (hf : ∀ b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f b j) ∧ ∀ y, ‖f b j y‖ ≤ 1)
    (Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ)
    (hprod : ∀ y ∈ csmp3Jg A₀ L bad, y ∉ E → ∀ u : ℕ, 1 ≤ u → u ≤ U →
      ∀ x : ℕ, 1 ≤ x → x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, 1 ≤ t → t ≤ costlT ε N →
      Gt (y + (x : ℤ) + (pp.Bp : ℤ) * (u : ℤ) * (t : ℤ)) = term y *
        csmp4Integrand (pp.Bp * u) (tw y u)
          (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
          Prod.fst (costlUpperV fibOneA sh ε N) f Fl x t) :
    ∃ data : COstLData sh, OstrowskiLocalHypotheses fibOneA sh ε N data ∧
    ∃ tw' : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw' ι).totalDegree ≤ k) ∧
    ∃ f' : Fin data.count → Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.nS →
        (Fin 2 → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f' ι b j) ∧ ∀ y, ‖f' ι b j y‖ ≤ 1) ∧
    ∃ term' : Fin data.count → ℂ, (∀ ι, ‖term' ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L Gt -
          ∑ ι, (data.mass ι : ℂ) * term' ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw' ι)
              (data.datum ι).P Prod.fst (costlUpperV fibOneA sh ε N) (f' ι) Fl‖ ≤
        e₀ + Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y := by
  classical
  set Jg := csmp3Jg A₀ L bad with hJg
  set D0 := costsData fibOneA pp Jg U Y hY w hw with hD0
  set keep : Fin D0.count → Prop := fun ι => (csmp2Atom Jg U ι).1.1 ∉ E with hkeep
  set OMf : ℤ → ℕ → ℂ := fun y u => cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (pp.Bp * u)
    (tw y u) (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
    Prod.fst (costlUpperV fibOneA sh ε N) f Fl with hOMf
  set LM : ℤ → ℂ := fun y =>
    csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w y) Gt y with hLM
  refine ⟨costsRestrict D0 keep, costs_olh_restrict hOLH keep,
    fun ι => tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2, fun ι => htw _ _,
    fun _ => f, fun _ b j => hf b j, fun ι => term (csmp2Atom Jg U ι).1.1, fun ι => hterm _, ?_⟩
  -- the data side
  have hS4 : ∑ ι, ((costsRestrict D0 keep).mass ι : ℂ) * term (csmp2Atom Jg U ι).1.1 *
      cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((costsRestrict D0 keep).datum ι).step
        (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((costsRestrict D0 keep).datum ι).P
        Prod.fst (costlUpperV fibOneA sh ε N) f Fl =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y) := by
    have h1 : ∀ ι : Fin D0.count, ((costsRestrict D0 keep).mass ι : ℂ) *
        term (csmp2Atom Jg U ι).1.1 *
        cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((costsRestrict D0 keep).datum ι).step
          (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((costsRestrict D0 keep).datum ι).P
          Prod.fst (costlUpperV fibOneA sh ε N) f Fl =
        (D0.mass ι : ℂ) * (fun p : ℤ × ℕ => if p.1 ∈ E then (0 : ℂ) else term p.1 * OMf p.1 p.2)
          (csmp2Atom Jg U ι).1 := by
      intro ι
      show ((if keep ι then D0.mass ι else 0 : ℝ) : ℂ) * _ * _ = _
      by_cases hι : (csmp2Atom Jg U ι).1.1 ∈ E
      · have : ¬ keep ι := fun h => h hι
        simp only [ite_eq_right this, ite_eq_left hι, Complex.ofReal_zero, zero_mul, mul_zero]
      · have : keep ι := hι
        simp only [ite_eq_left this, ite_eq_right hι]
        rw [mul_assoc]
        rfl
    refine (Finset.sum_congr rfl fun ι _ => h1 ι).trans ?_
    refine (costs_data_sum pp Jg U Y hY w hw
      (fun p : ℤ × ℕ => if p.1 ∈ E then (0 : ℂ) else term p.1 * OMf p.1 p.2)).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hyE : y ∈ E
    · simp only [ite_eq_left hyE, mul_zero]
      unfold cupMean
      simp
    · simp only [ite_eq_right hyE]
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
      csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w (A₀ + n)) Gt (A₀ + n) =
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
  rw [hS4]
  rw [hS3] at htr
  have t2 := norm_sub_le_norm_sub_add_norm_sub ((Y : ℂ)⁻¹ * intervalSum A₀ L Gt)
    ((Y : ℂ)⁻¹ * ∑ y ∈ Jg, LM y) ((Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y))
  linarith [htr, hdel]

/-! ### Monotonicity, short intervals, enlarging intervals -/

section mono

variable {sh : COstLShape} {ε N : ℝ} {k m : ℕ} {F : (Fin m → ℕ) → ℤ} {θ : ℝ} {K : ℕ} {Y : ℝ}
  {G : ℕ → ℂ} {J : Finset ℕ}

theorem bsamp_rep_mono {err err' : ℝ} (h : BlockLocalRep sh ε N k m F θ K Y G J err)
    (hle : err ≤ err') : BlockLocalRep sh ε N k m F θ K Y G J err' := by
  obtain ⟨np, hnp, data, hd, tw, htw, f, hf, term, hterm, disc, hdisc, bend, hbend, hb⟩ := h
  exact ⟨np, hnp, data, hd, tw, htw, f, hf, term, hterm, disc, hdisc, bend, hbend, hb.trans hle⟩

theorem bsamp_rep_K_mono {err : ℝ} {K' : ℕ} (h : BlockLocalRep sh ε N k m F θ K Y G J err)
    (hK : K ≤ K') : BlockLocalRep sh ε N k m F θ K' Y G J err := by
  obtain ⟨np, hnp, rest⟩ := h
  exact ⟨np, hnp.trans hK, rest⟩

/-- Short intervals: no prescription, error `#J/Y`. Copy of `PisotNumeration.COst.costs_rep_empty`. -/
theorem bsamp_rep_empty (hY : 0 < Y) (hG : ∀ n, ‖G n‖ ≤ 1) :
    BlockLocalRep sh ε N k m F θ K Y G J (J.card / Y) := by
  refine ⟨0, Nat.zero_le _, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p,
    fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p,
    fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p,
    fun p => Fin.elim0 p, ?_⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ y ∈ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hG y))
          (by positivity)
    _ = J.card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

/-- Enlarging the interval. Copy of `PisotNumeration.COst.costs_rep_insert`. -/
theorem bsamp_rep_insert {J' : Finset ℕ} {err : ℝ}
    (h : BlockLocalRep sh ε N k m F θ K Y G J err) (hJ : J ⊆ J') (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) :
    BlockLocalRep sh ε N k m F θ K Y G J' (err + (J' \ J).card / Y) := by
  obtain ⟨np, hnp, data, hd, tw, htw, f, hf, term, hterm, disc, hdisc, bend, hbend, hb⟩ := h
  refine ⟨np, hnp, data, hd, tw, htw, f, hf, term, hterm, disc, hdisc, bend, hbend, ?_⟩
  rw [← Finset.sum_sdiff hJ, mul_add]
  have h2 : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ ≤ (J' \ J).card / Y := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
    calc Y⁻¹ * ‖∑ y ∈ J' \ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J' \ J, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun y _ => hG y)) (by positivity)
      _ = (J' \ J).card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp
  rw [add_sub_assoc]
  refine (norm_add_le _ _).trans ?_
  linarith [h2, hb]

end mono

/-! ### The representation in one box -/

theorem bsamp_intervalSum_sum {ι : Type} (s : Finset ι) (A₀ : ℤ) (L : ℕ) (V : ι → ℤ → ℂ) :
    intervalSum A₀ L (fun z => ∑ q ∈ s, V q z) = ∑ q ∈ s, intervalSum A₀ L (V q) := by
  unfold intervalSum
  exact Finset.sum_comm

open Classical in
/-- Paper: c:ostrowski-sampling and Section `cllt:block-transfer`, the local representation in
one box after the prescription expansion. Copy of `PisotNumeration.COst.costs_box_rep`: every
prescription `q` is represented separately (`bsamp_rep_core1` for `bsampGt q`), and the sum of
the grid versions is the actual summand off the grid-bad points (`bsamp_Gt_sum_eq_act`). -/
theorem bsamp_box_rep {sh : COstLShape} {ε N : ℝ} {k : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (F : (Fin m → ℕ) → ℤ) (θ : ℝ) (hQm : (2 : ℝ) ^ (m + 1) < costlQ ε N) (hnS : sh.nS = 1)
    (hH : 1 ≤ costlH ε) {Jt : ℕ} (hHJ : costlH ε ≤ Jt)
    (hJ : Jt ≤ costlH ε + costlUpperCount sh ε) {Y : ℝ} (hY : 0 ≤ Y)
    (pp : COstSPoly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hOLH : OstrowskiLocalHypotheses fibOneA sh ε N
      (costsData fibOneA pp (csmp3Jg A₀ L bad) U Y hY w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈costlQ ε N ^ (5 : ℕ)⌉₊)
    (hVN : ∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z)
    (htop : ∀ i j (n : ℕ), n < L →
      costlh fibOneA ε N Jt + m ≤ fibTop (costsVN pp i j (A₀ + n)))
    {K : ℕ} (hK : Fintype.card (BsampP sh.ng Jt m) ≤ K)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat = bsampAct pp m F θ Q₀ (A₀ + n)) :
    BlockLocalRep sh ε N k m F θ K Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (((K : ℝ) + 1) * (e₀ + 2 * (((Finset.range L).filter (fun n : ℕ =>
          costsGridBad fibOneA pp ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => costsTermChange fibOneA pp
          (costlh fibOneA ε N Jt) (⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N) (A₀ + n))).card : ℝ) /
            Y)) := by
  set R := ⌈costlQ ε N ^ (5 : ℕ)⌉₊ with hRd
  set wmax := ⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N with hwmax
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ =>
    costsTermChange fibOneA pp (costlh fibOneA ε N Jt) wmax (A₀ + n))).image
      (fun n : ℕ => A₀ + n) with hE
  set GB := ((Finset.range L).filter (fun n : ℕ =>
    costsGridBad fibOneA pp ε N R Jt (A₀ + n))).card with hGBd
  set TC := ((Finset.range L).filter (fun n : ℕ => costsTermChange fibOneA pp
    (costlh fibOneA ε N Jt) wmax (A₀ + n))).card with hTCd
  set tw : ℤ → ℕ → MvPolynomial (Fin 2) ℝ := fun y u =>
    csmp4Twist Q₀ ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ) ((pp.Bp * u : ℕ) : ℝ) with htwd
  have htw : ∀ y u, (tw y u).totalDegree ≤ k := fun y u =>
    (csmp4_twist_degree _ _ _ _ _).trans hQ₀
  have hQ1 : 1 < costlQ ε N := by
    have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hLp1 : 1 ≤ costlh fibOneA ε N Jt := (costs_q_high fibOneA_bounded hQ1 (by omega)).2
  -- the factorization on retained translates
  have hprod : ∀ q : BsampP sh.ng Jt m, ∀ y ∈ csmp3Jg A₀ L bad, y ∉ E → ∀ u : ℕ, 1 ≤ u →
      u ≤ U → ∀ x : ℕ, 1 ≤ x → x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, 1 ≤ t → t ≤ costlT ε N →
      bsampGt pp ε N m F θ Q₀ hR Jt q (y + (x : ℤ) + (pp.Bp : ℤ) * (u : ℤ) * (t : ℤ)) =
        bsampTerm pp ε N m F θ Jt q y *
          csmp4Integrand (ι := Fin sh.ng × Fin (costlUpperCount sh ε)) (pp.Bp * u) (tw y u)
            (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
            Prod.fst (costlUpperV fibOneA sh ε N)
            (fun b _ => bsampFup ε N m F θ hR Jt q b.1 b.2)
            (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i (bsampLowF ε N m F θ Jt q i)) x t := by
    intro q y hy hyE u hu1 huU x hx1 hxN t ht1 htT
    obtain ⟨n, hnL, -, rfl⟩ := csmp3Jg_mem hy
    have hnot : ¬ costsTermChange fibOneA pp (costlh fibOneA ε N Jt) wmax (A₀ + n) := by
      intro hc
      exact hyE (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hnL, hc⟩, rfl⟩)
    have hwle : x + pp.Bp * u * t ≤ wmax := by
      have : pp.Bp * u * t ≤ pp.Bp * U * costlT ε N :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ huU) htT
      omega
    have hz : A₀ + n + (x : ℤ) + (pp.Bp : ℤ) * (u : ℤ) * (t : ℤ) =
        A₀ + n + (x : ℕ) + ((pp.Bp * u : ℕ) : ℤ) * ((t : ℕ) : ℤ) := by push_cast; ring
    rw [hz]
    refine bsamp_Gt_factor pp ε N m F θ Q₀ hR Jt q _ _ _ _ _ ?_ ?_
    · rw [htwd, csmp4_twist_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      push_cast
      ring
    · unfold bsampTerm
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      congr 1
      refine bsamp_high_congr m hm F _ (by omega) _ fun l hl => ?_
      by_contra hne
      apply hnot
      refine ⟨i, j, x + pp.Bp * u * t, hwle, l - 1, by omega, ?_⟩
      have e1 : A₀ + n + ((x + pp.Bp * u * t : ℕ) : ℤ) =
          A₀ + n + (x : ℕ) + ((pp.Bp * u : ℕ) : ℤ) * ((t : ℕ) : ℤ) := by push_cast; ring
      rw [e1, fib_digit, fib_digit, show l - 1 + 1 = l by omega]
      exact hne
  -- one representation per prescription
  have hcore : ∀ q : BsampP sh.ng Jt m,
      ∃ data : COstLData sh, OstrowskiLocalHypotheses fibOneA sh ε N data ∧
      ∃ tw' : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw' ι).totalDegree ≤ k) ∧
      ∃ f' : Fin data.count → Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.nS →
          (Fin 2 → ℝ) → ℂ,
        (∀ ι b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f' ι b j) ∧
          ∀ y, ‖f' ι b j y‖ ≤ 1) ∧
      ∃ term' : Fin data.count → ℂ, (∀ ι, ‖term' ι‖ ≤ 1) ∧
        ‖(Y : ℂ)⁻¹ * intervalSum A₀ L (bsampGt pp ε N m F θ Q₀ hR Jt q) -
            ∑ ι, (data.mass ι : ℂ) * term' ι *
              cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw' ι)
                (data.datum ι).P Prod.fst (costlUpperV fibOneA sh ε N) (f' ι)
                (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i
                  ⟨bsampDisc ε N m F θ Jt q i,
                    blockRet m F (costlh fibOneA ε N 1) (ccharSign i * θ)
                      (bsampBend m Jt q i)⟩)‖ ≤
          e₀ + Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) /
            Y := fun q =>
    bsamp_rep_core1 hY pp A₀ L bad E U w hw hWmax hOLH (bsampGt pp ε N m F θ Q₀ hR Jt q)
      (bsampGt_norm pp ε N m F θ Q₀ hR Jt q)
      (htr _ (bsampGt_norm pp ε N m F θ Q₀ hR Jt q))
      (bsampTerm pp ε N m F θ Jt q) (bsampTerm_norm pp ε N m F θ Jt q) tw htw
      (fun (b : Fin sh.ng × Fin (costlUpperCount sh ε)) _ => bsampFup ε N m F θ hR Jt q b.1 b.2)
      (fun b _ => ⟨bsampFup_grid ε N m F θ hR Jt q b.1 b.2,
        bsampFup_norm ε N m F θ hR Jt q b.1 b.2⟩)
      (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i (bsampLowF ε N m F θ Jt q i))
      (hprod q)
  choose data hdata tw' htw' f' hf' term' hterm' hbound using hcore
  set np := Fintype.card (BsampP sh.ng Jt m) with hnp
  set eqv : Fin np ≃ BsampP sh.ng Jt m := (Fintype.equivFin _).symm with heqv
  refine ⟨np, hK, fun p => data (eqv p), fun p => hdata _, fun p => tw' (eqv p),
    fun p => htw' _, fun p => f' (eqv p), fun p => hf' _, fun p => term' (eqv p),
    fun p => hterm' _, fun p => bsampDisc ε N m F θ Jt (eqv p),
    fun p i r w => bsampDisc_norm ε N m F θ Jt (eqv p) i r w,
    fun p => bsampBend m Jt (eqv p), fun p i u u' => bsampBend_norm m Jt (eqv p) i u u', ?_⟩
  set S : BsampP sh.ng Jt m → ℂ := fun q => ∑ ι, ((data q).mass ι : ℂ) * term' q ι *
    cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((data q).datum ι).step (tw' q ι)
      ((data q).datum ι).P Prod.fst (costlUpperV fibOneA sh ε N) (f' q ι)
      (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i
        ⟨bsampDisc ε N m F θ Jt q i,
          blockRet m F (costlh fibOneA ε N 1) (ccharSign i * θ) (bsampBend m Jt q i)⟩)
    with hSd
  have hsumS : ∑ p : Fin np, S (eqv p) = ∑ q, S q := Equiv.sum_comp eqv S
  show ‖(Y : ℂ)⁻¹ * ∑ y ∈ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat), G y -
    ∑ p : Fin np, S (eqv p)‖ ≤ _
  rw [hsumS]
  set Gs : ℤ → ℂ := fun z => ∑ q, bsampGt pp ε N m F θ Q₀ hR Jt q z with hGs
  have hY0 : ‖(Y : ℂ)⁻¹‖ = Y⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hY]
  have hYi : 0 ≤ Y⁻¹ := inv_nonneg.mpr hY
  -- replacement cost
  have hGsn : ∀ z, ‖Gs z‖ ≤ np := fun z => by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q, ‖bsampGt pp ε N m F θ Q₀ hR Jt q z‖ ≤ ∑ _q : BsampP sh.ng Jt m, (1 : ℝ) :=
          Finset.sum_le_sum fun q _ => bsampGt_norm pp ε N m F θ Q₀ hR Jt q z
      _ = np := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcnt : ((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gs (A₀ + n))).card ≤
      GB := by
    refine Finset.card_le_card fun n hn => ?_
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    by_contra hgb
    apply hn.2
    have hnL := Finset.mem_range.mp hn.1
    rw [hGact n hnL]
    symm
    refine bsamp_Gt_sum_eq_act pp ε N m F θ Q₀ hR Jt hm hnS hQm hH hHJ hJ _
      (fun i j => hVN i j _ (by omega)) (fun i j => htop i j n hnL) ?_
    intro i j kk hkk hin
    exact hgb ⟨i, j, kk, hkk, hin⟩
  have hrep : ‖(Y : ℂ)⁻¹ * ∑ y ∈ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat), G y -
      (Y : ℂ)⁻¹ * intervalSum A₀ L Gs‖ ≤ ((np : ℝ) + 1) * (GB : ℝ) / Y := by
    rw [Finset.sum_image (fun a _ b _ h => by
      have : (A₀ + (a : ℤ)).toNat = (A₀ + (b : ℤ)).toNat := h
      omega)]
    unfold intervalSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hY0]
    have he : ∑ n ∈ Finset.range L, (G (A₀ + (n : ℤ)).toNat - Gs (A₀ + n)) =
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gs (A₀ + n)),
          (G (A₀ + (n : ℤ)).toNat - Gs (A₀ + n)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; rw [h, sub_self]
    rw [he]
    have hcnt' : (((Finset.range L).filter
        (fun n : ℕ => G (A₀ + n).toNat ≠ Gs (A₀ + n))).card : ℝ) ≤ GB := by
      exact_mod_cast hcnt
    calc Y⁻¹ * ‖∑ n ∈ (Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gs (A₀ + n)),
          (G (A₀ + (n : ℤ)).toNat - Gs (A₀ + n))‖
        ≤ Y⁻¹ * ∑ _n ∈ (Finset.range L).filter
            (fun n : ℕ => G (A₀ + n).toNat ≠ Gs (A₀ + n)), ((np : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun n _ => ?_)) hYi
          calc ‖G (A₀ + (n : ℤ)).toNat - Gs (A₀ + n)‖ ≤ ‖G (A₀ + (n : ℤ)).toNat‖ +
                ‖Gs (A₀ + n)‖ := norm_sub_le _ _
            _ ≤ 1 + np := add_le_add (hG _) (hGsn _)
            _ = (np : ℝ) + 1 := add_comm _ _
      _ = Y⁻¹ * ((((Finset.range L).filter
            (fun n : ℕ => G (A₀ + n).toNat ≠ Gs (A₀ + n))).card : ℝ) * ((np : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Y⁻¹ * ((GB : ℝ) * ((np : ℝ) + 1)) := by gcongr
      _ = ((np : ℝ) + 1) * (GB : ℝ) / Y := by rw [div_eq_inv_mul]; ring
  -- the high-word deletions
  have h2 : (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) ≤ TC := by
    have : ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card ≤ TC := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      obtain ⟨n', hn', he⟩ := Finset.mem_image.mp hn.2
      rw [Finset.mem_filter] at hn'
      have : n' = n := by omega
      rw [← this]
      exact hn'.2
    exact_mod_cast this
  have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
  have he0 : 0 ≤ e₀ := (norm_nonneg _).trans (htr (fun _ => 0) (fun _ => by simp))
  have hdata' : ∀ q, ‖(Y : ℂ)⁻¹ * intervalSum A₀ L (bsampGt pp ε N m F θ Q₀ hR Jt q) - S q‖ ≤
      e₀ + Wmax * (TC : ℝ) / Y := fun q => by
    refine (hbound q).trans ?_
    have : Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y ≤
        Wmax * (TC : ℝ) / Y := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hWm) hYi
    linarith
  have hsplit : (Y : ℂ)⁻¹ * ∑ y ∈ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat), G y -
      ∑ q, S q = ((Y : ℂ)⁻¹ * ∑ y ∈ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat), G y -
        (Y : ℂ)⁻¹ * intervalSum A₀ L Gs) +
      ∑ q, ((Y : ℂ)⁻¹ * intervalSum A₀ L (bsampGt pp ε N m F θ Q₀ hR Jt q) - S q) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hGs,
      bsamp_intervalSum_sum Finset.univ A₀ L (fun q z => bsampGt pp ε N m F θ Q₀ hR Jt q z)]
    ring
  have hsum2 : ‖∑ q, ((Y : ℂ)⁻¹ * intervalSum A₀ L (bsampGt pp ε N m F θ Q₀ hR Jt q) - S q)‖ ≤
      (np : ℝ) * (e₀ + Wmax * (TC : ℝ) / Y) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q, ‖(Y : ℂ)⁻¹ * intervalSum A₀ L (bsampGt pp ε N m F θ Q₀ hR Jt q) - S q‖
        ≤ ∑ _q : BsampP sh.ng Jt m, (e₀ + Wmax * (TC : ℝ) / Y) :=
          Finset.sum_le_sum fun q _ => hdata' q
      _ = (np : ℝ) * (e₀ + Wmax * (TC : ℝ) / Y) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hK' : (np : ℝ) ≤ K := by exact_mod_cast hK
  have hGB0 : 0 ≤ (GB : ℝ) / Y := div_nonneg (Nat.cast_nonneg _) hY
  have hTC0 : 0 ≤ Wmax * (TC : ℝ) / Y := div_nonneg (mul_nonneg hWm (Nat.cast_nonneg _)) hY
  have e1 : ((np : ℝ) + 1) * (GB : ℝ) / Y = ((np : ℝ) + 1) * ((GB : ℝ) / Y) := by ring
  have e2 : 2 * (GB : ℝ) / Y = 2 * ((GB : ℝ) / Y) := by ring
  rw [e1] at hrep
  rw [e2]
  have hnp0 : (0 : ℝ) ≤ np := Nat.cast_nonneg _
  have f1 : ((np : ℝ) + 1) * ((GB : ℝ) / Y) ≤ ((K : ℝ) + 1) * (2 * ((GB : ℝ) / Y)) := by
    nlinarith
  have f2 : (np : ℝ) * (e₀ + Wmax * (TC : ℝ) / Y) ≤ ((K : ℝ) + 1) * (e₀ + Wmax * (TC : ℝ) / Y) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith [hrep, hsum2, f1, f2]

open Classical in
/-- Paper: c:ostrowski-sampling, the representation on `J` from one box `[A₀, A₀ + L) ⊆ J`
(missing at most one point of `J`) with `G` grid-bad and `T` high-word-change points. Copy of
`PisotNumeration.COst.costs_rep_counted` with the factor `K + 1`. -/
theorem bsamp_rep_counted {sh : COstLShape} {ε N : ℝ} {k : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (F : (Fin m → ℕ) → ℤ) (θ : ℝ) (hQm : (2 : ℝ) ^ (m + 1) < costlQ ε N) (hnS : sh.nS = 1)
    (hH : 1 ≤ costlH ε) {Jt : ℕ} (hHJ : costlH ε ≤ Jt)
    (hJ : Jt ≤ costlH ε + costlUpperCount sh ε) {Y : ℝ} (hY : 0 < Y)
    (pp : COstSPoly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hOLH : OstrowskiLocalHypotheses fibOneA sh ε N
      (costsData fibOneA pp (csmp3Jg A₀ L bad) U Y hY.le w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈costlQ ε N ^ (5 : ℕ)⌉₊)
    (hVN : ∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z)
    (htop : ∀ i j (n : ℕ), n < L →
      costlh fibOneA ε N Jt + m ≤ fibTop (costsVN pp i j (A₀ + n)))
    {K : ℕ} (hK : Fintype.card (BsampP sh.ng Jt m) ≤ K)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat = bsampAct pp m F θ Q₀ (A₀ + n))
    (J : Finset ℕ) (hJsub : (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat) ⊆ J)
    (hJdiff : (J \ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat)).card ≤ 1)
    {GB TC : ℝ}
    (hGB : (((Finset.range L).filter (fun n : ℕ =>
      costsGridBad fibOneA pp ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt (A₀ + n))).card : ℝ) ≤ GB)
    (hTC : (((Finset.range L).filter (fun n : ℕ => costsTermChange fibOneA pp
      (costlh fibOneA ε N Jt) (⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N) (A₀ + n))).card : ℝ) ≤ TC) :
    BlockLocalRep sh ε N k m F θ K Y G J
      (((K : ℝ) + 1) * (e₀ + 2 * GB / Y + Wmax * TC / Y + 1 / Y)) := by
  have h1 := bsamp_box_rep (k := k) m hm F θ hQm hnS hH hHJ hJ hY.le pp Q₀ hQ₀ A₀ hA₀ L bad U
    w hw hWmax hOLH htr hR hVN htop hK G hG hGact
  have h2 := bsamp_rep_insert h1 hJsub hY hG
  refine bsamp_rep_mono h2 ?_
  have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
  have e1 : 2 * (((Finset.range L).filter (fun n : ℕ =>
      costsGridBad fibOneA pp ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt (A₀ + n))).card : ℝ) / Y ≤
      2 * GB / Y := by gcongr
  have e2 : Wmax * (((Finset.range L).filter (fun n : ℕ => costsTermChange fibOneA pp
      (costlh fibOneA ε N Jt) (⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N) (A₀ + n))).card : ℝ) / Y ≤
      Wmax * TC / Y := by gcongr
  have e3 : ((J \ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat)).card : ℝ) / Y ≤
      1 / Y := by
    gcongr
    exact_mod_cast hJdiff
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hY1 : 0 ≤ 1 / Y := by positivity
  set X0 := e₀ + 2 * (((Finset.range L).filter (fun n : ℕ =>
      costsGridBad fibOneA pp ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt (A₀ + n))).card : ℝ) / Y +
      Wmax * (((Finset.range L).filter (fun n : ℕ => costsTermChange fibOneA pp
      (costlh fibOneA ε N Jt) (⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N) (A₀ + n))).card : ℝ) / Y
  have hX : X0 ≤ e₀ + 2 * GB / Y + Wmax * TC / Y := by linarith
  have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by linarith
  calc ((K : ℝ) + 1) * X0 + ((J \ (Finset.range L).image
        (fun n : ℕ => (A₀ + n).toNat)).card : ℝ) / Y
      ≤ ((K : ℝ) + 1) * (e₀ + 2 * GB / Y + Wmax * TC / Y) + ((K : ℝ) + 1) * (1 / Y) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hX hK0) (e3.trans ?_)
        nlinarith
    _ = ((K : ℝ) + 1) * (e₀ + 2 * GB / Y + Wmax * TC / Y + 1 / Y) := by ring

end GelfondSarnak.LocalLaws
