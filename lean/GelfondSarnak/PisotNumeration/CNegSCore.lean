import GelfondSarnak.PisotNumeration.CSmp4Core
import GelfondSarnak.PisotNumeration.CNegDefs

/-!
# Case (B) sampling: the assembly of one local representation

Paper, proof of Proposition `c:arithmetic-sampling`, case (B): the analogue of
`csmp4_rep_core` for the local representation of case (B) (`CNegLocalRep`): the four tests of
case (B) (`CNegLocalHyp`), the upper coordinates `cnegUpperV` (positive and negative labels),
the lower values `cnegLowerValue`, and grid functions and terminal constants that may depend
on the atom (through its base point `y`; this carries the frozen index of the deep reading).

* `cnegS_hyp_restrict`: deleting atoms keeps the tests of case (B);
* `cnegS_rep_core`: the assembly.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Deleting atoms keeps the tests of case (B). -/
theorem cnegS_hyp_restrict {sh : CSampLocalShape β} {ε N : ℝ}
    {data : CSampLocalData sh} (h : CNegLocalHyp sh ε N data)
    (keep : Fin data.count → Prop) [DecidablePred keep] :
    CNegLocalHyp sh ε N (csmp4Restrict data keep) where
  pos := csmp4_plh_restrict h.pos keep
  root ι hι := h.root ι (csmp4_restrict_pos data keep hι)
  affine ι hι := h.affine ι (csmp4_restrict_pos data keep hι)
  slope := by
    obtain ⟨bad, hb, hg⟩ := h.slope
    exact ⟨bad, le_trans (Finset.sum_le_sum fun ι _ => csmp4_restrict_mass_le data keep ι) hb,
      fun ι hι hnb => hg ι (csmp4_restrict_pos data keep hι) hnb⟩

/-- Paper: c:arithmetic-sampling, case (B), assembly of one local representation. If on all
translates `y + x + D_* u t` of every retained atom `(y, u)` (`y ∉ E`) the grid version `G̃` of
the summand is the terminal constant `term y` times the integrand of the original mean of case
(B) (with grid functions `f y`), then `Y^{-1} ∑_{y ∈ J} G(y)` admits the local representation of
case (B) with error `e₀ + 2 #{G ≠ G̃}/Y + W_max #(E ∩ J)/Y`. -/
theorem cnegS_rep_core {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} (hY : 0 ≤ Y) (hY1 : 0 < Y) (pp : CSmp2Poly sh) (A₀ : ℤ)
    (hA₀ : 0 ≤ A₀) (L : ℕ) (bad E : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : CNegLocalHyp sh ε N (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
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
          Prod.fst (cnegUpperV ε N) (f y)
          (fun i j => cnegLowerValue β sh.g₀ ε N i (cnegLower (ccharSign i * θ (en j)))) x t)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    CNegLocalRep sh ε N k θ en Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y) := by
  classical
  set Jg := csmp3Jg A₀ L bad with hJg
  set D0 := csmp2Data pp Jg U Y hY w hw with hD0
  set keep : Fin D0.count → Prop := fun ι => (csmp2Atom Jg U ι).1.1 ∉ E with hkeep
  set Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ :=
    fun i j => cnegLowerValue β sh.g₀ ε N i (cnegLower (ccharSign i * θ (en j))) with hFl
  set OMf : ℤ → ℕ → ℂ := fun y u => cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (pp.Dst * u)
    (tw y u) (fun i j => csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
    Prod.fst (cnegUpperV ε N) (f y) Fl with hOMf
  set LM : ℤ → ℂ := fun y =>
    csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w y) Gt y with hLM
  refine ⟨csmp4Restrict D0 keep, cnegS_hyp_restrict hPLH keep,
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
