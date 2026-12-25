import GelfondSarnak.PisotNumeration.COstSData
import GelfondSarnak.PisotNumeration.CSmp4Core

/-!
# Ostrowski sampling: the abstract assembly of one local representation

Paper, proof of Proposition `c:ostrowski-sampling`: "These replacements and exclusions are
made before adaptive translations." together with the proof of `c:arithmetic-sampling`: "For
each terminal change delete the `y` within `2Y^{3τ}` of it … On the retained set the positive
terminal word … is constant under all ensuing translations … Unused upper labels are assigned
the constant value one".

`costs_rep_core`: if on all translates `y + x + B_p u t` of every retained atom `(y, u)`
(`y ∉ E`) the grid version `G̃` of the summand is `term y` times the integrand of the original
mean, then `Y^{-1} ∑_{y ∈ J} G(y)` admits the local representation `COstCharLocalRep` with error
`e₀ + 2 #{G ≠ G̃}/Y + W_max #(E ∩ J)/Y`, where `e₀` is the translation error of `G̃`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- Paper: c:ostrowski-sampling, assembly of one local representation. -/
theorem costs_rep_core {sh : COstLShape} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} (hY : 0 ≤ Y) (pp : COstSPoly sh) (A₀ : ℤ)
    (hA₀ : 0 ≤ A₀) (L : ℕ) (bad E : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hOLH : OstrowskiLocalHypotheses a sh ε N (costsData a pp (csmp3Jg A₀ L bad) U Y hY w hw))
    (Gt : ℤ → ℂ) (hGt : ∀ z, ‖Gt z‖ ≤ 1) {e₀ : ℝ}
    (htr : ‖(Y : ℂ)⁻¹ * intervalSum A₀ L Gt - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w (A₀ + n)) Gt (A₀ + n)‖ ≤ e₀)
    (term : ℤ → ℂ) (hterm : ∀ y, ‖term y‖ ≤ 1)
    (tw : ℤ → ℕ → MvPolynomial (Fin 2) ℝ) (htw : ∀ y u, (tw y u).totalDegree ≤ k)
    (f : Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.nS → (Fin 2 → ℝ) → ℂ)
    (hf : ∀ b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f b j) ∧ ∀ y, ‖f b j y‖ ≤ 1)
    (hprod : ∀ y ∈ csmp3Jg A₀ L bad, y ∉ E → ∀ u : ℕ, 1 ≤ u → u ≤ U →
      ∀ x : ℕ, 1 ≤ x → x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, 1 ≤ t → t ≤ costlT ε N →
      Gt (y + (x : ℤ) + (pp.Bp : ℤ) * (u : ℤ) * (t : ℤ)) = term y *
        csmp4Integrand (pp.Bp * u) (tw y u)
          (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
          Prod.fst (costlUpperV a sh ε N) f
          (fun i j => costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (en j)))) x t)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    COstCharLocalRep a sh ε N k θ en Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y) := by
  classical
  set Jg := csmp3Jg A₀ L bad with hJg
  set D0 := costsData a pp Jg U Y hY w hw with hD0
  set keep : Fin D0.count → Prop := fun ι => (csmp2Atom Jg U ι).1.1 ∉ E with hkeep
  set Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ :=
    fun i j => costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (en j))) with hFl
  set OMf : ℤ → ℕ → ℂ := fun y u => cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (pp.Bp * u)
    (tw y u) (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
    Prod.fst (costlUpperV a sh ε N) f Fl with hOMf
  set LM : ℤ → ℂ := fun y =>
    csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w y) Gt y with hLM
  refine ⟨costsRestrict D0 keep, costs_olh_restrict hOLH keep,
    fun ι => tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2, fun ι => htw _ _,
    fun _ => f, fun _ b j => hf b j, fun ι => term (csmp2Atom Jg U ι).1.1, fun ι => hterm _, ?_⟩
  -- the data side
  have hS4 : ∑ ι, ((costsRestrict D0 keep).mass ι : ℂ) * term (csmp2Atom Jg U ι).1.1 *
      cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((costsRestrict D0 keep).datum ι).step
        (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((costsRestrict D0 keep).datum ι).P
        Prod.fst (costlUpperV a sh ε N) f Fl =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y) := by
    have h1 : ∀ ι : Fin D0.count, ((costsRestrict D0 keep).mass ι : ℂ) *
        term (csmp2Atom Jg U ι).1.1 *
        cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((costsRestrict D0 keep).datum ι).step
          (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((costsRestrict D0 keep).datum ι).P
          Prod.fst (costlUpperV a sh ε N) f Fl =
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
    refine (costs_data_sum pp Jg U Y hY w hw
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

end GelfondSarnak.PisotNumeration.COst
