import GelfondSarnak.LocalLaws.MixedLargeQSAff
import GelfondSarnak.LocalLaws.MixedLargeQSTrans
import GelfondSarnak.LocalLaws.MixedLargeSOrd
import GelfondSarnak.PisotNumeration.COstSRep

/-!
# Mixed character bounds, case Q: the data measure and one local representation

Paper, Appendix `pisot-laws.tex`, end of Section `cllt:mixed-translation`: "Henceforth data
are these retained `y, u` with mass `𝒲(y,u)/(YU)`, of total mass at most two.", and Section
`cllt:mixed-tests`: "At a data point the model is `P_{ij}(z) = R_{ij}(y + z)` with leading
coefficient `C_i`, and the twist is `∑_i (−1)^{i−1} D(m_i(y+z))` at `z = x + dt`."

* `mixedQ_intValued_int`: an integer-valued polynomial (at the positive integers) is integral at
  all integers (backward forward differences);
* `MixedQSPoly`, `mixedQDatum`, `mixedQDataOf`: the data measure on the atoms `(y, u)`, with
  `P_{i0}(z) = P(m_i(y+z))`, `C_i = A m_i^s`, `d = B₀D₀u`, `Ω_i(x) = d m_i P'(m_i(y+x))`;
* `mixedQ_hyp_restrict`, `mixedQ_hyp_empty`: deleting atoms keeps the tests of case Q, and the
  empty measure satisfies them;
* `mixedQ_rep_core`: the abstract assembly of one local representation `MixedCharLocalRepQ`
  (the case-Q analogue of `PisotNumeration.COst.costs_rep_core`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Polynomial

/-! ## Integrality at all integers -/

/-- If `P(x + k)` is integral for `k = 1, …, deg P + 1`, then `P(x)` is integral (the
`(deg P + 1)`-st forward difference at `x` vanishes). -/
theorem mixedQ_int_back (P : Polynomial ℚ) (x : ℚ)
    (h : ∀ k ∈ range (P.natDegree + 1), ∃ m : ℤ, P.eval (x + ((k + 1 : ℕ) : ℚ)) = m) :
    ∃ m : ℤ, P.eval x = m := by
  choose! m hm using h
  have h0 := congr_fun (Polynomial.fwdDiff_iter_degree_add_one_eq_zero P) x
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ'] at h0
  set d := P.natDegree with hd
  have hk : ∀ k ∈ range (d + 1), (((-1 : ℤ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℤ)) •
      P.eval (x + (k + 1 : ℕ) • (1 : ℚ))) =
      (((-1 : ℤ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℤ) * m k : ℤ) : ℚ) := by
    intro k hk
    rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hmk := hm k hk
    push_cast at hmk ⊢
    rw [hmk]
  rw [Finset.sum_congr rfl hk] at h0
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_smul, add_zero,
    Pi.zero_apply] at h0
  rw [zsmul_eq_mul] at h0
  refine ⟨-((-1 : ℤ) ^ (d + 1) * ∑ k ∈ range (d + 1),
    (-1 : ℤ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℤ) * m k), ?_⟩
  have hsq : ((-1 : ℚ) ^ (d + 1)) * ((-1 : ℚ) ^ (d + 1)) = 1 := by
    rw [← mul_pow]; norm_num
  have h' : ((-1 : ℚ) ^ (d + 1)) * P.eval x =
      -(((∑ k ∈ range (d + 1), (-1 : ℤ) ^ (d + 1 - (k + 1)) *
        ((d + 1).choose (k + 1) : ℤ) * m k : ℤ)) : ℚ) := by
    push_cast at h0 ⊢
    linarith
  push_cast at h' ⊢
  calc P.eval x = ((-1 : ℚ) ^ (d + 1)) * (((-1 : ℚ) ^ (d + 1)) * P.eval x) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = _ := by rw [h']; ring

/-- An integer-valued polynomial (at the positive integers) is integral at every integer. -/
theorem mixedQ_intValued_int {P : Polynomial ℚ} (hP : IntValuedPos P) (n : ℤ) :
    ∃ m : ℤ, P.eval (n : ℚ) = m := by
  have hnat := mixeds_integerValued hP
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, hm⟩ := hnat n.toNat
    refine ⟨m, ?_⟩
    have : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [← this]; exact hm
  · -- strong induction on `−n`
    have key : ∀ k : ℕ, ∀ j : ℕ, j ≤ k → ∃ m : ℤ, P.eval (-(j : ℚ)) = m := by
      intro k
      induction k with
      | zero =>
        intro j hj
        obtain ⟨m, hm⟩ := hnat 0
        refine ⟨m, ?_⟩
        rw [show j = 0 by omega]; simpa using hm
      | succ k ih =>
        intro j hj
        rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
        · exact ih j (by omega)
        · have hj' : j = k + 1 := by omega
          subst hj'
          refine mixedQ_int_back P _ fun i _ => ?_
          rcases Nat.lt_or_ge i (k + 1) with hik | hik
          · obtain ⟨m, hm⟩ := ih (k - i) (by omega)
            refine ⟨m, ?_⟩
            have e : -(((k + 1 : ℕ) : ℚ)) + ((i + 1 : ℕ) : ℚ) = -((k - i : ℕ) : ℚ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [e]; exact hm
          · obtain ⟨m, hm⟩ := hnat (i - k)
            refine ⟨m, ?_⟩
            have e : -(((k + 1 : ℕ) : ℚ)) + ((i + 1 : ℕ) : ℚ) = ((i - k : ℕ) : ℚ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [e]; exact hm
    obtain ⟨m, hm⟩ := key (-n).toNat (-n).toNat le_rfl
    refine ⟨m, ?_⟩
    have : (((-n).toNat : ℕ) : ℚ) = -(n : ℚ) := by
      have h1 : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      have h2 : ((((-n).toNat : ℕ) : ℤ) : ℚ) = ((-n : ℤ) : ℚ) := by rw [h1]
      push_cast at h2; exact h2
    rw [this, neg_neg] at hm
    exact hm

/-- `P(m(y+z))` is integral at every integer `z`. -/
theorem mixedQPoly_integral_all {P : Polynomial ℚ} (hP : IntValuedPos P) (m y z : ℤ) :
    ∃ k : ℤ, (mixedQPoly P m y).eval (z : ℝ) = k := by
  rw [mixedQPoly_eval_int]
  obtain ⟨k, hk⟩ := mixedQ_intValued_int hP (m * (y + z))
  refine ⟨k, ?_⟩
  have e : ((m : ℚ) * ((y : ℚ) + z)) = ((m * (y + z) : ℤ) : ℚ) := by push_cast; ring
  rw [e, hk]; push_cast; rfl

/-! ## The data measure -/

/-- The parameters of the case-Q sampling which do not depend on the sample point: the
polynomial `P` (degree `s`), the factor `B₀ ≥ 1`, the step factor `D₀ ≥ 1` and the multipliers
`m_i ≠ 0`. -/
structure MixedQSPoly (sh : MixedQShape) where
  P : Polynomial ℚ
  deg : P.natDegree = sh.s
  B₀ : ℕ
  B₀_pos : 1 ≤ B₀
  D₀ : ℕ
  D₀_pos : 1 ≤ D₀
  mm : Fin sh.ng → ℤ
  mm_ne : ∀ i, mm i ≠ 0

variable {sh : MixedQShape}

/-- Paper: `cllt:mixed-tests`. The datum of case Q at the sample point `y` and the step
parameter `u ≥ 1`: `P_{i0}(z) = P(m_i(y+z))`, `C_i = A m_i^s`, `d = B₀D₀u`,
`Ω_i(x) = d m_i P'(m_i(y+x))`. -/
def mixedQDatum (pp : MixedQSPoly sh) (y : ℤ) (u : ℕ) (hu : 1 ≤ u) : MixedQDatum sh where
  P i _ := mixedQPoly pp.P (pp.mm i) y
  lead i := (pp.P.leadingCoeff : ℝ) * (pp.mm i : ℝ) ^ sh.s
  degree_eq i _ := by rw [mixedQPoly_natDegree (pp.mm_ne i), pp.deg]
  lead_eq i _ := by rw [mixedQPoly_leadingCoeff (pp.mm_ne i), pp.deg]
  step := pp.B₀ * pp.D₀ * u
  step_pos := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by have := pp.B₀_pos; omega)
      (by have := pp.D₀_pos; omega)) (by omega))
  slope x i := mixedQOmega pp.P pp.B₀ pp.D₀ u (pp.mm i) y x

/-- Paper: `cllt:mixed-translation`. The data measure on the atoms `(y, u) ∈ J_g × [1, U]`
with masses `w(y,u)/(YU)`. -/
def mixedQDataOf (pp : MixedQSPoly sh) (Jg : Finset ℤ) (U : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) : MixedQData sh where
  count := (csmp2Atoms Jg U).card
  mass ι := w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U)
  mass_nonneg ι := div_nonneg (hw _ _) (by positivity)
  datum ι := mixedQDatum pp (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2
    (csmp2Atoms_u (csmp2Atom Jg U ι))

section data

variable (pp : MixedQSPoly sh) (Jg : Finset ℤ) (U : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
  (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)

/-- `∑_ι mass_ι G(ι) = Y^{−1} ∑_{y ∈ J_g} 𝔼_{u∈[U]} w(y,u) G(y,u)`. -/
theorem mixedQ_data_sum_real (G : ℤ × ℕ → ℝ) :
    ∑ ι, (mixedQDataOf pp Jg U Y hY w hw).mass ι * G (csmp2Atom Jg U ι).1 =
      Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => w y u * G (y, u.toNat)) := by
  have h := csmp2_sum_atoms Jg U (fun p => w p.1 p.2 / (Y * U) * G p)
  simp only at h
  change ∑ ι, w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) *
    G (csmp2Atom Jg U ι).1 = _
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold cupRealMean
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Int.toNat_natCast]
  rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_inv]
  ring

/-- Complex sums over the data indices are sums over the atoms. -/
theorem mixedQ_data_sum (H : ℤ × ℕ → ℂ) :
    ∑ ι, ((mixedQDataOf pp Jg U Y hY w hw).mass ι : ℂ) * H (csmp2Atom Jg U ι).1 =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, cupMean U (fun u => (w y u : ℂ) * H (y, u.toNat)) := by
  have h := csmp2_sum_atoms Jg U (fun p => ((w p.1 p.2 / (Y * U) : ℝ) : ℂ) * H p)
  simp only at h
  change ∑ ι, ((w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) : ℝ) : ℂ) *
    H (csmp2Atom Jg U ι).1 = _
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold cupMean
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Int.toNat_natCast]
  push_cast
  ring

/-- The total mass of the data measure. -/
theorem mixedQ_data_mass :
    ∑ ι, (mixedQDataOf pp Jg U Y hY w hw).mass ι = Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (w y) := by
  have h := mixedQ_data_sum_real pp Jg U Y hY w hw (fun _ => 1)
  simp only [mul_one] at h
  rw [h]

/-- Paper: `cllt:mixed-translation`, total mass at most two. -/
theorem mixedQ_mass_le_two (A₀ : ℤ) (L : ℕ) (bad : Finset ℤ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u)
    (h2 : Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
      cupRealMean U (w (A₀ + n)) ≤ 2) :
    ∑ ι, (mixedQDataOf pp (csmp3Jg A₀ L bad) U Y hY w hw).mass ι ≤ 2 := by
  rw [mixedQ_data_mass, csmp3Jg_sum]
  exact h2

/-- An atom of positive mass has a nonzero weight. -/
theorem mixedQ_mass_pos (ι : Fin (mixedQDataOf pp Jg U Y hY w hw).count)
    (hι : 0 < (mixedQDataOf pp Jg U Y hY w hw).mass ι) :
    w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 ≠ 0 := by
  intro h0
  change 0 < w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) at hι
  rw [h0, zero_div] at hι
  exact lt_irrefl 0 hι

end data

/-! ## Restricted and empty data -/

/-- The data measure with the masses of the atoms outside `keep` set to zero. -/
def mixedQRestrict (data : MixedQData sh) (keep : Fin data.count → Prop)
    [DecidablePred keep] : MixedQData sh where
  count := data.count
  mass ι := if keep ι then data.mass ι else 0
  mass_nonneg ι := by split_ifs; exacts [data.mass_nonneg ι, le_rfl]
  datum := data.datum

theorem mixedQ_restrict_mass_le (data : MixedQData sh) (keep : Fin data.count → Prop)
    [DecidablePred keep] (ι : Fin data.count) :
    (mixedQRestrict data keep).mass ι ≤ data.mass ι := by
  change (if keep ι then data.mass ι else 0) ≤ data.mass ι
  split_ifs; exacts [le_rfl, data.mass_nonneg ι]

theorem mixedQ_restrict_pos (data : MixedQData sh) (keep : Fin data.count → Prop)
    [DecidablePred keep] (ι : Fin data.count) (h : 0 < (mixedQRestrict data keep).mass ι) :
    0 < data.mass ι :=
  lt_of_lt_of_le h (mixedQ_restrict_mass_le data keep ι)

open Classical in
/-- The event mass is monotone under deleting atoms. -/
theorem mixedQ_eventMass_restrict (data : MixedQData sh) (keep : Fin data.count → Prop)
    [DecidablePred keep] (N : ℝ) (bad : Finset (Fin data.count × ℤ)) :
    mixedQEventMass (mixedQRestrict data keep) N bad ≤ mixedQEventMass data N bad := by
  unfold mixedQEventMass
  refine Finset.sum_le_sum fun ι _ => mul_le_mul_of_nonneg_right
    (mixedQ_restrict_mass_le data keep ι) ?_
  unfold cupRealMean
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
  beta_reduce
  split_ifs <;> norm_num

/-- Deleting atoms keeps the tests of case Q. -/
theorem mixedQ_hyp_restrict {fr : MixedFrame sh.ng sh.cs.nfam} {ε N : ℝ} {data : MixedQData sh}
    (h : MixedLocalHypQ sh fr ε N data) (keep : Fin data.count → Prop) [DecidablePred keep] :
    MixedLocalHypQ sh fr ε N (mixedQRestrict data keep) where
  mass_le := (Finset.sum_le_sum fun ι _ => mixedQ_restrict_mass_le data keep ι).trans h.mass_le
  root ι hι := h.root ι (mixedQ_restrict_pos data keep ι hι)
  zeck ι hι := h.zeck ι (mixedQ_restrict_pos data keep ι hι)
  integral ι hι := h.integral ι (mixedQ_restrict_pos data keep ι hι)
  congr ι hι := h.congr ι (mixedQ_restrict_pos data keep ι hι)
  slope := by
    obtain ⟨bad, hbad, hgood⟩ := h.slope
    exact ⟨bad, (mixedQ_eventMass_restrict data keep N bad).trans hbad,
      fun ι hι x hx1 hx2 hnb => hgood ι (mixedQ_restrict_pos data keep ι hι) x hx1 hx2 hnb⟩

/-- The empty data measure. -/
def mixedQEmpty (sh : MixedQShape) : MixedQData sh where
  count := 0
  mass := Fin.elim0
  mass_nonneg := fun ι => ι.elim0
  datum := Fin.elim0

/-- The empty data measure satisfies the tests of case Q (nonnegative constants). -/
theorem mixedQ_hyp_empty (sh : MixedQShape) (fr : MixedFrame sh.ng sh.cs.nfam) (ε N : ℝ)
    (hmB : 0 ≤ sh.massBound) (hsl : 0 ≤ sh.cs.slopeBound) :
    MixedLocalHypQ sh fr ε N (mixedQEmpty sh) where
  mass_le := by simp only [mixedQEmpty]; exact hmB
  root ι := ι.elim0
  zeck ι := ι.elim0
  integral ι := ι.elim0
  congr ι := ι.elim0
  slope := ⟨∅, by
    unfold mixedQEventMass
    simp only [mixedQEmpty]
    exact mul_nonneg hsl (inv_nonneg.mpr (Nat.cast_nonneg _)), fun ι => ι.elim0⟩

/-! ## One local representation -/

/-- Paper: `cllt:mixed-translation`, the abstract assembly of one local representation of
case Q: if on all translates `y + x + d t` (`d = B₀D₀u`) of every retained atom `(y, u)`
(`y ∉ E`) the grid version `G̃` of the summand is `term y` times the integrand of the original
mean, then `Y^{-1} ∑_{y ∈ J} G(y)` admits the local representation `MixedCharLocalRepQ` with
error `e₀ + 2 #{G ≠ G̃}/Y + W_max #(E ∩ J)/Y`, where `e₀` is the translation error of `G̃`.
(Copy of `PisotNumeration.COst.costs_rep_core` for the data of case Q and an arbitrary frame.) -/
theorem mixedQ_rep_core {ε N : ℝ} {k : ℕ} {α Y : ℝ} (hY : 0 ≤ Y) (pp : MixedQSPoly sh)
    (fr : MixedFrame sh.ng sh.cs.nfam)
    (hfr : MixedFrameOK fr N (mixedQRadix sh.q ε N : ℝ) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid
      sh.cs.Lb)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad E : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hHyp : MixedLocalHypQ sh fr ε N (mixedQDataOf pp (csmp3Jg A₀ L bad) U Y hY w hw))
    (Gt : ℤ → ℂ) (hGt : ∀ z, ‖Gt z‖ ≤ 1) {e₀ : ℝ}
    (htr : ‖(Y : ℂ)⁻¹ * intervalSum A₀ L Gt - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) (pp.B₀ * pp.D₀) (w (A₀ + n)) Gt
            (A₀ + n)‖ ≤ e₀)
    (term : ℤ → ℂ) (hterm : ∀ y, ‖term y‖ ≤ 1)
    (tw : ℤ → ℕ → MvPolynomial (Fin 2) ℝ) (htw : ∀ y u, (tw y u).totalDegree ≤ k)
    (f : fr.L → Fin 1 → (Fin 2 → ℝ) → ℂ) (hf : MixedUpperOK fr f)
    (Gz : Fin sh.ng → ℝ → ℂ) (hGz : MixedQZeckSmooth sh.s N Gz)
    (hprod : ∀ y ∈ csmp3Jg A₀ L bad, y ∉ E → ∀ u : ℕ, 1 ≤ u → u ≤ U →
      ∀ x : ℕ, 1 ≤ x → x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, 1 ≤ t → t ≤ mixedQT sh.q ε N →
      Gt (y + (x : ℤ) + ((pp.B₀ * pp.D₀ : ℕ) : ℤ) * (u : ℤ) * (t : ℤ)) = term y *
        csmp4Integrand (pp.B₀ * pp.D₀ * u) (tw y u)
          (fun i _ => mixedQPoly pp.P (pp.mm i) y) fr.grp fr.v f
          (mixedQLower sh ε N α Gz) x t)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    MixedCharLocalRepQ sh ε N k α Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y) := by
  classical
  set Jg := csmp3Jg A₀ L bad with hJg
  set D0 := mixedQDataOf pp Jg U Y hY w hw with hD0
  set keep : Fin D0.count → Prop := fun ι => (csmp2Atom Jg U ι).1.1 ∉ E with hkeep
  set Fl : Fin sh.ng → Fin 1 → ℝ → ℂ := mixedQLower sh ε N α Gz with hFl
  set OMf : ℤ → ℕ → ℂ := fun y u => cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N)
    (pp.B₀ * pp.D₀ * u) (tw y u) (fun i _ => mixedQPoly pp.P (pp.mm i) y) fr.grp fr.v f Fl
    with hOMf
  set LM : ℤ → ℂ := fun y =>
    csampLocalMean U ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) (pp.B₀ * pp.D₀) (w y) Gt y with hLM
  refine ⟨fr, hfr, mixedQRestrict D0 keep, mixedQ_hyp_restrict hHyp keep,
    fun ι => tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2, fun ι => htw _ _,
    fun _ => f, fun _ => hf, Gz, hGz, fun ι => term (csmp2Atom Jg U ι).1.1,
    fun ι => hterm _, ?_⟩
  -- the data side
  have hS4 : ∑ ι, ((mixedQRestrict D0 keep).mass ι : ℂ) * term (csmp2Atom Jg U ι).1.1 *
      cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) ((mixedQRestrict D0 keep).datum ι).step
        (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2)
        ((mixedQRestrict D0 keep).datum ι).P fr.grp fr.v f Fl =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y) := by
    have h1 : ∀ ι : Fin D0.count, ((mixedQRestrict D0 keep).mass ι : ℂ) *
        term (csmp2Atom Jg U ι).1.1 *
        cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) ((mixedQRestrict D0 keep).datum ι).step
          (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2)
          ((mixedQRestrict D0 keep).datum ι).P fr.grp fr.v f Fl =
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
    refine (mixedQ_data_sum pp Jg U Y hY w hw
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
      csampLocalMean U ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) (pp.B₀ * pp.D₀) (w (A₀ + n)) Gt (A₀ + n) =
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
