import GelfondSarnak.PisotResidues.RankBasics

/-!
# The marker readings under translations of the cover

Paper, proof of Proposition `c:rank-resonance`: "Translation of the cover coordinate by
`(a, a')/D`, `a ∈ 𝒪`, preserves every marker and lower unranking, and subtracts `ev(a)` from
`Z^G_w`. This also holds with the default lower contribution, because the high class was
retained." Here the translation is `x ↦ x + z/D₀` for an integer coordinate vector `z` (the
element `a = ∑_k z_k β^k` of `𝒪`):

* `res_markers_shift`, `res_first_shift`, `res_rem_shift`: markers, first marker, chart
  remainder and lower digits are unchanged;
* `res_high_shift`: the lifted high word changes by `−β^{R−l}a`;
* `res_ev_high_shift`: its evaluation changes by `−∑_k z_k`;
* `rank_readZ_shift`, `pisot_readZ_shift`: the readings change by `−∑_k z_k`;
* `rank_readZ_int`, `pisot_readZ_int`, `quad_readW_int`: the readings are functions on the
  torus (`ℤ^d`-periodic).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The translation vector `z/D₀`. -/
def resShiftVec (D₀ : ℕ) (z : Fin (dimP β) → ℤ) : Fin (dimP β) → ℝ :=
  fun k => (z k : ℝ) / D₀

theorem res_Amul_shift {D₀ : ℕ} (hD : 0 < D₀) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ)
    (n : ℕ) (k : Fin (dimP β)) :
    (D₀ : ℝ) * (Amul^[n] (x + resShiftVec D₀ z)) k =
      (D₀ : ℝ) * (Amul^[n] x) k + ((AmulZ^[n] z) k : ℝ) := by
  have hD' : (D₀ : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have e : resShiftVec D₀ z = ((D₀ : ℝ)⁻¹) • (fun k => (z k : ℝ)) := by
    funext k; simp [resShiftVec, div_eq_inv_mul]
  rw [e, Amul_iterate_add, Amul_iterate_smul, Amul_iterate_intCast]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem res_box_shift {D₀ : ℕ} (hD : 0 < D₀) (P x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ)
    (n : ℕ) (k : Fin (dimP β)) :
    (D₀ : ℝ) * (Amul^[n] (x + resShiftVec D₀ z)) k - P k =
      ((D₀ : ℝ) * (Amul^[n] x) k - P k) + ((AmulZ^[n] z) k : ℝ) := by
  rw [res_Amul_shift hD]; ring

theorem res_marker_shift {D₀ : ℕ} (hD : 0 < D₀) (B : CTermBox β) (R l : ℕ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    cTermMarkerTest B D₀ R l (x + resShiftVec D₀ z) ↔ cTermMarkerTest B D₀ R l x := by
  unfold cTermMarkerTest boxTest
  refine forall_congr' fun k => ?_
  rw [res_box_shift hD, dZ_add_int]

theorem res_boxVec_shift {D₀ : ℕ} (hD : 0 < D₀) (P x : Fin (dimP β) → ℝ)
    (z : Fin (dimP β) → ℤ) (n : ℕ) :
    boxVec D₀ P (Amul^[n] (x + resShiftVec D₀ z)) =
      boxVec D₀ P (Amul^[n] x) + AmulZ^[n] z := by
  funext k
  unfold boxVec
  rw [res_box_shift hD, round_add_intCast]
  rfl

theorem res_chartRem_shift {D₀ : ℕ} (hD : 0 < D₀) (P : Fin (dimP β) → ℝ) (J₀ : ℕ) (t₀ : ℝ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) (n : ℕ) :
    chartRem β D₀ P J₀ t₀ (Amul^[n] (x + resShiftVec D₀ z)) =
      chartRem β D₀ P J₀ t₀ (Amul^[n] x) := by
  unfold chartRem
  rw [res_boxVec_shift hD]
  congr 3
  congr 1
  funext k
  rw [res_Amul_shift hD]
  simp only [Pi.add_apply]
  push_cast
  ring

theorem res_markers_shift {D₀ : ℕ} (hD : 0 < D₀) (B : CTermBox β) (s w : ℕ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    resMarkers β B D₀ s w (x + resShiftVec D₀ z) = resMarkers β B D₀ s w x := by
  classical
  unfold resMarkers
  exact Finset.filter_congr fun l _ => res_marker_shift hD B _ l x z

theorem res_first_shift {D₀ : ℕ} (hD : 0 < D₀) (B : CTermBox β) (s w : ℕ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    resFirst β B D₀ s w (x + resShiftVec D₀ z) = resFirst β B D₀ s w x := by
  unfold resFirst
  simp only [res_markers_shift hD]

theorem res_rem_shift {D₀ : ℕ} (hD : 0 < D₀) (B : CTermBox β) (t₀ : ℝ) (s w : ℕ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    resRem β B t₀ D₀ s w (x + resShiftVec D₀ z) = resRem β B t₀ D₀ s w x := by
  unfold resRem resChartPt
  rw [res_first_shift hD, res_chartRem_shift hD]

theorem res_lowDigit_shift {D₀ : ℕ} (hD : 0 < D₀) (B : CTermBox β) (t₀ : ℝ) (s w : ℕ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) (i : ℕ) :
    resLowDigit β B t₀ D₀ s w (x + resShiftVec D₀ z) i = resLowDigit β B t₀ D₀ s w x i := by
  unfold resLowDigit
  rw [res_rem_shift hD, res_first_shift hD]

theorem res_lowSum_shift {D₀ : ℕ} (hD : 0 < D₀) (B : CTermBox β) (t₀ : ℝ) (s w : ℕ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    resLowSum β B t₀ D₀ s w (x + resShiftVec D₀ z) = resLowSum β B t₀ D₀ s w x := by
  unfold resLowSum
  rw [res_first_shift hD]
  exact Finset.sum_congr rfl fun i _ => res_lowDigit_shift hD B t₀ s w x z i

omit [Fact (IsIntegral ℤ β)] in
/-- `phys(A^n l) = β^n phys(l)`. -/
theorem res_phys_Amul_iter [Fact (IsIntegral ℤ β)] (l : Fin (dimP β) → ℝ) (n : ℕ) :
    phys β (Amul^[n] l) = β ^ n * phys β l := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', phys_Amul, ih, pow_succ]
    ring

/-- The integer vector `A^n z` has physical value `β^n ∑_k z_k β^k`. -/
theorem res_phys_AmulZ_iter (z : Fin (dimP β) → ℤ) (n : ℕ) :
    ∑ k, ((AmulZ^[n] z) k : ℝ) * β ^ (k : ℕ) = β ^ n * ∑ k, (z k : ℝ) * β ^ (k : ℕ) := by
  have h := res_phys_Amul_iter (β := β) (fun k => (z k : ℝ)) n
  rw [Amul_iterate_intCast] at h
  exact h

theorem res_high_shift {D₀ : ℕ} (hD : 0 < D₀) (B : CTermBox β) (t₀ : ℝ) (s w : ℕ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    resHigh β B t₀ D₀ s w (x + resShiftVec D₀ z) = resHigh β B t₀ D₀ s w x -
      β ^ B.J₀ * (β ^ (cTermR β s w - resFirst β B D₀ s w x - B.J₀) *
        ∑ k, (z k : ℝ) * β ^ (k : ℕ)) := by
  unfold resHigh resChartPt
  rw [res_first_shift hD, res_boxVec_shift hD, ← res_phys_AmulZ_iter]
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

/-- The polynomial `X^m ∑_k z_k X^k`. -/
def resShiftPoly (z : Fin (dimP β) → ℤ) (m : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ m * ∑ k, Polynomial.C (z k) * Polynomial.X ^ (k : ℕ)

theorem res_shiftPoly_aeval (z : Fin (dimP β) → ℤ) (m : ℕ) :
    Polynomial.aeval β (resShiftPoly z m) = β ^ m * ∑ k, (z k : ℝ) * β ^ (k : ℕ) := by
  unfold resShiftPoly
  simp [map_sum]

theorem res_shiftPoly_eval_one (z : Fin (dimP β) → ℤ) (m : ℕ) :
    (resShiftPoly z m).eval 1 = ∑ k, z k := by
  unfold resShiftPoly
  simp [Polynomial.eval_finsetSum]

/-- The lifted high word lies in `ℤ[1/β]`. -/
theorem res_high_mem (hβ0 : β ≠ 0) (B : CTermBox β) {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β) (D₀ s w : ℕ)
    (x : Fin (dimP β) → ℝ) : resHigh β B t₀ D₀ s w x ∈ ZInv β := by
  have hb : β ∈ ZInv β := mem_zinv_self (Fact.out : IsIntegral ℤ β) hβ0
  unfold resHigh
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb _) (Subalgebra.sub_mem _ ht₀ ?_)
  refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
    (Subalgebra.pow_mem _ hb _)

/-- The evaluation of the lifted high word changes by `−∑_k z_k`. -/
theorem res_ev_high_shift {D₀ : ℕ} (hD : 0 < D₀) (hβ0 : β ≠ 0) (B : CTermBox β) {t₀ : ℝ}
    (ht₀ : t₀ ∈ ZInv β) (s w : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    resEv β (resHigh β B t₀ D₀ s w (x + resShiftVec D₀ z)) =
      resEv β (resHigh β B t₀ D₀ s w x) - ((∑ k, z k : ℤ) : ZMod (resonanceD β)) := by
  set m := B.J₀ + (cTermR β s w - resFirst β B D₀ s w x - B.J₀) with hm
  have hmem1 := res_high_mem hβ0 B ht₀ D₀ s w x
  have hmem2 := res_high_mem hβ0 B ht₀ D₀ s w (x + resShiftVec D₀ z)
  have hw : Polynomial.aeval β (resShiftPoly z m) ∈ ZInv β := calg_aeval_mem_zinv hβ0 _
  have e : resHigh β B t₀ D₀ s w (x + resShiftVec D₀ z) =
      resHigh β B t₀ D₀ s w x - Polynomial.aeval β (resShiftPoly z m) := by
    rw [res_high_shift hD, res_shiftPoly_aeval, hm, pow_add]
    ring
  unfold resEv
  rw [dite_eq_left_of_eq_true (eq_true hmem2), dite_eq_left_of_eq_true (eq_true hmem1)]
  have e2 : (⟨resHigh β B t₀ D₀ s w (x + resShiftVec D₀ z), hmem2⟩ : ZInv β) =
      ⟨resHigh β B t₀ D₀ s w x, hmem1⟩ - ⟨_, hw⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub]
    exact e
  rw [e2, map_sub, calgEv_aeval hβ0, res_shiftPoly_eval_one]

/-- Paper: c:rank-resonance (proof). Translation by `z/D` subtracts `∑_k z_k` (the evaluation
of `a = ∑_k z_kβ^k`) from the rank reading. -/
theorem rank_readZ_shift (hD : 0 < resonanceD β) (hβ0 : β ≠ 0) (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ)
    (B : CTermBox β) {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β) (s w : ℕ) (x : Fin (dimP β) → ℝ)
    (z : Fin (dimP β) → ℤ) (hsucc : (resMarkers β B (resonanceD β) s w x).Nonempty) :
    rankReadZ β mu bstar c B t₀ s w (x + resShiftVec (resonanceD β) z) =
      rankReadZ β mu bstar c B t₀ s w x - ((∑ k, z k : ℤ) : ZMod (resonanceD β)) := by
  unfold rankReadZ
  rw [res_markers_shift hD, ite_eq_left_of_eq_true _ _ (eq_true hsucc), ite_eq_left_of_eq_true _ _ (eq_true hsucc), res_first_shift hD, res_rem_shift hD,
    res_ev_high_shift hD hβ0 B ht₀]
  ring

/-- Paper: c:pisot-resonance. Translation by `z/D` subtracts `∑_k z_k` from `Z_w`. -/
theorem pisot_readZ_shift (hD : 0 < resonanceD β) (hβ0 : β ≠ 0) (B : CTermBox β) {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β)
    (s w : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ)
    (hsucc : (resMarkers β B (resonanceD β) s w x).Nonempty) :
    pisotReadZ β B t₀ s w (x + resShiftVec (resonanceD β) z) =
      pisotReadZ β B t₀ s w x - ((∑ k, z k : ℤ) : ZMod (resonanceD β)) := by
  unfold pisotReadZ
  rw [res_markers_shift hD, ite_eq_left_of_eq_true _ _ (eq_true hsucc), ite_eq_left_of_eq_true _ _ (eq_true hsucc), res_lowSum_shift hD,
    res_ev_high_shift hD hβ0 B ht₀]
  ring

/-- An integer translation is the translation by `D₀u/D₀`. -/
theorem res_int_eq_shift {D₀ : ℕ} (hD : 0 < D₀) (x : Fin (dimP β) → ℝ)
    (u : Fin (dimP β) → ℤ) :
    (x + fun k => (u k : ℝ)) = x + resShiftVec D₀ (fun k => (D₀ : ℤ) * u k) := by
  have hD' : (D₀ : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  funext k
  simp only [Pi.add_apply, resShiftVec]
  push_cast
  field_simp

/-- The success set is a set on the torus. -/
theorem res_succ_int {D₀ : ℕ} (hD : 0 < D₀) (B : CTermBox β) (s w : ℕ)
    (x : Fin (dimP β) → ℝ) (u : Fin (dimP β) → ℤ) :
    resMarkers β B D₀ s w (x + fun k => (u k : ℝ)) = resMarkers β B D₀ s w x := by
  rw [res_int_eq_shift hD, res_markers_shift hD]

/-- The sum `∑_k D₀u_k` vanishes modulo `D` if `D ∣ D₀`. -/
theorem res_sum_cast_zero {D₀ : ℕ} (hDD : resonanceD β ∣ D₀) (u : Fin (dimP β) → ℤ) :
    ((∑ k, (D₀ : ℤ) * u k : ℤ) : ZMod (resonanceD β)) = 0 := by
  rw [← Finset.mul_sum, Int.cast_mul, Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff D₀ (resonanceD β)).2 hDD, zero_mul]

/-- The rank reading is a function on the torus. -/
theorem rank_readZ_int (hD : 0 < resonanceD β) (hβ0 : β ≠ 0) (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ)
    (B : CTermBox β) {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β) (s w : ℕ) (x : Fin (dimP β) → ℝ)
    (u : Fin (dimP β) → ℤ) :
    rankReadZ β mu bstar c B t₀ s w (x + fun k => (u k : ℝ)) =
      rankReadZ β mu bstar c B t₀ s w x := by
  by_cases hs : (resMarkers β B (resonanceD β) s w x).Nonempty
  · rw [res_int_eq_shift hD, rank_readZ_shift hD hβ0 mu bstar c B ht₀ s w x _ hs,
      res_sum_cast_zero dvd_rfl, sub_zero]
  · unfold rankReadZ
    rw [res_succ_int hD, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]

/-- `Z_w` is a function on the torus. -/
theorem pisot_readZ_int (hD : 0 < resonanceD β) (hβ0 : β ≠ 0) (B : CTermBox β) {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β)
    (s w : ℕ) (x : Fin (dimP β) → ℝ) (u : Fin (dimP β) → ℤ) :
    pisotReadZ β B t₀ s w (x + fun k => (u k : ℝ)) = pisotReadZ β B t₀ s w x := by
  by_cases hs : (resMarkers β B (resonanceD β) s w x).Nonempty
  · rw [res_int_eq_shift hD, pisot_readZ_shift hD hβ0 B ht₀ s w x _ hs,
      res_sum_cast_zero dvd_rfl, sub_zero]
  · unfold pisotReadZ
    rw [res_succ_int hD, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]

/-- `W_w` is a function on the torus. -/
theorem quad_readW_int (hD : 0 < resonanceD β) (hβ0 : β ≠ 0) (B : CTermBox β) {t₀ : ℝ} (ht₀ : t₀ ∈ ZInv β)
    (s w : ℕ) (x : Fin (dimP β) → ℝ) (u : Fin (dimP β) → ℤ) :
    quadReadW β B t₀ s w (x + fun k => (u k : ℝ)) = quadReadW β B t₀ s w x := by
  have hD2 : 0 < 2 * resonanceD β := by omega
  unfold quadReadW
  rw [res_succ_int hD2]
  split_ifs with hs
  · rw [res_int_eq_shift hD2, res_lowSum_shift hD2, res_lowDigit_shift hD2,
      res_ev_high_shift hD2 hβ0 B ht₀, res_sum_cast_zero (dvd_mul_left _ _), sub_zero]
  · rfl

end GelfondSarnak.PisotResidues
