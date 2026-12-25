import GelfondSarnak.PisotNumeration.CLowWeight

/-!
# The normalized Fejér-power direction laws

Paper, c:pisot-lower-elimination (proof): "Normalize it to Haar mass one before evaluating it
at `p w_{h+u_0} v_i`. … After normalization, independent `p, p'` satisfy
`(p − p') w_{h+u_0} v_i = (x, y) (mod 𝓛)` … and their images at `R_*` have character means
`O(Q^{-5})`."

* `clowLaw`: the probability law on `[M]` with weight `|G(p)|²/Z`, `Z = ∑_p |G(p)|² > 0`;
* `clowLaw_char`: its character means are at most `(2 gap Z)^{-1}` under the mixed tests;
* `clowLaw_far`: the probability that some `‖p x_ι‖ > c₀` is at most `M (2 D c₀)^{-2r} / Z`;
* `clowLaw_pair_far`: the same for a pair of independent draws (factor `2`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Finset

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The total weight `Z = ∑_p |G(p)|²`. -/
def clowZ (D r : ℕ) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (M : ℕ) : ℝ :=
  ∑ p : Fin M, ‖clowG D r k α (drawStep p)‖ ^ 2

/-- The normalized Fejér-power law on `[M]`. -/
def clowLaw (D r : ℕ) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (M : ℕ)
    (hZ : 0 < clowZ D r k α M) : FiniteLaw (Fin M) where
  weight p := ‖clowG D r k α (drawStep p)‖ ^ 2 / clowZ D r k α M
  nonneg p := div_nonneg (sq_nonneg _) hZ.le
  total := by rw [← Finset.sum_div]; exact div_self hZ.ne'

/-- Paper, c:pisot-lower-elimination (proof): character means of the direction law. -/
theorem clowLaw_char (D r : ℕ) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (M : ℕ)
    (hZ : 0 < clowZ D r k α M) (y : ℝ) {gap : ℝ} (hgap : 0 < gap)
    (h : ∀ a b : I × Fin r → Fin D, gap ≤ dZ (dotR (clowFreq k a - clowFreq k b) α + y)) :
    ‖(clowLaw D r k α M hZ).complex (fun p => ePhase ((drawStep p : ℝ) * y))‖ ≤
      1 / (2 * gap) / clowZ D r k α M := by
  have e : (clowLaw D r k α M hZ).complex (fun p => ePhase ((drawStep p : ℝ) * y)) =
      ((clowZ D r k α M : ℂ))⁻¹ * ∑ p : Fin M, ((‖clowG D r k α (drawStep p)‖ ^ 2 : ℝ) : ℂ) *
        ePhase ((drawStep p : ℝ) * y) := by
    unfold FiniteLaw.complex clowLaw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (clow_weight_char D r k α M y hgap h) hZ.le

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): the direction law lives near the box: the
probability that `‖p x_ι‖ > c₀` for some `ι` is at most `|I| M (2Dc₀)^{-2r}/Z`. -/
theorem clowLaw_far (D r : ℕ) (hD : 0 < D) (k : I → Fin n → ℤ) (α : Fin n → ℝ) (M : ℕ)
    (hZ : 0 < clowZ D r k α M) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (clowLaw D r k α M hZ).real (fun p =>
        if ∀ ι, dZ ((drawStep p : ℝ) * dotR (k ι) α) ≤ c₀ then 0 else 1) ≤
      M * (1 / (2 * D * c₀)) ^ (2 * r) / clowZ D r k α M := by
  unfold FiniteLaw.real clowLaw
  simp only
  have hpt : ∀ p : Fin M, ‖clowG D r k α (drawStep p)‖ ^ 2 / clowZ D r k α M *
      (if ∀ ι, dZ ((drawStep p : ℝ) * dotR (k ι) α) ≤ c₀ then (0 : ℝ) else 1) ≤
      (1 / (2 * D * c₀)) ^ (2 * r) / clowZ D r k α M := by
    intro p
    split_ifs with h
    · rw [mul_zero]; exact div_nonneg (by positivity) hZ.le
    · rw [mul_one]
      push Not at h
      obtain ⟨ι, hι⟩ := h
      refine div_le_div_of_nonneg_right ?_ hZ.le
      refine ((clow_weight_far D r hD k α (drawStep p)).2 ι (lt_trans hc₀ hι)).trans ?_
      refine pow_le_pow_left₀ (div_nonneg zero_le_one (mul_nonneg (by positivity)
        (dZ_nonneg _))) ?_ _
      have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
      exact one_div_le_one_div_of_le (mul_pos (mul_pos two_pos hD0) hc₀) (by gcongr)
  calc _ ≤ ∑ _p : Fin M, (1 / (2 * D * c₀)) ^ (2 * r) / clowZ D r k α M :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem clow_prod_real_fst {ι : Type} [Fintype ι] (P Q : FiniteLaw ι) (f : ι → ℝ) :
    (P.prod Q).real (fun x => f x.1) = P.real f := by
  unfold FiniteLaw.real FiniteLaw.prod
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Q.total, one_mul]

theorem clow_prod_real_snd {ι : Type} [Fintype ι] (P Q : FiniteLaw ι) (f : ι → ℝ) :
    (P.prod Q).real (fun x => f x.2) = Q.real f := by
  unfold FiniteLaw.real FiniteLaw.prod
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, P.total, one_mul]

/-- Pair version: both independent draws are near the box except with probability at most twice
the single bound. -/
theorem clowLaw_pair_far {M : ℕ} (P : FiniteLaw (Fin M)) (good : Fin M → Prop) [DecidablePred good] {η : ℝ}
    (h : P.real (fun p => if good p then 0 else 1) ≤ η) :
    (P.prod P).real (fun x => if good x.1 ∧ good x.2 then 0 else 1) ≤ 2 * η := by
  have hpt : ∀ x : Fin M × Fin M, (if good x.1 ∧ good x.2 then (0 : ℝ) else 1) ≤
      (if good x.1 then 0 else 1) + (if good x.2 then 0 else 1) := by
    intro x
    split_ifs <;> simp_all
  refine ((P.prod P).real_mono hpt).trans ?_
  rw [FiniteLaw.real_add]
  have e1 : (P.prod P).real (fun x => if good x.1 then (0 : ℝ) else 1) =
      P.real (fun p => if good p then 0 else 1) := by
    exact clow_prod_real_fst P P (fun p => if good p then (0 : ℝ) else 1)
  have e2 : (P.prod P).real (fun x => if good x.2 then (0 : ℝ) else 1) =
      P.real (fun p => if good p then 0 else 1) := by
    exact clow_prod_real_snd P P (fun p => if good p then (0 : ℝ) else 1)
  rw [e1, e2]
  linarith

end GelfondSarnak.PisotNumeration
