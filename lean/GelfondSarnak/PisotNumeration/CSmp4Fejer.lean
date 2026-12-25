import GelfondSarnak.Pisot.Fejer
import GelfondSarnak.PisotNumeration.CTorStatement

/-!
# Visits of a sequence to a union of grid cells

Paper, proof of Proposition `c:arithmetic-sampling`, "Terminal words and the order of
replacement": "Fejér approximation through `X^{6χ}` proves the discrepancy claim … The union
of bad grid boxes therefore has sample proportion `O(Q^{−δ_3} + Q^{10d}X^{−2χ})`."

`csmp4_fejer_count`: for a grid of denominator `R` and `8(K+1) ≤ R`, the number of `n < L` with
`p(n)` (mod `ℤ^d`) in a union of `#B` grid cells is at most
`(4/(K+1))^d · #B · (L + (K+1)^d E)`, where `E` bounds the exponential sums
`|∑_{n<L} e(k·p(n))|` for `0 < ‖k‖ ≤ K`. Each cell is majorized by a product Fejér kernel
centred at the cell (`csmp4_fejer_lower`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- Integer translates of the Fejér kernel. -/
theorem csmp4_fejer_sub_int (K : ℕ) (u : ℝ) (z : ℤ) : fejer K (u - z) = fejer K u := by
  unfold fejer
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (j : ℝ) * (u - z) = j * u + ((-(j * z) : ℤ) : ℝ) := by push_cast; ring
  rw [this, ePhase_add_int]

/-- The Fejér kernel is at least `(K+1)/4` near the origin. -/
theorem csmp4_fejer_lower (K : ℕ) {u : ℝ} (hu : |u| ≤ 1 / (8 * (K + 1))) :
    ((K : ℝ) + 1) / 4 ≤ fejer K u := by
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  set S : ℂ := ∑ j ∈ range (K + 1), ePhase (j * u) with hS
  have hre : ∀ j ∈ range (K + 1), (1 / 2 : ℝ) ≤ (ePhase (j * u)).re := by
    intro j hj
    have hjK : (j : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [ePhase_eq_exp, mul_comm, Complex.exp_ofReal_mul_I_re]
    have hx : |2 * Real.pi * (j * u)| ≤ 4 / 5 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul, Nat.abs_cast]
      have h1 : (j : ℝ) * |u| ≤ K * (1 / (8 * (K + 1))) :=
        mul_le_mul hjK hu (abs_nonneg _) (Nat.cast_nonneg _)
      have h2 : (K : ℝ) * (1 / (8 * (K + 1))) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      have hpi := Real.pi_lt_d2
      nlinarith [Real.pi_pos, abs_nonneg u]
    have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (j * u))
    have : (2 * Real.pi * (j * u)) ^ 2 ≤ (4 / 5) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    linarith
  have hSre : ((K : ℝ) + 1) / 2 ≤ S.re := by
    rw [hS, Complex.re_sum]
    have := Finset.sum_le_sum hre
    simp only [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have hnorm : ((K : ℝ) + 1) / 2 ≤ ‖S‖ := hSre.trans (Complex.re_le_norm S)
  unfold fejer
  rw [← hS, le_div_iff₀ hK0]
  have h0 : (0 : ℝ) ≤ ((K : ℝ) + 1) / 2 := by positivity
  nlinarith [mul_le_mul hnorm hnorm h0 (norm_nonneg _)]

/-- A point of the torus cell `g` is within `1/(2R)` of the centre `(g + 1/2)/R` modulo one. -/
theorem csmp4_cell_center {d R : ℕ} (hR : 0 < R) {g : Fin d → Fin R} {y : Fin d → ℝ}
    (hy : ctorProj y ∈ ctorCell R g) :
    ∀ m, ∃ z : ℤ, |y m - (((g m : ℕ) : ℝ) + 1 / 2) / R - z| ≤ 1 / (2 * R) := by
  obtain ⟨y', hy', hproj⟩ := hy
  intro m
  have := congrFun hproj m
  simp only [ctorProj] at this
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 this)
  rw [zsmul_eq_mul, mul_one] at hk
  refine ⟨k, ?_⟩
  obtain ⟨h1, h2⟩ := hy' m
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have e1 : y m - k = y' m := by linarith
  rw [show y m - (((g m : ℕ) : ℝ) + 1 / 2) / R - k = y' m - (((g m : ℕ) : ℝ) + 1 / 2) / R by
    linarith]
  rw [abs_le]
  constructor
  · have : ((g m : ℕ) : ℝ) / R = (((g m : ℕ) : ℝ) + 1 / 2) / R - 1 / (2 * R) := by
      field_simp; ring
    linarith
  · have : (((g m : ℕ) : ℝ) + 1) / R = (((g m : ℕ) : ℝ) + 1 / 2) / R + 1 / (2 * R) := by
      field_simp; ring
    linarith

/-- The centre of a cell. -/
def csmp4Center {d R : ℕ} (g : Fin d → Fin R) : Fin d → ℝ :=
  fun m => (((g m : ℕ) : ℝ) + 1 / 2) / R

/-- On a cell, the product Fejér kernel at the centre is at least `((K+1)/4)^d`. -/
theorem csmp4_fejerD_cell {d R K : ℕ} (hR : 0 < R) (hK : 8 * (K + 1) ≤ R)
    {g : Fin d → Fin R} {y : Fin d → ℝ} (hy : ctorProj y ∈ ctorCell R g) :
    (((K : ℝ) + 1) / 4) ^ d ≤ fejerD K (y - csmp4Center g) := by
  have hc := csmp4_cell_center hR hy
  unfold fejerD
  rw [show (((K : ℝ) + 1) / 4) ^ d = ∏ _m : Fin d, ((K : ℝ) + 1) / 4 by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun m _ => ?_
  obtain ⟨z, hz⟩ := hc m
  rw [Pi.sub_apply, ← csmp4_fejer_sub_int K _ z]
  refine csmp4_fejer_lower K ?_
  refine hz.trans ?_
  have hR' : (8 * ((K : ℝ) + 1)) ≤ R := by exact_mod_cast hK
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The `L`-sum of a translated product Fejér kernel along a sequence. -/
theorem csmp4_fejerD_sum_le {d K : ℕ} (L : ℕ) (p : ℕ → Fin d → ℝ) (a : Fin d → ℝ) {E : ℝ}
    (hE0 : 0 ≤ E)
    (hE : ∀ k : Fin d → ℤ, k ≠ 0 → (∀ m, |k m| ≤ K) →
      ‖∑ n ∈ range L, ePhase (dotR k (p n))‖ ≤ E) :
    ∑ n ∈ range L, fejerD K (p n - a) ≤ L + ((K : ℝ) + 1) ^ d * E := by
  classical
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  have hexp : ((∑ n ∈ range L, fejerD K (p n - a) : ℝ) : ℂ) =
      (((K : ℂ) + 1)⁻¹) ^ d * ∑ ι : (Fin d → Fin (K + 1) × Fin (K + 1)), ePhase (-dotR (freqF ι) a) *
        ∑ n ∈ range L, ePhase (dotR (freqF ι) (p n)) := by
    push_cast
    simp_rw [fejerD_expand, Fintype.card_fin]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [dotR_sub, sub_eq_add_neg, ePhase_add, mul_comm]
  have hterm : ∀ ι : (Fin d → Fin (K + 1) × Fin (K + 1)), ‖ePhase (-dotR (freqF ι) a) *
      ∑ n ∈ range L, ePhase (dotR (freqF ι) (p n))‖ ≤
        (if freqF ι = 0 then (L : ℝ) else 0) + E := by
    intro ι
    rw [norm_mul, norm_ePhase, one_mul]
    by_cases h0 : freqF ι = 0
    · rw [if_pos h0, h0]
      simp only [dotR_zero_left]
      have : ‖∑ n ∈ range L, ePhase 0‖ = L := by simp [ePhase_zero]
      rw [this]; linarith
    · rw [if_neg h0, zero_add]
      refine hE _ h0 fun m => ?_
      have h1 := (ι m).1.isLt
      have h2 := (ι m).2.isLt
      unfold freqF
      rw [abs_le]; constructor <;> omega
  have hcount : ∑ ι : (Fin d → Fin (K + 1) × Fin (K + 1)), (if freqF ι = 0 then (L : ℝ) else 0) = ((K : ℝ) + 1) ^ d * L := by
    have h := card_freqF_zero (X := Fin d) K
    rw [Fintype.card_fin] at h
    have h' : ∑ ι : (Fin d → Fin (K + 1) × Fin (K + 1)), (if freqF ι = 0 then (1 : ℝ) else 0) = ((K : ℝ) + 1) ^ d := by
      have := congrArg Complex.re h
      simp only [Complex.re_sum] at this
      convert this using 1
      · refine Finset.sum_congr rfl fun ι _ => ?_
        split_ifs <;> simp
      · norm_cast
    rw [show (∑ ι : (Fin d → Fin (K + 1) × Fin (K + 1)), (if freqF ι = 0 then (L : ℝ) else 0)) =
        (∑ ι : (Fin d → Fin (K + 1) × Fin (K + 1)), (if freqF ι = 0 then (1 : ℝ) else 0)) * L by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ι _ => ?_; split_ifs <;> simp, h']
  have hcard : (Fintype.card (Fin d → Fin (K + 1) × Fin (K + 1)) : ℝ) =
      ((K : ℝ) + 1) ^ (2 * d) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; rw [pow_mul, sq]
  have hsum := norm_sum_le (Finset.univ : Finset (Fin d → Fin (K + 1) × Fin (K + 1))) fun ι => ePhase (-dotR (freqF ι) a) *
    ∑ n ∈ range L, ePhase (dotR (freqF ι) (p n))
  have hsum2 := Finset.sum_le_sum fun ι (_ : ι ∈ (Finset.univ : Finset (Fin d → Fin (K + 1) × Fin (K + 1)))) => hterm ι
  rw [Finset.sum_add_distrib, hcount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard] at hsum2
  have hreal : (∑ n ∈ range L, fejerD K (p n - a) : ℝ) ≤
      ‖((∑ n ∈ range L, fejerD K (p n - a) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  rw [hexp, norm_mul, norm_pow, norm_inv] at hreal
  have hnK : ‖(K : ℂ) + 1‖ = (K : ℝ) + 1 := by
    rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  rw [hnK] at hreal
  have hpow : ((K : ℝ) + 1) ^ (2 * d) = ((K : ℝ) + 1) ^ d * ((K : ℝ) + 1) ^ d := by
    rw [two_mul, pow_add]
  have hpos : 0 < ((K : ℝ) + 1) ^ d := pow_pos hK0 d
  calc (∑ n ∈ range L, fejerD K (p n - a) : ℝ)
      ≤ (((K : ℝ) + 1)⁻¹) ^ d * (((K : ℝ) + 1) ^ d * L + ((K : ℝ) + 1) ^ (2 * d) * E) := by
        refine hreal.trans (mul_le_mul_of_nonneg_left (hsum.trans hsum2) (by positivity))
    _ = L + ((K : ℝ) + 1) ^ d * E := by
        rw [hpow, inv_pow]
        field_simp

open Classical in
/-- Paper: c:arithmetic-sampling (the Fejér step of the grid replacement). Visits of a
sequence to a union of grid cells. -/
theorem csmp4_fejer_count {d R K : ℕ} (hR : 0 < R) (hK : 8 * (K + 1) ≤ R)
    (B : Finset (Fin d → Fin R)) (L : ℕ) (p : ℕ → Fin d → ℝ) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ k : Fin d → ℤ, k ≠ 0 → (∀ m, |k m| ≤ K) →
      ‖∑ n ∈ range L, ePhase (dotR k (p n))‖ ≤ E) :
    (((range L).filter (fun n => ∃ g ∈ B, ctorProj (p n) ∈ ctorCell R g)).card : ℝ) ≤
      (4 / ((K : ℝ) + 1)) ^ d * B.card * (L + ((K : ℝ) + 1) ^ d * E) := by
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  set c : ℝ := (4 / ((K : ℝ) + 1)) ^ d with hc
  have hc1 : c * (((K : ℝ) + 1) / 4) ^ d = 1 := by
    rw [hc, ← mul_pow]; field_simp; simp
  have hpt : ∀ n ∈ (range L).filter (fun n => ∃ g ∈ B, ctorProj (p n) ∈ ctorCell R g),
      (1 : ℝ) ≤ ∑ g ∈ B, c * fejerD K (p n - csmp4Center g) := by
    intro n hn
    obtain ⟨g, hg, hgc⟩ := (Finset.mem_filter.mp hn).2
    have h1 : 1 ≤ c * fejerD K (p n - csmp4Center g) := by
      rw [← hc1]
      exact mul_le_mul_of_nonneg_left (csmp4_fejerD_cell hR hK hgc) (by positivity)
    refine h1.trans (Finset.single_le_sum (f := fun g => c * fejerD K (p n - csmp4Center g))
      (fun g _ => mul_nonneg (by positivity) (fejerD_nonneg _ _)) hg)
  calc (((range L).filter (fun n => ∃ g ∈ B, ctorProj (p n) ∈ ctorCell R g)).card : ℝ)
      = ∑ n ∈ (range L).filter (fun n => ∃ g ∈ B, ctorProj (p n) ∈ ctorCell R g), (1 : ℝ) := by
        simp
    _ ≤ ∑ n ∈ (range L).filter (fun n => ∃ g ∈ B, ctorProj (p n) ∈ ctorCell R g),
          ∑ g ∈ B, c * fejerD K (p n - csmp4Center g) := Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ range L, ∑ g ∈ B, c * fejerD K (p n - csmp4Center g) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
          Finset.sum_nonneg fun g _ => mul_nonneg (by positivity) (fejerD_nonneg _ _)
    _ = c * ∑ g ∈ B, ∑ n ∈ range L, fejerD K (p n - csmp4Center g) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
    _ ≤ c * ∑ _g ∈ B, ((L : ℝ) + ((K : ℝ) + 1) ^ d * E) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) (by positivity)
        exact csmp4_fejerD_sum_le L p _ hE0 hE
    _ = c * B.card * (L + ((K : ℝ) + 1) ^ d * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end GelfondSarnak.PisotNumeration
