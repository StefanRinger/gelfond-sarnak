import GelfondSarnak.PisotNumeration.CSmp4Fejer

/-!
# Ostrowski local estimate (assembly): arc bounds from character bounds

Paper, c:ostrowski-local (proof): "Test 1 is its root test. The original offsets are test 4,
and its nonzero-copy Fourier estimates through `Q^6` give arc errors `O(Q^{-3})` by Fejér
approximation."

`costm_fejer_arc`: for a finite nonnegative measure `w` on points `y_ω ∈ 𝕋` whose characters
`|∑ w e(k y)| ≤ E` for `0 < |k| ≤ K`, every arc `{y : {y − b} < ℓ}` has mass at most
`(32 ℓ + 8/(K+1)) (∑ w + (K+1) E)`. The arc is covered by `⌈8(K+1)ℓ⌉ + 1` translates of the
neighbourhood `|u| ≤ 1/(8(K+1))` on which the Fejér kernel is at least `(K+1)/4`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

/-- The weighted sum of a translated Fejér kernel. -/
lemma costm_fejer_wsum {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (y : Ω → ℝ)
    (K : ℕ) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ k : ℤ, k ≠ 0 → |k| ≤ K → ‖∑ ω, (w ω : ℂ) * ePhase (k * y ω)‖ ≤ E) (a : ℝ) :
    ∑ ω, w ω * fejer K (y ω - a) ≤ ∑ ω, w ω + ((K : ℝ) + 1) * E := by
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  set kq : Fin (K + 1) × Fin (K + 1) → ℤ := fun q => ((q.1 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ) with hkq
  have hexp : ((∑ ω, w ω * fejer K (y ω - a) : ℝ) : ℂ) = ((K : ℂ) + 1)⁻¹ *
      ∑ q : Fin (K + 1) × Fin (K + 1), ePhase (-((kq q : ℝ) * a)) *
        ∑ ω, (w ω : ℂ) * ePhase ((kq q : ℝ) * y ω) := by
    push_cast
    simp_rw [fejer_expand]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun ω _ => ?_
    have : ePhase (((((q.1 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ) : ℤ) : ℝ) * (y ω - a)) =
        ePhase (-((kq q : ℝ) * a)) * ePhase ((kq q : ℝ) * y ω) := by
      rw [← ePhase_add]; congr 1; simp only [hkq]; ring
    rw [this]
    ring
  set S : ℝ := ∑ ω, w ω with hS
  have hterm : ∀ q : Fin (K + 1) × Fin (K + 1), ‖ePhase (-((kq q : ℝ) * a)) *
      ∑ ω, (w ω : ℂ) * ePhase ((kq q : ℝ) * y ω)‖ ≤ (if q.1 = q.2 then S else 0) + E := by
    intro q
    rw [norm_mul, norm_ePhase, one_mul]
    by_cases h : q.1 = q.2
    · rw [if_pos h]
      have h0 : kq q = 0 := by simp only [hkq, h, sub_self]
      rw [h0]
      simp only [Int.cast_zero, zero_mul, ePhase_zero, mul_one]
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun ω _ => hw ω)]
      linarith
    · rw [if_neg h, zero_add]
      refine hE _ ?_ ?_
      · intro h0
        apply h
        simp only [hkq, sub_eq_zero, Nat.cast_inj] at h0
        exact Fin.ext h0
      · have h1 := q.1.isLt
        have h2 := q.2.isLt
        simp only [hkq]
        rw [abs_le]; constructor <;> omega
  have hcount : ∑ q : Fin (K + 1) × Fin (K + 1), ((if q.1 = q.2 then S else 0) + E) =
      ((K : ℝ) + 1) * S + ((K : ℝ) + 1) ^ 2 * E := by
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hreal : (∑ ω, w ω * fejer K (y ω - a) : ℝ) ≤
      ‖((∑ ω, w ω * fejer K (y ω - a) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  rw [hexp, norm_mul, norm_inv] at hreal
  have hnK : ‖(K : ℂ) + 1‖ = (K : ℝ) + 1 := by
    rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  rw [hnK] at hreal
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hterm q)
  rw [hcount] at hsum
  calc (∑ ω, w ω * fejer K (y ω - a) : ℝ)
      ≤ ((K : ℝ) + 1)⁻¹ * (((K : ℝ) + 1) * S + ((K : ℝ) + 1) ^ 2 * E) :=
        hreal.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = S + ((K : ℝ) + 1) * E := by field_simp

/-- Paper, c:ostrowski-local (proof): Fejér approximation of an arc. A finite nonnegative
measure whose nonzero characters through `K` are at most `E` has mass at most
`(32 ℓ + 8/(K+1)) (∑ w + (K+1) E)` on every arc `{y : {y − b} < ℓ}`. -/
theorem costm_fejer_arc {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (y : Ω → ℝ)
    (K : ℕ) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ k : ℤ, k ≠ 0 → |k| ≤ K → ‖∑ ω, (w ω : ℂ) * ePhase (k * y ω)‖ ≤ E) (b ℓ : ℝ)
    (hℓ : 0 ≤ ℓ) :
    ∑ ω, w ω * (if Int.fract (y ω - b) < ℓ then 1 else 0) ≤
      (32 * ℓ + 8 / ((K : ℝ) + 1)) * (∑ ω, w ω + ((K : ℝ) + 1) * E) := by
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  set δ : ℝ := 1 / (8 * ((K : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set n : ℕ := ⌈8 * ((K : ℝ) + 1) * ℓ⌉₊ with hn
  have hc : (4 / ((K : ℝ) + 1)) * (((K : ℝ) + 1) / 4) = 1 := by field_simp
  have hpt : ∀ ω, (if Int.fract (y ω - b) < ℓ then (1 : ℝ) else 0) ≤
      (4 / ((K : ℝ) + 1)) * ∑ m ∈ range (n + 1), fejer K (y ω - (b + m * δ)) := by
    intro ω
    have hnn : 0 ≤ (4 / ((K : ℝ) + 1)) * ∑ m ∈ range (n + 1), fejer K (y ω - (b + m * δ)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => fejer_nonneg _ _)
    split_ifs with h
    · set u := Int.fract (y ω - b) with hu
      have hu0 : 0 ≤ u := Int.fract_nonneg _
      set m := ⌊u / δ⌋₊ with hm
      have hm1 : (m : ℝ) ≤ u / δ := Nat.floor_le (div_nonneg hu0 hδ0.le)
      have hm2 : u / δ < m + 1 := Nat.lt_floor_add_one _
      have hmδ1 : (m : ℝ) * δ ≤ u := by rwa [le_div_iff₀ hδ0] at hm1
      have hmδ2 : u < ((m : ℝ) + 1) * δ := by rwa [div_lt_iff₀ hδ0] at hm2
      have hmn : m < n + 1 := by
        have h1 : u / δ < 8 * ((K : ℝ) + 1) * ℓ := by
          rw [div_lt_iff₀ hδ0, hδ]
          have : 8 * ((K : ℝ) + 1) * ℓ * (1 / (8 * ((K : ℝ) + 1))) = ℓ := by field_simp
          rw [this]; exact h
        have h2 : (m : ℝ) < n := lt_of_le_of_lt hm1 (lt_of_lt_of_le h1 (Nat.le_ceil _))
        have : m < n := by exact_mod_cast h2
        omega
      have hsplit : y ω - (b + m * δ) = (u - m * δ) - ((-⌊y ω - b⌋ : ℤ) : ℝ) := by
        have := Int.floor_add_fract (y ω - b)
        rw [← hu] at this
        push_cast
        linarith
      have hlow : ((K : ℝ) + 1) / 4 ≤ fejer K (y ω - (b + m * δ)) := by
        rw [hsplit, csmp4_fejer_sub_int]
        refine csmp4_fejer_lower K ?_
        rw [abs_le]
        constructor <;> nlinarith
      calc (1 : ℝ) = (4 / ((K : ℝ) + 1)) * (((K : ℝ) + 1) / 4) := hc.symm
        _ ≤ (4 / ((K : ℝ) + 1)) * fejer K (y ω - (b + m * δ)) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.single_le_sum (f := fun m : ℕ => fejer K (y ω - (b + m * δ)))
              (fun m _ => fejer_nonneg _ _) (Finset.mem_range.2 hmn)
    · exact hnn
  set S : ℝ := ∑ ω, w ω with hS
  have hS0 : 0 ≤ S + ((K : ℝ) + 1) * E := by
    have : 0 ≤ S := Finset.sum_nonneg fun ω _ => hw ω
    positivity
  have hn1 : ((n : ℝ) + 1) ≤ 8 * ((K : ℝ) + 1) * ℓ + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 8 * ((K : ℝ) + 1) * ℓ)
    rw [← hn] at this
    linarith
  calc ∑ ω, w ω * (if Int.fract (y ω - b) < ℓ then 1 else 0)
      ≤ ∑ ω, w ω * ((4 / ((K : ℝ) + 1)) *
          ∑ m ∈ range (n + 1), fejer K (y ω - (b + m * δ))) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw ω)
    _ = (4 / ((K : ℝ) + 1)) * ∑ m ∈ range (n + 1), ∑ ω, w ω * fejer K (y ω - (b + m * δ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ ≤ (4 / ((K : ℝ) + 1)) * ∑ _m ∈ range (n + 1), (S + ((K : ℝ) + 1) * E) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
          costm_fejer_wsum w hw y K hE0 hE _) (by positivity)
    _ = (4 / ((K : ℝ) + 1)) * ((n : ℝ) + 1) * (S + ((K : ℝ) + 1) * E) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (4 / ((K : ℝ) + 1)) * (8 * ((K : ℝ) + 1) * ℓ + 2) * (S + ((K : ℝ) + 1) * E) := by
        refine mul_le_mul_of_nonneg_right ?_ hS0
        exact mul_le_mul_of_nonneg_left hn1 (by positivity)
    _ = (32 * ℓ + 8 / ((K : ℝ) + 1)) * (S + ((K : ℝ) + 1) * E) := by
        congr 1; field_simp; ring

end GelfondSarnak.PisotNumeration.COst
