import GelfondSarnak.PisotNumeration.CSmp4GridCount
import GelfondSarnak.PisotNumeration.CAlgNorm

/-!
# The bad-cell count in the form used by the boxes

Paper, proof of Proposition `c:arithmetic-sampling`: "The union of bad grid boxes therefore
has sample proportion `O(Q^{−δ_3} + Q^{10d} X^{−2χ})`."

`csmp4_cell_count`: let `R ≥ 16`, let a set of grid cells of denominator `R` have union of
volume `≤ V_b`, and let `A = |β^{−B} V_s / c|` satisfy `A C_ξ R ≤ L^{−η}` and
`L^{η−s} R^{d−1} ≤ A c_ξ` (`c_ξ ≤ |ξ(k)| |k|^{d−1}`, `|ξ(k)| ≤ C_ξ |k|`). Then at most
`64^d V_b (L + R^d L^{1−κ})` of the `y ∈ [A₀, A₀+L)` have `p_B(V(y)/c)` in a bad cell.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csmp4_div8_ge {R : ℕ} (hR : 16 ≤ R) : (R : ℝ) / 16 ≤ ((R / 8 : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod R 8
  have h2 := Nat.mod_lt R (by norm_num : 8 > 0)
  have h3 : R ≤ 8 * (R / 8) + 7 := by omega
  have h4 : (R : ℝ) ≤ 8 * ((R / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast h3
  have h5 : (16 : ℝ) ≤ R := by exact_mod_cast hR
  linarith

open Classical in
/-- Paper: c:arithmetic-sampling, the proportion of sample points in bad grid cells. -/
theorem csmp4_cell_count {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ cξ Cξ : ℝ, 0 < κ ∧ 0 < cξ ∧ 0 < Cξ ∧ ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ s → ∀ (c : ℝ) (B : ℕ),
      |(1 / c) / β ^ B * V.coeff s| * Cξ * R ≤ (L : ℝ) ^ (-η) →
      (L : ℝ) ^ (η - s) * (R : ℝ) ^ (dimP β - 1) ≤ |(1 / c) / β ^ B * V.coeff s| * cξ →
      (((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈ cellBad)).card
          : ℝ) ≤ 64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by
  obtain ⟨cξ, Cξ, hcξ, hCξ, hξ⟩ := calg_trace_dual_real (β := β)
  obtain ⟨κ, L₀, hκ, hcount⟩ := csmp4_grid_count (β := β) hs hη hη1
  refine ⟨κ, L₀, cξ, Cξ, hκ, hcξ, hCξ, fun R hR0 hR cellBad Vb hVb hvol L hL A₀ V hV c B hup
    hlow => ?_⟩
  set K : ℕ := R / 8 - 1 with hK
  have hK1 : K + 1 = R / 8 := by omega
  have hKR : 8 * (K + 1) ≤ R := by rw [hK1]; exact Nat.mul_div_le R 8
  set Bset : Finset (Fin (dimP β) → Fin R) := cellBad.toFinset with hBset
  set A : ℝ := |(1 / c) / β ^ B * V.coeff s| with hA
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hKRr : ((K : ℝ) + 1) ≤ R := by
    have : ((K + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast (show K + 1 ≤ R by omega)
    exact_mod_cast this
  have hcond : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ m, |k m| ≤ K) →
      (L : ℝ) ^ (η - s) ≤ |(-(1 / c) / β ^ B) * xiF β k * V.coeff s| ∧
      |(-(1 / c) / β ^ B) * xiF β k * V.coeff s| ≤ (L : ℝ) ^ (-η) := by
    intro k hk hkK
    have habs : |(-(1 / c) / β ^ B) * xiF β k * V.coeff s| = A * |xiF β k| := by
      rw [hA, ← abs_mul, ← abs_neg]; congr 1; ring
    rw [habs]
    have hnorm : ‖k‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
      rw [Int.norm_eq_abs]
      have : ((|k m| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK m
      push_cast at this
      linarith
    have hn1 : 1 ≤ ‖k‖ := by
      obtain ⟨m, hm⟩ : ∃ m, k m ≠ 0 := by
        by_contra h; push Not at h; exact hk (funext h)
      refine le_trans ?_ (norm_le_pi_norm k m)
      rw [Int.norm_eq_abs]
      have : (1 : ℤ) ≤ |k m| := Int.one_le_abs hm
      exact_mod_cast this
    obtain ⟨hξu, hξl⟩ := hξ k
    have hA0 : 0 ≤ A := abs_nonneg _
    constructor
    · have h1 := hξl hk
      have hpow : ‖k‖ ^ (dimP β - 1) ≤ (R : ℝ) ^ (dimP β - 1) :=
        pow_le_pow_left₀ (by positivity) hnorm _
      have hRp : 0 < (R : ℝ) ^ (dimP β - 1) := by positivity
      have h2 : A * cξ ≤ A * |xiF β k| * (R : ℝ) ^ (dimP β - 1) := by
        calc A * cξ ≤ A * (|xiF β k| * ‖k‖ ^ (dimP β - 1)) :=
              mul_le_mul_of_nonneg_left h1 hA0
          _ ≤ A * (|xiF β k| * (R : ℝ) ^ (dimP β - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) hA0
          _ = A * |xiF β k| * (R : ℝ) ^ (dimP β - 1) := by ring
      have h3 := hlow.trans h2
      exact le_of_mul_le_mul_right h3 hRp
    · calc A * |xiF β k| ≤ A * (Cξ * ‖k‖) := mul_le_mul_of_nonneg_left hξu hA0
        _ ≤ A * (Cξ * R) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm hCξ.le) hA0
        _ = A * Cξ * R := by ring
        _ ≤ (L : ℝ) ^ (-η) := hup
  have hc := hcount R K hR0 hKR Bset L hL A₀ V hV c B hcond
  have hsub : ((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
        (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈ cellBad)) ⊆
      ((range L).filter (fun n : ℕ => ∃ g ∈ Bset,
        ctorProj (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈
          ctorCell R g)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, _, Set.mem_toFinset.mpr hn.2, csmp4_mem_cell R hR0 _⟩
  have hcard1 : (((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
        (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈ cellBad)).card
        : ℝ) ≤ (((range L).filter (fun n : ℕ => ∃ g ∈ Bset,
        ctorProj (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈
          ctorCell R g)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hvol' : volume (⋃ g ∈ Bset, ctorCell R g) ≤ ENNReal.ofReal Vb := by
    have : (⋃ g ∈ Bset, ctorCell R g) = ⋃ g ∈ cellBad, ctorCell R g := by
      ext q; simp [hBset]
    rw [this]; exact hvol
  have hB := csmp4_card_bad_le hR0 Bset hVb hvol'
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h16 : (R : ℝ) / 16 ≤ (K : ℝ) + 1 := by
    have := csmp4_div8_ge hR
    rw [← hK1] at this; push_cast at this; exact this
  have hratio : 4 / ((K : ℝ) + 1) * R ≤ 64 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hpart : (0 : ℝ) ≤ L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ) := by positivity
  have hpart2 : L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ) ≤
      L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ) := by
    have : ((K : ℝ) + 1) ^ dimP β ≤ (R : ℝ) ^ dimP β := pow_le_pow_left₀ hK0.le hKRr _
    have hLk : 0 ≤ (L : ℝ) ^ (1 - κ) := Real.rpow_nonneg hL0 _
    nlinarith
  calc _ ≤ _ := hcard1
    _ ≤ (4 / ((K : ℝ) + 1)) ^ dimP β * Bset.card *
          (L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ)) := hc
    _ ≤ (4 / ((K : ℝ) + 1)) ^ dimP β * (Vb * (R : ℝ) ^ dimP β) *
          (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by
        have h4 : 0 ≤ (4 / ((K : ℝ) + 1)) ^ dimP β := by positivity
        have hBc : (0 : ℝ) ≤ Bset.card := Nat.cast_nonneg _
        calc (4 / ((K : ℝ) + 1)) ^ dimP β * Bset.card *
              (L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ))
            ≤ (4 / ((K : ℝ) + 1)) ^ dimP β * (Vb * (R : ℝ) ^ dimP β) *
              (L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB h4) hpart
          _ ≤ _ := mul_le_mul_of_nonneg_left hpart2 (by positivity)
    _ = (4 / ((K : ℝ) + 1) * R) ^ dimP β * Vb *
          (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by rw [mul_pow]; ring
    _ ≤ 64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by
        have hpos : 0 ≤ 4 / ((K : ℝ) + 1) * R := by positivity
        have : (4 / ((K : ℝ) + 1) * R) ^ dimP β ≤ 64 ^ dimP β := pow_le_pow_left₀ hpos hratio _
        have hrest : 0 ≤ Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by positivity
        nlinarith

end GelfondSarnak.PisotNumeration
