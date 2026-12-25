import GelfondSarnak.LocalLaws.OstCompareF

/-!
# (cllt:o-compare), the smoothing errors

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions": the smoothing errors of the arc
readouts (one function per residue class) and of the digit readouts (on both samples), from
Lemma `a:readout-smoothing` (`ReadoutSmoothingStatement`, in the finite form
`ost_readout_finite`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_uniform_wt (S S' : Finset ℕ) (hS' : S' ⊆ S) {N : ℝ} (hN : 0 < N)
    (hNS : (S.card : ℝ) ≤ N) :
    (∀ n ∈ S', (0 : ℝ) ≤ 1 / N) ∧ ∑ _n ∈ S', (1 / N : ℝ) ≤ 1 := by
  refine ⟨fun _ _ => by positivity, ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hN]
  exact le_trans (by exact_mod_cast Finset.card_le_card hS') hNS

/-- The arc smoothing error on the `V` side. -/
theorem ost_arc_smooth (hRS : ReadoutSmoothingStatement) (hb : Bounded a A) (j₀ : ℕ) (rS sS : ℤ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧ ∀ (P : Polynomial ℚ) (b j K : ℕ) (S : Finset ℕ) (N : ℝ)
      (V : ℕ → ℝ) (η : ℝ), 0 < N → (S.card : ℝ) ≤ N → 2 ≤ K →
      (∀ k : ℤ, k ≠ 0 → |(k : ℝ)| ≤ K → ∀ aa : ℕ,
        ‖∑ n ∈ S, eR ((k : ℝ) * alpha a / dAlpha a A * V n +
          (aa : ℝ) * n / (ostB P * dAlpha a A : ℕ))‖ / N ≤ η) →
      (∑ n ∈ S,
          ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
              (ostYA a (dAlpha a A) (V n)) -
            fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS
              (intEval P (n % (ostB P * dAlpha a A)) + b) j) (ostYA a (dAlpha a A) (V n))‖) / N ≤
        (ostB P * dAlpha a A : ℕ) * (C * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) * η)) := by
  obtain ⟨C, hC, hfin⟩ := ost_readout_finite hRS (Fin 1)
  obtain ⟨B, hB, hthick⟩ := ostArcRd_thick hb j₀ rS sS
  refine ⟨C, B, hC, hB, fun P b j K S N V η hN hNS hK hmom => ?_⟩
  set m := ostB P * dAlpha a A
  have hm : 1 ≤ m := Nat.mul_pos (Nat.factorial_pos _) (cost_dAlpha_pos hb)
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := range m) (g := fun n => n % m)
    (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (by omega))), Finset.sum_div]
  have hcls : ∀ c ∈ range m, (∑ n ∈ S.filter (fun n => n % m = c),
        ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % m) + b) j (ostYA a (dAlpha a A) (V n)) -
          fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % m) + b) j)
            (ostYA a (dAlpha a A) (V n))‖) / N ≤
      C * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) * η) := by
    intro c hc
    have hc' := Finset.mem_range.mp hc
    have hrw : ∑ n ∈ S.filter (fun n => n % m = c),
        ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % m) + b) j (ostYA a (dAlpha a A) (V n)) -
          fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % m) + b) j)
            (ostYA a (dAlpha a A) (V n))‖ =
        ∑ n ∈ S.filter (fun n => n % m = c),
        ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j (ostYA a (dAlpha a A) (V n)) -
          fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j)
            (ostYA a (dAlpha a A) (V n))‖ := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2]
    rw [hrw]
    obtain ⟨hw0, hw1⟩ := ost_uniform_wt S (S.filter (fun n => n % m = c))
      (Finset.filter_subset _ _) hN hNS
    have := (hfin (ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j) B K η
      (S.filter (fun n => n % m = c)) (fun _ => 1 / N) (fun n => ostYA a (dAlpha a A) (V n))
      (ostArcRd_measurable hb _ _ _ _ _ _) (fun x => (ostArcRd_norm _ _ _ _ _ _ x).le) hB
      (fun δ hδ _ => hthick _ _ δ hδ) hw0 hw1 hK
      (ost_arc_fourier S hN hm hc' V (dAlpha a A) K hmom)).1
    rw [Finset.sum_div]
    simp only [Fintype.card_fin, pow_one] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  calc ∑ c ∈ range m, (∑ n ∈ S.filter (fun n => n % m = c),
        ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % m) + b) j (ostYA a (dAlpha a A) (V n)) -
          fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % m) + b) j)
            (ostYA a (dAlpha a A) (V n))‖) / N
      ≤ ∑ _c ∈ range m, C * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) * η) :=
        Finset.sum_le_sum hcls
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The digit smoothing error, for any finite sample of real inputs. -/
theorem ost_digit_smooth (hRS : ReadoutSmoothingStatement) (A : ℕ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ (i K : ℕ), 1 ≤ i →
      ∀ (S : Finset ℕ) (N : ℝ) (V : ℕ → ℝ) (η : ℝ), 0 < N → (S.card : ℝ) ≤ N → 2 ≤ K →
      (∀ κ : Fin 2 → ℤ, κ ≠ 0 → ‖κ‖ ≤ K →
        ‖∑ n ∈ S, eR ((castZ2 κ ⬝ᵥ bvec a (i + 1)) * V n)‖ / N ≤ η) →
      (∑ n ∈ S, ‖ostDigitRd a A i (ostYD a (i + 1) (V n)) -
          fejerSmooth K (ostDigitRd a A i) (ostYD a (i + 1) (V n))‖) / N ≤
        C * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) := by
  obtain ⟨C, hC, hfin⟩ := ost_readout_finite hRS (Fin 2)
  obtain ⟨B, hB, hthick⟩ := ostDigitRd_thick A
  refine ⟨C, B, hC, hB, fun a hb i K hi S N V η hN hNS hK hmom => ?_⟩
  obtain ⟨hw0, hw1⟩ := ost_uniform_wt S S (subset_refl _) hN hNS
  have := (hfin (ostDigitRd a A i) B K η S (fun _ => 1 / N) (fun n => ostYD a (i + 1) (V n))
    (ostDigitRd_measurable i) (ostDigitRd_norm_le hb hi) hB
    (fun δ hδ _ => hthick a hb i hi δ hδ) hw0 hw1 hK
    (ost_digit_fourier S hN V (i + 1) K hmom)).1
  rw [Finset.sum_div]
  simp only [Fintype.card_fin] at this
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

end GelfondSarnak.LocalLaws
