import GelfondSarnak.PisotNumeration.CSmp2Data
import GelfondSarnak.PisotNumeration.CSmp2TypeII

/-!
# The mass of the data measure

Paper, proof of Proposition `c:arithmetic-sampling`: "The resulting positive measure on
`(y, u)`, of mass `𝒲(y,u)/(YU)`, has total mass at most two", and (original offsets)
"`c:reserved-row-law` dominates the measure of every event by twice its unweighted measure".

* `csmp3_weight_mean_le_two`: `𝔼_{u∈[U]} 𝒲(y, u) ≤ 2` at every row-independent `y`
  (`c:reserved-row-law` with `a = 0`).
* `csmp3_data_mass`: the total mass of `csmp2Data` is `Y^{−1} ∑_{y ∈ J_g} 𝔼_u w(y, u)`.
* `csmp3Jg A₀ L bad`: the retained sample points `A₀ + n`, `n < L`, `A₀ + n ∉ bad`;
  `csmp3_mass_le_two`: with the weight `w = 𝒲` the total mass is at most two whenever the
  weighted translation gives `Y^{−1}∑_{n} 𝔼_u 𝒲(A₀+n, u) ≤ 2` (its last conclusion).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:reserved-row-law with `a = 0`: the mean weight is at most two. -/
theorem csmp3_weight_mean_le_two (r A B K s : ℕ) (hA : 20 ≤ A) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin r → ℝ)
      (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g r s lset α mm N K y →
      ∀ U : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U →
        cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm y u) ≤ 2 := by
  obtain ⟨N₁, hlaw⟩ := csmp2_rowWeight_law r A B K s hA hs hK
  refine ⟨max N₁ 1, fun N hN g hg lset α mm y hind U hU => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have h := hlaw N (le_trans (le_max_left _ _) hN) g hg lset α mm y hind U hU 0 (fun R => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity)
  have h0 : ∀ u : ℤ, csmp2ResVal α mm (0 : CSampResv g r s lset → ℤ) y * u = 0 := fun u => by
    simp [csmp2ResVal]
  simp only [h0, if_true] at h
  have he : ∀ u : ℤ, (csampRowWeight g r s lset 1 N A α mm y u : ℂ) * e 0 =
      ((csampRowWeight g r s lset 1 N A α mm y u : ℝ) : ℂ) := fun u => by
    rw [show e 0 = 1 by simp [e]]; ring
  simp only [he] at h
  have hc : cupMean U (fun u => ((csampRowWeight g r s lset 1 N A α mm y u : ℝ) : ℂ)) =
      ((cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm y u) : ℝ) : ℂ) := by
    unfold cupMean cupRealMean; push_cast; rfl
  rw [hc] at h
  have h2 : |cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm y u) - 1| ≤
      N ^ (-(20 * (K : ℝ))) := by
    have := h
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have h3 : N ^ (-(20 * (K : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg _; linarith)
  have := (abs_le.mp h2).2
  linarith

/-- The total mass of the data measure. -/
theorem csmp3_data_mass {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (Jg : Finset ℤ) (U : ℕ)
    (Y : ℝ) (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) :
    ∑ ι, (csmp2Data pp Jg U Y hY w hw).mass ι = Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (w y) := by
  have h := csmp2Data_sum pp Jg U Y hY w hw (fun _ => 1)
  simp only [mul_one] at h
  rw [h]

/-- The retained sample points `A₀ + n`, `n < L`, `A₀ + n ∉ bad`. -/
def csmp3Jg (A₀ : ℤ) (L : ℕ) (bad : Finset ℤ) : Finset ℤ :=
  ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad)).image (fun n : ℕ => A₀ + n)

theorem csmp3Jg_sum {M : Type*} [AddCommMonoid M] (A₀ : ℤ) (L : ℕ) (bad : Finset ℤ)
    (f : ℤ → M) :
    ∑ y ∈ csmp3Jg A₀ L bad, f y =
      ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad), f (A₀ + n) := by
  unfold csmp3Jg
  rw [Finset.sum_image fun a _ b _ h => by simpa using h]

theorem csmp3Jg_mem {A₀ : ℤ} {L : ℕ} {bad : Finset ℤ} {y : ℤ} (hy : y ∈ csmp3Jg A₀ L bad) :
    ∃ n : ℕ, n < L ∧ A₀ + (n : ℤ) ∉ bad ∧ y = A₀ + n := by
  unfold csmp3Jg at hy
  rw [Finset.mem_image] at hy
  obtain ⟨n, hn, rfl⟩ := hy
  rw [Finset.mem_filter, Finset.mem_range] at hn
  exact ⟨n, hn.1, hn.2, rfl⟩

theorem csmp3Jg_bounds {A₀ : ℤ} {L : ℕ} {bad : Finset ℤ} :
    ∀ y ∈ csmp3Jg A₀ L bad, A₀ ≤ y ∧ y < A₀ + L := by
  intro y hy
  obtain ⟨n, hn, -, rfl⟩ := csmp3Jg_mem hy
  omega

/-- Paper: c:arithmetic-sampling, total mass at most two. -/
theorem csmp3_mass_le_two {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (A₀ : ℤ) (L : ℕ)
    (bad : Finset ℤ) (U : ℕ) (Y : ℝ) (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    (h2 : Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
      cupRealMean U (w (A₀ + n)) ≤ 2) :
    ∑ ι, (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw).mass ι ≤ 2 := by
  rw [csmp3_data_mass, csmp3Jg_sum]
  exact h2

end GelfondSarnak.PisotNumeration
