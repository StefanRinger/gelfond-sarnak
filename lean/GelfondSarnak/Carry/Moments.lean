module

public import GelfondSarnak.Carry.GoodBlocks
public import GelfondSarnak.Carry.Iteration

@[expose] public section

/-!
# Exponential moments of bad radix blocks

The product law is proved for a single uniform residue. It is not an
independence claim about several offsets. Original one-offset marginal
bounds are transferred to this uniform model in `Carry.Marginals`.
-/

noncomputable section

namespace GelfondSarnak

open Classical
open scoped BigOperators

/-- Paper: `b:lem-randomoffsets`, the number of failed digits of one offset. -/
def blockFailureCount {R m : ℕ} (B : Finset (Fin R)) (d : Fin m → Fin R) : ℕ :=
  (Finset.univ.filter fun h => d h ∈ B).card

theorem blockFailureCount_cast {R m : ℕ} (B : Finset (Fin R)) (d : Fin m → Fin R) :
    (blockFailureCount B d : ℝ) = ∑ h : Fin m, if d h ∈ B then (1 : ℝ) else 0 := by
  simpa only [blockFailureCount] using
    (Finset.sum_boole (R := ℝ) (fun h : Fin m => d h ∈ B) Finset.univ).symm

/-- Paper: `b:lem-randomoffsets`, exponentiation turns the failure count into a product. -/
theorem exp_blockFailureCount {R m : ℕ} (B : Finset (Fin R)) (d : Fin m → Fin R)
    (t : ℝ) :
    Real.exp (t * blockFailureCount B d) =
      ∏ h : Fin m, if d h ∈ B then Real.exp t else 1 := by
  rw [blockFailureCount_cast, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro h _
  by_cases hh : d h ∈ B <;> simp [hh]

theorem sum_exp_failure_indicator {R : ℕ} (B : Finset (Fin R)) (t : ℝ) :
    (∑ d : Fin R, if d ∈ B then Real.exp t else 1) =
      (R : ℝ) + (Real.exp t - 1) * (B.card : ℝ) := by
  have heq (d : Fin R) : (if d ∈ B then Real.exp t else 1) =
      1 + (Real.exp t - 1) * (if d ∈ B then (1 : ℝ) else 0) := by
    by_cases hd : d ∈ B <;> simp [hd]
  simp_rw [heq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc : (∑ d : Fin R, if d ∈ B then (1 : ℝ) else 0) = (B.card : ℝ) := by
    simp
  rw [hc]
  simp

/-- Paper: `b:lem-randomoffsets`, the exact one-offset binomial moment. -/
theorem uniform_blockFailure_moment {Q R m : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hdiv : R ^ m ∣ Q) (B : Finset (Fin R)) (t : ℝ) :
    (∑ n : Fin Q, Real.exp (t * blockFailureCount B (radixPrefix hR m n))) / (Q : ℝ) =
      (1 + (Real.exp t - 1) * (B.card : ℝ) / (R : ℝ)) ^ m := by
  simp_rw [exp_blockFailureCount]
  rw [uniform_radixPrefix_product hR hQ hdiv
    (fun (_ : Fin m) (d : Fin R) => if d ∈ B then Real.exp t else 1)]
  simp_rw [sum_exp_failure_indicator]
  have hRr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have heq : ((R : ℝ) + (Real.exp t - 1) * B.card) / (R : ℝ) =
      1 + (Real.exp t - 1) * (B.card : ℝ) / (R : ℝ) := by field_simp
  simp [heq]

/-- Paper: `b:lem-randomoffsets`, the paper's block sizes give failure mass at most `1/(8s)`. -/
theorem badOffset_proportion_le {a s q Z H : ℕ} (hs : 0 < s) (hq : 0 < q)
    (hZ : 32 * s * (a + 2) ^ 2 ≤ Z) (hH : 16 * s * q ≤ H) :
    ((badOffsetSet a q Z H).card : ℝ) / ((Z * H : ℕ) : ℝ) ≤ 1 / (8 * (s : ℝ)) := by
  have hP : 0 < (a + 2) ^ 2 := by positivity
  have hZpos : 0 < Z := by nlinarith
  have hHpos : 0 < H := by nlinarith
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZpos
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hZRbound : 32 * (s : ℝ) * ((a + 2 : ℕ) : ℝ) ^ 2 ≤ Z := by exact_mod_cast hZ
  have hHRbound : 16 * (s : ℝ) * q ≤ H := by exact_mod_cast hH
  have hc : ((badOffsetSet a q Z H).card : ℝ) ≤
      2 * ((a + 2 : ℕ) : ℝ) ^ 2 * H + q * Z := by
    exact_mod_cast card_badOffsetSet_le (a := a) (q := q) (H := H) hZpos
  rw [Nat.cast_mul]
  apply (div_le_iff₀ (mul_pos hZR hHR)).2
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ (by positivity : 0 < 8 * (s : ℝ))).2
  have hterm₀ := mul_le_mul_of_nonneg_right hZRbound (le_of_lt hHR)
  have hterm₁ := mul_le_mul_of_nonneg_right hHRbound (le_of_lt hZR)
  have hcount := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 8 * (s : ℝ))
  nlinarith

theorem failure_moment_factor_le_exp {s : ℕ} (hs : 0 < s) (g p : ℝ)
    (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1) (hp : 0 ≤ p)
    (hpbound : p ≤ 1 / (8 * (s : ℝ))) :
    1 + (Real.exp ((s : ℝ) * g / 2) - 1) * p ≤ Real.exp (g / 8) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have ht : 0 ≤ (s : ℝ) * g / 2 := by positivity
  have ht1 : |(s : ℝ) * g / 2| ≤ 1 := by rw [abs_of_nonneg ht]; linarith
  have hexp : Real.exp ((s : ℝ) * g / 2) - 1 ≤ (s : ℝ) * g := by
    have h := Real.abs_exp_sub_one_le ht1
    rw [abs_of_nonneg ht] at h
    exact (le_abs_self _).trans (by linarith)
  have hprod := mul_le_mul_of_nonneg_right hexp hp
  have hprob := mul_le_mul_of_nonneg_left hpbound (mul_nonneg hsR.le hg)
  have halg : (s : ℝ) * g * (1 / (8 * (s : ℝ))) = g / 8 := by field_simp
  rw [halg] at hprob
  linarith [Real.add_one_le_exp (g / 8)]

/-- Paper: `b:lem-randomoffsets`, the uniform one-offset exponential moment. -/
theorem uniform_blockFailure_moment_le {Q R m s : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hdiv : R ^ m ∣ Q) (hs : 0 < s) (B : Finset (Fin R)) (g : ℝ)
    (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1)
    (hbad : (B.card : ℝ) / (R : ℝ) ≤ 1 / (8 * (s : ℝ))) :
    (∑ n : Fin Q, Real.exp ((s : ℝ) * g / 2 *
      blockFailureCount B (radixPrefix hR m n))) / (Q : ℝ) ≤
      Real.exp (g * (m : ℝ) / 8) := by
  rw [uniform_blockFailure_moment hR hQ hdiv]
  have hbase := failure_moment_factor_le_exp hs g ((B.card : ℝ) / R) hg hsg
    (by positivity) hbad
  rw [← mul_div_assoc] at hbase
  have hnonneg : 0 ≤ 1 + (Real.exp ((s : ℝ) * g / 2) - 1) * (B.card : ℝ) / R := by
    have hge : 1 ≤ Real.exp ((s : ℝ) * g / 2) := Real.one_le_exp_iff.2 (by positivity)
    positivity
  have hp := pow_le_pow_left₀ hnonneg hbase m
  rw [← Real.exp_nat_mul] at hp
  convert hp using 1
  congr 1
  ring

/-- Paper: `b:lem-randomoffsets`, the actual exceptional-offset set satisfies the moment bound. -/
theorem uniform_badOffset_moment_le {a s q Z H Q m : ℕ} (hs : 0 < s) (hq : 0 < q)
    (hZ : 32 * s * (a + 2) ^ 2 ≤ Z) (hH : 16 * s * q ≤ H)
    (hR : 0 < Z * H) (hQ : 0 < Q) (hdiv : (Z * H) ^ m ∣ Q)
    (g : ℝ) (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1) :
    (∑ n : Fin Q, Real.exp ((s : ℝ) * g / 2 *
      blockFailureCount (badOffsetSet a q Z H) (radixPrefix hR m n))) / (Q : ℝ) ≤
      Real.exp (g * (m : ℝ) / 8) :=
  uniform_blockFailure_moment_le hR hQ hdiv hs (badOffsetSet a q Z H) g hg hsg
    (badOffset_proportion_le hs hq hZ hH)

end GelfondSarnak
