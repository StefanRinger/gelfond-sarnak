import GelfondSarnak.Morphic.ProjectedMultiplicativity

/-!
# Residues in the common model

Paper, proof of Theorem `d:weight-spectrum`: "Residue coordinates have their usual uniform
distribution on every height interval, by elementary counting."

* `tendsto_avg_gmod`: averages of `n ↦ G(n mod Q)` over `1 ≤ n ≤ M` tend to the mean of `G`.
* `IsPointLimit.integral_resFun`: in every limit of the samples, the continuous residue test
  `resFun Q G` has integral `Q⁻¹ ∑_r G(r)`.
* `sum_range_mul_coprime`, `sum_range_prod_sq`: the Chinese remainder theorem in the form used
  for means of products of local factors (`Q = ∏_{p∈P} p²`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate BoundedContinuousFunction

/-! ### Averages of periodic sequences -/

/-- `n ↦ G(n mod Q)`. -/
def gmod {Q : ℕ} (hQ : 1 ≤ Q) (G : Fin Q → ℂ) (n : ℕ) : ℂ :=
  G ⟨n % Q, Nat.mod_lt n (by omega)⟩

theorem sum_range_gmod_mul {Q : ℕ} (hQ : 1 ≤ Q) (G : Fin Q → ℂ) (k : ℕ) :
    ∑ n ∈ Finset.range (Q * k), gmod hQ G n = k * ∑ r, G r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have h1 : ∑ x ∈ Finset.range Q, gmod hQ G (Q * k + x) = ∑ r, G r := by
      rw [← Fin.sum_univ_eq_sum_range (fun x => gmod hQ G (Q * k + x)) Q]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [gmod]
      congr 1
      refine Fin.ext ?_
      show (Q * k + (r : ℕ)) % Q = r
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    rw [h1]
    push_cast
    ring

theorem norm_sum_Icc_gmod_sub_le {Q : ℕ} (hQ : 1 ≤ Q) (G : Fin Q → ℂ) (hG : ∀ r, ‖G r‖ ≤ 1)
    (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, gmod hQ G n - (((M + 1) / Q : ℕ) : ℂ) * ∑ r, G r‖ ≤ Q + 1 := by
  have hgn : ∀ n, ‖gmod hQ G n‖ ≤ 1 := fun n => hG _
  have hsplit : ∑ n ∈ Finset.range (M + 1), gmod hQ G n =
      gmod hQ G 0 + ∑ n ∈ Finset.Icc 1 M, gmod hQ G n := by
    have : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [this, Finset.sum_insert (by simp)]
  set k := (M + 1) / Q with hk
  set s := (M + 1) % Q with hs
  have hMk : M + 1 = Q * k + s := (Nat.div_add_mod (M + 1) Q).symm
  have hrange : ∑ n ∈ Finset.range (M + 1), gmod hQ G n =
      k * ∑ r, G r + ∑ x ∈ Finset.range s, gmod hQ G (Q * k + x) := by
    rw [hMk, Finset.sum_range_add, sum_range_gmod_mul]
  have hsQ : s < Q := Nat.mod_lt _ (by omega)
  have hrem : ‖∑ x ∈ Finset.range s, gmod hQ G (Q * k + x)‖ ≤ s := by
    calc ‖∑ x ∈ Finset.range s, gmod hQ G (Q * k + x)‖
        ≤ ∑ x ∈ Finset.range s, ‖gmod hQ G (Q * k + x)‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ Finset.range s, (1 : ℝ) := Finset.sum_le_sum fun x _ => hgn _
      _ = s := by simp
  have hid : ∑ n ∈ Finset.Icc 1 M, gmod hQ G n - (k : ℂ) * ∑ r, G r =
      ∑ x ∈ Finset.range s, gmod hQ G (Q * k + x) - gmod hQ G 0 := by
    have := hsplit.symm.trans hrange
    linear_combination this
  rw [hid]
  have hsQ' : (s : ℝ) ≤ Q := by exact_mod_cast hsQ.le
  calc ‖∑ x ∈ Finset.range s, gmod hQ G (Q * k + x) - gmod hQ G 0‖
      ≤ ‖∑ x ∈ Finset.range s, gmod hQ G (Q * k + x)‖ + ‖gmod hQ G 0‖ := norm_sub_le _ _
    _ ≤ s + 1 := add_le_add hrem (hgn 0)
    _ ≤ Q + 1 := by linarith

/-- Averages of a periodic sequence over `1 ≤ n ≤ M` tend to its mean. -/
theorem tendsto_avg_gmod {Q : ℕ} (hQ : 1 ≤ Q) (G : Fin Q → ℂ) (hG : ∀ r, ‖G r‖ ≤ 1)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun j => ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), gmod hQ G n) atTop (𝓝 ((Q : ℂ)⁻¹ * ∑ r, G r)) := by
  set S := ∑ r, G r with hSdef
  have hM1 : Tendsto (fun j => M j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ _) hM
  have hk := tendsto_natDiv_div hM1 hQ
  have hr : Tendsto (fun j => ((M j + 1 : ℕ) : ℝ) / (M j : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun j => 1 + 1 / (M j : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.comp hM)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hM.eventually (eventually_ge_atTop 1)] with j hj
    have : (M j : ℝ) ≠ 0 := by exact_mod_cast (show M j ≠ 0 by omega)
    push_cast
    field_simp
  have hkM : Tendsto (fun j => (((M j + 1) / Q : ℕ) : ℝ) / (M j : ℝ)) atTop
      (𝓝 ((Q : ℝ)⁻¹)) := by
    have := hk.mul hr
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hM.eventually (eventually_ge_atTop 1)] with j hj
    have h1 : ((M j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hkMc : Tendsto (fun j => Complex.ofReal ((((M j + 1) / Q : ℕ) : ℝ) / (M j : ℝ))) atTop
      (𝓝 (((Q : ℝ)⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hkM
  have hmain := hkMc.mul_const S
  have herr : Tendsto (fun j => ((M j : ℂ))⁻¹ *
      (∑ n ∈ Finset.Icc 1 (M j), gmod hQ G n - (((M j + 1) / Q : ℕ) : ℂ) * S)) atTop (𝓝 0) := by
    have hb : Tendsto (fun j => ((Q : ℝ) + 1) * (1 / (M j : ℝ))) atTop (𝓝 (((Q : ℝ) + 1) * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat.comp hM)
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hM.eventually (eventually_ge_atTop 1)] with j hj
    have hMpos : (0 : ℝ) < M j := by exact_mod_cast hj
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hMpos]
    calc _ ≤ (Q : ℝ) + 1 := norm_sum_Icc_gmod_sub_le hQ G hG (M j)
      _ = (M j : ℝ) * (((Q : ℝ) + 1) * (1 / (M j : ℝ))) := by field_simp
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  have hlim : ((((Q : ℝ)⁻¹ : ℝ) : ℂ)) * S = (Q : ℂ)⁻¹ * S := by push_cast; rfl
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [hM.eventually (eventually_ge_atTop 1)] with j hj
  have hM0 : (M j : ℂ) ≠ 0 := by exact_mod_cast (show M j ≠ 0 by omega)
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- Paper: "Residue coordinates have their usual uniform distribution [...] by elementary
counting." In every limit of the samples, `∫ resFun Q G = Q⁻¹ ∑_r G(r)`. -/
theorem IsPointLimit.integral_resFun {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    {Q : ℕ} (hQ : 1 ≤ Q) {G : Fin Q → ℂ} (hG : ∀ r, ‖G r‖ ≤ 1) :
    ∫ ω, resFun Q G ω ∂ξ = (Q : ℂ)⁻¹ * ∑ r, G r := by
  have h1 := hξ.2 (resTest Q G)
  show ∫ ω, resTest Q G ω ∂ξ = _
  refine tendsto_nhds_unique h1 ((tendsto_avg_gmod hQ G hG hM).congr fun j => ?_)
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  show gmod hQ G n = resFun Q G (modelPoint N u t j n)
  rw [resFun_modelPoint hQ hG]
  rfl

/-! ### The Chinese remainder theorem for sums of products -/

theorem sum_range_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (F f : ℕ → ℂ) :
    ∑ x ∈ Finset.range (m * n), F (x % m) * f (x % n) =
      (∑ a ∈ Finset.range m, F a) * ∑ b ∈ Finset.range n, f b := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij (fun x => (x % m, x % n)) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hn⟩
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    have h1 : x ≡ y [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨hxy.1, hxy.2⟩
    exact Nat.ModEq.eq_of_lt_of_lt h1 (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hab
    refine ⟨Nat.chineseRemainder hmn a b, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.chineseRemainder_lt_mul hmn a b hm.ne' hn.ne')), ?_⟩
    have h1 := (Nat.chineseRemainder hmn a b).2.1
    have h2 := (Nat.chineseRemainder hmn a b).2.2
    simp only [Prod.mk.injEq]
    exact ⟨(show _ = a % m from h1).trans (Nat.mod_eq_of_lt hab.1),
      (show _ = b % n from h2).trans (Nat.mod_eq_of_lt hab.2)⟩
  · intro x _
    rfl

theorem coprime_prod_sq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {q : ℕ} (hq : q.Prime)
    (hqP : q ∉ P) : (q ^ 2).Coprime (∏ p ∈ P, p ^ 2) := by
  refine Nat.Coprime.prod_right fun p hp => ?_
  refine Nat.Coprime.pow 2 2 ?_
  exact (Nat.coprime_primes hq (hP p hp)).mpr (fun h => hqP (h ▸ hp))

/-- The mean over a period `∏_{p∈P} p²` of a product of local factors, each a function of the
residue modulo `p²`, is the product of the local means. -/
theorem sum_range_prod_sq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h : ℕ → ℕ → ℂ) :
    ∑ x ∈ Finset.range (∏ p ∈ P, p ^ 2), ∏ p ∈ P, h p (x % p ^ 2) =
      ∏ p ∈ P, ∑ s ∈ Finset.range (p ^ 2), h p s := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hqP ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    rw [Finset.prod_insert hqP, Finset.prod_insert hqP]
    have hpos : 0 < ∏ p ∈ P, p ^ 2 :=
      Finset.prod_pos fun p hp => pow_pos (hP' p hp).pos 2
    have hdvd : ∀ p ∈ P, p ^ 2 ∣ ∏ p ∈ P, p ^ 2 := fun p hp => Finset.dvd_prod_of_mem _ hp
    have e1 : ∀ x, ∏ p ∈ insert q P, h p (x % p ^ 2) =
        h q (x % q ^ 2) * (fun y => ∏ p ∈ P, h p (y % p ^ 2)) (x % ∏ p ∈ P, p ^ 2) := by
      intro x
      rw [Finset.prod_insert hqP]
      congr 1
      exact Finset.prod_congr rfl fun p hp => by rw [Nat.mod_mod_of_dvd _ (hdvd p hp)]
    simp only [e1]
    have hcrt := sum_range_mul_coprime (pow_pos hq.pos 2) hpos (coprime_prod_sq hP' hq hqP)
      (fun y => h q y) (fun y => ∏ p ∈ P, h p (y % p ^ 2))
    rw [hcrt, ih hP']

end

end GelfondSarnak.Morphic
