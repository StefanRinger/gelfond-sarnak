import GelfondSarnak.Morphic.ReturnTrace

/-!
# Integer sequences with a Pisot recurrence

Used for Lemma d:active-gaps (Paper, subsection d:returns). An integer sequence `h` annihilated
by the minimal polynomial `f_Λ` of a Pisot number `Λ` (that is, `∑_k f_k h(j+k) = 0` for all `j`)
with `h(m) = o(Λ^m)` vanishes identically: removing the root `Λ` leaves a recurrence whose roots
lie in the open unit disk, so `h(m) → 0`; an integer sequence tending to zero is eventually zero,
and the recurrence runs backwards because `f_Λ(0) ≠ 0`.

Recurrences are expressed with the left shift `S` on complex sequences and `aeval S`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Polynomial Filter Topology

/-- The left shift on complex sequences, `(S h)(m) = h(m+1)`. -/
def seqShiftOp : Module.End ℂ (ℕ → ℂ) where
  toFun h m := h (m + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem seqShiftOp_apply (h : ℕ → ℂ) (m : ℕ) : seqShiftOp h m = h (m + 1) := rfl

theorem seqShiftOp_pow_apply (k : ℕ) (h : ℕ → ℂ) (m : ℕ) :
    (seqShiftOp ^ k) h m = h (m + k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, seqShiftOp_apply, ih]
    ring_nf

theorem aeval_seqShiftOp_apply (p : ℂ[X]) (h : ℕ → ℂ) (m : ℕ) :
    aeval seqShiftOp p h m = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * h (m + k) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, seqShiftOp_pow_apply, smul_eq_mul]

theorem aeval_X_sub_C_seqShiftOp_apply (z : ℂ) (h : ℕ → ℂ) (m : ℕ) :
    aeval seqShiftOp (X - C z) h m = h (m + 1) - z * h m := by
  rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, seqShiftOp_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]

/-- A first-order recurrence `y(m+1) = z y(m) + e(m)` with `‖z‖ < 1` and `e → 0` has `y → 0`. -/
theorem tendsto_zero_of_first_order {z : ℂ} (hz : ‖z‖ < 1) {y e : ℕ → ℂ}
    (hy : ∀ m, y (m + 1) = z * y m + e m) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 2 with hη
  have hηpos : 0 < η := by positivity
  have h1z : 0 < 1 - ‖z‖ := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he (η * (1 - ‖z‖)) (by positivity)
  have hrec : ∀ n, ‖y (N + n)‖ - η ≤ ‖z‖ ^ n * max (‖y N‖ - η) 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he' : ‖e (N + n)‖ < η * (1 - ‖z‖) := by
        have := hN (N + n) (by omega)
        rwa [dist_zero_right] at this
      rw [show N + (n + 1) = (N + n) + 1 by ring, hy]
      calc ‖z * y (N + n) + e (N + n)‖ - η
          ≤ ‖z‖ * ‖y (N + n)‖ + η * (1 - ‖z‖) - η := by
            have := norm_add_le (z * y (N + n)) (e (N + n))
            rw [norm_mul] at this
            linarith
        _ = ‖z‖ * (‖y (N + n)‖ - η) := by ring
        _ ≤ ‖z‖ * (‖z‖ ^ n * max (‖y N‖ - η) 0) :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = ‖z‖ ^ (n + 1) * max (‖y N‖ - η) 0 := by ring
  have hpow : Tendsto (fun n => ‖z‖ ^ n * max (‖y N‖ - η) 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).mul_const
      (max (‖y N‖ - η) 0)
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hpow η hηpos
  refine ⟨N + n₁, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = N + n := ⟨m - N, by omega⟩
  have h2 := hn₁ n (by omega)
  rw [Real.dist_eq, sub_zero] at h2
  have h3 := hrec n
  rw [dist_zero_right]
  have := le_abs_self (‖z‖ ^ n * max (‖y N‖ - η) 0)
  linarith

theorem tendsto_zero_of_aeval_prod (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ < 1) :
    ∀ h e : ℕ → ℂ, aeval seqShiftOp (s.map fun z => X - C z).prod h = e →
      Tendsto e atTop (𝓝 0) → Tendsto h atTop (𝓝 0) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro h e hhe he
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, Module.End.one_apply] at hhe
    rw [hhe]
    exact he
  | cons z s ih =>
    intro h e hhe he
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply] at hhe
    set y := aeval seqShiftOp (s.map fun z => X - C z).prod h with hydef
    have hy : ∀ m, y (m + 1) = z * y m + e m := by
      intro m
      have := congrFun hhe m
      rw [aeval_X_sub_C_seqShiftOp_apply] at this
      linear_combination this
    exact ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw)) h y rfl
      (tendsto_zero_of_first_order (hs z (Multiset.mem_cons_self z s)) hy he)

/-- A sequence annihilated by a monic polynomial with all roots in the open unit disk tends to
zero (more generally, if the image under the recurrence tends to zero). -/
theorem tendsto_zero_of_aeval_eq {q : ℂ[X]} (hq : q.Monic)
    (hroots : ∀ z, q.IsRoot z → ‖z‖ < 1) {h e : ℕ → ℂ} (hhe : aeval seqShiftOp q h = e)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto h atTop (𝓝 0) := by
  have hsplit : q = (q.roots.map fun z => X - C z).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hq
  refine tendsto_zero_of_aeval_prod q.roots (fun z hz => hroots z ?_) h e ?_ he
  · exact (mem_roots hq.ne_zero).mp hz
  · rw [← hsplit]
    exact hhe

/-- An integer sequence annihilated by a monic polynomial `F` with a simple root `Λ > 0`, all
other roots in the open unit disk and `F(0) ≠ 0`, of growth `o(Λ^m)`, vanishes identically. -/
theorem eq_zero_of_recurrence {F : ℂ[X]} (hF : F.Monic) {Λ : ℝ} (hΛ : 0 < Λ)
    (hroot : F.IsRoot (Λ : ℂ)) (hsimple : ¬ (X - C (Λ : ℂ)) ^ 2 ∣ F)
    (hsmall : ∀ z, F.IsRoot z → z ≠ (Λ : ℂ) → ‖z‖ < 1) (h0 : F.coeff 0 ≠ 0)
    {H : ℕ → ℂ} (hint : ∀ m, ∃ n : ℤ, H m = n) (hrec : aeval seqShiftOp F H = 0)
    (hgrowth : Tendsto (fun m => ‖H m‖ / Λ ^ m) atTop (𝓝 0)) : H = 0 := by
  set Q := F /ₘ (X - C (Λ : ℂ)) with hQ
  have hFQ : (X - C (Λ : ℂ)) * Q = F := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hQm : Q.Monic := (monic_X_sub_C _).of_mul_monic_left (hFQ ▸ hF)
  have hQroots : ∀ z, Q.IsRoot z → ‖z‖ < 1 := by
    intro z hz
    have hFz : F.IsRoot z := by
      rw [← hFQ, IsRoot, eval_mul, hz.eq_zero, mul_zero]
    by_cases hzΛ : z = (Λ : ℂ)
    · exfalso
      apply hsimple
      rw [hzΛ] at hz
      obtain ⟨Q', hQ'⟩ := dvd_iff_isRoot.mpr hz
      exact ⟨Q', by rw [← hFQ, hQ', pow_two, mul_assoc]⟩
    · exact hsmall z hFz hzΛ
  set K := aeval seqShiftOp Q H with hK
  have hK1 : aeval seqShiftOp (X - C (Λ : ℂ)) K = 0 := by
    rw [hK, ← Module.End.mul_apply, ← map_mul, hFQ, hrec]
  have hKrec : ∀ m, K (m + 1) = (Λ : ℂ) * K m := by
    intro m
    have := congrFun hK1 m
    rw [aeval_X_sub_C_seqShiftOp_apply, Pi.zero_apply] at this
    linear_combination this
  have hKpow : ∀ m, K m = (Λ : ℂ) ^ m * K 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hKrec, ih, pow_succ]; ring
  have hKgrowth : Tendsto (fun m => ‖K m‖ / Λ ^ m) atTop (𝓝 0) := by
    have hterm : ∀ k, Tendsto (fun m => ‖Q.coeff k‖ * Λ ^ k * (‖H (m + k)‖ / Λ ^ (m + k)))
        atTop (𝓝 0) := by
      intro k
      have := (hgrowth.comp (tendsto_add_atTop_nat k)).const_mul (‖Q.coeff k‖ * Λ ^ k)
      simpa using this
    have hsum := tendsto_finsetSum (Finset.range (Q.natDegree + 1)) fun k _ => hterm k
    rw [Finset.sum_const_zero] at hsum
    refine squeeze_zero (fun m => by positivity) (fun m => ?_) hsum
    rw [hK, aeval_seqShiftOp_apply, div_le_iff₀ (pow_pos hΛ m), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    rw [norm_mul, pow_add]
    field_simp
  have hK0 : K 0 = 0 := by
    have hconst : (fun m => ‖K m‖ / Λ ^ m) = fun _ => ‖K 0‖ := by
      funext m
      rw [hKpow, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hΛ.le]
      field_simp
    rw [hconst] at hKgrowth
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hKgrowth)
  have hKzero : aeval seqShiftOp Q H = fun _ => 0 := by
    funext m
    rw [← hK, hKpow, hK0, mul_zero]
  have hHt : Tendsto H atTop (𝓝 0) := tendsto_zero_of_aeval_eq hQm hQroots hKzero tendsto_const_nhds
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hHt (1 / 2) (by norm_num)
  have hHN : ∀ m, N ≤ m → H m = 0 := by
    intro m hm
    obtain ⟨n, hn⟩ := hint m
    have h1 := hN m hm
    rw [dist_zero_right, hn, Complex.norm_intCast] at h1
    rw [abs_lt] at h1
    have h2 : n < 1 := by
      have : (n : ℝ) < 1 := by linarith [h1.2]
      exact_mod_cast this
    have h3 : -1 < n := by
      have : (-1 : ℝ) < n := by linarith [h1.1]
      exact_mod_cast this
    have : n = 0 := by omega
    rw [hn, this, Int.cast_zero]
  have hrec' : ∀ j, ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * H (j + k) = 0 := by
    intro j
    rw [← aeval_seqShiftOp_apply, hrec]
    rfl
  have hback : ∀ n j, N ≤ j + n → H j = 0 := by
    intro n
    induction n with
    | zero => intro j hj; exact hHN j (by omega)
    | succ n ih =>
      intro j hj
      have h := hrec' j
      rw [Finset.sum_range_succ'] at h
      have hrest : ∑ k ∈ Finset.range F.natDegree, F.coeff (k + 1) * H (j + (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [ih (j + (k + 1)) (by omega), mul_zero]
      rw [hrest, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h0
  funext m
  exact hback N m (by omega)

/-- Paper, subsection d:returns (used in d:active-gaps): an integer sequence annihilated by the
minimal polynomial of a Pisot number `Λ`, of growth `o(Λ^m)`, vanishes identically. -/
theorem eq_zero_of_pisot_recurrence {Λ : ℝ} (hP : IsPisot Λ) {H : ℕ → ℂ}
    (hint : ∀ m, ∃ n : ℤ, H m = n)
    (hrec : aeval seqShiftOp ((minpoly ℤ Λ).map (algebraMap ℤ ℂ)) H = 0)
    (hgrowth : Tendsto (fun m => ‖H m‖ / Λ ^ m) atTop (𝓝 0)) : H = 0 := by
  obtain ⟨hintΛ, hΛ1, hsmall⟩ := hP
  have hΛ : 0 < Λ := by linarith
  have hmon : (minpoly ℤ Λ).Monic := minpoly.monic hintΛ
  have hintQ : IsIntegral ℚ Λ := hintΛ.tower_top
  have hQ : minpoly ℚ Λ = (minpoly ℤ Λ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hintΛ
  have hmapC : (minpoly ℤ Λ).map (algebraMap ℤ ℂ) = (minpoly ℚ Λ).map (algebraMap ℚ ℂ) := by
    rw [hQ, Polynomial.map_map]
    congr 1
  have haeval : ∀ z : ℂ, ((minpoly ℤ Λ).map (algebraMap ℤ ℂ)).IsRoot z ↔
      aeval z (minpoly ℤ Λ) = 0 := by
    intro z
    rw [IsRoot, eval_map_algebraMap]
  refine eq_zero_of_recurrence (hmon.map _) hΛ ?_ ?_ ?_ ?_ hint hrec hgrowth
  · rw [haeval]
    have h := aeval_algebraMap_apply ℂ Λ (minpoly ℤ Λ)
    rw [minpoly.aeval, map_zero] at h
    simpa using h
  · intro hdvd
    have hsep : (minpoly ℚ Λ).Separable := (minpoly.irreducible hintQ).separable
    have hsqf := (hsep.map (f := algebraMap ℚ ℂ)).squarefree
    obtain ⟨g, hg⟩ := hdvd
    refine not_isUnit_X_sub_C (Λ : ℂ) (hsqf (X - C (Λ : ℂ)) ⟨g, ?_⟩)
    rw [← hmapC, hg, pow_two]
  · intro z hz hne
    exact hsmall z ((haeval z).mp hz) hne
  · rw [coeff_map]
    intro h0
    apply minpoly.coeff_zero_ne_zero hintQ hΛ.ne'
    rw [hQ, coeff_map]
    rw [algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h0
    rw [h0, map_zero]

end

end GelfondSarnak.Morphic
