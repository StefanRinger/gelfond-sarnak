import GelfondSarnak.LocalLaws.BlockTransferDefs
import GelfondSarnak.LocalLaws.BlockCentral

/-!
# Theorem `cllt:blockresult`: (i) first estimate from the box bounds, and (ii)

Paper, Appendix `pisot-laws.tex`, end of Section `cllt:block-transfer`: "On each dyadic
interval the result is `≪ X log⁶(2X) exp(−c_0‖θ‖² log X)` [...]. The geometric mean of this
bound and the trivial `O(X)` yields the first estimate in Theorem `cllt:blockresult`(i), even with
`log³`. Part (ii) follows by finite Fourier inversion, using `‖a/q‖ ≥ 1/q` for the nonzero modes
and absorbing the fixed logarithm by reducing the exponent."

* `br_charBound_of_box`: the box bounds give the character bound `CCharScoreBound`
  for `z = blockScore`, `S = {0}`, `D_z = 1` (by `PisotNumeration.cneg_bound_of_box`, the dyadic
  intervals, progressions and the weight transfer `a:weight-transfer`);
* `br_expSum_bound`: the sample sums `‖∑_n e(θ f(P(n)))‖ ≤ C X log⁶(2X) X^{−c‖θ‖²}`;
* `blockTransfer_of_box : BlockBoxStatement → BlockTransferStatement` (geometric mean);
* `blockResultII_of_Ia`: part (ii) from the first estimate of (i), by finite Fourier inversion
  (adapted from `bergmanResidue_holds`, `LocalLaws/BergmanMainC.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-! ### The character bound and the sample sums -/

/-- Paper: Section `cllt:block-transfer`, last paragraph: the character bound of the block
score from the box bounds. -/
theorem br_charBound_of_box (hbox : BlockBoxStatement) (D : BlockData)
    (hspan : BlockSpan D.m D.F) : CCharScoreBound (blockScore D.m D.F) 1 D.P {0} 0 := by
  obtain ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, hbb⟩ := hbox D hspan
  exact cneg_bound_of_box (k := 0) hb0 hb1 hκ0 hκ1 hbb

/-- The sample sum as a weighted sum over the full cut. -/
theorem br_sample_sum (ps : Bool) (X : ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ (fullProgressionCut ⌊X⌋₊).indices ⌊X⌋₊,
        ((mainSamplingWeight ps).value n : ℂ) * f n = ∑ n ∈ blockSample ps X, f n := by
  rw [fullProgressionCut_indices]; exact blk_weight_sum ps X f

/-- `‖∑_n e(θ f(P(n)))‖ ≤ C X log⁶(2X) X^{−c‖θ‖²}` on both samples. -/
theorem br_expSum_bound (hbox : BlockBoxStatement) (D : BlockData)
    (hspan : BlockSpan D.m D.F) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → ∀ (ps : Bool) (θ : ℝ),
      ‖blockExpSum D ps X θ‖ ≤ C * X * Real.log (2 * X) ^ 6 * X ^ (-(c * distZ θ ^ 2)) := by
  obtain ⟨c₂, hc₂, C, hC, hb⟩ := br_charBound_of_box hbox D hspan
  refine ⟨c₂, C, hc₂, hC, fun X hX ps θ => ?_⟩
  have hN : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le (by linarith)
  have h := hb X hX (mainSamplingWeight ps) (fullProgressionCut ⌊X⌋₊) le_rfl hN
    (fun _ => 0) (fun _ => θ) 0 (by simp) 0 (Finset.mem_singleton_self 0)
  simp only [Polynomial.eval_zero, Finset.sum_singleton, add_zero, zero_add, Nat.cast_one,
    one_mul, Nat.cast_zero] at h
  rw [br_sample_sum ps X (fun n => eR (θ * (blockScore D.m D.F (intEval D.P n) : ℝ)))] at h
  exact h

/-- The trivial bound `‖∑_n e(θ f(P(n)))‖ ≤ X`. -/
theorem br_expSum_triv (D : BlockData) (ps : Bool) {X : ℝ} (hX : 0 ≤ X) (θ : ℝ) :
    ‖blockExpSum D ps X θ‖ ≤ X := by
  unfold blockExpSum
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ n ∈ blockSample ps X, ‖eR (θ * (D.score n : ℝ))‖ ≤ 1 :=
    fun n _ => (cchar_norm_eR _).le
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  have hsub : blockSample ps X ⊆ Icc 1 ⌊X⌋₊ := by
    unfold blockSample; split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have h2 : ((blockSample ps X).card : ℝ) ≤ ((Icc 1 ⌊X⌋₊).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
  exact h2.trans (Nat.floor_le hX)

/-- Paper: Section `cllt:block-transfer`, "The geometric mean of this bound and the trivial
`O(X)` yields the first estimate in Theorem `cllt:blockresult`(i), even with `log³`." -/
theorem blockTransfer_of_box (hbox : BlockBoxStatement) : BlockTransferStatement := by
  intro D hspan
  obtain ⟨c, C, hc, hC, hb⟩ := br_expSum_bound hbox D hspan
  refine ⟨c / 2, by positivity, Real.sqrt C, fun ps X hX θ => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log (2 * X) := cneg_log_ge_one hX
  set Θ := distZ θ ^ 2 with hΘ
  set S := ‖blockExpSum D ps X θ‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  have h1 : S ≤ X := br_expSum_triv D ps hX0.le θ
  have h2 : S ≤ C * X * Real.log (2 * X) ^ 6 * X ^ (-(c * Θ)) := hb X hX ps θ
  set E := Real.exp (-(c / 2 * Θ * Real.log X)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hXE : X ^ (-(c * Θ)) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul, Real.rpow_def_of_pos hX0]
    congr 1; push_cast; ring
  set K := Real.sqrt C * X * Real.log (2 * X) ^ 3 * E with hK
  have hK0 : 0 ≤ K := by
    have := Real.sqrt_nonneg C
    have : 0 ≤ Real.log (2 * X) ^ 3 := by positivity
    positivity
  have hK2 : K ^ 2 = X * (C * X * Real.log (2 * X) ^ 6 * X ^ (-(c * Θ))) := by
    rw [hK, hXE, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC, ← pow_mul]
    ring
  have hSK : S ≤ K := by
    have hsq : S ^ 2 ≤ K ^ 2 := by
      rw [hK2, sq]
      exact mul_le_mul h1 h2 hS0 hX0.le
    exact (pow_le_pow_iff_left₀ hS0 hK0 two_ne_zero).1 hsq
  refine hSK.trans ?_
  have h34 : Real.log (2 * X) ^ 3 ≤ Real.log (2 * X) ^ 4 := pow_le_pow_right₀ hlog1 (by norm_num)
  have e : Real.exp (-(c / 2 * Θ * Real.log X)) = E := rfl
  rw [hK]
  have : 0 ≤ Real.sqrt C * X := by have := Real.sqrt_nonneg C; positivity
  calc Real.sqrt C * X * Real.log (2 * X) ^ 3 * E
      ≤ Real.sqrt C * X * Real.log (2 * X) ^ 4 * E := by gcongr
    _ = Real.sqrt C * X * Real.log (2 * X) ^ 4 * Real.exp (-(c / 2 * distZ θ ^ 2 * Real.log X)) := by
        rw [hE]

/-! ### Part (ii): residue classes -/

open Classical in
/-- The count of an event as a sample count. -/
theorem br_plawCount_eq (ps : Bool) (X : ℝ) (E : ℕ → Prop) :
    plawCount ps X E = (((blockSample ps X).filter E).card : ℝ) := by
  have h := blk_weight_sum ps X (fun n => ((if E n then (1 : ℝ) else 0 : ℝ) : ℂ))
  apply Complex.ofReal_injective
  unfold plawCount
  rw [card_filter]
  push_cast
  rw [← h]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

/-- Finite Fourier expansion of a residue condition (copy of `bg_residue_indicator`,
`LocalLaws/BergmanMainC.lean`, itself a copy of `mixed_residue_indicator`). -/
theorem br_residue_indicator (d : ℕ) (hd : 1 ≤ d) (m b : ℤ) :
    (if m ≡ b [ZMOD (d : ℤ)] then (1 : ℂ) else 0) =
      ((d : ℂ))⁻¹ * ∑ k ∈ Finset.range d, eR ((k : ℝ) * (((m - b : ℤ) : ℝ) / d)) := by
  have hnat : ∀ (k : ℕ) (x : ℝ), eR ((k : ℝ) * x) = eR x ^ k := by
    intro k x
    rw [eR_eq_e, eR_eq_e, GelfondSarnak.e_nat_mul]
  have hone : ∀ x : ℝ, eR x = 1 ↔ ∃ z : ℤ, x = (z : ℝ) := by
    intro x
    rw [eR_eq_e, GelfondSarnak.e_eq_one_iff]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp_rw [hnat]
  set ζ := eR (((m - b : ℤ) : ℝ) / d) with hζ
  split_ifs with hmod
  · obtain ⟨c, hc⟩ : (d : ℤ) ∣ m - b := (Int.ModEq.dvd hmod.symm)
    have h1 : ζ = 1 := by
      rw [hζ, hone]
      refine ⟨c, ?_⟩
      rw [hc]; push_cast; field_simp
    simp [h1, hdC]
  · have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, hone] at h1
      obtain ⟨z, hz⟩ := h1
      apply hmod
      have : ((m - b : ℤ) : ℝ) = (d : ℝ) * z := by
        field_simp at hz; linarith
      have hz' : m - b = (d : ℤ) * z := by exact_mod_cast this
      exact (Int.modEq_iff_dvd.mpr ⟨z, by linarith⟩).symm
    have hpow : ζ ^ d = 1 := by
      rw [hζ, ← hnat, hone]
      exact ⟨m - b, by field_simp⟩
    rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

/-- `‖k/q‖ ≥ 1/q` for `1 ≤ k < q` (copy of `bg_distZ_ge`). -/
theorem br_distZ_ge {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) :
    1 / (m : ℝ) ≤ distZ ((k : ℝ) / m) := by
  unfold distZ
  set r := round ((k : ℝ) / m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (k : ℝ) / m - r = (((k : ℤ) - r * m : ℤ) : ℝ) / m := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hm0]
  have hne : (k : ℤ) - r * m ≠ 0 := by
    intro h
    have hk : (k : ℤ) = r * m := by linarith
    rcases lt_trichotomy r 0 with hr | hr | hr
    · have : r * (m : ℤ) < 0 := mul_neg_of_neg_of_pos hr (by exact_mod_cast hm)
      omega
    · rw [hr, zero_mul] at hk; omega
    · have : (m : ℤ) ≤ r * m := by
        have : (1 : ℤ) ≤ r := hr
        nlinarith
      omega
  have h1 : (1 : ℝ) ≤ |(((k : ℤ) - r * m : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  gcongr

/-- `count = q⁻¹ ∑_{k<q} e(−ka/q) S(k/q)` (adapted from `bg_residue_fourier`). -/
theorem br_residue_fourier (D : BlockData) (ps : Bool) (X : ℝ) (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ((((blockSample ps X).filter fun n => D.score n ≡ a [ZMOD (q : ℤ)]).card : ℝ) : ℂ) =
      ((q : ℂ))⁻¹ * ∑ k ∈ Finset.range q,
        eR (-((k : ℝ) * a / q)) * blockExpSum D ps X ((k : ℝ) / q) := by
  classical
  unfold blockExpSum
  rw [Finset.card_filter, Complex.ofReal_natCast, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [br_residue_indicator q hq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← bc_eR_add]
  congr 1
  push_cast
  ring

/-- Paper: Section `cllt:block-transfer`, last sentence: "Part (ii) follows by finite Fourier
inversion, using `‖a/q‖ ≥ 1/q` for the nonzero modes and absorbing the fixed logarithm by
reducing the exponent" (adapted from `bergmanResidue_holds`). -/
theorem blockResultII_of_Ia (D : BlockData) (hIa : BlockResultIa D) : BlockResultII D := by
  intro q hq
  obtain ⟨c, hc, C₀, hb₀⟩ := hIa
  set C := |C₀| with hCdef
  have hC : 0 ≤ C := abs_nonneg _
  have hb : ∀ (ps : Bool) (X : ℝ), 2 ≤ X → ∀ θ : ℝ, ‖blockExpSum D ps X θ‖ ≤
      C * X * Real.log (2 * X) ^ 4 * X ^ (-(c * distZ θ ^ 2)) := by
    intro ps X hX θ
    have hX0 : 0 < X := by linarith
    refine (hb₀ ps X hX θ).trans ?_
    rw [Real.rpow_def_of_pos hX0]
    have h0 : 0 ≤ X * Real.log (2 * X) ^ 4 * Real.exp (Real.log X * -(c * distZ θ ^ 2)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); positivity
    have e : Real.exp (-(c * distZ θ ^ 2 * Real.log X)) =
        Real.exp (Real.log X * -(c * distZ θ ^ 2)) := by congr 1; ring
    rw [e]
    calc C₀ * X * Real.log (2 * X) ^ 4 * Real.exp (Real.log X * -(c * distZ θ ^ 2))
        = C₀ * (X * Real.log (2 * X) ^ 4 * Real.exp (Real.log X * -(c * distZ θ ^ 2))) := by
          ring
      _ ≤ C * (X * Real.log (2 * X) ^ 4 * Real.exp (Real.log X * -(c * distZ θ ^ 2))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ = _ := by ring
  have hm0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set ε : ℝ := c / (8 * (q : ℝ) ^ 2) with hε_def
  have hε : 0 < ε := by positivity
  refine ⟨c / (2 * (q : ℝ) ^ 2), by positivity, C * 2 ^ (4 * ε) / ε ^ 4,
    fun ps X hX a => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  rw [br_plawCount_eq, ← bcB_card_eq]
  -- the uniform bound at the frequencies `k/q`, `1 ≤ k < q`
  set B : ℝ := C * X * Real.log (2 * X) ^ 4 * X ^ (-(c / (q : ℝ) ^ 2)) with hB
  have hk : ∀ k : ℕ, 1 ≤ k → k < q → ‖blockExpSum D ps X ((k : ℝ) / q)‖ ≤ B := by
    intro k hk1 hkm
    refine (hb ps X hX _).trans ?_
    have hd := br_distZ_ge (by omega) hk1 hkm
    have hd2 : 1 / (q : ℝ) ^ 2 ≤ distZ ((k : ℝ) / q) ^ 2 := by
      have h0 : 0 ≤ 1 / (q : ℝ) := by positivity
      have := pow_le_pow_left₀ h0 hd 2
      rwa [div_pow, one_pow] at this
    have hexp : X ^ (-(c * distZ ((k : ℝ) / q) ^ 2)) ≤ X ^ (-(c / (q : ℝ) ^ 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : c / (q : ℝ) ^ 2 = c * (1 / (q : ℝ) ^ 2) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hd2 hc.le
      linarith
    have hL0 : 0 ≤ Real.log (2 * X) ^ 4 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); positivity
    rw [hB]
    gcongr
  -- the Fourier identity
  obtain ⟨m', rfl⟩ : ∃ m', q = m' + 1 := ⟨q - 1, by omega⟩
  have hF := br_residue_fourier D ps X (m' + 1) (by omega) a
  rw [Finset.sum_range_succ'] at hF
  have h0 : eR (-(((0 : ℕ) : ℝ) * a / ((m' + 1 : ℕ) : ℝ))) *
      blockExpSum D ps X (((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) =
        (((blockSample ps X).card : ℝ) : ℂ) := by
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero]
    unfold blockExpSum
    simp only [zero_mul, Finset.sum_const, nsmul_eq_mul]
    rw [show eR 0 = 1 by simp [eR]]
    push_cast; ring
  rw [h0] at hF
  set R := (((blockSample ps X).filter fun n => D.score n ≡ a [ZMOD ((m' + 1 : ℕ) : ℤ)]).card : ℝ)
    with hR
  have hdiff : (R : ℂ) - ((((blockSample ps X).card : ℝ) / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      (((m' + 1 : ℕ) : ℂ))⁻¹ * ∑ k ∈ Finset.range m', eR (-(((k + 1 : ℕ) : ℝ) * a /
        ((m' + 1 : ℕ) : ℝ))) * blockExpSum D ps X (((k + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) := by
    rw [hF]
    push_cast
    ring
  have hnorm : ‖(R : ℂ) - ((((blockSample ps X).card : ℝ) / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ B := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ k ∈ Finset.range m', eR (-(((k + 1 : ℕ) : ℝ) * a /
        ((m' + 1 : ℕ) : ℝ))) * blockExpSum D ps X (((k + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖ ≤
        m' * B := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k ∈ Finset.range m', ‖eR (-(((k + 1 : ℕ) : ℝ) * a /
          ((m' + 1 : ℕ) : ℝ))) * blockExpSum D ps X (((k + 1 : ℕ) : ℝ) /
            ((m' + 1 : ℕ) : ℝ))‖ ≤ B := by
        intro k hkm
        rw [norm_mul, cchar_norm_eR, one_mul]
        exact hk (k + 1) (by omega) (by rw [Finset.mem_range] at hkm; omega)
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      simp
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hk 1 le_rfl (by omega))
    calc (((m' + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ Finset.range m', eR (-(((k + 1 : ℕ) : ℝ) * a /
          ((m' + 1 : ℕ) : ℝ))) * blockExpSum D ps X (((k + 1 : ℕ) : ℝ) /
            ((m' + 1 : ℕ) : ℝ))‖
        ≤ (((m' + 1 : ℕ) : ℝ))⁻¹ * (m' * B) := by gcongr
      _ ≤ B := by
        rw [← mul_assoc]
        have : (((m' + 1 : ℕ) : ℝ))⁻¹ * m' ≤ 1 := by
          rw [inv_mul_le_iff₀ hm0]; push_cast; linarith
        nlinarith
  -- `log⁴(2X) ≤ 2^{4ε} X^{4ε}/ε⁴`
  have hlog : Real.log (2 * X) ^ 4 ≤ 2 ^ (4 * ε) * X ^ (4 * ε) / ε ^ 4 := by
    have h1 := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * X by linarith) hε
    have h0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have h2 := pow_le_pow_left₀ h0 h1 4
    refine h2.trans (le_of_eq ?_)
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      Real.mul_rpow (by norm_num) hX0.le]
    push_cast
    ring_nf
  have hfinal : B ≤ C * 2 ^ (4 * ε) / ε ^ 4 * X ^ (1 - c / (2 * ((m' + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [hB]
    have hXe : X * X ^ (4 * ε) * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2)) =
        X ^ (1 - c / (2 * ((m' + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [← Real.rpow_one_add' hX0.le (by positivity), ← Real.rpow_add hX0]
      congr 1
      rw [hε_def]
      field_simp
      ring
    have hpos : 0 ≤ C * X * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2)) := by positivity
    calc C * X * Real.log (2 * X) ^ 4 * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2))
        = (C * X * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2))) * Real.log (2 * X) ^ 4 := by ring
      _ ≤ (C * X * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2))) *
            (2 ^ (4 * ε) * X ^ (4 * ε) / ε ^ 4) := by gcongr
      _ = C * 2 ^ (4 * ε) / ε ^ 4 *
            (X * X ^ (4 * ε) * X ^ (-(c / ((m' + 1 : ℕ) : ℝ) ^ 2))) := by ring
      _ = _ := by rw [hXe]
  have habs : |R - ((blockSample ps X).card : ℝ) / ((m' + 1 : ℕ) : ℝ)| =
      ‖(R : ℂ) - ((((blockSample ps X).card : ℝ) / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hfin := hnorm.trans hfinal
  rw [← habs, hR] at hfin
  convert hfin using 5
  exact Finset.filter_congr_decidable _ _ _

end GelfondSarnak.LocalLaws
