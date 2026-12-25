import GelfondSarnak.LocalLaws.BlockCentralC

set_option autoImplicit false

/-!
# Paper, Lemma `cllt:blockcentral`, part D: asymptotic bookkeeping

`L → ∞`, `log X = L log φ / s`, and the bad inputs (`P(n) < F_h`, `h ≤ L - w + m`) carry
sample mass at most `1/L` for all large `X` (`bc_bad_small`): "their mass is
`O(Lφ^{-w/(2s)})`".
-/

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration Filter
open scoped goldenRatio
open Classical

/-! ### Asymptotic bookkeeping -/

lemma bc_L_tendsto {s : ℕ} (hs : 1 ≤ s) : Tendsto (fun X => plawL φ s X) atTop atTop := by
  unfold plawL
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  exact (Real.tendsto_logb_atTop Real.one_lt_goldenRatio).const_mul_atTop hsp

lemma bc_logX_eq {s : ℕ} (hs : 1 ≤ s) (X : ℝ) :
    Real.log X = plawL φ s X * Real.log φ / s := by
  unfold plawL Real.logb
  have hsp : (s : ℝ) ≠ 0 := by have : (0 : ℝ) < s := by exact_mod_cast hs
                               exact this.ne'
  have hl := blk_logphi_pos.ne'
  field_simp

/-- `K exp(2ℓ - aℓ⁵) ≤ 1/2` for all large `ℓ`. -/
lemma bc_exp_small {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    ∀ᶠ ℓ : ℝ in atTop, K * Real.exp (2 * ℓ - a * ℓ ^ 5) ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop (max 1 ((3 + |Real.log (2 * K)|) / a))] with ℓ hℓ
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ2 : (3 + |Real.log (2 * K)|) / a ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have h1 : 3 + |Real.log (2 * K)| ≤ a * ℓ := by
    have := (div_le_iff₀ ha).1 hℓ2; linarith
  have h5 : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have h2 : a * ℓ * ℓ ≤ a * ℓ ^ 5 := by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left h5 ha.le
  have h3 : (3 + |Real.log (2 * K)|) * ℓ ≤ a * ℓ * ℓ := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : 2 * ℓ - a * ℓ ^ 5 ≤ -Real.log (2 * K) := by
    have h6 := le_abs_self (Real.log (2 * K))
    have h7 : |Real.log (2 * K)| ≤ |Real.log (2 * K)| * ℓ :=
      le_mul_of_one_le_right (abs_nonneg _) hℓ1
    linarith
  calc K * Real.exp (2 * ℓ - a * ℓ ^ 5) ≤ K * Real.exp (-Real.log (2 * K)) := by gcongr
    _ = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- Paper, proof of `cllt:blockcentral`: the inputs with `P(n) < F_h`, `h ≤ L - w + m`, carry
sample mass `o(1/L)`: "their mass is `O(Lφ^{-w/(2s)})`". -/
theorem bc_bad_small {P : Polynomial ℚ} (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) :
    ∃ X₂ : ℝ, ∀ X : ℝ, X₂ ≤ X → ∀ (ps : Bool) (h : ℕ),
      (h : ℝ) ≤ plawL φ P.natDegree X - blockW (plawL φ P.natDegree X) + m →
      plawL φ P.natDegree X * (((blockSample ps X).filter
        (fun n => intEval P n < Nat.fib h)).card / ((blockSample ps X).card : ℝ)) ≤ 1 := by
  set s := P.natDegree with hsdef
  have hs : 1 ≤ s := hdeg
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨cP, hcP, N₁, hN₁⟩ := bc_poly_lower hP hlead
  have hl3 := blk_logphi_ge
  have hl1 := blk_logphi_le
  have hlp := blk_logphi_pos
  set K₄ : ℝ := Real.exp ((m * Real.log φ - Real.log cP) / s) with hK₄
  set K : ℝ := 6 * Real.log φ / (s * Real.log 2) * K₄ with hK
  have hKpos : 0 < K := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  have hev : ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ 2 ≤ Real.log (plawL φ s X) ∧
      K * Real.exp (2 * Real.log (plawL φ s X) - 1 / (3 * s) * Real.log (plawL φ s X) ^ 5)
        ≤ 1 / 2 ∧
      ∀ ps : Bool, ((N₁ : ℝ) + 1) / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) ≤
        Real.exp (-(Real.log (plawL φ s X) ^ 3)) := by
    filter_upwards [eventually_ge_atTop 2, (blk_ell_tendsto hs).eventually (eventually_ge_atTop 2),
      (blk_ell_tendsto hs).eventually (bc_exp_small hKpos (show 0 < 1 / (3 * (s : ℝ)) by positivity)),
      blk_baseline_small hs ((N₁ : ℝ) + 1) true, blk_baseline_small hs ((N₁ : ℝ) + 1) false]
      with X h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, fun ps => by cases ps <;> assumption⟩
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.1 hev
  refine ⟨X₂, fun X hX ps h hh => ?_⟩
  obtain ⟨hX2, hℓ2, hexp, hbase⟩ := hX₂ X hX
  set L := plawL φ s X with hL
  set ℓ := Real.log L with hℓ
  set w := blockW L with hw
  have hX0 : 0 < X := by linarith
  have hLpos : 0 < L := by
    rw [hL]; unfold plawL
    exact mul_pos hsp (Real.logb_pos Real.one_lt_goldenRatio (by linarith))
  have hLe : L = Real.exp ℓ := (Real.exp_log hLpos).symm
  have hwℓ : ℓ ^ 5 ≤ (w : ℝ) := Nat.le_ceil _
  set S := blockSample ps X with hS
  set Bad := S.filter (fun n => intEval P n < Nat.fib h) with hBad
  have hcard : (Real.log 2 / 6) * X / Real.log X ≤ (S.card : ℝ) := by
    rw [hS, bcB_card_eq]; exact PisotResidues.rc_baseline_lower ps hX2
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hcardpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity) hcard
  -- the threshold
  set ε : ℝ := φ ^ ((m : ℝ) - w) / cP with hε
  have hεpos : 0 < ε := by positivity
  set δ : ℝ := ε ^ ((s : ℝ)⁻¹) with hδ
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hεpos _
  have hsub : Bad ⊆ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => n < N₁) ∪
      (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℝ) < X * δ) := by
    intro n hn
    rw [hBad, mem_filter] at hn
    obtain ⟨hnS, hnb⟩ := hn
    have hnI : n ∈ Icc 1 ⌊X⌋₊ := by
      rw [hS] at hnS; unfold blockSample at hnS
      split_ifs at hnS
      · exact (mem_filter.1 hnS).1
      · exact hnS
    rcases lt_or_ge n N₁ with hlt | hge
    · exact mem_union_left _ (mem_filter.2 ⟨hnI, hlt⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨hnI, ?_⟩)
      have h1 := hN₁ n hge
      have h2 : (intEval P n : ℝ) < Nat.fib h := by exact_mod_cast hnb
      have h3 : (Nat.fib h : ℝ) ≤ φ ^ (h : ℝ) := by
        rw [Real.rpow_natCast]; exact fib_le_phi_pow h
      have h4 : φ ^ (h : ℝ) ≤ φ ^ (L - w + m) :=
        Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le hh
      have h5 : φ ^ (L - w + m) = X ^ s * φ ^ ((m : ℝ) - w) := by
        rw [← blk_phi_L hX0, ← Real.rpow_add Real.goldenRatio_pos]; congr 1; ring
      have h6 : cP * (n : ℝ) ^ s < X ^ s * φ ^ ((m : ℝ) - w) := by linarith
      have h7 : ((n : ℝ) / X) ^ s < ε := by
        rw [div_pow, hε, div_lt_div_iff₀ (by positivity) hcP]
        have : 0 < X ^ s := by positivity
        nlinarith
      have h8 : (n : ℝ) / X < δ := by
        rw [hδ, Real.lt_rpow_inv_iff_of_pos (by positivity) hεpos.le hsp, Real.rpow_natCast]
        exact h7
      rwa [div_lt_iff₀ hX0, mul_comm] at h8
  have hcount : (Bad.card : ℝ) ≤ N₁ + (X * δ + 1) := by
    have c1 : ((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => n < N₁)).card ≤ N₁ := by
      calc _ ≤ (range N₁).card := card_le_card fun n hn => by
              simp only [mem_filter] at hn; simpa using hn.2
        _ = N₁ := card_range _
    have c2 : (((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℝ) < X * δ)).card : ℝ) ≤ X * δ + 1 := by
      have : ((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℝ) < X * δ)).card ≤ ⌈X * δ⌉₊ := by
        calc _ ≤ (range ⌈X * δ⌉₊).card := card_le_card fun n hn => by
                simp only [mem_filter] at hn
                simp only [mem_range]
                exact Nat.lt_ceil.2 hn.2
          _ = ⌈X * δ⌉₊ := card_range _
      have h' := Nat.ceil_lt_add_one (show 0 ≤ X * δ by positivity)
      calc _ ≤ (⌈X * δ⌉₊ : ℝ) := by exact_mod_cast this
        _ ≤ X * δ + 1 := h'.le
    have := card_union_le ((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => n < N₁))
      ((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℝ) < X * δ))
    have h1 : (Bad.card : ℝ) ≤ (((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => n < N₁)).card : ℝ) +
        ((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℝ) < X * δ)).card := by
      exact_mod_cast (card_le_card hsub).trans this
    have h2 : (((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => n < N₁)).card : ℝ) ≤ N₁ := by
      exact_mod_cast c1
    linarith
  -- the two pieces
  have hp1 : L * (((N₁ : ℝ) + 1) / S.card) ≤ 1 / 2 := by
    have hb := hbase ps
    rw [← bcB_card_eq, ← hS] at hb
    calc L * (((N₁ : ℝ) + 1) / S.card) ≤ Real.exp ℓ * Real.exp (-(ℓ ^ 3)) := by
          rw [← hLe]; exact mul_le_mul_of_nonneg_left hb hLpos.le
      _ = Real.exp (ℓ - ℓ ^ 3) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-Real.log 2) := by
          apply Real.exp_le_exp.2
          have hlog2 : Real.log 2 < 1 := by
            have := Real.log_two_lt_d9; linarith
          have h2' : 4 ≤ ℓ ^ 2 := by nlinarith
          have e3 : ℓ ^ 3 = ℓ * ℓ ^ 2 := by ring
          have : 4 * ℓ ≤ ℓ ^ 3 := by rw [e3]; nlinarith
          linarith
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hδe : δ = K₄ * Real.exp (-(w * Real.log φ / s)) := by
    rw [hδ, Real.rpow_def_of_pos hεpos, hε, Real.log_div (by positivity) hcP.ne',
      Real.log_rpow Real.goldenRatio_pos, hK₄, ← Real.exp_add]
    congr 1; field_simp; ring
  have hp2 : L * (X * δ / S.card) ≤ 1 / 2 := by
    have h1 : X * δ / S.card ≤ X * δ / ((Real.log 2 / 6) * X / Real.log X) := by
      apply div_le_div_of_nonneg_left (by positivity) (by
        have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity) hcard
    have h2 : X * δ / ((Real.log 2 / 6) * X / Real.log X) = 6 * δ * Real.log X / Real.log 2 := by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      field_simp
    have h3 : L * (6 * δ * Real.log X / Real.log 2) =
        K * (Real.exp ℓ * Real.exp ℓ * Real.exp (-(w * Real.log φ / s))) := by
      rw [bc_logX_eq hs X, hδe, hK, ← hL, ← hLe]
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      field_simp
    have h4 : Real.exp ℓ * Real.exp ℓ * Real.exp (-(w * Real.log φ / s)) ≤
        Real.exp (2 * ℓ - 1 / (3 * s) * ℓ ^ 5) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : ℓ ^ 5 / (3 * s) ≤ w * Real.log φ / s := by
        rw [div_le_div_iff₀ (by positivity) hsp]
        have h0 : 0 ≤ ℓ ^ 5 := by positivity
        have h1 : ℓ ^ 5 ≤ w * (3 * Real.log φ) := by nlinarith
        have h2 : ℓ ^ 5 * s ≤ w * (3 * Real.log φ) * s := mul_le_mul_of_nonneg_right h1 hsp.le
        linarith
      have e : 1 / (3 * (s : ℝ)) * ℓ ^ 5 = ℓ ^ 5 / (3 * s) := by ring
      linarith
    calc L * (X * δ / S.card) ≤ L * (6 * δ * Real.log X / Real.log 2) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hLpos.le
      _ = K * (Real.exp ℓ * Real.exp ℓ * Real.exp (-(w * Real.log φ / s))) := h3
      _ ≤ K * Real.exp (2 * ℓ - 1 / (3 * s) * ℓ ^ 5) := mul_le_mul_of_nonneg_left h4 hKpos.le
      _ ≤ 1 / 2 := hexp
  calc L * ((Bad.card : ℝ) / S.card) ≤ L * ((N₁ + (X * δ + 1)) / S.card) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcount hcardpos.le) hLpos.le
    _ = L * (((N₁ : ℝ) + 1) / S.card) + L * (X * δ / S.card) := by ring
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hp1 hp2
    _ = 1 := by norm_num

end GelfondSarnak.LocalLaws
