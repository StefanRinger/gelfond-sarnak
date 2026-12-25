import GelfondSarnak.PisotNumeration.COstCDirLowC

/-!
# c:ostrowski-directions: the uniform `t ∈ [T]`

Paper, Appendix `pisot.tex`, Lemma `c:ostrowski-directions`: "Uniform `t ∈ [T]` gives
discrepancy `O(Q^{-300})` for `t v_i`, and mass `O(Δ²)` on every translated square of side
between `Δ` and `10Δ` for `t L_{h_r} v_i`, `2 ≤ r ≤ H`."

* `costc_T_disc`: the discrepancy `≤ 22 Q^{-300}` (Fejér, cutoff `Q^{600}`);
* `costc_T_high`: `r ≥ 100`, squares have mass `≤ 101 Δ²` (Fejér in two dimensions, cutoff
  `Q^{30}`, the third test with `l = 0`);
* `costc_low_T`, `costc_T_low`: `2 ≤ r ≤ 99`, squares have mass `≤ 212 Δ²`: the inverse image
  of a square of side `u` under `L_h` is covered by `≤ 2u q_h + 1` arcs of length `u/q_h`
  ("the square formula … gives mass `u² + O(u Q^{-2})` for side `u ≍ Δ`").
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

variable {A : ℕ} {a : ℕ → ℕ} {Q σ : ℝ} {H : ℕ} {ι : Type} {v : ι → ℝ} {g : ι}

theorem costcT_ge {Q : ℝ} : Q ^ (10000 : ℝ) ≤ (costcT Q : ℝ) := Nat.le_ceil _

theorem costcT_pos {Q : ℝ} (hQ : 1 ≤ Q) : 0 < costcT Q := by
  have h1 : (0 : ℝ) < Q ^ (10000 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  exact_mod_cast lt_of_lt_of_le h1 (costcT_ge (Q := Q))

/-- Paper: c:ostrowski-directions, the discrepancy of `t v_i`. -/
theorem costc_T_disc (hQ : 1 ≤ Q) (ht : DirTests a Q H v g) (i : ι) (b ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) :
    |((((Finset.Icc 1 (costcT Q)).filter
        (fun t : ℕ => Int.fract ((t : ℝ) * v i - b) < ℓ)).card : ℝ) / costcT Q) - ℓ| ≤
      22 * Q ^ (-300 : ℝ) :=
  costc_count1 hQ (bx := 10000) (by norm_num) costcT_ge (v i) (costc_hres1 ht i) b ℓ hℓ0 hℓ1

/-- Paper: c:ostrowski-directions, squares under `t L_{h_r} v_i`, `100 ≤ r ≤ H`. -/
theorem costc_T_high (hQ : 100 * ((A : ℝ) + 1) ≤ Q) (hσ1 : Q ^ (-(1 / 10) : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht : DirTests a Q H v g) (r : ℕ) (hr : 100 ≤ r) (hrH : r ≤ H) (i : ι)
    (u : ℝ) (hu1 : σ / Q ≤ u) (hu2 : u ≤ 10 * (σ / Q)) (y : Fin 2 → ℝ) :
    (((Finset.Icc 1 (costcT Q)).filter (fun t : ℕ => ∀ k : Fin 2,
        Int.fract ((t : ℝ) * costcL a (costcFirst a (Q ^ r)) (v i) k - y k) < u)).card : ℝ) /
      costcT Q ≤ 101 * (σ / Q) ^ 2 := by
  obtain ⟨hΔ0, _, hΔ100, _, _, _, hN3⟩ := costc_dir_num hQ hσ1 hσ2
  set Δ := σ / Q with hΔ
  set h := costcFirst a (Q ^ r) with hh
  have hA : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hQone : 1 ≤ Q := by nlinarith
  have hQ0 : 0 < Q := by linarith
  have hres : ∀ k₀ k₁ : ℤ, (k₀ ≠ 0 ∨ k₁ ≠ 0) → |(k₀ : ℝ)| ≤ Q ^ (30 : ℝ) →
      |(k₁ : ℝ)| ≤ Q ^ (30 : ℝ) →
      Q ^ (-3000 : ℝ) ≤ dZ (k₀ * (v i * qPrev a h) + k₁ * (v i * q a h)) := by
    intro k₀ k₁ hk h0 h1
    set k : Fin 2 → ℤ := ![k₀, k₁] with hk'
    have hk0 : k ≠ 0 := by
      intro h0'; rcases hk with hk | hk
      · exact hk (by simpa [hk'] using congrFun h0' 0)
      · exact hk (by simpa [hk'] using congrFun h0' 1)
    have hkn : (‖k‖ : ℝ) ≤ Q ^ (30 : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      fin_cases j
      · simpa [hk', Int.norm_eq_abs] using h0
      · simpa [hk', Int.norm_eq_abs] using h1
    have := ht.2.2 r hr hrH i k 0 hk0 hkn (by simp; positivity)
    rw [cost_dot_l] at this
    have e : (((k 0 * qPrev a h + k 1 * q a h : ℤ) : ℝ)) * v i + ((0 : ℤ) : ℝ) * v g =
        k₀ * (v i * qPrev a h) + k₁ * (v i * q a h) := by
      simp [hk']; ring
    rwa [← hh, e] at this
  have cnt := costc_count2 hQone (a := 30) (bx := 10000) (by norm_num) (by norm_num) costcT_ge
    (v i * qPrev a h) (v i * q a h) hres (y 0) (y 1) u u (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hT0 : (0 : ℝ) < costcT Q := by exact_mod_cast costcT_pos hQone
  have hfil : (Finset.Icc 1 (costcT Q)).filter (fun t : ℕ => ∀ k : Fin 2,
      Int.fract ((t : ℝ) * costcL a h (v i) k - y k) < u) =
      (Finset.Icc 1 (costcT Q)).filter (fun t : ℕ =>
        Int.fract ((t : ℝ) * (v i * qPrev a h) - y 0) < u ∧
          Int.fract ((t : ℝ) * (v i * q a h) - y 1) < u) := by
    refine Finset.filter_congr fun t _ => ?_
    rw [Fin.forall_fin_two]
    simp [costcL, lvec]
  rw [hfil]
  have hu := (abs_le.1 cnt).2
  have h52 : 52 * Q ^ (-(30 / 2) : ℝ) ≤ Δ ^ 2 := by
    have : Δ ^ 3 ≤ Δ ^ 2 := pow_le_pow_of_le_one hΔ0.le (by linarith) (by norm_num)
    have := Real.rpow_pos_of_pos hQ0 (-(30 / 2) : ℝ)
    nlinarith
  have hu2' : u * u ≤ 100 * Δ ^ 2 := by nlinarith
  linarith

/-- The inverse image of a square of side `u` under `L_h` is covered by `≤ 2u q_h + 1` arcs of
length `u/q_h`. -/
theorem costc_low_T {T qh qp : ℕ} (hT0 : 0 < T) (hqh : 1 ≤ qh) (hqp : qp ≤ qh)
    (hcop : Nat.Coprime qp qh) {u ε : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) (θ : ℝ)
    (hcnt : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |(((Finset.Icc 1 T).filter (fun t : ℕ => Int.fract ((t : ℝ) * θ - b) < ℓ)).card : ℝ) /
        T - ℓ| ≤ ε)
    (y₀ y₁ : ℝ) :
    (((Finset.Icc 1 T).filter (fun t : ℕ => Int.fract ((t : ℝ) * (θ * qp) - y₀) < u ∧
        Int.fract ((t : ℝ) * (θ * qh) - y₁) < u)).card : ℝ) ≤
      (2 * u * qh + 1) * (T * (u / qh + ε)) := by
  classical
  have hq0 : (0 : ℝ) < qh := by exact_mod_cast (show 0 < qh by omega)
  have hq1 : (1 : ℝ) ≤ qh := by exact_mod_cast hqh
  have hqpr : (qp : ℝ) ≤ qh := by exact_mod_cast hqp
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT0
  set c₀ := (qp : ℝ) * y₁ / qh - y₀ + u with hc₀
  set N₂ := (range qh).filter (fun n : ℕ => Int.fract ((n : ℝ) * qp / qh + c₀) < 2 * u) with hN₂
  set U : ℕ → Finset ℕ := fun n => (Finset.Icc 1 T).filter (fun t : ℕ =>
    Int.fract ((t : ℝ) * θ - (y₁ + n) / qh) < u / qh) with hU
  have hsub : (Finset.Icc 1 T).filter (fun t : ℕ => Int.fract ((t : ℝ) * (θ * qp) - y₀) < u ∧
      Int.fract ((t : ℝ) * (θ * qh) - y₁) < u) ⊆ N₂.biUnion U := by
    intro t ht
    obtain ⟨ht1, hw, hs⟩ := Finset.mem_filter.1 ht
    set x := (t : ℝ) * θ with hx
    have ex1 : (t : ℝ) * (θ * qh) = qh * x := by rw [hx]; ring
    have ex2 : (t : ℝ) * (θ * qp) = qp * x := by rw [hx]; ring
    rw [ex1] at hs; rw [ex2] at hw
    set s := Int.fract ((qh : ℝ) * x - y₁) with hsdef
    set N := ⌊(qh : ℝ) * x - y₁⌋ with hN
    have hs0 : 0 ≤ s := Int.fract_nonneg _
    have hqz : (0 : ℤ) < qh := by exact_mod_cast (show 0 < qh by omega)
    set n₀ := (N % (qh : ℤ)).toNat with hn₀
    have hn₀z : (n₀ : ℤ) = N % (qh : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
    have hn₀lt : n₀ < qh := by have := Int.emod_lt_of_pos N hqz; omega
    set zq := N / (qh : ℤ) with hzq
    have hNr : (N : ℝ) = n₀ + qh * zq := by
      have h' : N = n₀ + qh * zq := by rw [hn₀z, hzq]; exact (Int.emod_add_mul_ediv N qh).symm
      have := congrArg (fun z : ℤ => (z : ℝ)) h'
      push_cast at this; exact this
    have hxe : x = (y₁ + n₀) / qh + s / qh + zq := by
      have h1 : (qh : ℝ) * x - y₁ = s + N := (Int.fract_add_floor _).symm
      rw [hNr] at h1
      field_simp
      linarith
    refine Finset.mem_biUnion.2 ⟨n₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn₀lt, ?_⟩,
      Finset.mem_filter.2 ⟨ht1, ?_⟩⟩
    · set w := Int.fract ((qp : ℝ) * x - y₀) with hwdef
      have hw0 : 0 ≤ w := Int.fract_nonneg _
      have hZ : (qp : ℝ) * x - y₀ = w + ⌊(qp : ℝ) * x - y₀⌋ := (Int.fract_add_floor _).symm
      have hqs : (qp : ℝ) * s / qh ≤ s := by
        rw [div_le_iff₀ hq0]; nlinarith
      have hqs0 : 0 ≤ (qp : ℝ) * s / qh := by positivity
      have hfr : Int.fract ((n₀ : ℝ) * qp / qh + c₀) = w + u - qp * s / qh := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊(qp : ℝ) * x - y₀⌋ - qp * zq, ?_⟩
        push_cast
        have e : (n₀ : ℝ) * qp / qh + c₀ - (w + u - qp * s / qh) =
            qp * ((y₁ + n₀) / qh + s / qh) - y₀ - w := by rw [hc₀]; field_simp; ring
        rw [e]
        have e2 : (y₁ + n₀) / qh + s / qh = x - zq := by linarith
        rw [e2]
        linarith
      rw [hfr]; linarith
    · have hfr : Int.fract ((t : ℝ) * θ - (y₁ + n₀) / qh) = s / qh := by
        rw [Int.fract_eq_iff]
        refine ⟨by positivity, ?_, zq, ?_⟩
        · rw [div_lt_one hq0]; linarith
        · rw [← hx, hxe]; ring
      rw [hfr]
      exact div_lt_div_of_pos_right hs hq0
  have hcard := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  push_cast at hcard
  have harc : ∀ n ∈ N₂, ((U n).card : ℝ) ≤ T * (u / qh + ε) := by
    intro n _
    have h := hcnt ((y₁ + n) / qh) (u / qh) (by positivity)
      (by rw [div_le_one hq0]; linarith)
    have hu := (abs_le.1 h).2
    rw [sub_le_iff_le_add, div_le_iff₀ hTr] at hu
    simp only [hU]
    linarith
  have hN₂card : (N₂.card : ℝ) ≤ 2 * u * qh + 1 := by
    have e := costc_card_range_mul_real hcop (fun y : ℝ => Int.fract y < 2 * u)
      (fun y z => by simp only [Int.fract_add_intCast]) c₀
    rw [hN₂, e]
    have h2 := costc_card_range_fract_lt (show 0 < qh by omega) (-c₀) (2 * u) (by linarith)
    simp only [sub_neg_eq_add] at h2
    linarith
  have hB : 0 ≤ T * (u / qh + ε) := by
    have : 0 ≤ ε := le_trans (abs_nonneg _) (hcnt 0 0 le_rfl zero_le_one)
    positivity
  calc _ ≤ ∑ n ∈ N₂, ((U n).card : ℝ) := hcard
    _ ≤ ∑ _n ∈ N₂, T * (u / qh + ε) := Finset.sum_le_sum harc
    _ = (N₂.card : ℝ) * (T * (u / qh + ε)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hN₂card hB

/-- Paper: c:ostrowski-directions, squares under `t L_{h_r} v_i`, `2 ≤ r ≤ 99`. -/
theorem costc_T_low (hb : Bounded a A) (hQ : 100 * ((A : ℝ) + 1) ≤ Q)
    (hσ1 : Q ^ (-(1 / 10) : ℝ) ≤ σ) (hσ2 : σ ≤ 1) (ht : DirTests a Q H v g) (r : ℕ)
    (hr2 : 2 ≤ r) (hr : r ≤ 99) (i : ι)
    (u : ℝ) (hu1 : σ / Q ≤ u) (hu2 : u ≤ 10 * (σ / Q)) (y : Fin 2 → ℝ) :
    (((Finset.Icc 1 (costcT Q)).filter (fun t : ℕ => ∀ k : Fin 2,
        Int.fract ((t : ℝ) * costcL a (costcFirst a (Q ^ r)) (v i) k - y k) < u)).card : ℝ) /
      costcT Q ≤ 212 * (σ / Q) ^ 2 := by
  obtain ⟨hΔ0, _, hΔ100, hΔQ, hN1, _, _⟩ := costc_dir_num hQ hσ1 hσ2
  obtain ⟨hqQ, hqA, hqp, hcop⟩ := costc_low_setup hb hQ r hr2 hr
  set Δ := σ / Q with hΔ
  set h := costcFirst a (Q ^ r) with hh
  set qh := q a h with hqh
  set qp := qPrev a h with hqpdef
  have hA : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hQone : 1 ≤ Q := by nlinarith
  have hQ0 : 0 < Q := by linarith
  have hqh1 : (1 : ℝ) ≤ qh := by nlinarith
  have hqhΔ : 1 / (qh : ℝ) ≤ Δ := le_trans (one_div_le_one_div_of_le (by positivity) hqQ) hΔQ
  have hT0 := costcT_pos hQone
  have hTr : (0 : ℝ) < costcT Q := by exact_mod_cast hT0
  have cnt1 := costc_count1 hQone (bx := 10000) (by norm_num) costcT_ge (v i) (costc_hres1 ht i)
  have hqε : (qh : ℝ) * (22 * Q ^ (-300 : ℝ)) ≤ Δ ^ 3 / 100 := by
    have : (qh : ℝ) * (22 * Q ^ (-300 : ℝ)) ≤
        22 * Q ^ (-300 : ℝ) * (((A : ℝ) + 1) * Q ^ (99 : ℝ)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hqA (by positivity)
    linarith
  have hε' : 22 * Q ^ (-300 : ℝ) ≤ Δ ^ 3 / 100 := by
    have : 22 * Q ^ (-300 : ℝ) ≤ (qh : ℝ) * (22 * Q ^ (-300 : ℝ)) := by
      have := Real.rpow_pos_of_pos hQ0 (-300 : ℝ); nlinarith
    linarith
  have hfil : (Finset.Icc 1 (costcT Q)).filter (fun t : ℕ => ∀ k : Fin 2,
      Int.fract ((t : ℝ) * costcL a h (v i) k - y k) < u) =
      (Finset.Icc 1 (costcT Q)).filter (fun t : ℕ =>
        Int.fract ((t : ℝ) * (v i * qp) - y 0) < u ∧
          Int.fract ((t : ℝ) * (v i * qh) - y 1) < u) := by
    refine Finset.filter_congr fun t _ => ?_
    rw [Fin.forall_fin_two]
    simp [costcL, lvec, hqh, hqpdef]
  rw [hfil, div_le_iff₀ hTr]
  have hc := costc_low_T hT0 (show 1 ≤ qh by exact_mod_cast hqh1) hqp hcop (u := u)
    (by linarith) (by linarith) (v i) cnt1 (y 0) (y 1)
  refine hc.trans ?_
  set ε := 22 * Q ^ (-300 : ℝ) with hεdef
  have e : (2 * u * qh + 1) * ((costcT Q : ℝ) * (u / qh + ε)) =
      (costcT Q : ℝ) * (2 * u ^ 2 + 2 * u * (qh * ε) + u * (1 / qh) + ε) := by
    field_simp; ring
  rw [e, mul_comm (212 * Δ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ hTr.le
  have h1 : 2 * u ^ 2 ≤ 200 * Δ ^ 2 := by nlinarith
  have h2 : 2 * u * (qh * ε) ≤ 2 * u * (Δ ^ 3 / 100) :=
    mul_le_mul_of_nonneg_left hqε (by linarith)
  have h3 : u * (1 / qh) ≤ u * Δ := mul_le_mul_of_nonneg_left hqhΔ (by linarith)
  have hΔ3 : Δ ^ 3 ≤ Δ ^ 2 := pow_le_pow_of_le_one hΔ0.le (by linarith) (by norm_num)
  nlinarith

end

end GelfondSarnak.PisotNumeration.COst
