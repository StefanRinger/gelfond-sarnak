import GelfondSarnak.PisotNumeration.COstCDirLowA

/-!
# c:ostrowski-directions: the low-height slopes, conditional arc masses

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-directions`, case `2 ≤ r < 100`:
"For `i = g`, `2 ≤ r < 100`, let `x` lie in an arc of length `Δ` and let `L_h x` lie in the centred
square. The integers `n` with `|q_h x − n| ≤ Δ` lie in an interval of length at most `2 q_h Δ`
and must satisfy `‖n q_{h−1}/q_h‖ ≤ 2Δ`. … Spacing therefore leaves `O(1 + q_h Δ²)` candidates.
Each inverse interval has length at most `2Δ/q_h`. After the discrepancy comparison, conditional
mass is at most `O((Δ/q_h + Δ³ + Q^{-20})/Δ²) = O(σ^{-2} Δ)`."

* `costc_low_upper_g`: the arc mass inside the square for `i = g`, `≤ c^{-1}(5Δ³ + 10Δ/q_h)`;
* `costc_low_upper_indep`: the same for `i ≠ g` (independent coordinate `p v`), `≤ 12Δ³`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

/-- `i = g`: an arc of length `Δ` inside the centred square has mass `≤ c^{-1}(5Δ³ + 10Δ/q_h)`. -/
theorem costc_low_upper_g {P qh qp : ℕ} (hP0 : 0 < P) (hqh : 3 ≤ qh) (hqp : qp ≤ qh)
    {Δ ε c : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 100) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdual : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| < qh → c / |(m : ℝ)| ≤ dZ (m * qp / qh))
    (θ : ℝ)
    (hcnt : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |(((Finset.Icc 1 P).filter (fun p : ℕ => Int.fract ((p : ℝ) * θ - b) < ℓ)).card : ℝ) /
        P - ℓ| ≤ ε)
    (hε : qh * ε ≤ Δ ^ 3 / 100) (hε' : ε ≤ Δ ^ 3 / 100) (b' : ℝ) :
    ((((Finset.Icc 1 P).filter (fun p : ℕ =>
      dZ ((qh : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2 ∧ dZ ((qp : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2)).filter
        (fun p : ℕ => Int.fract ((p : ℝ) * θ - b') < Δ)).card : ℝ) ≤
      1 / c * (5 * Δ ^ 3 + 10 * Δ / qh) * P := by
  classical
  have hq0 : (0 : ℝ) < qh := by exact_mod_cast (show 0 < qh by omega)
  have hq3 : (3 : ℝ) ≤ qh := by exact_mod_cast hqh
  have hqpr : (qp : ℝ) ≤ qh := by exact_mod_cast hqp
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  set lo : ℤ := ⌈(qh : ℝ) * b' - 1⌉ with hlo
  set hi : ℤ := ⌊(qh : ℝ) * b' + qh * Δ + 1⌋ with hhi
  set N₁ := (Finset.Icc lo hi).filter (fun n : ℤ => dZ ((n : ℝ) * qp / qh) ≤ Δ) with hN₁
  set Tn : ℤ → Finset ℕ := fun n => (Finset.Icc 1 P).filter (fun p : ℕ =>
    Int.fract ((p : ℝ) * θ - ((n : ℝ) / qh - Δ / qh)) < 2 * Δ / qh) with hTn
  have hlo_r : (qh : ℝ) * b' - 1 ≤ lo := Int.le_ceil _
  have hlo_r' : (lo : ℝ) < qh * b' := by
    have := Int.ceil_lt_add_one ((qh : ℝ) * b' - 1); linarith
  have hhi_r : (hi : ℝ) ≤ qh * b' + qh * Δ + 1 := Int.floor_le _
  have hhi_r' : (qh : ℝ) * b' + qh * Δ < hi := by
    have := Int.lt_floor_add_one ((qh : ℝ) * b' + qh * Δ + 1); linarith
  -- covering
  have hsub : ((Finset.Icc 1 P).filter (fun p : ℕ =>
      dZ ((qh : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2 ∧ dZ ((qp : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2)).filter
        (fun p : ℕ => Int.fract ((p : ℝ) * θ - b') < Δ) ⊆ N₁.biUnion Tn := by
    intro p hp
    obtain ⟨hp0, hp3⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp1, hp2a, hp2b⟩ := Finset.mem_filter.1 hp0
    set z := ⌊(p : ℝ) * θ - b'⌋ with hz
    set y := b' + Int.fract ((p : ℝ) * θ - b') with hy
    have hyx : (p : ℝ) * θ = y + z := by
      rw [hy, hz]; have := Int.fract_add_floor ((p : ℝ) * θ - b'); linarith
    have hy1 : dZ ((qh : ℝ) * y) ≤ Δ / 2 := by
      have e : (qh : ℝ) * ((p : ℝ) * θ) = qh * y + ((qh * z : ℤ) : ℝ) := by
        rw [hyx]; push_cast; ring
      rw [e, dZ_add_int] at hp2a; exact hp2a
    have hy2 : dZ ((qp : ℝ) * y) ≤ Δ / 2 := by
      have e : (qp : ℝ) * ((p : ℝ) * θ) = qp * y + ((qp * z : ℤ) : ℝ) := by
        rw [hyx]; push_cast; ring
      rw [e, dZ_add_int] at hp2b; exact hp2b
    obtain ⟨hc1', hc2'⟩ := costc_cell_of_box (by linarith) (Nat.cast_nonneg _) hqpr hΔ0
      (by linarith) hy1 hy2
    set n := round ((qh : ℝ) * y) with hn
    have hnr := abs_sub_round ((qh : ℝ) * y)
    rw [← hn] at hnr
    have hy0 : b' ≤ y := by rw [hy]; linarith [Int.fract_nonneg ((p : ℝ) * θ - b')]
    have hyΔ : y < b' + Δ := by rw [hy]; linarith
    have hnlo : lo ≤ n := by
      rw [hlo, Int.ceil_le]
      have := (abs_le.1 hnr).2
      have : (qh : ℝ) * b' ≤ qh * y := mul_le_mul_of_nonneg_left hy0 hq0.le
      linarith
    have hnhi : n ≤ hi := by
      rw [hhi, Int.le_floor]
      have := (abs_le.1 hnr).1
      have : (qh : ℝ) * y ≤ qh * b' + qh * Δ := by nlinarith
      linarith
    refine Finset.mem_biUnion.2 ⟨n, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hnlo, hnhi⟩, hc1'⟩, ?_⟩
    refine Finset.mem_filter.2 ⟨hp1, ?_⟩
    have e : (p : ℝ) * θ - ((n : ℝ) / qh - Δ / qh) = (y - ((n : ℝ) / qh - Δ / qh)) + z := by
      rw [hyx]; ring
    rw [e, Int.fract_add_intCast]
    exact hc2'
  have hcard := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  push_cast at hcard
  -- each arc
  have harc : ∀ n ∈ N₁, ((Tn n).card : ℝ) ≤ P * (2 * Δ / qh + ε) := by
    intro n _
    have h := hcnt ((n : ℝ) / qh - Δ / qh) (2 * Δ / qh) (by positivity)
      (by rw [div_le_one hq0]; linarith)
    have hu := (abs_le.1 h).2
    rw [sub_le_iff_le_add, div_le_iff₀ hPr] at hu
    simp only [hTn]
    linarith
  -- the number of arcs
  have hlh : lo ≤ hi := by
    have : (lo : ℝ) < hi := by nlinarith
    exact_mod_cast this.le
  have hγ : 0 < c / (2 * Δ) := by positivity
  have hgap : ∀ n ∈ N₁, ∀ n' ∈ N₁, n < n' → c / (2 * Δ) ≤ ((n' - n : ℤ) : ℝ) := by
    intro n hn n' hn' hlt
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    obtain ⟨hn1', hn2'⟩ := Finset.mem_filter.1 hn'
    rw [Finset.mem_Icc] at hn1 hn1'
    have hm0 : (n' - n : ℤ) ≠ 0 := by omega
    have hmpos : (0 : ℝ) < ((n' - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < n' - n)
    have hmle : ((n' - n : ℤ) : ℝ) ≤ (hi : ℝ) - lo := by
      have : n' - n ≤ hi - lo := by omega
      have := (Int.cast_le (R := ℝ)).2 this; push_cast at this ⊢; linarith
    have hmq : |((n' - n : ℤ) : ℝ)| < qh := by
      rw [abs_of_pos hmpos]
      have : (hi : ℝ) - lo ≤ qh * Δ + 2 := by linarith
      nlinarith
    have hd := hdual _ hm0 hmq
    rw [abs_of_pos hmpos] at hd
    have hdz : dZ (((n' - n : ℤ) : ℝ) * qp / qh) ≤ 2 * Δ := by
      have e : ((n' - n : ℤ) : ℝ) * qp / qh = (n' : ℝ) * qp / qh - (n : ℝ) * qp / qh := by
        push_cast; ring
      rw [e]
      have := costc_dZ_sub_le ((n' : ℝ) * qp / qh) ((n : ℝ) * qp / qh)
      linarith
    have := hd.trans hdz
    rw [div_le_iff₀ hmpos] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hN₁card := costc_card_gap N₁ lo hi hlh
    (fun n hn => Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1) hγ hgap
  have hhl : ((hi - lo : ℤ) : ℝ) ≤ qh * Δ + 2 := by push_cast; linarith
  have hX : (N₁.card : ℝ) * c ≤ 2 * qh * Δ ^ 2 + 5 := by
    have h1 : ((hi - lo : ℤ) : ℝ) / (c / (2 * Δ)) = ((hi - lo : ℤ) : ℝ) * (2 * Δ) / c := by
      field_simp
    rw [h1] at hN₁card
    have h2 : (N₁.card : ℝ) * c ≤ ((hi - lo : ℤ) : ℝ) * (2 * Δ) + c := by
      have := mul_le_mul_of_nonneg_right hN₁card hc0.le
      rwa [add_mul, div_mul_cancel₀ _ hc0.ne', one_mul] at this
    have h3 : ((hi - lo : ℤ) : ℝ) * (2 * Δ) ≤ (qh * Δ + 2) * (2 * Δ) :=
      mul_le_mul_of_nonneg_right hhl (by positivity)
    nlinarith
  -- assemble
  have hB : 0 ≤ 2 * Δ / qh + ε := by
    have : 0 ≤ ε := le_trans (abs_nonneg _) (hcnt 0 0 le_rfl zero_le_one)
    positivity
  have hsum : ∑ n ∈ N₁, ((Tn n).card : ℝ) ≤ (N₁.card : ℝ) * (P * (2 * Δ / qh + ε)) := by
    calc _ ≤ ∑ _n ∈ N₁, (P : ℝ) * (2 * Δ / qh + ε) := Finset.sum_le_sum harc
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine hcard.trans (hsum.trans ?_)
  rw [show 1 / c * (5 * Δ ^ 3 + 10 * Δ / qh) * P = P * ((5 * Δ ^ 3 + 10 * Δ / qh) / c) by ring]
  rw [show (N₁.card : ℝ) * (P * (2 * Δ / qh + ε)) = P * ((N₁.card : ℝ) * (2 * Δ / qh + ε)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hPr.le
  rw [le_div_iff₀ hc0]
  have hk : (N₁.card : ℝ) * (2 * Δ / qh + ε) * c ≤ (2 * qh * Δ ^ 2 + 5) * (2 * Δ / qh + ε) := by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hX hB
  have e : (2 * qh * Δ ^ 2 + 5) * (2 * Δ / qh + ε) =
      4 * Δ ^ 3 + 2 * Δ ^ 2 * (qh * ε) + 10 * Δ / qh + 5 * ε := by field_simp; ring
  rw [e] at hk
  have h5 : 2 * Δ ^ 2 * (qh * ε) ≤ 2 * Δ ^ 2 * (Δ ^ 3 / 100) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h6 : Δ ^ 2 * Δ ^ 3 ≤ Δ ^ 3 := by
    have : Δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_pos hΔ0 3]
  nlinarith

/-- `i ≠ g`: an arc of length `Δ` for the independent coordinate inside the centred square has
mass `≤ 12Δ³`. -/
theorem costc_low_upper_indep {P qh qp : ℕ} (hP0 : 0 < P) (hqh : 1 ≤ qh) (hqp : qp ≤ qh)
    (hcop : Nat.Coprime qp qh) {Δ ε : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 100) (hqΔ : 1 / qh ≤ Δ)
    (θ θ' : ℝ)
    (hcnt : ∀ b₀ b₁ ℓ₀ ℓ₁ : ℝ, 0 ≤ ℓ₀ → ℓ₀ ≤ 1 → 0 ≤ ℓ₁ → ℓ₁ ≤ 1 →
      |(((Finset.Icc 1 P).filter (fun p : ℕ => Int.fract ((p : ℝ) * θ - b₀) < ℓ₀ ∧
        Int.fract ((p : ℝ) * θ' - b₁) < ℓ₁)).card : ℝ) / P - ℓ₀ * ℓ₁| ≤ ε)
    (hε : qh * ε ≤ Δ ^ 3 / 100) (hε' : ε ≤ Δ ^ 3 / 100) (b' : ℝ) :
    ((((Finset.Icc 1 P).filter (fun p : ℕ =>
      dZ ((qh : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2 ∧ dZ ((qp : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2)).filter
        (fun p : ℕ => Int.fract ((p : ℝ) * θ' - b') < Δ)).card : ℝ) ≤ 12 * Δ ^ 3 * P := by
  classical
  have hq0 : (0 : ℝ) < qh := by exact_mod_cast (show 0 < qh by omega)
  have hq1 : (1 : ℝ) ≤ qh := by exact_mod_cast hqh
  have hqpr : (qp : ℝ) ≤ qh := by exact_mod_cast hqp
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  set N₁ := (range qh).filter (fun n : ℕ => dZ ((n : ℝ) * qp / qh) ≤ Δ) with hN₁
  set U : ℕ → Finset ℕ := fun n => (Finset.Icc 1 P).filter (fun p : ℕ =>
    Int.fract ((p : ℝ) * θ - ((n : ℝ) / qh - Δ / qh)) < 2 * Δ / qh ∧
      Int.fract ((p : ℝ) * θ' - b') < Δ) with hU
  have hsub : ((Finset.Icc 1 P).filter (fun p : ℕ =>
      dZ ((qh : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2 ∧ dZ ((qp : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2)).filter
        (fun p : ℕ => Int.fract ((p : ℝ) * θ' - b') < Δ) ⊆ N₁.biUnion U := by
    intro p hp
    obtain ⟨hp0, hp3⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp1, hp2a, hp2b⟩ := Finset.mem_filter.1 hp0
    obtain ⟨hc1', hc2'⟩ := costc_cell_of_box hq1 (Nat.cast_nonneg _) hqpr hΔ0 (by linarith)
      hp2a hp2b
    set n := round ((qh : ℝ) * ((p : ℝ) * θ)) with hn
    have hqz : (0 : ℤ) < qh := by exact_mod_cast (show 0 < qh by omega)
    set n₀ := (n % (qh : ℤ)).toNat with hn₀
    have hn₀z : (n₀ : ℤ) = n % (qh : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
    have hn₀lt : n₀ < qh := by
      have := Int.emod_lt_of_pos n hqz
      omega
    have hdiv : n = n₀ + qh * (n / qh) := by rw [hn₀z]; exact (Int.emod_add_mul_ediv n qh).symm
    have hnr : (n : ℝ) = n₀ + qh * ((n / qh : ℤ) : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hdiv
      push_cast at this; exact this
    refine Finset.mem_biUnion.2 ⟨n₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn₀lt, ?_⟩, ?_⟩
    · have e : (n : ℝ) * qp / qh = (n₀ : ℝ) * qp / qh + ((n / qh * qp : ℤ) : ℝ) := by
        rw [hnr]; push_cast; field_simp
      rw [e, dZ_add_int] at hc1'; exact hc1'
    · refine Finset.mem_filter.2 ⟨hp1, ?_, hp3⟩
      have e : (p : ℝ) * θ - ((n : ℝ) / qh - Δ / qh) =
          ((p : ℝ) * θ - ((n₀ : ℝ) / qh - Δ / qh)) + ((-(n / qh) : ℤ) : ℝ) := by
        rw [hnr]; push_cast; field_simp; ring
      rw [e, Int.fract_add_intCast] at hc2'; exact hc2'
  have hcard := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  push_cast at hcard
  have harc : ∀ n ∈ N₁, ((U n).card : ℝ) ≤ P * (2 * Δ / qh * Δ + ε) := by
    intro n _
    have h := hcnt ((n : ℝ) / qh - Δ / qh) b' (2 * Δ / qh) Δ (by positivity)
      (by rw [div_le_one hq0]; linarith) hΔ0.le (by linarith)
    have hu := (abs_le.1 h).2
    rw [sub_le_iff_le_add, div_le_iff₀ hPr] at hu
    simp only [hU]
    linarith
  have hN₁card : (N₁.card : ℝ) ≤ 4 * Δ * qh + 1 := by
    have e := costc_card_range_mul_real hcop (fun y : ℝ => dZ y ≤ Δ)
      (fun y z => by simp only [dZ_add_int]) 0
    simp only [add_zero] at e
    rw [hN₁, e]
    have hsub2 : (range qh).filter (fun m : ℕ => dZ ((m : ℝ) / qh) ≤ Δ) ⊆
        (range qh).filter (fun m : ℕ => Int.fract ((m : ℝ) / qh - -(2 * Δ)) < 4 * Δ) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
      refine Finset.mem_filter.2 ⟨hm1, ?_⟩
      have := costc_fract_of_dZ (x := (m : ℝ) / qh) (Δ := 2 * Δ) (by linarith) (by linarith)
        (by linarith)
      linarith
    have h2 := costc_card_range_fract_lt (show 0 < qh by omega) (-(2 * Δ)) (4 * Δ) (by linarith)
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub2)
    linarith
  have hB : 0 ≤ P * (2 * Δ / qh * Δ + ε) := by
    have : 0 ≤ ε := le_trans (abs_nonneg _) (hcnt 0 0 0 0 le_rfl zero_le_one le_rfl zero_le_one)
    positivity
  have hsum : ∑ n ∈ N₁, ((U n).card : ℝ) ≤ (N₁.card : ℝ) * (P * (2 * Δ / qh * Δ + ε)) := by
    calc _ ≤ ∑ _n ∈ N₁, (P : ℝ) * (2 * Δ / qh * Δ + ε) := Finset.sum_le_sum harc
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine hcard.trans (hsum.trans ?_)
  have h1 := mul_le_mul_of_nonneg_right hN₁card hB
  refine h1.trans ?_
  have e : (4 * Δ * qh + 1) * (P * (2 * Δ / qh * Δ + ε)) =
      P * (8 * Δ ^ 3 + 4 * Δ * (qh * ε) + 2 * Δ ^ 2 * (1 / qh) + ε) := by field_simp; ring
  rw [e]
  have h2 : 4 * Δ * (qh * ε) ≤ 4 * Δ * (Δ ^ 3 / 100) := mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : 2 * Δ ^ 2 * (1 / qh) ≤ 2 * Δ ^ 2 * Δ := mul_le_mul_of_nonneg_left hqΔ (by positivity)
  have h4 : Δ * Δ ^ 3 ≤ Δ ^ 3 := by nlinarith [pow_pos hΔ0 3]
  rw [show 12 * Δ ^ 3 * P = P * (12 * Δ ^ 3) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hPr.le
  nlinarith

end

end GelfondSarnak.PisotNumeration.COst
