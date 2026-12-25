import GelfondSarnak.PisotNumeration.CSmp2YStage
import GelfondSarnak.PisotNumeration.CAlgNorm

/-!
# `c:row-independence`, Type II (main statement)

Paper, proof of Proposition `c:arithmetic-sampling`, "Independence of the finite polynomial
rows": "For every Type I multiplier and for all except `O(N^{−2})` of the proportion of Type II
pairs, simultaneously `c:row-independence` off `O(Y N^{−10K_0})` integers `y`."

Type II: multipliers `m_i = B_m + n_i`, `(n₁, n₂) ∈ [0, M)²`, `M ≥ N^{K^{11}}`, rows
`ℬ_2 = {α_c m_i^l y^ρ : i = 1, 2, 1 ≤ l ≤ s, 0 ≤ ρ < l}` (`CSampRowIdx 2 r s [1, s]`). All
but `M² N^{−10K}` pairs have the property that in every interval of length `L ≥ N^{K^{11}}` at
most `L N^{−10K}` integers `y` fail `c:row-independence`. (The paper's `O(N^{−2})` proportion
of pairs is improved to `N^{−10K}`.)

Proof: the multiplier stage `csmp2_mstage` at two levels (threshold `N^{−K^{10}}` through
`N^{X}`, `X = csmp2YX s K`, and threshold `N^{−K⁴}` through `N^{K²}`), then the `y` stage
`csmp2_ystage` at every good pair.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Parameters GelfondSarnak.Pisot Filter

/-- The exponent inequalities of the Type II row independence. -/
theorem csmp2_II_exp_facts {r s K : ℕ} (hK : 10 ^ 6 * (r + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    let k : ℝ := K
    let t : ℝ := 2 ^ s
    let X : ℝ := csmp2YX s K
    k ^ 10 + k ^ 4 * t < k ^ 11 ∧ 2 * (k ^ 4 * t) + 2 ≤ k ^ 11 ∧
    k ^ 2 * ((2 * r * (s + 1) ^ 2 : ℕ) : ℝ) - k ^ 4 < -(10 * k) ∧
    2 * (k ^ 10 * t) + 2 ≤ k ^ 11 ∧
    (r : ℝ) * ((k ^ 10 * t + 1) * s + 2 * k ^ 10 + X + 1) + k ^ 10 * t < k ^ 11 ∧
    (r : ℝ) * ((k ^ 4 * t + 1) * s + 2 * k ^ 4 + k ^ 2 + 1) + k ^ 4 * t < k ^ 11 ∧
    X * ((2 * r * s : ℕ) : ℝ) - k ^ 10 < -(10 * k) ∧
    k ^ 2 * ((2 * r * s : ℕ) : ℝ) - k ^ 4 < -(10 * k) ∧ 0 ≤ X ∧ 1 ≤ K := by
  intro k t X
  set P : ℕ := (r + 1) * (s + 1) ^ 3 * 4 ^ s with hP
  have h4 : s + 1 ≤ 4 ^ s := Nat.lt_pow_self (by norm_num)
  have h24 : 2 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have hs3 : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hs2 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPK : 10 ^ 6 * P ≤ K := by rw [hP]; linarith [hK]
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hrsP : r * s * 2 ^ s ≤ P := by
    rw [hP]
    have : s ≤ (s + 1) ^ 3 := by omega
    calc r * s * 2 ^ s ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by gcongr <;> omega
      _ = _ := rfl
  have hrs : r * s ≤ P := le_trans (by
    calc r * s = r * s * 1 := (mul_one _).symm
      _ ≤ r * s * 2 ^ s := by gcongr; exact Nat.one_le_two_pow) hrsP
  have htP : 2 ^ s ≤ P := by
    rw [hP]
    calc 2 ^ s ≤ 1 * 1 * 4 ^ s := by rw [one_mul, one_mul]; exact h24
      _ ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by gcongr <;> omega
  have hsP : s ≤ P := by
    rw [hP]
    calc s ≤ 1 * 1 * 4 ^ s := by omega
      _ ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by gcongr <;> omega
  have hrP : r ≤ P := by
    rw [hP]
    calc r ≤ (r + 1) * 1 * 1 := by omega
      _ ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by
          gcongr
          · exact Nat.one_le_pow _ _ (by omega)
          · exact Nat.one_le_pow _ _ (by norm_num)
  have hrs2 : 2 * r * (s + 1) ^ 2 ≤ 2 * P := by
    rw [hP]
    calc 2 * r * (s + 1) ^ 2 ≤ 2 * (r + 1) * (s + 1) ^ 3 * 1 := by
          rw [mul_one]; gcongr <;> omega
      _ ≤ 2 * (r + 1) * (s + 1) ^ 3 * 4 ^ s := by
          gcongr; exact Nat.one_le_pow _ _ (by norm_num)
      _ = 2 * ((r + 1) * (s + 1) ^ 3 * 4 ^ s) := by ring
  have hK1 : 1 ≤ K := by omega
  -- real versions
  set p : ℝ := (P : ℝ) with hp
  have hpk : 10 ^ 6 * p ≤ k := by
    show (10 : ℝ) ^ 6 * (P : ℝ) ≤ (K : ℝ); exact_mod_cast hPK
  have hp1 : 1 ≤ p := by show (1 : ℝ) ≤ (P : ℝ); exact_mod_cast hP1
  have hk1 : 10 ^ 6 ≤ k := by nlinarith
  have hk0 : 0 < k := by linarith
  have hrst : (r : ℝ) * s * t ≤ p := by
    show (r : ℝ) * s * 2 ^ s ≤ (P : ℝ); exact_mod_cast hrsP
  have hrsr : (r : ℝ) * s ≤ p := by show (r : ℝ) * s ≤ (P : ℝ); exact_mod_cast hrs
  have htp : t ≤ p := by show (2 : ℝ) ^ s ≤ (P : ℝ); exact_mod_cast htP
  have hsp : (s : ℝ) ≤ p := by show (s : ℝ) ≤ (P : ℝ); exact_mod_cast hsP
  have hrp : (r : ℝ) ≤ p := by show (r : ℝ) ≤ (P : ℝ); exact_mod_cast hrP
  have hrs2' : ((2 * r * (s + 1) ^ 2 : ℕ) : ℝ) ≤ 2 * p := by
    show ((2 * r * (s + 1) ^ 2 : ℕ) : ℝ) ≤ 2 * (P : ℝ); exact_mod_cast hrs2
  have hpk' : p ≤ k := by linarith
  have ht0 : 0 ≤ t := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hts : t * s ≤ k := by
    have h3 : (s : ℝ) * t ≤ p := by
      have : s * 2 ^ s ≤ P := by
        rw [hP]
        calc s * 2 ^ s ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by
              have : s ≤ (r + 1) * (s + 1) ^ 3 := by
                calc s ≤ 1 * (s + 1) ^ 3 := by omega
                  _ ≤ (r + 1) * (s + 1) ^ 3 := by gcongr; omega
              gcongr
          _ = _ := rfl
      show (s : ℝ) * 2 ^ s ≤ (P : ℝ); exact_mod_cast this
    have : t * s = s * t := mul_comm _ _
    linarith
  have hpow : ∀ a b : ℕ, a ≤ b → k ^ a ≤ k ^ b := fun a b hab =>
    pow_le_pow_right₀ (by linarith) hab
  have hkk : ∀ a : ℕ, 10 ^ 6 * k ^ a ≤ k ^ (a + 1) := fun a => by
    have := pow_pos hk0 a
    calc 10 ^ 6 * k ^ a ≤ k * k ^ a := mul_le_mul_of_nonneg_right hk1 this.le
      _ = k ^ (a + 1) := by ring
  have hX : X ≤ 6 * k ^ 5 := by
    have h1 : (k ^ 4 * t + 1) * s = k ^ 4 * (t * s) + s := by ring
    have : X = k ^ 4 * (t * s) + s + 2 * k ^ 4 + k ^ 2 + 1 := by
      simp only [X, csmp2YX, t, k]; ring
    rw [this]
    have a1 : k ^ 4 * (t * s) ≤ k ^ 4 * k := mul_le_mul_of_nonneg_left hts (by positivity)
    have a2 := hpow 1 5 (by norm_num)
    have a3 := hpow 4 5 (by norm_num)
    have a4 := hpow 2 5 (by norm_num)
    have a5 : (1 : ℝ) ≤ k ^ 5 := one_le_pow₀ (by linarith)
    have : k ^ 4 * k = k ^ 5 := by ring
    simp only [pow_one] at a2
    linarith
  have hX0 : 0 ≤ X := by simp only [X, csmp2YX]; positivity
  have e1 : 10 ^ 6 * k ^ 1 ≤ k ^ 2 := hkk 1
  have e2 : 10 ^ 6 * k ^ 2 ≤ k ^ 3 := hkk 2
  have e3 : 10 ^ 6 * k ^ 3 ≤ k ^ 4 := hkk 3
  have e4 : 10 ^ 6 * k ^ 4 ≤ k ^ 5 := hkk 4
  have e5 : 10 ^ 6 * k ^ 5 ≤ k ^ 6 := hkk 5
  have e6 : 10 ^ 6 * k ^ 6 ≤ k ^ 7 := hkk 6
  have e10 : 10 ^ 6 * k ^ 10 ≤ k ^ 11 := hkk 10
  have p1 : 0 < k ^ 1 := by positivity
  have p2 : 0 < k ^ 2 := by positivity
  have p3 : 0 < k ^ 3 := by positivity
  have p4 : 0 < k ^ 4 := by positivity
  have p5 : 0 < k ^ 5 := by positivity
  have p6 : 0 < k ^ 6 := by positivity
  have p10 : 0 < k ^ 10 := by positivity
  have q510 := hpow 5 10 (by norm_num)
  have q610 := hpow 6 10 (by norm_num)
  have q011 : (1 : ℝ) ≤ k ^ 11 := one_le_pow₀ (by linarith)
  have q010 : (1 : ℝ) ≤ k ^ 10 := one_le_pow₀ (by linarith)
  have q13 := hpow 1 3 (by norm_num)
  simp only [pow_one] at e1 q13 p1
  have k4t : k ^ 4 * t ≤ k ^ 5 := by
    calc k ^ 4 * t ≤ k ^ 4 * k := mul_le_mul_of_nonneg_left (by linarith) p4.le
      _ = k ^ 5 := by ring
  have kp10 : 10 ^ 6 * (k ^ 10 * p) ≤ k ^ 11 := by
    calc 10 ^ 6 * (k ^ 10 * p) = k ^ 10 * (10 ^ 6 * p) := by ring
      _ ≤ k ^ 10 * k := mul_le_mul_of_nonneg_left hpk p10.le
      _ = k ^ 11 := by ring
  have k10t : k ^ 10 * t ≤ k ^ 10 * p := mul_le_mul_of_nonneg_left htp p10.le
  have k2p : k ^ 2 * (2 * p) ≤ k ^ 3 := by
    calc k ^ 2 * (2 * p) ≤ k ^ 2 * k := mul_le_mul_of_nonneg_left (by linarith) p2.le
      _ = k ^ 3 := by ring
  have hX6 : p * (6 * k ^ 5) ≤ 6 * k ^ 6 := by
    calc p * (6 * k ^ 5) ≤ k * (6 * k ^ 5) := mul_le_mul_of_nonneg_right hpk' (by positivity)
      _ = 6 * k ^ 6 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hX0, hK1⟩
  · linarith
  · linarith
  · have : k ^ 2 * ((2 * r * (s + 1) ^ 2 : ℕ) : ℝ) ≤ k ^ 2 * (2 * p) :=
      mul_le_mul_of_nonneg_left hrs2' p2.le
    linarith
  · linarith
  · have hexp : (r : ℝ) * ((k ^ 10 * t + 1) * s + 2 * k ^ 10 + X + 1) + k ^ 10 * t =
        k ^ 10 * (r * s * t) + r * s + 2 * (r * k ^ 10) + r * X + r + k ^ 10 * t := by ring
    rw [hexp]
    have b1 : k ^ 10 * (r * s * t) ≤ k ^ 10 * p := mul_le_mul_of_nonneg_left hrst p10.le
    have b2 : (r : ℝ) * k ^ 10 ≤ p * k ^ 10 := mul_le_mul_of_nonneg_right hrp p10.le
    have b2' : p * k ^ 10 = k ^ 10 * p := mul_comm _ _
    have b3 : (r : ℝ) * X ≤ p * (6 * k ^ 5) := mul_le_mul hrp hX hX0 (by linarith)
    linarith
  · have hexp : (r : ℝ) * ((k ^ 4 * t + 1) * s + 2 * k ^ 4 + k ^ 2 + 1) + k ^ 4 * t =
        r * X + k ^ 4 * t := by simp only [X, csmp2YX, k, t]
    rw [hexp]
    have b3 : (r : ℝ) * X ≤ p * (6 * k ^ 5) := mul_le_mul hrp hX hX0 (by linarith)
    linarith
  · have hc : ((2 * r * s : ℕ) : ℝ) ≤ 2 * p := by push_cast; linarith
    have b : X * ((2 * r * s : ℕ) : ℝ) ≤ 6 * k ^ 5 * (2 * p) :=
      mul_le_mul hX hc (Nat.cast_nonneg _) (by positivity)
    have b6 : 6 * k ^ 5 * (2 * p) = 2 * (p * (6 * k ^ 5)) := by ring
    have q710 := hpow 7 10 (by norm_num)
    have q26 := hpow 2 6 (by norm_num)
    linarith
  · have hc : ((2 * r * s : ℕ) : ℝ) ≤ 2 * p := by push_cast; linarith
    have : k ^ 2 * ((2 * r * s : ℕ) : ℝ) ≤ k ^ 2 * (2 * p) :=
      mul_le_mul_of_nonneg_left hc p2.le
    linarith

/-- `(3 N^b)^n = 3^n N^{bn}`. -/
theorem csmp2_three_pow {N : ℝ} (hN : 0 < N) (b : ℝ) (n : ℕ) :
    (3 * N ^ b) ^ n = 3 ^ n * N ^ (b * n) := by
  rw [mul_pow, ← Real.rpow_natCast (N ^ b), ← Real.rpow_mul hN.le]

open Classical in
/-- Paper: c:row-independence, Type II. Let `α ∈ ℝ^r` satisfy a Liouville bound
`c_L ≤ ‖k·α‖ ‖k‖^r` and `K ≥ 10^6 (r+1)(s+1)^3 4^s`. For `N ≥ N₀` and `M ≥ N^{K^{11}}`, all
but `M² N^{−10K}` of the multiplier pairs `m_i = B_m + n_i`, `(n₁, n₂) ∈ [0, M)²`, have the
following property: in every interval `[A₀, A₀ + L)` with `L ≥ N^{K^{11}}` at most `L N^{−10K}`
integers `y` fail `‖∑_R f_R α_{c(R)} m_{i(R)}^{l(R)} y^{ρ(R)}‖ ≥ N^{−K⁴}` for some nonzero
integral array `f` through `N^{K²}` on the rows `ℬ_2`. -/
theorem csmp2_row_independence_typeII (r s K : ℕ) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) (α : Fin r → ℝ) {cL : ℝ} (hcL : 0 < cL)
    (hLiou : ∀ k : Fin r → ℤ, k ≠ 0 → cL ≤ circleNorm (∑ c, (k c : ℝ) * α c) * ‖k‖ ^ r) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ ((K : ℝ) ^ 11) ≤ M → ∀ Bm : ℤ,
      ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          ¬ ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
            (((Finset.range L).filter (fun n' : ℕ =>
              ¬ CSampRowIndep 2 r s (Finset.Icc 1 s) α (csmp2Mult Bm n) N K
                ((A₀ + n' : ℤ) : ℝ))).card : ℝ) ≤ L * N ^ (-(10 * (K : ℝ))))).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(10 * (K : ℝ))) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, hX0, hK1⟩ := csmp2_II_exp_facts hK
  set k : ℝ := (K : ℝ) with hk
  set X : ℝ := csmp2YX s K with hX
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast hK1
  obtain ⟨Ny, hy⟩ := csmp2_ystage r s K hs (a₁ := k ^ 10) f1 f2 f3 hK1 α
  obtain ⟨Nm1, hm1⟩ := csmp2_mstage r s hs α hcL hLiou (a := k ^ 10) (b := X) (Λ := k ^ 11)
    (by positivity) hX0 f4 f5
  obtain ⟨Nm0, hm0⟩ := csmp2_mstage r s hs α hcL hLiou (a := k ^ 4) (b := k ^ 2) (Λ := k ^ 11)
    (by positivity) (by positivity) f2 f6
  have ev := (eventually_ge_atTop Ny).and <| (eventually_ge_atTop Nm1).and <|
    (eventually_ge_atTop Nm0).and <| (eventually_ge_atTop (1 : ℝ)).and <|
    (csamp_ev_mul_le (20 * 3 ^ (2 * r * s)) f7).and <|
    (csamp_ev_mul_le (20 * 3 ^ (2 * r * s)) f8)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN M hM Bm => ?_⟩
  obtain ⟨hNy, hN1', hN0', hN1, e1, e0⟩ := hN₀ N hN
  have hN0 : 0 < N := by linarith
  set sq := (Finset.range M) ×ˢ (Finset.range M)
  have hsub : sq.filter (fun n =>
          ¬ ∀ L : ℕ, N ^ (k ^ 11) ≤ L → ∀ A₀ : ℤ,
            (((Finset.range L).filter (fun n' : ℕ =>
              ¬ CSampRowIndep 2 r s (Finset.Icc 1 s) α (csmp2Mult Bm n) N K
                ((A₀ + n' : ℤ) : ℝ))).card : ℝ) ≤ L * N ^ (-(10 * k))) ⊆
      sq.filter (fun n => ¬ RowNonresonance (csmp2Val s α (csmp2Mult Bm n)) (N ^ X)
          (N ^ (-(k ^ 10)))) ∪
        sq.filter (fun n => ¬ RowNonresonance (csmp2Val s α (csmp2Mult Bm n)) (N ^ (k ^ 2))
          (N ^ (-(k ^ 4)))) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    exact hn.2 (hy N hNy _ (hcon.1 hn.1) (hcon.2 hn.1))
  have hM1 := hm1 N hN1' M hM Bm
  have hM0 := hm0 N hN0' M hM Bm
  rw [csmp2_three_pow hN0] at hM1 hM0
  have hcnt := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
  have t1 : (3 : ℝ) ^ (2 * r * s) * N ^ (X * ((2 * r * s : ℕ) : ℝ)) *
      (10 * (M : ℝ) ^ 2 * N ^ (-(k ^ 10))) =
      (M : ℝ) ^ 2 * (20 * 3 ^ (2 * r * s) * N ^ (X * ((2 * r * s : ℕ) : ℝ) - k ^ 10)) / 2 := by
    rw [Real.rpow_sub hN0, Real.rpow_neg hN0.le]; field_simp; ring
  have t0 : (3 : ℝ) ^ (2 * r * s) * N ^ (k ^ 2 * ((2 * r * s : ℕ) : ℝ)) *
      (10 * (M : ℝ) ^ 2 * N ^ (-(k ^ 4))) =
      (M : ℝ) ^ 2 * (20 * 3 ^ (2 * r * s) * N ^ (k ^ 2 * ((2 * r * s : ℕ) : ℝ) - k ^ 4)) / 2 := by
    rw [Real.rpow_sub hN0, Real.rpow_neg hN0.le]; field_simp; ring
  rw [t1] at hM1
  rw [t0] at hM0
  have u1 := mul_le_mul_of_nonneg_left e1 hM2
  have u0 := mul_le_mul_of_nonneg_left e0 hM2
  calc _ ≤ ((sq.filter (fun n => ¬ RowNonresonance (csmp2Val s α (csmp2Mult Bm n)) (N ^ X)
          (N ^ (-(k ^ 10))))).card : ℝ) +
        ((sq.filter (fun n => ¬ RowNonresonance (csmp2Val s α (csmp2Mult Bm n)) (N ^ (k ^ 2))
          (N ^ (-(k ^ 4))))).card : ℝ) := by
          exact (Nat.cast_le.mpr hcnt).trans (Nat.cast_add _ _).le
    _ ≤ _ := by linarith

open Classical in
/-- Paper: c:row-independence, Type II, for the Pisot row `α = (β, …, β^{d−1})`
(`r = d − 1`, Table `c:row-parameter-table`; the Liouville input is `calg_liouville`). -/
theorem csmp2_row_independence_typeII_pisot (β : ℝ) [Fact (IsIntegral ℤ β)] (s K : ℕ)
    (hs : 1 ≤ s) (hK : 10 ^ 6 * (dimP β - 1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ ((K : ℝ) ^ 11) ≤ M → ∀ Bm : ℤ,
      ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          ¬ ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
            (((Finset.range L).filter (fun n' : ℕ =>
              ¬ CSampRowIndep 2 (dimP β - 1) s (Finset.Icc 1 s) (fun c => β ^ ((c : ℕ) + 1))
                (csmp2Mult Bm n) N K ((A₀ + n' : ℤ) : ℝ))).card : ℝ) ≤
              L * N ^ (-(10 * (K : ℝ))))).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(10 * (K : ℝ))) := by
  obtain ⟨cL, hcL, hL⟩ := calg_liouville (β := β)
  refine csmp2_row_independence_typeII (dimP β - 1) s K hs hK _ hcL fun k hk => ?_
  have h := hL k hk
  rw [circleNorm_eq_abs_sub_round]
  exact h

end GelfondSarnak.PisotNumeration
