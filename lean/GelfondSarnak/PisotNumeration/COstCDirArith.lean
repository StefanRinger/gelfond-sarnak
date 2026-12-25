import GelfondSarnak.PisotNumeration.COstCDirCount
import GelfondSarnak.PisotNumeration.COstMain

/-!
# Ostrowski arithmetic for c:ostrowski-directions

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-directions`:
* `costc_first_spec`: `h_r` is positive with `q_{h_r - 1} < Q^r ≤ q_{h_r}`;
* `costc_dZ_ratio_ge`: "For `0 < |m| ≤ 2 q_h Δ`, `‖m q_{h−1}/q_h‖ ≫ 1/|m|`. Indeed apply the second
  bound in c:ostrowski-dual to `(m, −z)`, with `z` the nearest integer to `m q_{h−1}/q_h`";
* `costc_card_range_mul`: `n ↦ n q_{h-1} mod q_h` permutes `[0, q_h)` (coprimality);
* `costc_card_range_fract_lt`: at most `ℓG + 1` of the points `m/G`, `m < G`, lie in an arc of
  length `ℓ`;
* `costc_cell_of_box`, `costc_box_of_cell`: the square `‖L_h x‖ ≤ Δ/2` is covered by the arcs of
  length `2Δ/q_h` at `n/q_h` with `‖n q_{h−1}/q_h‖ ≤ Δ`, and contains the arcs of length
  `Δ/(2q_h)` at `n/q_h` with `‖n q_{h−1}/q_h‖ ≤ Δ/4`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot Matrix

noncomputable section

variable {a : ℕ → ℕ} {A : ℕ}

/-- `h = costcFirst a X` is `j + 1` with `q_j < X ≤ q_{j+1}` when `X > 1`. -/
theorem costc_first_spec (hb : Bounded a A) {X : ℝ} (hX : 1 < X) :
    ∃ j, costcFirst a X = j + 1 ∧ X ≤ q a (j + 1) ∧ (q a j : ℝ) < X := by
  classical
  have hex : ∃ h, X ≤ (q a h : ℝ) := by
    refine ⟨⌈X⌉₊, (Nat.le_ceil X).trans ?_⟩
    exact_mod_cast cost_q_ge hb _
  have hdef : costcFirst a X = Nat.find hex := by
    unfold costcFirst; rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hspec
    simp [q] at hspec
    linarith
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨j, by rw [hdef, hj], by rw [← hj]; exact hspec, ?_⟩
  have := Nat.find_min hex (show j < Nat.find hex by omega)
  push Not at this
  exact this

/-- `‖m q_{h−1}/q_h‖ ≥ c_A/|m|` for `0 < |m| < q_h`. -/
theorem costc_dZ_ratio_ge (hb : Bounded a A) (h : ℕ) (m : ℤ) (hm0 : m ≠ 0)
    (hmq : |(m : ℝ)| < q a h) :
    (1 / (8 * ((A : ℝ) + 1))) / |(m : ℝ)| ≤ dZ (m * qPrev a h / q a h) := by
  have hq := cost_q_pos_real hb h
  have hqp : (qPrev a h : ℝ) ≤ q a h := by exact_mod_cast cost_qPrev_le hb h
  set y : ℝ := m * qPrev a h / q a h with hy
  set z : ℤ := round y with hz
  have hyz : |y - z| ≤ 1 / 2 := abs_sub_round y
  have hy_le : |y| ≤ |(m : ℝ)| := by
    rw [hy, abs_div, abs_mul, abs_of_pos hq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (qPrev a h))]
    rw [div_le_iff₀ hq]
    exact mul_le_mul_of_nonneg_left hqp (abs_nonneg _)
  have hz_le : |(z : ℝ)| ≤ |(m : ℝ)| := by
    have h1 : |(z : ℝ)| < |(m : ℝ)| + 1 := by
      have := abs_sub_abs_le_abs_sub (z : ℝ) y
      rw [abs_sub_comm] at this
      linarith
    have h2 : |z| < |m| + 1 := by
      have : ((|z| : ℤ) : ℝ) < ((|m| + 1 : ℤ) : ℝ) := by push_cast; exact h1
      exact_mod_cast this
    have h3 : |z| ≤ |m| := by omega
    have : ((|z| : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h3
    simpa using this
  set k : Fin 2 → ℤ := ![m, -z] with hk
  have hk0 : k ≠ 0 := by
    intro h0; apply hm0; have := congrFun h0 0; simpa [hk] using this
  have hknorm : ‖k‖ ≤ |(m : ℝ)| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    fin_cases i
    · simp [hk, Int.norm_eq_abs]
    · simp [hk, Int.norm_eq_abs]; exact hz_le
  have hk1 := cost_norm_ge_one hk0
  have hkq : ‖k‖ < q a h := lt_of_le_of_lt hknorm hmq
  obtain ⟨_, _, h3⟩ := cost_dual hb h k hk0 hkq
  rw [cost_dot_l] at h3
  have hkval : ((k 0 * qPrev a h + k 1 * q a h : ℤ) : ℝ) = (m * qPrev a h - z * q a h : ℝ) := by
    simp [hk]; ring
  rw [hkval] at h3
  have hdz : dZ y = |(m * qPrev a h - z * q a h : ℝ)| / q a h := by
    unfold dZ
    rw [← hz, eq_div_iff hq.ne', ← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
    congr 1
    rw [hy]; field_simp
  rw [hdz, le_div_iff₀ hq]
  have hc : (0 : ℝ) < 1 / (8 * ((A : ℝ) + 1)) := by positivity
  calc 1 / (8 * ((A : ℝ) + 1)) / |(m : ℝ)| * q a h ≤ 1 / (8 * ((A : ℝ) + 1)) * q a h / ‖k‖ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
        have : (0 : ℝ) ≤ 1 / (8 * ((A : ℝ) + 1)) * q a h := by positivity
        nlinarith
    _ ≤ _ := h3

/-- Multiplication by a unit modulo `q` permutes `[0, q)`. -/
theorem costc_card_range_mul {q q' : ℕ} (hcop : Nat.Coprime q' q) (P : ℕ → Prop)
    [DecidablePred P] :
    ((range q).filter (fun n => P (n * q' % q))).card = ((range q).filter P).card := by
  classical
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  set f : ℕ → ℕ := fun n => n * q' % q with hf
  have hinj : Set.InjOn f (range q : Set ℕ) := by
    intro n hn n' hn' he
    simp only [coe_range, Set.mem_Iio] at hn hn'
    have h1 : n * q' ≡ n' * q' [MOD q] := he
    have h2 : n ≡ n' [MOD q] := Nat.ModEq.cancel_right_of_coprime
      (by rw [Nat.gcd_comm]; exact hcop) h1
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at h2
  have himg : (range q).image f = range q := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (Nat.mod_lt _ hq)
    · rw [Finset.card_image_of_injOn hinj]
  have e1 : ((range q).filter P) = ((range q).filter (fun n => P (f n))).image f := by
    conv_lhs => rw [← himg]
    rw [Finset.filter_image]
  rw [e1, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]

/-- A `1`-periodic predicate takes the same count on `n q'/q + c` and `m/q + c`. -/
theorem costc_card_range_mul_real {q q' : ℕ} (hcop : Nat.Coprime q' q) (F : ℝ → Prop)
    [DecidablePred F] (hF : ∀ (y : ℝ) (z : ℤ), F (y + z) ↔ F y) (c : ℝ) :
    ((range q).filter (fun n : ℕ => F ((n : ℝ) * q' / q + c))).card =
      ((range q).filter (fun m : ℕ => F ((m : ℝ) / q + c))).card := by
  classical
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  rw [← costc_card_range_mul hcop (fun m : ℕ => F ((m : ℝ) / q + c))]
  refine Finset.card_bij (fun n _ => n) (fun n hn => ?_) (fun _ _ _ _ h => h) (fun n hn => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    have hqr : (q : ℝ) ≠ 0 := by positivity
    have e : (n : ℝ) * q' / q + c = (((n * q' % q : ℕ) : ℝ) / q + c) + (((n * q' / q : ℕ) : ℤ) : ℝ) := by
      have := Nat.mod_add_div (n * q') q
      have h' : ((n * q' : ℕ) : ℝ) = ((n * q' % q : ℕ) : ℝ) + q * ((n * q' / q : ℕ) : ℝ) := by
        exact_mod_cast this.symm
      rw [Nat.cast_mul] at h'
      rw [Int.cast_natCast]
      have hqr : (q : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    rw [e, hF] at h2
    exact h2
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    refine ⟨n, Finset.mem_filter.2 ⟨h1, ?_⟩, rfl⟩
    have e : (n : ℝ) * q' / q + c = (((n * q' % q : ℕ) : ℝ) / q + c) + (((n * q' / q : ℕ) : ℤ) : ℝ) := by
      have := Nat.mod_add_div (n * q') q
      have h' : ((n * q' : ℕ) : ℝ) = ((n * q' % q : ℕ) : ℝ) + q * ((n * q' / q : ℕ) : ℝ) := by
        exact_mod_cast this.symm
      rw [Nat.cast_mul] at h'
      rw [Int.cast_natCast]
      have hqr : (q : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    rw [e, hF]
    exact h2

/-- At most `ℓG + 1` of the points `m/G`, `m < G`, lie in an arc of length `ℓ`. -/
theorem costc_card_range_fract_lt {G : ℕ} (hG : 0 < G) (b ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (((range G).filter (fun m : ℕ => Int.fract ((m : ℝ) / G - b) < ℓ)).card : ℝ) ≤ ℓ * G + 1 := by
  classical
  have h := costc_card_fract_lt hG b ℓ hℓ
  have e : ((range G).filter (fun m : ℕ => Int.fract ((m : ℝ) / G - b) < ℓ)).card =
      ((univ : Finset (Fin G)).filter
        (fun m : Fin G => Int.fract (((m : ℕ) : ℝ) / G - b) < ℓ)).card := by
    refine Finset.card_bij' (fun m hm => ⟨m, Finset.mem_range.1 (Finset.mem_filter.1 hm).1⟩)
      (fun m _ => (m : ℕ)) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hm).2⟩
    · intro m hm
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 m.2, (Finset.mem_filter.1 hm).2⟩
    · intro m hm; rfl
    · intro m hm; rfl
  rw [e]; exact h

/-- The square `‖q_h x‖, ‖q_{h−1} x‖ ≤ Δ/2` lies in the arc of length `2Δ/q_h` at `n/q_h`,
`n` the nearest integer to `q_h x`, and `‖n q_{h−1}/q_h‖ ≤ Δ`. -/
theorem costc_cell_of_box {qh qp : ℝ} (hqh : 1 ≤ qh) (hqp0 : 0 ≤ qp) (hqp : qp ≤ qh) {Δ x : ℝ}
    (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 2) (h1 : dZ (qh * x) ≤ Δ / 2) (h2 : dZ (qp * x) ≤ Δ / 2) :
    dZ ((round (qh * x) : ℝ) * qp / qh) ≤ Δ ∧
      Int.fract (x - ((round (qh * x) : ℝ) / qh - Δ / qh)) < 2 * Δ / qh := by
  have hq0 : 0 < qh := by linarith
  set n : ℤ := round (qh * x) with hn
  set s := x - (n : ℝ) / qh with hs
  have hs1 : |qh * s| ≤ Δ / 2 := by
    have : qh * s = qh * x - n := by rw [hs]; field_simp
    rw [this]; exact h1
  have hs2 : |s| ≤ Δ / (2 * qh) := by
    rw [abs_mul, abs_of_pos hq0] at hs1
    rw [le_div_iff₀ (by positivity)]; linarith
  constructor
  · have e : (n : ℝ) * qp / qh = qp * x + (-(qp * s)) := by rw [hs]; field_simp; ring
    rw [e]
    refine (dZ_add_le _ _).trans ?_
    rw [dZ_neg]
    have : dZ (qp * s) ≤ |qp * s| := by simpa using dZ_le (qp * s) 0
    have h3 : |qp * s| ≤ Δ / 2 := by
      rw [abs_mul, abs_of_nonneg hqp0]
      calc qp * |s| ≤ qh * |s| := mul_le_mul_of_nonneg_right hqp (abs_nonneg _)
        _ ≤ qh * (Δ / (2 * qh)) := mul_le_mul_of_nonneg_left hs2 hq0.le
        _ = Δ / 2 := by field_simp
    linarith
  · have hfr : Int.fract (x - ((n : ℝ) / qh - Δ / qh)) = s + Δ / qh := by
      rw [Int.fract_eq_iff]
      have hb := abs_le.1 hs2
      have hΔq : Δ / (2 * qh) = (Δ / qh) / 2 := by field_simp
      have hΔq1 : Δ / qh ≤ 1 / 2 := by
        rw [div_le_iff₀ hq0]; nlinarith
      refine ⟨by linarith, by linarith, 0, ?_⟩
      rw [hs]; push_cast; ring
    rw [hfr]
    have hb := (abs_le.1 hs2).2
    have : Δ / (2 * qh) < Δ / qh := by
      apply div_lt_div_of_pos_left hΔ0 hq0; linarith
    have e2 : 2 * Δ / qh = Δ / qh + Δ / qh := by ring
    linarith

/-- The arc of length `Δ/(2q_h)` centred at `n/q_h`, `‖n q_{h−1}/q_h‖ ≤ Δ/4`, lies in the square
`‖q_h x‖, ‖q_{h−1} x‖ ≤ Δ/2`. -/
theorem costc_box_of_cell {qh qp : ℕ} (hqh : 1 ≤ qh) (hqp : qp ≤ qh) {Δ x : ℝ}
    (hΔ0 : 0 < Δ) (n : ℤ) (hn : dZ ((n : ℝ) * qp / qh) ≤ Δ / 4)
    (hx : Int.fract (x - ((n : ℝ) / qh - Δ / (4 * qh))) < Δ / (2 * qh)) :
    dZ ((qh : ℝ) * x) ≤ Δ / 2 ∧ dZ ((qp : ℝ) * x) ≤ Δ / 2 := by
  have hq0 : (0 : ℝ) < qh := by exact_mod_cast hqh
  have hqpr : (qp : ℝ) ≤ qh := by exact_mod_cast hqp
  set u := Int.fract (x - ((n : ℝ) / qh - Δ / (4 * qh))) with hu
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  set z := ⌊x - ((n : ℝ) / qh - Δ / (4 * qh))⌋ with hz
  set t := u - Δ / (4 * qh) with ht
  have hxt : x = (n : ℝ) / qh + t + z := by
    rw [ht, hu, Int.fract]; ring
  have htb : |t| ≤ Δ / (4 * qh) := by
    rw [abs_le]; constructor
    · linarith
    · have : Δ / (2 * qh) = 2 * (Δ / (4 * qh)) := by field_simp; ring
      linarith
  have hdz_t : ∀ c : ℝ, 0 ≤ c → dZ (c * t) ≤ c * (Δ / (4 * qh)) := by
    intro c hc
    have : dZ (c * t) ≤ |c * t| := by simpa using dZ_le (c * t) 0
    rw [abs_mul, abs_of_nonneg hc] at this
    exact this.trans (mul_le_mul_of_nonneg_left htb hc)
  have hqhΔ : (qh : ℝ) * (Δ / (4 * qh)) = Δ / 4 := by field_simp
  constructor
  · have e : (qh : ℝ) * x = qh * t + ((n + qh * z : ℤ) : ℝ) := by
      rw [hxt]; push_cast; field_simp; ring
    rw [e, dZ_add_int]
    have := hdz_t qh hq0.le
    linarith
  · have e : (qp : ℝ) * x = ((n : ℝ) * qp / qh + qp * t) + ((qp * z : ℤ) : ℝ) := by
      rw [hxt]; push_cast; field_simp
    rw [e, dZ_add_int]
    refine (dZ_add_le _ _).trans ?_
    have h1 := hdz_t qp (Nat.cast_nonneg _)
    have h2 : (qp : ℝ) * (Δ / (4 * qh)) ≤ Δ / 4 := by
      rw [← hqhΔ]; exact mul_le_mul_of_nonneg_right hqpr (by positivity)
    linarith

end

end GelfondSarnak.PisotNumeration.COst
