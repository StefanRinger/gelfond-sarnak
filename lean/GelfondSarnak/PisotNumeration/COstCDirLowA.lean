import GelfondSarnak.PisotNumeration.COstCDirHigh

/-!
# c:ostrowski-directions: the low-height slopes, box mass and the spacing count

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-directions`, case `2 ≤ r < 100`:
"compare `p L_h v_i` with `L_h x` for Haar `x` … This proves … mass `≫ Δ^{dim w}` for a centred
box of side `Δ` under `p w`. … For `i = g` … The integers `n` with `|q_h x − n| ≤ Δ` lie in an
interval of length at most `2 q_h Δ` and must satisfy `‖n q_{h−1}/q_h‖ ≤ 2Δ`. … Spacing therefore
leaves `O(1 + q_h Δ²)` candidates. Each inverse interval has length at most `2Δ/q_h`."

Here the comparison with Haar measure is done directly with the one-dimensional discrepancy of
`p v_i` on the `O(q_h)` arcs making up the inverse image of the square.

* `costc_card_gap`: integers in an interval of length `L` with mutual gaps `≥ γ` number at most
  `L/γ + 1`;
* `costc_low_lower`: the centred square has mass `≥ Δ²/16`;
* `costc_low_upper_g`: an arc of length `Δ` for `p v_g` inside the square (`i = g`) has mass
  `≤ c^{-1}(5Δ³ + 10Δ/q_h)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

/-- Integers in `[lo, hi]` with mutual gaps `≥ γ` number at most `(hi − lo)/γ + 1`. -/
theorem costc_card_gap (S : Finset ℤ) (lo hi : ℤ) (hlh : lo ≤ hi)
    (hS : ∀ n ∈ S, lo ≤ n ∧ n ≤ hi) {γ : ℝ}
    (hγ : 0 < γ) (hgap : ∀ n ∈ S, ∀ n' ∈ S, n < n' → γ ≤ ((n' - n : ℤ) : ℝ)) :
    (S.card : ℝ) ≤ ((hi - lo : ℤ) : ℝ) / γ + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ ((hi - lo : ℤ) : ℝ) / γ := by
      apply div_nonneg _ hγ.le; exact_mod_cast (by omega : (0 : ℤ) ≤ hi - lo)
    linarith
  · obtain ⟨n₁, hn₁⟩ := hne
    have hlohi : lo ≤ hi := (hS n₁ hn₁).1.trans (hS n₁ hn₁).2
    set f : ℤ → ℕ := fun n => ⌊((n - lo : ℤ) : ℝ) / γ⌋₊ with hf
    have hmaps : ∀ n ∈ S, f n ∈ range (⌊((hi - lo : ℤ) : ℝ) / γ⌋₊ + 1) := by
      intro n hn
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_right _ hγ.le
      have := (hS n hn).2
      exact_mod_cast (by omega : n - lo ≤ hi - lo)
    have hinj : Set.InjOn f (S : Set ℤ) := by
      intro n hn n' hn' he
      by_contra hne
      have key : ∀ m ∈ S, ∀ m' ∈ S, m < m' → f m = f m' → False := by
        intro m hm m' hm' hlt hfe
        have hg := hgap m hm m' hm' hlt
        have h1 : (0 : ℝ) ≤ ((m - lo : ℤ) : ℝ) / γ := by
          have := (hS m hm).1
          apply div_nonneg _ hγ.le; exact_mod_cast (by omega : (0 : ℤ) ≤ m - lo)
        have h2 : (0 : ℝ) ≤ ((m' - lo : ℤ) : ℝ) / γ := by
          have := (hS m' hm').1
          apply div_nonneg _ hγ.le; exact_mod_cast (by omega : (0 : ℤ) ≤ m' - lo)
        have hl1 := Nat.floor_le h1
        have hl2 := Nat.lt_floor_add_one (((m' - lo : ℤ) : ℝ) / γ)
        have hl3 := Nat.floor_le h2
        have hl4 := Nat.lt_floor_add_one (((m - lo : ℤ) : ℝ) / γ)
        simp only [hf] at hfe
        rw [hfe] at hl1 hl4
        have hdiff : ((m' - lo : ℤ) : ℝ) / γ - ((m - lo : ℤ) : ℝ) / γ < 1 := by linarith
        have : ((m' - lo : ℤ) : ℝ) / γ - ((m - lo : ℤ) : ℝ) / γ = ((m' - m : ℤ) : ℝ) / γ := by
          push_cast; ring
        rw [this, div_lt_one hγ] at hdiff
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact key n hn n' hn' hlt he
      · exact key n' hn' n hn hlt he.symm
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_range] at hcard
    have hfl := Nat.floor_le (show (0 : ℝ) ≤ ((hi - lo : ℤ) : ℝ) / γ by
      apply div_nonneg _ hγ.le; exact_mod_cast (by omega : (0 : ℤ) ≤ hi - lo))
    have : (S.card : ℝ) ≤ (⌊((hi - lo : ℤ) : ℝ) / γ⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith

/-- The arcs at `n/q_h`, `n < q_h`, of length `< 1/q_h` are disjoint. -/
theorem costc_arcs_disjoint {qh : ℕ} (hqh : 1 ≤ qh) {s ℓ x : ℝ} (hℓ : ℓ * qh < 1) {n n' : ℕ}
    (hn : n < qh) (hn' : n' < qh) (h1 : Int.fract (x - ((n : ℝ) / qh - s)) < ℓ)
    (h2 : Int.fract (x - ((n' : ℝ) / qh - s)) < ℓ) : n = n' := by
  have hq0 : (0 : ℝ) < qh := by exact_mod_cast hqh
  set u := Int.fract (x - ((n : ℝ) / qh - s))
  set u' := Int.fract (x - ((n' : ℝ) / qh - s))
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hu0' : 0 ≤ u' := Int.fract_nonneg _
  set z := ⌊x - ((n : ℝ) / qh - s)⌋
  set z' := ⌊x - ((n' : ℝ) / qh - s)⌋
  have e1 : x - ((n : ℝ) / qh - s) = u + z := (Int.fract_add_floor _).symm
  have e2 : x - ((n' : ℝ) / qh - s) = u' + z' := (Int.fract_add_floor _).symm
  have e3 : ((n' : ℤ) - n - qh * (z - z') : ℤ) = (qh : ℝ) * (u - u') := by
    push_cast
    have e4 : ((n' : ℝ) - n) / qh = (n' : ℝ) / qh - (n : ℝ) / qh := by ring
    have : ((n' : ℝ) - n) / qh = u - u' + (z - z') := by linarith
    field_simp at this
    linarith
  have hb : |(qh : ℝ) * (u - u')| < 1 := by
    rw [abs_mul, abs_of_pos hq0]
    have : |u - u'| < ℓ := by rw [abs_lt]; constructor <;> linarith
    nlinarith [abs_nonneg (u - u')]
  rw [← e3] at hb
  have hz : ((n' : ℤ) - n - qh * (z - z') : ℤ) = 0 := by
    have : |((n' : ℤ) - n - qh * (z - z') : ℤ)| < 1 := by exact_mod_cast hb
    exact Int.abs_lt_one_iff.1 this
  have hlt : |((n' : ℤ) - n : ℤ)| < qh := by rw [abs_lt]; constructor <;> omega
  have hmul : ((n' : ℤ) - n : ℤ) = qh * (z - z') := by linarith
  rw [hmul, abs_mul] at hlt
  have hzz : z - z' = 0 := by
    by_contra hne
    have : 1 ≤ |z - z'| := Int.one_le_abs hne
    have hq : |(qh : ℤ)| = qh := abs_of_nonneg (by positivity)
    rw [hq] at hlt
    nlinarith
  rw [hzz, mul_zero] at hmul
  omega

/-- Paper: c:ostrowski-directions. The centred square `‖L_h x‖ ≤ Δ/2` has mass `≥ Δ²/16`
under `x = p θ`, `p ∈ [P]`, given the discrepancy `ε` of `p θ` with `q_h ε ≤ Δ/4`. -/
theorem costc_low_lower {P qh qp : ℕ} (hP0 : 0 < P) (hqh : 1 ≤ qh) (hqp : qp ≤ qh)
    (hcop : Nat.Coprime qp qh) {Δ ε : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 100) (θ : ℝ)
    (hcnt : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |(((Finset.Icc 1 P).filter (fun p : ℕ => Int.fract ((p : ℝ) * θ - b) < ℓ)).card : ℝ) /
        P - ℓ| ≤ ε)
    (hε : qh * ε ≤ Δ / 4) :
    Δ ^ 2 / 16 * P ≤ (((Finset.Icc 1 P).filter (fun p : ℕ =>
      dZ ((qh : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2 ∧ dZ ((qp : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2)).card : ℝ) := by
  classical
  have hq0 : (0 : ℝ) < qh := by exact_mod_cast hqh
  have hq1 : (1 : ℝ) ≤ qh := by exact_mod_cast hqh
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  set N₀ := (range qh).filter (fun n : ℕ => dZ ((n : ℝ) * qp / qh) ≤ Δ / 4) with hN₀
  set S : ℕ → Finset ℕ := fun n => (Finset.Icc 1 P).filter (fun p : ℕ =>
    Int.fract ((p : ℝ) * θ - ((n : ℝ) / qh - Δ / (4 * qh))) < Δ / (2 * qh)) with hS
  -- the arcs lie in the square
  have hsub : N₀.biUnion S ⊆ (Finset.Icc 1 P).filter (fun p : ℕ =>
      dZ ((qh : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2 ∧ dZ ((qp : ℝ) * ((p : ℝ) * θ)) ≤ Δ / 2) := by
    intro p hp
    obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hpn
    have hnd := (Finset.mem_filter.1 hn).2
    exact Finset.mem_filter.2 ⟨hp1, costc_box_of_cell hqh hqp hΔ0 n (by rw [Int.cast_natCast]; exact hnd) (by rw [Int.cast_natCast]; exact hp2)⟩
  -- disjointness
  have hdisj : (N₀ : Set ℕ).PairwiseDisjoint S := by
    intro n hn n' hn' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    apply hne
    have hlt : n < qh := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
    have hlt' : n' < qh := Finset.mem_range.1 (Finset.mem_filter.1 hn').1
    refine costc_arcs_disjoint hqh (ℓ := Δ / (2 * qh)) ?_ hlt hlt' (Finset.mem_filter.1 hp).2
      (Finset.mem_filter.1 hp').2
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith
  have hcard := Nat.cast_le (α := ℝ) |>.2 (Finset.card_le_card hsub)
  rw [Finset.card_biUnion hdisj] at hcard
  push_cast at hcard
  -- each arc
  have harc : ∀ n ∈ N₀, P * (Δ / (2 * qh) - ε) ≤ ((S n).card : ℝ) := by
    intro n _
    have h := hcnt ((n : ℝ) / qh - Δ / (4 * qh)) (Δ / (2 * qh)) (by positivity) (by
      rw [div_le_one (by positivity)]; nlinarith)
    have hl := (abs_le.1 h).1
    rw [le_sub_iff_add_le, le_div_iff₀ hPr] at hl
    simp only [hS]
    nlinarith
  -- the number of arcs
  have hN₀card : qh * Δ / 4 ≤ (N₀.card : ℝ) := by
    have e := costc_card_range_mul_real hcop (fun y : ℝ => dZ y ≤ Δ / 4)
      (fun y z => by simp only [dZ_add_int]) 0
    simp only [add_zero] at e
    rw [hN₀, e]
    set M := ⌊(qh : ℝ) * Δ / 4⌋₊ with hM
    have hMq : M < qh := by
      have : (qh : ℝ) * Δ / 4 < qh := by nlinarith
      have h' := Nat.floor_le (show (0 : ℝ) ≤ qh * Δ / 4 by positivity)
      exact_mod_cast lt_of_le_of_lt h' this
    have hsub2 : range (M + 1) ⊆ (range qh).filter (fun m : ℕ => dZ ((m : ℝ) / qh) ≤ Δ / 4) := by
      intro m hm
      rw [Finset.mem_range] at hm
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      have hmM : (m : ℝ) ≤ qh * Δ / 4 := by
        have : m ≤ M := by omega
        exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
      calc dZ ((m : ℝ) / qh) ≤ |(m : ℝ) / qh - ((0 : ℤ) : ℝ)| := dZ_le _ 0
        _ = (m : ℝ) / qh := by simp; positivity
        _ ≤ Δ / 4 := by rw [div_le_iff₀ hq0]; linarith
    have := Nat.cast_le (α := ℝ) |>.2 (Finset.card_le_card hsub2)
    rw [Finset.card_range] at this
    push_cast at this
    have hfl := Nat.lt_floor_add_one ((qh : ℝ) * Δ / 4)
    linarith
  have hpos : 0 ≤ P * (Δ / (2 * qh) - ε) := by
    apply mul_nonneg hPr.le
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith
  calc Δ ^ 2 / 16 * P ≤ qh * Δ / 4 * (P * (Δ / (2 * qh) - ε)) := by
        have e : qh * Δ / 4 * (P * (Δ / (2 * qh) - ε)) = P * (Δ ^ 2 / 8 - Δ * (qh * ε) / 4) := by
          field_simp; ring
        rw [e]
        have : Δ * (qh * ε) ≤ Δ * (Δ / 4) := mul_le_mul_of_nonneg_left hε hΔ0.le
        nlinarith
    _ ≤ (N₀.card : ℝ) * (P * (Δ / (2 * qh) - ε)) := mul_le_mul_of_nonneg_right hN₀card hpos
    _ = ∑ _n ∈ N₀, P * (Δ / (2 * qh) - ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ N₀, ((S n).card : ℝ) := Finset.sum_le_sum harc
    _ ≤ _ := hcard

end

end GelfondSarnak.PisotNumeration.COst
