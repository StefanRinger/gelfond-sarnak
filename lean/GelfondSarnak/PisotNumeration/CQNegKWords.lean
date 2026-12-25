import GelfondSarnak.PisotNumeration.CQNegKWit

/-!
# The explicit witnesses of `c:quadratic-cube`

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "For `a ≥ 2`, use the two
witnesses `t = 1` and `t = a + β`; for `a = 1`, use `t = 3` and `t = 2 + β`." The second
reading sees the conjugate `t'`. With `β² = aβ + 1` the legal words are the words with digits
`≤ a` in which every digit `a` is followed by `0`.

| `a` | `t` | first reading | `t'` | second reading | cost |
|---|---|---|---|---|---|
| `≥ 2` | `1` | `1 → 2` | `1` | `1 → 2` | `2` |
| `≥ 2` | `a+β` | `1a00→20(a−1)1` (`β^{−2}`) | `a+γ` | `(a−1)(a−1)1→10(a−2)1` (`β^{−2}`) | `2−a` |
| `1` | `3` | `10001 → 10101` (`β^{−2}`) | `3` | the same | `2` |
| `1` | `2 + β` | `10100 → 100001` (`β^{−2}`) | `3 − β` | `10100 → 101001` (`β^{−4}`) | `1` |

In both cases the two costs differ by `a` (`cqnk_witnesses`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable (q : CQuadData)

/-! ### Legal words for `β² = aβ + 1` -/

theorem cqnk_root (hq : q.σ = -1) : q.β ^ 2 = q.a * q.β + 1 := by
  have := q.sq_eq; rw [hq] at this; push_cast at this; linarith

theorem cqnk_leg_lt (hq : q.σ = -1) {d : ℕ} (hd : (d : ℝ) + 1 ≤ q.a) {w : List ℕ}
    (hw : Legal q.β w) : Legal q.β (d :: w) := by
  obtain ⟨-, haβ, -, -, -⟩ := q.neg_range hq
  unfold Legal at hw ⊢
  refine ⟨by linarith, ?_⟩
  have : capStep q.β 1 d = 1 := by unfold capStep; rw [min_eq_left (by linarith)]
  rw [this]; exact hw

theorem cqnk_leg_cap (hq : q.σ = -1) {d : ℕ} (hd : (d : ℝ) ≤ q.a) :
    (d : ℝ) < q.β * 1 ∧ 0 < q.β * capStep q.β 1 d ∧ capStep q.β (capStep q.β 1 d) 0 = 1 := by
  obtain ⟨-, haβ, -, -, -⟩ := q.neg_range hq
  have hβ := q.one_lt
  have hr := cqnk_root q hq
  have hc : 1 / q.β ≤ capStep q.β 1 d := by
    unfold capStep
    refine le_min ?_ ?_
    · rw [div_le_one (by linarith)]; linarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  have hc' : 1 ≤ q.β * capStep q.β 1 d := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ q.β)
    rwa [mul_one_div_cancel (by linarith)] at this
  refine ⟨by linarith, by linarith, ?_⟩
  unfold capStep
  rw [Nat.cast_zero, sub_zero, min_eq_left]
  unfold capStep at hc'
  exact hc'

theorem cqnk_leg_a0 (hq : q.σ = -1) {d : ℕ} (hd : (d : ℝ) ≤ q.a) {w : List ℕ}
    (hw : Legal q.β w) : Legal q.β (d :: 0 :: w) := by
  obtain ⟨h1, h2, h3⟩ := cqnk_leg_cap q hq hd
  unfold Legal at hw ⊢
  refine ⟨h1, ?_, ?_⟩
  · simpa using h2
  · rw [h3]; exact hw

theorem cqnk_leg_one (hq : q.σ = -1) {d : ℕ} (hd : (d : ℝ) ≤ q.a) : Legal q.β [d] :=
  ⟨(cqnk_leg_cap q hq hd).1, trivial⟩

theorem cqnk_leg_nil : Legal q.β [] := trivial

/-! ### The integer vectors -/

/-- The integer vector `m + kβ` (power-basis coordinates `(m, k)`). -/
def cqnkIV (m k : ℤ) : Fin (dimP q.β) → ℤ := fun i => if i = cqnI0 q then m else k

theorem cqnk_IV_phys (m k : ℤ) :
    phys q.β (fun i => (cqnkIV q m k i : ℝ)) = m + k * q.β := by
  rw [cqn_phys]; simp [cqnkIV, (cqn_ne q).symm]

theorem cqnk_IV_C (m k : ℤ) : cqnC q (fun i => (cqnkIV q m k i : ℝ)) = m + k * q.γ := by
  unfold cqnC; simp [cqnkIV, (cqn_ne q).symm]

theorem cqnk_zpow (n : ℕ) {X h : ℝ} (hX : X * q.β ^ n = h) : X = h * q.β ^ (-(n : ℤ)) := by
  have := q.beta_pos.ne'
  rw [zpow_neg, zpow_natCast, ← hX]; field_simp

/-! ### The witnesses -/

set_option maxHeartbeats 1000000 in
/-- Paper: c:quadratic-cube (the witnesses). There are centre points with paired changes
whose costs differ by `a`. -/
theorem cqnk_witnesses (hq : q.σ = -1) {J₀ : ℕ} {am : Fin (dimP q.β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP q.β) → ℤ} (hmark : CCubeKMarker q.β J₀ am ε c₀) (hε : 0 < ε) :
    ∃ (z₁ z₂ : CTorV q.β) (c₁ c₂ : ℤ), CQNegKPair q z₁ c₁ ∧ CQNegKPair q z₂ c₂ ∧
      c₁ - c₂ = q.a := by
  have hr := cqnk_root q hq
  have hγ : q.γ = q.a - q.β := rfl
  obtain ⟨ha1, -, -, -, -⟩ := q.neg_range hq
  have hβ0 := q.beta_pos.ne'
  by_cases ha : q.a = 1
  · -- the golden ratio
    have haR : (q.a : ℝ) = 1 := by exact_mod_cast ha
    rw [haR] at hr
    have hl1 := cqnk_leg_a0 q hq (d := 1) (by rw [haR]; norm_num)
      (cqnk_leg_lt q hq (d := 0) (by rw [haR]; norm_num) (cqnk_leg_lt q hq (d := 0)
        (by rw [haR]; norm_num) (cqnk_leg_one q hq (d := 1) (by rw [haR]; norm_num))))
    have hl1' := cqnk_leg_a0 q hq (d := 1) (by rw [haR]; norm_num)
      (cqnk_leg_a0 q hq (d := 1) (by rw [haR]; norm_num) (cqnk_leg_one q hq (d := 1)
        (by rw [haR]; norm_num)))
    have hl2 := cqnk_leg_a0 q hq (d := 1) (by rw [haR]; norm_num)
      (cqnk_leg_a0 q hq (d := 1) (by rw [haR]; norm_num) (cqnk_leg_one q hq (d := 0)
        (by rw [haR]; norm_num)))
    have hl2' := cqnk_leg_a0 q hq (d := 1) (by rw [haR]; norm_num)
      (cqnk_leg_lt q hq (d := 0) (by rw [haR]; norm_num) (cqnk_leg_lt q hq (d := 0)
        (by rw [haR]; norm_num) (cqnk_leg_lt q hq (d := 0) (by rw [haR]; norm_num)
          (cqnk_leg_one q hq (d := 1) (by rw [haR]; norm_num)))))
    have hl3 := cqnk_leg_a0 q hq (d := 1) (by rw [haR]; norm_num)
      (cqnk_leg_a0 q hq (d := 1) (by rw [haR]; norm_num) (cqnk_leg_lt q hq (d := 0)
        (by rw [haR]; norm_num) (cqnk_leg_one q hq (d := 1) (by rw [haR]; norm_num))))
    -- t = 3
    obtain ⟨z₁, hz₁⟩ := cqnk_witness q hq hmark hε (cqnkIV q 3 0) (E₁ := -(2 : ℕ))
      (E₂ := -(2 : ℕ)) hl1 hl1' hl1 hl1'
      (by rw [cqnk_IV_C]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (-(q.β ^ 2 + q.β - 1)) * hr)
      (by rw [cqnk_IV_C]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (-(q.β ^ 2 + q.β - 1)) * hr)
      (by rw [cqnk_IV_phys]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (-(q.β ^ 2 + q.β - 1)) * hr)
      (by rw [cqnk_IV_phys]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (-(q.β ^ 2 + q.β - 1)) * hr)
    -- t = 2 + β
    obtain ⟨z₂, hz₂⟩ := cqnk_witness q hq hmark hε (cqnkIV q 3 (-1)) (E₁ := -(2 : ℕ))
      (E₂ := -(4 : ℕ)) hl2 hl2' hl2 hl3
      (by rw [cqnk_IV_C, hγ, haR]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (-q.β ^ 2) * hr)
      (by rw [cqnk_IV_C, hγ, haR]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (-q.β ^ 3 - q.β ^ 2 - q.β + 1) * hr)
      (by rw [cqnk_IV_phys]; refine cqnk_zpow q 4 ?_; simp [hornerR]
          linear_combination (-q.β ^ 2 * (q.β - 1)) * hr)
      (by rw [cqnk_IV_phys]; refine cqnk_zpow q 4 ?_; simp [hornerR]
          linear_combination (-2 * q.β ^ 3 + 2 * q.β ^ 2 - q.β + 1) * hr)
    refine ⟨z₁, z₂, _, _, hz₁, hz₂, ?_⟩
    rw [ha]; norm_num
  · -- `a ≥ 2`
    obtain ⟨n, hn⟩ : ∃ n : ℕ, q.a = n + 2 := ⟨(q.a - 2).toNat, by omega⟩
    have haR : (q.a : ℝ) = n + 2 := by exact_mod_cast hn
    rw [haR] at hr
    have hd : ∀ d : ℕ, d ≤ n + 2 → (d : ℝ) ≤ q.a := fun d hd => by
      rw [haR]; exact_mod_cast hd
    have hd' : ∀ d : ℕ, d + 1 ≤ n + 2 → (d : ℝ) + 1 ≤ q.a := fun d hd => by
      rw [haR]; exact_mod_cast hd
    have hw1 := cqnk_leg_one q hq (d := 1) (hd 1 (by omega))
    have hw2 := cqnk_leg_one q hq (d := 2) (hd 2 (by omega))
    have hl1 := cqnk_leg_lt q hq (d := 1) (hd' 1 (by omega))
      (cqnk_leg_a0 q hq (d := n + 2) (hd _ le_rfl) (cqnk_leg_one q hq (d := 0) (hd 0 (by omega))))
    have hl1' := cqnk_leg_a0 q hq (d := 2) (hd 2 (by omega))
      (cqnk_leg_lt q hq (d := n + 1) (hd' _ le_rfl) hw1)
    have hl2 := cqnk_leg_lt q hq (d := n + 1) (hd' _ le_rfl)
      (cqnk_leg_lt q hq (d := n + 1) (hd' _ le_rfl) hw1)
    have hl2' := cqnk_leg_a0 q hq (d := 1) (hd 1 (by omega))
      (cqnk_leg_lt q hq (d := n) (hd' n (by omega)) hw1)
    -- t = 1
    obtain ⟨z₁, hz₁⟩ := cqnk_witness q hq hmark hε (cqnkIV q 1 0) (E₁ := 0) (E₂ := 0)
      hw1 hw2 hw1 hw2
      (by rw [cqnk_IV_C]; simp [hornerR]) (by rw [cqnk_IV_C]; simp [hornerR]; norm_num)
      (by rw [cqnk_IV_phys]; simp [hornerR]) (by rw [cqnk_IV_phys]; simp [hornerR]; norm_num)
    -- t = a + β
    obtain ⟨z₂, hz₂⟩ := cqnk_witness q hq hmark hε (cqnkIV q (2 * (n + 2)) (-1))
      (E₁ := -(2 : ℕ)) (E₂ := -(2 : ℕ)) hl1 hl1' hl2 hl2'
      (by rw [cqnk_IV_C, hγ, haR]; refine cqnk_zpow q 2 ?_; simp [hornerR]; ring)
      (by rw [cqnk_IV_C, hγ, haR]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (1 - q.β) * hr)
      (by rw [cqnk_IV_phys]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (1 - q.β) * hr)
      (by rw [cqnk_IV_phys]; refine cqnk_zpow q 2 ?_; simp [hornerR]
          linear_combination (1 - 2 * q.β) * hr)
    refine ⟨z₁, z₂, _, _, hz₁, hz₂, ?_⟩
    rw [hn]; simp; ring

end GelfondSarnak.PisotNumeration
