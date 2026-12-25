import GelfondSarnak.PisotNumeration.CXFtrFreq

/-!
# The deep negative reset failure

Paper, proof of Theorem `c:full-automata`, paragraphs "Finite data for the projected output"
("Also require a negative reset in `[h, h + w)` … At these terminal heights, rows through every
fixed required `H^B` satisfy `|λ| ≪ X^{−s+δ}H^B`, `X^s|λ| ≫ X^{.99δ}` … For the negative rows
first choose loss `δν log β/(100s)` in (c:negative-frequency) … fixed-gap trials and boundary
majorants give power-small failures on the original sample") and "Quantitative evaluation of the
tables" ("a deep negative terminal reset at depth `m ∈ [K, K + w)`").

On a dyadic block `[Y, 2Y)` and at a depth `K` with `Y^δ ≤ ρ^KY^s ≤ Y^{2δ}`, the band
`[K, K + w]` of negative places carries `⌊w/G⌋` box trials (`cxftr_band_count`, with loss
`δ' = δλ/(2s)`, `λ = −log ρ`). The phases `θ(P(n) + b)` are slowly varying:
`Y^{δ/2−1} ≤ |θ|Y^{s−1} ≤ C Y^{2δ−1}`, so the first-derivative test (`cterm_poly_KL`) bounds
each nonzero mode by `Y^{1−δ/2}/k₁`, and `3^T ≤ Y^{δ/4}` for `H = β^w ≤ Y^κ`.

* `cxftr_deep_holds : CXFtuDeepResetFail`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

/-- The depth window `Y^δ ≤ ρ^KY^s ≤ Y^{2δ}` in logarithms. -/
theorem cxftr_deep_logs {ρ Y δ : ℝ} {K s : ℕ} (hρ0 : 0 < ρ) (hY : 1 ≤ Y)
    (h1 : Y ^ δ ≤ ρ ^ K * Y ^ s) (h2 : ρ ^ K * Y ^ s ≤ Y ^ (2 * δ)) :
    δ * Real.log Y ≤ s * Real.log Y - (-Real.log ρ) * K ∧
      s * Real.log Y - (-Real.log ρ) * K ≤ 2 * δ * Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have e1 : Real.log (ρ ^ K * Y ^ s) = s * Real.log Y - (-Real.log ρ) * K := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
  have l1 := Real.log_le_log (by positivity) h1
  have l2 := Real.log_le_log (by positivity) h2
  rw [Real.log_rpow hY0, e1] at l1
  rw [Real.log_rpow hY0, e1] at l2
  exact ⟨l1, l2⟩

/-- The number of inputs of a dyadic block: `#[⌈Y⌉, ⌈2Y⌉) ≤ 2Y`. -/
theorem cxftr_card_Ico_le {Y : ℝ} (hY : 1 ≤ Y) :
    (((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℕ) : ℝ) ≤ 2 * Y := by
  rw [Nat.card_Ico]
  have h1 : ⌈Y⌉₊ ≤ ⌈2 * Y⌉₊ := Nat.ceil_mono (by linarith)
  rw [Nat.cast_sub h1]
  have h2 : (⌈2 * Y⌉₊ : ℝ) < 2 * Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  linarith

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:full-automata ("Quantitative evaluation of the tables": a deep negative terminal
reset at depth `m ∈ [K, K + w)`), with c:marker-failure at the negative places and
c:negative-frequency: the failure of a deep negative reset. -/
theorem cxftr_deep_holds : CXFtuDeepResetFail := by
  intro hW hNF β _ hP hint _hcase S _ _ M Fr P hPI hdeg hlc hPnn δ hδ hδ4
  have hβ : 1 < β := hP.2.1
  have hd : 2 ≤ dimP β := two_le_dimP fun n h => hint n h.symm
  have hρ0 : 0 < csampRho β := csep_rho_pos hP hd
  have hρ1 : csampRho β < 1 := csep_rho_lt_one hP hd
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = csampRho β := ⟨_, rfl⟩
  rw [← hρ] at hρ0 hρ1
  obtain ⟨lr, hlr⟩ : ∃ lr, lr = -Real.log ρ := ⟨_, rfl⟩
  have hlr0 : 0 < lr := by rw [hlr]; linarith [Real.log_neg hρ0 hρ1]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log β := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; exact Real.log_pos hβ
  obtain ⟨s, hs⟩ : ∃ s, s = P.natDegree := ⟨_, rfl⟩
  rw [← hs] at hdeg ⊢
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hdeg
  -- the loss in `c:negative-frequency`
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = δ * lr / (2 * s) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  obtain ⟨J, G, j₀, m, η, Cup, q, hG1, hη, hCup, hq0, hq1, hband⟩ :=
    cxftr_band_count hW hNF hP hint Fr hδ'0
  rw [← hρ] at hband
  obtain ⟨X1, k1, k2, hX1, hk1, hk2, hKL⟩ := cterm_poly_KL P (hs ▸ hdeg) hlc
  rw [← hs] at hKL
  have hGr : (1 : ℝ) ≤ G := by exact_mod_cast hG1
  have hCA1 : 1 ≤ cxftrCA β := cxftr_one_le_CA
  have hCA0 : 0 < cxftrCA β := by linarith
  obtain ⟨lCA, hlCA⟩ : ∃ l, l = Real.log (cxftrCA β) := ⟨_, rfl⟩
  have hlCA0 : 0 ≤ lCA := hlCA ▸ Real.log_nonneg hCA1
  -- the exponents
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (δ * ℓ / (4 * Real.log 3))
      (η * s * ℓ / (4 * lr * ((m : ℝ) + lCA + 1))) := ⟨_, rfl⟩
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hκ0 : 0 < κ := hκ ▸ lt_min (by positivity) (by positivity)
  have hκ1 : κ * Real.log 3 ≤ δ * ℓ / 4 := by
    have : κ ≤ δ * ℓ / (4 * Real.log 3) := hκ ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hκ2 : κ * (4 * lr * ((m : ℝ) + lCA + 1)) ≤ η * s * ℓ := by
    have : κ ≤ η * s * ℓ / (4 * lr * ((m : ℝ) + lCA + 1)) := hκ ▸ min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨q', hq'⟩ : ∃ q' : ℝ, q' = max q (1 / 2) := ⟨_, rfl⟩
  have hq'0 : 0 < q' := hq' ▸ lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq'1 : q' < 1 := hq' ▸ max_lt hq1 (by norm_num)
  have hqq' : q ≤ q' := hq' ▸ le_max_left _ _
  have hlq : Real.log q' < 0 := Real.log_neg hq'0 hq'1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (δ / 4) (-Real.log q' / (G * ℓ)) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hcδ : c ≤ δ / 4 := hc ▸ min_le_left _ _
  have hc1 : c * ℓ * G ≤ -Real.log q' := by
    have : c ≤ -Real.log q' / (G * ℓ) := hc ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  -- the size of the block
  obtain ⟨K3, hK3⟩ : ∃ K : ℝ, K = 2 * (Cup * k2 * Real.exp (lr * J)) := ⟨_, rfl⟩
  have hK30 : 0 < K3 := by rw [hK3]; positivity
  obtain ⟨L₀, hL₀⟩ : ∃ L : ℝ, L = 2 * |Real.log K3| + |Real.log X1| +
      4 * lr * ((J : ℝ) + j₀ + 1) / s := ⟨_, rfl⟩
  refine ⟨κ, c, 2 / q' + 1 / k1, hκ0, hc0, ⌈κ * L₀ / ℓ⌉₊ + 1,
    fun w hw Y hY hHY K hK1 hK2 b => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨LY, hLY⟩ : ∃ L, L = Real.log Y := ⟨_, rfl⟩
  have hLY0 : 0 ≤ LY := hLY ▸ Real.log_nonneg hY
  have hYexp : Y = Real.exp LY := by rw [hLY, Real.exp_log hY0]
  have hlogY : w * ℓ ≤ κ * LY := by
    have h1 := Real.log_le_log (by positivity) hHY
    rwa [Real.log_pow, Real.log_rpow hY0, ← hℓ, ← hLY] at h1
  have hwκ : (w : ℝ) ≤ κ * LY / ℓ := by rw [le_div_iff₀ hℓ0]; linarith
  have hLL : L₀ ≤ LY := by
    have h1 : κ * L₀ / ℓ ≤ w := cxftr_le_of_ceil (k := 1) hw
    rw [div_le_iff₀ hℓ0] at h1
    have h2 : κ * L₀ ≤ κ * LY := by linarith
    exact le_of_mul_le_mul_left h2 hκ0
  have hLK3 : |Real.log K3| ≤ LY / 2 := by
    have : 0 ≤ |Real.log X1| + 4 * lr * ((J : ℝ) + j₀ + 1) / s := by positivity
    rw [hL₀] at hLL; linarith
  have hLX1 : Real.log X1 ≤ LY := by
    have : 0 ≤ 2 * |Real.log K3| + 4 * lr * ((J : ℝ) + j₀ + 1) / s := by positivity
    rw [hL₀] at hLL; linarith [le_abs_self (Real.log X1)]
  have hLJ : 4 * lr * ((J : ℝ) + j₀ + 1) ≤ s * LY := by
    have : 0 ≤ 2 * |Real.log K3| + |Real.log X1| := by positivity
    rw [hL₀] at hLL
    have h1 : 4 * lr * ((J : ℝ) + j₀ + 1) / s ≤ LY := by linarith
    rwa [div_le_iff₀ (by linarith), mul_comm LY] at h1
  have hYX1 : X1 ≤ Y := by
    rw [hYexp, ← Real.exp_log (show 0 < X1 by linarith)]; exact Real.exp_le_exp.2 hLX1
  -- the depth window
  obtain ⟨hKlo, hKhi⟩ := cxftr_deep_logs hρ0 hY (hρ ▸ hK1) (hρ ▸ hK2)
  rw [← hlr, ← hLY] at hKlo hKhi
  have hKs : s * LY ≤ 2 * (lr * K) := by
    have := mul_le_mul_of_nonneg_right hδ4 hLY0
    have : LY ≤ s * LY := le_mul_of_one_le_left hLY0 hsr
    linarith
  have hKup : lr * K ≤ s * LY := by
    have : 0 ≤ δ * LY := by positivity
    linarith
  have hJK : J + j₀ ≤ K := by
    have h1 : 2 * lr * ((J : ℝ) + j₀ + 1) ≤ lr * K := by linarith
    have h2 : ((J : ℝ) + j₀ + 1) ≤ K := by
      have := le_of_mul_le_mul_left (show lr * (2 * ((J : ℝ) + j₀ + 1)) ≤ lr * (2 * K) by
        linarith) hlr0
      linarith
    have : ((J + j₀ : ℕ) : ℝ) < K := by push_cast; linarith
    exact_mod_cast this.le
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = K - J := ⟨_, rfl⟩
  have hm₀r : (m₀ : ℝ) = K - J := by rw [hm₀, Nat.cast_sub (by omega)]
  have hm₀K : (m₀ : ℝ) ≤ K := by rw [hm₀r]; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  -- the phase sums
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp ((1 - δ / 2) * LY) / k1 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hheight : (w : ℝ) * m * cxftrCA β ^ w ≤ Real.exp (η * ((K - J : ℕ) : ℝ)) := by
    rw [← hm₀]
    refine cxftr_height hCA0 ?_
    rw [← hlCA, hm₀r]
    have h1 : ((m : ℝ) + lCA + 1) * w ≤ η * s * LY / (4 * lr) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : ((m : ℝ) + lCA + 1) * w * ℓ ≤ ((m : ℝ) + lCA + 1) * (κ * LY) :=
        by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlogY (by positivity)
      have h3 : ((m : ℝ) + lCA + 1) * (κ * LY) * (4 * lr) ≤ η * s * ℓ * LY := by
        have := mul_le_mul_of_nonneg_right hκ2 hLY0
        linarith
      have h4 : ((m : ℝ) + lCA + 1) * w * ℓ * (4 * lr) ≤ η * s * ℓ * LY := by
        have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 4 * lr by positivity)
        linarith
      have h5 : ((m : ℝ) + lCA + 1) * w * (4 * lr) * ℓ ≤ (η * s * LY) * ℓ := by linarith
      exact le_of_mul_le_mul_right h5 hℓ0
    have h6 : η * s * LY / (4 * lr) ≤ η * ((K : ℝ) - J) := by
      rw [div_le_iff₀ (by positivity)]
      have h7 : s * LY ≤ 4 * (lr * K) - 4 * lr * J := by
        have : 4 * lr * (J : ℝ) ≤ s * LY := by
          have : 0 ≤ 4 * lr * ((j₀ : ℝ) + 1) := by positivity
          linarith
        linarith
      have := mul_le_mul_of_nonneg_left h7 hη.le
      linarith
    have h8 : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
    linarith
  have hsum : ∀ θ : ℝ, ρ ^ (K - J) * Real.exp (-(δ' * ((K - J : ℕ) : ℝ))) ≤ |θ| →
      |θ| ≤ Cup * ρ ^ (K - J) →
      ‖∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, e ((((intEval P n).toNat + b : ℕ) : ℝ) * θ)‖ ≤ E := by
    intro θ hlo hhi
    rw [← hm₀] at hlo hhi
    have hrw : ∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, e ((((intEval P n).toNat + b : ℕ) : ℝ) * θ) =
        ∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, e (θ * ((ctermPR P).eval (n : ℝ) + (b : ℝ))) := by
      refine sum_congr rfl fun n hn => ?_
      have h1 : 1 ≤ n := by
        have : 0 < ⌈Y⌉₊ := Nat.ceil_pos.2 hY0
        exact le_trans this (mem_Ico.1 hn).1
      rw [cxftr_v_eq hPI hPnn b h1, mul_comm]
    rw [hrw]
    have hYs : Y ^ (s - 1) = Real.exp (((s : ℝ) - 1) * LY) := by
      rw [hYexp, ← Real.exp_nat_mul, Nat.cast_sub hdeg]; push_cast; ring_nf
    -- the lower bound `|θ|Y^{s−1} ≥ Y^{δ/2−1}`
    have hlow : Real.exp ((δ / 2 - 1) * LY) ≤ |θ| * Y ^ (s - 1) := by
      rw [cxftr_pow_eq_exp hρ0, ← hlr, ← Real.exp_add] at hlo
      rw [hYs]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : δ' * K * (2 * s) ≤ δ * s * LY := by
        rw [hδ']
        have : δ * lr / (2 * s) * K * (2 * s) = δ * (lr * K) := by field_simp
        rw [this]
        have := mul_le_mul_of_nonneg_left hKup hδ.le
        linarith
      have h2 : δ' * K ≤ δ * LY / 2 := by
        have h3 : δ' * K * (2 * s) ≤ δ * LY / 2 * (2 * s) := by
          rw [show δ * LY / 2 * (2 * s) = δ * s * LY by ring]; exact h1
        exact le_of_mul_le_mul_right h3 (by positivity)
      have h4 : (lr + δ') * m₀ ≤ (lr + δ') * K := mul_le_mul_of_nonneg_left hm₀K (by positivity)
      linarith
    have hθ0 : θ ≠ 0 := by
      intro h0
      rw [h0, abs_zero, zero_mul] at hlow
      exact absurd hlow (not_le.2 (Real.exp_pos _))
    -- the upper bound `|θ|k₂Y^{s−1} ≤ 1/2`
    have hup : |θ| * k2 * Y ^ (s - 1) ≤ 1 / 2 := by
      have h1 : 2 * (|θ| * k2 * Y ^ (s - 1)) ≤ 1 := by
        refine cxftr_le_one_of_log hK30 (t := LY / 2) ?_ hLK3
        have h2 : |θ| * k2 * Y ^ (s - 1) ≤ Cup * ρ ^ m₀ * k2 * Y ^ (s - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hk2.le) (by positivity)
        have h3 : Cup * ρ ^ m₀ * k2 * Y ^ (s - 1) =
            Cup * k2 * Real.exp (lr * J) * Real.exp (-(lr * K) + (s - 1) * LY) := by
          rw [cxftr_pow_eq_exp hρ0, ← hlr, hYs, hm₀r, mul_assoc (Cup * k2), ← Real.exp_add]
          rw [show Cup * Real.exp (-(lr * ((K : ℝ) - J))) * k2 * Real.exp (((s : ℝ) - 1) * LY) =
            Cup * k2 * (Real.exp (-(lr * ((K : ℝ) - J))) * Real.exp (((s : ℝ) - 1) * LY)) by
              ring, ← Real.exp_add]
          congr 2; ring
        have h4 : Real.exp (-(lr * K) + (s - 1) * LY) ≤ Real.exp (-(LY / 2)) := by
          rw [Real.exp_le_exp]
          have := mul_le_mul_of_nonneg_right hδ4 hLY0
          linarith
        rw [hK3]
        calc 2 * (|θ| * k2 * Y ^ (s - 1)) ≤
            2 * (Cup * k2 * Real.exp (lr * J) * Real.exp (-(lr * K) + (s - 1) * LY)) := by
              rw [← h3]; linarith
          _ ≤ 2 * (Cup * k2 * Real.exp (lr * J) * Real.exp (-(LY / 2))) := by
              have : 0 ≤ Cup * k2 * Real.exp (lr * J) := by positivity
              have := mul_le_mul_of_nonneg_left h4 this
              linarith
          _ = 2 * (Cup * k2 * Real.exp (lr * J)) * Real.exp (-(LY / 2)) := by ring
      linarith
    have hKLb := hKL Y hYX1 θ hθ0 (by
      have : |θ| * k2 * Y ^ (s - 1) = |θ| * k2 * Y ^ (s - 1) := rfl
      linarith) b
    refine hKLb.trans ?_
    rw [hE]
    have hpos : 0 < Real.exp ((δ / 2 - 1) * LY) := Real.exp_pos _
    have h1 : 1 / (|θ| * k1 * Y ^ (s - 1)) ≤ 1 / (k1 * Real.exp ((δ / 2 - 1) * LY)) := by
      apply one_div_le_one_div_of_le (by positivity)
      calc k1 * Real.exp ((δ / 2 - 1) * LY) ≤ k1 * (|θ| * Y ^ (s - 1)) :=
            mul_le_mul_of_nonneg_left hlow hk1.le
        _ = |θ| * k1 * Y ^ (s - 1) := by ring
    refine h1.trans (le_of_eq ?_)
    rw [show (1 - δ / 2) * LY = -((δ / 2 - 1) * LY) by ring, Real.exp_neg]
    field_simp
  have hcount := hband G le_rfl (Ico ⌈Y⌉₊ ⌈2 * Y⌉₊) (fun n => (intEval P n).toNat + b) K w E
    hE0 hJK hheight hsum
  refine le_trans (le_of_eq ?_) (hcount.trans ?_)
  · congr 2
  -- the final estimate
  obtain ⟨hTw, hTw'⟩ := cxftr_div_bounds w G hG1
  have hrw : (β ^ w : ℝ) ^ (-c) = Real.exp (-(c * (w * ℓ))) := by
    rw [cterm_pow_rpow_eq hβ, ← hℓ]; ring_nf
  have hrwY : Y ^ (-c) = Real.exp (-(c * LY)) := by
    rw [Real.rpow_def_of_pos hY0, ← hLY]; ring_nf
  rw [hrw, hrwY]
  have hwℓ0 : 0 ≤ w * ℓ := by positivity
  have hcard := cxftr_card_Ico_le hY
  have hp1 : q ^ (w / G) * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) ≤
      2 / q' * Y * Real.exp (-(c * (w * ℓ))) := by
    have h1 := cxftr_q_pow hq0 hqq' hq'0 hq'1 hTw'
    have h4 : (w : ℝ) / G * Real.log q' ≤ -(c * (w * ℓ)) := by
      have h6 : (w : ℝ) / G * Real.log q' * G = w * Real.log q' := by field_simp
      have h7 : c * (w * ℓ) * G ≤ -(w * Real.log q') := by
        have := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg w)
        linarith
      have h8 : ((w : ℝ) / G * Real.log q' + c * (w * ℓ)) * G ≤ 0 := by linarith
      rcases mul_nonpos_iff.1 h8 with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · linarith
    calc q ^ (w / G) * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) ≤
        (1 / q' * Real.exp (-(c * (w * ℓ)))) * (2 * Y) :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4)
            (by positivity))) hcard (Nat.cast_nonneg _) (by positivity)
      _ = 2 / q' * Y * Real.exp (-(c * (w * ℓ))) := by ring
  have h3T : (3 : ℝ) ^ (w / G) ≤ Real.exp (δ / 4 * LY) := by
    refine (cxftr_three_pow hTw).trans (Real.exp_le_exp.2 ?_)
    have h1 : (w : ℝ) / G ≤ w := div_le_self (Nat.cast_nonneg w) hGr
    have h2 : (w : ℝ) * Real.log 3 ≤ κ * LY / ℓ * Real.log 3 :=
      mul_le_mul_of_nonneg_right hwκ hl3.le
    have h3 : κ * LY / ℓ * Real.log 3 ≤ δ / 4 * LY := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ0]
      have := mul_le_mul_of_nonneg_right hκ1 hLY0
      linarith
    have h4 := mul_le_mul_of_nonneg_right h1 hl3.le
    linarith
  have hp2 : (3 : ℝ) ^ (w / G) * E ≤ 1 / k1 * Y * Real.exp (-(c * LY)) := by
    rw [hE]
    calc (3 : ℝ) ^ (w / G) * (Real.exp ((1 - δ / 2) * LY) / k1) ≤
        Real.exp (δ / 4 * LY) * (Real.exp ((1 - δ / 2) * LY) / k1) :=
          mul_le_mul_of_nonneg_right h3T (by positivity)
      _ = 1 / k1 * Real.exp (LY + -(δ / 4 * LY)) := by
          rw [mul_div_assoc', ← Real.exp_add]; field_simp; ring_nf
      _ ≤ 1 / k1 * Real.exp (LY + -(c * LY)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have := mul_le_mul_of_nonneg_right hcδ hLY0
          linarith
      _ = 1 / k1 * Y * Real.exp (-(c * LY)) := by rw [Real.exp_add, ← hYexp]; ring
  calc q ^ (w / G) * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) + 3 ^ (w / G) * E ≤
      2 / q' * Y * Real.exp (-(c * (w * ℓ))) + 1 / k1 * Y * Real.exp (-(c * LY)) :=
        add_le_add hp1 hp2
    _ ≤ (2 / q' + 1 / k1) * Y * (Real.exp (-(c * (w * ℓ))) + Real.exp (-(c * LY))) := by
        have h1 : 0 ≤ 2 / q' * Y * Real.exp (-(c * LY)) := by positivity
        have h2 : 0 ≤ 1 / k1 * Y * Real.exp (-(c * (w * ℓ))) := by positivity
        linarith

end GelfondSarnak.PisotNumeration
