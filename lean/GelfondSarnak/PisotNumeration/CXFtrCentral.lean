import GelfondSarnak.PisotNumeration.CXFtrFreq

/-!
# The central negative reset failure

Paper, proof of Theorem `c:full-automata`, paragraph "Finite data for the projected output":
"Apply (c:negative-frequency) …; choose `A₄` so rows through `H³` at depths `(A₄ ± 1)w` lie in its
coefficient range … After `s − 1` differences … the normalized geometric sums save a fixed power
of `H`. Weyl's inequality and fixed-gap Fourier trials give the negative reset bound".

The band `[A₄w, (A₄+1)w]` of negative places carries `⌊w/G⌋` box trials at the depths
`A₄w − J + Gi` (`cxftr_band_count`, with loss `δ' = 1` in `c:negative-frequency`); the phases
`θ(P(n) + b)` have `e^{−(λ+1)A₄w} ≤ |θ| ≤ Cρ^{A₄w−J}` (`λ = −log ρ`), and Weyl differencing
(`cterm_phase_weyl`) applies for `H = β^w ≤ X^κ`, `κ = log β/(4(λ+1)A₄)`. The band index `A₄`
is chosen so that the combined rows `k_F` lie in the coefficient range `e^{ηA₄w}` of
`c:negative-frequency`.

* `cxftr_central_holds : CXFtuCentralResetFail`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:full-automata ("Quantitative evaluation of the tables"), with c:marker-failure at
the negative places and c:negative-frequency: the failure of a central negative reset. -/
theorem cxftr_central_holds : CXFtuCentralResetFail := by
  intro hW hNF β _ hP hint _hcase S _ _ M Fr P hPI hdeg hlc hPnn
  have hβ : 1 < β := hP.2.1
  have hd : 2 ≤ dimP β := two_le_dimP fun n h => hint n h.symm
  obtain ⟨J, G0, j₀, m, η, Cup, q, hG01, hη, hCup, hq0, hq1, hband⟩ :=
    cxftr_band_count hW hNF hP hint Fr (δ' := 1) one_pos
  obtain ⟨C1, hC1, hWeyl⟩ := cterm_phase_weyl P hdeg hlc
  have hρ0 : 0 < csampRho β := csep_rho_pos hP hd
  have hρ1 : csampRho β < 1 := csep_rho_lt_one hP hd
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = csampRho β := ⟨_, rfl⟩
  rw [← hρ] at hband hρ0 hρ1
  obtain ⟨lr, hlr⟩ : ∃ lr, lr = -Real.log ρ := ⟨_, rfl⟩
  have hlr0 : 0 < lr := by rw [hlr]; linarith [Real.log_neg hρ0 hρ1]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log β := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; exact Real.log_pos hβ
  obtain ⟨s, hs⟩ : ∃ s, s = P.natDegree := ⟨_, rfl⟩
  rw [← hs] at hWeyl hdeg
  obtain ⟨κs, hκs⟩ : ∃ κs, κs = ctermKappa s := ⟨_, rfl⟩
  rw [← hκs] at hWeyl
  have hκs0 : 0 < κs := hκs ▸ cterm_kappa_pos hdeg
  obtain ⟨lc, hlcd⟩ : ∃ lc : ℝ, lc = (P.leadingCoeff : ℝ) := ⟨_, rfl⟩
  rw [← hlcd] at hWeyl
  have hlc0 : 0 < lc := by rw [hlcd]; exact_mod_cast hlc
  have hCA1 : 1 ≤ cxftrCA β := cxftr_one_le_CA
  have hCA0 : 0 < cxftrCA β := by linarith
  obtain ⟨lCA, hlCA⟩ : ∃ l, l = Real.log (cxftrCA β) := ⟨_, rfl⟩
  have hlCA0 : 0 ≤ lCA := hlCA ▸ Real.log_nonneg hCA1
  -- the band index
  obtain ⟨A₄, hA₄⟩ : ∃ A : ℕ, A = ⌈((m : ℝ) + lCA + 1) / η⌉₊ + 1 := ⟨_, rfl⟩
  have hA₄1 : 1 ≤ A₄ := by omega
  have hA₄r : (1 : ℝ) ≤ A₄ := by exact_mod_cast hA₄1
  have hηA : (m : ℝ) + lCA + 1 ≤ η * A₄ := by
    have h1 := cxftr_le_of_ceil (a := ((m : ℝ) + lCA + 1) / η) (k := 1) (w := A₄) hA₄.ge
    rw [div_le_iff₀ hη] at h1
    linarith
  -- the trial gap
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ, G = max G0 (⌈2 * Real.log 3 / (lr * κs * A₄)⌉₊ + 1) :=
    ⟨_, rfl⟩
  have hGG0 : G0 ≤ G := hGdef ▸ le_max_left _ _
  have hG1 : 1 ≤ G := le_trans hG01 hGG0
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG1
  have hG3 : Real.log 3 / G ≤ lr * κs * A₄ / 2 := by
    have h1 : 2 * Real.log 3 / (lr * κs * A₄) ≤ G :=
      cxftr_le_of_ceil (k := 1) (hGdef ▸ le_max_right _ _)
    have hpos : 0 < lr * κs * A₄ := by positivity
    rw [div_le_iff₀ hpos] at h1
    rw [div_le_iff₀ hGr]
    linarith
  -- the exponents
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ℓ / (4 * (lr + 1) * A₄) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨q', hq'⟩ : ∃ q' : ℝ, q' = max q (1 / 2) := ⟨_, rfl⟩
  have hq'0 : 0 < q' := hq' ▸ lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq'1 : q' < 1 := hq' ▸ max_lt hq1 (by norm_num)
  have hqq' : q ≤ q' := hq' ▸ le_max_left _ _
  have hlq : Real.log q' < 0 := Real.log_neg hq'0 hq'1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (-Real.log q' / (G * ℓ)) (lr * κs * A₄ / (2 * ℓ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min (div_pos (by linarith) (by positivity)) (by positivity)
  have hc1 : c * ℓ * G ≤ -Real.log q' := by
    have : c ≤ -Real.log q' / (G * ℓ) := hc ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hc2 : c * ℓ ≤ lr * κs * A₄ / 2 := by
    have : c ≤ lr * κs * A₄ / (2 * ℓ) := hc ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨K2, hK2⟩ : ∃ K : ℝ, K = 4 * s.factorial * Cup * lc := ⟨_, rfl⟩
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Cup ^ κs * Real.exp (lr * κs * J) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨A₄, κ, c, 2 / q' + 2 * C1 * (D + 1), hκ0, hc0, ⌈η * J⌉₊ + ⌈|Real.log lc|⌉₊ +
    ⌈|Real.log K2| / lr⌉₊ + J + j₀ + 1, fun w hw X hX hHX b => ?_⟩
  -- consequences of `w ≥ w₀`
  have hw1 : J + j₀ ≤ w := by omega
  have hwη : η * J ≤ w := cxftr_le_of_ceil (k := ⌈|Real.log lc|⌉₊ + ⌈|Real.log K2| / lr⌉₊ +
    J + j₀ + 1) (by omega)
  have hwlc : |Real.log lc| ≤ w := cxftr_le_of_ceil (k := ⌈η * J⌉₊ + ⌈|Real.log K2| / lr⌉₊ +
    J + j₀ + 1) (by omega)
  have hwK2 : |Real.log K2| / lr + J ≤ w := by
    have := cxftr_le_of_ceil (a := |Real.log K2| / lr + J) (k := 0) (w := w) (by
      have : ⌈|Real.log K2| / lr + J⌉₊ ≤ ⌈|Real.log K2| / lr⌉₊ + J := by
        refine Nat.ceil_le.2 ?_
        push_cast
        linarith [Nat.le_ceil (|Real.log K2| / lr)]
      omega)
    exact this
  have hJA : J ≤ A₄ * w := le_trans (by omega) (Nat.le_mul_of_pos_left w hA₄1)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = A₄ * w - J := ⟨_, rfl⟩
  have hm₀r : (m₀ : ℝ) = A₄ * w - J := by rw [hm₀, Nat.cast_sub hJA]; push_cast; ring
  have hm₀A : (m₀ : ℝ) ≤ A₄ * w := by rw [hm₀r]; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hm₀w : (w : ℝ) - J ≤ m₀ := by
    rw [hm₀r]
    have : (w : ℝ) ≤ A₄ * w := le_mul_of_one_le_left (Nat.cast_nonneg w) hA₄r
    linarith
  -- the sample
  obtain ⟨hN1, hXN, hN2⟩ := cterm_floor_two_mul hX
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊2 * X⌋₊ := ⟨_, rfl⟩
  rw [← hN] at hN1 hXN hN2 ⊢
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX : w * ℓ ≤ κ * Real.log X := by
    have h1 := Real.log_le_log (by positivity) hHX
    rwa [Real.log_pow, Real.log_rpow hX0, ← hℓ] at h1
  have hlogN' : 4 * (lr + 1) * A₄ * w ≤ Real.log N := by
    have h1 : w * ℓ / κ ≤ Real.log X := by rw [div_le_iff₀ hκ0]; linarith
    have h2 : w * ℓ / κ = 4 * (lr + 1) * A₄ * w := by rw [hκ]; field_simp
    linarith [Real.log_le_log hX0 hXN]
  -- the phase sums
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = C1 * N * ((Cup * ρ ^ m₀) ^ κs + (N : ℝ) ^ (-κs)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    have : 0 ≤ (Cup * ρ ^ m₀) ^ κs := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ (N : ℝ) ^ (-κs) := Real.rpow_nonneg hN0.le _
    rw [hE]; positivity
  have hheight : (w : ℝ) * m * cxftrCA β ^ w ≤ Real.exp (η * ((A₄ * w - J : ℕ) : ℝ)) := by
    rw [← hm₀]
    refine cxftr_height hCA0 ?_
    rw [← hlCA, hm₀r]
    have h3 : ((m : ℝ) + lCA + 1) * w ≤ η * A₄ * w :=
      mul_le_mul_of_nonneg_right hηA (Nat.cast_nonneg w)
    linarith
  have hsum : ∀ θ : ℝ, ρ ^ (A₄ * w - J) * Real.exp (-(1 * ((A₄ * w - J : ℕ) : ℝ))) ≤ |θ| →
      |θ| ≤ Cup * ρ ^ (A₄ * w - J) →
      ‖∑ n ∈ Icc 1 N, e ((((intEval P n).toNat + b : ℕ) : ℝ) * θ)‖ ≤ E := by
    intro θ hlo hhi
    rw [← hm₀] at hlo hhi
    have hrw : ∑ n ∈ Icc 1 N, e ((((intEval P n).toNat + b : ℕ) : ℝ) * θ) =
        ∑ n ∈ Icc 1 N, e (θ * ((ctermPR P).eval (n : ℝ) + (b : ℝ))) := by
      refine sum_congr rfl fun n hn => ?_
      rw [cxftr_v_eq hPI hPnn b (mem_Icc.1 hn).1, mul_comm]
    rw [hrw]
    have hlo' : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |θ| * lc := by
      refine cxftr_weyl_lo hN0 hlc0 (a := (lr + 1) * m₀) ?_ ?_
      · rw [cxftr_pow_eq_exp hρ0, ← hlr, ← Real.exp_add] at hlo
        convert hlo using 2; ring
      · have h3 : (lr + 1) * m₀ ≤ (lr + 1) * (A₄ * w) :=
          mul_le_mul_of_nonneg_left hm₀A (by linarith)
        have h5 : (w : ℝ) ≤ (lr + 1) * A₄ * w := by
          have : (1 : ℝ) ≤ (lr + 1) * A₄ := one_le_mul_of_one_le_of_one_le (by linarith) hA₄r
          exact le_mul_of_one_le_left (Nat.cast_nonneg w) this
        linarith
    have hhi' : |θ| * lc ≤ 1 / (4 * s.factorial) := by
      rw [le_div_iff₀ (by positivity)]
      refine cxftr_le_one_of_log hK20 (t := lr * m₀) ?_ ?_
      · have h1 : |θ| * lc * (4 * s.factorial) ≤ Cup * ρ ^ m₀ * lc * (4 * s.factorial) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hlc0.le) (by positivity)
        refine h1.trans (le_of_eq ?_)
        rw [hK2, cxftr_pow_eq_exp hρ0, ← hlr]; ring
      · have h2 : |Real.log K2| ≤ lr * ((w : ℝ) - J) := by
          have := hwK2
          rw [← le_sub_iff_add_le, div_le_iff₀ hlr0] at this
          linarith
        have h3 : lr * ((w : ℝ) - J) ≤ lr * m₀ := mul_le_mul_of_nonneg_left hm₀w hlr0.le
        linarith
    refine (hWeyl N hN1 θ hlo' hhi' b).trans ?_
    have h1 : |θ| ^ κs ≤ (Cup * ρ ^ m₀) ^ κs :=
      Real.rpow_le_rpow (abs_nonneg _) hhi hκs0.le
    rw [hE]
    have : 0 ≤ C1 * N := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have hcount := hband G hGG0 (Icc 1 N) (fun n => (intEval P n).toNat + b) (A₄ * w) w E hE0
    (le_trans hw1 (Nat.le_mul_of_pos_left w hA₄1)) hheight hsum
  have hIcc : Icc (A₄ * w) (A₄ * w + w) = Icc (A₄ * w) ((A₄ + 1) * w) := by
    rw [add_mul, one_mul]
  rw [hIcc, Nat.card_Icc, Nat.add_sub_cancel] at hcount
  refine le_trans (le_of_eq ?_) (hcount.trans ?_)
  · congr 2
    ext n
    simp only [mem_filter]
  -- the final estimate
  obtain ⟨hTw, hTw'⟩ := cxftr_div_bounds w G hG1
  have hrw : (β ^ w : ℝ) ^ (-c) = Real.exp (-(c * (w * ℓ))) := by
    rw [cterm_pow_rpow_eq hβ, ← hℓ]; ring_nf
  rw [hrw]
  have hwℓ0 : 0 ≤ w * ℓ := by positivity
  have hp1 : q ^ (w / G) * (N : ℝ) ≤ 2 / q' * X * Real.exp (-(c * (w * ℓ))) := by
    have h1 := cxftr_q_pow hq0 hqq' hq'0 hq'1 hTw'
    have h4 : (w : ℝ) / G * Real.log q' ≤ -(c * (w * ℓ)) := by
      have h6 : (w : ℝ) / G * Real.log q' * G = w * Real.log q' := by field_simp
      have h7 : c * (w * ℓ) * G ≤ -(w * Real.log q') := by
        have := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg w)
        linarith
      have h8 : ((w : ℝ) / G * Real.log q' + c * (w * ℓ)) * G ≤ 0 := by linarith
      have := (mul_nonpos_iff.1 h8)
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · linarith
    calc q ^ (w / G) * (N : ℝ) ≤ (1 / q' * Real.exp (-(c * (w * ℓ)))) * (2 * X) :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4)
            (by positivity))) hN2 hN0.le (by positivity)
      _ = 2 / q' * X * Real.exp (-(c * (w * ℓ))) := by ring
  have h3T : (3 : ℝ) ^ (w / G) ≤ Real.exp (lr * κs * A₄ / 2 * w) := by
    refine (cxftr_three_pow hTw).trans (Real.exp_le_exp.2 ?_)
    have : (w : ℝ) / G * Real.log 3 = Real.log 3 / G * w := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hG3 (Nat.cast_nonneg w)
  have hρκ : (Cup * ρ ^ m₀) ^ κs ≤ D * Real.exp (-(lr * κs * A₄ * w)) := by
    rw [cxftr_rpow_rho hρ0 hCup.le, ← hlr, hD, mul_assoc (Cup ^ κs), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hCup.le _)
    rw [hm₀r]; exact le_of_eq (by ring)
  have hNκ : (N : ℝ) ^ (-κs) ≤ Real.exp (-(4 * κs * (lr + 1) * A₄ * w)) := by
    rw [Real.rpow_def_of_pos hN0, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hlogN' hκs0.le
    linarith
  have hk1 : Real.exp (lr * κs * A₄ / 2 * w) * Real.exp (-(lr * κs * A₄ * w)) ≤
      Real.exp (-(c * (w * ℓ))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg w)
    linarith
  have hk2 : Real.exp (lr * κs * A₄ / 2 * w) * Real.exp (-(4 * κs * (lr + 1) * A₄ * w)) ≤
      Real.exp (-(c * (w * ℓ))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg w)
    have h3 : 0 ≤ lr * κs * A₄ * w := by positivity
    have h4 : 0 ≤ κs * A₄ * w := by positivity
    linarith
  have hmode : (3 : ℝ) ^ (w / G) * ((Cup * ρ ^ m₀) ^ κs + (N : ℝ) ^ (-κs)) ≤
      (D + 1) * Real.exp (-(c * (w * ℓ))) := by
    calc (3 : ℝ) ^ (w / G) * ((Cup * ρ ^ m₀) ^ κs + (N : ℝ) ^ (-κs)) ≤
        Real.exp (lr * κs * A₄ / 2 * w) * (D * Real.exp (-(lr * κs * A₄ * w)) +
          Real.exp (-(4 * κs * (lr + 1) * A₄ * w))) :=
          mul_le_mul h3T (add_le_add hρκ hNκ) (by positivity) (Real.exp_pos _).le
      _ = D * (Real.exp (lr * κs * A₄ / 2 * w) * Real.exp (-(lr * κs * A₄ * w))) +
          Real.exp (lr * κs * A₄ / 2 * w) * Real.exp (-(4 * κs * (lr + 1) * A₄ * w)) := by
          ring
      _ ≤ D * Real.exp (-(c * (w * ℓ))) + Real.exp (-(c * (w * ℓ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hk1 hD0) hk2
      _ = (D + 1) * Real.exp (-(c * (w * ℓ))) := by ring
  have hp2 : (3 : ℝ) ^ (w / G) * E ≤ 2 * C1 * (D + 1) * X * Real.exp (-(c * (w * ℓ))) := by
    rw [hE]
    calc (3 : ℝ) ^ (w / G) * (C1 * N * ((Cup * ρ ^ m₀) ^ κs + (N : ℝ) ^ (-κs))) =
        C1 * N * ((3 : ℝ) ^ (w / G) * ((Cup * ρ ^ m₀) ^ κs + (N : ℝ) ^ (-κs))) := by ring
      _ ≤ C1 * (2 * X) * ((D + 1) * Real.exp (-(c * (w * ℓ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN2 hC1.le) hmode (by positivity)
            (by positivity)
      _ = 2 * C1 * (D + 1) * X * Real.exp (-(c * (w * ℓ))) := by ring
  calc q ^ (w / G) * (N : ℝ) + 3 ^ (w / G) * E ≤
      2 / q' * X * Real.exp (-(c * (w * ℓ))) +
        2 * C1 * (D + 1) * X * Real.exp (-(c * (w * ℓ))) := add_le_add hp1 hp2
    _ = (2 / q' + 2 * C1 * (D + 1)) * X * Real.exp (-(c * (w * ℓ))) := by ring

end GelfondSarnak.PisotNumeration
