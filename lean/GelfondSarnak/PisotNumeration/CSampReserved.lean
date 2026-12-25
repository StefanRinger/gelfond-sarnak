import GelfondSarnak.PisotNumeration.CSampWeight

/-!
# The reserved-row law `c:reserved-row-law`

Paper, proof of Proposition `c:arithmetic-sampling`, equation `c:reserved-row-law`, in the
abstract form of Table `c:row-parameter-table` ("The row-independence and positive-weight
arguments below use only a vector `α` …, the displayed row families, and the following
bounds: `A ≥ 20`, `B ≥ 1`, `K ≥ 10^6 (r+1)(A+B+s+1)(s+1)^3 4^s`, `Y, U ≥ N^{K^{11}}` …").

At every `y` satisfying `c:row-independence`, i.e. every nonzero integral array of size at
most `N^{K²}` on all rows (constrained rows `κ` and reserved rows `ρ`) has distance at least
`N^{−K⁴}` from `ℤ`, for either weight (`cw = 1`: `𝒲`, `cw = 2`: `𝒲₂`) and all integral
reserved arrays with `max |a_i| ≤ N^B`:
`𝔼_{u ∈ [U]} 𝒲(y,u) e(u ∑_i a_i R_i^*(y)) = 1_{a = 0} + O(N^{−20K})`.

Here the error is at most `N^{−20K}` for `N ≥ N₀(r, A, B, K, s)`, uniformly in the rows, the
starting point of the `u`-interval and `U ≥ N^{K^{11}}`. The number of constrained scalar
rows is at most `2r(s+1)^2` and their orders are at most `s` (true for the displayed
families `ℬ_1`, `ℬ_2`).

Proof: `RowCoordinates.weight_mean_one` / `weight_twisted_mean` (tent Fourier
expansion through `H = ⌊N^{100K}⌋`, highest occupied power of `u`, Weyl differencing through
`⌊N^{40K 2^s}⌋`), with the numerical budget checked here.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Parameters Filter

/-- `C N^p ≤ N^q` for large `N` when `p < q`. -/
theorem csamp_ev_mul_le (C : ℝ) {p q : ℝ} (h : p < q) :
    ∀ᶠ N : ℝ in atTop, C * N ^ p ≤ N ^ q := by
  filter_upwards [eventually_constant_le_rpow (sub_pos.mpr h) C, eventually_gt_atTop 0]
    with N hN hN0
  calc C * N ^ p ≤ N ^ (q - p) * N ^ p := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = N ^ q := by rw [← Real.rpow_add hN0]; ring_nf

/-- The natural-number consequences of the table condition on `K`. -/
theorem csamp_res_K_facts {r A B K s : ℕ} (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    A * s * (s * (2 * r * (s + 1) ^ 2)) ≤ K ∧ A * s ≤ K ∧ B ≤ K ∧
      40 * 2 ^ s * s + 101 ≤ K ∧ 1 ≤ K := by
  have h4 : s + 1 ≤ 4 ^ s := Nat.lt_pow_self (by norm_num)
  have h24 : 2 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have hw : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  set x := r + 1
  set y := A + B + s + 1
  set z := s + 1
  set w := 4 ^ s
  have hP : x * y * z ^ 3 * w ≤ K := by
    refine le_trans ?_ hK
    have : 1 ≤ 10 ^ 6 := by norm_num
    calc x * y * z ^ 3 * w = 1 * x * y * z ^ 3 * w := by ring
      _ ≤ 10 ^ 6 * x * y * z ^ 3 * w := by gcongr
  have hx : 1 ≤ x := Nat.le_add_left 1 r
  have hz : 1 ≤ z := Nat.le_add_left 1 s
  have hAy : A ≤ y := by omega
  have hBy : B ≤ y := by omega
  have hsz : s ≤ z := by omega
  have hrx : r ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc A * s * (s * (2 * r * (s + 1) ^ 2)) ≤ y * z * (z * (2 * x * z ^ 2)) := by gcongr
      _ = 2 * (x * y * z ^ 3 * z) := by ring
      _ ≤ 10 ^ 6 * (x * y * z ^ 3 * w) := by gcongr <;> omega
      _ ≤ K := by
        refine le_trans ?_ hK
        apply le_of_eq; ring
  · calc A * s ≤ y * z := by gcongr
      _ = 1 * y * z ^ 1 * 1 := by ring
      _ ≤ x * y * z ^ 3 * w := by gcongr <;> omega
      _ ≤ K := hP
  · calc B ≤ y := hBy
      _ = 1 * y * 1 ^ 3 * 1 := by ring
      _ ≤ x * y * z ^ 3 * w := by gcongr
      _ ≤ K := hP
  · calc 40 * 2 ^ s * s + 101 ≤ 141 * (w * z) := by
          have h1 : 2 ^ s * s ≤ w * z := by gcongr <;> omega
          have h2 : 1 ≤ w * z := Nat.one_le_iff_ne_zero.mpr (by positivity)
          rw [mul_assoc]
          omega
      _ ≤ 10 ^ 6 * (x * y * z ^ 3 * w) := by
          have : w * z ≤ x * y * z ^ 3 * w := by
            calc w * z = 1 * 1 * z ^ 1 * w := by ring
              _ ≤ x * y * z ^ 3 * w := by gcongr <;> omega
          omega
      _ ≤ K := by
        refine le_trans ?_ hK
        apply le_of_eq; ring
  · have : 1 ≤ x * y * z ^ 3 * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

/-- The real exponent inequalities used for the budget. -/
theorem csamp_res_exp_facts {r A B K s : ℕ} (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K)
    (Kr E Ew : ℝ) (hKr : Kr = K) (hE : E = 40 * Kr * 2 ^ s)
    (hEw : Ew = (A : ℝ) * s * ((s * (2 * r * (s + 1) ^ 2) : ℕ) : ℝ)) :
    -E < -(15 * Kr * 2 ^ s) ∧ E - Kr ^ 11 < -(15 * Kr * 2 ^ s) ∧
      Kr ^ 4 - Kr ^ 11 < -(15 * Kr * 2 ^ s) ∧ Kr ^ 4 - Kr ^ 11 < -(30 * Kr) ∧
      Ew - 30 * Kr < -(20 * Kr) ∧ Ew + (A : ℝ) * s - 100 * Kr < -(20 * Kr) ∧
      1 + E * ((s : ℝ) - 1) + 100 * Kr < Kr ^ 2 ∧ (100 : ℝ) * Kr ≤ Kr ^ 2 ∧
      (B : ℝ) ≤ Kr ^ 2 ∧ 0 < E ∧ 0 < Kr := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := csamp_res_K_facts hs hK
  subst hE hEw
  have hK1 : (1 : ℝ) ≤ Kr := by rw [hKr]; exact_mod_cast h5
  have hEw : (A : ℝ) * s * ((s * (2 * r * (s + 1) ^ 2) : ℕ) : ℝ) ≤ Kr := by
    rw [hKr]; exact_mod_cast h1
  have hAs : (A : ℝ) * s ≤ Kr := by rw [hKr]; exact_mod_cast h2
  have hBK : (B : ℝ) ≤ Kr := by rw [hKr]; exact_mod_cast h3
  have h2s : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hbig : 40 * (2 : ℝ) ^ s * s + 101 ≤ Kr := by rw [hKr]; exact_mod_cast h4
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hKK : Kr ≤ Kr ^ 2 := by nlinarith
  have hK2 : (141 : ℝ) ≤ Kr := by nlinarith
  -- `55 K 2^s < K^{11}` and `K^4 + 15 K 2^s < K^{11}`
  have h2sK : (2 : ℝ) ^ s ≤ Kr := by nlinarith
  have hK3 : Kr ^ 2 * 141 ≤ Kr ^ 3 := by nlinarith
  have hK4 : Kr ^ 4 * 141 ≤ Kr ^ 11 := by
    have : Kr ^ 4 * 141 ≤ Kr ^ 4 * Kr := by nlinarith [pow_pos (zero_lt_one.trans_le hK1) 4]
    have h5 : Kr ^ 5 ≤ Kr ^ 11 := pow_le_pow_right₀ hK1 (by norm_num)
    nlinarith
  have hK2s : Kr * 2 ^ s ≤ Kr ^ 2 := by nlinarith
  have hK24 : Kr ^ 2 ≤ Kr ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by linarith, by linarith, ?_, by nlinarith, by nlinarith, by positivity,
    by linarith⟩
  -- `1 + 40 K 2^s (s − 1) + 100 K < K²`
  have hm : Kr * (40 * 2 ^ s * s + 101) ≤ Kr * Kr :=
    mul_le_mul_of_nonneg_left hbig (by linarith)
  have hpos : 0 < Kr * 40 * 2 ^ s := by positivity
  nlinarith

/-- Paper: c:reserved-row-law, in the abstract form of Table c:row-parameter-table.
At a point `y` where all rows (constrained values `value`, reserved values `resv`) satisfy
`c:row-independence` (`‖∑ f_R R(y)‖ ≥ N^{−K⁴}` for nonzero integral arrays through `N^{K²}`),
for either weight (`1 ≤ cw ≤ 2`; `cw = 1` is `𝒲`, `cw = 2` is `𝒲₂`) and every integral
reserved array `a` with `max |a_i| ≤ N^B`,
`|𝔼_{u ∈ [A₀, A₀ + U)} 𝒲(u) e(u ∑ a_i R_i^*) − 1_{a=0}| ≤ N^{−20K}`
once `N ≥ N₀(r, A, B, K, s)` and `U ≥ N^{K^{11}}`. -/
theorem csamp_reserved_row_law (r A B K s : ℕ) (hA : 20 ≤ A) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ (κ ρ : Type) [Fintype κ] [Fintype ρ], Fintype.card κ ≤ 2 * r * (s + 1) ^ 2 →
      ∀ order : κ → ℕ, (∀ a, order a ≤ s) →
      ∀ (value : κ → ℝ) (resv : ρ → ℝ),
        RowNonresonance (Sum.elim value resv) (N ^ ((K : ℝ) ^ 2)) (N ^ (-((K : ℝ) ^ 4))) →
      ∀ U : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U →
      ∀ cw : ℝ, 1 ≤ cw → cw ≤ 2 →
      ∀ a : ρ → ℤ, (∀ i, |(a i : ℝ)| ≤ N ^ (B : ℝ)) → ∀ A₀ : ℤ,
        ‖intervalMean A₀ U (fun u => (csampWeight cw N A order value u : ℂ) *
            e ((∑ i, (a i : ℝ) * resv i) * u)) - (if a = 0 then 1 else 0)‖ ≤
          N ^ (-(20 * (K : ℝ))) := by
  set Kr : ℝ := (K : ℝ) with hKr
  set E : ℝ := 40 * Kr * 2 ^ s with hE
  set nT : ℕ := s * (2 * r * (s + 1) ^ 2) with hnT
  set Ew : ℝ := (A : ℝ) * s * (nT : ℝ) with hEw
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
    csamp_res_exp_facts hs hK Kr E Ew hKr hE hEw
  have ev := (eventually_ge_atTop (4 : ℝ)).and <|
    (csamp_ev_mul_le (s.factorial : ℝ) (p := E * ((s : ℝ) - 1) + 100 * Kr) (q := Kr ^ 2)
      (by linarith)).and <|
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 100 * Kr) 2).and <|
    (eventually_constant_le_rpow x10 2).and <|
    (csamp_ev_mul_le (6 * s) x1).and <|
    (csamp_ev_mul_le (18 * 2 ^ s) x2).and <|
    (csamp_ev_mul_le (3 / 2) x3).and <|
    (csamp_ev_mul_le 1 x4).and <|
    (csamp_ev_mul_le 2 x5).and <| csamp_ev_mul_le (8 * nT) x6
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N₀, fun N hN κ ρ _ _ hcard order hord value resv hrow U hU cw hcw1 hcw2 a ha A₀ => ?_⟩
  obtain ⟨hN4, hfac, hH2, hE2, hT1, hT2, hT3, hT4, hT5, hT6⟩ := hN₀ N hN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  -- the parameters of the budget
  set H : ℕ := ⌊N ^ (100 * Kr)⌋₊ with hHdef
  set Bw : ℕ := ⌊N ^ E⌋₊ with hBwdef
  set F : ℝ := N ^ (Kr ^ 2) with hF
  set gap : ℝ := N ^ (-(Kr ^ 4)) with hgap
  set err : ℝ := N ^ (-(30 * Kr)) with herr
  have hHlo : N ^ (100 * Kr) / 2 ≤ (H : ℝ) := half_le_floor hH2
  have hHhi : (H : ℝ) ≤ N ^ (100 * Kr) := Nat.floor_le (by positivity)
  have hBlo : N ^ E / 2 ≤ (Bw : ℝ) := half_le_floor hE2
  have hBhi : (Bw : ℝ) ≤ N ^ E := Nat.floor_le (by positivity)
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := by linarith
    exact_mod_cast this
  have hBpos : 0 < Bw := by
    have : (0 : ℝ) < Bw := by linarith
    exact_mod_cast this
  have hUpos' : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hU
  have hUpos : 0 < U := by exact_mod_cast hUpos'
  have hgap0 : 0 < gap := by positivity
  have hHF : (H : ℝ) ≤ F := hHhi.trans (Real.rpow_le_rpow_of_exponent_le hN1 x8)
  have hBF : N ^ (B : ℝ) ≤ F := Real.rpow_le_rpow_of_exponent_le hN1 x9
  -- the linear error `1/(2 U gap) ≤ N^{K⁴ − K^{11}}/2`
  have hlin0 : 1 / (2 * (U : ℝ) * gap) ≤ N ^ (Kr ^ 4 - Kr ^ 11) / 2 := by
    rw [hgap, Real.rpow_sub hN0, div_div, one_div_le (by positivity) (by positivity)]
    rw [Real.rpow_neg hN0.le]
    have : N ^ (Kr ^ 11) ≤ U := by
      have := hU; simpa only [hKr] using this
    field_simp
    nlinarith [Real.rpow_pos_of_pos hN0 (Kr ^ 4)]
  have hlin : 1 / (2 * (U : ℝ) * gap) ≤ err := by
    have h1 := hT4; rw [one_mul] at h1
    have h2 := Real.rpow_nonneg hN0.le (Kr ^ 4 - Kr ^ 11)
    linarith
  have herr1 : err ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have herr0 : 0 ≤ err := by positivity
  -- the Fourier budget
  have budget : RowFourierBudget s Bw U H 1 F gap err := by
    refine ⟨herr0, by rw [mul_one]; exact hHF, fun deg hd2 hds => ?_, fun deg hd2 hds => ?_⟩
    · -- higher coefficients
      rw [mul_one]
      have hf : (deg.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hds
      have hBpow : (Bw : ℝ) ^ (deg - 1) ≤ N ^ (E * ((s : ℝ) - 1)) := by
        have hNE1 : 1 ≤ N ^ E := Real.one_le_rpow hN1 x10.le
        calc (Bw : ℝ) ^ (deg - 1) ≤ (N ^ E) ^ (deg - 1) := pow_le_pow_left₀ (by positivity) hBhi _
          _ ≤ (N ^ E) ^ (s - 1) := pow_le_pow_right₀ hNE1 (by omega)
          _ = N ^ (E * ((s : ℝ) - 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
            congr 2
            rw [Nat.cast_sub hs, Nat.cast_one]
      calc (deg.factorial : ℝ) * (Bw : ℝ) ^ (deg - 1) * H
          ≤ s.factorial * N ^ (E * ((s : ℝ) - 1)) * N ^ (100 * Kr) := by gcongr
        _ = s.factorial * N ^ (E * ((s : ℝ) - 1) + 100 * Kr) := by
            rw [mul_assoc, ← Real.rpow_add hN0]
        _ ≤ F := hfac
    · -- higher errors
      have hd1 : ((deg - 1 : ℕ) : ℝ) ≤ s := by
        have : deg - 1 ≤ s := by omega
        exact_mod_cast this
      have ha1 : ((deg - 1 : ℕ) : ℝ) / (Bw : ℝ) ≤ 2 * s * N ^ (-E) := by
        rw [Real.rpow_neg hN0.le, div_le_iff₀ (by exact_mod_cast hBpos)]
        have hNE : 0 < N ^ E := by positivity
        calc ((deg - 1 : ℕ) : ℝ) ≤ s := hd1
          _ = 2 * s * (N ^ E)⁻¹ * (N ^ E / 2) := by field_simp
          _ ≤ 2 * s * (N ^ E)⁻¹ * Bw := by gcongr
      have ha2 : vdError (deg - 1) Bw U ≤ 6 * 2 ^ s * N ^ (E - Kr ^ 11) := by
        unfold vdError
        rw [Real.rpow_sub hN0]
        have h2 : (2 : ℝ) ^ (deg - 1) - 1 ≤ 2 ^ s := by
          have : (2 : ℝ) ^ (deg - 1) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have h20 : 0 ≤ (2 : ℝ) ^ (deg - 1) - 1 := by
          have : (1 : ℝ) ≤ 2 ^ (deg - 1) := one_le_pow₀ (by norm_num)
          linarith
        have hU' : N ^ (Kr ^ 11) ≤ U := by simpa only [hKr] using hU
        calc 6 * ((2 : ℝ) ^ (deg - 1) - 1) * Bw / U ≤ 6 * 2 ^ s * N ^ E / N ^ (Kr ^ 11) := by
              apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hU'
          _ = 6 * 2 ^ s * (N ^ E / N ^ (Kr ^ 11)) := by ring
      have hpow : err ^ (2 ^ (s - 1)) ≤ err ^ (2 ^ (deg - 1)) :=
        pow_le_pow_of_le_one herr0 herr1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have herrpow : err ^ (2 ^ (s - 1)) = N ^ (-(15 * Kr * 2 ^ s)) := by
        rw [herr, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        congr 1
        push_cast
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
      have h1 := hT1
      have h2 := hT2
      have h3 := hT3
      rw [Real.rpow_sub hN0] at h2 h3
      rw [Real.rpow_sub hN0] at ha2
      have hlin1 : 1 / (2 * (U : ℝ) * gap) ≤ N ^ (Kr ^ 4) / N ^ (Kr ^ 11) / 2 := by
        rw [← Real.rpow_sub hN0]; exact hlin0
      calc ((deg - 1 : ℕ) : ℝ) / (Bw : ℝ) + vdError (deg - 1) Bw U + 1 / (2 * (U : ℝ) * gap)
          ≤ 2 * s * N ^ (-E) + 6 * 2 ^ s * (N ^ E / N ^ (Kr ^ 11)) +
              N ^ (Kr ^ 4) / N ^ (Kr ^ 11) / 2 := by linarith
        _ ≤ N ^ (-(15 * Kr * 2 ^ s)) := by linarith
        _ = err ^ (2 ^ (s - 1)) := herrpow.symm
        _ ≤ err ^ (2 ^ (deg - 1)) := hpow
  -- the radii and the final numerical bound
  set radius : CSampTent order → ℝ := fun i => cw * csampRadius N A order i with hradius
  have hr : ∀ i, 0 < radius i := fun i =>
    mul_pos (by linarith) (csampRadius_pos hN0 A order i)
  have hordT : ∀ i : CSampTent order, (csampRows order).order i ≤ s := fun i => by
    have := i.2.2; have := hord i.1
    change i.2.val + 1 ≤ s
    omega
  have hrlo : ∀ i, N ^ (-((A : ℝ) * s)) ≤ radius i := fun i => by
    have h1 : N ^ (-((A : ℝ) * s)) ≤ csampRadius N A order i := by
      unfold csampRadius
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have : (order i.1 : ℝ) ≤ s := by exact_mod_cast hord i.1
      have : (A : ℝ) * order i.1 ≤ A * s := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
    calc N ^ (-((A : ℝ) * s)) ≤ csampRadius N A order i := h1
      _ = 1 * csampRadius N A order i := (one_mul _).symm
      _ ≤ radius i := mul_le_mul_of_nonneg_right hcw1 (csampRadius_pos hN0 A order i).le
  have hrhalf : ∀ i, radius i ≤ 1 / 2 := fun i => by
    have ho : 1 ≤ order i.1 := Nat.one_le_iff_ne_zero.mpr fun h => by
      have := i.2.2; omega
    have h1 : csampRadius N A order i ≤ N ^ (-(1 : ℝ)) := by
      unfold csampRadius
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
      have ho1 : (1 : ℝ) ≤ order i.1 := by exact_mod_cast ho
      have : (1 : ℝ) ≤ (A : ℝ) * order i.1 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (A : ℝ) * order i.1 := mul_le_mul hA1 ho1 zero_le_one (by positivity)
      linarith
    have h2 : N ^ (-(1 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hN4
    have h3 := csampRadius_pos hN0 A order i
    calc radius i = cw * csampRadius N A order i := rfl
      _ ≤ 2 * (1 / 4) := mul_le_mul hcw2 (h1.trans h2) h3.le (by norm_num)
      _ = 1 / 2 := by norm_num
  have hcardT : (Fintype.card (CSampTent order) : ℝ) ≤ nT := by
    have := csamp_card_tent_le s order hord
    have h2 : s * Fintype.card κ ≤ nT := Nat.mul_le_mul_left s hcard
    exact_mod_cast this.trans h2
  have hIRP : inverseRadiusProduct radius ≤ N ^ Ew := by
    refine (csamp_inverseRadiusProduct_le hcw1 hN1 A s order hord).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    rw [hEw]
    exact mul_le_mul_of_nonneg_left hcardT (by positivity)
  have hIRP0 : 0 ≤ inverseRadiusProduct radius := by
    unfold inverseRadiusProduct
    exact Finset.prod_nonneg fun i _ => (inv_pos.mpr (hr i)).le
  have hsum : ∑ i, 2 / (radius i * (H : ℝ)) ≤ nT * (4 * N ^ ((A : ℝ) * s - 100 * Kr)) := by
    have hterm : ∀ i, 2 / (radius i * (H : ℝ)) ≤ 4 * N ^ ((A : ℝ) * s - 100 * Kr) := by
      intro i
      have hpos : 0 < N ^ (-((A : ℝ) * s)) * (N ^ (100 * Kr) / 2) := by positivity
      calc 2 / (radius i * (H : ℝ)) ≤ 2 / (N ^ (-((A : ℝ) * s)) * (N ^ (100 * Kr) / 2)) :=
            div_le_div_of_nonneg_left (by norm_num) hpos (mul_le_mul (hrlo i) hHlo
              (by positivity) (hr i).le)
        _ = 4 * N ^ ((A : ℝ) * s - 100 * Kr) := by
            rw [Real.rpow_sub hN0, Real.rpow_neg hN0.le]
            field_simp
            ring
    calc ∑ i, 2 / (radius i * (H : ℝ)) ≤ ∑ _i : CSampTent order, 4 * N ^ ((A : ℝ) * s - 100 * Kr) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card (CSampTent order) : ℝ) * (4 * N ^ ((A : ℝ) * s - 100 * Kr)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ nT * (4 * N ^ ((A : ℝ) * s - 100 * Kr)) := by gcongr
  have hfinal : inverseRadiusProduct radius * err +
      inverseRadiusProduct radius * ∑ i, 2 / (radius i * (H : ℝ)) ≤ N ^ (-(20 * Kr)) := by
    have hA1 : inverseRadiusProduct radius * err ≤ N ^ (Ew - 30 * Kr) := by
      rw [Real.rpow_sub hN0, herr, Real.rpow_neg hN0.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hIRP (by positivity)
    have hA2 : inverseRadiusProduct radius * ∑ i, 2 / (radius i * (H : ℝ)) ≤
        4 * nT * N ^ (Ew + (A : ℝ) * s - 100 * Kr) := by
      calc inverseRadiusProduct radius * ∑ i, 2 / (radius i * (H : ℝ))
          ≤ N ^ Ew * (nT * (4 * N ^ ((A : ℝ) * s - 100 * Kr))) :=
            mul_le_mul hIRP hsum (Finset.sum_nonneg fun i _ => by
              have := hr i; positivity) (by positivity)
        _ = 4 * nT * N ^ (Ew + (A : ℝ) * s - 100 * Kr) := by
            rw [show Ew + (A : ℝ) * s - 100 * Kr = Ew + ((A : ℝ) * s - 100 * Kr) by ring,
              Real.rpow_add hN0]
            ring
    linarith
  -- the row tests for the constrained rows alone
  have tests : RowNonresonance value F gap := by
    intro f hf hfb
    have hg : (Sum.elim f (fun _ => (0 : ℤ)) : κ ⊕ ρ → ℤ) ≠ 0 := by
      intro h0
      apply hf
      funext x
      have := congrFun h0 (Sum.inl x)
      simpa using this
    have := hrow (Sum.elim f (fun _ => 0)) hg (fun x => by
      cases x with
      | inl x => simpa using hfb x
      | inr x => simp only [Sum.elim_inr, Int.cast_zero, abs_zero]; positivity)
    simpa [Fintype.sum_sum_type] using this
  have hmult : ∀ i, ((csampRows order).multiplier i : ℝ) ≤ 1 := fun i => by
    simp [csampRows]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, e_zero, mul_one,
      if_true]
    refine le_trans ?_ hfinal
    exact (csampRows order).weight_mean_one value (fun _ => 0) radius hr hrhalf hBpos hUpos hH1 A₀
      hordT zero_le_one hgap0 hmult tests budget hlin
  · rw [if_neg ha0, sub_zero]
    refine le_trans ?_ hfinal
    have avoid : LinearRowAvoidance value (fun _ => 1) (H : ℝ) (∑ i, (a i : ℝ) * resv i) gap := by
      intro f hfb
      have hg : (Sum.elim f a : κ ⊕ ρ → ℤ) ≠ 0 := by
        intro h0
        apply ha0
        funext x
        have := congrFun h0 (Sum.inr x)
        simpa using this
      have := hrow (Sum.elim f a) hg (fun x => by
        cases x with
        | inl x => exact (hfb x).trans hHF
        | inr x => exact (ha x).trans hBF)
      rw [Fintype.sum_sum_type] at this
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      have heq : (∑ i, (a i : ℝ) * resv i) + ∑ x, (f x : ℝ) * ((fun _ => (1 : ℕ)) x : ℝ) * value x =
          ∑ x, (f x : ℝ) * value x + ∑ i, (a i : ℝ) * resv i := by
        simp only [Nat.cast_one, mul_one]; ring
      rw [heq]
      exact this
    exact (csampRows order).weight_twisted_mean value (fun _ => 0) radius hr hrhalf (fun _ => 1)
      (fun i _ => rfl) _ hBpos hUpos hH1 A₀ hordT zero_le_one hgap0 hgap0 hmult tests avoid
      budget hlin

end GelfondSarnak.PisotNumeration
