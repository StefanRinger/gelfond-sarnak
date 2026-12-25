import GelfondSarnak.LocalLaws.RankGridReadoutAux
import GelfondSarnak.LocalLaws.RankGridPhase
import GelfondSarnak.LocalLaws.RankGridAsymp
import GelfondSarnak.Barge.Main

/-!
# The smoothed digit readouts (`PlltDigitReadoutStatement`)

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, paragraphs "The rank
displacement" and "Grids and products":

"For genuine digits Lemma `c:window-reading` gives the required grid at height `ℓ_i = i + 2u`,
with denominator `⌈H^{10}⌉`. For ranks […] its reading at `p_{ℓ_i}(v/c)` equals `d_i(v)`
outside the exceptional grid cells of Haar mass `O(H^{−c₀})`. […] Apply (cllt:readout-error)
after division by `a_*`, with `K = K₀'`, dimension `d` and `B = O(H^{10})` […]. Apply it also
to the failed-cell indicator. All non-zero modes in the three measures are covered by
Statement 1 […]. Hence the mean absolute digit replacement error is `O(H^{−c₁₆})` in all three
measures, including the rank displacement above."

The trigonometric polynomial is `f = a_*·G_{K₀'}`, the Fejér smoothing at `K₀' = ⌈H^{96}⌉` of
the grid reading `G` (`rgReadF`) of `c:window-reading` at the parameter `u` (displacement
constant `C' = C_Y ∑_p |η_p|`), with `a_* = ⌊β⌋`; its coefficients are supported in
`‖k‖_∞ ≤ K₀' ≤ ⌈H^A⌉`, `A = 96d + 1`, and `∑|a_k| ≤ a_*(2K₀' + 1)^d ≤ H^A`.

Deviation from the paper: the paper takes `K₀' = ⌈H^{100(d+1)}⌉`; any `K₀' ≈ H^κ` with
`κ/8 > 10` works (the boundary term is `B K₀'^{−1/8} ≪ H^{10 − κ/8}`), and we take `κ = 96`,
`η = H^{−(96d+1)}` for the Fourier coefficients of the three measures (`K₀'^d η ≪ H^{−1}`).
The finitely many `n` with `P(n) + b < 0` (bounded in terms of `P` only) contribute
`O(log X/X) = O(H^{−1})` (the zero completion).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory UnitAddTorus GelfondSarnak.PisotNumeration GelfondSarnak.Pisot Filter

attribute [local instance] isProbabilityMeasure_volume_circle isProbabilityMeasure_volume_torus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem rgrid_dimP_pos : 1 ≤ dimP β := by
  rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)

theorem rgrid_weight_le_one (ps : Bool) (n : ℕ) :
    (Targets.mainSamplingWeight ps).value n ≤ 1 := by
  cases ps <;> simp only [Targets.mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
    Targets.ArithmeticWeight.value] <;> split_ifs <;> norm_num

/-- `C e^{−c w} ≤ H^{−n}` once `(n+1) log β ≤ c w/u` and `C ≤ H`, `H = β^u`. -/
theorem rgrid_exp_le (hβ : 1 < β) {u w n : ℕ} {cph Cph : ℝ} (hcph : 0 < cph)
    (huw : ((n + 1 : ℕ) : ℝ) * Real.log β / cph * u ≤ w) (hC : max Cph 0 ≤ β ^ u) :
    Cph * Real.exp (-cph * w) ≤ ((β ^ u) ^ n)⁻¹ := by
  have hβ0 : 0 < β := by linarith
  have hlb := Real.log_pos hβ
  have hH0 : 0 < β ^ u := pow_pos hβ0 _
  have hpow : (β ^ u) ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log β * u) := by
    rw [← pow_mul, show ((n + 1 : ℕ) : ℝ) * Real.log β * u = ((u * (n + 1) : ℕ) : ℝ) *
      Real.log β by push_cast; ring, Real.exp_nat_mul, Real.exp_log hβ0]
  have h1 : Real.exp (-cph * w) ≤ ((β ^ u) ^ (n + 1))⁻¹ := by
    rw [hpow, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left huw hcph.le
    rw [show cph * (((n + 1 : ℕ) : ℝ) * Real.log β / cph * u) =
      ((n + 1 : ℕ) : ℝ) * Real.log β * u by field_simp] at this
    linarith
  have h2 : Cph * Real.exp (-cph * w) ≤ max Cph 0 * ((β ^ u) ^ (n + 1))⁻¹ := by
    calc Cph * Real.exp (-cph * w) ≤ max Cph 0 * Real.exp (-cph * w) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max Cph 0 * ((β ^ u) ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  have h3 : max Cph 0 * ((β ^ u) ^ (n + 1))⁻¹ ≤ β ^ u * ((β ^ u) ^ (n + 1))⁻¹ :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  have h4 : β ^ u * ((β ^ u) ^ (n + 1))⁻¹ = ((β ^ u) ^ n)⁻¹ := by
    rw [pow_succ]; field_simp
  linarith

/-- The sample mean of a function dominated by `D·ψ(p_n)` plus `2D` for `n < n₀`. -/
theorem rgrid_sample_mean (ps : Bool) {X : ℝ} (hX : 2 ≤ X) {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (φ : ℕ → ℝ) (ψ : Ω → ℝ) (pt : ℕ → Ω) (n₀ : ℕ) {D : ℝ}
    (hD : 0 ≤ D)
    (hφ : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, φ n ≤ D * ψ (pt n) + (if n < n₀ then 2 * D else 0)) :
    plawMean ps X φ ≤
      D * ∫ q, ψ q ∂(rgPtMeasure (Finset.Icc 1 ⌊X⌋₊)
        (fun n => (Targets.mainSamplingWeight ps).value n /
          (Targets.mainBaseline ⌊X⌋₊ ps : ℝ)) pt) +
        2 * D * n₀ / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
  set B := (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) with hBdef
  set wv := fun n => (Targets.mainSamplingWeight ps).value n with hwv
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) (rgrid_baseline_lower ps hX)
  have hwt : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, 0 ≤ wv n / B :=
    fun n _ => div_nonneg (rgrid_weight_nonneg ps n) hB0.le
  rw [rgrid_integral_pt _ hwt pt ψ]
  unfold plawMean
  rw [← hBdef]
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, wv n * φ n ≤
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (D * (wv n * ψ (pt n)) +
        wv n * (if n < n₀ then 2 * D else 0)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have := mul_le_mul_of_nonneg_left (hφ n hn) (rgrid_weight_nonneg ps n)
    linarith
  have h2 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, wv n * (if n < n₀ then 2 * D else 0) ≤
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (if n < n₀ then 2 * D else 0) := by
    refine Finset.sum_le_sum fun n _ => ?_
    exact mul_le_of_le_one_left (by split_ifs <;> positivity) (rgrid_weight_le_one ps n)
  have h3 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (if n < n₀ then 2 * D else 0) ≤ 2 * D * n₀ := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n < n₀)).card ≤ n₀ := by
      calc ((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n < n₀)).card ≤ (Finset.range n₀).card :=
            Finset.card_le_card fun n hn => Finset.mem_range.2 (Finset.mem_filter.1 hn).2
        _ = n₀ := Finset.card_range n₀
    have : (((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n < n₀)).card : ℝ) ≤ n₀ := by
      exact_mod_cast hc
    nlinarith
  have h4 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (wv n / B) • ψ (pt n) =
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, wv n * ψ (pt n)) / B := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_eq_mul]; ring
  rw [h4, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  rw [div_le_iff₀ hB0]
  have h5 : (D * ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, wv n * ψ (pt n)) / B) + 2 * D * n₀ / B) * B =
      D * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, wv n * ψ (pt n)) + 2 * D * n₀ := by
    field_simp
  rw [h5]
  linarith

/-- The set where the failed-cell indicator is `1` lies in the union of the bad cells. -/
theorem rgrid_bad_subset {ι : Type} {N : ℕ} (hN : 0 < N) (bad : Set (ι → Fin N)) :
    {x : UnitAddTorus ι | rgGridFn N (rgBadF N bad) x = 1} ⊆ ⋃ g ∈ bad, ctorCell N g := by
  classical
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  set g : ι → Fin N := fun i => ⟨rgIdx N x i, rgIdx_lt hN x i⟩
  have hxg : x ∈ ctorCell N g := rgrid_mem_cell_idx hN x
  rw [rgGridFn_of_mem hN _ hxg] at hx
  have hg : g ∈ bad := by
    by_contra hng
    simp only [rgBadF, if_neg hng] at hx
    exact zero_ne_one hx
  exact Set.mem_biUnion hg hxg


/-- `c:window-reading` (grid form, `rgrid_window_grid`) with the denominator `N = ⌈Q^{10}⌉`.
-/
theorem rgrid_window_grid' (hW : WeakFiniteness) (hP : IsPisot β) (C' : ℝ) (hC' : 0 ≤ C') :
    ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∃ N : ℕ, 0 < N ∧
      (N : ℝ) < ((β : ℝ) ^ W) ^ (10 : ℝ) + 1 ∧
      ∃ (read : (Fin (dimP β) → Fin N) → List ℕ) (bad : Set (Fin (dimP β) → Fin N)),
        volume (⋃ g ∈ bad, ctorCell N g) ≤ ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) ∧
          ∀ g ∉ bad, ∀ q ∈ ctorCell N g, ∀ q' : CTorV β,
            (∀ i, dist (q' i) (q i) ≤ C' * ((β : ℝ) ^ W) ^ (-10 : ℝ)) →
            ∀ κ : CTorCoding β q' (2 * W), κ.word.drop W = read g := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨c, C, hc, W₀, hW₀⟩ := rgrid_window_grid hW hP C' hC'
  refine ⟨c, C, hc, W₀, fun W hW => ?_⟩
  obtain ⟨read, bad, hvol, hgood⟩ := hW₀ W hW
  exact ⟨_, Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (pow_pos hβ0 _) _),
    Nat.ceil_lt_add_one (Real.rpow_pos_of_pos (pow_pos hβ0 _) _).le, read, bad, hvol, hgood⟩

/-- The final combination of the error terms. -/
theorem rgrid_final {H D M T R Cs' Cw' cw c₁ : ℝ} (hH : 1 ≤ H) (hD : 0 ≤ D) (hCs' : 0 ≤ Cs')
    (hCw' : 0 ≤ Cw') (hc₁ : c₁ ≤ cw) (hc₁1 : c₁ ≤ 1)
    (hM : M ≤ D * T + R) (hT : T ≤ Cs' * H⁻¹ + Cw' * H ^ (-cw)) (hR : R ≤ H⁻¹) :
    M ≤ (D * (Cs' + Cw') + 1) * H ^ (-c₁) := by
  have h1 : H⁻¹ ≤ H ^ (-c₁) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have h2 : H ^ (-cw) ≤ H ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have h3 : T ≤ (Cs' + Cw') * H ^ (-c₁) := by
    have := mul_le_mul_of_nonneg_left h1 hCs'
    have := mul_le_mul_of_nonneg_left h2 hCw'
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hD
  linarith

set_option maxHeartbeats 4000000 in
/-- Paper: Section `cllt:pisot-inner`, paragraphs "The rank displacement" and "Grids and
products" (`PlltDigitReadoutStatement`): `c:window-reading` (`rgrid_window_grid'`, with
`Barge.weakFiniteness_holds`), the rank displacement (c:rank-displacement)
(`rgrid_digit_system`), (cllt:readout-error) (`rgrid_mean_core`) for the grid reading and the
failed-cell indicator in the three measures, and Statement 1 (`rgrid_pinner`,
`rgrid_pinnerphase`) for the nonzero modes. Exponent `A = 96d + 1`,
`c₁ = min(c_window, 1)`. -/
theorem plltDigitReadout_holds : PlltDigitReadoutStatement := by
  intro β _ hP _hβZ a c hsys P hPint hdeg hlc C₀
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hd : 1 ≤ dimP β := rgrid_dimP_pos
  haveI : Nonempty (Fin (dimP β)) := ⟨⟨0, hd⟩⟩
  have hlb0 : 0 < Real.log β := Real.log_pos hβ
  obtain ⟨hc0, Y, CY, hCY, hY⟩ := rgrid_digit_system hP hsys
  have hηs0 : 0 ≤ ∑ p, |eta β p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC'0 : 0 ≤ CY * ∑ p, |eta β p| := mul_nonneg hCY hηs0
  obtain ⟨cw, Cw, hcw, W₀, hwin⟩ := rgrid_window_grid' Barge.weakFiniteness_holds hP _ hC'0
  obtain ⟨Csm, -, hsm⟩ := rgrid_grid_smoothing (Fin (dimP β))
  obtain ⟨Cs, hCs, hcore⟩ := rgrid_mean_core (Fin (dimP β))
  obtain ⟨C₁, hC₁, hpin⟩ := rgrid_pinner hP
  obtain ⟨cph, Cph, Xph, hcph, hph⟩ := rgrid_pinnerphase hP P.natDegree hdeg
    ((96 * dimP β + 3 : ℕ) : ℝ) (Nat.cast_nonneg _)
  -- eventual nonnegativity of `P`
  have hPr_lc : (P.map (algebraMap ℚ ℝ)).leadingCoeff = (P.leadingCoeff : ℝ) := by
    rw [Polynomial.leadingCoeff_map]; rfl
  have hPr_deg : 0 < (P.map (algebraMap ℚ ℝ)).degree := by
    rw [Polynomial.degree_map]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hPr_deg
      (by rw [hPr_lc]; exact_mod_cast hlc.le)).eventually_ge_atTop 0)
  have hn₀ : ∀ n : ℕ, ⌈R⌉₊ ≤ n → 0 ≤ intEval P n := by
    intro n hn
    have h1 : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hn)
    have h2 := hR n h1
    rw [← rgrid_intEval_cast hPint n] at h2
    exact_mod_cast h2
  -- constants
  set d := dimP β with hd_def
  set D : ℕ := ⌊β⌋₊ with hD_def
  have hD : 1 ≤ D := Nat.le_floor (by rw [Nat.cast_one]; exact hβ.le)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  set lc : ℝ := (P.leadingCoeff : ℝ) with hlc_def
  have hlc0 : 0 < lc := by rw [hlc_def]; exact_mod_cast hlc
  set C' : ℝ := CY * ∑ p, |eta β p| with hC'_def
  set Hmin : ℝ := max (max 2 ((D : ℝ) * 5 ^ d))
    (max (max (c * C₁ * 2 ^ (d - 1) / lc) (2 * C₁ * lc / c)) (max (C₁ * 2 ^ (d - 1)) (max Cph 0)))
    with hHmin_def
  set n₀ : ℕ := ⌈R⌉₊ with hn₀_def
  set C6 : ℝ := 12 * D * n₀ / Real.log 2 with hC6_def
  have ev := (eventually_ge_atTop (max 2 Xph)).and
    ((rgrid_ev_uw hβ hdeg (192 * d + 4) (by positivity)).and
    ((rgrid_ev_uw hβ hdeg (((96 * d + 1 + 1 : ℕ) : ℝ) * Real.log β / cph) (by positivity)).and
    ((rgrid_ev_u_ge hβ hdeg (W₀ + 1)).and
    ((rgrid_ev_H_ge hβ hdeg Hmin).and (rgrid_ev_X hβ hdeg C6)))))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 ev
  refine ⟨((96 * d + 1 : ℕ) : ℝ), min cw 1,
    (D : ℝ) * (2 * Cs * (4 * d + 2 ^ d) + max Cw 0) + 1, X₀, lt_min hcw one_pos,
    fun X hX i hwi hih => ?_⟩
  obtain ⟨hXa, hXb, hXc, hXd, hXe, hXf⟩ := hX₀ X hX
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hXa
  have hXph : Xph ≤ X := le_trans (le_max_right _ _) hXa
  set u := innerU β P.natDegree X with hu_def
  set w := innerW β P.natDegree X with hw_def
  set h := innerLen β P.natDegree X with hh_def
  set H := innerH β P.natDegree X with hH_def
  have hHβ : H = β ^ u := rfl
  have hu1 : 1 ≤ u := by omega
  have hW₀ : W₀ ≤ u := by omega
  have hwu : (192 * d + 4) * u ≤ w := by exact_mod_cast hXb
  have hHmin : Hmin ≤ H := hXe
  have hH2 : 2 ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans hHmin)
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hDH : (D : ℝ) * 5 ^ d ≤ H := (le_max_right _ _).trans ((le_max_left _ _).trans hHmin)
  have hH_1 : c * C₁ * 2 ^ (d - 1) / lc ≤ H :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hHmin))
  have hH_2 : 2 * C₁ * lc / c ≤ H :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hHmin))
  have hH_3 : C₁ * 2 ^ (d - 1) ≤ H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hHmin))
  have hH_4 : max Cph 0 ≤ H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hHmin))
  set ℓ := i + 2 * u with hℓ_def
  have h196 : 196 * u ≤ (192 * d + 4) * u := Nat.mul_le_mul_right _ (by omega)
  have hℓ10 : u * 10 ≤ ℓ := by omega
  have hih' : i < h := by omega
  -- the grid of `c:window-reading`
  obtain ⟨N, hN0, hNlt, read, bad, hvol, hgood⟩ := hwin u hW₀
  have hH10 : ((β : ℝ) ^ u) ^ (10 : ℝ) = H ^ 10 := by
    rw [hHβ, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hN2 : (N : ℝ) ≤ 2 * H ^ 10 := by
    have h1 : (N : ℝ) < H ^ 10 + 1 := by rw [← hH10]; exact hNlt
    have : 1 ≤ H ^ 10 := one_le_pow₀ hH1
    linarith
  set K' := ⌈H ^ 96⌉₊ with hK'_def
  have hK'1 : H ^ 96 ≤ K' := Nat.le_ceil _
  have hK'2 : (K' : ℝ) ≤ 2 * H ^ 96 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ H ^ 96 by positivity)
    have : 1 ≤ H ^ 96 := one_le_pow₀ hH1
    linarith
  have hK'ge2 : 2 ≤ K' := by
    have : (2 : ℝ) ≤ K' := le_trans (le_trans hH2 (le_self_pow₀ hH1 (by norm_num))) hK'1
    exact_mod_cast this
  have hK'ge1 : 1 ≤ K' := by omega
  set F := rgReadF N D bad read with hF_def
  set Fb := rgBadF N bad with hFb_def
  have hF : ∀ g, ‖F g‖ ≤ 1 := rgReadF_norm_le hD bad read
  have hFb : ∀ g, Fb g = 0 ∨ Fb g = 1 := rgBadF_01 bad
  set G := rgGridFn N F with hG_def
  set Gb := rgGridFn N Fb with hGb_def
  set Gs := fejerSmooth K' G with hGs_def
  obtain ⟨-, hGs1, hform, hmass⟩ := hsm N hN0 F hF 0 K' 0 (by simp) hK'ge2 (fun k _ _ => by simp)
  have hKK : K' ≤ ⌈H ^ (((96 * d + 1 : ℕ) : ℝ))⌉₊ := by
    refine Nat.ceil_mono ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_right₀ hH1 (by nlinarith)
  obtain ⟨htrig, hcoefsum⟩ := rgrid_trig D hKK G Gs hform
  have hGsc : Continuous Gs := by
    have : Gs = fun x => ∑ k ∈ torusBox K',
        ((fejerWeight K' k : ℂ) * mFourierCoeff G k) * mFourier k x := funext hform
    rw [this]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (mFourier k).continuous
  have hGm : Measurable G := rgGridFn_measurable N F
  have hGbm : Measurable Gb := rgGridFn_measurable N Fb
  have hGb_le : ∀ q, ‖Gb q‖ ≤ 1 :=
    rgGridFn_norm_le N (fun g => by rcases hFb g with h' | h' <;> simp [h'])
  have hG_le : ∀ q, ‖G q‖ ≤ 1 := rgGridFn_norm_le N hF
  set ψ : CTorV β → ℝ := fun q => ‖Gb q‖ + ‖G q - Gs q‖ with hψ_def
  have hψm : Measurable ψ := hGbm.norm.add (hGm.sub hGsc.measurable).norm
  have hψ0 : ∀ q, 0 ≤ ψ q := fun q => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hψle : ∀ q, ψ q ≤ 3 := fun q => by
    have h1 := hGb_le q
    have h2 : ‖G q - Gs q‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hG_le q, hGs1 q])
    simp only [hψ_def]; linarith
  have hsplit : ∀ ν : Measure (CTorV β), ν Set.univ ≤ 1 →
      ∫ q, ψ q ∂ν = (∫ q, ‖Gb q‖ ∂ν) + ∫ q, ‖G q - Gs q‖ ∂ν := by
    intro ν hν
    haveI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hν ENNReal.one_lt_top⟩
    refine integral_add (Integrable.of_bound hGbm.norm.aestronglyMeasurable 1
      (Eventually.of_forall fun q => by rw [norm_norm]; exact hGb_le q))
      (Integrable.of_bound (hGm.sub hGsc.measurable).norm.aestronglyMeasurable 2
      (Eventually.of_forall fun q => ?_))
    rw [norm_norm]; exact (norm_sub_le _ _).trans (by linarith [hG_le q, hGs1 q])
  set η : ℝ := (H ^ (96 * d + 1))⁻¹ with hη_def
  have herr := rgrid_err_le hH1 (d := d) hN2 hK'1 hK'2 hCs
  have hvol' : volume (⋃ g ∈ bad, ctorCell N g) ≤ ENNReal.ofReal (Cw * H ^ (-cw)) := hvol
  have hvolb : (volume {x : CTorV β | Gb x = 1}).toReal ≤ max Cw 0 * H ^ (-cw) := by
    have h1 : volume {x : CTorV β | Gb x = 1} ≤ ENNReal.ofReal (max Cw 0 * H ^ (-cw)) :=
      (measure_mono (rgrid_bad_subset hN0 bad)).trans (hvol'.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  -- the frequencies of the nonzero modes
  have hfreq : ∀ k : Fin d → ℤ, k ≠ 0 → (∀ p, |k p| ≤ (K' : ℤ)) →
      (β ^ h)⁻¹ * β ^ w * (H ^ (96 * d + 3))⁻¹ ≤ |-(modeFreq β k / β ^ ℓ / c) * lc| ∧
      |-(modeFreq β k / β ^ ℓ / c) * lc| ≤ (β ^ w)⁻¹ * H ^ (96 * d + 3) ∧
      (β ^ h)⁻¹ * (1 / (Real.pi * |modeFreq β k / β ^ ℓ|)) ≤ η := by
    intro k hk hkK
    obtain ⟨hup, hlo⟩ := hpin 1 K' (fun _ => ℓ) (fun _ => k) ℓ ℓ le_rfl hK'ge1
      (fun _ p => hkK p) (fun _ => ⟨le_rfl, le_rfl⟩)
    simp only [Fin.sum_univ_one, Nat.cast_one, mul_one, one_mul] at hup hlo
    have hne : modeFreq β k * (β ^ ℓ)⁻¹ ≠ 0 :=
      mul_ne_zero (xiF_ne_zero hk) (inv_ne_zero (pow_pos hβ0 _).ne')
    have hlo' := hlo hne
    rw [← div_eq_mul_inv] at hup hlo'
    refine rgrid_lam_bounds hβ hd hC₁ hc0 hlc0 hwi hih hwu hK'2 hup hlo' ?_ ?_ hH_3
    · rw [← hHβ]; have := (div_le_iff₀ hlc0).mp hH_1; linarith
    · rw [← hHβ]; have := (div_le_iff₀ hc0).mp hH_2; linarith
  -- the displacement of the rank points
  have hdisp : ∀ v : ℕ, ∀ p, dist (torPt β (i + 2 * u) (Y v) p) (torPt β ℓ ((v : ℝ) / c) p) ≤
      C' * ((β : ℝ) ^ u) ^ (-10 : ℝ) := by
    intro v p
    have hrp : ((β : ℝ) ^ u) ^ (-10 : ℝ) = ((β ^ u) ^ 10)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hpl : (β ^ ℓ)⁻¹ ≤ ((β ^ u) ^ 10)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hβ.le hℓ10)
    have hηp : |eta β p| ≤ ∑ p, |eta β p| :=
      Finset.single_le_sum (f := fun p => |eta β p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
    calc dist (torPt β (i + 2 * u) (Y v) p) (torPt β ℓ ((v : ℝ) / c) p)
        ≤ |Y v - (v : ℝ) / c| / β ^ ℓ * |eta β p| := rgrid_torPt_dist hβ0 ℓ _ _ p
      _ ≤ CY / β ^ ℓ * ∑ p, |eta β p| := by
          gcongr
          exact (hY v).2.2
      _ = C' * (β ^ ℓ)⁻¹ := by rw [hC'_def]; ring
      _ ≤ C' * ((β ^ u) ^ 10)⁻¹ := mul_le_mul_of_nonneg_left hpl hC'0
      _ = C' * ((β : ℝ) ^ u) ^ (-10 : ℝ) := by rw [hrp]
  have hcs : 0 ≤ 2 * Cs * (4 * (d : ℝ) + 2 ^ d) := by positivity
  -- the model integrand
  set T : ℝ → ℂ := fun x =>
    trigEval β ⌈H ^ (((96 * d + 1 : ℕ) : ℝ))⌉₊ (rgCoef β D K' G) (torPt β ℓ x) with hT_def
  have hTc : Continuous T := by
    simp only [hT_def, trigEval]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((mFourier k).continuous.comp (rgrid_torPt_continuous ℓ))
  have hTle : ∀ x, ‖T x‖ ≤ D := fun x => by
    simp only [hT_def]
    rw [htrig, norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_right hD0 (hGs1 _)
  have hφint : IntegrableOn (fun x => ‖((digitAt β x i : ℕ) : ℂ) - T x‖) (Set.Ico 0 (β ^ h)) := by
    have hdm : Measurable fun x : ℝ =>
        ((⌊β * (betaMap β)^[h - 1 - i] (x / β ^ h)⌋₊ : ℕ) : ℂ) :=
      measurable_from_top.comp (Nat.measurable_floor.comp (measurable_const.mul
        (((rgrid_betaMap_measurable β).iterate _).comp (measurable_id.div_const _))))
    have hm : AEStronglyMeasurable (fun x => ‖((digitAt β x i : ℕ) : ℂ) - T x‖)
        (volume.restrict (Set.Ico 0 (β ^ h))) := by
      refine ((hdm.sub hTc.measurable).norm.aestronglyMeasurable).congr ?_
      refine (ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun x hx => ?_)
      simp only [Pi.sub_apply]
      rw [rgrid_digitAt_eqOn hβ hih' hx]
    refine Integrable.of_bound hm (2 * D)
      ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun x hx => ?_))
    rw [norm_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast]
    have : (digitAt β x i : ℝ) ≤ D := by exact_mod_cast digitAt_le hβ hx.1 i
    linarith [hTle x]
  refine ⟨rgCoef β D K' G, ?_, ?_, ?_, ?_, ?_⟩
  · -- the coefficient mass
    rw [hcoefsum, Real.rpow_natCast]
    rw [Fintype.card_fin] at hmass
    have h1 := mul_le_mul_of_nonneg_left hmass hD0
    have h2 : (2 * (K' : ℝ) + 1) ≤ 5 * H ^ 96 := by
      have : 1 ≤ H ^ 96 := one_le_pow₀ hH1
      linarith
    have h3 : (2 * (K' : ℝ) + 1) ^ d ≤ (5 * H ^ 96) ^ d := pow_le_pow_left₀ (by positivity) h2 d
    have h4 : (5 * H ^ 96) ^ d = 5 ^ d * H ^ (96 * d) := by rw [mul_pow, ← pow_mul]
    have h5 : (D : ℝ) * (5 ^ d * H ^ (96 * d)) ≤ H * H ^ (96 * d) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hDH (by positivity)
    have h6 : H * H ^ (96 * d) = H ^ (96 * d + 1) := by ring
    have h7 := mul_le_mul_of_nonneg_left h3 hD0
    rw [h4] at h7
    linarith
  · -- the sup bound
    intro q
    rw [htrig q, norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_right hD0 (hGs1 q)
  · -- the two samples
    intro ps b _hb
    set B := (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) with hB_def
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlX : 0 < Real.log X := Real.log_pos (by linarith)
    have hBlow := rgrid_baseline_lower ps hX2
    have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hBlow
    set pt : ℕ → CTorV β := fun n => torPt β ℓ (((intEval P n + b : ℤ) : ℝ) / c) with hpt_def
    set wt : ℕ → ℝ := fun n => (Targets.mainSamplingWeight ps).value n / B with hwt_def
    have hwt : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, 0 ≤ wt n :=
      fun n _ => div_nonneg (rgrid_weight_nonneg ps n) hB0.le
    set ν := rgPtMeasure (Finset.Icc 1 ⌊X⌋₊) wt pt with hν_def
    have hν1 : ν Set.univ ≤ 1 := by
      rw [hν_def, rgrid_pt_univ _ hwt pt]
      have hs : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, wt n = 1 := by
        have h1 := Targets.mainSamplingWeight_sum ⌊X⌋₊ ps
        have h2 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Targets.mainSamplingWeight ps).value n = B := by
          exact_mod_cast h1
        simp only [hwt_def]
        rw [← Finset.sum_div, h2, div_self hB0.ne']
      rw [hs, ENNReal.ofReal_one]
    have hνF : ∀ k : Fin d → ℤ, k ≠ 0 → (∀ p, |k p| ≤ (K' : ℤ)) →
        ‖∫ q, mFourier k q ∂ν‖ ≤ η := by
      intro k hk hkK
      obtain ⟨hlo, hup, -⟩ := hfreq k hk hkK
      have hH_A : H ^ (((96 * d + 3 : ℕ) : ℝ)) = H ^ (96 * d + 3) := Real.rpow_natCast _ _
      rw [hν_def, rgrid_integral_pt _ hwt pt]
      have hsf := rgrid_sample_fourier ps X hPint b c ℓ k
      simp only [hwt_def, hpt_def]
      rw [hsf]
      refine (hph X hXph 1 0 0 (-(modeFreq β k / β ^ ℓ / c) * lc)
        (rgPhase (modeFreq β k / β ^ ℓ) P b c) le_rfl ?_ ?_ ?_ ?_
        (rgPhase_natDegree _ _ _ _) ?_ ps).trans ?_
      · rw [hH_A, Nat.cast_one]; exact one_le_pow₀ hH1
      · intro p; simp only [Pi.zero_apply, abs_zero, Int.cast_zero]; positivity
      · rw [hH_A]; exact hlo
      · rw [hH_A]; exact hup
      · rw [rgPhase_coeff _ P hdeg]; simp [hlc_def]
      · exact rgrid_exp_le hβ hcph hXc hH_4
    have hc1 := hcore N hN0 F Fb hF hFb ν K' η hν1 hK'ge2 hνF
    rw [Fintype.card_fin] at hc1
    have hpoint : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ‖((a (intEval P n + b).toNat i : ℕ) : ℂ) -
          trigEval β ⌈H ^ (((96 * d + 1 : ℕ) : ℝ))⌉₊ (rgCoef β D K' G) (pt n)‖ ≤
        (D : ℝ) * ψ (pt n) + (if n < n₀ then 2 * (D : ℝ) else 0) := by
      intro n _
      rw [htrig]
      by_cases hn : n < n₀
      · rw [if_pos hn]
        have h1 : ‖((a (intEval P n + b).toNat i : ℕ) : ℂ) - D * Gs (pt n)‖ ≤ 2 * D := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, (hY _).2.1 i]
          have hdl : (digitAt β (Y (intEval P n + b).toNat) i : ℝ) ≤ D := by
            exact_mod_cast digitAt_le hβ (hY _).1 i
          have := mul_le_of_le_one_right hD0 (hGs1 (pt n))
          linarith
        have := mul_nonneg hD0 (hψ0 (pt n))
        linarith
      · rw [if_neg hn, add_zero]
        have hv0 : 0 ≤ intEval P n + b := add_nonneg (hn₀ n (not_lt.mp hn)) (Nat.cast_nonneg _)
        have hv'r : (((intEval P n + b : ℤ)) : ℝ) = (((intEval P n + b).toNat : ℕ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hv0).symm
        have hptn : pt n = torPt β ℓ ((((intEval P n + b).toNat : ℕ) : ℝ) / c) := by
          simp only [hpt_def]; rw [hv'r]
        rw [(hY _).2.1 i, hptn]
        refine le_trans (rgrid_point_bound hN0 hD bad read Gs _ _
          (digitAt_le hβ (hY _).1 i) ?_) (le_of_eq ?_)
        · intro g hg hcell
          exact rgrid_read_digit hP hu1 (hgood g hg _ hcell) (hY _).1 i (hdisp _)
        · exact (mul_add _ _ _).symm
    have hmean := rgrid_sample_mean ps hX2 _ ψ pt n₀ hD0 hpoint
    have hneg : 2 * (D : ℝ) * n₀ / B ≤ H⁻¹ := by
      have k1 : 12 * (D : ℝ) * n₀ * H * Real.log X ≤ X * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hXf hl2.le
        have e : C6 * H * Real.log X * Real.log 2 = 12 * (D : ℝ) * n₀ * H * Real.log X := by
          rw [hC6_def]; field_simp
        linarith
      have k2 : 2 * (D : ℝ) * n₀ ≤ H⁻¹ * (Real.log 2 / 6 * X / Real.log X) := by
        rw [show H⁻¹ * (Real.log 2 / 6 * X / Real.log X) =
          (X * Real.log 2) / (6 * H * Real.log X) by field_simp]
        rw [le_div_iff₀ (by positivity)]
        linarith
      have k3 : H⁻¹ * (Real.log 2 / 6 * X / Real.log X) ≤ H⁻¹ * B :=
        mul_le_mul_of_nonneg_left hBlow (by positivity)
      rw [div_le_iff₀ hB0]
      linarith
    rw [hsplit ν hν1] at hmean
    refine rgrid_final hH1 hD0 hcs (le_max_right _ _) (min_le_left _ _) (min_le_right _ _)
      hmean ?_ hneg
    linarith
  · -- integrability on the model interval
    exact hφint
  · -- the model
    set νM := rgModelMeasure β ℓ h with hνM_def
    have hνM1 : νM Set.univ ≤ 1 := le_of_eq (rgrid_model_univ hβ0 ℓ h)
    have hνMF : ∀ k : Fin d → ℤ, k ≠ 0 → (∀ p, |k p| ≤ (K' : ℤ)) →
        ‖∫ q, mFourier k q ∂νM‖ ≤ η := fun k hk hkK =>
      (rgrid_model_fourier hβ0 ℓ h k (xiF_ne_zero hk)).trans (hfreq k hk hkK).2.2
    have hc2 := hcore N hN0 F Fb hF hFb νM K' η hνM1 hK'ge2 hνMF
    rw [Fintype.card_fin] at hc2
    have hψint : IntegrableOn (fun x => ψ (torPt β ℓ x)) (Set.Ico 0 (β ^ h)) :=
      Integrable.of_bound (hψm.comp (rgrid_torPt_continuous ℓ).measurable).aestronglyMeasurable 3
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]; exact hψle _)
    have hle : ∫ x in Set.Ico 0 (β ^ h), ‖((digitAt β x i : ℕ) : ℂ) - T x‖ ≤
        ∫ x in Set.Ico 0 (β ^ h), (D : ℝ) * ψ (torPt β ℓ x) := by
      refine setIntegral_mono_on hφint (hψint.const_mul _) measurableSet_Ico fun x hx => ?_
      simp only [hT_def]
      rw [htrig]
      refine le_trans (rgrid_point_bound hN0 hD bad read Gs _ _ (digitAt_le hβ hx.1 i) ?_)
        (le_of_eq (mul_add _ _ _).symm)
      intro g hg hcell
      exact rgrid_read_digit hP hu1 (hgood g hg _ hcell) hx.1 i
        (fun p => le_trans (le_of_eq (dist_self _)) (mul_nonneg hC'0 (by positivity)))
    have hmodel : (β ^ h)⁻¹ * ∫ x in Set.Ico 0 (β ^ h), (D : ℝ) * ψ (torPt β ℓ x) =
        (D : ℝ) * ∫ q, ψ q ∂νM := by
      rw [integral_const_mul, rgrid_model_integral hβ0 ℓ h hψm.stronglyMeasurable, smul_eq_mul]
      ring
    have hM : modelMean β h (fun x => ‖((digitAt β x i : ℕ) : ℂ) - T x‖) ≤
        (D : ℝ) * ((∫ q, ‖Gb q‖ ∂νM) + ∫ q, ‖G q - Gs q‖ ∂νM) + 0 := by
      unfold modelMean
      rw [add_zero, ← hsplit νM hνM1, ← hmodel]
      exact mul_le_mul_of_nonneg_left hle (inv_pos.mpr (pow_pos hβ0 h)).le
    refine rgrid_final hH1 hD0 hcs (le_max_right _ _) (min_le_left _ _) (min_le_right _ _)
      hM ?_ (inv_pos.mpr hH0).le
    linarith

end GelfondSarnak.LocalLaws
