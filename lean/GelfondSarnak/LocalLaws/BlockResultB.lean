import GelfondSarnak.LocalLaws.BlockResultA
import GelfondSarnak.LocalLaws.ToolsLattice

/-!
# Theorem `cllt:blockresult`: (i) second estimate, (iii), (iv) and the assembly

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-transfer`, "Completion of the four
assertions": "For the second estimate of (i) use Lemma `cllt:blockcentral` for
`|θ| ≤ A_0√(log L/L)`; beyond, the first estimate makes the normalized sum `O(L^{-5})` once
`A_0` is large, and so is the Gaussian. [...] For (iii) use Lemma `a:lattice-inversion` with
dimension and lattice one, `m = μL`, `Σ = vL`, `w = ⌈(log L)^5⌉`, `δ = 0`; the error is
`O(wT_0² + L^{-5}) = O((log L)^6/L)`. For (iv), at `X = φ^{k/(sμ)}` the main term for primes is
a positive constant times `L^{-1/2}`, larger than the error for large `k`."

* `br_large_norm`: the normalized first estimate `O(L⁵ exp(−c'L‖θ‖²))`;
* `br_far_bound`: off the central range the normalized sum and the Gaussian are `O(|θ|)`
  (adapted from `bg_far_bound`, `LocalLaws/BergmanFinalSmall.lean`);
* `blockResultIb_of`: (i), second estimate, with `E₁ = 0` (adapted from
  `bergmanSmallFreqSharp_of_compare`);
* `blockResultIII_of`: (iii), by `latticeInversion_holds` (adapted from
  `bergmanLocalLaw_of_compare`, `LocalLaws/BergmanFinalLocal.lean`; the lattice width
  `w + 1` is used in place of `w`);
* `blockResultIV_of`: (iv) from (iii) (adapted from `bergmanPrimeValues_of_localLaw`);
* **`blockResult_of_transfer : BlockTransferStatement → BlockResultStatement`**.

The files `LocalLaws/BergmanFinal*.lean` import `MainTheorems.Main`, so the small auxiliary lemmas are
copied here under `br_` names.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Filter GelfondSarnak.PisotNumeration GelfondSarnak.Targets Matrix

open scoped goldenRatio

/-! ### Auxiliary lemmas (copies from `BergmanFinalCF.lean`, `BergmanFinalSmall.lean`) -/

/-- Copy of `bg_abs_le_distZ`. -/
theorem br_abs_le_distZ {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| ≤ distZ x := by
  unfold distZ
  rcases eq_or_ne (round x) 0 with h | h
  · rw [h]; simp
  · have h1 : (1 : ℝ) ≤ |((round x : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    have h2 : |((round x : ℤ) : ℝ)| ≤ |x - round x| + |x| := by
      have := abs_sub_abs_le_abs_sub ((round x : ℤ) : ℝ) x
      rw [abs_sub_comm] at this
      linarith [abs_sub_comm x ((round x : ℤ) : ℝ)]
    linarith

/-- Copy of `bg_logpow_le`. -/
theorem br_logpow_le (n : ℕ) (k : ℝ) : ∀ᶠ L in atTop, k * Real.log L ^ n ≤ L := by
  have hk : 0 < |k| + 1 := by positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := n)).bound (c := 1 / (|k| + 1)) (by positivity)
  filter_upwards [h1, eventually_ge_atTop 0] with L h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg h2] at h1
  calc k * Real.log L ^ n ≤ |k| * |Real.log L ^ n| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |k| * (1 / (|k| + 1) * L) := mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
    _ = L * (|k| / (|k| + 1)) := by field_simp
    _ ≤ L * 1 := by
        apply mul_le_mul_of_nonneg_left _ h2
        rw [div_le_one hk]; linarith
    _ = L := mul_one _

/-- `bg_w_le` for `w = ⌈(log L)^5⌉`. -/
theorem br_w_le (a k : ℝ) (ha : 0 < a) :
    ∀ᶠ L in atTop, k * ((blockW L : ℝ) + 1) ≤ L ^ a := by
  have hk : 0 < |k| + 1 := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop 5 ha).bound (c := 1 / (2 * (|k| + 1))) (by positivity)
  have h2 := (tendsto_rpow_atTop ha).eventually_ge_atTop (4 * (|k| + 1))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with L h1 h2 h3
  have hlog : 0 ≤ Real.log L := Real.log_nonneg h3
  have hLa : 0 ≤ L ^ a := by positivity
  have e5 : Real.log L ^ (5 : ℝ) = Real.log L ^ (5 : ℕ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e5, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg hLa] at h1
  have hw : (blockW L : ℝ) ≤ Real.log L ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hku : |k| * Real.log L ^ 5 ≤ L ^ a / 2 := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
    calc |k| * Real.log L ^ 5 ≤ |k| * (1 / (2 * (|k| + 1)) * L ^ a) := this
      _ = L ^ a / 2 * (|k| / (|k| + 1)) := by field_simp
      _ ≤ L ^ a / 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one hk]; linarith
      _ = L ^ a / 2 := mul_one _
  calc k * ((blockW L : ℝ) + 1) ≤ |k| * ((blockW L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self k) (by positivity)
    _ ≤ |k| * (Real.log L ^ 5 + 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg k)
    _ ≤ L ^ a := by nlinarith [abs_nonneg k]

/-- Copy of `bg_A0_choice`: `A₀ ≥ 1` and `κA₀² ≥ 12`. -/
theorem br_A0_choice {κ : ℝ} (hκ : 0 < κ) :
    1 ≤ Real.sqrt (12 / κ) + 1 ∧ 12 ≤ κ * (Real.sqrt (12 / κ) + 1) ^ 2 := by
  have h0 := Real.sqrt_nonneg (12 / κ)
  refine ⟨by linarith, ?_⟩
  have h2 : 12 / κ ≤ (Real.sqrt (12 / κ) + 1) ^ 2 := by
    calc 12 / κ = Real.sqrt (12 / κ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (Real.sqrt (12 / κ) + 1) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  rwa [div_le_iff₀ hκ, mul_comm] at h2

/-! ### The normalized first estimate -/

lemma br_log2X {X : ℝ} (hX : 2 ≤ X) : Real.log (2 * X) ≤ 2 * Real.log X := by
  have hX0 : 0 < X := by linarith
  rw [Real.log_mul (by norm_num) hX0.ne']
  have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  linarith

lemma br_card_lower (ps : Bool) {X : ℝ} (hX : 2 ≤ X) :
    Real.log 2 / 6 * X / Real.log X ≤ ((blockSample ps X).card : ℝ) := by
  rw [bcB_card_eq]; exact PisotResidues.rc_baseline_lower ps hX

lemma br_card_pos (ps : Bool) {X : ℝ} (hX : 2 ≤ X) : 0 < ((blockSample ps X).card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hX0 : 0 < X := by linarith
  exact lt_of_lt_of_le (by positivity) (br_card_lower ps hX)

/-- Paper: "Completion of the four assertions": after normalization the first estimate of (i)
is `O(L⁵ exp(−c'L‖θ‖²))` (`B(X) ≫ X/log X`, `log X ≍ L`). -/
theorem br_large_norm (D : BlockData) (hIa : BlockResultIa D) :
    ∃ c' AL : ℝ, 0 < c' ∧ 0 ≤ AL ∧ ∀ (ps : Bool) (X : ℝ), 2 ≤ X → ∀ θ : ℝ,
      ‖blockMean ps X (fun n => eR (θ * D.score n))‖ ≤
        AL * D.L X ^ 5 * Real.exp (-(c' * D.L X * distZ θ ^ 2)) := by
  obtain ⟨c, hc, C, hb⟩ := hIa
  set s : ℝ := (D.P.natDegree : ℝ) with hs
  have hs1 : (1 : ℝ) ≤ s := by rw [hs]; exact_mod_cast D.P_deg
  set ℓ := Real.log φ with hℓ
  have hℓ0 : 0 < ℓ := blk_logphi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c * ℓ / s, |C| * (6 / Real.log 2) * 16 * (ℓ / s) ^ 5, by positivity, by positivity,
    fun ps X hX θ => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hB := br_card_lower ps hX
  have hBpos := br_card_pos ps hX
  have hL : D.L X = s / ℓ * Real.log X := by
    unfold BlockData.L plawL; rw [Real.logb]; ring
  have hE : Real.exp (-(c * ℓ / s * D.L X * distZ θ ^ 2)) =
      Real.exp (-(c * distZ θ ^ 2 * Real.log X)) := by
    congr 1; rw [hL]; field_simp
  have hmean : blockMean ps X (fun n => eR (θ * D.score n)) =
      blockExpSum D ps X θ / ((blockSample ps X).card : ℂ) := by
    unfold blockMean blockExpSum; rw [div_eq_inv_mul]
  rw [hE, hmean, hL, norm_div, Complex.norm_natCast, div_le_iff₀ hBpos]
  set Ex := Real.exp (-(c * distZ θ ^ 2 * Real.log X)) with hEx
  have hEx0 : 0 ≤ Ex := Real.exp_nonneg _
  have h2X := br_log2X hX
  have hlog2X0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc ‖blockExpSum D ps X θ‖ ≤ C * X * Real.log (2 * X) ^ 4 * Ex := hb ps X hX θ
    _ ≤ |C| * X * (2 * Real.log X) ^ 4 * Ex := by
        gcongr
        exact le_abs_self C
    _ = |C| * (6 / Real.log 2) * 16 * (ℓ / s) ^ 5 * (s / ℓ * Real.log X) ^ 5 * Ex *
          (Real.log 2 / 6 * X / Real.log X) := by
        field_simp
        ring
    _ ≤ |C| * (6 / Real.log 2) * 16 * (ℓ / s) ^ 5 * (s / ℓ * Real.log X) ^ 5 * Ex *
          ((blockSample ps X).card : ℝ) := by gcongr

/-! ### The off-central range -/

/-- On `A₀√(log L/L) < |θ| ≤ 1/2`, with `min(c', 2π²v)A₀² ≥ 12`, the normalized sum and the
Gaussian are `O(L^{−5})`, hence `O(|θ|)` (adapted from `bg_far_bound`). -/
theorem br_far_bound {μ v c' AL κ A₀ L θ : ℝ} {N : ℂ} (hAL : 0 ≤ AL) (hκc : κ ≤ c')
    (hκv : κ ≤ 2 * Real.pi ^ 2 * v) (hκ : 0 < κ) (hA₀1 : 1 ≤ A₀) (hA₀κ : 12 ≤ κ * A₀ ^ 2)
    (hL1 : 1 ≤ L) (hlog1 : 1 ≤ Real.log L) (hθhalf : |θ| ≤ 1 / 2)
    (hsmall : A₀ * Real.sqrt (Real.log L / L) < |θ|)
    (hN : ‖N‖ ≤ AL * L ^ 5 * Real.exp (-(c' * L * distZ θ ^ 2))) :
    ‖N - eR (θ * μ * L) * (Real.exp (-(2 * Real.pi ^ 2 * v * L * θ ^ 2)) : ℂ)‖ ≤
      (AL + 1) * |θ| := by
  have hL0 : 0 < L := by linarith
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hd : |θ| ≤ distZ θ := br_abs_le_distZ hθhalf
  have hq : 0 ≤ Real.log L / L := div_nonneg (by linarith) hL0.le
  have hLθ : A₀ ^ 2 * Real.log L ≤ L * θ ^ 2 := by
    have h1 : (A₀ * Real.sqrt (Real.log L / L)) ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (by positivity) hsmall.le 2
    rw [mul_pow, Real.sq_sqrt hq] at h1
    have := mul_le_mul_of_nonneg_left h1 hL0.le
    rwa [show L * (A₀ ^ 2 * (Real.log L / L)) = A₀ ^ 2 * Real.log L by field_simp] at this
  have h12 : 12 * Real.log L ≤ κ * (L * θ ^ 2) := by
    have : 12 * Real.log L ≤ κ * A₀ ^ 2 * Real.log L :=
      mul_le_mul_of_nonneg_right hA₀κ (by linarith)
    have h2 : κ * (A₀ ^ 2 * Real.log L) ≤ κ * (L * θ ^ 2) :=
      mul_le_mul_of_nonneg_left hLθ hκ.le
    linarith
  have hL12 : Real.exp (-(12 * Real.log L)) = L ^ (-(12 : ℝ)) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  have hexp1 : Real.exp (-(c' * L * distZ θ ^ 2)) ≤ L ^ (-(12 : ℝ)) := by
    rw [← hL12]
    apply Real.exp_le_exp.2
    have hd2 : θ ^ 2 ≤ distZ θ ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ hθ0 hd 2
    have : κ * (L * θ ^ 2) ≤ c' * L * distZ θ ^ 2 := by
      calc κ * (L * θ ^ 2) ≤ c' * (L * θ ^ 2) := by gcongr
        _ ≤ c' * (L * distZ θ ^ 2) := by gcongr; linarith
        _ = c' * L * distZ θ ^ 2 := by ring
    linarith
  have hexp2 : Real.exp (-(2 * Real.pi ^ 2 * v * L * θ ^ 2)) ≤ L ^ (-(12 : ℝ)) := by
    rw [← hL12]
    apply Real.exp_le_exp.2
    have : κ * (L * θ ^ 2) ≤ 2 * Real.pi ^ 2 * v * L * θ ^ 2 := by
      calc κ * (L * θ ^ 2) ≤ 2 * Real.pi ^ 2 * v * (L * θ ^ 2) := by gcongr
        _ = 2 * Real.pi ^ 2 * v * L * θ ^ 2 := by ring
    linarith
  have h57 : L ^ (5 : ℕ) * L ^ (-(12 : ℝ)) = L ^ (-(7 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; norm_num
  have h75 : L ^ (-(7 : ℝ)) ≤ L ^ (-(5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h125 : L ^ (-(12 : ℝ)) ≤ L ^ (-(5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h5 : L ^ (-(5 : ℝ)) ≤ |θ| := by
    have h1 : L ^ (-(5 : ℝ)) ≤ L ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : L ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (Real.log L / L) := by
      rw [Real.rpow_neg hL0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
      apply Real.sqrt_le_sqrt
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hlog1 hL0.le
    have h3 : Real.sqrt (Real.log L / L) ≤ A₀ * Real.sqrt (Real.log L / L) := by
      have := Real.sqrt_nonneg (Real.log L / L)
      nlinarith
    linarith
  have hN' : ‖N‖ ≤ AL * L ^ (-(5 : ℝ)) := by
    refine hN.trans ?_
    calc AL * L ^ 5 * Real.exp (-(c' * L * distZ θ ^ 2))
        ≤ AL * (L ^ 5 * L ^ (-(12 : ℝ))) := by rw [mul_assoc]; gcongr
      _ = AL * L ^ (-(7 : ℝ)) := by rw [h57]
      _ ≤ AL * L ^ (-(5 : ℝ)) := mul_le_mul_of_nonneg_left h75 hAL
  have hG : ‖eR (θ * μ * L) * (Real.exp (-(2 * Real.pi ^ 2 * v * L * θ ^ 2)) : ℂ)‖ ≤
      L ^ (-(5 : ℝ)) := by
    rw [norm_mul, bc_eR_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hexp2.trans h125
  calc ‖N - eR (θ * μ * L) * (Real.exp (-(2 * Real.pi ^ 2 * v * L * θ ^ 2)) : ℂ)‖
      ≤ AL * L ^ (-(5 : ℝ)) + L ^ (-(5 : ℝ)) := (norm_sub_le _ _).trans (add_le_add hN' hG)
    _ = (AL + 1) * L ^ (-(5 : ℝ)) := by ring
    _ ≤ (AL + 1) * |θ| := by gcongr

/-! ### (i), second estimate -/

/-- Paper: Theorem `cllt:blockresult` (i), second estimate, with `E₁ = 0`: Lemma
`cllt:blockcentral` on `|θ| ≤ A₀√(log L/L)` and the first estimate beyond (adapted from
`bergmanSmallFreqSharp_of_compare`). -/
theorem blockResultIb_of (D : BlockData) (hspan : BlockSpan D.m D.F) (hIa : BlockResultIa D) :
    BlockResultIb D := by
  intro ν η hν0 hν hη0 hην
  obtain ⟨c', AL, hc', hAL, hlarge⟩ := br_large_norm D hIa
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hvpos, -⟩ := blockMarkov_holds D.m D.m_pos D.F
  have hv : 0 < D.var := hvpos hspan
  set κ := min c' (2 * Real.pi ^ 2 * D.var) with hκdef
  have hκ : 0 < κ := lt_min hc' (by positivity)
  obtain ⟨hA₀1, hA₀κ⟩ := br_A0_choice hκ
  set A₀ := Real.sqrt (12 / κ) + 1 with hA₀def
  obtain ⟨Ac, Xc, hcen⟩ := blockCentral_holds D A₀ (by positivity)
  have hy : 0 < 1 / 2 - η := by linarith
  have hev : ∀ᶠ X in atTop, 2 ≤ X ∧ Xc ≤ X ∧ (3 ≤ D.L X ∧ 1 ≤ Real.log (D.L X) ∧
      1 * ((blockW (D.L X) : ℝ) + 1) ≤ D.L X ^ ν ∧ D.L X ^ (-(1 / 2 - η)) ∈ Set.Iic (1 / 2 : ℝ)) := by
    have hL : ∀ᶠ L in atTop, 3 ≤ L ∧ 1 ≤ Real.log L ∧ 1 * ((blockW L : ℝ) + 1) ≤ L ^ ν ∧
        L ^ (-(1 / 2 - η)) ∈ Set.Iic (1 / 2 : ℝ) :=
      (eventually_ge_atTop 3).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
        ((br_w_le ν 1 hν0).and
          ((tendsto_rpow_neg_atTop hy).eventually (Iic_mem_nhds (by norm_num)))))
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Xc,
      (bc_L_tendsto D.P_deg).eventually hL] with X h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 hev
  refine ⟨|Ac| + AL + 1, X₁, fun ps X hX θ hθ => ?_⟩
  obtain ⟨hX2, hXc, hL3, hlog1, hwν, hhalf⟩ := hX₁ X hX
  rw [one_mul] at hwν
  rw [Set.mem_Iic] at hhalf
  have hcfX := hcen ps X hXc θ
  have hlargeX := hlarge ps X hX2 θ
  set M := blockMean ps X (fun n => eR (θ * D.score n)) with hM
  set L := D.L X with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hLν : 1 ≤ L ^ ν := Real.one_le_rpow hL1 hν0.le
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hθhalf : |θ| ≤ 1 / 2 := by
    refine hθ.trans ?_
    rw [show η - 1 / 2 = -(1 / 2 - η) by ring]; exact hhalf
  set G : ℂ := (Real.exp (-(2 * Real.pi ^ 2 * D.var * L * θ ^ 2)) : ℂ) with hG
  have hC0 : 0 ≤ |Ac| + AL + 1 := by linarith [abs_nonneg Ac]
  have hbound : ‖M - eR (θ * D.mu * L) * G‖ ≤ (|Ac| + AL + 1) * |θ| * L ^ ν := by
    by_cases hsmall : |θ| ≤ A₀ * Real.sqrt (Real.log L / L)
    · refine (hcfX hsmall).trans ?_
      have hw : (blockW L : ℝ) ≤ L ^ ν := by linarith
      calc Ac * |θ| * (blockW L : ℝ) ≤ |Ac| * |θ| * L ^ ν := by
            gcongr
            · exact le_abs_self Ac
        _ ≤ (|Ac| + AL + 1) * |θ| * L ^ ν := by gcongr; linarith
    · push Not at hsmall
      have h := br_far_bound (μ := D.mu) (v := D.var) hAL (min_le_left _ _) (min_le_right _ _)
        hκ hA₀1 hA₀κ hL1 hlog1 hθhalf hsmall hlargeX
      refine h.trans ?_
      have h1 : (AL + 1) * |θ| ≤ (|Ac| + AL + 1) * |θ| := by
        gcongr; linarith [abs_nonneg Ac]
      have h2 : (|Ac| + AL + 1) * |θ| * 1 ≤ (|Ac| + AL + 1) * |θ| * L ^ ν :=
        mul_le_mul_of_nonneg_left hLν (mul_nonneg hC0 hθ0)
      linarith
  refine ⟨0, eR (-(θ * D.mu * L)) * (M - eR (θ * D.mu * L) * G), ?_, ?_, ?_⟩
  · rw [norm_zero]
    exact mul_nonneg hC0 (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (pow_nonneg hθ0 3)))
  · rw [norm_mul, bc_eR_norm, one_mul]
    exact hbound
  · have h1 : eR (θ * D.mu * L) * eR (-(θ * D.mu * L)) = 1 := by
      rw [← bc_eR_add, add_neg_cancel]; simp [eR]
    rw [show -(2 * Real.pi ^ 2 * D.var * θ ^ 2 * L) = -(2 * Real.pi ^ 2 * D.var * L * θ ^ 2) by
      ring, ← hG]
    linear_combination (-(M - eR (θ * D.mu * L) * G)) * h1

/-! ### (iii): the one-dimensional lattice data -/

/-- The integer vector `f(P(n))` of dimension one. -/
def brSvec (D : BlockData) : ℕ → Fin 1 → ℤ := fun n _ => D.score n

/-- The lattice `ℤ` (`D = 1`). -/
def brDm : Fin 1 → ℕ := fun _ => 1

/-- `Σ = vL`. -/
def brSig (v L : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => v * L

/-- The sample as a probability measure on `ℕ`. -/
def brSmp (ps : Bool) (X : ℝ) : Measure ℕ :=
  ostPtMeasure (blockSample ps X) (fun _ => ((blockSample ps X).card : ℝ)⁻¹) id

lemma br_smp_wt (ps : Bool) (X : ℝ) :
    ∀ n ∈ blockSample ps X, (0 : ℝ) ≤ ((blockSample ps X).card : ℝ)⁻¹ :=
  fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)

theorem br_smp_prob (ps : Bool) {X : ℝ} (hX : 2 ≤ X) : IsProbabilityMeasure (brSmp ps X) := by
  constructor
  have hpos := br_card_pos ps hX
  rw [brSmp, ost_pt_univ _ (br_smp_wt ps X) id, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]

theorem br_residue_univ (S : ℕ → Fin 1 → ℤ) (r : Fin 1 → ℤ) :
    latResidueSet S brDm r = Set.univ := by
  ext n
  simp [latResidueSet, brDm, Int.ModEq]

theorem br_latFourier (D : BlockData) (ps : Bool) (X : ℝ) (r : Fin 1 → ℤ) (t : Fin 1 → ℝ) :
    latFourier (brSmp ps X) (brSvec D) brDm r t =
      blockMean ps X (fun n => eR (t 0 * D.score n)) := by
  unfold latFourier
  rw [br_residue_univ, Measure.restrict_univ, brSmp, ost_integral_pt _ (br_smp_wt ps X)]
  unfold blockMean
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Fin.sum_univ_one, ← eR_eq_e, Complex.real_smul]
  push_cast
  rfl

theorem br_latMass (D : BlockData) (ps : Bool) {X : ℝ} (hX : 2 ≤ X) (r : Fin 1 → ℤ) :
    latMass (brSmp ps X) (brSvec D) brDm r = 1 := by
  have hP := br_smp_prob ps hX
  unfold latMass
  rw [br_residue_univ, measure_univ, ENNReal.toReal_one]

theorem br_norm_fin1 (t : Fin 1 → ℝ) : ‖t‖ = |t 0| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  · have := norm_le_pi_norm t 0
    rwa [Real.norm_eq_abs] at this

theorem br_quad (v L : ℝ) (x : Fin 1 → ℝ) : x ⬝ᵥ (brSig v L *ᵥ x) = v * L * x 0 ^ 2 := by
  simp only [brSig, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_one]
  ring

theorem br_sig_symm (v L : ℝ) : (brSig v L).transpose = brSig v L := Matrix.diagonal_transpose _

theorem br_sig_bounds (v L : ℝ) (x : Fin 1 → ℝ) :
    v * L * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (brSig v L *ᵥ x) ∧
      x ⬝ᵥ (brSig v L *ᵥ x) ≤ v * L * (∑ i, x i ^ 2) := by
  rw [br_quad, Fin.sum_univ_one]
  exact ⟨le_rfl, le_rfl⟩

theorem br_gaussMain {μ v L : ℝ} (hv : 0 < v) (hL : 0 < L) (k : ℤ) :
    latGaussMain brDm 1 (fun _ => μ * L) (brSig v L) (fun _ => k) = plawGauss μ v L k := by
  have hvL : 0 < v * L := mul_pos hv hL
  have hdet : (brSig v L).det = v * L := by
    simp [brSig]
  have hinv : (brSig v L)⁻¹ = Matrix.diagonal fun _ => (v * L)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [brSig, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ hvL.ne']
    exact Matrix.diagonal_one
  unfold latGaussMain plawGauss
  rw [hdet, hinv]
  simp only [brDm, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one, Nat.cast_one, mul_one]
  have hsq : Real.sqrt (2 * Real.pi * v * L) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (v * L) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hrpow : (2 * Real.pi) ^ ((1 : ℝ) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow]
  rw [hsq, hrpow]
  have hexp : -(1 / 2) * (((k : ℝ) - μ * L) * ((v * L)⁻¹ * ((k : ℝ) - μ * L))) =
      -((k : ℝ) - μ * L) ^ 2 / (2 * v * L) := by
    field_simp
  rw [hexp]
  field_simp

theorem br_level_set (D : BlockData) (ps : Bool) (X : ℝ) (k : ℤ) :
    ((brSmp ps X) (brSvec D ⁻¹' {fun _ => k})).toReal =
      plawProb ps X (fun n => D.score n = k) := by
  have hset : brSvec D ⁻¹' {fun _ => k} = {n | D.score n = k} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; exact h
  rw [hset, ← measureReal_def, ← integral_indicator_one (MeasurableSet.of_discrete), brSmp,
    ost_integral_pt _ (br_smp_wt ps X), bcB_plawProb_eq, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul, id]
  split_ifs <;> simp

/-! ### (iii) -/

/-- Paper: Theorem `cllt:blockresult` (iii), from Lemma `a:lattice-inversion`
(`latticeInversion_holds`) with dimension and lattice one, `m = μL`, `Σ = vL`, width `w + 1`,
`δ = 0`, `M = 5`; the central hypothesis from Lemma `cllt:blockcentral` and `br_far_bound`, the
off-centre one from the first estimate (adapted from `bergmanLocalLaw_of_compare`). -/
theorem blockResultIII_of (D : BlockData) (hspan : BlockSpan D.m D.F) (hIa : BlockResultIa D) :
    BlockResultIII D := by
  obtain ⟨c', AL, hc', hAL, hlarge⟩ := br_large_norm D hIa
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hvpos, -⟩ := blockMarkov_holds D.m D.m_pos D.F
  have hv : 0 < D.var := hvpos hspan
  set κ := min c' (2 * Real.pi ^ 2 * D.var) with hκdef
  have hκ : 0 < κ := lt_min hc' (by positivity)
  obtain ⟨hA₀1, hA₀κ⟩ := br_A0_choice hκ
  set A₀ := Real.sqrt (12 / κ) + 1 with hA₀def
  obtain ⟨Ac, Xc, hcf⟩ := blockCentral_holds D A₀ (by positivity)
  set Alat := |Ac| + AL + 1 with hAlat
  have hAlat0 : 0 < Alat := by rw [hAlat]; linarith [abs_nonneg Ac]
  obtain ⟨K₀, hK₀⟩ := latticeInversion_holds 1 le_rfl brDm (fun _ => le_rfl) D.var D.var Alat 5
    c' 5 hv hv hAlat0 (by norm_num) hc' (by norm_num)
  set K := max K₀ A₀ with hKdef
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hKA : A₀ ≤ K := le_max_right _ _
  obtain ⟨Cerr, hCerr⟩ := hK₀ K (le_max_left _ _)
  have hev : ∀ᶠ X in atTop, 2 ≤ X ∧ Xc ≤ X ∧ (3 ≤ D.L X ∧ 1 ≤ Real.log (D.L X) ∧
      4 * K ^ 2 * Real.log (D.L X) ^ 1 ≤ D.L X) := by
    have hL : ∀ᶠ L in atTop, 3 ≤ L ∧ 1 ≤ Real.log L ∧ 4 * K ^ 2 * Real.log L ^ 1 ≤ L :=
      (eventually_ge_atTop 3).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
        (br_logpow_le 1 _))
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Xc,
      (bc_L_tendsto D.P_deg).eventually hL] with X h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 hev
  refine ⟨|Cerr| * (3 * K ^ 2 + 1), X₁, fun ps X hX k => ?_⟩
  obtain ⟨hX2, hXc, hL3, hlog1, hLK⟩ := hX₁ X hX
  rw [pow_one] at hLK
  have hP := br_smp_prob ps hX2
  have hcfX := hcf ps X hXc
  have hlargeX := hlarge ps X hX2
  have hlev := br_level_set D ps X k
  have hFour := br_latFourier D ps X
  have hmass := br_latMass D ps hX2
  generalize hLdef : D.L X = L at hL3 hlog1 hLK hcfX hlargeX ⊢
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ Real.log L / L := div_nonneg (by linarith) hL0.le
  have hw0 : (0 : ℝ) ≤ blockW L := Nat.cast_nonneg _
  have hKhalf : K * Real.sqrt (Real.log L / L) ≤ 1 / 2 := by
    have h1 : (K * Real.sqrt (Real.log L / L)) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq]
      rw [show K ^ 2 * (Real.log L / L) = (K ^ 2 * Real.log L) / L by ring, div_le_iff₀ hL0]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h1
  -- the off-centre hypothesis
  have hoff : ∀ r : Fin 1 → ℤ, ∀ t ∈ latFundamental brDm,
      ‖latFourier (brSmp ps X) (brSvec D) brDm r t‖ ≤
        Alat * L ^ (5 : ℝ) * Real.exp (-c' * L * ‖t‖ ^ 2) := by
    intro r t ht
    rw [hFour, br_norm_fin1]
    have ht0 : |t 0| ≤ 1 / 2 := by
      have := ht 0
      simpa [brDm] using this
    have hd : |t 0| ≤ distZ (t 0) := br_abs_le_distZ ht0
    refine (hlargeX (t 0)).trans ?_
    rw [show (L ^ (5 : ℝ)) = L ^ (5 : ℕ) by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    have hexp : Real.exp (-(c' * L * distZ (t 0) ^ 2)) ≤ Real.exp (-c' * L * |t 0| ^ 2) := by
      apply Real.exp_le_exp.2
      have : |t 0| ^ 2 ≤ distZ (t 0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      have : c' * L * |t 0| ^ 2 ≤ c' * L * distZ (t 0) ^ 2 := by gcongr
      linarith
    have hAA : AL ≤ Alat := by rw [hAlat]; linarith [abs_nonneg Ac]
    calc AL * L ^ 5 * Real.exp (-(c' * L * distZ (t 0) ^ 2)) ≤
        Alat * L ^ 5 * Real.exp (-c' * L * |t 0| ^ 2) := by gcongr
      _ = _ := rfl
  -- the central hypothesis
  have hcen : ∀ r : Fin 1 → ℤ, ∀ t : Fin 1 → ℝ, ‖t‖ ≤ K * Real.sqrt (Real.log L / L) →
      ‖latFourier (brSmp ps X) (brSvec D) brDm r t -
          (latMass (brSmp ps X) (brSvec D) brDm r : ℂ) *
            e (∑ i, t i * (fun _ => D.mu * L) i) *
            (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (brSig D.var L *ᵥ t)))) : ℂ)‖ ≤
        Alat * (((blockW L : ℝ) + 1) * ‖t‖ + 0) := by
    intro r t ht
    rw [br_norm_fin1] at ht
    rw [hFour, hmass, br_norm_fin1, br_quad]
    have he : (((1 : ℝ) : ℂ)) * e (∑ i, t i * (fun _ => D.mu * L) i) =
        eR (t 0 * D.mu * L) := by
      rw [Fin.sum_univ_one, ← eR_eq_e, Complex.ofReal_one, one_mul]
      congr 1; ring
    have hg : Real.exp (-(2 * Real.pi ^ 2 * (D.var * L * t 0 ^ 2))) =
        Real.exp (-(2 * Real.pi ^ 2 * D.var * L * t 0 ^ 2)) := by congr 1; ring
    rw [he, hg, add_zero]
    have hθ0 : 0 ≤ |t 0| := abs_nonneg _
    by_cases hs : |t 0| ≤ A₀ * Real.sqrt (Real.log L / L)
    · refine (hcfX (t 0) hs).trans ?_
      have : Ac ≤ Alat := by rw [hAlat]; linarith [le_abs_self Ac]
      calc Ac * |t 0| * (blockW L : ℝ) ≤ Alat * |t 0| * ((blockW L : ℝ) + 1) := by
            gcongr; linarith
        _ = Alat * (((blockW L : ℝ) + 1) * |t 0|) := by ring
    · push Not at hs
      have hhalf : |t 0| ≤ 1 / 2 := ht.trans hKhalf
      have h := br_far_bound (μ := D.mu) (v := D.var) hAL (min_le_left _ _) (min_le_right _ _)
        hκ hA₀1 hA₀κ hL1 hlog1 hhalf hs (hlargeX (t 0))
      refine h.trans ?_
      have : AL + 1 ≤ Alat := by rw [hAlat]; linarith [abs_nonneg Ac]
      calc (AL + 1) * |t 0| ≤ Alat * |t 0| := by gcongr
        _ ≤ Alat * (((blockW L : ℝ) + 1) * |t 0|) := by
            gcongr
            nlinarith
  have hres := hCerr L hL3 ℕ (brSmp ps X) (le_of_eq measure_univ) (brSvec D)
    (measurable_of_countable _) (fun _ => D.mu * L) (brSig D.var L) (br_sig_symm _ L)
    (br_sig_bounds _ L) ((blockW L : ℝ) + 1) 0 (by positivity) le_rfl hoff hcen (fun _ => k)
  rw [hlev, hmass, br_gaussMain hv hL0] at hres
  refine hres.trans ?_
  -- the error `O(wT² + L^{−5})`
  have hsq : (K * Real.sqrt (Real.log L / L)) ^ (1 + 1) = K ^ 2 * (Real.log L / L) := by
    rw [mul_pow, Real.sq_sqrt hq]
  rw [hsq, zero_mul, add_zero]
  have hw : (blockW L : ℝ) + 1 ≤ 3 * Real.log L ^ 5 := by
    have h1 : (blockW L : ℝ) ≤ Real.log L ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 1 ≤ Real.log L ^ 5 := one_le_pow₀ hlog1
    linarith
  have hL5 : L ^ (-(5 : ℝ)) ≤ Real.log L ^ 6 / L := by
    have h1 : L ^ (-(5 : ℝ)) ≤ L ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : 1 ≤ Real.log L ^ 6 := one_le_pow₀ hlog1
    calc L ^ (-(5 : ℝ)) ≤ L⁻¹ := h1
      _ = 1 / L := inv_eq_one_div L
      _ ≤ Real.log L ^ 6 / L := div_le_div_of_nonneg_right h2 hL0.le
  have hmain : ((blockW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) ≤
      3 * K ^ 2 * (Real.log L ^ 6 / L) := by
    have h0 : 0 ≤ K ^ 2 * (Real.log L / L) := by positivity
    calc ((blockW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) ≤
        3 * Real.log L ^ 5 * (K ^ 2 * (Real.log L / L)) := mul_le_mul_of_nonneg_right hw h0
      _ = 3 * K ^ 2 * (Real.log L ^ 6 / L) := by ring
  have hsum0 : 0 ≤ ((blockW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) + L ^ (-(5 : ℝ)) := by
    positivity
  calc Cerr * (((blockW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) + L ^ (-(5 : ℝ)))
      ≤ |Cerr| * (((blockW L : ℝ) + 1) * (K ^ 2 * (Real.log L / L)) + L ^ (-(5 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hsum0
    _ ≤ |Cerr| * (3 * K ^ 2 * (Real.log L ^ 6 / L) + Real.log L ^ 6 / L) := by
        gcongr
    _ = |Cerr| * (3 * K ^ 2 + 1) * Real.log L ^ 6 / L := by ring

/-! ### (iv) -/

/-- Paper: Theorem `cllt:blockresult` (iv), from (iii): "at `X = φ^{k/(sμ)}` the main term for
primes is a positive constant times `L^{−1/2}`, larger than the error for large `k`" (adapted
from `bergmanPrimeValues_of_localLaw`). -/
theorem blockResultIV_of (D : BlockData) (hspan : BlockSpan D.m D.F) (hIII : BlockResultIII D) :
    BlockResultIV D := by
  intro hμ
  obtain ⟨C, X₀, hLL⟩ := hIII
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hvpos, -⟩ := blockMarkov_holds D.m D.m_pos D.F
  have hv : 0 < D.var := hvpos hspan
  set s : ℝ := (D.P.natDegree : ℝ) with hs
  have hs1 : (1 : ℝ) ≤ s := by rw [hs]; exact_mod_cast D.P_deg
  have hφ := Real.one_lt_goldenRatio
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hev : ∀ᶠ L in atTop, 3 ≤ L ∧ (4 * Real.pi * D.var * C ^ 2 + 1) * Real.log L ^ 12 ≤ L :=
    (eventually_ge_atTop 3).and (br_logpow_le 12 _)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  set Lmin := max L₁ (s * Real.logb φ (max X₀ 2)) with hLmin
  refine ⟨⌈D.mu * Lmin⌉ + 1, fun k hk => ?_⟩
  set L : ℝ := (k : ℝ) / D.mu with hLdef
  have hk' : D.mu * Lmin < k := by
    have h1 : D.mu * Lmin ≤ (⌈D.mu * Lmin⌉ : ℝ) := Int.le_ceil _
    have h2 : ((⌈D.mu * Lmin⌉ + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h2
    linarith
  have hLL' : Lmin ≤ L := by
    rw [hLdef, le_div_iff₀ hμ]; linarith
  obtain ⟨hL3, hLlog⟩ := hL₁ L (le_trans (le_max_left _ _) hLL')
  set X : ℝ := φ ^ (L / s) with hXdef
  have hX0 : 0 < X := Real.rpow_pos_of_pos hφ0 _
  have hLX : D.L X = L := by
    unfold BlockData.L plawL
    rw [hXdef, Real.logb_rpow hφ0 hφ.ne', ← hs]
    field_simp
  have hXge : max X₀ 2 ≤ X := by
    have h1 : s * Real.logb φ (max X₀ 2) ≤ L := le_trans (le_max_right _ _) hLL'
    have h2 : Real.logb φ (max X₀ 2) ≤ L / s := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact (Real.logb_le_iff_le_rpow hφ (by positivity)).1 h2
  have h := hLL true X (le_trans (le_max_left _ _) hXge) k
  rw [hLX] at h
  have hL0 : 0 < L := by linarith
  have hgauss : plawGauss D.mu D.var L k = 1 / Real.sqrt (2 * Real.pi * D.var * L) := by
    unfold plawGauss
    have : (k : ℝ) - D.mu * L = 0 := by rw [hLdef]; field_simp; ring
    rw [this]
    simp
  rw [hgauss] at h
  have hq : 0 < 2 * Real.pi * D.var * L := by positivity
  have hsq : 0 < Real.sqrt (2 * Real.pi * D.var * L) := Real.sqrt_pos.2 hq
  -- the error is smaller than the main term
  set u := |C| * Real.log L ^ 6 with hu
  have hu0 : 0 ≤ u := by positivity
  have hkey : u * Real.sqrt (2 * Real.pi * D.var * L) < L := by
    have h1 : (u * Real.sqrt (2 * Real.pi * D.var * L)) ^ 2 < L ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq.le, hu, mul_pow, sq_abs, ← pow_mul]
      have h2 : 2 * Real.pi * D.var * C ^ 2 * Real.log L ^ 12 <
          (4 * Real.pi * D.var * C ^ 2 + 1) * Real.log L ^ 12 := by
        have hl12 : 0 < Real.log L ^ 12 := by
          have : 0 < Real.log L := Real.log_pos (by linarith)
          positivity
        have : 0 ≤ 2 * Real.pi * D.var * C ^ 2 * Real.log L ^ 12 := by positivity
        nlinarith
      have h3 : 2 * Real.pi * D.var * C ^ 2 * Real.log L ^ 12 < L := lt_of_lt_of_le h2 hLlog
      have e : C ^ 2 * Real.log L ^ (6 * 2) * (2 * Real.pi * D.var * L) =
          (2 * Real.pi * D.var * C ^ 2 * Real.log L ^ 12) * L := by ring
      rw [e, show L ^ 2 = L * L by ring]
      exact mul_lt_mul_of_pos_right h3 hL0
    exact lt_of_pow_lt_pow_left₀ 2 hL0.le h1
  have herr : C * Real.log L ^ 6 / L < 1 / Real.sqrt (2 * Real.pi * D.var * L) := by
    have h1 : C * Real.log L ^ 6 / L ≤ u / L := by
      apply div_le_div_of_nonneg_right _ hL0.le
      rw [hu]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : u / L < 1 / Real.sqrt (2 * Real.pi * D.var * L) := by
      rw [div_lt_div_iff₀ hL0 hsq, one_mul]; exact hkey
    linarith
  have hpos : 0 < plawProb true X (fun n => D.score n = k) := by
    have := (abs_le.1 h).1
    linarith
  by_contra hcon
  push Not at hcon
  have hzero : plawProb true X (fun n => D.score n = k) = 0 := by
    rw [bcB_plawProb_eq]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun n hn => ?_)
    have hp : n.Prime := by
      unfold blockSample at hn
      simp only [↓reduceIte] at hn
      exact (mem_filter.1 hn).2
    simp [hcon n hp]
  linarith

/-! ### Theorem `cllt:blockresult` -/

/-- Paper: Theorem `cllt:blockresult` (all four assertions) from the first estimate of (i)
for every span-condition datum (`BlockTransferStatement`), Lemma `cllt:blockcentral`
(`blockCentral_holds`), Lemma `a:lattice-inversion` and `cllt:block-markov`. -/
theorem blockResult_of_transfer (hT : BlockTransferStatement) : BlockResultStatement := by
  intro D hspan
  have hIa := hT D hspan
  have hIII := blockResultIII_of D hspan hIa
  exact ⟨hIa, blockResultIb_of D hspan hIa, blockResultII_of_Ia D hIa, hIII,
    blockResultIV_of D hspan hIII⟩

end GelfondSarnak.LocalLaws
