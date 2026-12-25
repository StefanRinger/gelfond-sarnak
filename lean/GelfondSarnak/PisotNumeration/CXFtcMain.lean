import GelfondSarnak.PisotNumeration.CXFtcScale
import GelfondSarnak.PisotNumeration.CNegTCell
import GelfondSarnak.PisotNumeration.CNegStatement
import GelfondSarnak.PisotNumeration.CXFtuCellStmt
import GelfondSarnak.PisotNumeration.CTorWindow
import GelfondSarnak.Pisot.ParamCount

/-!
# The bad negative grid cells of the quantitative table law (proof)

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, paragraph "Quantitative
evaluation of the tables" (case (B)), with Lemma `c:window-reading` (b) and Proposition
`c:arithmetic-sampling`, case (B) ("… `c:negative-frequency` gives `(Y')^s |a| ≫ X^{δ/2}`"):
the proof `cxftc_badCells_holds : CXFtuBadCells`.

* `cxftc_freq_cond`: at a depth `j` with `Y^δ ≤ ρ^j Y^s ≤ Y^{4δ}`, for `Y/2 ≤ L ≤ 2Y` and a grid
  denominator `R ≤ 2Y^{10κ}` (`κ` small), every negative frequency
  `φ(k) = ∑_{σ≠1} ξ(k)^σ β_σ^j`, `0 < |k| ≤ R`, satisfies `L^{δ/4−s} ≤ |φ(k)|·lc ≤ L^{−δ/4}`
  once `log Y` exceeds a threshold. The lower bound is `c:negative-frequency`
  (`CNegativeFrequency`, with `δ_F = δ log(1/ρ)/(2s)`), the upper bound `cnegS_freq_upper`.
* `cxftc_large`: the count of `n ∈ [⌈Y⌉, ⌈2Y⌉)` whose negative upper coordinate at depth `j`
  lies in a bad cell is the cell count `cnegT_neg_cell_count` for `V = P + b` on
  `[A₀, A₀ + L)`, `A₀ = ⌈Y⌉`, `L = ⌈2Y⌉ − ⌈Y⌉`, `η = δ/4`; the term `R^d L^{1−κ_N}` is
  absorbed by `L` once `20dκ ≤ κ_N` (`cxftc_count_arith`).
* `cxftc_small`: small `Y` are absorbed by the constant.
* `cxftc_badCells_holds`: the reading `read`, the bad cells `bad` and their volume
  `≤ C_w Q^{−c_w}` (`Q = β^W`) are `c:window-reading` (b) (`ctor_window_b`) with
  `R = ⌈Q^{10}⌉₊`; `c = c_w`, `κ = min(κ₁, κ_N/(20(d+1)))`,
  `C = 2·64^d |C_w| (1 + 2^d) + 2Y₀^c`. The width threshold makes `β^W ≥ 2`, so `R ≥ 16`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Polynomial MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:negative-frequency, applied in c:arithmetic-sampling (case (B)) at the deep depth
of c:full-automata: the frequency window of the negative cell count. -/
theorem cxftc_freq_cond (hP : IsPisot β) (hd : 2 ≤ dimP β) (hF : CNegativeFrequency)
    (hint : ∀ n : ℤ, (n : ℝ) ≠ β) {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) {lc : ℝ} (hlc : 0 < lc) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∃ T : ℝ, ∀ κ : ℝ, κ ≤ κ₁ → ∀ Y : ℝ, 1 ≤ Y → T ≤ Real.log Y →
      ∀ R : ℕ, (R : ℝ) ≤ 2 * Y ^ (10 * κ) → ∀ j : ℕ,
      Y ^ δ ≤ csampRho β ^ j * Y ^ s → csampRho β ^ j * Y ^ s ≤ Y ^ (4 * δ) →
      ∀ L : ℕ, Y / 2 ≤ L → (L : ℝ) ≤ 2 * Y →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        (L : ℝ) ^ (δ / 4 - s) ≤ ‖cnegFreq β k j‖ * lc ∧
          ‖cnegFreq β k j‖ * lc ≤ (L : ℝ) ^ (-(δ / 4)) := by
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  set ρ := csampRho β with hρdef
  have hlρ : 0 < -Real.log ρ := by have := Real.log_neg hρ0 hρ1; linarith
  set lρ := -Real.log ρ with hlρdef
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  set δF : ℝ := δ * lρ / (2 * s) with hδFdef
  have hδF : 0 < δF := by positivity
  obtain ⟨ηF, hηF, j₀, hj₀⟩ := hF β hP hint δF hδF
  set M := cnegSDualM β with hMdef
  have hM : 0 ≤ M := cnegS_dualM_nonneg
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (1 / 100) (3 * ηF / (80 * lρ)), by positivity,
    max (max (4 * (s * Real.log 2 - Real.log lc) / δ)
      (2 * (2 * Real.log 2 + Real.log (M + 1) + Real.log lc)))
      (max (8 * Real.log 2 * lρ / (3 * ηF)) (4 / 3 * j₀ * lρ)),
    fun κ hκ Y hY1 hT R hR j hlo hup L hL1 hL2 k hk hkR => ?_⟩
  have hκ1 : κ ≤ 1 / 100 := hκ.trans (min_le_left _ _)
  have hκ2 : κ ≤ 3 * ηF / (80 * lρ) := hκ.trans (min_le_right _ _)
  have hT1 : 4 * (s * Real.log 2 - Real.log lc) / δ ≤ Real.log Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : 2 * (2 * Real.log 2 + Real.log (M + 1) + Real.log lc) ≤ Real.log Y :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : 8 * Real.log 2 * lρ / (3 * ηF) ≤ Real.log Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : 4 / 3 * j₀ * lρ ≤ Real.log Y :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1' : 1 ≤ L := by exact_mod_cast hL0
  constructor
  · -- the lower bound, from c:negative-frequency
    have hjj : j₀ ≤ j := cxftc_j_ge hs hδ1 hρ0 hρ1 hY1 hup hT4
    have hκ' : 10 * κ * lρ ≤ 3 * ηF / 8 := by
      have h := mul_le_mul_of_nonneg_left hκ2 (by norm_num : (0 : ℝ) ≤ 10)
      have e : 10 * (3 * ηF / (80 * lρ)) = 3 * ηF / 8 / lρ := by field_simp; ring
      rw [e, le_div_iff₀ hlρ] at h
      linarith
    have hT3' : 8 * Real.log 2 * lρ ≤ 3 * ηF * Real.log Y := by
      rw [div_le_iff₀ (by positivity)] at hT3; linarith
    have hRe : 2 * Y ^ (10 * κ) ≤ Real.exp (ηF * j) :=
      cxftc_R_exp hs hδ1 hρ0 hρ1 hY1 hup hηF hκ' hT3'
    have hkexp : (‖k‖ : ℝ) ≤ Real.exp (ηF * j) := hkR.trans (hR.trans hRe)
    have hlow := hj₀ j hjj k hk hkexp
    have hT1' : s * Real.log 2 - Real.log lc ≤ δ / 4 * Real.log Y := by
      rw [div_le_iff₀ hδ0] at hT1; linarith
    have h1 := cxftc_low hs hδ0 hδ1 hρ0 hlc hY1 hlo hL1 hT1'
    exact h1.trans (mul_le_mul_of_nonneg_right hlow hlc.le)
  · -- the upper bound
    have hup1 : ‖cnegFreq β k j‖ * lc ≤ R * M * ρ ^ j * lc := by
      have h1 := cnegS_freq_upper hP hd k j
      have h2 : ‖k‖ * M * ρ ^ j ≤ R * M * ρ ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkR hM) (pow_nonneg hρ0.le _)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) hlc.le
    exact hup1.trans (cxftc_up hs hδ0 hδ1 hκ1 hρ0 hM hlc hY1 hup hL1' hL2 hR hT2)

/-- The length `L = ⌈2Y⌉ − ⌈Y⌉` of the dyadic block satisfies `Y − 1 < L < Y + 1`. -/
theorem cxftc_ceil_diff {Y : ℝ} (hY : 0 ≤ Y) :
    ⌈Y⌉₊ ≤ ⌈2 * Y⌉₊ ∧ Y - 1 < ((⌈2 * Y⌉₊ - ⌈Y⌉₊ : ℕ) : ℝ) ∧
      ((⌈2 * Y⌉₊ - ⌈Y⌉₊ : ℕ) : ℝ) < Y + 1 := by
  have hle : ⌈Y⌉₊ ≤ ⌈2 * Y⌉₊ := Nat.ceil_mono (by linarith)
  refine ⟨hle, ?_, ?_⟩ <;> rw [Nat.cast_sub hle]
  · have h1 := Nat.le_ceil (2 * Y)
    have h2 := Nat.ceil_lt_add_one hY
    linarith
  · have h1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * Y)
    have h2 := Nat.le_ceil Y
    linarith

/-- Small `Y` are absorbed by the constant: `N ≤ 2Y ≤ (C₁ + 2Y₀^c)·Y·(q + Y^{−c})` for
`Y < Y₀`. -/
theorem cxftc_small {Y Y₀ c C₁ q N : ℝ} (hY1 : 1 ≤ Y) (hY : Y < Y₀) (hc : 0 < c) (hC₁ : 0 ≤ C₁)
    (hq : 0 ≤ q) (hN : N ≤ 2 * Y) : N ≤ (C₁ + 2 * Y₀ ^ c) * Y * (q + Y ^ (-c)) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Y ^ c ≤ Y₀ ^ c := Real.rpow_le_rpow hY0.le hY.le hc.le
  have h2 : Y ^ c * Y ^ (-c) = 1 := by
    rw [← Real.rpow_add hY0, add_neg_cancel, Real.rpow_zero]
  have h3 : 0 ≤ Y ^ (-c) := Real.rpow_nonneg hY0.le _
  have h4 : 0 ≤ Y₀ ^ c := le_trans (Real.rpow_nonneg hY0.le _) h1
  have h5 : 2 * Y = 2 * Y * (Y ^ c * Y ^ (-c)) := by rw [h2, mul_one]
  have h6 : 2 * Y * (Y ^ c * Y ^ (-c)) ≤ 2 * Y * (Y₀ ^ c * Y ^ (-c)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h3) (by linarith)
  have h7 : 0 ≤ C₁ * Y * (q + Y ^ (-c)) + 2 * Y₀ ^ c * Y * q := by positivity
  nlinarith

/-- The polynomial `V = P + b` over `ℝ`, evaluated at a positive integer, is the integer
`P(m) + b`, and it is the input of the frozen negative index. -/
theorem cxftc_V_eval {P : Polynomial ℚ} (hPI : IntegerValued P)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b m : ℕ) (hm : 1 ≤ m) :
    (P.map (algebraMap ℚ ℝ) + C (b : ℝ)).eval (m : ℝ) =
      ((((intEval P m).toNat + b : ℕ)) : ℝ) := by
  obtain ⟨z, hz⟩ := hPI m
  have hI : intEval P m = z := by unfold intEval; rw [hz, Int.floor_intCast]
  have hz0 : 0 ≤ z := by
    have := hnn m hm
    rw [hz] at this
    exact_mod_cast this
  rw [eval_add, eval_map, eval₂_at_natCast, eval_C, hz, eq_ratCast, hI]
  have h' : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
  push_cast
  rw [h']

open Classical in
/-- The count for large `Y`: `cnegT_neg_cell_count` for `V = P + b` on `[⌈Y⌉, ⌈2Y⌉)`, with the
frequency window `hfreq`. -/
theorem cxftc_large {P : Polynomial ℚ} (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {δ κ κN L₀ T Vb : ℝ}
    (hκN : 0 < κN) (hκd : 20 * (dimP β) * κ ≤ κN)
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ P.natDegree →
      (∀ n : ℕ, ∃ m : ℤ, V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) = m) → ∀ j : ℕ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        (L : ℝ) ^ (δ / 4 - P.natDegree) ≤ ‖cnegFreq β k j‖ * |V.coeff P.natDegree| ∧
        ‖cnegFreq β k j‖ * |V.coeff P.natDegree| ≤ (L : ℝ) ^ (-(δ / 4))) →
      (((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)).card : ℝ) ≤
        64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κN)))
    (hfreq : ∀ Y : ℝ, 1 ≤ Y → T ≤ Real.log Y →
      ∀ R : ℕ, (R : ℝ) ≤ 2 * Y ^ (10 * κ) → ∀ j : ℕ,
      Y ^ δ ≤ csampRho β ^ j * Y ^ P.natDegree → csampRho β ^ j * Y ^ P.natDegree ≤ Y ^ (4 * δ) →
      ∀ L : ℕ, Y / 2 ≤ L → (L : ℝ) ≤ 2 * Y →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        (L : ℝ) ^ (δ / 4 - P.natDegree) ≤ ‖cnegFreq β k j‖ * (P.leadingCoeff : ℝ) ∧
          ‖cnegFreq β k j‖ * (P.leadingCoeff : ℝ) ≤ (L : ℝ) ^ (-(δ / 4)))
    {R : ℕ} (hR0 : 0 < R) (hR16 : 16 ≤ R) (bad : Set (Fin (dimP β) → Fin R)) (hVb : 0 ≤ Vb)
    (hvol : volume (⋃ g ∈ bad, ctorCell R g) ≤ ENNReal.ofReal Vb)
    {Y : ℝ} (hY4 : 4 ≤ Y) (hYL : 2 * L₀ ≤ Y) (hT : T ≤ Real.log Y)
    (hRY : (R : ℝ) ≤ 2 * Y ^ (10 * κ)) {j : ℕ}
    (hlo : Y ^ δ ≤ csampRho β ^ j * Y ^ P.natDegree)
    (hup : csampRho β ^ j * Y ^ P.natDegree ≤ Y ^ (4 * δ)) (hlead : 0 < P.leadingCoeff)
    (b : ℕ) :
    ((((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter fun n =>
        csmp4GridIdx R hR0 (cnegPt β j ((((intEval P n).toNat + b : ℕ)) : ℝ)) ∈ bad).card : ℕ) :
          ℝ) ≤ 64 ^ dimP β * Vb * ((1 + 2 ^ dimP β) * (2 * Y)) := by
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨hle, hL1, hL2⟩ := cxftc_ceil_diff hY0
  set a := ⌈Y⌉₊ with ha
  set L := ⌈2 * Y⌉₊ - ⌈Y⌉₊ with hL
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by
    rw [ha]; exact (Nat.ceil_pos.mpr (by linarith)).ne')
  have hLY1 : Y / 2 ≤ (L : ℝ) := by linarith
  have hLY2 : (L : ℝ) ≤ 2 * Y := by linarith
  have hL₀ : L₀ ≤ (L : ℝ) := by linarith
  set V : ℝ[X] := P.map (algebraMap ℚ ℝ) + C (b : ℝ) with hV
  have hVdeg : V.natDegree ≤ P.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le natDegree_map_le ?_)
    rw [natDegree_C]; exact Nat.zero_le _
  have hcast : ∀ n : ℕ, ((((a : ℤ) + (n : ℤ) : ℤ)) : ℝ) = ((a + n : ℕ) : ℝ) := by
    intro n; push_cast; ring
  have hVev : ∀ n : ℕ, V.eval ((((a : ℤ) + (n : ℤ) : ℤ)) : ℝ) =
      ((((intEval P (a + n)).toNat + b : ℕ)) : ℝ) := by
    intro n
    rw [hcast, hV]
    exact cxftc_V_eval hPI hnn b (a + n) (by omega)
  have hVint : ∀ n : ℕ, ∃ m : ℤ, V.eval ((((a : ℤ) + (n : ℤ) : ℤ)) : ℝ) = m := by
    intro n
    refine ⟨(((intEval P (a + n)).toNat + b : ℕ) : ℤ), ?_⟩
    rw [hVev]; push_cast; rfl
  have hVc : |V.coeff P.natDegree| = (P.leadingCoeff : ℝ) := by
    rw [hV, coeff_add, coeff_map, coeff_C_of_ne_zero (by omega), add_zero, coeff_natDegree,
      eq_ratCast, abs_of_pos (by exact_mod_cast hlead)]
  have hcoef : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
      (L : ℝ) ^ (δ / 4 - P.natDegree) ≤ ‖cnegFreq β k j‖ * |V.coeff P.natDegree| ∧
        ‖cnegFreq β k j‖ * |V.coeff P.natDegree| ≤ (L : ℝ) ^ (-(δ / 4)) := by
    intro k hk hkR
    rw [hVc]
    exact hfreq Y (by linarith) hT R hRY j hlo hup L hLY1 hLY2 k hk hkR
  have hcnt := hcell R hR0 hR16 bad Vb hVb hvol L hL₀ (a : ℤ) V hVdeg hVint j hcoef
  have hsub : ((Ico a (a + L)).filter fun n =>
        csmp4GridIdx R hR0 (cnegPt β j ((((intEval P n).toNat + b : ℕ)) : ℝ)) ∈ bad).card ≤
      ((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (cnegPt β j (V.eval (((a : ℤ) + (n : ℤ) : ℤ) : ℝ))) ∈ bad)).card := by
    refine cxftc_card_shift fun m _ hm => ?_
    rw [hVev]; exact hm
  have haL : a + L = ⌈2 * Y⌉₊ := by omega
  rw [haL] at hsub
  have hsub' : ((((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter fun n =>
        csmp4GridIdx R hR0 (cnegPt β j ((((intEval P n).toNat + b : ℕ)) : ℝ)) ∈ bad).card : ℕ) :
          ℝ) ≤ ((((range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (cnegPt β j (V.eval (((a : ℤ) + (n : ℤ) : ℤ) : ℝ))) ∈ bad)).card : ℕ) : ℝ) := by
    exact_mod_cast hsub
  refine hsub'.trans (hcnt.trans ?_)
  have hR0' : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have harith := cxftc_count_arith (d := dimP β) hY4 hLY1 hLY2 hR0' hRY hκN hκd
  exact mul_le_mul_of_nonneg_left harith (by positivity)

open Classical in
/-- Paper: c:full-automata ("Quantitative evaluation of the tables"), with c:window-reading (b)
and c:negative-frequency: the bad negative grid cells (`CXFtuBadCells`). -/
theorem cxftc_badCells_holds : CXFtuBadCells := by
  intro hW hF β _ hP hint P hPI hP1 hlead hnn δ hδ0 hδ1
  have hint' : ∀ n : ℤ, (n : ℝ) ≠ β := fun n h => hint n h.symm
  have hd : 2 ≤ dimP β := two_le_dimP hint'
  have hβ : 1 < β := hP.2.1
  have hlc : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  obtain ⟨cw, Cw, hcw, W₀w, hwin⟩ := ctor_window_b hW hP
  obtain ⟨κN, L₀, hκN, hcell⟩ :=
    cnegT_neg_cell_count (β := β) hP1 (η := δ / 4) (by positivity) (by linarith)
  obtain ⟨κ₁, hκ₁, T, hfreq⟩ := cxftc_freq_cond hP hd hF hint' hP1 hδ0 hδ1 hlc
  set d := dimP β with hd_def
  set κ : ℝ := min κ₁ (κN / (20 * ((d : ℝ) + 1))) with hκ_def
  have hκ0 : 0 < κ := lt_min hκ₁ (by positivity)
  have hκd : 20 * (d : ℝ) * κ ≤ κN := by
    have h := min_le_right κ₁ (κN / (20 * ((d : ℝ) + 1)))
    rw [← hκ_def, le_div_iff₀ (by positivity)] at h
    nlinarith
  set Y₀ : ℝ := max (max 4 (2 * L₀)) (Real.exp T) with hY₀
  set C₁ : ℝ := 64 ^ d * |Cw| * (1 + 2 ^ d) * 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨κ, cw, C₁ + 2 * Y₀ ^ cw, hκ0, hcw, ?_⟩
  obtain ⟨W₁, hW₁⟩ := pow_unbounded_of_one_lt (2 : ℝ) hβ
  refine ⟨max W₀w W₁, fun W hW => ?_⟩
  obtain ⟨read, bad, hvol, hread⟩ := hwin W (le_of_max_le_left hW)
  have hQ2 : (2 : ℝ) ≤ β ^ W :=
    le_trans hW₁.le (pow_le_pow_right₀ hβ.le (le_of_max_le_right hW))
  have hQ0 : 0 < (β : ℝ) ^ W := by linarith
  have hQ10 : (1024 : ℝ) ≤ ((β : ℝ) ^ W) ^ (10 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) hQ2 (by norm_num : (0 : ℝ) ≤ 10)
    have e : (2 : ℝ) ^ (10 : ℝ) = 1024 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  have hR0 : 0 < ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hRle : (⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ : ℝ) ≤ 2 * ((β : ℝ) ^ W) ^ (10 : ℝ) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ ((β : ℝ) ^ W) ^ (10 : ℝ))
    linarith
  have hR16 : 16 ≤ ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ := by
    have h1 := Nat.le_ceil (((β : ℝ) ^ W) ^ (10 : ℝ))
    have h2 : (16 : ℝ) ≤ (⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ : ℝ) := by linarith
    exact_mod_cast h2
  refine ⟨⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊, hR0, hRle, read, bad, hread, ?_⟩
  intro Y hY1 hQY J _ hlo hup b
  have hY0 : 0 < Y := by linarith
  have hq : 0 ≤ ((β : ℝ) ^ W) ^ (-cw) := Real.rpow_nonneg hQ0.le _
  by_cases hYs : Y < Y₀
  · -- small `Y`: the trivial bound
    refine cxftc_small hY1 hYs hcw hC₁0 hq ?_
    refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
    rw [Nat.card_Ico]
    obtain ⟨-, -, h2⟩ := cxftc_ceil_diff hY0.le
    linarith
  · -- large `Y`: the cell count
    push Not at hYs
    have hY4 : 4 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYs
    have hYL : 2 * L₀ ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYs
    have hT : T ≤ Real.log Y := by
      have h := le_trans (le_max_right _ _) hYs
      rw [← Real.log_exp T]
      exact Real.log_le_log (Real.exp_pos T) h
    have hRY : (⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ : ℝ) ≤ 2 * Y ^ (10 * κ) := by
      refine hRle.trans ?_
      have h := Real.rpow_le_rpow hQ0.le hQY (by norm_num : (0 : ℝ) ≤ 10)
      rw [← Real.rpow_mul hY0.le, mul_comm κ] at h
      linarith
    have hVb : 0 ≤ |Cw| * ((β : ℝ) ^ W) ^ (-cw) := by positivity
    have hvol' : volume (⋃ g ∈ bad, ctorCell ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ g) ≤
        ENNReal.ofReal (|Cw| * ((β : ℝ) ^ W) ^ (-cw)) :=
      hvol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cw) hq))
    have h := cxftc_large hPI hP1 hnn hκN hκd hcell (hfreq κ (min_le_left _ _)) hR0 hR16 bad
      hVb hvol' hY4 hYL hT hRY hlo hup hlead b
    refine h.trans ?_
    have hYc : 0 ≤ Y ^ (-cw) := Real.rpow_nonneg hY0.le _
    have hY₀4 : (4 : ℝ) ≤ Y₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hY₀c : 0 ≤ Y₀ ^ cw := Real.rpow_nonneg (by linarith) _
    have e : 64 ^ d * (|Cw| * ((β : ℝ) ^ W) ^ (-cw)) * ((1 + 2 ^ d) * (2 * Y)) =
        C₁ * Y * ((β : ℝ) ^ W) ^ (-cw) := by rw [hC₁]; ring
    rw [e]
    have h1 : C₁ * Y * ((β : ℝ) ^ W) ^ (-cw) ≤ C₁ * Y * (((β : ℝ) ^ W) ^ (-cw) + Y ^ (-cw)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 0 ≤ 2 * Y₀ ^ cw * Y * (((β : ℝ) ^ W) ^ (-cw) + Y ^ (-cw)) := by positivity
    nlinarith

end GelfondSarnak.PisotNumeration
