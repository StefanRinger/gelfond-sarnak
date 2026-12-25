import GelfondSarnak.PisotNumeration.CFOrbOrbit
import GelfondSarnak.PisotNumeration.CFOrbQualModes
import GelfondSarnak.PisotNumeration.CFOrbQualBlock

/-!
# The orbit-expectation sums, qualitative part (`CFOrbOrbitSumQual`)

Paper, proof of Theorem `c:finite-state-orbit`, qualitative part: "for a bounded
progression-aperiodic multiplicative `u` and fixed `w`, ... Lemma `c:finite-tail`, Lemma
`c:marker-failure`, the mean approximation of the finite tables by fixed trigonometric
polynomials (uniformly in the shifts) and Lemma `ccost:aperiodic-phase` for every fixed mode on
a fixed progression" give the normalized upper limit `O(H^{−c})`, `H = β^w`.

`cfOrb_orbitSumQual_of`: `CFOrbOrbitSumQual` from Barge's weak finiteness and
`CFOrbFiniteTail` (Lemma `c:finite-tail`); no GRH.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

theorem cfOrb_sqrt_ge {X y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 ≤ X) : y ≤ Real.sqrt X := by
  rw [show y = Real.sqrt (y ^ 2) from (Real.sqrt_sq hy).symm]
  exact Real.sqrt_le_sqrt h

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:finite-state-orbit (proof, qualitative part after the comparison): for fixed
`w`, the orbit expectations against a bounded progression-aperiodic multiplicative `u` on
intervals have normalized upper limit `O(H^{−c})`, uniformly in the shift. From Lemma
`c:finite-tail` (`CFOrbFiniteTail`), `c:marker-failure`, `c:ray-tori`, the smoothing
of `c:table-modes` at a fixed level and Lemma `ccost:aperiodic-phase`. -/
theorem cfOrb_orbitSumQual_of (hW : WeakFiniteness) (hTail : CFOrbFiniteTail) :
    CFOrbOrbitSumQual := by
  intro β _ hP hβ c hc S _ _ M o hM0 Fr h₀ Φ hΦ P hint hdeg hlc hnn D₁ u hu hap
  set s := P.natDegree with hs
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hd : 2 ≤ dimP β := two_le_dimP (fun n h => hβ n h.symm)
  obtain ⟨B, t₀, w₁, hBε, ht₀, htail⟩ := hTail hW β hP hβ c hc S M o hM0 Fr h₀ Φ s D₁
  set D0 := Fr.D0 (Nat.succ_pos _) with hD0def
  have hD0 : 0 < D0 := Fr.D0_pos _
  obtain ⟨c₀, c₁, Cmf, hc₀, hc₁, w₀, hmf⟩ := cTermMarkerFailure_holds hW β hP hβ (c : ℝ)
    ⟨c, rfl⟩ hc P hint hdeg hlc S M Fr B hBε D0 hD0
  obtain ⟨Cβc, Csize, hCβc, hrt, hpw4⟩ := cTermRayTori_holds β hP hβ (c : ℝ) ⟨c, rfl⟩ hc
  set St : CTermSetup β M := ⟨Fr, B, t₀, (c : ℝ), s, h₀⟩ with hSt
  obtain ⟨Cpw, hCpw⟩ := hpw4 S M St rfl P hint rfl
  set Cn := ⌈Cpw⌉₊ + 1 with hCn
  obtain ⟨Cu₀, hCu₀⟩ := hap.1
  set Cu := max Cu₀ 1 with hCudef
  have hCu1 : 1 ≤ Cu := le_max_right _ _
  have hCu : ∀ n, ‖u n‖ ≤ Cu := fun n => (hCu₀ n).trans (le_max_left _ _)
  set Cm := max Cmf 1 with hCm
  have hCm1 : 1 ≤ Cm := le_max_right _ _
  set cc := min c₀ c₁ with hcc
  refine ⟨cc, 6 * Cm * Cu, max (max w₀ w₁) 1, lt_min hc₀ hc₁, ?_⟩
  intro w hw ε' hε'
  have hw0 : w₀ ≤ w := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hw
  have hw1' : w₁ ≤ w := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hw
  have hw1'' : 1 ≤ w := le_trans (le_max_right _ _) hw
  set H := β ^ w with hHdef
  have hH1 : 1 ≤ H := one_le_pow₀ hβ1.le
  have hH0 : 0 < H := by positivity
  obtain ⟨hmf1, -, hmf3⟩ := hmf w hw0
  -- the common torus at the level `R(w)`
  obtain ⟨aR, UR, hid, -, -, h2R, -⟩ := hrt D0 (cTermR β s w) hD0
  obtain ⟨AR, hAR, hclR⟩ := h2R P hint 0
  set Mw := Cβc * D0 * cTermNβ β ^ (cTermR β s w) with hMw
  set T := s.factorial * Mw with hTdef
  have hNβ0 : 0 < cTermNβ β := calgNβ_pos (β := β) (by linarith)
  have hTpos : 0 < T := by
    rw [hTdef, hMw]
    have := Nat.factorial_pos s
    positivity
  -- the fixed smoothing level
  set cH := cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) with hcH
  have hcH0 : 0 < cH := cfOrbCH_pos _
  set ε'' := ε' / Cu with hε''
  have hε''0 : 0 < ε'' := by positivity
  set H' : ℝ := max (max H 2) (64 * cH / ε'') with hH'
  have hH'2 : 2 ≤ H' := (le_max_right _ _).trans (le_max_left _ _)
  have hH'H : H ≤ H' := (le_max_left _ _).trans (le_max_left _ _)
  have hH'0 : 0 < H' := by linarith
  set KF := cfOrbK H' Cn (Fintype.card (Fin s × Fin (dimP β - 1))) with hKF
  set γ : ℝ := T * (10 * ((((KF : ℝ) + 1) ^ 2) ^ Fintype.card (Fin s × Fin (dimP β - 1))) + 1)
    with hγ
  have hγ0 : 0 < γ := by positivity
  set δ : ℝ := ε'' / (48 * Cm * H * γ) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N₀, hN₀2, hpiece⟩ := cfOrb_piece_qual (β := β) hu hap s hd hdeg Cn (by omega) hCu1 hCu
    hH'2 T hTpos hδ0
  obtain ⟨CA, hCA, hlogb⟩ := cterm_log_pow_bound 1 (b := 1 / 2) (by norm_num) (by norm_num)
  set A3 := cTermA3 β s with hA3
  set X₀ : ℝ := max 4 (max ((N₀ : ℝ) ^ 2) (max ((H ^ (100 * ((A3 : ℝ) + 1))) ^ 2)
    (max ((20 / ε'') ^ 2) ((32 * Cm * H * CA / ε'') ^ 2)))) with hX₀
  refine ⟨X₀, fun X hX b m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXi : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ X₀ → y ≤ Real.sqrt X := fun y hy h =>
    cfOrb_sqrt_ge hy (h.trans hX)
  have hsqN : (N₀ : ℝ) ≤ Real.sqrt X :=
    hXi _ (Nat.cast_nonneg _) ((le_max_left _ _).trans (le_max_right _ _))
  have hsqH : H ^ (100 * ((A3 : ℝ) + 1)) ≤ Real.sqrt X :=
    hXi _ (by positivity) (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hsqε : 20 / ε'' ≤ Real.sqrt X := hXi _ (by positivity)
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _))
  have hsqL : 32 * Cm * H * CA / ε'' ≤ Real.sqrt X := hXi _ (by positivity)
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _))
  have hsq0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hsqX : Real.sqrt X ≤ X := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hA3pos : (0 : ℝ) < 100 * ((A3 : ℝ) + 1) := by positivity
  have hmfY : ∀ Y : ℝ, Real.sqrt X ≤ Y →
      β ^ w ≤ Y ^ ((1 : ℝ) / (100 * ((cTermA3 β P.natDegree : ℕ) + 1))) := by
    intro Y hY
    calc β ^ w = (H ^ (100 * ((A3 : ℝ) + 1))) ^ ((1 : ℝ) / (100 * ((A3 : ℝ) + 1))) := by
          rw [← Real.rpow_mul hH0.le]; rw [show 100 * ((A3 : ℝ) + 1) * (1 / (100 * (A3 + 1))) = 1
            by field_simp]; rw [Real.rpow_one]
      _ ≤ Y ^ ((1 : ℝ) / (100 * ((A3 : ℝ) + 1))) :=
          Real.rpow_le_rpow (by positivity) (hsqH.trans hY) (by positivity)
  have hmfX := hmfY X hsqX
  -- the failures
  set Fail := (Icc 1 ⌊2 * X⌋₊).filter (fun n => ¬ cTermLowSuccess β B (cTermRho Fr) (c : ℝ) D0
    P.natDegree w ((intEval P n + b : ℤ) : ℝ)) with hFaildef
  have hFail : (Fail.card : ℝ) ≤ Cm * X * H ^ (-c₀) :=
    (hmf1 X hX1 hmfX b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cmf 1) hX0.le) (by positivity))
  -- the common terminal cut
  set L := cTermL β s w with hL
  set v : ℕ → ℝ := fun n => ((intEval P n + b : ℤ) : ℝ) with hv
  set W₁ := (range (⌈2 * X⌉₊ + 1)).sup
    (fun n => max (cfcmpTop β (S → S) (v n / c) L) (topPlace β (v n / c))) with hW₁
  have hW₁le : ∀ n, n ≤ ⌈2 * X⌉₊ → cfcmpTop β (S → S) (v n / c) L ≤ W₁ ∧
      topPlace β (v n / c) ≤ W₁ := by
    intro n hn
    have h := Finset.le_sup (f := fun n => max (cfcmpTop β (S → S) (v n / c) L)
      (topPlace β (v n / c))) (mem_range.2 (Nat.lt_succ_of_le hn))
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  -- the functions of the block estimate
  set TP : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → (Fin (dimP β) → ℝ) := fun r =>
    cTermTorusPt aR UR Mw (intEval P (r + 0) + (b : ℤ)) (intEval P 0 + (b : ℤ)) AR with hTP
  set x : ℕ → Fin (dimP β) → ℝ := fun n => cTermPt β (c : ℝ) D0 (cTermR β s w) (v n) with hx
  set tbl : Finset (S → S) → (Fin (dimP β) → ℝ) → ℂ := fun V =>
    St.table (cylTable M o Φ) V W₁ w with htbl
  set img : ℕ → Finset (S → S) := fun n => cTermImage Fr s w W₁ (v n / c) with himg
  set Fb : ℕ → ℂ := fun n => cfcmpOrb c Fr (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ L (v n) with hFb
  have hFb1 : ∀ n, ‖Fb n‖ ≤ 1 := fun n => cfOrb_norm_cfcmpOrb_le c M o Fr hΦ D₁ L (v n)
  have htbl1 : ∀ V y, ‖tbl V y‖ ≤ 1 := fun V y =>
    cfOrb_table_norm_le St _ (cfOrb_cylTable_norm_le o hΦ) V W₁ w y
  have hper : ∀ V y (z : Fin (dimP β) → ℤ), tbl V (y + fun k => (z k : ℝ)) = tbl V y :=
    fun V y z => St.cfOrb_table_add_int hW hP ht₀ _ V W₁ w y z
  have hAR' : ∀ n : ℕ, ((St.s.factorial : ℕ) : ℚ) * (P.eval (n : ℚ) - P.eval 0) =
      ∑ l : Fin St.s, (AR l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) := by
    intro n
    have := hAR n
    simp only [Nat.add_zero, Nat.cast_zero] at this
    exact this
  have hCle : (β ^ w) ^ Cpw ≤ H' ^ Cn := by
    calc (β ^ w) ^ Cpw ≤ H ^ ((Cn : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hH1 ?_
          rw [hCn]; push_cast
          linarith [Nat.le_ceil Cpw]
      _ = H ^ Cn := Real.rpow_natCast H Cn
      _ ≤ H' ^ Cn := pow_le_pow_left₀ hH0.le hH'H _
  have hpw : ∀ V, ∀ r < T, CTermPiecewise (fun θ => tbl V (TP r θ)) (H' ^ Cn) := by
    intro V r _
    exact cfOrb_piecewise_mono (hCpw w hw1'' aR UR hid AR hAR' (b : ℤ) r (cylTable M o Φ) V W₁)
      hCle
  have hxT : ∀ n, 1 ≤ n → ∃ z : Fin (dimP β) → ℤ,
      x n = TP (n % T) (cTermParam β s T n) + fun k => (z k : ℝ) := by
    intro n _
    obtain ⟨z, hz⟩ := hclR (b : ℤ) (n % T) n (Nat.mod_modEq n T).symm
    exact ⟨z, funext fun k => hz k⟩
  -- the summands
  have hm₂X : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  have huC : ∀ n, ‖u n / (Cu : ℂ)‖ ≤ 1 := by
    intro n
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      div_le_one (by linarith)]
    exact hCu n
  set F : ℕ → ℂ := fun n => if n ∈ Icc m₁ m₂ then u n / (Cu : ℂ) * Fb n else 0 with hFdef
  set Gv : Finset (S → S) → ℕ → ℂ := fun V n =>
    if n ∈ Icc m₁ m₂ then u n / (Cu : ℂ) * tbl V (x n) else 0 with hGvdef
  have hF1 : ∀ n, ‖F n‖ ≤ 1 := by
    intro n; simp only [hFdef]; split_ifs
    · rw [norm_mul]; exact mul_le_one₀ (huC n) (norm_nonneg _) (hFb1 n)
    · simp
  have hG1 : ∀ V n, ‖Gv V n‖ ≤ 1 := by
    intro V n; simp only [hGvdef]; split_ifs
    · rw [norm_mul]; exact mul_le_one₀ (huC n) (norm_nonneg _) (htbl1 V _)
    · simp
  have hF0 : ∀ n, ⌊X⌋₊ < n → F n = 0 := by
    intro n hn
    simp only [hFdef]
    rw [if_neg]
    intro h
    have := (mem_Icc.1 h).2
    omega
  have hgood : ∀ n ∈ Ico 1 (⌈2 * X⌉₊ + 1), n ∉ Fail → F n = Gv (img n) n := by
    intro n _ hnF
    simp only [hFdef, hGvdef]
    split_ifs with hn
    · have hn1 := mem_Icc.1 hn
      have hn1' : 1 ≤ n := hm₁.trans hn1.1
      have hn2X : n ≤ ⌊2 * X⌋₊ := (hn1.2.trans hm₂X).trans (Nat.floor_mono (by linarith))
      have hn2X' : n ≤ ⌈2 * X⌉₊ := hn2X.trans (Nat.floor_le_ceil _)
      have hsucc : cTermLowSuccess β B (cTermRho Fr) (c : ℝ) D0 P.natDegree w (v n) := by
        by_contra h
        exact hnF (mem_filter.2 ⟨mem_Icc.2 ⟨hn1', hn2X⟩, h⟩)
      have hcast := cfOrb_cast_eval hnn hn1' b
      have htop : cfcmpTop β (S → S) ((((intEval P n).toNat + b : ℕ) : ℝ) / c) L ≤ W₁ := by
        rw [← hcast]; exact (hW₁le n hn2X').1
      have ht := htail w hw1' ((intEval P n).toNat + b) (by rw [← hcast]; exact hsucc) W₁ htop
      congr 1
      simp only [hFb, htbl, himg, hx, hv]
      rw [hcast]
      exact ht
    · rfl
  -- the smoothing error coefficient
  set α : ℝ := 2 * cH * (H' ^ (6 * Cn))⁻¹ with hαdef
  have hα0 : 0 ≤ α := by positivity
  have hα : 4 * α ≤ ε'' / 8 := by
    have h1 : H' ≤ H' ^ (6 * Cn) := by
      calc H' = H' ^ 1 := (pow_one H').symm
        _ ≤ H' ^ (6 * Cn) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : (H' ^ (6 * Cn))⁻¹ ≤ H'⁻¹ := inv_anti₀ hH'0 h1
    have h3 : 64 * cH / ε'' ≤ H' := le_max_right _ _
    have h4 : H'⁻¹ ≤ ε'' / (64 * cH) := by
      rw [inv_le_comm₀ hH'0 (by positivity), inv_div]; exact h3
    have : α ≤ 2 * cH * (ε'' / (64 * cH)) := by
      rw [hαdef]; exact mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)
    have e : 2 * cH * (ε'' / (64 * cH)) = ε'' / 32 := by field_simp; ring
    linarith
  -- the block bound
  set αd : ℝ := 2 * Cm * H ^ (-c₁) + 2 * α + 3 * Cm * H * γ * δ with hαd
  have hαd0 : 0 ≤ αd := by positivity
  have hB : ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X → ‖∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, F n‖ ≤
      2 * (((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter (· ∈ Fail)).card : ℝ) + αd * Y + 2 * Cm * H := by
    intro Y hY1 hY2
    have hsq2 : 2 ≤ Real.sqrt X := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hX4
    have hY1' : 1 ≤ Y := by linarith
    have hY0 : 0 < Y := by linarith
    obtain ⟨m, a, E, hm, ha, ha0, ham, hE, hU⟩ := hmf3 Y hY1' (hmfY Y hY1) b W₁ (fun n hn =>
      (hW₁le n ((mem_Ico.1 hn).2.le.trans (Nat.ceil_mono (by linarith)))).2)
    have hlb : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hY0).ne'
    have hhb1 : 1 ≤ ⌈2 * Y⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
    have hU' : ∀ j < m, ∀ n ∈ cfOrbPiece a ⌈Y⌉₊ ⌈2 * Y⌉₊ j,
        ∀ n' ∈ cfOrbPiece a ⌈Y⌉₊ ⌈2 * Y⌉₊ j, n ∉ E → n' ∉ E → img n = img n' := by
      intro j hj n hn n' hn' hnE hn'E
      rw [cfOrb_mem_piece hlb] at hn hn'
      exact hU j hj n (mem_Ico.2 hn.1) n' (mem_Ico.2 hn'.1) (mem_Ico.2 hn.2) (mem_Ico.2 hn'.2)
        hnE hn'E
    have hY2X : ⌈2 * Y⌉₊ ≤ ⌈2 * X⌉₊ + 1 := (Nat.ceil_mono (by linarith)).trans (Nat.le_succ _)
    have hgoodY : ∀ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, n ∉ Fail → F n = Gv (img n) n := by
      intro n hn hnF
      have := mem_Ico.1 hn
      exact hgood n (mem_Ico.2 ⟨hlb.trans this.1, this.2.trans_le hY2X⟩) hnF
    have hNN₀ : N₀ ≤ ⌈2 * Y⌉₊ := by
      have : (N₀ : ℝ) ≤ ⌈2 * Y⌉₊ := hsqN.trans (hY1.trans ((by linarith : Y ≤ 2 * Y).trans
        (Nat.le_ceil _)))
      exact_mod_cast this
    have hN3 : (⌈2 * Y⌉₊ : ℝ) ≤ 3 * Y :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    have hpieceY : ∀ V lo up, ⌈Y⌉₊ ≤ lo → up < ⌈2 * Y⌉₊ →
        ‖∑ n ∈ Icc lo up, Gv V n‖ ≤ α * ((Icc lo up).card : ℝ) + γ * δ * ⌈2 * Y⌉₊ := by
      intro V lo up hlo hup
      have h := hpiece ⌈2 * Y⌉₊ hNN₀ (tbl V) TP x (htbl1 V) (hper V) (hpw V) lo up (hlb.trans hlo)
        hup.le (fun n hn => hxT n (hlb.trans (hlo.trans (mem_Icc.1 hn).1))) m₁ m₂
      have e : ∑ n ∈ Icc lo up, Gv V n = (Cu : ℂ)⁻¹ *
          ∑ n ∈ Icc lo up, (if n ∈ Icc m₁ m₂ then u n * tbl V (x n) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hGvdef]
        split_ifs
        · ring
        · simp
      rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hCu0 : 0 < Cu := by linarith
      calc Cu⁻¹ * ‖∑ n ∈ Icc lo up, (if n ∈ Icc m₁ m₂ then u n * tbl V (x n) else 0)‖ ≤
          Cu⁻¹ * (2 * cH * (H' ^ (6 * Cn))⁻¹ * Cu * ((Icc lo up).card : ℝ) +
            T * ((10 * ((((KF : ℝ) + 1) ^ 2) ^ Fintype.card (Fin s × Fin (dimP β - 1))) + 1) *
              (Cu * (δ * ⌈2 * Y⌉₊)))) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = α * ((Icc lo up).card : ℝ) + γ * δ * ⌈2 * Y⌉₊ := by
          rw [hαdef, hγ]; field_simp
    have hg := cfOrb_block_glue_qual ⌈Y⌉₊ ⌈2 * Y⌉₊ m a E Fail hlb hhb1 ha ha0 ham F Gv img hF1
      hG1 hU' hgoodY α (γ * δ * ⌈2 * Y⌉₊) hpieceY
    refine hg.trans ?_
    have hE' : (E.card : ℝ) ≤ Cm * (Y * H ^ (-c₁) + H) :=
      hE.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hm' : (m : ℝ) ≤ Cm * H :=
      hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0.le)
    have hIco : ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) ≤ 2 * Y := by
      rw [Nat.card_Ico]
      have h1 : ((⌈2 * Y⌉₊ - ⌈Y⌉₊ : ℕ) : ℝ) = (⌈2 * Y⌉₊ : ℝ) - ⌈Y⌉₊ := by
        rw [Nat.cast_sub (Nat.ceil_mono (by linarith))]
      rw [h1]
      have h2 : (⌈2 * Y⌉₊ : ℝ) < 2 * Y + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil _
      linarith
    have h3 : (m : ℝ) * (γ * δ * ⌈2 * Y⌉₊) ≤ Cm * H * (γ * δ * (3 * Y)) :=
      mul_le_mul hm' (mul_le_mul_of_nonneg_left hN3 (by positivity)) (by positivity)
        (by positivity)
    have h4 : α * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) ≤ α * (2 * Y) :=
      mul_le_mul_of_nonneg_left hIco hα0
    rw [hαd]
    linarith
  have hdy := cfOrb_dyadic_qual hX4 F hF1 hF0 Fail αd (2 * Cm * H) hαd0 hB
  -- the sum in terms of `F`
  have hsum : ∑ n ∈ Icc m₁ m₂, u n * cfcmpOrb c Fr (cfOrbRule M o Φ) (cfOrbTau h₀) D₁
      (cTermL β P.natDegree w) (((intEval P n + b : ℤ) : ℝ)) =
      (Cu : ℂ) * ∑ n ∈ range (⌊X⌋₊ + 1), F n := by
    have hsub : Icc m₁ m₂ ⊆ range (⌊X⌋₊ + 1) := fun n hn =>
      mem_range.2 (Nat.lt_succ_of_le ((mem_Icc.1 hn).2.trans hm₂X))
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp only [hFdef]; rw [if_neg hn]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hFdef]
    rw [if_pos hn]
    have hCu0 : (Cu : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Cu ≠ 0)
    have e : (Cu : ℂ) * (u n / (Cu : ℂ) * Fb n) = u n * Fb n := by field_simp
    rw [e]
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  -- the final numerics
  have hFailc : 2 * (Fail.card : ℝ) ≤ 2 * Cm * H ^ (-cc) * X := by
    have h1 : H ^ (-c₀) ≤ H ^ (-cc) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg (min_le_left _ _))
    have : Cm * X * H ^ (-c₀) ≤ Cm * X * H ^ (-cc) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hc₁c : H ^ (-c₁) ≤ H ^ (-cc) :=
    Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg (min_le_right _ _))
  have hγδ : 6 * Cm * H * γ * δ = ε'' / 8 := by rw [hδ]; field_simp; ring
  have hαdX : 2 * αd * X ≤ 4 * Cm * H ^ (-cc) * X + ε'' / 4 * X := by
    have h1 : 2 * αd = 4 * Cm * H ^ (-c₁) + 4 * α + 6 * Cm * H * γ * δ := by rw [hαd]; ring
    rw [h1, hγδ]
    have h2 : 4 * Cm * H ^ (-c₁) ≤ 4 * Cm * H ^ (-cc) :=
      mul_le_mul_of_nonneg_left hc₁c (by positivity)
    calc (4 * Cm * H ^ (-c₁) + 4 * α + ε'' / 8) * X ≤
        (4 * Cm * H ^ (-cc) + ε'' / 8 + ε'' / 8) * X :=
          mul_le_mul_of_nonneg_right (by linarith) hX0.le
      _ = 4 * Cm * H ^ (-cc) * X + ε'' / 4 * X := by ring
  have hsqXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hsmall : 4 * Real.sqrt X + 1 ≤ ε'' / 4 * X := by
    have h1 : 1 ≤ Real.sqrt X := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have h2 : 20 ≤ ε'' * Real.sqrt X := by
      rw [div_le_iff₀ hε''0] at hsqε; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg X)
    rw [mul_assoc, hsqXX] at h3
    linarith
  have hlogc : ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * (2 * Cm * H) ≤ ε'' / 4 * X := by
    have hJ := cfOrb_log_count hX4
    have hl := hlogb (2 * X) (by linarith)
    rw [pow_one] at hl
    have h2X : (2 * X) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt X := by
      rw [Real.mul_rpow (by norm_num) hX0.le, ← Real.sqrt_eq_rpow X, ← Real.sqrt_eq_rpow 2]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h3 : 32 * Cm * H * CA ≤ ε'' * Real.sqrt X := by
      rw [div_le_iff₀ hε''0] at hsqL; linarith
    have hCmH : 0 ≤ 2 * Cm * H := by positivity
    calc ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * (2 * Cm * H) ≤
        (2 * (1 + Real.log (2 * (2 * X)))) * (2 * Cm * H) :=
          mul_le_mul_of_nonneg_right hJ hCmH
      _ ≤ (2 * (CA * (2 * Real.sqrt X))) * (2 * Cm * H) := by
          refine mul_le_mul_of_nonneg_right ?_ hCmH
          have := mul_le_mul_of_nonneg_left h2X hCA.le
          linarith
      _ = (32 * Cm * H * CA) * Real.sqrt X / 4 := by ring
      _ ≤ (ε'' * Real.sqrt X) * Real.sqrt X / 4 := by
          gcongr
      _ = ε'' / 4 * X := by rw [mul_assoc, hsqXX]; ring
  have htot : ‖∑ n ∈ range (⌊X⌋₊ + 1), F n‖ ≤ (6 * Cm * H ^ (-cc) + ε'') * X := by
    refine hdy.trans ?_
    have := mul_pos hε''0 hX0
    linarith
  calc Cu * ‖∑ n ∈ range (⌊X⌋₊ + 1), F n‖ ≤ Cu * ((6 * Cm * H ^ (-cc) + ε'') * X) :=
        mul_le_mul_of_nonneg_left htot (by linarith)
    _ = (6 * Cm * Cu * H ^ (-cc) + ε') * X := by
        rw [hε'']; field_simp

end GelfondSarnak.PisotNumeration
