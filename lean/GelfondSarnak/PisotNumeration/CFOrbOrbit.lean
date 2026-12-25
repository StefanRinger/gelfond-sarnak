import GelfondSarnak.PisotNumeration.CFOrbDyadic
import GelfondSarnak.PisotNumeration.CFOrbTail
import GelfondSarnak.PisotNumeration.CFOrbSplit
import GelfondSarnak.PisotNumeration.CTermRayTori
import GelfondSarnak.PisotNumeration.CTermTableModes

/-!
# The orbit-expectation sums, power part (`CFOrbOrbitSum` from `c:finite-tail`)

Paper, proof of Theorem `c:finite-state-orbit`, the steps after the comparison: "On lower
success, Lemma `c:finite-tail` makes this expectation the finite table `𝒯_{U,t,w}(x_v)`.
Lemma `c:marker-failure` reduces to `U` constant on `O(H)` intervals off `O(XH^{−c₁}+H)` inputs.
On each common-torus class from Lemma `c:ray-tori`, `x_v` is a coordinate of a common torus and
the table is constant off `H^C` hyperplanes. ... For `μ, λ`, smooth the table at `H ≍ X^ε`.
Each mode, including constants, is a real polynomial twist on an interval and a progression, so
Theorem `a:polynomial-twist` gives `O(X^{1−η_*})`. Thus the `O(H^{C'})` modes, `O(H)`
intervals and `O(H^C)` classes contribute `O(X^{1−η_*}H^{C''})`, and the smoothing error is
`O(XH^{−1})`."

`cfOrb_orbitSum_of`: `CFOrbOrbitSum` from Barge's weak finiteness, `GRHDirichlet` (through
`a:polynomial-twist`) and `CFOrbFiniteTail` (Lemma `c:finite-tail`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

/-! ### Numerical lemmas -/

theorem cfOrb_neg_rpow_le {X H ε c : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c)
    (hH : X ^ (ε / 2) ≤ H) : H ^ (-c) ≤ X ^ (-(c * ε / 2)) := by
  have hX0 : 0 < X := by linarith
  calc H ^ (-c) ≤ (X ^ (ε / 2)) ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hH (by linarith)
    _ = X ^ (-(c * ε / 2)) := by rw [← Real.rpow_mul hX0.le]; ring_nf

theorem cfOrb_mul_rpow_neg {X a : ℝ} (hX : 0 < X) : X * X ^ (-a) = X ^ (1 - a) := by
  rw [sub_eq_add_neg, Real.rpow_add hX, Real.rpow_one]

theorem cfOrb_pow_le_rpow {X H ε : ℝ} (hX : 0 ≤ X) (hH0 : 0 ≤ H) (hHX : H ≤ X ^ ε) (n : ℕ) :
    H ^ n ≤ X ^ (ε * n) :=
  (pow_le_pow_left₀ hH0 hHX n).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hX])

theorem cfOrb_log_count {X : ℝ} (hX : 4 ≤ X) :
    ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (2 * (2 * X))) := by
  have hX0 : 0 < X := by linarith
  have hsq1 : 1 ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hfl : ⌊Real.sqrt X⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  set J := Nat.log 2 ⌊Real.sqrt X⌋₊
  have h2J : ((2 : ℝ) ^ J) ≤ X := by
    have h1 : ((2 ^ J : ℕ) : ℝ) ≤ ⌊Real.sqrt X⌋₊ := by exact_mod_cast Nat.pow_log_le_self 2 hfl
    have h2 : (⌊Real.sqrt X⌋₊ : ℝ) ≤ Real.sqrt X := Nat.floor_le (by positivity)
    have h3 : Real.sqrt X ≤ X := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    push_cast at h1; linarith
  have hlog : (J : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2J
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlX : Real.log X ≤ Real.log (2 * (2 * X)) := Real.log_le_log hX0 (by linarith)
  have hlX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hJ : (J : ℝ) ≤ 2 * Real.log X := by nlinarith
  push_cast
  linarith

/-- `CTermPiecewise` is monotone in the number of hyperplanes. -/
theorem cfOrb_piecewise_mono {m : Type} [Fintype m] {f : (m → ℝ) → ℂ} {N N' : ℝ}
    (h : CTermPiecewise f N) (hN : N ≤ N') : CTermPiecewise f N' := by
  obtain ⟨F, hF, hF0, hFf⟩ := h
  exact ⟨F, hF.trans hN, hF0, hFf⟩

/-! ### The assembly -/

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:finite-state-orbit (proof, power part after the comparison): the orbit
expectations of the product-machine rule, at the cut `L = A₃w + ⌊w/3⌋` with
`X^{ε/2} ≤ β^w ≤ X^ε`, against twisted Möbius/Liouville weights on progression cuts, are
`O(X^{1−η})`. From Lemma `c:finite-tail` (`CFOrbFiniteTail`), `c:marker-failure`,
`c:ray-tori`, the smoothing of `c:table-modes` and Theorem `a:polynomial-twist`. -/
theorem cfOrb_orbitSum_of (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hTail : CFOrbFiniteTail) :
    CFOrbOrbitSum := by
  intro β _ hP hβ c hc S _ _ M o hM0 Fr h₀ Φ hΦ P hint hdeg hlc hnn k D₁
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
  obtain ⟨Kc, c0, A, EM, ET, hKc, hc0, hglue⟩ :=
    cfOrb_block_glue (β := β) hGRH s hdeg hd Cn (by omega) k
  obtain ⟨κ₁, hκ₁⟩ := pow_unbounded_of_one_lt (cTermNβ β : ℝ) hβ1
  set A3 := cTermA3 β s with hA3
  set κ := κ₁ * (A3 + 1) with hκ
  set T₀ : ℕ := s.factorial * (Cβc * D0) with hT₀
  set cH := cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) with hcH
  have hcH0 : 0 < cH := cfOrbCH_pos _
  set Cm := max Cmf 1 with hCm
  have hCm1 : 1 ≤ Cm := le_max_right _ _
  set ε₀ : ℝ := min (1 / (200 * ((A3 : ℝ) + 1))) (min (1 / (16 * ((κ : ℝ) + ET + 1)))
    (c0 / (2 * (1 + (κ : ℝ) + EM)))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀0, fun ε hε hεε₀ => ?_⟩
  have hεA : ε ≤ 1 / (200 * ((A3 : ℝ) + 1)) := hεε₀.trans (min_le_left _ _)
  have hεT : ε * ((κ : ℝ) + ET) ≤ 1 / 16 := by
    have h1 : ε ≤ 1 / (16 * ((κ : ℝ) + ET + 1)) :=
      hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hεM : ε * (1 + (κ : ℝ) + EM) ≤ c0 / 2 := by
    have h1 : ε ≤ c0 / (2 * (1 + (κ : ℝ) + EM)) :=
      hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hε1 : ε ≤ 1 / 200 := by
    refine hεA.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ A3 := Nat.cast_nonneg _
    nlinarith
  set η₁ : ℝ := min (min (c₀ * ε / 2) (c₁ * ε / 2)) (min (ε / 2) (c0 / 2)) with hη₁
  have hη₁0 : 0 < η₁ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hη₁a : η₁ ≤ c₀ * ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₁b : η₁ ≤ c₁ * ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη₁c : η₁ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₁d : η₁ ≤ c0 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨CA, hCA, hlogb⟩ := cterm_log_pow_bound (A + 1) (b := η₁ / 2) (by positivity)
    (by linarith)
  set Wst := max (max w₀ w₁) 1 with hWst
  set X₀ : ℝ := max 4 (max ((T₀ : ℝ) ^ 16) (max ((β ^ Wst) ^ (2 / ε)) (2 ^ (2 / ε))))
    with hX₀
  set K' : ℝ := 6 * Cm + 6 * cH + 2 * Cm * T₀ * Kc with hK'
  refine ⟨η₁ / 2, 5 + 4 * K' * CA, X₀, by positivity, ?_⟩
  intro X hX w hw1 hw2 u hu b cut hcut Q₀ hQ₀
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set H := β ^ w with hHdef
  have hH0 : 0 < H := by positivity
  have hXε2 : ∀ y : ℝ, 0 < y → y ^ (2 / ε) ≤ X → y ≤ X ^ (ε / 2) := by
    intro y hy hyX
    calc y = (y ^ (2 / ε)) ^ (ε / 2) := by
          rw [← Real.rpow_mul hy.le, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ X ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hyX (by positivity)
  have hWw : Wst ≤ w := by
    by_contra hlt
    push Not at hlt
    have h1 : β ^ w < β ^ Wst := pow_lt_pow_right₀ hβ1 hlt
    have h2 : β ^ Wst ≤ X ^ (ε / 2) := hXε2 _ (by positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hX))
    linarith
  have hH2 : 2 ≤ H := (hXε2 2 (by norm_num)
    (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hX))).trans hw1
  have hH1 : 1 ≤ H := by linarith
  have hT₀X : (T₀ : ℝ) ≤ X ^ (1 / 16 : ℝ) := by
    have h1 : (T₀ : ℝ) ^ 16 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
    calc (T₀ : ℝ) = ((T₀ : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ X ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h1)
          (by norm_num)
  have hw0 : w₀ ≤ w := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hWw
  have hw1' : w₁ ≤ w := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hWw
  have hw1'' : 1 ≤ w := le_trans (le_max_right _ _) hWw
  -- the marker-failure conditions
  have hA3pos : (0 : ℝ) < 100 * ((A3 : ℝ) + 1) := by positivity
  have hmfX : β ^ w ≤ X ^ ((1 : ℝ) / (100 * ((cTermA3 β P.natDegree : ℕ) + 1))) := by
    refine hw2.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    refine hεA.trans ?_
    rw [div_le_div_iff₀ (by positivity) hA3pos]
    nlinarith
  have hmfY : ∀ Y : ℝ, Real.sqrt X ≤ Y →
      β ^ w ≤ Y ^ ((1 : ℝ) / (100 * ((cTermA3 β P.natDegree : ℕ) + 1))) := by
    intro Y hY
    have hsq0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
    refine hw2.trans ?_
    calc X ^ ε ≤ X ^ ((1 : ℝ) / (200 * ((A3 : ℝ) + 1))) :=
          Real.rpow_le_rpow_of_exponent_le hX1 hεA
      _ = (Real.sqrt X) ^ ((1 : ℝ) / (100 * ((A3 : ℝ) + 1))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]; congr 1; field_simp; ring
      _ ≤ Y ^ ((1 : ℝ) / (100 * ((A3 : ℝ) + 1))) :=
          Real.rpow_le_rpow hsq0 hY (by positivity)
  obtain ⟨hmf1, -, hmf3⟩ := hmf w hw0
  -- the failures of the three low requirements
  set Fail := (Icc 1 ⌊2 * X⌋₊).filter (fun n => ¬ cTermLowSuccess β B (cTermRho Fr) (c : ℝ) D0
    P.natDegree w ((intEval P n + b : ℤ) : ℝ)) with hFaildef
  have hFail : (Fail.card : ℝ) ≤ Cm * X * H ^ (-c₀) := by
    exact (hmf1 X hX1 hmfX b).trans (mul_le_mul_of_nonneg_right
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
  -- the common torus (c:ray-tori)
  obtain ⟨aR, UR, hid, -, -, h2R, -⟩ := hrt D0 (cTermR β s w) hD0
  obtain ⟨AR, hAR, hclR⟩ := h2R P hint 0
  set Mw := Cβc * D0 * cTermNβ β ^ (cTermR β s w) with hMw
  set T := s.factorial * Mw with hTdef
  have hNβ0 : 0 < cTermNβ β := calgNβ_pos (β := β) (by linarith)
  have hTpos : 0 < T := by
    rw [hTdef, hMw]
    have := Nat.factorial_pos s
    positivity
  have hTle : (T : ℝ) ≤ T₀ * H ^ κ := by
    have h1 : ((cTermNβ β : ℕ) : ℝ) ^ (cTermR β s w) ≤ H ^ κ := by
      calc ((cTermNβ β : ℕ) : ℝ) ^ (cTermR β s w) ≤ (β ^ κ₁) ^ (cTermR β s w) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hκ₁.le _
        _ = H ^ κ := by
            rw [hHdef, hκ, ← pow_mul, ← pow_mul]; congr 1; simp only [cTermR]; ring
    rw [hTdef, hMw, hT₀]
    push_cast
    have : (0 : ℝ) ≤ (s.factorial : ℝ) * ((Cβc : ℝ) * D0) := by positivity
    calc (s.factorial : ℝ) * ((Cβc : ℝ) * D0 * ((cTermNβ β : ℕ) : ℝ) ^ (cTermR β s w)) =
        ((s.factorial : ℝ) * ((Cβc : ℝ) * D0)) * ((cTermNβ β : ℕ) : ℝ) ^ (cTermR β s w) := by ring
      _ ≤ ((s.factorial : ℝ) * ((Cβc : ℝ) * D0)) * H ^ κ := mul_le_mul_of_nonneg_left h1 this
  have hTH : (T : ℝ) * H ^ ET ≤ (2 * X) ^ (1 / 8 : ℝ) := by
    have h1 : H ^ (κ + ET) ≤ X ^ (1 / 16 : ℝ) := by
      refine (cfOrb_pow_le_rpow hX0.le hH0.le hw2 _).trans
        (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
      push_cast; linarith
    calc (T : ℝ) * H ^ ET ≤ T₀ * H ^ κ * H ^ ET :=
          mul_le_mul_of_nonneg_right hTle (by positivity)
      _ = T₀ * H ^ (κ + ET) := by rw [pow_add]; ring
      _ ≤ X ^ (1 / 16 : ℝ) * X ^ (1 / 16 : ℝ) :=
          mul_le_mul hT₀X h1 (by positivity) (by positivity)
      _ = X ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ (2 * X) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hX0.le (by linarith) (by norm_num)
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
  have hCle : (β ^ w) ^ Cpw ≤ H ^ Cn := by
    rw [← Real.rpow_natCast H Cn]
    refine Real.rpow_le_rpow_of_exponent_le hH1 ?_
    rw [hCn]; push_cast
    linarith [Nat.le_ceil Cpw]
  have hpw : ∀ V, ∀ r < T, CTermPiecewise (fun θ => tbl V (TP r θ)) (H ^ Cn) := by
    intro V r _
    exact cfOrb_piecewise_mono (hCpw w hw1'' aR UR hid AR hAR' (b : ℤ) r (cylTable M o Φ) V W₁)
      hCle
  have hxT : ∀ n, 1 ≤ n → ∃ z : Fin (dimP β) → ℤ,
      x n = TP (n % T) (cTermParam β s T n) + fun k => (z k : ℝ) := by
    intro n _
    obtain ⟨z, hz⟩ := hclR (b : ℤ) (n % T) n (Nat.mod_modEq n T).symm
    exact ⟨z, funext fun k => hz k⟩
  have hgood : ∀ n ∈ cut.indices ⌊X⌋₊, n ∉ Fail → Fb n = tbl (img n) (x n) := by
    intro n hn hnF
    have hn' : n ∈ Icc 1 ⌊X⌋₊ := by
      unfold ProgressionCut.indices at hn
      exact (mem_filter.1 hn).1
    have hn1 := mem_Icc.1 hn'
    have hn2X : n ≤ ⌊2 * X⌋₊ :=
      hn1.2.trans (Nat.floor_mono (by linarith))
    have hn2X' : n ≤ ⌈2 * X⌉₊ := hn2X.trans (Nat.floor_le_ceil _)
    have hsucc : cTermLowSuccess β B (cTermRho Fr) (c : ℝ) D0 P.natDegree w (v n) := by
      by_contra h
      exact hnF (mem_filter.2 ⟨mem_Icc.2 ⟨hn1.1, hn2X⟩, h⟩)
    have hcast := cfOrb_cast_eval hnn hn1.1 b
    have htop : cfcmpTop β (S → S) ((((intEval P n).toNat + b : ℕ) : ℝ) / c) L ≤ W₁ := by
      rw [← hcast]; exact (hW₁le n hn2X').1
    have ht := htail w hw1' ((intEval P n).toNat + b) (by rw [← hcast]; exact hsucc) W₁ htop
    simp only [hFb, htbl, himg, hx, hv]
    rw [hcast]
    exact ht
  -- numerical facts at the scale `X`
  set L₀ : ℝ := (1 + Real.log (2 * (2 * X))) ^ A with hL₀
  have hlog0 : 0 ≤ Real.log (2 * (2 * X)) := Real.log_nonneg (by linarith)
  have hL₀1 : 1 ≤ L₀ := one_le_pow₀ (by linarith)
  have hXη : 0 ≤ X ^ (1 - η₁) := by positivity
  have hXc₀ : X * H ^ (-c₀) ≤ X ^ (1 - η₁) := by
    calc X * H ^ (-c₀) ≤ X * X ^ (-(c₀ * ε / 2)) :=
          mul_le_mul_of_nonneg_left (cfOrb_neg_rpow_le hX1 hc₀.le hw1) hX0.le
      _ = X ^ (1 - c₀ * ε / 2) := by rw [cfOrb_mul_rpow_neg hX0]
      _ ≤ X ^ (1 - η₁) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc₁ : X * H ^ (-c₁) ≤ X ^ (1 - η₁) := by
    calc X * H ^ (-c₁) ≤ X * X ^ (-(c₁ * ε / 2)) :=
          mul_le_mul_of_nonneg_left (cfOrb_neg_rpow_le hX1 hc₁.le hw1) hX0.le
      _ = X ^ (1 - c₁ * ε / 2) := by rw [cfOrb_mul_rpow_neg hX0]
      _ ≤ X ^ (1 - η₁) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hHX : H ≤ X ^ (1 - η₁) :=
    hw2.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hH6 : (H ^ (6 * Cn))⁻¹ * (3 * X) ≤ 3 * X ^ (1 - η₁) := by
    have h1 : H ≤ H ^ (6 * Cn) := by
      calc H = H ^ 1 := (pow_one H).symm
        _ ≤ H ^ (6 * Cn) := pow_le_pow_right₀ hH1 (by omega)
    have h2 : (H ^ (6 * Cn))⁻¹ ≤ X ^ (-(1 * ε / 2)) := by
      calc (H ^ (6 * Cn))⁻¹ ≤ H⁻¹ := inv_anti₀ hH0 h1
        _ = H ^ (-(1 : ℝ)) := (Real.rpow_neg_one H).symm
        _ ≤ X ^ (-(1 * ε / 2)) := cfOrb_neg_rpow_le hX1 zero_le_one hw1
    calc (H ^ (6 * Cn))⁻¹ * (3 * X) ≤ X ^ (-(1 * ε / 2)) * (3 * X) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = 3 * (X * X ^ (-(1 * ε / 2))) := by ring
      _ = 3 * X ^ (1 - 1 * ε / 2) := by rw [cfOrb_mul_rpow_neg hX0]
      _ ≤ 3 * X ^ (1 - η₁) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by norm_num)
  have hmainX : H * H ^ κ * H ^ EM * (2 * X) ^ (1 - c0) ≤ 2 * X ^ (1 - η₁) := by
    have h1 : H * H ^ κ * H ^ EM = H ^ (1 + κ + EM) := by rw [pow_add, pow_add, pow_one]
    have h2 : H ^ (1 + κ + EM) ≤ X ^ (c0 / 2) :=
      (cfOrb_pow_le_rpow hX0.le hH0.le hw2 _).trans
        (Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith))
    have h3 : (2 * X) ^ (1 - c0) ≤ 2 * X ^ (1 - c0) := by
      rw [Real.mul_rpow (by norm_num) hX0.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ (1 - c0) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    rw [h1]
    calc H ^ (1 + κ + EM) * (2 * X) ^ (1 - c0) ≤ X ^ (c0 / 2) * (2 * X ^ (1 - c0)) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = 2 * X ^ (1 - c0 / 2) := by
          rw [mul_left_comm, ← Real.rpow_add hX0]; ring_nf
      _ ≤ 2 * X ^ (1 - η₁) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by norm_num)
  -- the summand
  have hu1 : ∀ n, ‖(u.value n : ℂ) * eR (Q₀.eval (n : ℝ))‖ ≤ 1 := fun n => by
    rw [norm_mul, cfOrb_eR_eq, norm_ePhase, mul_one]; exact cfOrb_signed_norm_le hu n
  set F : ℕ → ℂ := fun n => if n ∈ cut.indices ⌊X⌋₊ then
    (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * Fb n else 0 with hFdef
  have hcutsub : ∀ n ∈ cut.indices ⌊X⌋₊, 1 ≤ n ∧ n ≤ ⌊X⌋₊ := by
    intro n hn
    unfold ProgressionCut.indices at hn
    exact mem_Icc.1 (mem_filter.1 hn).1
  have hF1 : ∀ n, ‖F n‖ ≤ 1 := by
    intro n
    simp only [hFdef]
    split_ifs
    · rw [norm_mul]; exact mul_le_one₀ (hu1 n) (norm_nonneg _) (hFb1 n)
    · simp
  have hF0 : ∀ n, ⌊X⌋₊ < n → F n = 0 := by
    intro n hn
    simp only [hFdef]
    rw [if_neg]
    intro hc'
    have := (hcutsub n hc').2
    omega
  have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
      cfcmpOrb c Fr (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ (cTermL β P.natDegree w)
        (((intEval P n + b : ℤ) : ℝ)) = ∑ n ∈ range (⌊X⌋₊ + 1), F n := by
    have hsub : cut.indices ⌊X⌋₊ ⊆ range (⌊X⌋₊ + 1) := fun n hn =>
      mem_range.2 (Nat.lt_succ_of_le (hcutsub n hn).2)
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp only [hFdef]; rw [if_neg hn])]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hFdef]
    rw [if_pos hn]
  -- the block bound
  have hBd : ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      ‖∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, F n‖ ≤ K' * X ^ (1 - η₁) * L₀ := by
    intro Y hY1 hY2
    have hsq : 2 ≤ Real.sqrt X := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hX4
    have hY1' : 1 ≤ Y := by linarith
    have hY0 : 0 < Y := by linarith
    obtain ⟨m, a, E, hm, ha, ha0, ham, hE, hU⟩ := hmf3 Y hY1' (hmfY Y hY1) b W₁ (fun n hn =>
      (hW₁le n ((mem_Ico.1 hn).2.le.trans (Nat.ceil_mono (by linarith)))).2)
    have hlb : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hY0).ne'
    have hhb : (⌈2 * Y⌉₊ : ℝ) ≤ 2 * X + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    have hU' : ∀ j < m, ∀ n ∈ cfOrbPiece a ⌈Y⌉₊ ⌈2 * Y⌉₊ j,
        ∀ n' ∈ cfOrbPiece a ⌈Y⌉₊ ⌈2 * Y⌉₊ j, n ∉ E → n' ∉ E → img n = img n' := by
      intro j hj n hn n' hn' hnE hn'E
      rw [cfOrb_mem_piece hlb] at hn hn'
      exact hU j hj n (mem_Ico.2 hn.1) n' (mem_Ico.2 hn'.1) (mem_Ico.2 hn.2) (mem_Ico.2 hn'.2)
        hnE hn'E
    have hNX : ((⌊X⌋₊ : ℕ) : ℝ) ≤ 2 * X := (Nat.floor_le hX0.le).trans (by linarith)
    have hg := hglue (2 * X) H T (by linarith) hH2 hTpos hTH Fb img tbl TP x hFb1 htbl1 hper
      hpw hxT ⌈Y⌉₊ ⌈2 * Y⌉₊ m a E Fail hlb hhb ha ha0 ham hU' ⌊X⌋₊ hNX u hu cut Q₀ hQ₀ hgood
    refine hg.trans ?_
    -- the counts
    have hE' : (E.card : ℝ) ≤ Cm * (X * H ^ (-c₁) + H) := by
      refine hE.trans ?_
      have h1 : Y * H ^ (-c₁) ≤ X * H ^ (-c₁) :=
        mul_le_mul_of_nonneg_right hY2 (by positivity)
      calc Cmf * (Y * H ^ (-c₁) + H) ≤ Cm * (Y * H ^ (-c₁) + H) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ Cm * (X * H ^ (-c₁) + H) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hm' : (m : ℝ) ≤ Cm * H :=
      hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0.le)
    have hIco : ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) ≤ 3 * X := by
      rw [Nat.card_Ico]
      have : ((⌈2 * Y⌉₊ - ⌈Y⌉₊ : ℕ) : ℝ) ≤ (⌈2 * Y⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      linarith
    have hK'0 : 0 ≤ 6 * Cm + 6 * cH := by positivity
    have ht1 : 2 * ((Fail.card : ℝ) + E.card) ≤ 6 * Cm * X ^ (1 - η₁) := by
      have a1 : Cm * X * H ^ (-c₀) ≤ Cm * X ^ (1 - η₁) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hXc₀ (by linarith)
      have a2 : Cm * (X * H ^ (-c₁) + H) ≤ Cm * (2 * X ^ (1 - η₁)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have ht2 : 2 * cH * (H ^ (6 * Cn))⁻¹ * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) ≤
        6 * cH * X ^ (1 - η₁) := by
      have h1 : (H ^ (6 * Cn))⁻¹ * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) ≤ 3 * X ^ (1 - η₁) :=
        (mul_le_mul_of_nonneg_left hIco (by positivity)).trans hH6
      calc 2 * cH * (H ^ (6 * Cn))⁻¹ * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) =
          2 * cH * ((H ^ (6 * Cn))⁻¹ * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ)) := by ring
        _ ≤ 2 * cH * (3 * X ^ (1 - η₁)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * cH * X ^ (1 - η₁) := by ring
    have ht3 : (m : ℝ) * ((T : ℝ) * (H ^ EM * (Kc * (2 * X) ^ (1 - c0) *
        (1 + Real.log (2 * (2 * X))) ^ A))) ≤ 2 * Cm * T₀ * Kc * X ^ (1 - η₁) * L₀ := by
      have hpos : 0 ≤ H ^ EM * (Kc * (2 * X) ^ (1 - c0) * L₀) := by positivity
      calc (m : ℝ) * ((T : ℝ) * (H ^ EM * (Kc * (2 * X) ^ (1 - c0) * L₀))) ≤
          (Cm * H) * ((T₀ * H ^ κ) * (H ^ EM * (Kc * (2 * X) ^ (1 - c0) * L₀))) :=
            mul_le_mul hm' (mul_le_mul_of_nonneg_right hTle hpos) (by positivity)
              (by positivity)
        _ = Cm * T₀ * Kc * L₀ * (H * H ^ κ * H ^ EM * (2 * X) ^ (1 - c0)) := by ring
        _ ≤ Cm * T₀ * Kc * L₀ * (2 * X ^ (1 - η₁)) :=
            mul_le_mul_of_nonneg_left hmainX (by positivity)
        _ = 2 * Cm * T₀ * Kc * X ^ (1 - η₁) * L₀ := by ring
    have hL : (6 * Cm + 6 * cH) * X ^ (1 - η₁) ≤ (6 * Cm + 6 * cH) * X ^ (1 - η₁) * L₀ :=
      le_mul_of_one_le_right (by positivity) hL₀1
    have e : K' * X ^ (1 - η₁) * L₀ = (6 * Cm + 6 * cH) * X ^ (1 - η₁) * L₀ +
        2 * Cm * T₀ * Kc * X ^ (1 - η₁) * L₀ := by rw [hK']; ring
    rw [e]
    linarith
  have hdy := cfOrb_dyadic hX4 F hF1 hF0 _ hBd
  rw [hsum]
  refine hdy.trans ?_
  have hJ := cfOrb_log_count hX4
  have hlg := hlogb (2 * X) (by linarith)
  have hη2 : η₁ / 2 ≤ 1 := by linarith
  have h2X : (2 * X) ^ (η₁ / 2) ≤ 2 * X ^ (η₁ / 2) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (η₁ / 2) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hη2
      _ = 2 := Real.rpow_one 2
  have hXX : X ^ (1 - η₁) * X ^ (η₁ / 2) = X ^ (1 - η₁ / 2) := by
    rw [← Real.rpow_add hX0]; ring_nf
  have hsqX : Real.sqrt X ≤ X ^ (1 - η₁ / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h1X : 1 ≤ X ^ (1 - η₁ / 2) := Real.one_le_rpow hX1 (by linarith)
  have hK'0 : 0 ≤ K' := by positivity
  have hJB : ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * (K' * X ^ (1 - η₁) * L₀) ≤
      4 * K' * CA * X ^ (1 - η₁ / 2) := by
    calc ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * (K' * X ^ (1 - η₁) * L₀) ≤
        (2 * (1 + Real.log (2 * (2 * X)))) * (K' * X ^ (1 - η₁) * L₀) :=
          mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = 2 * K' * X ^ (1 - η₁) * (1 + Real.log (2 * (2 * X))) ^ (A + 1) := by
          rw [hL₀, pow_succ]; ring
      _ ≤ 2 * K' * X ^ (1 - η₁) * (CA * (2 * X) ^ (η₁ / 2)) :=
          mul_le_mul_of_nonneg_left hlg (by positivity)
      _ ≤ 2 * K' * X ^ (1 - η₁) * (CA * (2 * X ^ (η₁ / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2X hCA.le) (by positivity)
      _ = 4 * K' * CA * (X ^ (1 - η₁) * X ^ (η₁ / 2)) := by ring
      _ = 4 * K' * CA * X ^ (1 - η₁ / 2) := by rw [hXX]
  have e : (5 + 4 * K' * CA) * X ^ (1 - η₁ / 2) =
      5 * X ^ (1 - η₁ / 2) + 4 * K' * CA * X ^ (1 - η₁ / 2) := by ring
  rw [e]
  linarith

end GelfondSarnak.PisotNumeration
