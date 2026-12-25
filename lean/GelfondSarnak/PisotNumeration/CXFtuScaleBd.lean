import GelfondSarnak.PisotNumeration.CXFtuBlockBd
import GelfondSarnak.PisotNumeration.CXFtuNum3
import GelfondSarnak.PisotNumeration.CXFtuGlueI
import GelfondSarnak.PisotNumeration.CXFtuResetStmt
import GelfondSarnak.PisotNumeration.CXFtuCellStmt
import GelfondSarnak.PisotNumeration.CFOrbParam
import GelfondSarnak.PisotNumeration.CTorCoding

/-!
# The dyadic blocks at scale `X`

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
the parameters (`H = β^w` with `X^{ε/2} ≤ H ≤ X^ε`, the common terminal cut `W₁`, the residue
`cls` of `v` modulo `D₋` on a progression modulo `s!·D₋`, the depth exponent
`δ' = min(c₀/8, 1/16)`), the failure counts (`c:marker-failure` for both frames, the central and
deep negative resets `CXFtuCentralResetFail`, `CXFtuDeepResetFail`, the bad negative grid cells
`CXFtuBadCells`, the positive partition) and the bound `O(X^{1−η}(log X)^A)` on each dyadic block
`[⌈Y⌉, ⌈2Y⌉)`, `√X ≤ Y ≤ X` (`cxftu_block_bound`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:full-automata (quantitative evaluation): the bound on the dyadic blocks at every
large scale `X`, on progressions with a fixed residue modulo `s!·D₋`. -/
theorem cxftu_scale_bound (hC : CXFtuCentralResetFail) (hD : CXFtuDeepResetFail)
    (hB : CXFtuBadCells) (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hF : CNegativeFrequency)
    (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m) (hcase : 3 ≤ dimP β ∨ 1 < cTermNβ β)
    (hM0 : M.step 0 M.initial = M.initial) (FrP FrN : PisotFrame (lowFirst M) β)
    (rad : S → S) (o : S → ℝ → ℂ) (ho : ∀ s x, ‖o s x‖ ≤ 1) (P : Polynomial ℚ)
    (hint : IntegerValued P) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (k : ℕ) :
    ∃ (η₁ K' X₂ : ℝ) (A : ℕ), 0 < η₁ ∧ η₁ ≤ 1 ∧ 0 ≤ K' ∧ 4 ≤ X₂ ∧ ∀ X : ℝ, X₂ ≤ X →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) → ∀ (b : ℕ)
        (cut : ProgressionCut) (r : ℤ), (∀ n ∈ cut.indices ⌊X⌋₊,
          Int.ModEq ((P.natDegree.factorial * FrN.D0 (Nat.succ_pos _) : ℕ) : ℤ) n r) →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k → ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
        ‖∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, (if n ∈ cut.indices ⌊X⌋₊ then
            (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
              cxftbProj FrP FrN rad o ((intEval P n).toNat + b) else 0)‖ ≤
          K' * X ^ (1 - η₁) * (1 + Real.log (2 * (2 * X))) ^ A := by
  set s := P.natDegree with hs
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hd : 2 ≤ dimP β := two_le_dimP (fun n h => hβ n h.symm)
  set ρ := csampRho β with hρdef
  have hρ0 : 0 < ρ := csep_rho_pos hP hd
  have hρ1 : ρ < 1 := csep_rho_lt_one hP hd
  set DP := FrP.D0 (Nat.succ_pos _) with hDP
  set DN := FrN.D0 (Nat.succ_pos _) with hDN
  have hDP0 : 0 < DP := FrP.D0_pos _
  have hDN0 : 0 < DN := FrN.D0_pos _
  set L := (cTermRho FrN).length with hL
  -- the terminal markers (c:terminal, c = 1, h₀ = 1)
  obtain ⟨B, t₀, v₀, cmin, hBε, hv₀, ht₀, -, hcmin, h2v, hrest⟩ :=
    cTermTerminal_holds hW β hP 1 one_pos
  obtain ⟨wT, hwT⟩ := hrest 1
  obtain ⟨Nn, hNn⟩ := pow_unbounded_of_one_lt (2 / v₀) hβ1
  have hgap : 0 < cmin - 2 * v₀ := by linarith
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt (((1 : ℕ) : ℝ) / ((1 : ℝ) * (cmin - 2 * v₀))) hβ1
  obtain ⟨w₃, hw₃⟩ := pow_unbounded_of_one_lt (2 : ℝ) hβ1
  obtain ⟨wR, hwR⟩ := pow_unbounded_of_one_lt
    (2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1)) hβ1
  -- the marker failures of both frames (c:marker-failure)
  obtain ⟨c₀P, c₁P, CmP, hc₀P, hc₁P, w₀P, hmfP⟩ := cTermMarkerFailure_holds hW β hP hβ 1
    ⟨1, by simp⟩ one_pos P hint hdeg hlc S M FrP B hBε DP hDP0
  obtain ⟨c₀N, _c₁N, CmN, hc₀N, -, w₀N, hmfN⟩ := cTermMarkerFailure_holds hW β hP hβ 1
    ⟨1, by simp⟩ one_pos P hint hdeg hlc S M FrN B hBε DN hDN0
  -- the central negative resets
  obtain ⟨A₄, κC, cC, CC, hκC, hcC, wC, hCw⟩ := hC hW hF β hP hβ hcase S M FrN P hint hdeg hlc hnn
  -- the block estimate for the double table
  obtain ⟨Cβc, Cn, Kc, c0, A, EM, ET, hCβc, hCn, hKc, hc0, hgl⟩ :=
    cxftu_glue_inst hW hGRH hP hβ FrP FrN B ht₀ rad o ho A₄ P hint hdeg k
  set δ' : ℝ := min (c0 / 8) (1 / 16) with hδ'
  have hδ'0 : 0 < δ' := lt_min (by positivity) (by norm_num)
  have hδ'16 : δ' ≤ 1 / 16 := min_le_right _ _
  have hδ'c : δ' ≤ c0 / 8 := min_le_left _ _
  -- the deep resets and the bad cells
  obtain ⟨κD, cD, CD, hκD, hcD, wD, hDw⟩ :=
    hD hW hF β hP hβ hcase S M FrN P hint hdeg hlc hnn δ' hδ'0 (by linarith)
  obtain ⟨κB, cB, CB, hκB, hcB, WB, hBW⟩ := hB hW hF β hP hβ P hint hdeg hlc hnn δ' hδ'0 hδ'16
  -- the polynomial and the exponents
  obtain ⟨x1, k0, k3, hx1, hk0, hk3, hPR, hPmono⟩ := cterm_PR_mono P hdeg hlc
  obtain ⟨ν, hν⟩ := pow_unbounded_of_one_lt (1 / ρ) hβ1
  obtain ⟨κ₁, hκ₁⟩ := pow_unbounded_of_one_lt (cTermNβ β : ℝ) hβ1
  set A3 := cTermA3 β s with hA3
  set κ := κ₁ * (A3 + 1) with hκ
  set T₀ : ℕ := s.factorial * (Cβc * (DP * DN)) with hT₀
  set cH := cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) with hcH
  have hcH0 : 0 < cH := cfOrbCH_pos _
  -- the exponent `ε` of `H = β^w ≤ X^ε`
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hA40 : (0 : ℝ) ≤ A₄ := Nat.cast_nonneg _
  set ε : ℝ := min (1 / (200 * ((A3 : ℝ) + 1))) (min (1 / (16 * ((κ : ℝ) + ET + 1)))
    (min (c0 / (8 * (12 + (κ : ℝ) + EM))) (min κC (min (κD / 2) (min (κB / 2)
      (min (δ' / (4 * ((ν : ℝ) + 1))) (1 / (8 * ((ν : ℝ) + 1) * ((A₄ : ℝ) + 1))))))))) with hεdef
  have hε0 : 0 < ε := by
    simp only [hεdef, lt_min_iff]
    refine ⟨by positivity, by positivity, by positivity, hκC, by positivity, by positivity,
      by positivity, by positivity⟩
  have hεs := (show ε ≤ _ from le_rfl)
  simp only [hεdef, le_min_iff] at hεs
  obtain ⟨hεA, hεT', hεM', hεC, hεD', hεB', hεν', hεA4'⟩ := hεs
  have hεT : ε * ((κ : ℝ) + ET) ≤ 1 / 16 := by
    rw [le_div_iff₀ (by positivity)] at hεT'
    calc ε * ((κ : ℝ) + ET) ≤ ε * ((κ : ℝ) + ET + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hε0.le
      _ = ε * (16 * ((κ : ℝ) + ET + 1)) / 16 := by ring
      _ ≤ 1 / 16 := by linarith
  have hεM : ε * (11 + (κ : ℝ) + EM) ≤ c0 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hεM'
    calc ε * (11 + (κ : ℝ) + EM) ≤ ε * (12 + (κ : ℝ) + EM) :=
          mul_le_mul_of_nonneg_left (by linarith) hε0.le
      _ = ε * (8 * (12 + (κ : ℝ) + EM)) / 8 := by ring
      _ ≤ c0 / 8 := by linarith
  have hεD : 2 * ε ≤ κD := by linarith
  have hεB : 2 * ε ≤ κB := by linarith
  have hεν : 2 * ε * ν ≤ δ' / 2 := by
    rw [le_div_iff₀ (by positivity)] at hεν'
    calc 2 * ε * ν ≤ 2 * ε * (ν + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε * (4 * ((ν : ℝ) + 1)) / 2 := by ring
      _ ≤ δ' / 2 := by linarith
  have hεA4 : 2 * ε * ν * ((A₄ : ℝ) + 1) ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hεA4'
    calc 2 * ε * ν * ((A₄ : ℝ) + 1) ≤ 2 * ε * (ν + 1) * ((A₄ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity)
      _ = ε * (8 * ((ν : ℝ) + 1) * ((A₄ : ℝ) + 1)) / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  have hε1 : ε ≤ 1 / 200 := by
    refine hεA.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have : (0 : ℝ) ≤ A3 := Nat.cast_nonneg _
    linarith
  -- the saving `η₁`
  set cm : ℝ := min (min (min c₀P c₀N) (min cC cD)) (min (min cB c₁P) 1) with hcm
  have hcm0 : 0 < cm := by
    simp only [hcm, lt_min_iff]; exact ⟨⟨⟨hc₀P, hc₀N⟩, hcC, hcD⟩, ⟨hcB, hc₁P⟩, one_pos⟩
  have hcms := (show cm ≤ cm from le_rfl)
  conv_rhs at hcms => rw [hcm]
  simp only [le_min_iff] at hcms
  obtain ⟨⟨⟨hcmP, hcmN⟩, hcmC, hcmD⟩, ⟨hcmB, hcm1P⟩, hcm1⟩ := hcms
  set η₁ : ℝ := min (cm * ε / 2) (min (min cD cB / 2) (c0 / 4)) with hη₁
  have hη₁0 : 0 < η₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη₁a : η₁ ≤ cm * ε / 2 := min_le_left _ _
  have hη₁D : η₁ ≤ cD / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [min_le_left cD cB]))
  have hη₁B : η₁ ≤ cB / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [min_le_right cD cB]))
  have hη₁c : η₁ ≤ c0 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hη₁ε : ∀ c, cm ≤ c → η₁ ≤ c * ε / 2 := fun c hc =>
    hη₁a.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hε0.le)
      (by norm_num))
  have hη₁e : η₁ ≤ ε / 2 := by have := hη₁ε 1 hcm1; linarith
  have hη₁1 : η₁ ≤ 1 := by linarith
  -- the width `w`
  set wmin := max (max (max wT w₂) (max (60 * (g0 β + Nn + 1)) (max w₀P w₀N)))
    (max (max wC wD) (max (max WB wR) (max w₃ 1))) with hwmin
  obtain ⟨X₁, hX₁2, hX₁⟩ := cfOrb_w_choice hβ1 hε0 wmin
  -- the scale `Y₀` of the blocks
  obtain ⟨Y₁, hY₁1, hY₁⟩ := cxftu_eventually_rpow (c := 1 / 4) (by norm_num) (ρ ^ L)⁻¹
  obtain ⟨Y₂, hY₂1, hY₂⟩ := cxftu_eventually_rpow (c := δ' / 2) (by positivity)
    (2 * (⌊β⌋₊ / (1 - ρ)) / (k0 * ρ ^ L))
  set Y₀ := max (x1 + 1) (max Y₁ Y₂) with hY₀
  set X₂ := max (max X₁ 4) (max ((T₀ : ℝ) ^ 16) (Y₀ ^ 2)) with hX₂
  -- the constants
  set Cm₁ := max CmP 0 with hCm₁
  set Cm₂ := max CmN 0 with hCm₂
  set CC' := max CC 0 with hCC'
  set CD' := max CD 0 with hCD'
  set CB' := max CB 0 with hCB'
  set Cℓ : ℝ := 2 * dimP β * (2 * cnegSDualM β * (k3 * 2 ^ s) + 1) + 1 with hCℓ
  have hM0' : 0 ≤ cnegSDualM β := by
    have h := cnegT_upV_le hρ0.le 0 ⟨0, by omega⟩
    rw [pow_zero, one_mul] at h
    exact (abs_nonneg _).trans h
  have hCℓ0 : 0 ≤ Cℓ := by positivity
  set cS : ℝ := ((Fintype.card S : ℕ) : ℝ) with hcS
  set K' : ℝ := cS * (4 * (Cm₁ + Cm₂ + CC' + 2 * CD' + 2 * CB' + 2 * Cm₁) + 6 * cH +
    2 * Cℓ * Cm₁ * T₀ * Kc) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨η₁, K', X₂, A, hη₁0, hη₁1, hK'0, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro X hX u hu b cut r hr Q₀ hQ₀ Y hYX1 hYX2
  have hX4 : 4 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXX₁ : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  obtain ⟨hww, hwlo, hwhi, -⟩ := hX₁ X hXX₁
  set w := ⌊ε * Real.logb β X⌋₊ with hwdef
  set H := β ^ w with hHdef
  have hwm : wT ≤ w ∧ w₂ ≤ w ∧ 60 * (g0 β + Nn + 1) ≤ w ∧ w₀P ≤ w ∧ w₀N ≤ w ∧ wC ≤ w ∧
      wD ≤ w ∧ WB ≤ w ∧ wR ≤ w ∧ w₃ ≤ w ∧ 1 ≤ w := by
    rw [hwmin] at hww; omega
  obtain ⟨hwT', hw₂', hw60, hw0P, hw0N, hwC', hwD', hwB', hwR', hw₃', hw1⟩ := hwm
  have hH0 : 0 < H := by positivity
  have hH2 : 2 ≤ H := hw₃.le.trans (pow_le_pow_right₀ hβ1.le hw₃')
  have hH1 : 1 ≤ H := by linarith
  have hwN : cTermL β s w + w / 5 + g0 β + Nn ≤ cTermA3 β s * w + 3 * w / 4 := by
    unfold cTermL; omega
  have hwh : ((1 : ℕ) : ℝ) / ((1 : ℝ) * β ^ w) < cmin - 2 * v₀ := by
    have hpw : β ^ w₂ ≤ β ^ w := pow_le_pow_right₀ hβ1.le hw₂'
    have hcp : (0 : ℝ) < (1 : ℝ) * β ^ w := by positivity
    rw [div_lt_iff₀ hcp]
    rw [div_lt_iff₀ (by positivity)] at hw₂
    calc ((1 : ℕ) : ℝ) < β ^ w₂ * ((1 : ℝ) * (cmin - 2 * v₀)) := hw₂
      _ ≤ β ^ w * ((1 : ℝ) * (cmin - 2 * v₀)) :=
          mul_le_mul_of_nonneg_right hpw (by positivity)
      _ = (cmin - 2 * v₀) * ((1 : ℝ) * β ^ w) := by ring
  have hmark := fun (v : ℕ) (D : ℕ) (hD : 0 < D) => (hwT s w hwT' D hD v).1
  -- the marker-failure conditions
  have hA3pos : (0 : ℝ) < 100 * ((A3 : ℝ) + 1) := by positivity
  have hmfX : β ^ w ≤ X ^ ((1 : ℝ) / (100 * ((cTermA3 β P.natDegree : ℕ) + 1))) := by
    refine hwhi.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    refine hεA.trans (one_div_le_one_div_of_le hA3pos ?_)
    have : (0 : ℝ) ≤ A3 := Nat.cast_nonneg _
    linarith
  have hmfY : ∀ Y' : ℝ, Real.sqrt X ≤ Y' →
      β ^ w ≤ Y' ^ ((1 : ℝ) / (100 * ((cTermA3 β P.natDegree : ℕ) + 1))) := by
    intro Y' hY'
    have hsq0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
    refine hwhi.trans ?_
    calc X ^ ε ≤ X ^ ((1 : ℝ) / (200 * ((A3 : ℝ) + 1))) :=
          Real.rpow_le_rpow_of_exponent_le hX1 hεA
      _ = (Real.sqrt X) ^ ((1 : ℝ) / (100 * ((A3 : ℝ) + 1))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]; congr 1; field_simp; ring
      _ ≤ Y' ^ ((1 : ℝ) / (100 * ((A3 : ℝ) + 1))) :=
          Real.rpow_le_rpow hsq0 hY' (by positivity)
  obtain ⟨hmfP1, -, hmfP3⟩ := hmfP w hw0P
  obtain ⟨hmfN1, -, -⟩ := hmfN w hw0N
  -- the period of the common torus
  set T : ℕ := s.factorial * (Cβc * (DP * DN) * cTermNβ β ^ (cTermR β s w)) with hTdef
  have hTle : (T : ℝ) ≤ T₀ * H ^ κ := by
    have h1 : ((cTermNβ β : ℕ) : ℝ) ^ (cTermR β s w) ≤ H ^ κ := by
      calc ((cTermNβ β : ℕ) : ℝ) ^ (cTermR β s w) ≤ (β ^ κ₁) ^ (cTermR β s w) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hκ₁.le _
        _ = H ^ κ := by
            rw [hHdef, hκ, ← pow_mul, ← pow_mul]; congr 1; simp only [cTermR]; ring
    rw [hTdef, hT₀]
    push_cast
    have : (0 : ℝ) ≤ (s.factorial : ℝ) * ((Cβc : ℝ) * ((DP : ℝ) * DN)) := by positivity
    calc (s.factorial : ℝ) * ((Cβc : ℝ) * ((DP : ℝ) * DN) *
          ((cTermNβ β : ℕ) : ℝ) ^ (cTermR β s w)) =
        ((s.factorial : ℝ) * ((Cβc : ℝ) * ((DP : ℝ) * DN))) *
          ((cTermNβ β : ℕ) : ℝ) ^ (cTermR β s w) := by ring
      _ ≤ ((s.factorial : ℝ) * ((Cβc : ℝ) * ((DP : ℝ) * DN))) * H ^ κ :=
          mul_le_mul_of_nonneg_left h1 this
  have hT₀X : (T₀ : ℝ) ≤ X ^ (1 / 16 : ℝ) := by
    have h1 : (T₀ : ℝ) ^ 16 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
    calc (T₀ : ℝ) = ((T₀ : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ X ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h1)
          (by norm_num)
  have hTH : (T : ℝ) * H ^ ET ≤ (2 * X) ^ (1 / 8 : ℝ) := by
    have h1 : H ^ (κ + ET) ≤ X ^ (1 / 16 : ℝ) := by
      refine (cfOrb_pow_le_rpow hX0.le hH0.le hwhi _).trans
        (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
      push_cast; linarith
    calc (T : ℝ) * H ^ ET ≤ T₀ * H ^ κ * H ^ ET :=
          mul_le_mul_of_nonneg_right hTle (by positivity)
      _ = T₀ * H ^ (κ + ET) := by rw [pow_add]; ring
      _ ≤ X ^ (1 / 16 : ℝ) * X ^ (1 / 16 : ℝ) :=
          mul_le_mul hT₀X h1 (by positivity) (by positivity)
      _ = X ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ (2 * X) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hX0.le (by linarith) (by norm_num)
  -- the common terminal cut
  set vR : ℕ → ℝ := fun n => ((intEval P n + b : ℤ) : ℝ) with hvR
  set W₁ := (range (⌈2 * X⌉₊ + 1)).sup (fun n =>
    max (cfcmpTop β (S → S) (vR n / 1) (cTermL β s w)) (topPlace β (vR n / 1))) with hW₁
  have hW₁le : ∀ n, n ≤ ⌈2 * X⌉₊ → cfcmpTop β (S → S) (vR n / 1) (cTermL β s w) ≤ W₁ ∧
      topPlace β (vR n / 1) ≤ W₁ := by
    intro n hn
    have h := Finset.le_sup (f := fun n => max (cfcmpTop β (S → S) (vR n / 1) (cTermL β s w))
      (topPlace β (vR n / 1))) (mem_range.2 (Nat.lt_succ_of_le hn))
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hcutX : ∀ n ∈ cut.indices ⌊X⌋₊, 1 ≤ n ∧ n ≤ ⌊2 * X⌋₊ ∧ n ≤ ⌈2 * X⌉₊ := by
    intro n hn
    have h := mem_Icc.1 (cfOrb_indices_subset cut hX0.le hn)
    exact ⟨h.1, h.2, h.2.trans (Nat.floor_le_ceil _)⟩
  have hW₁' : ∀ n ∈ cut.indices ⌊X⌋₊, cfcmpTop β (S → S)
      ((((intEval P n).toNat + b : ℕ) : ℝ) / 1) (cTermL β s w) ≤ W₁ := by
    intro n hn
    obtain ⟨hn1, -, hn2⟩ := hcutX n hn
    rw [← cfOrb_cast_eval hnn hn1 b]
    exact (hW₁le n hn2).1
  -- the residue modulo `D₋`
  obtain ⟨cls, hclsP⟩ := cxftu_cls hint hnn hDN0 b r
  have hcls : ∀ n ∈ cut.indices ⌊X⌋₊,
      (DN : ℤ) ∣ (((intEval P n).toNat + b : ℕ) : ℤ) - cls := fun n hn =>
    hclsP n (hcutX n hn).1 (hr n hn)
  -- the failures at scale `X`
  set F1 := (Icc 1 ⌊2 * X⌋₊).filter fun n =>
    ¬ cTermLowSuccess β B (cTermRho FrP) 1 DP s w ((intEval P n + b : ℤ) : ℝ) with hF1
  set F2 := (Icc 1 ⌊2 * X⌋₊).filter fun n =>
    ¬ cTermLowSuccess β B (cTermRho FrN) 1 DN s w ((intEval P n + b : ℤ) : ℝ) with hF2
  set F3 := (Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ ∃ j ∈ Icc (A₄ * w) ((A₄ + 1) * w),
    cxftbNegLFAt β ((intEval P n).toNat + b) j L = toLetters β (cTermRho FrN) with hF3
  have hHC : β ^ w ≤ X ^ κC := hwhi.trans (Real.rpow_le_rpow_of_exponent_le hX1 hεC)
  have hF1c := hmfP1 X hX1 hmfX b
  have hF2c := hmfN1 X hX1 hmfX b
  have hF3c := hCw w hwC' X hX1 hHC b
  have hXHpos : ∀ c : ℝ, 0 ≤ X * H ^ (-c) := fun c => by positivity
  have hF0c : (((F1 ∪ F2 ∪ F3).card : ℕ) : ℝ) ≤
      Cm₁ * X * H ^ (-c₀P) + Cm₂ * X * H ^ (-c₀N) + CC' * X * H ^ (-cC) := by
    have h1 : ((F1 ∪ F2 ∪ F3).card : ℝ) ≤ F1.card + F2.card + F3.card := by
      have := (card_union_le (F1 ∪ F2) F3).trans
        (Nat.add_le_add_right (card_union_le F1 F2) _)
      exact_mod_cast this
    have e1 : CmP * X * H ^ (-c₀P) ≤ Cm₁ * X * H ^ (-c₀P) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hXHpos _)
    have e2 : CmN * X * H ^ (-c₀N) ≤ Cm₂ * X * H ^ (-c₀N) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hXHpos _)
    have e3 : CC * X * H ^ (-cC) ≤ CC' * X * H ^ (-cC) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hXHpos _)
    linarith
  have hF0 : ∀ n ∈ cut.indices ⌊X⌋₊, n ∉ F1 ∪ F2 ∪ F3 →
      cTermLowSuccess β B (cTermRho FrP) 1 DP s w (((intEval P n).toNat + b : ℕ) : ℝ) ∧
      cTermLowSuccess β B (cTermRho FrN) 1 DN s w (((intEval P n).toNat + b : ℕ) : ℝ) ∧
      ∃ j ∈ Icc (A₄ * w) ((A₄ + 1) * w),
        cxftbNegLFAt β ((intEval P n).toNat + b) j L = toLetters β (cTermRho FrN) := by
    intro n hn hnF
    obtain ⟨hn1, hn2, -⟩ := hcutX n hn
    have hI : n ∈ Icc 1 ⌊2 * X⌋₊ := mem_Icc.2 ⟨hn1, hn2⟩
    rw [← cfOrb_cast_eval hnn hn1 b]
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; exact hnF (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hI, h⟩)))
    · by_contra h; exact hnF (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hI, h⟩)))
    · by_contra h
      refine hnF (mem_union_right _ ?_)
      rw [hF3]
      convert (mem_filter (p := fun n => ¬ ∃ j ∈ Icc (A₄ * w) ((A₄ + 1) * w),
        cxftbNegLFAt β ((intEval P n).toNat + b) j L = toLetters β (cTermRho FrN))).2 ⟨hI, h⟩
  -- the block `[⌈Y⌉, ⌈2Y⌉)`
  have hY₀0 : 0 ≤ Y₀ := by have := le_max_left (x1 + 1) (max Y₁ Y₂); linarith
  have hY₀sq : Y₀ ≤ Real.sqrt X := by
    have h : Y₀ ^ 2 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    calc Y₀ = Real.sqrt (Y₀ ^ 2) := (Real.sqrt_sq hY₀0).symm
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt h
  have hYY₀ : Y₀ ≤ Y := hY₀sq.trans hYX1
  have hx1Y : x1 ≤ Y := by have := le_max_left (x1 + 1) (max Y₁ Y₂); linarith
  have hY : 1 < Y := by have := le_max_left (x1 + 1) (max Y₁ Y₂); linarith
  have hY1 : 1 ≤ Y := hY.le
  have hY0 : 0 < Y := by linarith
  have hXY2 : X ≤ Y ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg X) hYX1 2
    rwa [Real.sq_sqrt hX0.le] at this
  have hρY := cxftu_rho_pow hρ0 hβ1 hν hwhi hX1 hXY2 hY1 hε0.le
  have hρw : Y ^ (-δ') ≤ ρ ^ w :=
    (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)).trans hρY
  have hρL : Y ^ (-(1 / 4 : ℝ)) < ρ ^ L := by
    have h := hY₁ Y ((le_max_left _ _).trans ((le_max_right _ _).trans hYY₀))
    rw [Real.rpow_neg hY0.le]
    exact (inv_lt_comm₀ (pow_pos hρ0 L) (Real.rpow_pos_of_pos hY0 _)).1 h
  have hA : Y ^ (-(1 / 2 : ℝ)) < ρ ^ ((A₄ + 1) * w + L) := by
    have e : ρ ^ ((A₄ + 1) * w + L) = (ρ ^ w) ^ (A₄ + 1) * ρ ^ L := by
      rw [pow_add, ← pow_mul, mul_comm w]
    have hpw : Y ^ (-(1 / 4 : ℝ)) ≤ (ρ ^ w) ^ (A₄ + 1) := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) hρY (A₄ + 1)
      have h2 : (Y ^ (-(2 * ε * ν))) ^ (A₄ + 1) = Y ^ (-(2 * ε * ν * ((A₄ : ℝ) + 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; push_cast; ring_nf
      rw [h2] at h1
      exact (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)).trans h1
    have e2 : Y ^ (-(1 / 2 : ℝ)) = Y ^ (-(1 / 4 : ℝ)) * Y ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hY0]; norm_num
    rw [e, e2]
    calc Y ^ (-(1 / 4 : ℝ)) * Y ^ (-(1 / 4 : ℝ)) ≤ (ρ ^ w) ^ (A₄ + 1) * Y ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpw (Real.rpow_nonneg hY0.le _)
      _ < (ρ ^ w) ^ (A₄ + 1) * ρ ^ L := mul_lt_mul_of_pos_left hρL (by positivity)
  have hE : 2 * (⌊β⌋₊ / (1 - ρ)) < k0 * ρ ^ (w + L) * Y ^ δ' := by
    have h := hY₂ Y ((le_max_right _ _).trans ((le_max_right _ _).trans hYY₀))
    rw [div_lt_iff₀ (by positivity)] at h
    have h1 : Y ^ (δ' / 2) ≤ ρ ^ w * Y ^ δ' := by
      have h2 := mul_le_mul_of_nonneg_right hρY (Real.rpow_nonneg hY0.le δ')
      rw [← Real.rpow_add hY0] at h2
      exact (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)).trans h2
    calc 2 * (⌊β⌋₊ / (1 - ρ)) < Y ^ (δ' / 2) * (k0 * ρ ^ L) := h
      _ ≤ (ρ ^ w * Y ^ δ') * (k0 * ρ ^ L) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k0 * ρ ^ (w + L) * Y ^ δ' := by rw [pow_add]; ring
  have hHY : ∀ κ' : ℝ, 2 * ε ≤ κ' → β ^ w ≤ Y ^ κ' := by
    intro κ' hκ'
    refine hwhi.trans ?_
    calc X ^ ε ≤ (Y ^ 2) ^ ε := Real.rpow_le_rpow hX0.le hXY2 hε0.le
      _ = Y ^ (2 * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; push_cast; rfl
      _ ≤ Y ^ κ' := Real.rpow_le_rpow_of_exponent_le hY1 hκ'
  obtain ⟨Rg, hRg, hRgH, read, bad, hread, hBcount⟩ := hBW w hwB'
  have hDc : ∀ K : ℕ, Y ^ δ' ≤ ρ ^ K * Y ^ s → ρ ^ K * Y ^ s ≤ Y ^ (2 * δ') →
      ((((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter fun n => ¬ ∃ m ∈ Icc K (K + w),
        cxftbNegLFAt β ((intEval P n).toNat + b) m L = toLetters β (cTermRho FrN)).card : ℕ) :
          ℝ) ≤ CD' * Y * (H ^ (-cD) + Y ^ (-cD)) := fun K hlo hhi =>
    (hDw w hwD' Y hY1 (hHY κD hεD) K hlo hhi b).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hBc : ∀ J : ℕ, 1 ≤ J → Y ^ δ' ≤ ρ ^ ((J - 1) * w) * Y ^ s →
      ρ ^ ((J - 1) * w) * Y ^ s ≤ Y ^ (4 * δ') →
      ((((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter fun n => csmp4GridIdx Rg hRg (cnegPt β ((J - 1) * w)
        ((((intEval P n).toNat + b : ℕ)) : ℝ)) ∈ bad).card : ℕ) : ℝ) ≤
          CB' * Y * (H ^ (-cB) + Y ^ (-cB)) := fun J hJ hlo hhi =>
    (hBcount Y hY1 (hHY κB hεB) J hJ hlo hhi b).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hWc : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ w :=
    hwR.trans_le (pow_le_pow_right₀ hβ1.le hwR')
  have hcY : ⌈2 * Y⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono (by linarith)
  obtain ⟨mP, aP, EP, hmP, haP, haP0, haPm, hEP, hUP⟩ := hmfP3 Y hY1 (hmfY Y hYX1) b W₁
    (fun n hn => (hW₁le n ((mem_Ico.1 hn).2.le.trans hcY)).2)
  have hEP' : (EP.card : ℝ) ≤ Cm₁ * (Y * H ^ (-c₁P) + H) :=
    hEP.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hmP' : (mP : ℝ) ≤ Cm₁ * H :=
    hmP.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0.le)
  have hNX : ((⌊X⌋₊ : ℕ) : ℝ) ≤ 2 * X := (Nat.floor_le hX0.le).trans (by linarith)
  set L₀ := (1 + Real.log (2 * (2 * X))) ^ A with hL₀
  set Emain := (T : ℝ) * (H ^ EM * (Kc * (2 * X) ^ (1 - c0) * L₀)) with hEmain
  have hlog0 : 0 ≤ Real.log (2 * (2 * X)) := Real.log_nonneg (by linarith)
  have hL₀1 : 1 ≤ L₀ := one_le_pow₀ (by linarith)
  have hEm : 0 ≤ Emain := by positivity
  have hbb := cxftu_block_bound hW hP hd hM0 FrP FrN rad o ho B t₀ P hnn hdeg hv₀ hcmin hw1
    hNn hwN hwh hmark A₄ cls W₁ b hY hδ'0 hδ'16 hx1Y hk0 hk3 hPmono hPR hint hρw hA hE
    (ctor_code_statement hP) hRg hRgH read bad hread hWc cut u Q₀ hcls hW₁' (F1 ∪ F2 ∪ F3)
    hF0c hF0 hDc hBc mP aP EP hEP' haP haP0 haPm hUP hEm
    (fun D Fb hFb lb hb m a E Fail h1 h2 h3 h4 h5 hU hgood =>
      hgl w hw1 hH2 (2 * X) (by linarith) hTH b cls W₁ D Fb hFb lb hb m a E Fail h1
        (by
          have h6 : (hb : ℝ) ≤ ⌈2 * Y⌉₊ := by exact_mod_cast h2
          have h7 : (⌈2 * Y⌉₊ : ℝ) < 2 * Y + 1 := Nat.ceil_lt_add_one (by linarith)
          linarith) h3 h4 h5 hU ⌊X⌋₊ hNX u hu cut Q₀ hQ₀ hgood)
  -- the numerical bound
  have hIco : ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) ≤ 3 * X := by
    rw [Nat.card_Ico]
    have h1 : ((⌈2 * Y⌉₊ - ⌈Y⌉₊ : ℕ) : ℝ) ≤ (⌈2 * Y⌉₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have h2 : (⌈2 * Y⌉₊ : ℝ) < 2 * Y + 1 := Nat.ceil_lt_add_one (by linarith only [hY0])
    linarith only [h1, h2, hYX2, hX1]
  exact hbb.trans (cxftu_block_numeric (Cs := cS) (Cℓ := Cℓ) (Cn := Cn) (κ := κ) (EM := EM)
    hX1 hH0 hH1 hwlo hwhi hY0 hYX1 hYX2 hcm0 hη₁ε hη₁D hη₁B hη₁c
    (by linarith only [hε1, hη₁e, hε0]) hcmP hcmN hcmC hcmD hcmB hcm1P hcm1
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) hcH0.le hCℓ0 (Nat.cast_nonneg _) hKc.le hL₀1 (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hmP' hTle hIco (Nat.cast_nonneg _) hCn hδ'0.le hδ'c hεM hc0
    (Nat.cast_nonneg _))

end GelfondSarnak.PisotNumeration
