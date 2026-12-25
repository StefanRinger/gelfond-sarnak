import GelfondSarnak.PisotNumeration.CFPrUEval
import GelfondSarnak.PisotNumeration.CTermTableModes
import GelfondSarnak.PisotNumeration.CTermMarkerFailure
import GelfondSarnak.PisotNumeration.CFOrbConst
import GelfondSarnak.PisotNumeration.CFPrmLevel
import GelfondSarnak.PisotNumeration.CFCmSFinal

/-!
# The class-mode evaluation `CFPrTModeEval`

Paper, Theorem `c:finite-state-primes`, proof (clause 4 of `CFPrmTerminalHyp`): "For fixed `R`
and `J ⊂ [X, 2X)`, use centred comparison and the table on the `O(H)` successful high intervals
`J'`. … Lemma `a:grh-progression` evaluates a class mode by `|J'| 1_{(u,T_R)=1}/φ(T_R) + o_R(X)`."

`cfprtModeEval_holds` proves `CFPrTModeEval` from Lemmas `c:marker-failure` (1), (3)
(`cTermMarkerFailure_holds`), `c:ray-tori` (`cterm_common_torus`, `cterm_ray_tori_hyper` with the
size bound `cfprU_hbound`), `c:table-modes` (`cTermTableModes_holds`, at the scale of each
dyadic block), `a:grh-progression` (`GRH.progressionEstimate_of_GRH`), the marker box of
Section `c:terminal` (`CFPrTBoxSpec`) and `cfOrbT_table_eq` (Lemma `c:finite-tail`), via
`cfprU_eval_w`; the modulus `T = s!M` is reduced to `s!M'` by `cfprU_main_conv`.

## The terminal part of Theorem `c:finite-state-primes`, case 1

Paper, Theorem `c:finite-state-primes` (case 1): the terminal hypothesis `CFPrmTerminalHyp`
from its two parts, `cfprtReachPHW_holds` (`CFPrUReach`, the tables occur on prescribed high
words) and `cfprtModeEval_holds` (this file, the class-mode evaluation by Lemmas
`c:marker-failure`, `c:ray-tori`, `c:table-modes` and `a:grh-progression`), and then case 1 of
the theorem with the comparison theorem `c:finite-state-comparison` (`cfcmp_comparison`) for Pisot
nonintegral bases. The only inputs are `WeakFiniteness` and `GRHDirichlet`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:ray-tori, eq. `c:common-torus` at the shift `j = 0`, for any `s = deg P`. -/
theorem cfprU_common_torus_s (c : ℝ) (D R M' : ℕ) (hM' : 0 < M')
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (hrep : ∀ k, physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    (P : Polynomial ℚ) (hP : IntegerValued P) {s : ℕ} (hs : P.natDegree = s) :
    ∃ A : Fin s → ℤ,
      (∀ n : ℕ, ((s.factorial : ℕ) : ℚ) * (P.eval (n : ℚ) - P.eval 0) =
          ∑ l : Fin s, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) ∧
      ∀ (bj : ℤ) (u n : ℕ), n ≡ u [MOD s.factorial * M'] →
        ∃ z : Fin (dimP β) → ℤ, ∀ k,
          cTermPt β c D R ((intEval P n + bj : ℤ) : ℝ) k =
            cTermTorusPt a U M' (intEval P u + bj) (intEval P 0 + bj) A
              (cTermParam β s (s.factorial * M') n) k + z k := by
  subst hs
  obtain ⟨A, hA, hct⟩ := cterm_common_torus c D R M' hM' a U hrep P hP 0
  refine ⟨A, fun n => by simpa using hA n, fun bj u n h => ?_⟩
  obtain ⟨z, hz⟩ := hct bj u n h
  exact ⟨z, fun k => by simpa using hz k⟩

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- `X^a = (√X)^{2a} ≤ Y^{2a}` for `√X ≤ Y` (the scales `Y ≥ √X` of the dyadic blocks). -/
theorem cfprU_rpow_sqrt {X Y a : ℝ} (hX : 0 ≤ X) (hY : Real.sqrt X ≤ Y) (ha : 0 ≤ a) :
    X ^ a ≤ Y ^ (2 * a) := by
  calc X ^ a = (Real.sqrt X) ^ (2 * a) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX]; ring_nf
    _ ≤ Y ^ (2 * a) := Real.rpow_le_rpow (Real.sqrt_nonneg _) hY (by linarith)

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: c:finite-state-primes (proof), clause 4 of `CFPrmTerminalHyp`: the `Λ`-weighted
orbit expectations along `P(n) + b` are the class modes of the tables of the successful high
intervals, up to `K(X log(2X) H^{−c₂} + X^{1−η})` (Lemmas `c:marker-failure` (1), (3),
`c:ray-tori`, `c:table-modes`, `a:grh-progression`). -/
theorem cfprtModeEval_holds : CFPrTModeEval := by
  intro hW hGRH β _ hP hβZ c hc S _ _ M o hM0 St v₀ cmin hSt hspec Φ hΦ P hint hs hs1 hnn
    D₁ Cβc _hD₁ _hD₁i hCβc
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hc' : 0 < St.c := hSt ▸ hc
  obtain ⟨hBε, hv₀, ht₀, -, hcmin, h2v, hterm⟩ := hspec
  obtain ⟨wbox, hwbox⟩ := hterm St.h₀
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / v₀) hβ1
  have hgap : 0 < cmin - 2 * v₀ := by linarith
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt ((St.h₀ : ℝ) / (St.c * (cmin - 2 * v₀))) hβ1
  have hD0 : 0 < St.D0 := St.Fr.D0_pos _
  have hdeg : 1 ≤ P.natDegree := hs ▸ hs1
  have hlc : 0 < P.leadingCoeff := cfOrb_leading_pos hdeg hnn
  obtain ⟨c₀, c₁, Cmf, hc₀, hc₁, wmf, hmf⟩ := cTermMarkerFailure_holds hW β hP hβZ St.c
    ⟨c, hSt.symm⟩ hc' P hint hdeg hlc S M St.Fr St.B hBε St.D0 hD0
  rw [hs] at hmf
  obtain ⟨Csz, hbound⟩ := cfprU_hbound hP (c : ℝ) ⟨c, rfl⟩ hc hCβc
  obtain ⟨Cpw, hCpw⟩ := cterm_ray_tori_hyper hP (c : ℝ) hc Cβc Csz hbound S M St hSt P hint hs
  obtain ⟨κ₁, hκ₁⟩ := pow_unbounded_of_one_lt (cTermNβ β : ℝ) hβ1
  set A3 := cTermA3 β St.s with hA3
  set Cn : ℕ := ⌈Cpw⌉₊ + κ₁ * (A3 + 1) + 1 with hCn
  obtain ⟨C', η₀, εT, KT, -, hη₀, hεT, hTM1, -⟩ :=
    cTermTableModes_holds β hP hβZ St.s hs1 Cn (by omega)
  obtain ⟨CG, hCG, hGest⟩ := GRH.progressionEstimate_of_GRH hGRH
  set C'' : ℕ := (St.s * (dimP β - 1) + 1) * C' with hC''
  set Cm := max Cmf 1 with hCm
  have hCm0 : 0 ≤ Cm := by have : 1 ≤ Cm := le_max_right _ _; linarith
  set KT' := max KT 0 with hKT'
  have hKT'0 : 0 ≤ KT' := le_max_right _ _
  set ρ := GRH.progressionExponent with hρ
  have hρ0 : ρ = 1 / 20000 := rfl
  set δ := min (η₀ / 2) ρ with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by rw [hρ0]; norm_num)
  have hδρ : δ ≤ ρ := min_le_right _ _
  have hδη : δ ≤ η₀ / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := hδρ.trans (by rw [hρ0]; norm_num)
  set ε₁ := min (min (1 / (200 * ((A3 : ℝ) + 1))) (εT / 2)) (δ / (8 * ((C'' : ℝ) + Cn + 2)))
    with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have hεA : ε₁ ≤ 1 / (200 * ((A3 : ℝ) + 1)) := (min_le_left _ _).trans (min_le_left _ _)
  have hεT' : ε₁ ≤ εT / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε₁ * ((C'' : ℝ) + Cn + 2) ≤ δ / 8 := by
    have h : ε₁ ≤ δ / (8 * ((C'' : ℝ) + Cn + 2)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hε2 : ε₁ ≤ 1 / 2 := by
    refine hεA.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ A3 := Nat.cast_nonneg _
    nlinarith
  set c₂ := min (min c₀ c₁) 1 with hc₂
  have hc₂0 : 0 < c₂ := lt_min (lt_min hc₀ hc₁) one_pos
  obtain ⟨CA, hCA, hlogb⟩ := cterm_log_pow_bound 2 (b := δ / 8) (by positivity) (by linarith)
  set CA' := 2 * CA with hCA'
  set Kerr := 5 * CA' + 8 * Cm + 8 * Cm * KT' + 2 * CA' * (2 * Cm + 2 * Cm * KT' + Cm * CG)
    with hKerr
  set Kcnt := 5 + 4 * Cm + 2 * Cm * CA' with hKcnt
  have hKerr0 : 0 ≤ Kerr := by
    have := mul_nonneg hCm0 hKT'0; have := mul_nonneg hCm0 hCG.le
    have : 0 ≤ 2 * Cm + 2 * Cm * KT' + Cm * CG := by linarith
    have : 0 ≤ 2 * CA' * (2 * Cm + 2 * Cm * KT' + Cm * CG) := by positivity
    have : 0 ≤ CA' := by positivity
    linarith
  have hKcnt0 : 0 ≤ Kcnt := by
    have : 0 ≤ Cm * CA' := mul_nonneg hCm0 (by positivity)
    linarith
  obtain ⟨wH, hwH⟩ := pow_unbounded_of_one_lt (2 : ℝ) hβ1
  obtain ⟨wT, hwT⟩ := pow_unbounded_of_one_lt ((St.s.factorial * (Cβc * St.D0) : ℕ) : ℝ) hβ1
  refine ⟨ε₁, δ / 4, Kerr + Kcnt, c₂, wbox + wmf + w₂ + 60 * (g0 β + N + 1) + 1 + wH + wT,
    hε₁0, by positivity, hc₂0, fun w hw a U hrep j Mod hMod X hX hHX b m₁ m₂ hm₁ hm₂ => ?_⟩
  rw [← hSt]
  have hrep0 := hrep
  rw [← hSt] at hrep
  set H := β ^ w with hHdef
  have hH0 : 0 < H := by positivity
  have hH2 : 2 ≤ H := hwH.le.trans (pow_le_pow_right₀ hβ1.le (by omega))
  have hH1 : 1 ≤ H := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hX4 : 4 ≤ X := by
    by_contra hlt
    push Not at hlt
    have h1 : X ^ ε₁ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hε2
    have h2 : X ^ (1 / 2 : ℝ) < 2 := by
      rw [← Real.sqrt_eq_rpow, show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt hX0.le hlt
    linarith
  have hsq2 : 2 ≤ Real.sqrt X := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX4
  -- the marker data at the size `w`
  have hw1 : 1 ≤ w := by omega
  have hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4 := by
    have := cTermA3_pos β St.s
    unfold cTermL
    have hA : w ≤ cTermA3 β St.s * w := Nat.le_mul_of_pos_left w this
    omega
  have hwh : (St.h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀ := by
    have hpw : β ^ w₂ ≤ β ^ w := pow_le_pow_right₀ hβ1.le (by omega)
    have hcp : (0 : ℝ) < St.c * β ^ w := mul_pos hc' (pow_pos hβ0 _)
    rw [div_lt_iff₀ hcp]
    rw [div_lt_iff₀ (mul_pos hc' hgap)] at hw₂
    calc (St.h₀ : ℝ) < β ^ w₂ * (St.c * (cmin - 2 * v₀)) := hw₂
      _ ≤ β ^ w * (St.c * (cmin - 2 * v₀)) :=
          mul_le_mul_of_nonneg_right hpw (mul_pos hc' hgap).le
      _ = (cmin - 2 * v₀) * (St.c * β ^ w) := by ring
  have hmark := fun v : ℕ => (hwbox St.s w (by omega) St.D0 hD0 v).1
  rw [← hSt] at hmark
  -- the representation `x₁ = (a + Uα)/M'`
  set R := cTermR β St.s w with hR
  have hRw : R = (A3 + 1) * w := rfl
  set M' := Cβc * St.D0 * cTermNβ β ^ R with hM'def
  have hNβ0 : 0 < cTermNβ β := calgNβ_pos (β := β) hβ0.ne'
  have hM' : 0 < M' := Nat.mul_pos (Nat.mul_pos hCβc hD0) (pow_pos hNβ0 R)
  set x₁ := physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ R))) with hx₁
  have hrep' : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M' :=
    fun k => hrep k
  have hxpt : ∀ (v : ℝ) k, cTermPt β St.c St.D0 R v k = v * x₁ k :=
    fun v k => cterm_pt_eq_mul St.c St.D0 R v k
  obtain ⟨A, hAid, hct0⟩ := cfprU_common_torus_s St.c St.D0 R M' hM' a U hrep' P hint hs
  obtain ⟨l₀, hl₀⟩ := cfprt_exists_coeff_ne hdeg A hAid
  have hct : ∀ u n : ℕ, n ≡ u [MOD St.s.factorial * M'] → ∃ z : Fin (dimP β) → ℤ, ∀ k,
      ((intEval P n + b : ℤ) : ℝ) * x₁ k =
        cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A
          (cTermParam β St.s (St.s.factorial * M') n) k + z k := by
    intro u n h
    obtain ⟨z, hz⟩ := hct0 (b : ℤ) u n h
    exact ⟨z, fun k => by rw [← hxpt]; exact hz k⟩
  -- the moduli
  set T := St.s.factorial * M' with hT
  have hT0 : 0 < T := Nat.mul_pos (Nat.factorial_pos _) hM'
  have hTH : (T : ℝ) ≤ H ^ Cn := by
    have h1 : ((cTermNβ β : ℕ) : ℝ) ^ R ≤ H ^ (κ₁ * (A3 + 1)) := by
      calc ((cTermNβ β : ℕ) : ℝ) ^ R ≤ (β ^ κ₁) ^ R :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hκ₁.le _
        _ = H ^ (κ₁ * (A3 + 1)) := by
            rw [hHdef, ← pow_mul, ← pow_mul, hRw]; congr 1; ring
    have h2 : ((St.s.factorial * (Cβc * St.D0) : ℕ) : ℝ) ≤ H :=
      hwT.le.trans (pow_le_pow_right₀ hβ1.le (by omega))
    have e : (T : ℝ) = ((St.s.factorial * (Cβc * St.D0) : ℕ) : ℝ) *
        ((cTermNβ β : ℕ) : ℝ) ^ R := by
      rw [hT, hM'def]; push_cast; ring
    rw [e]
    calc ((St.s.factorial * (Cβc * St.D0) : ℕ) : ℝ) * ((cTermNβ β : ℕ) : ℝ) ^ R ≤
        H * H ^ (κ₁ * (A3 + 1)) := mul_le_mul h2 h1 (by positivity) hH0.le
      _ = H ^ (κ₁ * (A3 + 1) + 1) := by rw [pow_succ]; ring
      _ ≤ H ^ Cn := pow_le_pow_right₀ hH1 (by omega)
  have hC''0 : (0 : ℝ) ≤ C'' := Nat.cast_nonneg _
  have hCn0 : (0 : ℝ) ≤ Cn := Nat.cast_nonneg _
  have hHpow : ∀ n : ℕ, (n : ℝ) ≤ (C'' : ℝ) + Cn + 2 → H ^ n ≤ X ^ (δ / 8) := by
    intro n hn
    refine (cfOrb_pow_le_rpow hX0.le hH0.le hHX n).trans
      (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    calc ε₁ * n ≤ ε₁ * ((C'' : ℝ) + Cn + 2) := mul_le_mul_of_nonneg_left hn hε₁0.le
      _ ≤ δ / 8 := hεδ
  have hTX : (T : ℝ) ≤ X ^ ρ :=
    (hTH.trans (hHpow Cn (by linarith))).trans
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hHC : H * H ^ ((C'' : ℕ) : ℝ) ≤ X ^ (δ / 8) := by
    rw [Real.rpow_natCast, ← pow_succ']
    exact hHpow _ (by push_cast; linarith)
  have hHT : H * T ≤ X ^ (δ / 8) := by
    calc H * T ≤ H * H ^ Cn := mul_le_mul_of_nonneg_left hTH hH0.le
      _ = H ^ (Cn + 1) := (pow_succ' H Cn).symm
      _ ≤ X ^ (δ / 8) := hHpow _ (by push_cast; linarith)
  have hH8 : H ≤ X ^ (δ / 8) := by
    have := hHpow 1 (by push_cast; linarith)
    rwa [pow_one] at this
  have hlog : (1 + Real.log (2 * (2 * X))) ^ 2 ≤ CA' * X ^ (δ / 8) := by
    have h1 := hlogb (2 * X) (by linarith)
    have h2 : (2 * X) ^ (δ / 8) ≤ 2 * X ^ (δ / 8) := by
      rw [Real.mul_rpow (by norm_num) hX0.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ (δ / 8) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc (1 + Real.log (2 * (2 * X))) ^ 2 ≤ CA * (2 * X) ^ (δ / 8) := h1
      _ ≤ CA * (2 * X ^ (δ / 8)) := mul_le_mul_of_nonneg_left h2 hCA.le
      _ = CA' * X ^ (δ / 8) := by rw [hCA']; ring
  -- Lemma `c:marker-failure` at the size `w`, on the scales `Y ≥ √X`
  obtain ⟨hmf1, -, hmf3⟩ := hmf w (by omega)
  have hY1 : ∀ Y : ℝ, Real.sqrt X ≤ Y → 1 ≤ Y := fun Y hY => by linarith
  have hmfY : ∀ Y : ℝ, Real.sqrt X ≤ Y →
      β ^ w ≤ Y ^ ((1 : ℝ) / (100 * ((cTermA3 β St.s : ℕ) + 1))) := by
    intro Y hY
    refine hHX.trans ((Real.rpow_le_rpow_of_exponent_le hX1 hεA).trans ?_)
    have hA30 : (0 : ℝ) ≤ A3 := Nat.cast_nonneg _
    have := cfprU_rpow_sqrt hX0.le hY (a := 1 / (200 * ((A3 : ℝ) + 1)))
      (div_nonneg zero_le_one (by linarith))
    rw [show (1 : ℝ) / (100 * ((A3 : ℝ) + 1)) = 2 * (1 / (200 * ((A3 : ℝ) + 1))) by
      field_simp; ring]
    exact this
  have hmf1' : ∀ Y : ℝ, Real.sqrt X ≤ Y → ((((Icc 1 ⌊2 * Y⌋₊).filter fun n =>
      ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w
        ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) ≤ Cm * Y * H ^ (-c₀) := by
    intro Y hY
    refine (hmf1 Y (hY1 Y hY) (hmfY Y hY) b).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [hY1 Y hY])) (by positivity)
  have hmf3' : ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X → ∀ W₁ : ℕ, (∀ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊,
        topPlace β (((intEval P n + b : ℤ) : ℝ) / St.c) ≤ W₁) →
      ∃ (m : ℕ) (a' : ℕ → ℕ) (E : Finset ℕ), (m : ℝ) ≤ Cm * H ∧ Monotone a' ∧
        a' 0 ≤ ⌈Y⌉₊ ∧ ⌈2 * Y⌉₊ ≤ a' m ∧ ((E.card : ℕ) : ℝ) ≤ Cm * (Y * H ^ (-c₁) + H) ∧
        ∀ i < m, ∀ n ∈ Ico (a' i) (a' (i + 1)), ∀ n' ∈ Ico (a' i) (a' (i + 1)),
          n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊ → n' ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊ → n ∉ E → n' ∉ E →
            cTermImage St.Fr St.s w W₁ (((intEval P n + b : ℤ) : ℝ) / St.c) =
              cTermImage St.Fr St.s w W₁ (((intEval P n' + b : ℤ) : ℝ) / St.c) := by
    intro Y hY _ W₁ htop
    obtain ⟨m, a', E, hm, ha', ha0, ham, hE, hU⟩ := hmf3 Y (hY1 Y hY) (hmfY Y hY) b W₁ htop
    have hY0 : 0 ≤ Y := by linarith [hY1 Y hY]
    refine ⟨m, a', E, hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0.le), ha', ha0,
      ham, hE.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), hU⟩
  -- Lemma `c:table-modes` at the scales `2Y`
  have hTM' : ∀ Y : ℝ, Real.sqrt X ≤ Y →
      ∀ f : ℕ → (Fin St.s × Fin (dimP β - 1) → ℝ) → ℂ, (∀ u θ, ‖f u θ‖ ≤ 1) →
        (∀ u < St.s.factorial * M', CTermPiecewise (f u) (H ^ Cn)) →
        ∀ lower upper : ℕ, 1 ≤ lower → (upper : ℝ) ≤ 2 * Y →
          ∑ u ∈ range (St.s.factorial * M'),
            ‖∑ n ∈ (Icc lower upper).filter (fun n => n % (St.s.factorial * M') = u),
                ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) *
                  f u (cTermParam β St.s (St.s.factorial * M') n) -
              cTermHaar (f u) *
                ∑ n ∈ (Icc lower upper).filter (fun n => n % (St.s.factorial * M') = u),
                  ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ)‖ ≤
            KT' * (2 * Y) * Real.log (2 * (2 * Y)) *
              (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) := by
    intro Y hY f hf hfpw lower upper hlow hup
    have hY2 : 2 ≤ 2 * Y := by linarith [hY1 Y hY]
    have hHY : H ≤ (2 * Y) ^ εT := by
      refine hHX.trans ((Real.rpow_le_rpow_of_exponent_le hX1 hεT').trans ?_)
      have := cfprU_rpow_sqrt hX0.le (hY.trans (by linarith [hY1 Y hY]) : Real.sqrt X ≤ 2 * Y)
        (a := εT / 2) (by linarith)
      rwa [show 2 * (εT / 2) = εT by ring] at this
    refine (hTM1 (2 * Y) hY2 H hH2 hHY T hT0 hTH f hf hfpw .vonMangoldt lower upper hlow
      hup).trans ?_
    have h0 : 0 ≤ (2 * Y) * Real.log (2 * (2 * Y)) *
        (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) := by
      have : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
      have : 0 ≤ Y := by linarith
      positivity
    have := mul_le_mul_of_nonneg_right (le_max_left KT 0) h0
    calc KT * (2 * Y) * Real.log (2 * (2 * Y)) *
          (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) =
        KT * ((2 * Y) * Real.log (2 * (2 * Y)) *
          (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀))) := by ring
      _ ≤ KT' * ((2 * Y) * Real.log (2 * (2 * Y)) *
          (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀))) := this
      _ = KT' * (2 * Y) * Real.log (2 * (2 * Y)) *
          (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) := by ring
  -- Lemma `a:grh-progression` at the scale `X`
  have hG' : ∀ (residue : ZMod (St.s.factorial * M')) (lower upper : ℕ), 1 ≤ lower →
      (upper : ℝ) ≤ X →
        ‖GRH.progressionSum .vonMangoldt lower upper (St.s.factorial * M') residue -
          GRH.progressionMainTerm .vonMangoldt lower upper (St.s.factorial * M') residue‖ ≤
            CG * X ^ (1 - ρ) := fun residue lower upper hl hu =>
    hGest X hX T (by omega) hTX residue lower upper hl hu .vonMangoldt (Or.inr rfl)
  -- Lemma `c:ray-tori` (4)
  have hCle : H ^ Cpw ≤ H ^ Cn := by
    rw [← Real.rpow_natCast H Cn]
    refine Real.rpow_le_rpow_of_exponent_le hH1 ?_
    rw [hCn]; push_cast
    have hA30 : (0 : ℝ) ≤ A3 := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (κ₁ : ℝ) * ((A3 : ℝ) + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith [Nat.le_ceil Cpw]
  have hpw : ∀ (W₁ : ℕ) (V : Finset (S → S)) (u : ℕ), CTermPiecewise (fun θ =>
      St.table (cylTable M o Φ) V W₁ w
        (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ)) (H ^ Cn) :=
    fun W₁ V u => cfOrb_piecewise_mono (hCpw w hw1 a U hrep0 A hAid (b : ℤ) u
      (cylTable M o Φ) V W₁) hCle
  -- the evaluation at the size `w`
  obtain ⟨W₁, m, lam, vs, hgood, hlam, hcount, herr⟩ := cfprU_eval_w hW hP c St hSt o Φ hΦ hM0
    hc' ht₀ hv₀ hcmin hN hwN hwh hmark hw1 D₁ P hnn b x₁ a U hM' hrep' hxpt A l₀ hl₀ hct hX4
    m₁ m₂ hm₁ hm₂ hH1 hCm0 hmf1' hmf3' hKT'0 hη₀ hTM' hCG.le hG' hpw
  -- the class averages modulo `s!Mod`
  have hR1 : 1 ≤ R := by rw [hRw]; nlinarith
  have hmain : ∀ v : ℕ, ((Nat.totient (St.s.factorial * Mod) : ℕ) : ℂ)⁻¹ *
      ∑ u ∈ (range (St.s.factorial * Mod)).filter
          (fun u => Nat.Coprime u (St.s.factorial * Mod)),
        cfprtI St o Φ w U x₁ (cTermImage St.Fr St.s w W₁ ((v : ℝ) / St.c), W₁)
          ((intEval P u + b : ℤ) : ZMod Mod) =
      cfprUMain St o Φ U x₁ P b T W₁ w v := by
    intro v
    unfold cfprtI cfprUMain
    refine cfprU_main_conv x₁ a U hM' hrep'
      (cfOrb_table_norm_le St _ (cfOrb_cylTable_norm_le o hΦ) _ W₁ w)
      (fun y z => St.cfOrb_table_add_int hW hP ht₀ _ _ W₁ w y z)
      (cfprt_affPW_table St hβ1 hc' _ _ W₁ w hw1) P hint hs (b : ℤ) (q := cTermNβ β ^ j)
      (pow_pos hNβ0 j) ?_ ?_
    · rw [hMod, hM'def, pow_add]; ring
    · intro p hp hpq
      have h1 : p ∣ cTermNβ β := hp.dvd_of_dvd_pow hpq
      exact (h1.trans (dvd_pow_self _ (by omega : R ≠ 0))).trans (Dvd.intro_left _ rfl)
  have hQ0 : 0 ≤ X * Real.log (2 * X) * H ^ (-c₂) + X ^ (1 - δ / 4) := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨m, lam, vs, fun _ => W₁, fun k => ⟨(hgood k).1, (hgood k).2⟩, hlam, ?_, ?_⟩
  · refine (hcount.trans (cfprU_num_count (c₂ := c₂) hX4 hH1 hCm0 ((min_le_left _ _).trans
      (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hδ1 hH8
      (by positivity) hlog (Nat.cast_nonneg _) (cfOrb_log_count hX4))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hKerr0) hQ0
  · simp only [hmain]
    refine (herr.trans (cfprU_num_err (c₂ := c₂) hX4 hH1 hCm0 hKT'0 hCG.le ((min_le_left _ _).trans
      (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
      (by omega) hδ0 hδ1 hδρ hδη hHC hHT hH8 (by positivity) hlog (Nat.cast_nonneg _)
      (cfOrb_log_count hX4))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hKcnt0) hQ0

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:finite-state-primes (proof), the terminal hypothesis. -/
theorem cfprmTerminal_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : CFPrmTerminalHyp :=
  cfprmTerminal_of_split hW hGRH cfprtReachPHW_holds cfprtModeEval_holds

/-- Paper: c:finite-state-primes, case 1, from `WeakFiniteness` and `GRHDirichlet`. -/
theorem finiteStatePrimesCase1_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : FiniteStatePrimesCase1 :=
  finiteStatePrimesCase1_of_terminal_pisot hGRH (cfcmp_comparison hW) (cfprmTerminal_holds hW hGRH)

end GelfondSarnak.PisotNumeration
