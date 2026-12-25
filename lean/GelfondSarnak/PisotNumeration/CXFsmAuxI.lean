import GelfondSarnak.PisotNumeration.CXFsmRepI
import GelfondSarnak.PisotNumeration.CLocScale

/-!
# Auxiliary facts for the case-(B) sampling of window systems

Paper, Proposition `c:arithmetic-sampling`, case (B), in the form used by the proof of
Theorem `c:full-automata` (window systems of case (B)):

* `cxfsm_depth`: the deep label `J_-` lies below the entry index of every copy
  `P(m_i z + j) + b_j` at `m_i z ≥ X` (c:preperiod-entry), once
  `Y^{1/4} ≤ ρ^{J_- W} X^s`;
* `cxfsm_win_R`: the retained window `r = m_- − 1` of c:negative-window satisfies
  `A_1 ≤ r < H_-` for small `ε` and large `N`;
* `cxfsm_short`: short intervals are represented with the empty data measure, for any test
  predicate that holds for the empty measure.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:preperiod-entry, used in c:arithmetic-sampling, case (B): the deep label lies
below the entry index of the copy `P(m_i z + j) + b_j` whenever `m_i z ≥ X`. -/
theorem cxfsm_depth (hP : IsPisot β) (hd : 2 ≤ dimP β) {P : Polynomial ℚ}
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) {Ca : ℝ}
    (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca) (b : ℕ → ℕ) {ng nS : ℕ}
    (mm : Fin ng → ℕ) (en : Fin nS → ℕ) {X Y : ℝ} {J : ℕ} (hX0 : 0 < X)
    (hx₁ : 1 + 2 * (P.natDegree : ℝ) * Ca ≤ X)
    (hentry : 2 * ((⌊β⌋₊ : ℝ) / (1 - csampRho β)) < Y ^ (1 / 4 : ℝ) / (2 * csmp4Bp P))
    (hJlo : Y ^ (1 / 4 : ℝ) ≤ csampRho β ^ J * X ^ P.natDegree)
    (i : Fin ng) (j : Fin nS) (z : ℤ) (hz : X ≤ (mm i : ℝ) * z) :
    J ≤ ccharEntryIndex β (cfcmSV P b (fun i => (mm i : ℝ)) en i j (z : ℝ)) := by
  have hBp := csmp4Bp_pos P
  have hBp0 : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
  obtain ⟨q, hq⟩ := csmp4_hint hPI ((mm i : ℤ) * z + (en j : ℤ))
  have hj0 : (0 : ℝ) ≤ en j := Nat.cast_nonneg _
  have hx : X ≤ (mm i : ℝ) * z + en j := by linarith only [hz, hj0]
  have hv : cfcmSV P b (fun i => (mm i : ℝ)) en i j (z : ℝ) = ((q + b (en j) : ℤ) : ℝ) := by
    unfold cfcmSV csmp2PolyR
    have hB0 : (csmp4Bp P : ℝ) ≠ 0 := hBp0.ne'
    have h := congrArg (fun z : ℤ => (z : ℝ)) hq
    push_cast at h ⊢
    rw [h, mul_div_cancel_left₀ _ hB0]
  have hR := cnegT_polyR_ge hP1 hBp hCa (csmp4_A_pos hlead) (hx₁.trans hx)
  have hvge : X ^ P.natDegree / (2 * csmp4Bp P) ≤ ((q + b (en j) : ℤ) : ℝ) := by
    rw [← hv]
    have h1 : X ^ P.natDegree ≤ ((mm i : ℝ) * z + en j) ^ P.natDegree :=
      pow_le_pow_left₀ hX0.le hx _
    have hb0 : (0 : ℝ) ≤ b (en j) := Nat.cast_nonneg _
    have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * csmp4Bp P)
    show _ ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((mm i : ℝ) * z + (en j : ℝ)) +
      (b (en j) : ℝ)
    linarith only [this, hR, hb0]
  have hv0 : 0 ≤ q + b (en j) := by
    have h0 : (0 : ℝ) ≤ X ^ P.natDegree / (2 * csmp4Bp P) := by positivity
    exact_mod_cast h0.trans hvge
  rw [hv]
  exact cnegS_entry_ge hP hd hv0
    (cnegT_entry_lt hentry hJlo hvge (pow_nonneg (csep_rho_pos hP hd).le _) hBp0)

/-- Paper: c:negative-window: the retained window `r = m_- − 1` satisfies `A_1 ≤ r < H_-`
for small `ε` and large `N`. -/
theorem cxfsm_win_R (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεA : ε * (10 * ((csampA1 β : ℝ) + 1)) ≤ 1) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → csampA1 β ≤ cxfnwR β ε N ∧ cxfnwR β ε N < cnegHm β ε N := by
  obtain ⟨N₀, -, h⟩ := cloc_scale hP hε 1 le_rfl
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hlo, -⟩ := h N hN
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  set x := Real.logb (csampQ β ε N) N with hx
  have hεi : 10 * ((csampA1 β : ℝ) + 1) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith only [hεA]
  have hx0 : 0 ≤ x := le_trans (by positivity) hlo
  have h5 : x / 5 ≤ x / (5 * csampNu β) := by
    apply div_le_div_of_nonneg_left hx0 (by positivity)
    linarith only [hν1]
  have hA : (csampA1 β : ℝ) + 1 ≤ x / (5 * csampNu β) := by
    have hA0 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
    linarith only [h5, hlo, hεi, hA0]
  have hM : csampA1 β + 1 ≤ cxfnwM β ε N := by
    have h1 := (Nat.le_ceil (x / (5 * csampNu β))).trans' hA
    have h2 : ((csampA1 β + 1 : ℕ) : ℝ) ≤ (cxfnwM β ε N : ℝ) := by push_cast; exact h1
    exact_mod_cast h2
  have hMH : cxfnwM β ε N ≤ ⌈x / csampNu β⌉₊ := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_left hx0 hν
    linarith only [hν]
  refine ⟨?_, ?_⟩
  · show csampA1 β ≤ cxfnwM β ε N - 1
    omega
  · show cxfnwM β ε N - 1 < ⌈x / csampNu β⌉₊ + 3
    omega

/-- Paper: c:arithmetic-sampling: short intervals are represented with the empty data
measure; the whole sum is the error. -/
theorem cxfsm_short {sh : CSampLocalShape β} {Hyp : CSampLocalData sh → Prop}
    (hplh : Hyp (csmp4Empty sh)) {ε N : ℝ} {k : ℕ} (Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ)
    {G : ℕ → ℂ} (hG : ∀ n, ‖G n‖ ≤ 1) {Y C cerr ζ e : ℝ} (hN : N = Y ^ ζ) (hY1 : 1 ≤ Y)
    (Jf : Finset ℕ) (hcard : (Jf.card : ℝ) ≤ N ^ e + 1) (he : 0 ≤ e) (hζ0 : 0 ≤ ζ)
    (hζK : ζ * e ≤ 1 / 2) (hC : 2 ≤ C) (hcerr : cerr ≤ 1 / 2) :
    CXFsmRepG Hyp ε N k Fl Y G Jf (C * Y ^ (-cerr)) :=
  cxfsm_rep_mono (cxfsm_rep_empty hplh (lt_of_lt_of_le one_pos hY1) hG)
    (cnegT_short_err hN hY1 Jf hcard he hζ0 hζK hC hcerr)

/-- The logarithmic window facts behind the choice of the last positive upper window:
`(H + 1) W ≤ (s − 1/100) log_β X ≤ U W` at `N = Y^ζ`, `Y ≤ X ≤ Y²`. -/
theorem cxfsm_HW_UW (hP : IsPisot β) {ε ζ Lstar X Y : ℝ} {s : ℕ} (hε1 : ε ≤ 1 / 100)
    (hζ0 : 0 < ζ) (hζs : 2 * ζ ≤ (s : ℝ) - 1 / 100) (hs1 : (1 : ℝ) ≤ s) (hY1 : 1 ≤ Y)
    (hYX : Y ≤ X) (hXY2 : X ≤ Y ^ 2) (hLs : 2 * (s : ℝ) ≤ Lstar * ζ)
    (hW1 : 1 ≤ csampW β ε (Y ^ ζ))
    (hWle : (csampW β ε (Y ^ ζ) : ℝ) ≤ ε * Real.logb β (Y ^ ζ))
    (hHWlt : (csampH β ε (Y ^ ζ) : ℝ) * csampW β ε (Y ^ ζ) <
      Real.logb β (Y ^ ζ) + csampW β ε (Y ^ ζ)) :
    (((csampH β ε (Y ^ ζ) + 1) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) ≤
      ((s : ℝ) - 1 / 100) * Real.logb β X ∧
    ((s : ℝ) - 1 / 100) * Real.logb β X ≤
      ((csampUpperCount β Lstar ε (Y ^ ζ) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) := by
  have hβ : 1 < β := hP.2.1
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hX0 : 0 < X := lt_of_lt_of_le hY0 hYX
  have hlogX : 0 ≤ Real.logb β X := Real.logb_nonneg hβ (hY1.trans hYX)
  have hlogN : Real.logb β (Y ^ ζ) = ζ * Real.logb β Y := Real.logb_rpow_eq_mul_logb_of_pos hY0
  have hlogY0 : 0 ≤ Real.logb β Y := Real.logb_nonneg hβ hY1
  have hlogYX : Real.logb β Y ≤ Real.logb β X := Real.logb_le_logb_of_le hβ hY0 hYX
  have hlogX2 : Real.logb β X ≤ 2 * Real.logb β Y := by
    have h1 := Real.logb_le_logb_of_le hβ hX0 hXY2
    rw [Real.logb_pow] at h1; push_cast at h1; exact h1
  refine ⟨?_, ?_⟩
  · have e1 : (((csampH β ε (Y ^ ζ) + 1) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampH β ε (Y ^ ζ) : ℝ) * csampW β ε (Y ^ ζ) + csampW β ε (Y ^ ζ) := by
      push_cast; ring
    rw [e1]
    have h0 : (1 + 2 * ε) * ζ ≤ 2 * ζ := mul_le_mul_of_nonneg_right
      (by linarith only [hε1]) hζ0.le
    have h1 : ((1 + 2 * ε) * ζ) * Real.logb β Y ≤ ((s : ℝ) - 1 / 100) * Real.logb β Y :=
      mul_le_mul_of_nonneg_right (by linarith only [h0, hζs]) hlogY0
    have h2 : ((s : ℝ) - 1 / 100) * Real.logb β Y ≤ ((s : ℝ) - 1 / 100) * Real.logb β X :=
      mul_le_mul_of_nonneg_left hlogYX (by linarith only [hs1])
    rw [hlogN] at hHWlt hWle
    linarith only [hHWlt, hWle, h1, h2]
  · have hW0r : (0 : ℝ) < csampW β ε (Y ^ ζ) := by exact_mod_cast hW1
    have hU : Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) ≤
        (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := Nat.le_ceil _
    rw [csmp3_logb_Q hP hW1, hlogN] at hU
    have e1 : ((csampUpperCount β Lstar ε (Y ^ ζ) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) * csampW β ε (Y ^ ζ) := by push_cast; ring
    rw [e1]
    have h1 : Lstar * (ζ * Real.logb β Y / csampW β ε (Y ^ ζ)) * csampW β ε (Y ^ ζ) =
        Lstar * ζ * Real.logb β Y := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hU hW0r.le
    have h3 : 2 * (s : ℝ) * Real.logb β Y ≤ Lstar * ζ * Real.logb β Y :=
      mul_le_mul_of_nonneg_right hLs hlogY0
    have h4 : (s : ℝ) * Real.logb β X ≤ s * (2 * Real.logb β Y) :=
      mul_le_mul_of_nonneg_left hlogX2 (by linarith only [hs1])
    linarith only [h1, h2, h3, h4, hlogX]

/-- Paper: c:arithmetic-sampling, case (B), Type I box: the form in which the box tests of a
test predicate `Hyp ε N` are supplied (weighted translation and the tests on one measure), at
the scale `N = Y^{ζ_1}` and for the Type I shape. `cnegU4_typeI_box` gives it for
`CNegLocalHyp`. -/
def CXFsmBoxTestsI (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (S : Finset ℕ)
    (jstar : Fin S.card) {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (Hyp : ℝ → ℝ → CSampLocalData
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) → Prop) :
    Prop :=
  ∀ Ca JS : ℝ, 1 ≤ JS →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
  ∀ pp : CSmp2Poly
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL),
    pp.Bp = csmp4Bp P →
    pp.Dst = pp.Bp * (calgL0 (1 : Fld β) *
      calgNβ β ^ csampM0 β ε (Y ^ csmp3Zeta1 β P.natDegree)) →
    (∀ l ≤ P.natDegree, |(pp.a l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ JS) →
    Function.Injective pp.jj →
    (∀ x : ℤ, (csmp4Bp P : ℤ) ∣ ∑ l ∈ Finset.range (P.natDegree + 1), pp.a l * x ^ l) →
    0 < pp.a P.natDegree → (∀ i, 1 ≤ pp.mm i) →
    (∀ i, |(pp.mm i : ℝ)| ^ P.natDegree ≤
      (Y ^ csmp3Zeta1 β P.natDegree) ^ (1 / 1000 : ℝ)) →
  ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ →
    (Y ^ csmp3Zeta1 β P.natDegree) ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
  ∃ bad : Finset ℤ,
    (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
        ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
            ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
              csampLocalMean ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊
                ⌊(Y ^ csmp3Zeta1 β P.natDegree) ^ 2⌋₊
                (csampT β ε (Y ^ csmp3Zeta1 β P.natDegree)) pp.Dst
                (csmp4WI β P.natDegree (Y ^ csmp3Zeta1 β P.natDegree) (A₀ + n)) F (A₀ + n)‖ ≤
          C * (Y ^ csmp3Zeta1 β P.natDegree) ^ (-2 : ℝ)) ∧
    ∃ (hY : 0 ≤ Y) (hw : ∀ y u, 0 ≤ csmp4WI β P.natDegree (Y ^ csmp3Zeta1 β P.natDegree) y u),
      Hyp ε (Y ^ csmp3Zeta1 β P.natDegree)
        (csmp2Data pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ Y hY
          (csmp4WI β P.natDegree (Y ^ csmp3Zeta1 β P.natDegree)) hw)

end GelfondSarnak.PisotNumeration
