import GelfondSarnak.PisotNumeration.CXFsmRepII
import GelfondSarnak.PisotNumeration.CNegUTypeIIPair

/-!
# The good pairs at one scale for a case-(B) window system

Paper, Proposition `c:arithmetic-sampling`, case (B), Type II, for the window systems of case
(B) of the proof of Theorem `c:full-automata`: the analogue of `cnegU4_typeII_pairs`. At one
scale `(M, Y)` and for fixed `J_t, J_-`, the pairs `(m₁, m₂) ∈ [M, 2M)²` outside a sparse bad
set admit, for every bounded window system with admissible terminal factors and every
`J ⊆ [Y, 2Y)`, the representation with the test predicate `Hyp` and an error `e(m₁, m₂)` of
sum `≪ M² Y^{−c}` that does not depend on the window system.

Also: `CXFsmBoxTestsII`, the form in which the Type II box tests of a test predicate are
supplied, and `cxfsm_depthII`, the depth `J_- W ≤ j(P(m_i z + j) + b_j)` for both groups.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling, case (B), Type II: the form in which the box tests of a
test predicate `Hyp ε N` are supplied at the scale `N = Y^ζ` for the Type II shape: outside
`4 M² N^{−κ_s/4}` multiplier pairs, the weighted translation and the tests on one measure for
every long box. `cnegU4_typeII_box` gives it for `CNegLocalHyp`. -/
def CXFsmBoxTestsII (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (S : Finset ℕ)
    (jstar : Fin S.card) {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (Hyp : ℝ → ℝ → CSampLocalData
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) → Prop)
    (ζ : ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
  ∀ M : ℕ, (Y ^ ζ) ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) ≤ M → 1 ≤ M →
  ∃ good : Finset (ℕ × ℕ),
    (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
      4 * (M : ℝ) ^ 2 * (Y ^ ζ) ^ (-(csmp3Kappa P.natDegree / 4)) ∧
  ∀ n ∈ good,
    ∀ pp : CSmp2Poly (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL), pp.a = csmp4A P → pp.Bp = csmp4Bp P → pp.jj = ccharEnum S →
    (∀ i, pp.mm i = csmp2Mult (M : ℤ) n ⟨i.val, i.isLt⟩) →
    pp.Dst = pp.Bp * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε (Y ^ ζ)) →
    ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ →
      (Y ^ ζ) ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
    ∃ bad : Finset ℤ,
      (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                csampLocalMean ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ ⌊(Y ^ ζ) ^ 2⌋₊
                  (csampT β ε (Y ^ ζ)) pp.Dst
                  (csmp4WII β P.natDegree (Y ^ ζ) (csmp2Mult (M : ℤ) n) (A₀ + n')) F (A₀ + n')‖ ≤
            C * (Y ^ ζ) ^ (-2 : ℝ)) ∧
      ∃ (hY : 0 ≤ Y)
        (hw : ∀ y u, 0 ≤ csmp4WII β P.natDegree (Y ^ ζ) (csmp2Mult (M : ℤ) n) y u),
        Hyp ε (Y ^ ζ)
          (csmp2Data pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ Y hY
            (csmp4WII β P.natDegree (Y ^ ζ) (csmp2Mult (M : ℤ) n)) hw)

/-- Paper: c:preperiod-entry for the two groups of Type II: `J W ≤ j(P(m_i z + j) + b_j)`
for `z ≥ Y` and `m_i ≥ M`, once `Y^{1/4} ≤ ρ^{J W} (MY)^s`. -/
theorem cxfsm_depthII (hP : IsPisot β) (hd : 2 ≤ dimP β) {P : Polynomial ℚ}
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) {Ca : ℝ}
    (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca) (b : ℕ → ℕ) {nS : ℕ}
    (en : Fin nS → ℕ) {M : ℕ} {Y : ℝ} {J : ℕ} (hΛ0 : 0 < (M : ℝ) * Y)
    (hx₁ : 1 + 2 * (P.natDegree : ℝ) * Ca ≤ (M : ℝ) * Y)
    (hentry : 2 * ((⌊β⌋₊ : ℝ) / (1 - csampRho β)) < Y ^ (1 / 4 : ℝ) / (2 * csmp4Bp P))
    (hJlo : Y ^ (1 / 4 : ℝ) ≤ csampRho β ^ J * ((M : ℝ) * Y) ^ P.natDegree)
    (m₁ m₂ : ℕ) (hM₁ : M ≤ m₁) (hM₂ : M ≤ m₂) (hY0 : 0 ≤ Y) :
    ∀ (i : Fin 2) (j : Fin nS) (z : ℤ), Y ≤ (z : ℝ) →
      J ≤ ccharEntryIndex β (cfcmSV P b (cfcmSMM (ng := 2) m₁ m₂) en i j (z : ℝ)) := by
  intro i j z hz
  have e : cfcmSMM (ng := 2) m₁ m₂ =
      fun i => (((fun i : Fin 2 => if (i : ℕ) = 0 then m₁ else m₂) i : ℕ) : ℝ) := by
    funext i; unfold cfcmSMM; simp only; split_ifs <;> rfl
  rw [e]
  refine cxfsm_depth hP hd hPI hP1 hlead hCa b _ en hΛ0 hx₁ hentry hJlo i j z ?_
  have hMi : (M : ℝ) ≤ (((fun i : Fin 2 => if (i : ℕ) = 0 then m₁ else m₂) i : ℕ) : ℝ) := by
    simp only; split_ifs
    · exact_mod_cast hM₁
    · exact_mod_cast hM₂
  exact mul_le_mul hMi hz hY0 (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type II at one scale `(M, Y)`, for window
systems of case (B). -/
theorem cxfsm_typeII_pairs (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card)
    (Hyp : CSampLocalData
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) → Prop)
    (hres : ∀ (data : CSampLocalData
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)),
      Hyp data → ∀ (keep : Fin data.count → Prop) [DecidablePred keep],
        Hyp (csmp4Restrict data keep))
    (hemp : Hyp (csmp4Empty _))
    (b : ℕ → ℕ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    {ε ζ δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hζ0 : 0 ≤ ζ) (M Yn : ℕ) (hM : 1 ≤ M)
    (hY1 : (1 : ℝ) ≤ Yn)
    {Cbox : ℝ} (good : Finset (ℕ × ℕ))
    (hgcard : (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
      4 * (M : ℝ) ^ 2 * ((Yn : ℝ) ^ ζ) ^ (-(csmp3Kappa P.natDegree / 4)))
    (hgood : ∀ n ∈ good,
      ∀ pp : CSmp2Poly (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL), pp.a = csmp4A P → pp.Bp = csmp4Bp P → pp.jj = ccharEnum S →
      (∀ i, pp.mm i = csmp2Mult (M : ℤ) n ⟨i.val, i.isLt⟩) →
      pp.Dst = pp.Bp * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε ((Yn : ℝ) ^ ζ)) →
      ∀ (A₀ : ℤ) (L : ℕ), (Yn : ℝ) / 2 ≤ A₀ →
        ((Yn : ℝ) ^ ζ) ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Yn →
      ∃ bad : Finset ℤ,
        (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
            ‖((Yn : ℝ) : ℂ)⁻¹ * intervalSum A₀ L F - ((Yn : ℝ) : ℂ)⁻¹ *
                ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                  csampLocalMean ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊
                    ⌊((Yn : ℝ) ^ ζ) ^ 2⌋₊ (csampT β ε ((Yn : ℝ) ^ ζ))
                    pp.Dst (csmp4WII β P.natDegree ((Yn : ℝ) ^ ζ) (csmp2Mult (M : ℤ) n) (A₀ + n'))
                    F (A₀ + n')‖ ≤ Cbox * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ)) ∧
        ∃ (hY : 0 ≤ (Yn : ℝ))
          (hw : ∀ y u, 0 ≤ csmp4WII β P.natDegree ((Yn : ℝ) ^ ζ) (csmp2Mult (M : ℤ) n) y u),
          Hyp
            (csmp2Data pp (csmp3Jg A₀ L bad) ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ Yn hY
              (csmp4WII β P.natDegree ((Yn : ℝ) ^ ζ) (csmp2Mult (M : ℤ) n)) hw))
    (hCbox : 0 ≤ Cbox)
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε ((Yn : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊) → List ℕ)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε ((Yn : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊))
    (hread : ∀ g ∉ cellBad, ∀ q ∈ ctorCell ⌈csampQ β ε ((Yn : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε ((Yn : ℝ) ^ ζ)),
        κ.word.drop (csampW β ε ((Yn : ℝ) ^ ζ)) = read g)
    {δsp : ℝ} (hδsp : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) →
      hornerR β l ≠ hornerR β l' → δsp ≤ |hornerR β l - hornerR β l'|)
    {x₀ : ℝ} (hRmono : ∀ x x', x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
          csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hx₀Y : x₀ ≤ Yn) {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    {JS : ℝ} (hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS) (hJSY : JS ≤ Yn)
    (hTN : (csampT β ε ((Yn : ℝ) ^ ζ) : ℝ) ≤ (Yn : ℝ) ^ ζ)
    (hDstN : ((csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε ((Yn : ℝ) ^ ζ)) : ℕ)
      : ℝ) ≤ ((Yn : ℝ) ^ ζ) ^ 2)
    (hA1H : csampA1 β ≤ csampH β ε ((Yn : ℝ) ^ ζ)) (hW0 : 0 < csampW β ε ((Yn : ℝ) ^ ζ))
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε ((Yn : ℝ) ^ ζ) ∧
      r₀ * csampW β ε ((Yn : ℝ) ^ ζ) = csampK β ε ((Yn : ℝ) ^ ζ) + csampW β ε ((Yn : ℝ) ^ ζ))
    (hQ2 : 2 ≤ csampQ β ε ((Yn : ℝ) ^ ζ)) (hQN : csampQ β ε ((Yn : ℝ) ^ ζ) ≤ ((Yn : ℝ) ^ ζ) ^ ε)
    (Jt : ℕ) (hHJ : csampH β ε ((Yn : ℝ) ^ ζ) ≤ Jt)
    (hJU : Jt ≤ csampH β ε ((Yn : ℝ) ^ ζ) + clocUpperCount
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε
        ((Yn : ℝ) ^ ζ))
    (hJt2 : ((M : ℝ) * Yn) ^ ((P.natDegree : ℝ) - δ) ≤
      β ^ ((Jt + 2) * csampW β ε ((Yn : ℝ) ^ ζ)))
    (hΛδ : ((M : ℝ) * Yn) ^ δ ≤ (Yn : ℝ) ^ (2 * (1 / 100 : ℝ)))
    (hwmY : 3 * ((Yn : ℝ) ^ ζ) ^ (3 : ℝ) * (Yn : ℝ) ^ (2 * csmp3Tau P.natDegree) ≤ Yn)
    (hζK : ζ * ((csmp3K0 β P.natDegree : ℝ) + 5) ≤ csmp3Tau P.natDegree)
    (hζK11 : ζ * (csmp3K0 β P.natDegree : ℝ) ^ 11 ≤ 1 / 2)
    (hτ : csmp3Tau P.natDegree ≤ 1 / 200)
    (hWdec : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) <
      β ^ csampW β ε ((Yn : ℝ) ^ ζ))
    (hAm : csampA1 β ≤ cnegHm β ε ((Yn : ℝ) ^ ζ))
    (Jm : ℕ) (hHm : cnegHm β ε ((Yn : ℝ) ^ ζ) ≤ Jm)
    (hJmU : Jm ≤ csampUpperCount β Lstar ε ((Yn : ℝ) ^ ζ))
    (hJlo : (Yn : ℝ) ^ (1 / 4 : ℝ) ≤
      csampRho β ^ (Jm * csampW β ε ((Yn : ℝ) ^ ζ)) * ((M : ℝ) * Yn) ^ P.natDegree)
    (hJhi : csampRho β ^ (Jm * csampW β ε ((Yn : ℝ) ^ ζ)) * ((M : ℝ) * Yn) ^ P.natDegree ≤
      (Yn : ℝ) ^ (1 / 4 : ℝ) * ((Yn : ℝ) ^ ζ) ^ ε)
    {K2 K2N cerr ea eb ebN : ℝ} (hK2 : 0 ≤ K2) (hK2N : 0 ≤ K2N)
    (hT : 2 * (2 * (M : ℝ) * (∑ m ∈ Finset.Ico M (2 * M),
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
        csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
          (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε ((Yn : ℝ) ^ ζ)
          (csmp4_R0 hQ2) cellBad Jt ((m : ℝ) * y))).card : ℝ))) / Yn ≤
      12 * (M : ℝ) ^ 2 * K2 * ((Yn : ℝ) ^ (-ea) + (Yn : ℝ) ^ (-eb)))
    (hTN' : 2 * (2 * (M : ℝ) * (∑ m ∈ Finset.Ico M (2 * M),
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
        cnegU4GBN (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
          hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε ((Yn : ℝ) ^ ζ)
          (csmp4_R0 hQ2) cellBad Jm ((m : ℝ) * y))).card : ℝ))) / Yn ≤
      12 * (M : ℝ) ^ 2 * K2N * ((Yn : ℝ) ^ (-ea) + (Yn : ℝ) ^ (-ebN)))
    (hea : cerr ≤ ea) (heb : cerr ≤ eb) (hebN : cerr ≤ ebN) (h2ζ : cerr ≤ 2 * ζ)
    (hζκ : cerr ≤ ζ * csmp3Kappa P.natDegree / 4) (hhalf : cerr ≤ 1 / 2) :
    ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤
      ((Cbox + 3 * (2 * S.card : ℝ) * ((2 * CR * 9 ^ P.natDegree + 1 + δsp) / δsp) +
        3 * (2 * S.card : ℝ) * (dimP β : ℝ) * (2 * CR * 9 ^ P.natDegree * cnegSDualM β + 1) + 3)
        + 24 * K2 + 24 * K2N + 6) * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          ((Cbox + 3 * (2 * S.card : ℝ) * ((2 * CR * 9 ^ P.natDegree + 1 + δsp) / δsp) +
            3 * (2 * S.card : ℝ) * (dimP β : ℝ) * (2 * CR * 9 ^ P.natDegree * cnegSDualM β + 1)
              + 3) + 24 * K2 + 24 * K2N + 6) * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Yn : ℝ),
          ∀ Sy : CXFcmSys
            (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL),
            Sy.Bounded →
          Sy.TermOK (cfcmSV P b (cfcmSMM m₁ m₂) (ccharEnum S)) (Yn : ℝ)
            (Jt * csampW β ε ((Yn : ℝ) ^ ζ)) →
            CXFsmRepG Hyp ε ((Yn : ℝ) ^ ζ) k Sy.Fl Yn
              (fun y : ℕ => cxfcmSAct ε ((Yn : ℝ) ^ ζ) Sy Q₀ (cfcmSMM m₁ m₂)
                (cfcmSV P b (cfcmSMM m₁ m₂) (ccharEnum S)) Jt Jm (y : ℝ))
              J.indices (e m₁ m₂) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hY0 : (0 : ℝ) < Yn := lt_of_lt_of_le one_pos hY1
  have hQ0 : 0 < csampQ β ε ((Yn : ℝ) ^ ζ) := by linarith
  have hBp := csmp4Bp_pos P
  set C3 : ℝ := 3 * (2 * S.card : ℝ) * ((2 * CR * 9 ^ P.natDegree + 1 + δsp) / δsp) with hC3
  set C4 : ℝ := 3 * (2 * S.card : ℝ) * (dimP β : ℝ) *
    (2 * CR * 9 ^ P.natDegree * cnegSDualM β + 1) with hC4
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by
    have := cnegS_dualM_nonneg (β := β)
    positivity
  set Cu : ℝ := Cbox + C3 + C4 + 3 with hCu
  have hCu0 : 0 ≤ Cu := by linarith only [hCbox, hC30, hC40]
  have hYpos : 0 ≤ (Yn : ℝ) ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have hps := csmp4_pair_sum (fun m y => csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl)
    S.card jstar υ Lstar 1 2 1 1 hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b
    ((1 : Fld β) : ℝ) ε ((Yn : ℝ) ^ ζ) (csmp4_R0 hQ2) cellBad Jt ((m : ℝ) * y))
    (Finset.Ico M (2 * M)) (Finset.Ico Yn (2 * Yn))
  have hpsN := csmp4_pair_sum (fun m y => cnegU4GBN (ccharShape β P.natDegree hP1 2
    (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε
    ((Yn : ℝ) ^ ζ) (csmp4_R0 hQ2) cellBad Jm ((m : ℝ) * y))
    (Finset.Ico M (2 * M)) (Finset.Ico Yn (2 * Yn))
  rw [Nat.card_Ico, show 2 * M - M = M by omega] at hps hpsN
  refine ⟨((Finset.range M ×ˢ Finset.range M) \ good).image (fun n => (M + n.1, M + n.2)), ?_,
    fun m₁ m₂ => Cu * (Yn : ℝ) ^ (-cerr) + 2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε ((Yn : ℝ) ^ ζ)
        (csmp4_R0 hQ2) cellBad Jt ((m₁ : ℝ) * y) ∨
      csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε ((Yn : ℝ) ^ ζ)
        (csmp4_R0 hQ2) cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) / Yn +
      2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      cnegU4GBN (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε ((Yn : ℝ) ^ ζ)
        (csmp4_R0 hQ2) cellBad Jm ((m₁ : ℝ) * y) ∨
      cnegU4GBN (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε ((Yn : ℝ) ^ ζ)
        (csmp4_R0 hQ2) cellBad Jm ((m₂ : ℝ) * y))).card : ℝ) / Yn,
    fun m₁ m₂ => ?_, ?_, ?_⟩
  · -- the bad pairs
    have h1 : (((((Finset.range M ×ˢ Finset.range M) \ good).image
        (fun n => (M + n.1, M + n.2))).card : ℕ) : ℝ) ≤
        ((((Finset.range M ×ˢ Finset.range M) \ good).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_image_le
    exact h1.trans (hgcard.trans (cnegU4_bad_le4 hY1 hζκ (by linarith only [hK2, hK2N, hCu0])))
  · exact add_nonneg (add_nonneg (mul_nonneg hCu0 hYpos)
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hY0.le))
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hY0.le)
  · refine le_trans (le_of_eq (cnegU4_sum_e (Finset.Ico M (2 * M)) (Cu * (Yn : ℝ) ^ (-cerr))
      (Yn : ℝ) _ _)) ?_
    rw [Nat.card_Ico, show 2 * M - M = M by omega]
    exact cnegU4_esum_le hY1 hCu0 hps hpsN hT hTN' hK2 hK2N hea heb hebN
  · -- the representation of a good pair
    intro m₁ hm₁ m₂ hm₂ hnot J Sy hSy hTm
    have hG : ∀ n, ‖(fun y : ℕ => cxfcmSAct ε ((Yn : ℝ) ^ ζ) Sy Q₀ (cfcmSMM m₁ m₂)
        (cfcmSV P b (cfcmSMM m₁ m₂) (ccharEnum S)) Jt Jm (y : ℝ)) n‖ ≤ 1 :=
      fun n => cxfsm_act_norm ε _ Sy hSy Q₀ _ _ Jt Jm _
    rw [Finset.mem_Ico] at hm₁ hm₂
    have hn : (m₁ - M, m₂ - M) ∈ good := by
      by_contra hng
      apply hnot
      rw [Finset.mem_image]
      refine ⟨(m₁ - M, m₂ - M), Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hng⟩, ?_⟩
      simp only [Prod.mk.injEq]; omega
    have hJY : ∀ y ∈ J.indices, Yn ≤ y ∧ y < 2 * Yn := fun y hy => by
      have h1 := J.lower y hy
      have h2 := J.upper y hy
      have h1' : ((Yn : ℕ) : ℝ) ≤ (y : ℝ) := h1
      have h2' : (y : ℝ) < ((2 * Yn : ℕ) : ℝ) := by push_cast; exact h2
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    have hgb0 : (0 : ℝ) ≤ 2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε ((Yn : ℝ) ^ ζ)
        (csmp4_R0 hQ2) cellBad Jt ((m₁ : ℝ) * y) ∨
      csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε ((Yn : ℝ) ^ ζ)
        (csmp4_R0 hQ2) cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) / Yn :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hY0.le
    have hgbN0 : (0 : ℝ) ≤ 2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      cnegU4GBN (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε ((Yn : ℝ) ^ ζ)
        (csmp4_R0 hQ2) cellBad Jm ((m₁ : ℝ) * y) ∨
      cnegU4GBN (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε ((Yn : ℝ) ^ ζ)
        (csmp4_R0 hQ2) cellBad Jm ((m₂ : ℝ) * y))).card : ℝ) / Yn :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hY0.le
    by_cases hne : J.indices.Nonempty
    swap
    · refine cxfsm_rep_mono (cxfsm_short hemp Sy.Fl hG (C := Cu) (cerr := cerr) rfl hY1
        J.indices ?_ (by positivity) hζ0 hζK11 (by linarith only [hCbox, hC30, hC40]) hhalf) ?_
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have : 0 ≤ ((Yn : ℝ) ^ ζ) ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) :=
          Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
        linarith only [this]
      · linarith only [hgb0, hgbN0]
    obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ :=
      csmp4_Jbox J.indices J.orderConnected J.lower J.upper hne
    by_cases hlong : ((Yn : ℝ) ^ ζ) ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) ≤ L
    swap
    · refine cxfsm_rep_mono (cxfsm_short hemp Sy.Fl hG (C := Cu) (cerr := cerr) rfl hY1
        J.indices ?_ (by positivity) hζ0 hζK11 (by linarith only [hCbox, hC30, hC40]) hhalf) ?_
      · have : (J.indices.card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
        linarith only [this, not_le.mp hlong]
      · linarith only [hgb0, hgbN0]
    have hA₀ : (Yn : ℝ) / 2 ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith only [hAY, hY0]
    have hDst1 : 1 ≤ csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε ((Yn : ℝ) ^ ζ)) :=
      Nat.mul_pos hBp (Nat.mul_pos (calgL0_pos _) (pow_pos (calgNβ_pos hβ0.ne') _))
    obtain ⟨bad', htr, hYnn, hw, hPLH⟩ := hgood _ hn
      (csmp4PPII P hP1 hlead S jstar υ Lstar hυ hL b (M : ℤ) (by exact_mod_cast hM)
        (m₁ - M, m₂ - M) _ hDst1) rfl rfl rfl (fun i => rfl) rfl (Anat : ℤ) L hA₀ hlong hLY
    have hrep := cxfsm_typeII_long hP hd hcode P hPI hP1 hlead S k hυ hL jstar Hyp hres b Q₀ hQ₀
      M m₁ m₂ Yn hM hm₁.1 hm₂.1 hm₁.2 hm₂.2 (N := (Yn : ℝ) ^ ζ) (ζ := ζ) (δ := δ) rfl hε hY1
      J.indices hJY Anat L hAY hLY hAL hsub hdiff hDst1 bad' htr hYnn hw hPLH read cellBad
      hread hδsp hsp hRmono hx₀Y hCR0 hCR hjjJ hJSY hTN hDstN hA1H hW0 hr₀ hQ2 hQN Jt hHJ hJU
      hJt2 hΛδ hwmY hζ0 hζK hτ hε1 hWdec hAm Jm hHm hJmU hJlo hJhi Sy hSy hTm
    refine cxfsm_rep_mono hrep ?_
    exact cnegU4_final_II hY1 rfl hCbox hC30 hC40 h2ζ hhalf

end GelfondSarnak.PisotNumeration
