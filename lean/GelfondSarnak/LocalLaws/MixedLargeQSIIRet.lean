import GelfondSarnak.LocalLaws.MixedLargeQSIIGBY
import GelfondSarnak.LocalLaws.MixedLargeQS2

/-!
# Case Q, Type II: a retained pair at the scale `Y`

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, Type II: for a
pair that passed the three tests, every interval has a local representation with error
`C₀ Y^{-ζ ε} + 2 G(m₁, m₂)/Y` (`mixedQII_pair` with the size conditions of
`mixedQ_sizes_bud` and the error bound `mixedQII_E0`), `N = Y^{ζ₂}`, `c' = ζ₂ K`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic Finset

open scoped ComplexConjugate

set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Q, Type II: all intervals of a
retained pair, with the parameters of `MixedSamplingTypeIIQ`. -/
theorem mixedQII_retained {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (k : ℕ)
    {N₀sm : ℝ} (hSM : MixedQSmB P.natDegree (mixedK 1 (P.natDegree + 1)) N₀sm)
    {Ca x₀ CR : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 20000) (hεs : ((P.natDegree : ℝ) + 2) * ε ≤ 1)
    {N : ℝ} (M Yn : ℕ) (hM : 1 ≤ M) (hY1 : 1 ≤ Yn)
    (hNY : N = (Yn : ℝ) ^ mixedQZeta2 P.natDegree)
    (hsc : MixedQScaleOK q ε N) (hQ2 : (2 : ℝ) < mixedQRadix q ε N)
    (hBpN : (csmp4Bp P : ℝ) ≤ N) (hN100 : 100 ≤ N)
    (eCa : ((P.natDegree : ℝ) + 1) ^ 4 * Ca * 48 ^ P.natDegree ≤ N)
    (eBA : (csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ) ≤ N) (hNsm : N₀sm ≤ N)
    (hev : 4 * (Yn : ℝ) ^ (mixedQZeta2 P.natDegree * ((mixedK 1 (P.natDegree + 1) : ℝ) +
      P.natDegree + 6 + (mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)) ≤ (Yn : ℝ) ^ (1 / 4 : ℝ))
    (ecov : CR * (2 * (2 * (M : ℝ) * Yn)) ^ P.natDegree < N ^ mixedQLstar P.natDegree)
    (ex₀ : x₀ ≤ Yn)
    (hne : Nonempty (MixedQLab 2 (mixedQnO q P.natDegree (mixedQLstar P.natDegree) ε N)
      (mixedQnZ q P.natDegree (mixedQLstar P.natDegree) ε N)))
    (hfr : MixedFrameOK (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne) N
      (mixedQRadix q ε N : ℝ) ε 0 (mixedQCA P.natDegree hP1 q hq) (1 / 2)
      (mixedQLstar P.natDegree + 1))
    (Jz : ℕ) (hidx : MixedQIdxOK q P.natDegree (mixedQLstar P.natDegree) ε N Jz)
    (hJz2 : (2 * (M : ℝ) * Yn) ^ P.natDegree * (Yn : ℝ) ^ (-(1 / 100 : ℝ)) <
      (mixedQRadix q ε N : ℝ) ^ (Jz + 1))
    (θ α : ℝ) (D : Polynomial ℝ) (hD : D.natDegree ≤ k)
    (m₁ m₂ : ℕ) (hm₁ : m₁ ∈ Finset.Ico M (2 * M)) (hm₂ : m₂ ∈ Finset.Ico M (2 * M))
    {Ctr : ℝ} (hCtr : 0 ≤ Ctr) (htr : MixedQIITrans P.natDegree Ctr N ![(m₁ : ℤ), (m₂ : ℤ)])
    (hroot : ∀ (i : Fin 2)
      (b : (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).L),
      CUpRootTest P.natDegree (mixedQR0 q P.natDegree ε N) N (mixedQUps P.natDegree)
        (fun m => (P.leadingCoeff : ℝ) * ((![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) i : ℝ) ^
          P.natDegree * (mixedQFrame 2 q P.natDegree (mixedQLstar P.natDegree) ε N hne).v b m)
        (fun _ : Fin 1 => (P.leadingCoeff : ℝ) *
          ((![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) 1 : ℝ) ^ P.natDegree /
          (mixedQTstar q P.natDegree ε N : ℝ)))
    (hsl : mixedQIIFailAvg (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
        (mixedQCSq P.natDegree hP1 q hq)) P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
        ![(m₁ : ℤ), (m₂ : ℤ)] ε N Yn ⌈N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)⌉₊
        (mixedQIIGd P.natDegree N Yn ![(m₁ : ℤ), (m₂ : ℤ)])
        (mixedQIIW P.natDegree N (mixedQD0 q P.natDegree ε N) ![(m₁ : ℤ), (m₂ : ℤ)]) ≤
      ((mixedQRadix q ε N : ℝ))⁻¹)
    (J : SummationInterval (Yn : ℝ)) :
    MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
        (mixedQCSq P.natDegree hP1 q hq)) ε N k α Yn
      (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
          (fun _ _ => α) D (m₁ * y) *
        conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
          (fun _ _ => α) D (m₂ * y))) J.indices
      ((Ctr + 24 + 2 * (2 * CR * 3 ^ P.natDegree + 5) + 3) *
          (Yn : ℝ) ^ (-(mixedQZeta2 P.natDegree * ε)) +
        2 * (mixedQIIGc hP1 hq (mixedQCSq P.natDegree hP1 q hq) (mixedQLstar P.natDegree) ε N
          Jz Yn m₁ m₂ : ℝ) / Yn) := by
  obtain ⟨hζ0, hζK, -, hζ2, -, -, -, -, -⟩ := mixedQII_params hP1
  have hY1r : (1 : ℝ) ≤ Yn := by exact_mod_cast hY1
  have hY0 : (0 : ℝ) < Yn := by linarith
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hQ1 : (1 : ℝ) < mixedQRadix q ε N := hsc.Q_gt
  have hQle : (mixedQRadix q ε N : ℝ) ≤ N ^ ε := mixedQ_radix_le hq hε hN1.le
  have hQN : (mixedQRadix q ε N : ℝ) ≤ N := hQle.trans (by
    calc N ^ ε ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ = N := Real.rpow_one N)
  have hK0 : (0 : ℝ) ≤ (mixedK 1 (P.natDegree + 1) : ℝ) := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
  have hC0 : 0 ≤ 2 * CR * 3 ^ P.natDegree := by positivity
  obtain ⟨eL, -, ebud, eZ, eT4⟩ := mixedQ_sizes_bud (P.natDegree : ℝ) hY1r hNY hζ0 hζK hζ2 hs0
    hK0 (by positivity) hev hQN hQ1.le hC0
  -- `Y N^{-10K} < Y^{1-c'}`
  have hY1s : (1 : ℝ) < Yn := by
    by_contra h
    have hY : (Yn : ℝ) = 1 := le_antisymm (not_lt.mp h) hY1r
    rw [hY, Real.one_rpow] at hNY
    linarith
  have ebadL : (Yn : ℝ) * N ^ (-(10 * (mixedK 1 (P.natDegree + 1) : ℝ))) <
      (Yn : ℝ) ^ (1 - mixedQZeta2 P.natDegree * (mixedK 1 (P.natDegree + 1) : ℝ)) := by
    rw [hNY, ← Real.rpow_mul hY0.le]
    have e : (Yn : ℝ) * (Yn : ℝ) ^ (mixedQZeta2 P.natDegree *
        -(10 * (mixedK 1 (P.natDegree + 1) : ℝ))) = (Yn : ℝ) ^ (1 + mixedQZeta2 P.natDegree *
        -(10 * (mixedK 1 (P.natDegree + 1) : ℝ))) := by
      rw [Real.rpow_add hY0, Real.rpow_one]
    rw [e]
    apply Real.rpow_lt_rpow_of_exponent_lt hY1s
    have hK1 : (1 : ℝ) ≤ mixedK 1 (P.natDegree + 1) := by linarith [mixedQ_K_ge P.natDegree]
    nlinarith
  have hL0 : 0 ≤ mixedQLstar P.natDegree := by linarith [mixedQLstar_ge5 P.natDegree]
  have hrep := mixedQII_pair hP hP1 hlead hq k (mixedQUps_spec hP1)
    (mixedQCA_nonneg P.natDegree hP1 q hq) (mixedQLstar_pos P.natDegree) hL0 mixedQZSmooth_holds
    hSM hCa hRmono hCR0 hCR hε hε1 hεs hsc hQ2 θ α D hD M Yn m₁ m₂ hM hY1
    (Finset.mem_Ico.mp hm₁).1 (Finset.mem_Ico.mp hm₁).2 (Finset.mem_Ico.mp hm₂).1
    (Finset.mem_Ico.mp hm₂).2 hne hfr (fun b => hroot _ b) hCtr htr hsl hNsm Jz hidx hJz2
    hBpN (by linarith) eCa eBA eL ebadL ebud eZ ecov ex₀ J
  refine mixedQ_rep_mono hrep ?_
  have hE0 := mixedQII_E0 (P.natDegree : ℝ) hY1r hNY hζ0 hζ2 hε (by linarith) hQN
    (show mixedQZeta2 P.natDegree * ε ≤ mixedQZeta2 P.natDegree *
      (mixedK 1 (P.natDegree + 1) : ℝ) by
        have : ε ≤ (mixedK 1 (P.natDegree + 1) : ℝ) := by linarith [mixedQ_K_ge P.natDegree]
        exact mul_le_mul_of_nonneg_left this hζ0.le)
    hCtr (show (P.natDegree : ℝ) + 5 ≤ mixedAstar P.natDegree by unfold mixedAstar; linarith)
    eT4 (by linarith)
  have e2 : ∀ (A B C : ℝ), 2 * A * B * C / (Yn : ℝ) = 2 * (A * B * C / Yn) := fun A B C => by
    ring
  have hG : (mixedQIIGc hP1 hq (mixedQCSq P.natDegree hP1 q hq) (mixedQLstar P.natDegree) ε N
      Jz Yn m₁ m₂ : ℝ) = (mixedQIIGc hP1 hq (mixedQCS (mixedQUps P.natDegree)
        (mixedQUps_spec hP1) (mixedQCA P.natDegree hP1 q hq) (mixedQLstar P.natDegree)
        (mixedQCA_nonneg P.natDegree hP1 q hq) (mixedQLstar_pos P.natDegree))
      (mixedQLstar P.natDegree) ε N Jz Yn m₁ m₂ : ℝ) := rfl
  rw [e2, hG]
  linarith

end GelfondSarnak.LocalLaws
