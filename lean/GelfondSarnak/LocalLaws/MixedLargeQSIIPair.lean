import GelfondSarnak.LocalLaws.MixedLargeQSIILong

/-!
# Case Q, Type II: all intervals of a retained pair

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, Type II: for a
pair that passed the three tests, every interval `J ⊂ [Y, 2Y)` has a local representation:
short intervals (`#J ≤ Y^{1−c'} + 1`) by the empty data measure (`mixedQ_rep_empty`), long ones
by one long box (`mixedQII_long`, after `csmp4_Jbox`). Modelled on `mixedsII_pair`
(`MixedLargeSIIPair.lean`, case Z).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic Finset

open scoped ComplexConjugate

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-translation`, case Q, Type II: every interval `J` of `[Y, 2Y)` for a
retained pair; the error of `mixedQII_long` plus `(Y^{1−c'} + 1)/Y` (short intervals). -/
theorem mixedQII_pair {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {υ : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 20) {CA Lstar : ℝ} (hCA : 0 ≤ CA) (hL : 0 < Lstar + 1)
    (hL0 : 0 ≤ Lstar) (hS : MixedQZSmoothStatement)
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
    {N : ℝ} (hsc : MixedQScaleOK q ε N) (hQ2 : (2 : ℝ) < mixedQRadix q ε N)
    (θ α : ℝ) (D : Polynomial ℝ) (hD : D.natDegree ≤ k)
    (M Yn m₁ m₂ : ℕ) (hM : 1 ≤ M) (hY1 : 1 ≤ Yn) (hm₁ : M ≤ m₁) (hm₁' : m₁ < 2 * M)
    (hm₂ : M ≤ m₂) (hm₂' : m₂ < 2 * M)
    (hne : Nonempty (MixedQLab 2 (mixedQnO q P.natDegree Lstar ε N)
      (mixedQnZ q P.natDegree Lstar ε N)))
    (hfr : MixedFrameOK (mixedQFrame 2 q P.natDegree Lstar ε N hne) N (mixedQRadix q ε N : ℝ) ε
      0 CA (1 / 2) (Lstar + 1))
    (hroot : ∀ b : (mixedQFrame 2 q P.natDegree Lstar ε N hne).L,
      CUpRootTest P.natDegree (mixedQR0 q P.natDegree ε N) N υ
        (fun m => (P.leadingCoeff : ℝ) *
          ((![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ)
            ((mixedQFrame 2 q P.natDegree Lstar ε N hne).grp b) : ℝ) ^ P.natDegree *
            (mixedQFrame 2 q P.natDegree Lstar ε N hne).v b m)
        (fun _ : Fin 1 => (P.leadingCoeff : ℝ) *
          ((![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) 1 : ℝ) ^ P.natDegree /
          (mixedQTstar q P.natDegree ε N : ℝ)))
    {Ctr : ℝ} (hCtr : 0 ≤ Ctr) (htr : MixedQIITrans P.natDegree Ctr N ![(m₁ : ℤ), (m₂ : ℤ)])
    (hsl : mixedQIIFailAvg (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
        ![(m₁ : ℤ), (m₂ : ℤ)] ε N Yn ⌈N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)⌉₊
        (mixedQIIGd P.natDegree N Yn ![(m₁ : ℤ), (m₂ : ℤ)])
        (mixedQIIW P.natDegree N (mixedQD0 q P.natDegree ε N) ![(m₁ : ℤ), (m₂ : ℤ)]) ≤
      ((mixedQRadix q ε N : ℝ))⁻¹)
    (hNsm : N₀sm ≤ N)
    (Jz : ℕ) (hidx : MixedQIdxOK q P.natDegree Lstar ε N Jz)
    (hJz2 : (2 * (M : ℝ) * Yn) ^ P.natDegree * (Yn : ℝ) ^ (-(1 / 100 : ℝ)) <
      (mixedQRadix q ε N : ℝ) ^ (Jz + 1))
    -- sizes at the scale `N`
    (eB : (csmp4Bp P : ℝ) ≤ N) (hN4 : 4 ≤ N)
    (eCa : ((P.natDegree : ℝ) + 1) ^ 4 * Ca * 48 ^ P.natDegree ≤ N)
    (eBN : (csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ) ≤ N)
    -- mixed sizes
    {c' : ℝ}
    (eL : N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤ (Yn : ℝ) ^ (1 - c'))
    (ebadL : (Yn : ℝ) * N ^ (-(10 * (mixedK 1 (P.natDegree + 1) : ℝ))) < (Yn : ℝ) ^ (1 - c'))
    (ebud : N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
      (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N) ≤ N ^ (-2 : ℝ) * Yn)
    (eZ : N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
      (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N + 1 ≤ Yn)
    (ecov : CR * (2 * (2 * (M : ℝ) * Yn)) ^ P.natDegree < N ^ Lstar)
    (ex₀ : x₀ ≤ Yn)
    (J : SummationInterval (Yn : ℝ)) :
    MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) ε N k α Yn
      (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
          (fun _ _ => α) D (m₁ * y) *
        conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
          (fun _ _ => α) D (m₂ * y))) J.indices
      (Ctr * N ^ (-2 : ℝ) +
        2 * (mixedQIIGc hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) Lstar ε N Jz Yn m₁ m₂ : ℝ) / Yn +
        24 * (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) *
          N ^ (-mixedAstar P.natDegree) +
        2 * N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
          (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N) *
          (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * (Yn : ℝ) ^ (1 / 100 : ℝ) + 5) /
            Yn +
        1 / Yn + ((Yn : ℝ) ^ (1 - c') + 1) / Yn) := by
  have hY1r : (1 : ℝ) ≤ (Yn : ℝ) := by exact_mod_cast hY1
  have hY0 : 0 < (Yn : ℝ) := by linarith
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hQ0 : (0 : ℝ) < mixedQRadix q ε N := by linarith [hsc.Q_gt]
  have hCR3 : 0 ≤ 2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * (Yn : ℝ) ^ (1 / 100 : ℝ) + 5 := by
    positivity
  have hE1 : 0 ≤ Ctr * N ^ (-2 : ℝ) := mul_nonneg hCtr (by positivity)
  have hE2 : 0 ≤ 2 * (mixedQIIGc hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) Lstar ε N Jz Yn m₁ m₂ : ℝ) /
      (Yn : ℝ) := by positivity
  have hE3 : 0 ≤ 24 * (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) *
      N ^ (-mixedAstar P.natDegree) := by positivity
  have hE4 : 0 ≤ 2 * N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
      (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N) *
      (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * (Yn : ℝ) ^ (1 / 100 : ℝ) + 5) / (Yn : ℝ) := by
    positivity
  have hE5 : 0 ≤ 1 / (Yn : ℝ) := by positivity
  have hE6 : 0 ≤ ((Yn : ℝ) ^ (1 - c') + 1) / (Yn : ℝ) := by positivity
  -- short intervals
  have hshort : ((J.indices).card : ℝ) ≤ (Yn : ℝ) ^ (1 - c') + 1 →
      MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
          (mixedQCS υ hυ CA Lstar hCA hL)) ε N k α Yn
        (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
            (fun _ _ => α) D (m₁ * y) *
          conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
            (fun _ _ => α) D (m₂ * y))) J.indices
        (((Yn : ℝ) ^ (1 - c') + 1) / (Yn : ℝ)) := fun hcard => by
    have hA1 : (1 : ℝ) ≤ mixedAstar P.natDegree := by unfold mixedAstar; linarith
    have hρ : 0 < N ^ (-mixedAstar P.natDegree) := Real.rpow_pos_of_pos hN0 _
    have hρ4 : N ^ (-mixedAstar P.natDegree) ≤ 1 / 4 := by
      have h1 : N ^ (-mixedAstar P.natDegree) ≤ N ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg hA1)
      rw [Real.rpow_neg_one] at h1
      refine h1.trans ?_
      rw [one_div]; exact inv_anti₀ (by norm_num) hN4
    have hρN : (N ^ (-mixedAstar P.natDegree))⁻¹ ≤ 2 * N ^ mixedAstar P.natDegree := by
      rw [Real.rpow_neg hN0.le, inv_inv]
      have : 0 ≤ N ^ mixedAstar P.natDegree := by positivity
      linarith
    have hG : ∀ n, ‖mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
            (fun _ _ => α) D (m₁ * n) *
          conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
            (fun _ _ => α) D (m₂ * n))‖ ≤ 1 := by
      intro n; simp only [mixedPhase]
      rw [norm_mul, Complex.norm_conj, eR_eq_e, eR_eq_e, GelfondSarnak.norm_e,
        GelfondSarnak.norm_e, mul_one]
    refine mixedQ_rep_mono (mixedQ_rep_empty (mixedQFrame 2 q P.natDegree Lstar ε N hne) hfr
      (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) _ (mixedQGz_smooth (sh := mixedQShapeOf P.natDegree hP1 q hq 2
        (Or.inr rfl) (mixedQCS υ hυ CA Lstar hCA hL)) θ ε N hS hρ hρ4 hρN) hY0 hG) ?_
    exact div_le_div_of_nonneg_right hcard hY0.le
  by_cases hne' : J.indices.Nonempty
  swap
  · refine mixedQ_rep_mono (hshort ?_) ?_
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne', Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ (Yn : ℝ) ^ (1 - c') := Real.rpow_nonneg hY0.le _
      linarith
    · linarith
  obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ :=
    csmp4_Jbox J.indices J.orderConnected J.lower J.upper hne'
  by_cases hlong : (Yn : ℝ) ^ (1 - c') ≤ L
  swap
  · refine mixedQ_rep_mono (hshort ?_) ?_
    · have : ((J.indices).card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
      linarith [not_le.mp hlong]
    · linarith
  have hrep := mixedQII_long hP hP1 hlead hq k hυ hCA hL hL0 hS hSM hCa hRmono hCR0 hCR hε hε1 hεs
    hsc hQ2 θ α D hD M Yn m₁ m₂ hM hY1 hm₁ hm₁' hm₂ hm₂' hne hfr hroot htr hsl hNsm Jz hidx hJz2
    eB hN4 eCa eBN eL ebadL ebud eZ ecov ex₀ J.indices J.lower J.upper Anat L hAY hLY hAL hsub
    hdiff hlong
  refine mixedQ_rep_mono hrep ?_
  linarith

end GelfondSarnak.LocalLaws
