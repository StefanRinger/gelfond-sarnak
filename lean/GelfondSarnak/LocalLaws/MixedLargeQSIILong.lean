import GelfondSarnak.LocalLaws.MixedLargeQSIIGB
import GelfondSarnak.LocalLaws.MixedLargeQSTypeIA

/-!
# Case Q, Type II: one long box of a retained pair

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation` with `cllt:mixed-tests`,
case Q, Type II: for a pair `(m₁, m₂)` that passed the translation count, the root test and the
averaged slope test, a long box `[A₀, A₀ + L)` of an interval `J ⊂ [Y, 2Y)` (at most one point
of `J` outside the box) has a local representation of `f(m₁ y) conj f(m₂ y)`. The grid-bad
points are bounded by the count `G(m₁, m₂)` over all of `[Y, 2Y)` of points where `P(m₁ y)` or
`P(m₂ y)` is grid-bad for the single copy (summed over the pairs in `MixedLargeQSIIGB`). This
is the deviation from the Type I box (where the count is done per box): in Type II the
multipliers are large and the grid-bad count is only good on average over the pairs, as in the
proof of `c:ostrowski-sampling`, Type II.

Modelled on the Type I long box (`mixedQ_typeI_long`) and on `PisotNumeration.COst` Type II
(`COstSTypeII*`).

* `MixedQIITrans`: the translation body of a good pair (from `mixedQ_typeII_translation`);
* `mixedQIIGd`: the row-independent points of `[Y, 2Y)` (the set of the averaged slope test);
* `mixedQIIGc`: the count `G(m₁, m₂)`;
* `mixedQII_long`: the long box.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open scoped ComplexConjugate

/-- The translation body of `mixedQ_typeII_translation` (`r = 1`, budget constant `1`) for a
good pair with multipliers `mm`. -/
def MixedQIITrans (s : ℕ) (C N : ℝ) (mm : Fin 2 → ℤ) : Prop :=
  ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ), N ^ ((mixedK 1 (s + 1) : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
  ∀ U T Bp D₀ : ℕ, N ^ ((mixedK 1 (s + 1) : ℝ) ^ 11) ≤ U → 1 ≤ T → (Bp : ℝ) ≤ N ^ 2 →
    (T : ℝ) ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * 1 + (s + 1) + 3 : ℕ) : ℝ) →
    N ^ (mixedK 1 (s + 1) : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) ≤
      1 * N ^ (-2 : ℝ) * Y →
  ∃ bad : Finset ℤ,
    (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
      Y * N ^ (-(10 * (mixedK 1 (s + 1) : ℝ))) ∧
    (∀ n' < L, A₀ + n' ∉ bad →
      CSampRowIndep 2 1 (s + 1) (Finset.Icc 1 s) (costsAlpha mixedZeckA) mm N
        (mixedK 1 (s + 1)) ((A₀ + n' : ℤ) : ℝ)) ∧
    ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
          ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
            csampLocalMean U ⌊N ^ 2⌋₊ T (Bp * D₀)
              (fun u => mixedsW 2 (s + 1) (Finset.Icc 1 s) 1 N D₀ (costsAlpha mixedZeckA)
                mm ((A₀ + n' : ℤ) : ℝ) u) F (A₀ + n')‖ ≤
          C * N ^ (-2 : ℝ) ∧
      Y⁻¹ * ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
        cupRealMean U (fun u => mixedsW 2 (s + 1) (Finset.Icc 1 s) 1 N D₀
          (costsAlpha mixedZeckA) mm ((A₀ + n' : ℤ) : ℝ) u) ≤ 2

open Classical in
/-- The row-independent points of `[Y, 2Y)` for the multipliers `mm` (the set of the averaged
slope test; it does not depend on the interval `J`). -/
def mixedQIIGd (s : ℕ) (N : ℝ) (Yn : ℕ) (mm : Fin 2 → ℤ) : Finset ℤ :=
  (Finset.Ico (Yn : ℤ) (2 * Yn)).filter (fun y => CSampRowIndep 2 1 (s + 1) (Finset.Icc 1 s)
    (costsAlpha mixedZeckA) mm N (mixedK 1 (s + 1)) (y : ℝ))

open Classical in
theorem mixedQIIGd_sub (s : ℕ) (N : ℝ) (Yn : ℕ) (mm : Fin 2 → ℤ) :
    mixedQIIGd s N Yn mm ⊆ Finset.Ico (Yn : ℤ) (2 * Yn) := Finset.filter_subset _ _

open Classical in
/-- The count `G(m₁, m₂)` of the points `y ∈ [Y, 2Y)` at which `P(m₁ y)` or `P(m₂ y)` is
grid-bad for the single copy. -/
def mixedQIIGc {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree) {q : ℕ} (hq : 2 ≤ q)
    (cs : MixedShapeConsts) (Lstar ε N : ℝ) (Jz Yn m₁ m₂ : ℕ) : ℕ :=
  ((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
    mixedQIIGB1 hP1 hq cs Lstar ε N Jz ((m₁ * y : ℕ) : ℤ) ∨
    mixedQIIGB1 hP1 hq cs Lstar ε N Jz ((m₂ * y : ℕ) : ℤ))).card

/-- The values `![m₁, m₂]` of the multipliers lie in `[M, 2M)`. -/
theorem mixedQII_mm_bounds {M m₁ m₂ : ℕ} (hm₁ : M ≤ m₁) (hm₁' : m₁ < 2 * M) (hm₂ : M ≤ m₂)
    (hm₂' : m₂ < 2 * M) (i : Fin 2) :
    (M : ℝ) ≤ ((![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) i : ℝ) ∧
      ((![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) i : ℝ) < 2 * M := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Int.cast_natCast]
    exact ⟨by exact_mod_cast hm₁, by exact_mod_cast hm₁'⟩
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_natCast]
    exact ⟨by exact_mod_cast hm₂, by exact_mod_cast hm₂'⟩

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Q, Type II: one long box
`[A₀, A₀ + L)` (`L ≥ Y^{1−c'}`) of an interval `J ⊂ [Y, 2Y)` with at most one point of `J`
outside the box, for a pair `(m₁, m₂)` (`M ≤ m_i < 2M`) that passed the translation count, the
root test and the averaged slope test. The error is
`C_t N^{-2} + 2 G(m₁, m₂)/Y + 24 Q N^{s+3−A_*} + 2 N^K Z_b (2 C_R 3^s Q Y^{1/100} + 5)/Y + 1/Y`
(translation, grid readings, smoothed lower functions, high words, the dropped point),
`Z_b = N² + N · N^{s+2} (N^{K^{11}} + 1) N`, `X = 2MY`. -/
theorem mixedQII_long {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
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
    {Ctr : ℝ} (htr : MixedQIITrans P.natDegree Ctr N ![(m₁ : ℤ), (m₂ : ℤ)])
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
    -- the box
    (J : Finset ℕ) (hJl : ∀ n ∈ J, (Yn : ℝ) ≤ n) (hJu : ∀ n ∈ J, (n : ℝ) < 2 * Yn)
    (Anat L : ℕ) (hAY : (Yn : ℝ) ≤ Anat) (hLY : (L : ℝ) ≤ Yn)
    (hAL : (Anat : ℝ) + L ≤ 2 * Yn + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hlong : (Yn : ℝ) ^ (1 - c') ≤ L) :
    MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) ε N k α Yn
      (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
          (fun _ _ => α) D (m₁ * y) *
        conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
          (fun _ _ => α) D (m₂ * y))) J
      (Ctr * N ^ (-2 : ℝ) +
        2 * (mixedQIIGc hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) Lstar ε N Jz Yn m₁ m₂ : ℝ) / Yn +
        24 * (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) *
          N ^ (-mixedAstar P.natDegree) +
        2 * N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
          (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N) *
          (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * (Yn : ℝ) ^ (1 / 100 : ℝ) + 5) /
            Yn +
        1 / Yn) := by
  set Y : ℝ := (Yn : ℝ) with hYd
  set X : ℝ := 2 * (M : ℝ) * Yn with hXd
  set mm : Fin 2 → ℤ := ![(m₁ : ℤ), (m₂ : ℤ)] with hmmd
  -- basic facts
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hY1r : (1 : ℝ) ≤ Y := by rw [hYd]; exact_mod_cast hY1
  have hY0 : 0 < Y := by linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hQ1 : (1 : ℝ) < mixedQRadix q ε N := hsc.Q_gt
  have hQle : (mixedQRadix q ε N : ℝ) ≤ N ^ ε := mixedQ_radix_le hq hε hN1.le
  have hB1 : (1 : ℝ) ≤ csmp4Bp P := by exact_mod_cast csmp4Bp_pos P
  have hX0 : 0 < X := by positivity
  have hmmb := mixedQII_mm_bounds hm₁ hm₁' hm₂ hm₂'
  have hmm : ∀ i, mm i ≠ 0 := by
    intro i h
    have h1 : (M : ℝ) ≤ (mm i : ℝ) := (hmmb i).1
    rw [h] at h1
    simp at h1
    linarith
  -- `T ≤ N`
  have hT1 : 1 ≤ mixedQT q ε N := (mixedQ_T_le hQ2.le).1
  have hTN : (mixedQT q ε N : ℝ) ≤ N := by
    have h1 := (mixedQ_T_le (Q := (mixedQRadix q ε N : ℝ)) hQ2.le).2
    calc (mixedQT q ε N : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ (10001 : ℝ) := h1
      _ ≤ (N ^ ε) ^ (10001 : ℝ) := Real.rpow_le_rpow (by positivity) hQle (by norm_num)
      _ = N ^ (ε * 10001) := by rw [← Real.rpow_mul hN0.le]
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by nlinarith)
      _ = N := Real.rpow_one N
  -- `D_0 ≤ M_b ≤ N^{s+2}`
  have hQs : (mixedQRadix q ε N : ℝ) ^ (P.natDegree + 2) ≤ N := by
    calc (mixedQRadix q ε N : ℝ) ^ (P.natDegree + 2) ≤ (N ^ ε) ^ (P.natDegree + 2) :=
          pow_le_pow_left₀ (by positivity) hQle _
      _ = N ^ (((P.natDegree : ℝ) + 2) * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le hεs
      _ = N := Real.rpow_one N
  have hMb : (mixedQMb q P.natDegree ε N : ℝ) ≤ N ^ ((P.natDegree : ℝ) + 2) := by
    refine (mixedQ_Mb_le hε hsc).trans ?_
    have e : N ^ ((P.natDegree : ℝ) + 2) = N * N ^ ((P.natDegree : ℝ) + 1) := by
      rw [show (P.natDegree : ℝ) + 2 = 1 + ((P.natDegree : ℝ) + 1) by ring, Real.rpow_add hN0,
        Real.rpow_one]
    rw [e]; exact mul_le_mul_of_nonneg_right hQs (by positivity)
  have hD0 : (mixedQD0 q P.natDegree ε N : ℝ) ≤ N ^ ((P.natDegree : ℝ) + 2) :=
    (mixedQ_D0_le_Mb hε hsc).trans hMb
  have hD1 : 1 ≤ mixedQD0 q P.natDegree ε N := mixedQD0_pos (by omega) _ _ _
  have hD0' : (mixedQD0 q P.natDegree ε N : ℝ) ≤
      N ^ ((2 * 1 + (P.natDegree + 1) + 3 : ℕ) : ℝ) :=
    hD0.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith))
  have hBpN2 : (csmp4Bp P : ℝ) ≤ N ^ 2 := eB.trans (by nlinarith)
  -- `U`
  set K := mixedK 1 (P.natDegree + 1) with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < mixedK 1 (P.natDegree + 1) := by unfold mixedK; positivity
    exact_mod_cast this
  have hK3 : 3 ≤ K := by
    have := mixedQ_K_arc P.natDegree
    have h1 : 1 ≤ (P.natDegree + 1) ^ 6 * 4 ^ P.natDegree :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  set U : ℕ := ⌈N ^ ((K : ℝ) ^ 11)⌉₊ with hU
  have hUge : N ^ ((K : ℝ) ^ 11) ≤ U := Nat.le_ceil _
  have hUle : (U : ℝ) ≤ N ^ ((K : ℝ) ^ 11) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hNK1 : 1 ≤ N ^ ((K : ℝ) ^ 11) := Real.one_le_rpow hN1.le (by positivity)
  have hU1 : 1 ≤ U := by exact_mod_cast hNK1.trans hUge
  -- the long box
  have hLK : N ^ ((K : ℝ) ^ 11) ≤ L := eL.trans hlong
  -- the translation
  set Zb : ℝ := N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) * (N ^ ((K : ℝ) ^ 11) + 1) * N
    with hZb
  have hBDUT : ((csmp4Bp P * mixedQD0 q P.natDegree ε N : ℕ) : ℝ) * U * mixedQT q ε N ≤
      N * N ^ ((P.natDegree : ℝ) + 2) * (N ^ ((K : ℝ) ^ 11) + 1) * N := by
    push_cast
    have h1 : (csmp4Bp P : ℝ) * mixedQD0 q P.natDegree ε N ≤ N * N ^ ((P.natDegree : ℝ) + 2) :=
      mul_le_mul eB hD0 (by positivity) hN0.le
    have h2 := mul_le_mul h1 hUle (by positivity) (by positivity)
    exact mul_le_mul h2 hTN (by positivity) (by positivity)
  have hbud : N ^ (K : ℝ) * (N ^ 2 + ((csmp4Bp P * mixedQD0 q P.natDegree ε N : ℕ) : ℝ) * U *
      mixedQT q ε N) ≤ 1 * N ^ (-2 : ℝ) * Y := by
    rw [one_mul]
    refine le_trans ?_ ebud
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hBDUT) (by positivity)
  obtain ⟨bad, hbadc, hind, htrF⟩ := htr Y (Anat : ℤ) L hLK hLY U (mixedQT q ε N)
    (csmp4Bp P) (mixedQD0 q P.natDegree ε N) hUge hT1 hBpN2 hTN hD1 hD0' hbud
  have hmass := (htrF (fun _ => 0) (fun _ => by simp)).2
  -- the box lies in `[Y, 2Y)`
  have hbox : ∀ n < L, Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) ∧ (((Anat : ℤ) + n : ℤ) : ℝ) < 2 * Y := by
    intro n hn
    have hmem : ((Anat : ℤ) + n).toNat ∈ J :=
      hsub (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))
    have hc : ((((Anat : ℤ) + n).toNat : ℕ) : ℝ) = (((Anat : ℤ) + n : ℤ) : ℝ) := by
      have : ((Anat : ℤ) + n).toNat = Anat + n := by omega
      rw [this]; push_cast; ring
    have h1 := hJl _ hmem
    have h2 := hJu _ hmem
    rw [hc] at h1 h2
    exact ⟨h1, h2⟩
  have hboxN : ∀ n < L, Yn ≤ Anat + n ∧ Anat + n < 2 * Yn := by
    intro n hn
    obtain ⟨h1, h2⟩ := hbox n hn
    have e : (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) := by push_cast; ring
    rw [e, hYd] at h1 h2
    constructor
    · exact_mod_cast h1
    · have : ((Anat + n : ℕ) : ℝ) < ((2 * Yn : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
      exact_mod_cast this
  -- the tests of case Q
  have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans (hCa 0 (Nat.zero_le _))
  have hZz : ((P.natDegree : ℝ) + 1) ^ 4 * (Ca * 48 ^ P.natDegree * 1 ^ P.natDegree * 1 * 1 *
        N ^ (1 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ))) ≤
      N ^ (-(2 * mixedAstar P.natDegree)) := by
    rw [one_pow, mul_one, mul_one, mul_one]
    set E := N ^ (1 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ)) with hE
    have hE0 : 0 ≤ E := by positivity
    calc ((P.natDegree : ℝ) + 1) ^ 4 * (Ca * 48 ^ P.natDegree * E)
        = (((P.natDegree : ℝ) + 1) ^ 4 * Ca * 48 ^ P.natDegree) * E := by ring
      _ ≤ N * E := mul_le_mul_of_nonneg_right eCa hE0
      _ = N ^ (2 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ)) := by
          rw [hE, show (2 : ℝ) - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ) =
            1 + (1 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ)) by ring, Real.rpow_add hN0,
            Real.rpow_one]
      _ ≤ N ^ (-(2 * mixedAstar P.natDegree)) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1.le
          unfold mixedAstar; push_cast; linarith
  have hJgsub : csmp3Jg (Anat : ℤ) L bad ⊆ mixedQIIGd P.natDegree N Yn mm := by
    intro y hy
    obtain ⟨n, hn, hnb, rfl⟩ := csmp3Jg_mem hy
    unfold mixedQIIGd
    rw [Finset.mem_filter, Finset.mem_Ico]
    obtain ⟨h1, h2⟩ := hboxN n hn
    refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, hind n hn hnb⟩
  have hsl' := (mixedQIIFailAvg_mono (sh := mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
      (mixedQCS υ hυ CA Lstar hCA hL)) (P := P) (B₀ := csmp4Bp P)
      (D₀ := mixedQD0 q P.natDegree ε N) (mm := mm) (ε := ε) (N := N) hY0.le U hJgsub
      (mixedQIIW_nonneg hN0 _ mm)).trans hsl
  have hB2' : ((csmp4Bp P * 1 : ℕ) : ℝ) ≤ N ^ 2 := by rw [mul_one]; exact hBpN2
  have hHyp := mixedQ_hyp_typeII hP hP1 hq hυ hCA hL hY1r hε hsc mm hmm hne hroot
    (Anat : ℤ) L bad U hmass hCa hTN hB2' hZz hsl'
  -- the data and the readings
  set pp := mixedQPP hP1 hq 2 (Or.inr rfl) (mixedQCS υ hυ CA Lstar hCA hL) ε N mm hmm with hpp
  have hppb : ∀ i, (M : ℝ) ≤ (pp.mm i : ℝ) ∧ (pp.mm i : ℝ) < 2 * M := fun i => hmmb i
  have hzx : ∀ i (z : ℤ), (Anat : ℤ) ≤ z → x₀ ≤ (pp.mm i : ℝ) * z ∧ 1 ≤ (pp.mm i : ℝ) * z := by
    intro i z hz
    have hzr : Y ≤ (z : ℝ) := hAY.trans (by exact_mod_cast hz)
    have h1 := (hppb i).1
    constructor <;> nlinarith
  have hVR0 : ∀ i (z : ℤ), (Anat : ℤ) ≤ z → 0 ≤ mixedQVR pp i z := by
    intro i z hz
    rw [mixedQVR_eq_R]
    exact (hRmono _ _ (hzx i z hz).1 le_rfl).1
  have hVNall : ∀ i (z : ℤ), (Anat : ℤ) ≤ z → ((mixedQVN pp i z : ℕ) : ℝ) = mixedQVR pp i z :=
    fun i z hz => mixedQ_VN_eq pp hP i z (hVR0 i z hz)
  have hVRle : ∀ i (z : ℤ), (Anat : ℤ) ≤ z →
      mixedQVR pp i z ≤ CR * ((pp.mm i : ℝ) * z) ^ P.natDegree := by
    intro i z hz
    rw [mixedQVR_eq_R]
    exact (le_abs_self _).trans (hCR _ (hzx i z hz).2)
  have hVN : ∀ n < L, ∀ i, ((mixedQVN pp i ((Anat : ℤ) + n) : ℕ) : ℝ) =
      mixedQVR pp i (((Anat : ℤ) + n : ℤ) : ℝ) :=
    fun n _ i => hVNall i _ (by omega)
  have hJtop : N ^ Lstar ≤ (mixedQRadix q ε N : ℝ) ^ mixedQJtop q Lstar ε N :=
    mixedQ_pow_exp_ge hε hL0 hsc
  have hcov : ∀ n < L, ∀ i, ((mixedQVN pp i ((Anat : ℤ) + n) : ℕ) : ℤ) <
      (mixedQRadix q ε N : ℤ) ^ mixedQJtop q Lstar ε N := by
    intro n hn i
    have hz := hbox n hn
    have h1 := hVRle i ((Anat : ℤ) + n) (by omega)
    rw [← hVNall i _ (by omega)] at h1
    have hz0 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by linarith [hz.1]
    have hm0 : (0 : ℝ) ≤ (pp.mm i : ℝ) := by linarith [(hppb i).1]
    have h2 : (pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) ≤ 2 * X := by
      rw [hXd]
      have := mul_le_mul (hppb i).2.le hz.2.le hz0 (by positivity)
      rw [hYd] at this
      linarith
    have h3 : CR * ((pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ)) ^ P.natDegree ≤
        CR * (2 * X) ^ P.natDegree :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) hCR0
    have h4 : ((mixedQVN pp i ((Anat : ℤ) + n) : ℕ) : ℝ) <
        (mixedQRadix q ε N : ℝ) ^ mixedQJtop q Lstar ε N := by
      linarith
    exact_mod_cast h4
  -- the window `J_z`
  have hHz1 : 1 ≤ mixedQHz q P.natDegree ε N := hidx.hHz1
  have hJz1' : 1 ≤ Jz := hHz1.trans hidx.hHJ
  -- the smoothing radius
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
  -- the step bound `Z`
  set Z : ℕ := ⌊N ^ 2⌋₊ + csmp4Bp P * mixedQD0 q P.natDegree ε N * U * mixedQT q ε N with hZd
  have hZ : ∀ u : ℕ, u ≤ U → ∀ x : ℕ, x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, t ≤ mixedQT q ε N →
      x + pp.B₀ * pp.D₀ * u * t ≤ Z := by
    intro u hu x hx t ht
    show x + csmp4Bp P * mixedQD0 q P.natDegree ε N * u * t ≤ Z
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (csmp4Bp P * mixedQD0 q P.natDegree ε N) hu) ht
    omega
  have hZb' : (Z : ℝ) ≤ Zb := by
    have h1 := hBDUT
    push_cast at h1
    have h2 : (⌊N ^ 2⌋₊ : ℝ) ≤ N ^ 2 := Nat.floor_le (by positivity)
    rw [hZd]; push_cast
    rw [hZb]; linarith
  -- the summands
  set G : ℕ → ℂ := fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
      (fun _ _ => α) D (m₁ * y) *
    conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
      (fun _ _ => α) D (m₂ * y)) with hGd
  have hG : ∀ n, ‖G n‖ ≤ 1 := by
    intro n; simp only [hGd, mixedPhase]
    rw [norm_mul, Complex.norm_conj, eR_eq_e, eR_eq_e, GelfondSarnak.norm_e,
      GelfondSarnak.norm_e, mul_one]
  have hA1n : 1 ≤ Anat := by
    have : (1 : ℝ) ≤ Anat := hY1r.trans hAY
    exact_mod_cast this
  have hGact : ∀ n < L, G ((Anat : ℤ) + n).toNat = mixedQAct pp θ α D ((Anat : ℤ) + n) := by
    intro n _
    have e1 : ((Anat : ℤ) + n).toNat = Anat + n := by omega
    rw [e1]
    have hy1 : 1 ≤ m₁ * (Anat + n) := Nat.one_le_iff_ne_zero.mpr (by
      have : 1 ≤ m₁ := hM.trans hm₁
      positivity)
    have hy2 : 1 ≤ m₂ * (Anat + n) := Nat.one_le_iff_ne_zero.mpr (by
      have : 1 ≤ m₂ := hM.trans hm₂
      positivity)
    have h := mixedQ_act_typeII hP pp rfl rfl rfl θ α D m₁ m₂ rfl rfl (Anat + n) hy1 hy2
    refine h.trans ?_
    congr 1
  have hWmax : ∀ (y u : ℤ), mixedQIIW P.natDegree N (mixedQD0 q P.natDegree ε N) mm y u ≤
      N ^ (K : ℝ) := fun y u =>
    mixedsW_le (by norm_num) 1 (P.natDegree + 1) (Finset.Icc 1 P.natDegree) le_rfl hN1.le _ _ _
      (y : ℝ) u
  have hrep := mixedQ_box_rep pp θ α D k hD hY0 Jz hidx hne hfr (Anat : ℤ) (by positivity) L bad
    U (mixedQIIW P.natDegree N (mixedQD0 q P.natDegree ε N) mm) (mixedQIIW_nonneg hN0 _ mm)
    hWmax hHyp (fun F hF => (htrF F hF).1) hS hρ hρ4 hρN hVN hcov Z hZ G hG hGact
  have hrep2 := mixedQ_rep_add hrep hY0 hG hsub
  refine mixedQ_rep_mono hrep2 ?_
  -- the grid-bad count
  have hgb : (((Finset.range L).filter (fun n : ℕ =>
      mixedQGridBad pp Lstar ε N Jz ((Anat : ℤ) + n))).card : ℝ) ≤
      (mixedQIIGc hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) Lstar ε N Jz Yn m₁ m₂ : ℝ) := by
    unfold mixedQIIGc
    have h := Finset.card_le_card_of_injOn (fun n : ℕ => Anat + n)
      (s := (Finset.range L).filter (fun n : ℕ =>
        mixedQGridBad pp Lstar ε N Jz ((Anat : ℤ) + n)))
      (t := (Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
        mixedQIIGB1 hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) Lstar ε N Jz ((m₁ * y : ℕ) : ℤ) ∨
        mixedQIIGB1 hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) Lstar ε N Jz ((m₂ * y : ℕ) : ℤ)))
      (by
        intro n hn
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
        obtain ⟨h1, h2⟩ := hboxN n hn.1
        refine ⟨⟨h1, h2⟩, ?_⟩
        have e : ((Anat : ℤ) + n) = ((Anat + n : ℕ) : ℤ) := by push_cast; ring
        have hb := hn.2
        rw [e] at hb
        exact mixedQII_gb_pair hP1 hq _ Lstar ε N Jz m₁ m₂ pp rfl rfl rfl (Anat + n) hb)
      (by
        intro a _ b _ h
        simp only at h
        omega)
    exact_mod_cast h
  -- the smoothing count
  have hex : ∃ n < L, (Anat : ℤ) + n ∉ bad := by
    by_contra hcon0
    have hcon : ∀ n < L, (Anat : ℤ) + n ∈ bad := fun n hn => by
      by_contra h; exact hcon0 ⟨n, hn, h⟩
    have h1 : (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + n ∈ bad) = Finset.range L :=
      Finset.filter_true_of_mem (fun n hn => hcon n (Finset.mem_range.mp hn))
    rw [h1, Finset.card_range] at hbadc
    linarith
  obtain ⟨n₀, hn₀, hn₀b⟩ := hex
  have hind0 := hind n₀ hn₀ hn₀b
  have hsmc := hSM N hNsm pp rfl ε
    (fun i => mixedQII_gap hP1 hlead hK3 hN1.le mm _ hind0 eBN i) L hLK (Anat : ℤ)
  obtain ⟨-, hqh⟩ := mixedQZh_bounds hQ1 hHz1
  have hQHz : (mixedQRadix q ε N : ℝ) ^ mixedQHz q P.natDegree ε N ≤
      (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) :=
    mixedQ_pow_exp_le hε (by positivity) hsc
  -- the high-word count
  have hLp : 1 ≤ mixedQZh q ε N Jz := mixedQZh_pos hQ1 hJz1'
  have hmono : ∀ i, Monotone (fun n : ℕ => mixedQVN pp i ((Anat : ℤ) + n)) := by
    intro i a b hab
    show ⌊mixedQVR pp i (((Anat : ℤ) + a : ℤ) : ℝ)⌋₊ ≤ ⌊mixedQVR pp i (((Anat : ℤ) + b : ℤ) : ℝ)⌋₊
    apply Nat.floor_mono
    rw [mixedQVR_eq_R, mixedQVR_eq_R]
    have hab' : (((Anat : ℤ) + a : ℤ) : ℝ) ≤ (((Anat : ℤ) + b : ℤ) : ℝ) := by
      push_cast; exact_mod_cast (by omega : Anat + a ≤ Anat + b)
    have hm0 : (0 : ℝ) ≤ (pp.mm i : ℝ) := by linarith [(hppb i).1]
    exact (hRmono _ _ (hzx i _ (by omega)).1 (mul_le_mul_of_nonneg_left hab' hm0)).2
  set Dmax : ℕ := ⌊CR * (3 * X) ^ P.natDegree⌋₊ with hDmax
  have hZY : (Z : ℝ) + 1 ≤ Y := by rw [hYd]; linarith
  have hDm : ∀ i, mixedQVN pp i ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) ≤
      mixedQVN pp i (Anat : ℤ) + Dmax := by
    intro i
    have hz : (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) = (Anat : ℝ) + L + Z := by push_cast; ring
    have hzY : (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
      rw [hz]; linarith
    have hz0 : (0 : ℝ) ≤ (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [hz]; positivity
    have h1 := hVRle i ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (by omega)
    rw [← hVNall i _ (by omega)] at h1
    have hm0 : (0 : ℝ) ≤ (pp.mm i : ℝ) := by linarith [(hppb i).1]
    have h2 : (pp.mm i : ℝ) * (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) ≤ 3 * X := by
      have := mul_le_mul (hppb i).2.le hzY hz0 (by positivity)
      rw [hXd]; rw [hYd] at this; linarith
    have h3 : ((mixedQVN pp i ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) : ℕ) : ℝ) ≤
        CR * (3 * X) ^ P.natDegree :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) hCR0)
    have h4 : mixedQVN pp i ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) ≤ Dmax := Nat.le_floor h3
    omega
  have htcc := mixedQ_termchange_card pp (Anat : ℤ) L (mixedQZh q ε N Jz) Z hLp hmono Dmax hDm
  have hquot := mixedQ_tc_quot hQ1 hJz1' Dmax
  have hQJ0 : (0 : ℝ) < (mixedQRadix q ε N : ℝ) ^ Jz := pow_pos (by linarith) _
  have htcb := mixedQ_tc_err (tc := (Z : ℝ) * ((((Dmax + COst.q mixedZeckA (mixedQZh q ε N Jz)) /
      COst.q mixedZeckA (mixedQZh q ε N Jz - 1) : ℕ) : ℝ) + 1)) (s := P.natDegree)
    le_rfl hquot (Nat.floor_le (by positivity)) (by rw [← pow_succ]; exact hJz2) hZb'
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hX0 hY0 (by linarith) hQJ0 (Nat.cast_nonneg _)
  -- the error
  have hng : ((mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
      (mixedQCS υ hυ CA Lstar hCA hL)).ng : ℝ) = 2 := by
    show ((2 : ℕ) : ℝ) = 2; norm_num
  rw [hng] at hsmc htcc
  have hLY' : (L : ℝ) ≤ Y := hLY
  have hsm2 : 2 * ((((Finset.range L).filter (fun n : ℕ =>
      mixedQSmoothBad pp ε N (N ^ (-mixedAstar P.natDegree)) ((Anat : ℤ) + n))).card : ℝ)) / Y ≤
      24 * (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) *
        N ^ (-mixedAstar P.natDegree) := by
    rw [div_le_iff₀ hY0]
    have hq2 : (COst.q mixedZeckA (mixedQZh q ε N (mixedQHz q P.natDegree ε N)) : ℝ) ≤
        2 * ((mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3)) := by linarith
    have h1 : (3 * (COst.q mixedZeckA (mixedQZh q ε N (mixedQHz q P.natDegree ε N)) : ℝ) *
        N ^ (-mixedAstar P.natDegree) * L) ≤
        3 * (2 * ((mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3))) *
          N ^ (-mixedAstar P.natDegree) * Y := by
      apply mul_le_mul _ hLY' (Nat.cast_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hρ.le
      linarith
    have hsmc' : ((((Finset.range L).filter (fun n : ℕ =>
        mixedQSmoothBad pp ε N (N ^ (-mixedAstar P.natDegree)) ((Anat : ℤ) + n))).card : ℝ)) ≤
        2 * (3 * (COst.q mixedZeckA (mixedQZh q ε N (mixedQHz q P.natDegree ε N)) : ℝ) *
          N ^ (-mixedAstar P.natDegree) * L) := hsmc
    linarith
  have htc2 : N ^ (K : ℝ) * ((((Finset.range L).filter (fun n : ℕ =>
      mixedQTermChange pp (mixedQZh q ε N Jz) Z ((Anat : ℤ) + n))).card : ℝ)) / Y ≤
      2 * N ^ (K : ℝ) * Zb *
        (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * Y ^ (1 / 100 : ℝ) + 5) / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    have h1 : ((((Finset.range L).filter (fun n : ℕ =>
        mixedQTermChange pp (mixedQZh q ε N Jz) Z ((Anat : ℤ) + n))).card : ℝ)) ≤
        2 * (Zb * (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * Y ^ (1 / 100 : ℝ) +
          5)) := by linarith
    calc N ^ (K : ℝ) * ((((Finset.range L).filter (fun n : ℕ =>
          mixedQTermChange pp (mixedQZh q ε N Jz) Z ((Anat : ℤ) + n))).card : ℝ)) ≤
        N ^ (K : ℝ) * (2 * (Zb * (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) *
          Y ^ (1 / 100 : ℝ) + 5))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * N ^ (K : ℝ) * Zb *
          (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * Y ^ (1 / 100 : ℝ) + 5) := by
          ring
  have hdf : ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y ≤
      1 / Y := div_le_div_of_nonneg_right (by exact_mod_cast hdiff) hY0.le
  have hgb2 : 2 * ((((Finset.range L).filter (fun n : ℕ =>
      mixedQGridBad pp Lstar ε N Jz ((Anat : ℤ) + n))).card : ℝ)) / Y ≤
      2 * (mixedQIIGc hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) Lstar ε N Jz Yn m₁ m₂ : ℝ) / Y :=
    div_le_div_of_nonneg_right (by linarith) hY0.le
  have e1 : ∀ a b : ℝ, 2 * (a + b) / Y = 2 * a / Y + 2 * b / Y := fun a b => by ring
  rw [e1]
  linarith

end GelfondSarnak.LocalLaws
