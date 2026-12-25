import GelfondSarnak.LocalLaws.BlockSampTypeI
import GelfondSarnak.PisotNumeration.COstSTypeIIm

/-!
# Block sampling: Type II

Paper, proof of Proposition `c:ostrowski-sampling`, Type II (`g = 2`, `M, Y > X^b/2`,
`X/4 < MY < 2X`, `N = Y^{ζ_2}`), for `a ≡ 1`, `S = {0}` and the block score, with the
prescription expansion of Section `cllt:block-transfer`. Copies of `PisotNumeration.COst.costs_typeII_long`
and `PisotNumeration.COst.costs_typeII` (files `PisotNumeration/COstSTypeII.lean`, `PisotNumeration/COstSTypeIIm.lean`);
the boxes, the exceptional pairs, the translation, the four tests and the count of the grid-bad
points are imported unchanged. The error of a retained pair is `(K + 1)` times the error of
`costs_typeII_long`, with `K = 16^{m(M_*+1)}` (`M_* = ⌈L_*/ε⌉`) independent of `X`; the high
words have length at least `m` because the values at the box points are `≥ (MY)^s/(2B)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic Finset Filter

open scoped ComplexConjugate

set_option maxHeartbeats 1600000 in
open Classical in
/-- Paper: c:ostrowski-sampling and Section `cllt:block-transfer`, Type II: one long box of a
retained pair. Copy of `PisotNumeration.COst.costs_typeII_long` with the prescription expansion. -/
theorem bsamp_typeII_long {A : ℕ} (hb : Bounded fibOneA A) (m : ℕ) (hm : 1 ≤ m)
    (F : (Fin m → ℕ) → ℤ) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (k : ℕ)
    {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (jstar : Fin ({0} : Finset ℕ).card) (M m₁ m₂ Yn : ℕ)
    (hM : 1 ≤ M) (hM₁ : M ≤ m₁) (hM₂ : M ≤ m₂) (hm₁ : m₁ < 2 * M) (hm₂ : m₂ < 2 * M)
    {ε ζ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) (hζ0 : 0 < ζ)
    (hζKw : ζ * ((costsKw P.natDegree : ℝ) + 3) ≤ csmp3Tau P.natDegree)
    (hY1 : 1 ≤ (Yn : ℝ))
    (hXL : ((M : ℝ) * Yn) ^ P.natDegree ≤ (Yn : ℝ) ^ (ζ * Lstar))
    {C x₀ CR JS : ℝ} (_hC : 0 ≤ C) (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hJS1 : 1 ≤ JS) (hjjJ : ∀ j, (ccharEnum ({0} : Finset ℕ) j : ℝ) ≤ JS)
    (eQ : ((A : ℝ) + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (ζ * ε))
    (ex₀ : 2 * (x₀ + JS + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (1 : ℝ))
    (eZ : (1 + csmp4Bp P) * (Yn : ℝ) ^ (2 * csmp3Tau P.natDegree + 2 * ζ) ≤ (Yn : ℝ) ^ (1 : ℝ))
    (eT : 2 * (Yn : ℝ) ^ (ζ / 10) ≤ (Yn : ℝ) ^ ζ)
    (eQm : (2 : ℝ) ^ (m + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (ζ * ε))
    (etop : (2 : ℝ) ^ (m + 2) * csmp4Bp P * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (1 / 100 : ℝ))
    {x₁ : ℝ} (hRlow : ∀ x : ℝ, x₁ ≤ x →
      x ^ P.natDegree / (2 * csmp4Bp P) ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hx₁Y : x₁ ≤ (Yn : ℝ))
    {K : ℕ} (hK : 16 ^ (m * (costlM Lstar ε + 1)) ≤ K)
    (J : Finset ℕ) (hJY : ∀ y ∈ J, Yn ≤ y ∧ y < 2 * Yn) (Anat L : ℕ)
    (hAY : (Yn : ℝ) ≤ Anat) (hAL : (Anat : ℝ) + L ≤ 2 * Yn + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (bad : Finset ℤ)
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖((Yn : ℝ) : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - ((Yn : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ ⌊((Yn : ℝ) ^ ζ) ^ 2⌋₊
              (costlT ε ((Yn : ℝ) ^ ζ)) (csmp4Bp P)
              (costsWII fibOneA P.natDegree ((Yn : ℝ) ^ ζ) (costsMM M m₁ m₂) ((Anat : ℤ) + n)) F
              ((Anat : ℤ) + n)‖ ≤ C * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ))
    (hYnn : 0 ≤ (Yn : ℝ))
    (hw : ∀ y u, 0 ≤ costsWII fibOneA P.natDegree ((Yn : ℝ) ^ ζ) (costsMM M m₁ m₂) y u)
    (hOLH : OstrowskiLocalHypotheses fibOneA
      (costsShape P.natDegree hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL) ε
      ((Yn : ℝ) ^ ζ)
      (costsData fibOneA (costsPP2 P hP1 hlead {0} jstar υ Lstar hυ hL b M m₁ m₂ hM)
        (csmp3Jg (Anat : ℤ) L bad) ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ Yn hYnn
        (costsWII fibOneA P.natDegree ((Yn : ℝ) ^ ζ) (costsMM M m₁ m₂)) hw)) :
    BlockLocalRep
      (costsShape P.natDegree hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL) ε
      ((Yn : ℝ) ^ ζ) k m F (θ 0) K Yn
      (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y) *
        conj (cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * y))) J
      (((K : ℝ) + 1) * (C * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ) +
        2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          costsGBw fibOneA P hP1 hlead {0} jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₁ * y : ℕ) : ℤ) ∨
          costsGBw fibOneA P hP1 hlead {0} jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₂ * y : ℕ) : ℤ))).card : ℝ) / Yn +
        costsCTC2 A (2 * ({0} : Finset ℕ).card) (csmp4Bp P) P.natDegree CR *
          (Yn : ℝ) ^ (-(ζ * ε)) + 1 / Yn)) := by
  -- notation
  set s := P.natDegree with hs_def
  set Y : ℝ := (Yn : ℝ) with hYdef
  set τ := csmp3Tau s with hτ_def
  set N : ℝ := Y ^ ζ with hN_def
  set Q : ℝ := costlQ ε N with hQ_def
  set H := costlH ε with hH_def
  set Mu := costlM Lstar ε with hMu_def
  set sh := costsShape s hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL
    with hsh
  set pp := costsPP2 P hP1 hlead {0} jstar υ Lstar hυ hL b M m₁ m₂ hM with hpp
  -- basic facts
  have hKw0 : (0 : ℝ) ≤ costsKw s := Nat.cast_nonneg _
  have hζτ : ζ ≤ τ := by
    have : ζ ≤ ζ * ((costsKw s : ℝ) + 3) := le_mul_of_one_le_right hζ0.le (by linarith only [hKw0])
    linarith only [this, hζKw]
  have hτ1 : τ ≤ 1 / 200 := csmp3Tau_le hP1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hY0 : 0 < Y := by linarith only [hY1]
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hζ0.le
  have hQY : Q = Y ^ (ζ * ε) := by rw [hQ_def, costlQ, hN_def, ← Real.rpow_mul hY0.le]
  rw [Real.rpow_zero, mul_one] at eQ ex₀ eQm etop
  rw [Real.rpow_one] at ex₀ eZ
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hQA : (A : ℝ) + 1 < Q := by rw [hQY]; linarith only [eQ]
  have hQ2 : 2 ≤ Q := by rw [hQY]; linarith only [eQ, hA0]
  have hQ1 : 1 < Q := by linarith only [hQ2]
  have hQ0 : 0 < Q := by linarith only [hQ2]
  have hH1ε : 1 / ε ≤ H := Nat.le_ceil _
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith only [hε1]
    exact_mod_cast this.trans hH1ε
  have hHM : H ≤ Mu := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith only [hL]) hε.le)
  have hεH : ε * H ≤ 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    have : ε * H < ε * (1 / ε + 1) := mul_lt_mul_of_pos_left h hε
    rw [mul_add, mul_one_div_cancel hε.ne', mul_one] at this
    linarith only [this, hε1]
  have hεM : Lstar ≤ ε * Mu := by
    have h := Nat.le_ceil (Lstar / ε)
    have : ε * (Lstar / ε) ≤ ε * Mu := mul_le_mul_of_nonneg_left h hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set Xr : ℝ := (M : ℝ) * Y with hXr
  have hYX : Y ≤ Xr := by rw [hXr]; exact le_mul_of_one_le_left hY0.le hMr
  have hYp : ∀ p q : ℝ, p ≤ q → Y ^ p ≤ Y ^ q := fun p q h => costs_rpow_le hY1 h
  have hNp : ∀ p : ℝ, N ^ p = Y ^ (ζ * p) := fun p => by rw [hN_def, ← Real.rpow_mul hY0.le]
  have hQn : ∀ n : ℕ, Q ^ n = Y ^ (ζ * ε * n) := fun n => by
    rw [hQY, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
  have hmm0 : costsMM M m₁ m₂ 0 = m₁ := costsMM_zero hM₁
  have hmm1 : costsMM M m₁ m₂ 1 = m₂ := costsMM_one hM₂
  have hmmge := costsMM_ge M m₁ m₂
  have hmmle : ∀ i, costsMM M m₁ m₂ i ≤ 2 * (M : ℤ) := by
    intro i
    have : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases this with rfl | rfl
    · rw [hmm0]; omega
    · rw [hmm1]; omega
  -- the window `J_t`
  set UC := costlUpperCount sh ε with hUC_def
  have hHUC : H + UC = Mu := by show H + (Mu - H) = Mu; omega
  set Tstar : ℝ := Xr ^ s * Y ^ (-(1 / 100 : ℝ)) with hTstar
  have hYs : Y ^ (s : ℝ) ≤ Xr ^ s := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hY0.le hYX s
  have hYm : Y ^ (-(1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
  have hTlo : Y ^ ((s : ℝ) + -(1 / 100)) ≤ Tstar := by
    rw [Real.rpow_add hY0]
    exact mul_le_mul_of_nonneg_right hYs (by positivity)
  have hThi : Tstar ≤ Y ^ (ζ * Lstar) := by
    have : Tstar ≤ Xr ^ s := by
      rw [hTstar]
      calc Xr ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ Xr ^ s * 1 :=
            mul_le_mul_of_nonneg_left hYm (by positivity)
        _ = Xr ^ s := mul_one _
    exact this.trans hXL
  have hJspec := costs_Jt_spec (ε := ε) (N := N) (Tstar := Tstar) (H := H) (M := H + UC)
    hQ1.le (by
      rw [hQn]
      refine le_trans (hYp _ _ ?_) hTlo
      have : ζ * ε * H ≤ 2 * ζ := by
        have := mul_le_mul_of_nonneg_left hεH hζ0.le; linarith only [this]
      linarith only [this, hζτ, hτ1, hs1])
    (Nat.le_add_right _ _) (by
      rw [hHUC, hQn]
      refine hThi.trans (hYp _ _ ?_)
      have := mul_le_mul_of_nonneg_left hεM hζ0.le; linarith only [this])
  set Jt := costsJt ε N Tstar (H + UC) with hJt_def
  obtain ⟨hHJ, hJM, hQJ, hTQJ⟩ := hJspec
  -- integrality of the readings
  have hjj0 : ∀ j, (0 : ℝ) ≤ (pp.jj j : ℝ) := fun j => Nat.cast_nonneg _
  have hJSY : JS ≤ Y / 2 := by linarith only [ex₀, hx₀, hJS1]
  have hpos : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      Y ≤ (pp.mm i : ℝ) * z + pp.jj j ∧ 0 ≤ pp.mm i * z + pp.jj j := by
    intro i j z hz
    have hzr : Y ≤ (z : ℝ) := hAY.trans (by exact_mod_cast hz)
    have hmi : (1 : ℝ) ≤ (pp.mm i : ℝ) := by
      have : (M : ℤ) ≤ pp.mm i := hmmge i
      have : (1 : ℤ) ≤ pp.mm i := le_trans (by exact_mod_cast hM) this
      exact_mod_cast this
    have hz0 : (0 : ℤ) ≤ z := le_trans (Int.natCast_nonneg _) hz
    constructor
    · have : (z : ℝ) ≤ (pp.mm i : ℝ) * z :=
        le_mul_of_one_le_left (by exact_mod_cast hz0) hmi
      have := hjj0 j
      linarith
    · have : (0 : ℤ) ≤ pp.mm i := le_trans (Int.natCast_nonneg _) (hmmge i)
      positivity
  have hx₀Y : x₀ ≤ Y := by linarith only [ex₀, hx₀, hJS1]
  have hVN : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z := fun i j z hz =>
    (costs_VN_spec pp rfl rfl rfl hPI (fun x hx => (hRmono x x hx le_rfl).1) i j z
      (hpos i j z hz).2 (hx₀Y.trans (hpos i j z hz).1)).2.1
  -- the summands
  set G : ℕ → ℂ := fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y) *
    conj (cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * y)) with hG_def
  have hGn : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hG_def]
    rw [norm_mul, Complex.norm_conj]
    have h1 : ‖cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * n)‖ = 1 := by
      simp only [cnegF]; rw [eR_eq_e, GelfondSarnak.norm_e]
    have h2 : ‖cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * n)‖ = 1 := by
      simp only [cnegF]; rw [eR_eq_e, GelfondSarnak.norm_e]
    rw [h1, h2]; norm_num
  have hng2 : sh.ng = 2 := rfl
  have hnS : sh.nS = 1 := rfl
  have hGact : ∀ n < L, G ((Anat : ℤ) + n).toNat = bsampAct pp m F (θ 0) Q₀ ((Anat : ℤ) + n) := by
    intro n _
    unfold bsampAct
    rw [costs_act_two (sh := sh) hng2, bsamp_sum_one hnS, bsamp_sum_one hnS]
    have hzr : Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, hAY]
    have hmz : ∀ i : Fin 2, x₀ ≤ ((costsMM M m₁ m₂ i : ℤ) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
      intro i
      have h0 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by linarith only [hzr, hY0]
      have hmi : (1 : ℝ) ≤ ((costsMM M m₁ m₂ i : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ costsMM M m₁ m₂ i := le_trans (by exact_mod_cast hM) (hmmge i)
        exact_mod_cast this
      have : (((Anat : ℤ) + n : ℤ) : ℝ) ≤
          ((costsMM M m₁ m₂ i : ℤ) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) :=
        le_mul_of_one_le_left h0 hmi
      linarith only [this, hzr, hx₀Y]
    have hmi0 : ∀ i : Fin 2, 0 ≤ costsMM M m₁ m₂ i := fun i =>
      le_trans (Int.natCast_nonneg _) (hmmge i)
    have h0 := bsamp_copy_F m hm F hPI hP1 hlead (Or.inr rfl) jstar hυ hL b θ Q₀
      (costsMM M m₁ m₂) (costsMM_ne hM m₁ m₂) (sB := 1) (C₁ := 20)
      (fun x hx => (hRmono x x hx le_rfl).1) 0 (hmi0 0)
      ((Anat : ℤ) + n) (by positivity) (hmz 0) ⟨0, Nat.one_pos⟩
    have h1 := bsamp_copy_F m hm F hPI hP1 hlead (Or.inr rfl) jstar hυ hL b θ Q₀
      (costsMM M m₁ m₂) (costsMM_ne hM m₁ m₂) (sB := 1) (C₁ := 20)
      (fun x hx => (hRmono x x hx le_rfl).1) 1 (hmi0 1)
      ((Anat : ℤ) + n) (by positivity) (hmz 1) ⟨0, Nat.one_pos⟩
    refine Eq.trans ?_ (congrArg₂ (fun u v => u * conj v) h0 h1).symm
    simp only [hG_def]
    rw [hmm0, hmm1, Int.toNat_natCast, Int.toNat_natCast]
  -- the grid-bad count
  set R := ⌈Q ^ (5 : ℕ)⌉₊ with hR_def
  have hQ5 : (32 : ℝ) ≤ Q ^ (5 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 5
    norm_num at this; linarith only [this]
  have hR5 : Q ^ (5 : ℕ) ≤ (R : ℝ) := Nat.le_ceil _
  have hRpos : 0 < R := by
    have : (0 : ℝ) < R := by linarith only [hR5, hQ5]
    exact_mod_cast this
  set G12s := (Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
    costsGBw fibOneA P hP1 hlead {0} jstar υ Lstar hυ hL b ε N R Jt ((m₁ * y : ℕ) : ℤ) ∨
    costsGBw fibOneA P hP1 hlead {0} jstar υ Lstar hυ hL b ε N R Jt ((m₂ * y : ℕ) : ℤ)) with hG12s
  have hGB : (((range L).filter (fun n : ℕ =>
      costsGridBad fibOneA pp ε N R Jt ((Anat : ℤ) + n))).card : ℝ) ≤ (G12s.card : ℝ) := by
    have hle : ((range L).filter (fun n : ℕ =>
        costsGridBad fibOneA pp ε N R Jt ((Anat : ℤ) + n))).card ≤ G12s.card := by
      refine Finset.card_le_card_of_injOn (fun n => Anat + n) ?_ ?_
      · intro n hn
        have hn' : n ∈ (range L).filter (fun n : ℕ =>
            costsGridBad fibOneA pp ε N R Jt ((Anat : ℤ) + n)) := hn
        rw [Finset.mem_filter, Finset.mem_range] at hn'
        obtain ⟨hnL, hgb⟩ := hn'
        have hJ : Anat + n ∈ J := by
          have h := hsub (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnL, rfl⟩)
          have e : ((Anat : ℤ) + n).toNat = Anat + n := by omega
          rwa [e] at h
        obtain ⟨h1, h2⟩ := hJY _ hJ
        show Anat + n ∈ G12s
        rw [hG12s, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨h1, h2⟩, ?_⟩
        obtain ⟨i, hi⟩ := costs_gridBad_pair P hP1 hlead {0} jstar υ Lstar hυ hL b M m₁ m₂ hM
          ε N R Jt _ hgb
        have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi2 with rfl | rfl
        · left
          have e : costsMM M m₁ m₂ 0 * ((Anat : ℤ) + n) = ((m₁ * (Anat + n) : ℕ) : ℤ) := by
            rw [hmm0]; push_cast; ring
          rw [← e]; exact hi
        · right
          have e : costsMM M m₁ m₂ 1 * ((Anat : ℤ) + n) = ((m₂ * (Anat + n) : ℕ) : ℤ) := by
            rw [hmm1]; push_cast; ring
          rw [← e]; exact hi
      · intro n₁ _ n₂ _ h
        simp only at h; omega
    exact_mod_cast hle
  -- the high words
  set U := ⌊Y ^ (2 * τ)⌋₊ with hU_def
  have hJt1 : 1 ≤ Jt := by omega
  have hW : ∀ y u, costsWII fibOneA s N (costsMM M m₁ m₂) y u ≤ N ^ ((costsKw s : ℕ) : ℝ) :=
    fun y u => costs_weight_le (g := 2) (by norm_num) (Finset.Icc 1 s) hN1 _ (y : ℝ) u
  have hup9 : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → (z : ℝ) ≤ 4 * Y →
      (pp.mm i : ℝ) * z + pp.jj j ≤ 9 * Xr := by
    intro i j z hz hz4
    have hmi2 : (pp.mm i : ℝ) ≤ 2 * M := by
      have : pp.mm i ≤ 2 * (M : ℤ) := hmmle i
      exact_mod_cast this
    have hz0 : (0 : ℝ) ≤ (z : ℝ) := by
      have : (0 : ℤ) ≤ z := le_trans (Int.natCast_nonneg _) hz
      exact_mod_cast this
    have hjj : (pp.jj j : ℝ) ≤ JS := hjjJ j
    have h5 : (pp.mm i : ℝ) * z ≤ 2 * M * (4 * Y) := mul_le_mul hmi2 hz4 hz0 (by positivity)
    have h6 : Y ≤ Xr := hYX
    rw [hXr] at h6 ⊢
    linarith only [h5, hjj, hJSY, h6, hY0]
  obtain ⟨TC, hTCc, hTCerr⟩ := bsamp_tc hb pp P hP1 rfl rfl rfl hRmono hCR0 hCR hε hε1 hζ0 hζKw
    hY1 (by norm_num : (0 : ℝ) ≤ 9) (by positivity : (0 : ℝ) ≤ Xr) eZ eT Anat L hAL
    (fun i j z hz => (hpos i j z hz).1) (fun i => le_trans (Int.natCast_nonneg _) (hmmge i))
    hx₀Y hVN hup9 hQ1 hQY hJt1 hTQJ
  replace hTCerr : N ^ ((costsKw s : ℕ) : ℝ) * TC / Y ≤ ((sh.ng * sh.nS : ℕ) : ℝ) *
      (1 + (csmp4Bp P : ℝ)) * (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) * Y ^ (-(ζ * ε)) :=
    hTCerr
  -- the top condition and the number of prescriptions
  have hQm : (2 : ℝ) ^ (m + 1) < Q := by
    have : (2 : ℝ) ^ (m + 1) < 2 ^ (m + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [hQY]; linarith only [this, eQm]
  have htop : ∀ i j (n : ℕ), n < L →
      costlh fibOneA ε N Jt + m ≤ fibTop (costsVN pp i j ((Anat : ℤ) + n)) := by
    intro i j n _
    have hzr : Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, hAY]
    have hmiM : (M : ℝ) ≤ (pp.mm i : ℝ) := by
      have : (M : ℤ) ≤ pp.mm i := hmmge i
      exact_mod_cast this
    have hXz : Xr ≤ (pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) + pp.jj j := by
      rw [hXr]
      have h1 : (M : ℝ) * Y ≤ (pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) :=
        mul_le_mul hmiM hzr hY0.le (by linarith only [hmiM, hMr])
      linarith only [h1, hjj0 j]
    have hv : ((costsVN pp i j ((Anat : ℤ) + n) : ℕ) : ℝ) =
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
          ((pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) + pp.jj j) + (pp.bsh (pp.jj j) : ℝ) :=
      hVN i j _ (by omega)
    exact bsamp_top_of_value hQ1 hJt1 m hQJ hRlow (hx₁Y.trans hYX) (by positivity) hXz
      (Nat.cast_nonneg _) hv
      (by rw [hTstar]; exact bsamp_tstar_le hY0 (by positivity) (csmp4Bp_pos P) etop)
  have hKc : Fintype.card (BsampP sh.ng Jt m) ≤ K :=
    (bsamp_card_le m hng2.le (by omega : Jt ≤ Mu)).trans hK
  -- the representation
  have hrep := bsamp_rep_counted (sh := sh) (k := k) m hm F (θ 0) hQm hnS (by omega) hHJ hJM
    hY0 pp Q₀ hQ₀ (Anat : ℤ) (Int.natCast_nonneg _) L bad U
    (costsWII fibOneA s N (costsMM M m₁ m₂)) hw hW hOLH htr hRpos hVN htop hKc G hGn hGact J
    hsub hdiff hGB hTCc
  have hrep' : BlockLocalRep sh ε N k m F (θ 0) K Y G J (((K : ℝ) + 1) * (C * N ^ (-2 : ℝ) +
      2 * (G12s.card : ℝ) / Y + N ^ ((costsKw s : ℕ) : ℝ) * TC / Y + 1 / Y)) := hrep
  refine bsamp_rep_mono hrep' ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hCTC : costsCTC2 A (2 * ({0} : Finset ℕ).card) (csmp4Bp P) s CR =
      ((sh.ng * sh.nS : ℕ) : ℝ) *
      (1 + (csmp4Bp P : ℝ)) * (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) := rfl
  have key : C * N ^ (-2 : ℝ) + 2 * (G12s.card : ℝ) / Y +
      N ^ ((costsKw s : ℕ) : ℝ) * TC / Y + 1 / Y ≤
      C * N ^ (-2 : ℝ) + 2 * (G12s.card : ℝ) / Y +
        costsCTC2 A (2 * ({0} : Finset ℕ).card) (csmp4Bp P) s CR * Y ^ (-(ζ * ε)) + 1 / Y := by
    rw [hCTC]; linarith only [hTCerr]
  exact key

/-! ### Type II -/

set_option maxHeartbeats 1600000 in
open Classical in
/-- Paper: c:ostrowski-sampling and Section `cllt:block-transfer`, Type II (`g = 2`): outside
`O(M² Y^{-c})` multiplier pairs, every summation interval `J ⊆ [Y, 2Y)` admits the block local
representation at `N = Y^{ζ_2}` with at most `K = 16^{m(M_*+1)}` prescriptions and an error
`e(m₁, m₂)` independent of `J` and of total `O(M² Y^{-c})`. Copy of `PisotNumeration.COst.costs_typeII`
for `a ≡ 1`, `S = {0}` and the block score. -/
theorem bsamp_typeII (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (k : ℕ) {bexp υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4)
    (hυκ : υ ≤ costsKappa P.natDegree / 8)
    (hLs : ((P.natDegree : ℝ) + 1) / bexp ≤ bexp * costsZeta1 P.natDegree * Lstar) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
    ∀ jstar : Fin ({0} : Finset ℕ).card,
    ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            BlockLocalRep
              (costsShape P.natDegree hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20
                hυ hL)
              ε ((Y : ℝ) ^ (bexp * costsZeta1 P.natDegree)) k m F (θ 0)
              (16 ^ (m * (costlM Lstar ε + 1))) Y
              (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y) *
                conj (cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂) := by
  have hb := fibOneA_bounded
  set s := P.natDegree with hs_def
  set ζ := bexp * costsZeta1 s with hζ_def
  have hζ₁0 := costsZeta1_pos s
  obtain ⟨hζKw₁, hζτ₁⟩ := costs_zeta_facts s
  have hτ1 := csmp3Tau_le hP1
  have hζ0 : 0 < ζ := mul_pos hb0 hζ₁0
  have hζζ₁ : ζ ≤ costsZeta1 s := by
    rw [hζ_def]; exact mul_le_of_le_one_left hζ₁0.le (by linarith only [hb4])
  have hKw0 : (0 : ℝ) ≤ costsKw s := Nat.cast_nonneg _
  have hζKw : ζ * ((costsKw s : ℝ) + 3) ≤ csmp3Tau s :=
    (mul_le_mul_of_nonneg_right hζζ₁ (by linarith only [hKw0])).trans hζKw₁
  have hζ1 : ζ ≤ 1 / 200 := by linarith only [hζζ₁, hζτ₁, hτ1]
  have hζK : ζ * (costsK s : ℝ) ^ 11 ≤ bexp / 200 := by
    have h := costs_zetaK hζ₁0 (le_refl (costsZeta1 s))
    calc ζ * (costsK s : ℝ) ^ 11 = bexp * (costsZeta1 s * (costsK s : ℝ) ^ 11) := by
          rw [hζ_def]; ring
      _ ≤ bexp * csmp3Tau s := mul_le_mul_of_nonneg_left h hb0.le
      _ ≤ bexp / 200 := by
          have := mul_le_mul_of_nonneg_left hτ1 hb0.le; linarith only [this]
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le P.natDegree (csmp4A P) hBp
  set JS : ℝ := 1 with hJS_def
  have hJS1 : 1 ≤ JS := le_rfl
  have hjjJ : ∀ j, (ccharEnum ({0} : Finset ℕ) j : ℝ) ≤ JS := fun j => by
    rw [bsamp_ccharEnum_zero j]; norm_num
  have hRlow : ∀ x : ℝ, 1 + 2 * P.natDegree * Ca ≤ x →
      x ^ P.natDegree / (2 * csmp4Bp P) ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x :=
    fun x hx => bsamp_polyR_ge hP1 hBp hCa has hx
  -- the grid count
  obtain ⟨κ, L₀, hκ, hgb⟩ := costs_gridbad_card hb hP1 (η := bexp * ζ / 4) (by positivity)
    (by
      have := mul_le_mul hb4 hζ1 hζ0.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith only [this])
  have hκ'0 : 0 < min κ (1 / 2) := lt_min hκ (by norm_num)
  have hE0 : 0 < costsEps0 s := lt_min (by norm_num) (costsEpsOff_pos hP1)
  refine ⟨min (costsEps0 s) (min κ (1 / 2) / (8 * ζ)), lt_min hE0 (by positivity),
    fun ε hε hεε₁ => ?_⟩
  rw [lt_min_iff] at hεε₁
  obtain ⟨hεE, hεκ⟩ := hεε₁
  have hε1 : ε ≤ 1 / 100000 := hεE.le.trans (min_le_left _ _)
  have h8 : 8 * (ζ * ε) ≤ min κ (1 / 2) := by
    rw [lt_div_iff₀ (by positivity)] at hεκ; linarith only [hεκ]
  obtain ⟨Cdiv, hCdiv1, hCdiv⟩ := csamp_divisor_bound (show 0 < bexp * (ζ * ε) by positivity)
  obtain ⟨C, Y₀b, hC, hY₀b, hbox⟩ := costs_typeII_box hb hP1 (csmp4Bp P) hBp (csmp4A P)
    has.ne' hJS1 hCa Lstar ε hε hεE.le ζ hζ0 hζζ₁
  obtain ⟨Y₁, hY₁, hev⟩ := costs_typeII_ev hP1 1 (csmp4Bp P) L₀ x₀ JS Ca hε hε1 hζ0 hζ1
    (by linarith only [hτ1, hζ1]) hb0
  obtain ⟨Y₂, hY₂, hev2⟩ := bsamp_ev2 m (csmp4Bp P) (1 + 2 * P.natDegree * Ca)
    (show 0 < ζ * ε by positivity)
  -- constants
  set c' := costsCut s with hc'_def
  have hc'0 : 0 < c' := costsCut_pos _
  have hc'1 : c' ≤ 1 / 200 := costsCut_le _
  have hκs0 := costsKappa_pos hP1
  set cerr := min (ζ * ε) (min c' (ζ * costsKappa s / 4)) with hcerr_def
  have hcerr0 : 0 < cerr := lt_min (by positivity) (lt_min hc'0 (by positivity))
  have hcerrζε : cerr ≤ ζ * ε := min_le_left _ _
  have hcerrc' : cerr ≤ c' := (min_le_right _ _).trans (min_le_left _ _)
  have hcerrκ : cerr ≤ ζ * costsKappa s / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set B : ℝ := ((1 * ({0} : Finset ℕ).card * (costlM Lstar ε - costlH ε) : ℕ) : ℝ) with hB_def
  set CAA : ℝ := costsCA 1 * (((1 : ℕ) : ℝ) + 1) with hCAA_def
  set CTC2 := costsCTC2 1 (2 * ({0} : Finset ℕ).card) (csmp4Bp P) s CR with hCTC2_def
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hCAA : 0 ≤ CAA := by rw [hCAA_def]; unfold costsCA; positivity
  have hCTC2 : 0 ≤ CTC2 := by rw [hCTC2_def]; unfold costsCTC2; positivity
  have hCdiv0 : 0 ≤ Cdiv := by linarith only [hCdiv1]
  have hBCC : 0 ≤ 576 * B * CAA * Cdiv := by positivity
  set Cerr := C + CTC2 + 576 * B * CAA * Cdiv + 6 with hCerr_def
  have hCerr0 : 0 ≤ Cerr := by linarith only [hC, hCTC2, hBCC]
  set K := 16 ^ (m * (costlM Lstar ε + 1)) with hK_def
  have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith only [this]
  set Ym := max (max Y₀b Y₁) Y₂ with hYm_def
  have hYm1 : 1 ≤ Ym := le_trans hY₁ (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨((K : ℝ) + 1) * Cerr, cerr, (2 * Ym) ^ (1 / bexp), by positivity, hcerr0,
    Real.one_le_rpow (by linarith only [hYm1]) (by positivity),
    fun X hX b θ Q₀ hQ₀ jstar M Yn hM hYn hXM hXY hXMY1 hXMY2 => ?_⟩
  -- the scales
  have hX1 : 1 ≤ X := le_trans (Real.one_le_rpow (by linarith only [hYm1]) (by positivity)) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  have hXb : 2 * Ym ≤ X ^ bexp := by
    have h1 : ((2 * Ym) ^ (1 / bexp)) ^ bexp ≤ X ^ bexp :=
      Real.rpow_le_rpow (by positivity) hX hb0.le
    rwa [← Real.rpow_mul (by linarith only [hYm1]), one_div_mul_cancel hb0.ne',
      Real.rpow_one] at h1
  set Y : ℝ := (Yn : ℝ) with hYdef
  have hYmY : Ym ≤ Y := by linarith only [hXb, hXY]
  have hY1 : 1 ≤ Y := le_trans hYm1 hYmY
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨eQ, ex₀, eZ, eT, eL₀, eup, elow, eM, eXL⟩ :=
    hev Y (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYmY)
  obtain ⟨eQm, etop, ex₁⟩ := hev2 Y (le_trans (le_max_right _ _) hYmY)
  have hYb : Y₀b ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYmY
  have hXle := costs_X_le hb0 hX0.le hXY
  have hΛ : (M : ℝ) * Y ≤ 2 * (2 * Y) ^ (1 / bexp) := by linarith only [hXle, hXMY2]
  have hXL : ((M : ℝ) * Y) ^ s ≤ Y ^ (ζ * Lstar) :=
    costs_XL_bound hY1 hb0 (by positivity) hΛ eXL (by rw [mul_assoc] at hLs ⊢; exact hLs)
  have hYX : Y ≤ 2 * X := by
    have := le_mul_of_one_le_left hY0.le hMr; linarith only [this, hXMY2]
  have hMbox : (Y ^ ζ) ^ ((costsK s : ℝ) ^ 11) ≤ M :=
    costs_Mbox hY1 hb0 (by linarith only [hb4]) hX0.le hYX hXM hζ0.le hζK eM
  have eQ' : ((1 : ℕ) : ℝ) + 2 ≤ Y ^ (ζ * ε) := by
    have h := eQ; rw [Real.rpow_zero, mul_one] at h; exact h
  have eL₀' : L₀ ≤ Y := by
    have h := eL₀; rw [Real.rpow_zero, mul_one, Real.rpow_one] at h; exact h
  have ex₀' : x₀ ≤ Y := by
    have h := ex₀; rw [Real.rpow_zero, mul_one, Real.rpow_one] at h
    linarith only [h, hx₀, hJS1]
  -- the box
  obtain ⟨good, -, hgood_card, hgood⟩ := hbox Y hYb
    (costsShape s hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL) rfl rfl rfl
    rfl (fun _ => rfl)
    hυ.1.le hυκ le_rfl le_rfl le_rfl M (M : ℤ) hMbox (by exact_mod_cast hM)
  -- the exceptional pairs
  set sq := range M ×ˢ range M with hsq
  set bad := (sq \ good).image (fun n : ℕ × ℕ => (n.1 + M, n.2 + M)) with hbad_def
  have hbad0 : (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * Y ^ (-cerr) := by
    have h1 : (bad.card : ℝ) ≤ ((sq \ good).card : ℝ) := by exact_mod_cast card_image_le
    have h2 := csmp4_bad_le (M := (M : ℝ)) hY1 hζ0.le hcerrκ
      (show 3 ≤ Cerr by linarith only [hC, hCTC2, hBCC])
    have h3 : 0 ≤ (M : ℝ) ^ 2 * (Y ^ ζ) ^ (-(costsKappa s / 4)) := by positivity
    linarith only [h1, h2, h3, hgood_card]
  have hbad : (bad.card : ℝ) ≤ ((K : ℝ) + 1) * Cerr * (M : ℝ) ^ 2 * Y ^ (-cerr) := by
    have : 0 ≤ Cerr * (M : ℝ) ^ 2 * Y ^ (-cerr) := by positivity
    nlinarith only [hbad0, this, hK1]
  -- the error of the pairs
  set G12 : ℕ → ℕ → ℝ := fun m₁ m₂ => (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          costsGBw fibOneA P hP1 hlead {0} jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₁ * y : ℕ) : ℤ) ∨
          costsGBw fibOneA P hP1 hlead {0} jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₂ * y : ℕ) : ℤ))).card : ℝ) with hG12_def
  have hG120 : ∀ m₁ m₂, 0 ≤ G12 m₁ m₂ := fun m₁ m₂ => Nat.cast_nonneg _
  set ea : ℝ := C * (Y ^ ζ) ^ (-2 : ℝ) + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y + 2 * Y ^ (-c')
    with hea_def
  have hea0 : 0 ≤ ea := by
    have h1 : 0 ≤ C * (Y ^ ζ) ^ (-2 : ℝ) := mul_nonneg hC (by positivity)
    have h2 : 0 ≤ CTC2 * Y ^ (-(ζ * ε)) := mul_nonneg hCTC2 (by positivity)
    have h3 : 0 ≤ 1 / Y := by positivity
    have h4 : 0 ≤ 2 * Y ^ (-c') := by positivity
    linarith only [h1, h2, h3, h4]
  refine ⟨bad, hbad, fun m₁ m₂ => ((K : ℝ) + 1) * (ea + 2 * G12 m₁ m₂ / Y),
    fun m₁ m₂ => mul_nonneg hK0
      (add_nonneg hea0 (div_nonneg (mul_nonneg zero_le_two (hG120 m₁ m₂)) hY0.le)),
    ?_, ?_⟩
  · -- the sum over the pairs
    beta_reduce
    simp only [← Finset.mul_sum]
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [← mul_assoc]
    rw [csmp4_sum_e (Finset.Ico M (2 * M)) ea Y G12]
    have hIc : (Finset.Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
    rw [hIc]
    have hgs := costs_gbII_sum hb P hPI hP1 hlead {0} jstar hυ hL b hb0 hb4 hζ0 hζ1 hε hε1 hgb h8
      hCdiv0 hCdiv (fun x hx => (hRmono x x hx le_rfl).1) (hCa s le_rfl) M Yn hM hY1 hΛ hXL
      eQ' eL₀' ex₀' eup elow
    have hgs' : 2 * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), G12 m₁ m₂) / Y ≤
        576 * B * CAA * Cdiv * (M : ℝ) ^ 2 * Y ^ (-(ζ * ε)) := hgs
    have hYc : ∀ x : ℝ, cerr ≤ x → Y ^ (-x) ≤ Y ^ (-cerr) := fun x hx =>
      csmp4_rpow_le_rpow_neg hY1 hx
    have hN2 : (Y ^ ζ) ^ (-2 : ℝ) ≤ Y ^ (-cerr) := by
      rw [← Real.rpow_mul hY0.le, show ζ * (-2 : ℝ) = -(2 * ζ) by ring]
      exact hYc _ (by
        have := mul_le_mul_of_nonneg_left hε1 hζ0.le; linarith only [this, hcerrζε, hζ0])
    have h1Y : 1 / Y ≤ Y ^ (-cerr) := by
      rw [one_div, ← Real.rpow_neg_one]; exact hYc _ (by linarith only [hcerrc', hc'1])
    have a1 : C * (Y ^ ζ) ^ (-2 : ℝ) ≤ C * Y ^ (-cerr) := mul_le_mul_of_nonneg_left hN2 hC
    have a2 : CTC2 * Y ^ (-(ζ * ε)) ≤ CTC2 * Y ^ (-cerr) :=
      mul_le_mul_of_nonneg_left (hYc _ hcerrζε) hCTC2
    have a3 : Y ^ (-c') ≤ Y ^ (-cerr) := hYc _ hcerrc'
    have hea : ea ≤ (C + CTC2 + 3) * Y ^ (-cerr) := by
      have : ea ≤ C * Y ^ (-cerr) + CTC2 * Y ^ (-cerr) + Y ^ (-cerr) + 2 * Y ^ (-cerr) := by
        rw [hea_def]; linarith only [a1, a2, a3, h1Y]
      linarith only [this]
    have hM2 : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
    have b1 : (M : ℝ) ^ 2 * ea ≤ (M : ℝ) ^ 2 * ((C + CTC2 + 3) * Y ^ (-cerr)) :=
      mul_le_mul_of_nonneg_left hea hM2
    have b2 : 576 * B * CAA * Cdiv * (M : ℝ) ^ 2 * Y ^ (-(ζ * ε)) ≤
        576 * B * CAA * Cdiv * (M : ℝ) ^ 2 * Y ^ (-cerr) :=
      mul_le_mul_of_nonneg_left (hYc _ hcerrζε) (by positivity)
    have b3 : 0 ≤ (M : ℝ) ^ 2 * Y ^ (-cerr) := by positivity
    have e1 : Cerr * (M : ℝ) ^ 2 * Y ^ (-cerr) = (M : ℝ) ^ 2 * ((C + CTC2 + 3) * Y ^ (-cerr)) +
        576 * B * CAA * Cdiv * (M : ℝ) ^ 2 * Y ^ (-cerr) + 3 * ((M : ℝ) ^ 2 * Y ^ (-cerr)) := by
      rw [hCerr_def]; ring
    rw [e1]
    linarith only [b1, b2, b3, hgs']
  · -- one retained pair
    intro m₁ hm₁ m₂ hm₂ hnb J
    rw [Finset.mem_Ico] at hm₁ hm₂
    have hn : ((m₁ - M, m₂ - M) : ℕ × ℕ) ∈ good := by
      by_contra hng
      apply hnb
      rw [hbad_def, Finset.mem_image]
      refine ⟨(m₁ - M, m₂ - M), Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show m₁ - M < M by omega),
          Finset.mem_range.mpr (show m₂ - M < M by omega)⟩, hng⟩, ?_⟩
      exact Prod.ext (show m₁ - M + M = m₁ by omega) (show m₂ - M + M = m₂ by omega)
    have hG : ∀ n, ‖(fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y) *
        conj (cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * y))) n‖ ≤ 1 := fun n => by
      show ‖cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * n) *
        conj (cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * n))‖ ≤ 1
      rw [norm_mul, Complex.norm_conj]
      have h1 : ‖cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * n)‖ = 1 := by
        simp only [cnegF]; rw [eR_eq_e, GelfondSarnak.norm_e]
      have h2 : ‖cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * n)‖ = 1 := by
        simp only [cnegF]; rw [eR_eq_e, GelfondSarnak.norm_e]
      rw [h1, h2]; norm_num
    have hshort : ((J.indices).card : ℝ) ≤ Y ^ (1 - c') + 1 →
        BlockLocalRep
          (costsShape s hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL)
          ε (Y ^ ζ) k m F (θ 0) K Y
          (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y) *
            conj (cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * y)))
          J.indices (((K : ℝ) + 1) * (ea + 2 * G12 m₁ m₂ / Y)) := fun hcard => by
      refine bsamp_rep_mono (bsamp_rep_empty hY0 hG) ?_
      have e1 : (Y ^ (1 - c') + 1) / Y = Y ^ (-c') + 1 / Y := by
        rw [add_div, Real.rpow_sub hY0, Real.rpow_one, Real.rpow_neg hY0.le]
        field_simp
      have h1 : ((J.indices).card : ℝ) / Y ≤ (Y ^ (1 - c') + 1) / Y :=
        div_le_div_of_nonneg_right hcard hY0.le
      have h3 : 1 / Y ≤ Y ^ (-c') := by
        rw [one_div, ← Real.rpow_neg_one]
        exact csmp4_rpow_le_rpow_neg hY1 (by linarith only [hc'1])
      have h4 : 0 ≤ C * (Y ^ ζ) ^ (-2 : ℝ) := mul_nonneg hC (by positivity)
      have h5 : 0 ≤ CTC2 * Y ^ (-(ζ * ε)) := mul_nonneg hCTC2 (by positivity)
      have h6 : 0 ≤ 1 / Y := by positivity
      have h7 : 0 ≤ 2 * G12 m₁ m₂ / Y :=
        div_nonneg (mul_nonneg zero_le_two (hG120 m₁ m₂)) hY0.le
      have h8 : ((J.indices).card : ℝ) / Y ≤ ea + 2 * G12 m₁ m₂ / Y := by
        linarith only [e1, h1, h3, h4, h5, h6, h7, hea_def]
      have h9 : 0 ≤ ea + 2 * G12 m₁ m₂ / Y := by linarith only [hea0, h7]
      nlinarith only [h8, h9, hK1]
    by_cases hne : J.indices.Nonempty
    swap
    · apply hshort
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ Y ^ (1 - c') := Real.rpow_nonneg hY0.le _
      linarith only [this]
    obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ :=
      csmp4_Jbox J.indices J.orderConnected J.lower J.upper hne
    by_cases hlong : Y ^ (1 - c') ≤ L
    swap
    · apply hshort
      have : ((J.indices).card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
      linarith only [this, not_le.mp hlong]
    have hLK : (Y ^ ζ) ^ ((costsK s : ℝ) ^ 11) ≤ L := by
      rw [← Real.rpow_mul hY0.le]
      refine le_trans (costs_rpow_le hY1 ?_) hlong
      linarith only [hζK, hb4, hc'1]
    obtain ⟨bad', -, htr, hYnn, hw, hOLH⟩ := hgood (m₁ - M, m₂ - M) hn
      (costsPP2 P hP1 hlead {0} jstar υ Lstar hυ hL b M m₁ m₂ hM) rfl rfl hjjJ
      (csmp4_ccharEnum_injective {0}) (fun i => rfl) (Anat : ℤ) L
      (by push_cast; linarith only [hAY, hY0]) hLK hLY
    have hJY : ∀ y ∈ J.indices, Yn ≤ y ∧ y < 2 * Yn := fun y hy => by
      have h1 : (Yn : ℝ) ≤ (y : ℝ) := J.lower y hy
      have h2 : (y : ℝ) < 2 * (Yn : ℝ) := J.upper y hy
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hrep := bsamp_typeII_long hb m hm F P hPI hP1 hlead k hυ hL b θ Q₀ hQ₀ jstar M m₁ m₂
      Yn hM hm₁.1 hm₂.1 hm₁.2 hm₂.2 hε hε1 hζ0 hζKw hY1 hXL hC hx₀ hRmono hCR0 hCR hJS1 hjjJ
      eQ ex₀ eZ eT eQm etop hRlow ex₁ (le_refl K) J.indices hJY Anat L hAY hAL hsub hdiff bad'
      htr hYnn hw hOLH
    refine bsamp_rep_mono hrep ?_
    have h4 : 0 ≤ 2 * Y ^ (-c') := by positivity
    have hfin : C * (Y ^ ζ) ^ (-2 : ℝ) + 2 * G12 m₁ m₂ / Y + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y ≤
        ea + 2 * G12 m₁ m₂ / Y := by
      rw [hea_def]; linarith only [h4]
    exact mul_le_mul_of_nonneg_left hfin hK0


end GelfondSarnak.LocalLaws
