import GelfondSarnak.PisotNumeration.CSmp4RepII
import GelfondSarnak.PisotNumeration.CNegTRepI
import GelfondSarnak.PisotNumeration.CNegSAct
import GelfondSarnak.PisotNumeration.CNegUGridII

/-!
# Case (B) sampling, Type II: one long box of a good pair

Paper, Proposition `c:arithmetic-sampling`, case (B), Type II: the analogue of
`csmp4_typeII_long`. For a pair `(m₁, m₂)` that is good for the multiplier stage
(`cnegU4_typeII_box`) and every interval `J ⊆ [Y, 2Y)`, the normalized sum of
`f(m₁ y) conj f(m₂ y)` admits the local representation of case (B), with error
`C N^{−2} + 2 gb(m₁, m₂)/Y + 2 gb₋(m₁, m₂)/Y + C' Y^{−1/2} + C'' Y^{−1/2} + 1/Y`, where
`gb` and `gb₋` count the `y ∈ [Y, 2Y)` for which a used upper, respectively negative,
coordinate of `R_j(m_i y)` lies in a bad grid cell. Both counts are averaged over the pairs.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type II: one long box of a good pair represented
on `J`; the positive and negative grid-bad points are bounded by the pair counts over
`[Y, 2Y)`. -/
theorem cnegU4_typeII_long (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (lam : ℝ → ℤ) (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (M m₁ m₂ Yn : ℕ)
    (hM : 1 ≤ M) (hM₁ : M ≤ m₁) (hM₂ : M ≤ m₂) (hm₁ : m₁ < 2 * M) (hm₂ : m₂ < 2 * M)
    {ε N ζ δ : ℝ} (hN : N = (Yn : ℝ) ^ ζ) (hε : 0 < ε) (hY1 : 1 ≤ (Yn : ℝ))
    (J : Finset ℕ) (hJY : ∀ y ∈ J, Yn ≤ y ∧ y < 2 * Yn) (Anat L : ℕ) (hAY : (Yn : ℝ) ≤ Anat)
    (hLY : (L : ℝ) ≤ Yn) (hAL : (Anat : ℝ) + L ≤ 2 * Yn + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hDst1 : 1 ≤ csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N))
    (bad : Finset ℤ) {Cbox : ℝ}
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖((Yn : ℝ) : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - ((Yn : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ ⌊N ^ 2⌋₊
              (csampT β ε N) (csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N))
              (csmp4WII β P.natDegree N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))
                ((Anat : ℤ) + n)) F ((Anat : ℤ) + n)‖ ≤ Cbox * N ^ (-2 : ℝ))
    (hYnn : 0 ≤ (Yn : ℝ))
    (hw : ∀ y u, 0 ≤ csmp4WII β P.natDegree N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M)) y u)
    (hPLH : CNegLocalHyp
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N
      (csmp2Data (csmp4PPII P hP1 hlead S jstar υ Lstar hυ hL b (M : ℤ) (by exact_mod_cast hM)
          (m₁ - M, m₂ - M) _ hDst1)
        (csmp3Jg (Anat : ℤ) L bad) ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ Yn hYnn
        (csmp4WII β P.natDegree N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))) hw))
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊))
    (hread : ∀ g ∉ cellBad, ∀ q ∈ ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε N), κ.word.drop (csampW β ε N) = read g)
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
    (hTN : (csampT β ε N : ℝ) ≤ N)
    (hDstN : ((csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N) : ℕ) : ℝ) ≤
      N ^ 2)
    (hA1H : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hQ2 : 2 ≤ csampQ β ε N) (hQN : csampQ β ε N ≤ N ^ ε)
    (Jt : ℕ) (hHJ : csampH β ε N ≤ Jt)
    (hJU : Jt ≤ csampH β ε N + clocUpperCount
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N)
    (hJt2 : ((M : ℝ) * Yn) ^ ((P.natDegree : ℝ) - δ) ≤
      β ^ ((Jt + 2) * csampW β ε N))
    (hΛδ : ((M : ℝ) * Yn) ^ δ ≤ (Yn : ℝ) ^ (2 * (1 / 100 : ℝ)))
    (hwmY : 3 * N ^ (3 : ℝ) * (Yn : ℝ) ^ (2 * csmp3Tau P.natDegree) ≤ Yn)
    (hζ0 : 0 ≤ ζ)
    (hζK : ζ * ((csmp3K0 β P.natDegree : ℝ) + 5) ≤ csmp3Tau P.natDegree)
    (hτ : csmp3Tau P.natDegree ≤ 1 / 200) (hε1 : ε ≤ 1 / 100)
    (hWdec : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ csampW β ε N)
    (hAm : csampA1 β ≤ cnegHm β ε N)
    (Jm : ℕ) (hHm : cnegHm β ε N ≤ Jm) (hJmU : Jm ≤ csampUpperCount β Lstar ε N)
    (hJlo : (Yn : ℝ) ^ (1 / 4 : ℝ) ≤
      csampRho β ^ (Jm * csampW β ε N) * ((M : ℝ) * Yn) ^ P.natDegree)
    (hJhi : csampRho β ^ (Jm * csampW β ε N) * ((M : ℝ) * Yn) ^ P.natDegree ≤
      (Yn : ℝ) ^ (1 / 4 : ℝ) * N ^ ε)
    {x₁ : ℝ} (hRlow : ∀ x : ℝ, x₁ ≤ x →
      x ^ P.natDegree / (2 * csmp4Bp P) ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hx₁ : x₁ ≤ (M : ℝ) * Yn)
    (hentry : 2 * (⌊β⌋₊ / (1 - csampRho β)) < (Yn : ℝ) ^ (1 / 4 : ℝ) / (2 * csmp4Bp P)) :
    CNegLocalRep (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε N k θ (ccharEnum S) Yn
      (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
        (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y))) J
      (Cbox * N ^ (-2 : ℝ) +
        2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
            hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε N
            (csmp4_R0 hQ2) cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
            hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε N
            (csmp4_R0 hQ2) cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) / Yn +
        2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          cnegU4GBN (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
            hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε N
            (csmp4_R0 hQ2) cellBad Jm ((m₁ : ℝ) * y) ∨
          cnegU4GBN (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
            hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε N
            (csmp4_R0 hQ2) cellBad Jm ((m₂ : ℝ) * y))).card : ℝ) / Yn +
        3 * (2 * S.card : ℝ) * ((2 * CR * 9 ^ P.natDegree + 1 + δsp) / δsp) *
          (Yn : ℝ) ^ (-(1 / 2 : ℝ)) +
        3 * (2 * S.card : ℝ) * (dimP β : ℝ) * (2 * CR * 9 ^ P.natDegree * cnegSDualM β + 1) *
          (Yn : ℝ) ^ (-(1 / 2 : ℝ)) + 1 / Yn) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set Y : ℝ := (Yn : ℝ) with hYdef
  set s := P.natDegree with hs_def
  set τ := csmp3Tau s with hτ_def
  set W := csampW β ε N with hW_def
  set H := csampH β ε N with hH_def
  set sh := ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL with hsh
  set Dst := csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N) with hDst_def
  set pp := csmp4PPII P hP1 hlead S jstar υ Lstar hυ hL b (M : ℤ) (by exact_mod_cast hM)
    (m₁ - M, m₂ - M) Dst hDst1 with hpp
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow hY1 hζ0
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < csampQ β ε N := by linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hR0 := csmp4_R0 (β := β) hQ2
  obtain ⟨hmm0, hmm1⟩ := csmp4_mult_eq M m₁ m₂ hM₁ hM₂
  -- the multipliers
  have hmmI : ∀ i, (M : ℝ) ≤ (pp.mm i : ℝ) ∧ (pp.mm i : ℝ) ≤ 2 * M := by
    intro i
    have h : pp.mm i = csmp2Mult (M : ℤ) (m₁ - M, m₂ - M) ⟨i.val, i.isLt⟩ := rfl
    have hi : (⟨i.val, i.isLt⟩ : Fin 2) = 0 ∨ (⟨i.val, i.isLt⟩ : Fin 2) = 1 := by
      rcases i with ⟨v, hv⟩
      simp only [ccharShape] at hv
      interval_cases v <;> simp
    rcases hi with hi | hi
    · rw [h, hi, hmm0]
      constructor
      · have : (M : ℝ) ≤ m₁ := by exact_mod_cast hM₁
        exact_mod_cast this
      · have : (m₁ : ℝ) ≤ 2 * M := by exact_mod_cast hm₁.le
        exact_mod_cast this
    · rw [h, hi, hmm1]
      constructor
      · have : (M : ℝ) ≤ m₂ := by exact_mod_cast hM₂
        exact_mod_cast this
      · have : (m₂ : ℝ) ≤ 2 * M := by exact_mod_cast hm₂.le
        exact_mod_cast this
  have hmmD : ∀ i, pp.mm i = (m₁ : ℤ) ∨ pp.mm i = (m₂ : ℤ) := by
    intro i
    have h : pp.mm i = csmp2Mult (M : ℤ) (m₁ - M, m₂ - M) ⟨i.val, i.isLt⟩ := rfl
    have hi : (⟨i.val, i.isLt⟩ : Fin 2) = 0 ∨ (⟨i.val, i.isLt⟩ : Fin 2) = 1 := by
      rcases i with ⟨v, hv⟩
      simp only [ccharShape] at hv
      interval_cases v <;> simp
    rcases hi with hi | hi
    · left; rw [h, hi, hmm0]
    · right; rw [h, hi, hmm1]
  -- the copies
  have hVeq : ∀ i j (z : ℝ), csmp4V pp i j z = csmp2PolyR s (csmp4A P) (csmp4Bp P)
      ((pp.mm i : ℝ) * z + (ccharEnum S j : ℝ)) + (b (ccharEnum S j) : ℝ) := fun i j z => rfl
  have htoNat : ∀ n : ℕ, ((Anat : ℤ) + n).toNat = Anat + n := fun n => by
    rw [show ((Anat : ℤ) + n) = ((Anat + n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hpos : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, ∀ j ∈ S,
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (((m * (Anat + n) : ℕ) : ℝ) + j) :=
    fun m hm n j _ => (hRmono _ _ (by
      have : (Anat : ℝ) ≤ ((m * (Anat + n) : ℕ) : ℝ) := by
        have : Anat ≤ m * (Anat + n) := le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ hm)
        exact_mod_cast this
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith) le_rfl).1
  have hGact : ∀ n < L, (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
      (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y)))
        ((Anat : ℤ) + n).toNat =
      cnegSAct lam sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
        (((Anat : ℤ) + n : ℤ) : ℝ) := by
    intro n _
    have h := cnegS_act_two (sh := sh) rfl lam P hPI S b θ Q₀ pp rfl rfl (fun j => rfl) rfl
      rfl rfl m₁ m₂ (Anat + n) hmm0 hmm1 (hpos m₁ (le_trans hM hM₁) n)
      (hpos m₂ (le_trans hM hM₂) n)
    simp only
    rw [htoNat, show (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) by push_cast; ring, h]
  have hmonoB : ∀ i j (z z' : ℤ), (Anat : ℤ) ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) ∧ csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ) := by
    intro i j z z' hz hzz'
    rw [hVeq, hVeq]
    obtain ⟨hmiM, -⟩ := hmmI i
    have hmi1 : (1 : ℝ) ≤ pp.mm i := hMr.trans hmiM
    have hz' : (Anat : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hzz : (z : ℝ) ≤ (z' : ℝ) := by exact_mod_cast hzz'
    have hj : (0 : ℝ) ≤ ccharEnum S j := Nat.cast_nonneg _
    have hz0 : (0 : ℝ) ≤ z := by linarith
    have hmz : (z : ℝ) ≤ (pp.mm i : ℝ) * z := le_mul_of_one_le_left hz0 hmi1
    have hx : x₀ ≤ (pp.mm i : ℝ) * z + ccharEnum S j := by linarith
    have hxx : (pp.mm i : ℝ) * z + ccharEnum S j ≤ (pp.mm i : ℝ) * z' + ccharEnum S j := by
      have := mul_le_mul_of_nonneg_left hzz (show (0 : ℝ) ≤ pp.mm i by linarith)
      linarith
    obtain ⟨h0, h1⟩ := hRmono _ _ hx hxx
    have hb0 : (0 : ℝ) ≤ b (ccharEnum S j) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  -- the translates
  set U := ⌊Y ^ (2 * τ)⌋₊ with hU_def
  set T := csampT β ε N with hT_def
  set wm := ⌊N ^ 2⌋₊ + Dst * U * T with hwm_def
  have hY2τ : 1 ≤ Y ^ (2 * τ) := Real.one_le_rpow hY1 (by linarith [csmp3Tau_pos s])
  have hN3 : N ^ (3 : ℝ) = N ^ 3 := Real.rpow_natCast N 3
  have hwm : (wm : ℝ) + 1 ≤ 3 * N ^ (3 : ℝ) * Y ^ (2 * τ) := by
    have h1 : ((⌊N ^ 2⌋₊ : ℕ) : ℝ) ≤ N ^ 2 := Nat.floor_le (by positivity)
    have h2 : (U : ℝ) ≤ Y ^ (2 * τ) := Nat.floor_le (by positivity)
    have h3 : (wm : ℝ) = (⌊N ^ 2⌋₊ : ℝ) + (Dst : ℝ) * U * T := by rw [hwm_def]; push_cast; ring
    have hD : (Dst : ℝ) ≤ N ^ 2 := hDstN
    have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ Dst := Nat.cast_nonneg _
    have h4 : (Dst : ℝ) * U * T ≤ N ^ 2 * Y ^ (2 * τ) * N := by
      apply mul_le_mul (mul_le_mul hD h2 hU0 (by positivity)) hTN hT0 (by positivity)
    have h5 : N ^ 2 ≤ N ^ 3 * Y ^ (2 * τ) := by
      have : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
      exact le_trans this (le_mul_of_one_le_right (by positivity) hY2τ)
    have h6 : 1 ≤ N ^ 3 * Y ^ (2 * τ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) hY2τ
    have h7 : N ^ 2 * Y ^ (2 * τ) * N = N ^ 3 * Y ^ (2 * τ) := by ring
    rw [h3, hN3]
    linarith
  have hwmY' : (wm : ℝ) ≤ Y := by linarith
  set Λ : ℝ := (M : ℝ) * Y with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hGbB : ∀ i j, csmp4V pp i j (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) -
      csmp4V pp i j ((Anat : ℤ) : ℝ) ≤ 2 * CR * (9 * Λ) ^ s := by
    intro i j
    rw [hVeq, hVeq]
    obtain ⟨hmiM, hmi2⟩ := hmmI i
    have hmi1 : (1 : ℝ) ≤ pp.mm i := hMr.trans hmiM
    set x1 : ℝ := (pp.mm i : ℝ) * (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) + ccharEnum S j
    set x2 : ℝ := (pp.mm i : ℝ) * (((Anat : ℤ) : ℤ) : ℝ) + ccharEnum S j
    have hj : (0 : ℝ) ≤ ccharEnum S j := Nat.cast_nonneg _
    have hA1 : (1 : ℝ) ≤ Anat := le_trans hY1 hAY
    have hx2 : 1 ≤ x2 := by
      simp only [x2]; push_cast
      have : (1 : ℝ) ≤ (pp.mm i : ℝ) * Anat := one_le_mul_of_one_le_of_one_le hmi1 hA1
      linarith
    have hLw : (0 : ℝ) ≤ L + wm := by positivity
    have hx12 : x2 ≤ x1 := by
      simp only [x1, x2]; push_cast
      have : (pp.mm i : ℝ) * Anat ≤ (pp.mm i : ℝ) * (Anat + (L + wm)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hx1 : x1 ≤ 9 * Λ := by
      simp only [x1]; push_cast
      have h0 := hjjJ j
      have h1 : (Anat : ℝ) + (L + wm) ≤ 4 * Y := by linarith
      have h2 : (pp.mm i : ℝ) * (Anat + (L + wm)) ≤ (2 * M) * (4 * Y) :=
        mul_le_mul hmi2 h1 (by positivity) (by positivity)
      have h3 : (2 * (M : ℝ)) * (4 * Y) = 8 * Λ := by rw [hΛ]; ring
      have h4 : Y ≤ Λ := le_mul_of_one_le_left hY0.le hMr
      linarith
    have hp1 : x1 ^ s ≤ (9 * Λ) ^ s := pow_le_pow_left₀ (by linarith) hx1 s
    have hp2 : x2 ^ s ≤ x1 ^ s := pow_le_pow_left₀ (by linarith) hx12 s
    have e1 := hCR x1 (by linarith)
    have e2 := hCR x2 hx2
    have e1' := (abs_le.mp e1).2
    have e2' := (abs_le.mp e2).1
    have f1 := mul_le_mul_of_nonneg_left hp1 hCR0
    have f2 := mul_le_mul_of_nonneg_left hp2 hCR0
    linarith
  -- integrality and the entry labels
  have hdivB : ∀ x : ℤ, (pp.Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), pp.a l * x ^ l :=
    csmp4_hint hPI
  have hintB : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → ∃ v : ℤ, 0 ≤ v ∧ csmp4V pp i j (z : ℝ) = v := by
    intro i j z hz
    obtain ⟨v, hv⟩ := cnegT_V_int pp hdivB i j z
    refine ⟨v, ?_, hv⟩
    have := (hmonoB i j z z hz le_rfl).1
    rw [hv] at this; exact_mod_cast this
  have hρ0 := csep_rho_pos hP hd
  have hBp0 : (0 : ℝ) < csmp4Bp P := by exact_mod_cast csmp4Bp_pos P
  have hentB : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      Jm * W ≤ ccharEntryIndex β (csmp4V pp i j (z : ℝ)) := by
    intro i j z hz
    obtain ⟨v, hv0, hv⟩ := hintB i j z hz
    rw [hv]
    apply cnegS_entry_ge hP hd hv0
    obtain ⟨hmiM, -⟩ := hmmI i
    have hz' : (Anat : ℝ) ≤ z := by exact_mod_cast hz
    have hj0 : (0 : ℝ) ≤ ccharEnum S j := Nat.cast_nonneg _
    have hxX : Λ ≤ (pp.mm i : ℝ) * z + ccharEnum S j := by
      have := mul_le_mul hmiM (hAY.trans hz') hY0.le (by linarith)
      rw [hΛ]; linarith only [this, hj0]
    have hR := hRlow _ (hx₁.trans hxX)
    have hvge : Λ ^ s / (2 * csmp4Bp P) ≤ (v : ℝ) := by
      rw [← hv, hVeq]
      have h1 : Λ ^ s ≤ ((pp.mm i : ℝ) * z + ccharEnum S j) ^ s :=
        pow_le_pow_left₀ hΛ0.le hxX s
      have hb0 : (0 : ℝ) ≤ b (ccharEnum S j) := Nat.cast_nonneg _
      have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * csmp4Bp P)
      linarith only [this, hR, hb0]
    exact cnegT_entry_lt hentry hJlo hvge (pow_nonneg hρ0.le _) hBp0
  have hJm : Jm < cnegHm β ε N + cnegUpperCount sh ε N := by
    show Jm < cnegHm β ε N + (csampUpperCount β Lstar ε N + 1 - cnegHm β ε N)
    omega
  -- the representation
  have hG : ∀ n, ‖(fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
      (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y))) n‖ ≤ 1 :=
    fun n => le_of_eq (by simp only [cnegF, eR_eq_e, norm_mul, Complex.norm_conj, norm_e,
      mul_one])
  have hrep := cnegT_rep_boxJ (k := k) (θ := θ) hP hd hcode hδsp hsp lam hYnn hY0 pp Q₀ hQ₀
    (Anat : ℤ) (by positivity) L bad U (csmp4WII β s N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))) hw
    (Wmax := N ^ (csmp3K0 β s : ℝ)) (fun y u => csmp4_WII_le hN1 _ y u) hPLH htr hR0 read
    cellBad hread hWdec Jt Jm hA1H hAm hW0 hr₀ hHJ hJU hHm hJm hintB hentB hmonoB hGbB
    (fun m => cnegT_upV_le hρ0.le _ m) _ hG hGact J hsub
  refine cnegS_rep_mono hrep ?_
  have hng : ((sh.ng : ℕ) : ℝ) = 2 := by simp [hsh, ccharShape]
  have hnS : ((sh.nS : ℕ) : ℝ) = S.card := by simp [hsh, ccharShape]
  -- the grid-bad errors
  have hgb : (((Finset.range L).filter (fun n : ℕ =>
      csmp4GridBad pp (1 : Fld β) ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card : ℝ) ≤
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε N
            hR0 cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) := by
    have hinj : Set.InjOn (fun n : ℕ => Anat + n)
        ((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp (1 : Fld β) ε N hR0 cellBad Jt ((Anat : ℤ) + n)) :
            Set ℕ) :=
      fun x _ y _ hxy => by simpa using hxy
    have hle : ((Finset.range L).filter
        (fun n : ℕ => csmp4GridBad pp (1 : Fld β) ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card ≤
        ((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε N
            hR0 cellBad Jt ((m₂ : ℝ) * y))).card := by
      refine Finset.card_le_card_of_injOn (fun n : ℕ => Anat + n) (fun n hn => ?_) hinj
      rw [Finset.mem_coe, Finset.mem_filter] at hn
      rw [Finset.mem_coe, Finset.mem_filter]
      obtain ⟨hnL, hbadn⟩ := hn
      have hmem : Anat + n ∈ J := by
        have := hsub (Finset.mem_image_of_mem (fun n : ℕ => ((Anat : ℤ) + n).toNat) hnL)
        rwa [htoNat] at this
      obtain ⟨hy1, hy2⟩ := hJY _ hmem
      refine ⟨Finset.mem_Ico.mpr ⟨hy1, hy2⟩, ?_⟩
      obtain ⟨i, hi⟩ := csmp4_gridBad_GB pp (1 : Fld β) ε N hR0 cellBad Jt _ hbadn
      have hcast : (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hi
      rcases hmmD i with h | h
      · left; rw [h, Int.cast_natCast] at hi; exact hi
      · right; rw [h, Int.cast_natCast] at hi; exact hi
    exact_mod_cast hle
  have hgbN : (((Finset.range L).filter (fun n : ℕ =>
      cnegTNegBad pp ε N hR0 cellBad Jm ((Anat : ℤ) + n))).card : ℝ) ≤
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          cnegU4GBN sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε N hR0 cellBad Jm
            ((m₁ : ℝ) * y) ∨
          cnegU4GBN sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε N hR0 cellBad Jm
            ((m₂ : ℝ) * y))).card : ℝ) :=
    cnegU4_negBad_count pp ε N hR0 cellBad Jm m₁ m₂ hmmD Anat L Yn J hJY hsub
  have hE1 : 2 * (((Finset.range L).filter (fun n : ℕ =>
      csmp4GridBad pp (1 : Fld β) ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld β) : ℝ) ε N
            hR0 cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    linarith only [hgb]
  have hE1N : 2 * (((Finset.range L).filter (fun n : ℕ =>
      cnegTNegBad pp ε N hR0 cellBad Jm ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          cnegU4GBN sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε N hR0 cellBad Jm
            ((m₁ : ℝ) * y) ∨
          cnegU4GBN sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ε N hR0 cellBad Jm
            ((m₂ : ℝ) * y))).card : ℝ) / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    linarith only [hgbN]
  -- the terminal error
  have hβJ0 : 0 < β ^ (Jt * W) := pow_pos hβ0 _
  have hβJ : Λ ^ ((s : ℝ) - δ) ≤ β ^ (Jt * W) * csampQ β ε N ^ 2 := by
    have : β ^ ((Jt + 2) * W) = β ^ (Jt * W) * csampQ β ε N ^ 2 := by
      rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
    rw [← this]; exact hJt2
  have hXd : Λ ^ s = Λ ^ ((s : ℝ) - δ) * Λ ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hΛ0]; congr 1; ring
  have hXs : Λ ^ s / β ^ (Jt * W) ≤ csampQ β ε N ^ 2 * Λ ^ δ := by
    rw [div_le_iff₀ hβJ0, hXd]
    calc Λ ^ ((s : ℝ) - δ) * Λ ^ δ
        ≤ (β ^ (Jt * W) * csampQ β ε N ^ 2) * Λ ^ δ :=
          mul_le_mul_of_nonneg_right hβJ (Real.rpow_nonneg hΛ0.le _)
      _ = csampQ β ε N ^ 2 * Λ ^ δ * β ^ (Jt * W) := by ring
  have hQ2N : csampQ β ε N ^ 2 ≤ N ^ (2 * ε) := by
    have h1 : csampQ β ε N ^ 2 ≤ (N ^ ε) ^ 2 := pow_le_pow_left₀ hQ0.le hQN 2
    have h2 : (N ^ ε) ^ 2 = N ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    linarith
  set CG : ℝ := 2 * CR * 9 ^ s with hCG
  have hCG0 : 0 ≤ CG := by positivity
  set Gh : ℝ := 2 * CR * (9 * Λ) ^ s / β ^ (Jt * W) with hGh_def
  have hGh_eq : Gh = CG * (Λ ^ s / β ^ (Jt * W)) := by
    rw [hGh_def, hCG, mul_pow]; ring
  have hGh0 : 0 ≤ Gh := by
    rw [hGh_eq]; exact mul_nonneg hCG0 (div_nonneg (pow_nonneg hΛ0.le _) hβJ0.le)
  have hGh : Gh ≤ CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε) := by
    rw [hGh_eq]
    have h1 : Λ ^ s / β ^ (Jt * W) ≤ N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ)) :=
      hXs.trans (mul_le_mul hQ2N hΛδ (Real.rpow_nonneg hΛ0.le _)
        (Real.rpow_nonneg hN0.le _))
    calc CG * (Λ ^ s / β ^ (Jt * W)) ≤ CG * (N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hCG0
      _ = _ := by ring
  have hexp3 : ζ * ((csmp3K0 β s : ℝ) + 3 + 2 * ε) + 2 * τ + 2 * (1 / 100 : ℝ) ≤ 1 / 2 := by
    have : ζ * ((csmp3K0 β s : ℝ) + 3 + 2 * ε) ≤ ζ * ((csmp3K0 β s : ℝ) + 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hζ0
    linarith
  have hT3 := csmp4_T3 (wm := (wm : ℝ)) (nS := (2 * S.card : ℝ)) (K0 := (csmp3K0 β s : ℝ))
    hY1 hN hζ0 (Nat.cast_nonneg _) hwm hGh0 hGh hδsp (by positivity) hCG0 hε.le
    (by norm_num) (Nat.cast_nonneg _) hexp3
  have hE3 : ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y
      ≤ 1 / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    exact_mod_cast hdiff
  -- the frozen-index error
  have hM' := cnegS_dualM_nonneg (β := β)
  have hCUG0 : 0 ≤ CG * cnegSDualM β := mul_nonneg hCG0 hM'
  have hUG0 : 0 ≤ csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (9 * Λ) ^ s) :=
    mul_nonneg (mul_nonneg (pow_nonneg hρ0.le _) hM')
      (mul_nonneg (mul_nonneg (by norm_num) hCR0) (pow_nonneg (by linarith only [hΛ0]) _))
  have hUG : csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (9 * Λ) ^ s) ≤
      (CG * cnegSDualM β) * Y ^ (1 / 4 : ℝ) * N ^ ε := by
    have e : csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (9 * Λ) ^ s) =
        (CG * cnegSDualM β) * (csampRho β ^ (Jm * W) * Λ ^ s) := by
      rw [hCG, mul_pow]; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left hJhi hCUG0).trans (le_of_eq (by ring))
  have hexp4 : ζ * ((csmp3K0 β s : ℝ) + 3 + ε) + 2 * τ + 1 / 4 ≤ 1 / 2 := by
    have : ζ * ((csmp3K0 β s : ℝ) + 3 + ε) ≤ ζ * ((csmp3K0 β s : ℝ) + 5) :=
      mul_le_mul_of_nonneg_left (by linarith only [hε1]) hζ0
    linarith only [this, hζK, hτ]
  have hT4 := cnegT_T4 (wm := (wm : ℝ)) (nS := (2 * S.card : ℝ)) (d := (dimP β : ℝ))
    (K0 := (csmp3K0 β s : ℝ)) hY1 hN hζ0 (Nat.cast_nonneg _) hwm hUG0 hUG
    (by positivity) (Nat.cast_nonneg _) hCUG0 (by norm_num) hε.le
    (Nat.cast_nonneg _) hexp4
  have hppD : pp.Dst = Dst := rfl
  have hT3' : N ^ (csmp3K0 β s : ℝ) * ((sh.ng : ℕ) * (sh.nS : ℕ) * (((wm : ℕ) + 1 : ℝ) *
      ((Gh + 1) / δsp + 1))) / Y ≤
      3 * (2 * S.card : ℝ) * ((CG + 1 + δsp) / δsp) * Y ^ (-(1 / 2 : ℝ)) := by
    rw [hng, hnS]
    rw [show (2 : ℝ) * (S.card : ℝ) * (((wm : ℕ) + 1 : ℝ) * ((Gh + 1) / δsp + 1)) =
      1 * (2 * S.card) * (((wm : ℕ) + 1 : ℝ) * ((Gh + 1) / δsp + 1)) by ring]
    exact hT3
  have hT4' : N ^ (csmp3K0 β s : ℝ) * ((sh.ng : ℕ) * (sh.nS : ℕ) * ((wm : ℕ) *
      ((dimP β : ℝ) * (csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (9 * Λ) ^ s) + 1))))
        / Y ≤
      3 * (2 * S.card : ℝ) * (dimP β : ℝ) * (CG * cnegSDualM β + 1) * Y ^ (-(1 / 2 : ℝ)) := by
    rw [hng, hnS]
    rw [show (2 : ℝ) * (S.card : ℝ) * ((wm : ℕ) * ((dimP β : ℝ) *
        (csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (9 * Λ) ^ s) + 1))) =
      1 * (2 * S.card) * ((wm : ℕ) * ((dimP β : ℝ) *
        (csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (9 * Λ) ^ s) + 1))) by ring]
    exact hT4
  simp only [hppD]
  linarith only [hT3', hT4', hE1, hE1N, hE3]

end GelfondSarnak.PisotNumeration
