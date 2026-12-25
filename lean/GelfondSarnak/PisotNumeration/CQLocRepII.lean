import GelfondSarnak.PisotNumeration.CQLocTypeI
import GelfondSarnak.PisotNumeration.CSmp4RepII

/-!
# Paired quadratic words: the Type II local representation of one good pair

Paper, Proposition `c:quadratic-sampling`, Type II, as `csmp4_typeII_long`: for a good pair
`(m₁, m₂)` and every interval `J ⊆ [Y, 2Y)`, the normalized sum of `f(m₁ y) conj f(m₂ y)`,
`f = cnegF (cquadS β) …`, admits the paired local representation with error
`C N^{−2} + 2 gb(m₁, m₂)/Y + C' Y^{−1/2} + 1/Y`; here `gb` counts the grid-bad `y` for the joined
bad cells `cqlocBadU` of the positive and mirror readings.

* `cqloc_typeII_short`, `CQuadData.cqloc_typeII_long`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:quadratic-sampling, Type II: short intervals (empty data measure). -/
theorem cqloc_typeII_short (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (m₁ m₂ : ℕ) {ε Y N C cerr ζ : ℝ} (hN : N = Y ^ ζ)
    (hY1 : 1 ≤ Y) (hQ : 0 < csampQ β ε N) (Jf : Finset ℕ)
    (hcard : (Jf.card : ℝ) ≤ N ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) + 1)
    (hζ0 : 0 ≤ ζ) (hζK : ζ * (csmp3K0 β P.natDegree : ℝ) ^ 11 ≤ 1 / 2)
    (hC : 2 ≤ C) (hcerr : cerr ≤ 1 / 2) :
    CQuadLocalRep (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε N k θ (ccharEnum S) Y
      (fun y => cnegF (cquadS β) P S b θ Q₀ (m₁ * y) *
        conj (cnegF (cquadS β) P S b θ Q₀ (m₂ * y))) Jf
      (C * Y ^ (-cerr)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hG : ∀ n, ‖(fun y => cnegF (cquadS β) P S b θ Q₀ (m₁ * y) *
      conj (cnegF (cquadS β) P S b θ Q₀ (m₂ * y))) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [cnegF, eR_eq_e, norm_mul, Complex.norm_conj, norm_e, mul_one])
  have hplh := csmp4_plh_empty (1 : Fld β)
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num) hQ
  have h0 := cqloc_rep_empty (k := k) (θ := θ) (en := ccharEnum S) (J := Jf) hplh hY0 hG
  refine cqloc_rep_mono h0 ?_
  have h1 := csmp4_short hY1 hN hζ0 (by positivity) hcard hζK
  have h2 : (2 : ℝ) * Y ^ (-cerr) ≤ C * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hY0.le _)
  have h3 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 hcerr
  linarith only [h1, h2, h3]

namespace CQuadData

variable (q : CQuadData)


set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:quadratic-sampling, Type II: one long box of a good pair represented on `J` by
the paired local data; the grid-bad points are bounded by the pair count `gb(m₁, m₂)` over
`[Y, 2Y)` for the joined bad cells of the positive and mirror readings. -/
theorem cqloc_typeII_long (hcode : CTorCodeStatement q.β) (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu q.β < Lstar) (jstar : Fin S.card)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (M m₁ m₂ Yn : ℕ)
    (hM : 1 ≤ M) (hM₁ : M ≤ m₁) (hM₂ : M ≤ m₂) (hm₁ : m₁ < 2 * M) (hm₂ : m₂ < 2 * M)
    {ε N ζ δ : ℝ} (hN : N = (Yn : ℝ) ^ ζ) (hε : 0 < ε) (hY1 : 1 ≤ (Yn : ℝ))
    (J : Finset ℕ) (hJY : ∀ y ∈ J, Yn ≤ y ∧ y < 2 * Yn) (Anat L : ℕ) (hAY : (Yn : ℝ) ≤ Anat)
    (hLY : (L : ℝ) ≤ Yn) (hAL : (Anat : ℝ) + L ≤ 2 * Yn + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hDst1 : 1 ≤ csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^ csampM0 q.β ε N))
    (bad : Finset ℤ) {Cbox : ℝ}
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖((Yn : ℝ) : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - ((Yn : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ ⌊N ^ 2⌋₊
              (csampT q.β ε N) (csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^ csampM0 q.β ε N))
              (csmp4WII q.β P.natDegree N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))
                ((Anat : ℤ) + n)) F ((Anat : ℤ) + n)‖ ≤ Cbox * N ^ (-2 : ℝ))
    (hYnn : 0 ≤ (Yn : ℝ))
    (hw : ∀ y u, 0 ≤ csmp4WII q.β P.natDegree N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M)) y u)
    (hPLH : PisotLocalHypotheses (1 : Fld q.β)
      (ccharShape q.β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N
      (csmp2Data (csmp4PPII P hP1 hlead S jstar υ Lstar hυ hL b (M : ℤ) (by exact_mod_cast hM)
          (m₁ - M, m₂ - M) _ hDst1)
        (csmp3Jg (Anat : ℤ) L bad) ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ Yn hYnn
        (csmp4WII q.β P.natDegree N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))) hw))
    (readP : (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (badP : Set (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊))
    (hreadP : ∀ g ∉ badP, ∀ x ∈ ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding q.β x (2 * csampW q.β ε N), κ.word.drop (csampW q.β ε N) = readP g)
    (readM : ℕ → (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (badM : ℕ → Set (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊))
    (hreadM : ∀ r g, g ∉ badM r → ∀ v : ℕ,
      ctorProj (physPoint q.β (-((v : ℝ) / q.β ^ ((r + 1) * csampW q.β ε N)))) ∈
        ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g →
      readM r g = cqlocMirWord q.β v r (csampW q.β ε N))
    {δsp : ℝ} (hδsp : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊q.β⌋₊) → (∀ d ∈ l', d ≤ ⌊q.β⌋₊) →
      hornerR q.β l ≠ hornerR q.β l' → δsp ≤ |hornerR q.β l - hornerR q.β l'|)
    {x₀ : ℝ} (hRmono : ∀ x x', x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
          csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hx₀Y : x₀ ≤ Yn) {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    {JS : ℝ} (hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS) (hJSY : JS ≤ Yn)
    (hT1 : 1 ≤ csampT q.β ε N) (hTN : (csampT q.β ε N : ℝ) ≤ N)
    (hDstN : ((csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^ csampM0 q.β ε N) : ℕ) : ℝ) ≤ N ^ 2)
    (hA1 : 1 ≤ csampA1 q.β) (hA1H : csampA1 q.β ≤ csampH q.β ε N) (hW0 : 0 < csampW q.β ε N)
    (htail : (⌊q.β⌋₊ : ℝ) * ((1 / q.β) ^ csampW q.β ε N / (1 - 1 / q.β)) ≤ 1 / 2)
    (hr₀ : ∃ r₀, csampA1 q.β < r₀ ∧ r₀ ≤ csampH q.β ε N ∧
      r₀ * csampW q.β ε N = csampK q.β ε N + csampW q.β ε N)
    (hQ2 : 2 ≤ csampQ q.β ε N) (hQN : csampQ q.β ε N ≤ N ^ ε)
    (Jt : ℕ) (hHJ : csampH q.β ε N + 1 ≤ Jt)
    (hJU : Jt ≤ csampH q.β ε N + clocUpperCount
      (ccharShape q.β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N)
    (hJt2 : ((M : ℝ) * Yn) ^ ((P.natDegree : ℝ) - δ) ≤
      q.β ^ ((Jt + 2) * csampW q.β ε N))
    (hΛδ : ((M : ℝ) * Yn) ^ δ ≤ (Yn : ℝ) ^ (2 * (1 / 100 : ℝ)))
    (hwmY : 3 * N ^ (3 : ℝ) * (Yn : ℝ) ^ (2 * csmp3Tau P.natDegree) ≤ Yn)
    (hζ0 : 0 ≤ ζ)
    (hζK : ζ * ((csmp3K0 q.β P.natDegree : ℝ) + 5) ≤ csmp3Tau P.natDegree)
    (hτ : csmp3Tau P.natDegree ≤ 1 / 200) (hε1 : ε ≤ 1 / 100) :
    CQuadLocalRep (ccharShape q.β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε N k θ (ccharEnum S) Yn
      (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y) * conj (cnegF (cquadS q.β) P S b θ Q₀ (m₂ * y))) J
      (Cbox * N ^ (-2 : ℝ) +
        2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB (ccharShape q.β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
            hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε N
            (csmp4_R0 hQ2) (cqlocBadU badP badM (Finset.Icc (csampH q.β ε N + 1) Jt)) Jt
            ((m₁ : ℝ) * y) ∨
          csmp4GB (ccharShape q.β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
            hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε N
            (csmp4_R0 hQ2) (cqlocBadU badP badM (Finset.Icc (csampH q.β ε N + 1) Jt)) Jt
            ((m₂ : ℝ) * y))).card : ℝ) / Yn +
        (3 * (2 * S.card : ℝ) * ((2 * CR * 9 ^ P.natDegree + 1 + δsp) / δsp) +
          3 * (2 * S.card : ℝ) * ((4 * q.β * (2 * CR * 9 ^ P.natDegree) + 1 + 1) / 1)) *
          (Yn : ℝ) ^ (-(1 / 2 : ℝ)) + 1 / Yn) := by
  have hβ : 1 < q.β := q.one_lt
  have hβ0 : 0 < q.β := by linarith
  set Y : ℝ := (Yn : ℝ) with hYdef
  set s := P.natDegree with hs_def
  set τ := csmp3Tau s with hτ_def
  set W := csampW q.β ε N with hW_def
  set H := csampH q.β ε N with hH_def
  set sh := ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL with hsh
  set Dst := csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^ csampM0 q.β ε N) with hDst_def
  set pp := csmp4PPII P hP1 hlead S jstar υ Lstar hυ hL b (M : ℤ) (by exact_mod_cast hM)
    (m₁ - M, m₂ - M) Dst hDst1 with hpp
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow hY1 hζ0
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < csampQ q.β ε N := by linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hR0 := csmp4_R0 (β := q.β) hQ2
  obtain ⟨hmm0, hmm1⟩ := csmp4_mult_eq M m₁ m₂ hM₁ hM₂
  -- the multipliers
  have hmmI : ∀ i, (1 : ℝ) ≤ (pp.mm i : ℝ) ∧ (pp.mm i : ℝ) ≤ 2 * M := by
    intro i
    have h : pp.mm i = csmp2Mult (M : ℤ) (m₁ - M, m₂ - M) ⟨i.val, i.isLt⟩ := rfl
    have hi : (⟨i.val, i.isLt⟩ : Fin 2) = 0 ∨ (⟨i.val, i.isLt⟩ : Fin 2) = 1 := by
      rcases i with ⟨v, hv⟩
      simp only [ccharShape] at hv
      interval_cases v <;> simp
    rcases hi with hi | hi
    · rw [h, hi, hmm0]
      constructor
      · have : (1 : ℝ) ≤ m₁ := by exact_mod_cast (le_trans hM hM₁)
        exact_mod_cast this
      · have : (m₁ : ℝ) ≤ 2 * M := by exact_mod_cast hm₁.le
        exact_mod_cast this
    · rw [h, hi, hmm1]
      constructor
      · have : (1 : ℝ) ≤ m₂ := by exact_mod_cast (le_trans hM hM₂)
        exact_mod_cast this
      · have : (m₂ : ℝ) ≤ 2 * M := by exact_mod_cast hm₂.le
        exact_mod_cast this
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
  have hGact : ∀ n < L, (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y) *
      conj (cnegF (cquadS q.β) P S b θ Q₀ (m₂ * y))) ((Anat : ℤ) + n).toNat =
      cqlocAct sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
        (((Anat : ℤ) + n : ℤ) : ℝ) := by
    intro n _
    have h := cqloc_act_two (sh := sh) rfl P hPI S b θ Q₀ pp rfl rfl (fun j => rfl) rfl rfl
      rfl m₁ m₂ (Anat + n) hmm0 hmm1 (hpos m₁ (le_trans hM hM₁) n)
      (hpos m₂ (le_trans hM hM₂) n)
    simp only
    rw [htoNat, show (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) by push_cast; ring, h]
  have hmono : ∀ i j (z z' : ℤ), (Anat : ℤ) ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) ∧ csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ) := by
    intro i j z z' hz hzz'
    rw [hVeq, hVeq]
    obtain ⟨hmi1, -⟩ := hmmI i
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
  have hnat : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → ∃ n : ℕ, csmp4V pp i j (z : ℝ) = n := by
    intro i j z hz
    have hz0 : 0 ≤ z := le_trans (by positivity) hz
    obtain ⟨zn, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    obtain ⟨hmi1, -⟩ := hmmI i
    have hmi0 : 0 ≤ pp.mm i := by
      have : (0 : ℝ) ≤ (pp.mm i : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨mn, hmn⟩ := Int.eq_ofNat_of_zero_le hmi0
    rw [hVeq]
    have hcast : (pp.mm i : ℝ) * (((zn : ℤ) : ℝ)) + (ccharEnum S j : ℝ) =
        ((mn * zn + ccharEnum S j : ℕ) : ℝ) := by rw [hmn]; push_cast; ring
    rw [hcast]
    refine cqloc_V_nat hPI (b (ccharEnum S j)) _ (hRmono _ _ ?_ le_rfl).1
    have h1 : (Anat : ℝ) ≤ zn := by exact_mod_cast hz
    have hmn1 : 1 ≤ mn := by
      rw [hmn] at hmi1
      have : (1 : ℝ) ≤ (mn : ℝ) := by exact_mod_cast hmi1
      exact_mod_cast this
    have h2 : (zn : ℝ) ≤ ((mn * zn + ccharEnum S j : ℕ) : ℝ) := by
      have : zn ≤ mn * zn + ccharEnum S j :=
        le_trans (Nat.le_mul_of_pos_left _ hmn1) (Nat.le_add_right _ _)
      exact_mod_cast this
    linarith
  -- the translates
  set U := ⌊Y ^ (2 * τ)⌋₊ with hU_def
  set T := csampT q.β ε N with hT_def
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
  have hYΛ : Y ≤ Λ := le_mul_of_one_le_left hY0.le hMr
  have hGb : ∀ i j, csmp4V pp i j (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) -
      csmp4V pp i j ((Anat : ℤ) : ℝ) ≤ 2 * CR * (9 * Λ) ^ s := by
    intro i j
    rw [hVeq, hVeq]
    obtain ⟨hmi1, hmi2⟩ := hmmI i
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
  -- the representation
  have hG : ∀ n, ‖(fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y) *
      conj (cnegF (cquadS q.β) P S b θ Q₀ (m₂ * y))) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [cnegF, eR_eq_e, norm_mul, Complex.norm_conj, norm_e, mul_one])
  have hrep := q.cqloc_rep_boxJ (k := k) (θ := θ) hcode hδsp hsp hYnn hY0 pp Q₀ hQ₀
    (Anat : ℤ) (by positivity) L bad U (csmp4WII q.β s N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))) hw
    (Wmax := N ^ (csmp3K0 q.β s : ℝ)) (fun y u => csmp4_WII_le hN1 _ y u) hPLH htr hR0 readP
    badP hreadP readM badM hreadM Jt hA1 hA1H hW0 hr₀ hHJ hJU htail hnat hmono hGb _ hG hGact J
    hsub
  refine cqloc_rep_mono hrep ?_
  set cellBad := cqlocBadU badP badM (Finset.Icc (csampH q.β ε N + 1) Jt) with hcellBad
  have hng : ((sh.ng : ℕ) : ℝ) = 2 := by simp [hsh, ccharShape]
  have hnS : ((sh.nS : ℕ) : ℝ) = S.card := by simp [hsh, ccharShape]
  -- the grid-bad error
  have hgb : (((Finset.range L).filter
      (fun n : ℕ => cqlocGridBad pp ε N hR0 badP badM Jt ((Anat : ℤ) + n))).card : ℝ) ≤
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε N
            hR0 cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) := by
    have hinj : Set.InjOn (fun n : ℕ => Anat + n)
        ((Finset.range L).filter
          (fun n : ℕ => cqlocGridBad pp ε N hR0 badP badM Jt ((Anat : ℤ) + n)) : Set ℕ) :=
      fun x _ y _ hxy => by simpa using hxy
    have hle : ((Finset.range L).filter
        (fun n : ℕ => cqlocGridBad pp ε N hR0 badP badM Jt ((Anat : ℤ) + n))).card ≤
        ((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε N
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
      obtain ⟨i, hi⟩ := csmp4_gridBad_GB pp 1 ε N hR0 cellBad Jt _
        (cqloc_gridBad_sub pp ε N hR0 badP badM Jt _ hbadn)
      have hcast : (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hi
      have hi' : (⟨i.val, i.isLt⟩ : Fin 2) = 0 ∨ (⟨i.val, i.isLt⟩ : Fin 2) = 1 := by
        rcases i with ⟨v, hv⟩
        simp only [ccharShape] at hv
        interval_cases v <;> simp
      have hmmi : pp.mm i = csmp2Mult (M : ℤ) (m₁ - M, m₂ - M) ⟨i.val, i.isLt⟩ := rfl
      rcases hi' with h0 | h1
      · left
        rw [hmmi, h0, hmm0, Int.cast_natCast] at hi
        exact hi
      · right
        rw [hmmi, h1, hmm1, Int.cast_natCast] at hi
        exact hi
    exact_mod_cast hle
  -- the terminal error
  have hβJ0 : 0 < q.β ^ (Jt * W) := pow_pos hβ0 _
  have hβJ : Λ ^ ((s : ℝ) - δ) ≤ q.β ^ (Jt * W) * csampQ q.β ε N ^ 2 := by
    have : q.β ^ ((Jt + 2) * W) = q.β ^ (Jt * W) * csampQ q.β ε N ^ 2 := by
      rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
    rw [← this]; exact hJt2
  have hXd : Λ ^ s = Λ ^ ((s : ℝ) - δ) * Λ ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hΛ0]; congr 1; ring
  have hXs : Λ ^ s / q.β ^ (Jt * W) ≤ csampQ q.β ε N ^ 2 * Λ ^ δ := by
    rw [div_le_iff₀ hβJ0, hXd]
    calc Λ ^ ((s : ℝ) - δ) * Λ ^ δ
        ≤ (q.β ^ (Jt * W) * csampQ q.β ε N ^ 2) * Λ ^ δ :=
          mul_le_mul_of_nonneg_right hβJ (Real.rpow_nonneg hΛ0.le _)
      _ = csampQ q.β ε N ^ 2 * Λ ^ δ * q.β ^ (Jt * W) := by ring
  have hQ2N : csampQ q.β ε N ^ 2 ≤ N ^ (2 * ε) := by
    have h1 : csampQ q.β ε N ^ 2 ≤ (N ^ ε) ^ 2 := pow_le_pow_left₀ hQ0.le hQN 2
    have h2 : (N ^ ε) ^ 2 = N ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    linarith
  set CG : ℝ := 2 * CR * 9 ^ s with hCG
  have hCG0 : 0 ≤ CG := by positivity
  set Gh : ℝ := 2 * CR * (9 * Λ) ^ s / q.β ^ (Jt * W) with hGh_def
  have hGh_eq : Gh = CG * (Λ ^ s / q.β ^ (Jt * W)) := by
    rw [hGh_def, hCG, mul_pow]; ring
  have hGh0 : 0 ≤ Gh := by
    rw [hGh_eq]; exact mul_nonneg hCG0 (div_nonneg (pow_nonneg hΛ0.le _) hβJ0.le)
  have hGh : Gh ≤ CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε) := by
    rw [hGh_eq]
    have h1 : Λ ^ s / q.β ^ (Jt * W) ≤ N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ)) :=
      hXs.trans (mul_le_mul hQ2N hΛδ (Real.rpow_nonneg hΛ0.le _)
        (Real.rpow_nonneg hN0.le _))
    calc CG * (Λ ^ s / q.β ^ (Jt * W)) ≤ CG * (N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hCG0
      _ = _ := by ring
  have hexp3 : ζ * ((csmp3K0 q.β s : ℝ) + 3 + 2 * ε) + 2 * τ + 2 * (1 / 100 : ℝ) ≤ 1 / 2 := by
    have : ζ * ((csmp3K0 q.β s : ℝ) + 3 + 2 * ε) ≤ ζ * ((csmp3K0 q.β s : ℝ) + 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hζ0
    linarith
  have hT3 := csmp4_T3 (wm := (wm : ℝ)) (nS := (2 * S.card : ℝ)) (K0 := (csmp3K0 q.β s : ℝ))
    hY1 hN hζ0 (Nat.cast_nonneg _) hwm hGh0 hGh hδsp (by positivity) hCG0 hε.le
    (by norm_num) (Nat.cast_nonneg _) hexp3
  have hE3 : ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y
      ≤ 1 / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    exact_mod_cast hdiff
  have hE1 : 2 * (((Finset.range L).filter
      (fun n : ℕ => cqlocGridBad pp ε N hR0 badP badM Jt ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε N
            hR0 cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    linarith
  have hppD : pp.Dst = Dst := rfl
  have hT3' : N ^ (csmp3K0 q.β s : ℝ) * ((sh.ng : ℕ) * (sh.nS : ℕ) * (((wm : ℕ) + 1 : ℝ) *
      ((Gh + 1) / δsp + 1))) / Y ≤
      3 * (2 * S.card : ℝ) * ((CG + 1 + δsp) / δsp) * Y ^ (-(1 / 2 : ℝ)) := by
    rw [hng, hnS]
    have e : (2 : ℝ) * S.card = 1 * (2 * S.card) := by ring
    rw [show (2 : ℝ) * (S.card : ℝ) * (((wm : ℕ) + 1 : ℝ) * ((Gh + 1) / δsp + 1)) =
      1 * (2 * S.card) * (((wm : ℕ) + 1 : ℝ) * ((Gh + 1) / δsp + 1)) by ring]
    exact hT3
  -- the frozen-index error
  have h4b : (0 : ℝ) ≤ 4 * q.β := by positivity
  have hGh4 : 4 * q.β * Gh ≤ 4 * q.β * CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε) := by
    have := mul_le_mul_of_nonneg_left hGh h4b
    calc 4 * q.β * Gh ≤ 4 * q.β * (CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε)) := this
      _ = _ := by ring
  have hT4 := csmp4_T3 (wm := (wm : ℝ)) (nS := (2 * S.card : ℝ)) (K0 := (csmp3K0 q.β s : ℝ))
    (Gh := 4 * q.β * Gh) (δsp := 1) (CG := 4 * q.β * CG)
    hY1 hN hζ0 (Nat.cast_nonneg _) hwm (mul_nonneg h4b hGh0) hGh4 one_pos
    (by positivity) (mul_nonneg h4b hCG0) hε.le (by norm_num) (Nat.cast_nonneg _) hexp3
  have hJW1 : 1 ≤ Jt * W := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hpowJ : q.β ^ (Jt * W) = q.β ^ (Jt * W - 1) * q.β := by
    rw [← pow_succ, Nat.sub_add_cancel hJW1]
  have hidx_eq : 4 * (2 * CR * (9 * Λ) ^ s) / q.β ^ (Jt * W - 1) = 4 * q.β * Gh := by
    rw [hGh_def, hpowJ]
    have : q.β ^ (Jt * W - 1) ≠ 0 := pow_ne_zero _ hβ0.ne'
    field_simp
  have hNK : 0 ≤ N ^ (csmp3K0 q.β s : ℝ) := Real.rpow_nonneg hN0.le _
  have hT4' : N ^ (csmp3K0 q.β s : ℝ) * ((sh.ng : ℕ) * (sh.nS : ℕ) * (((wm : ℕ) : ℝ) *
      (4 * (2 * CR * (9 * Λ) ^ s) / q.β ^ (Jt * W - 1) + 1))) / Y ≤
      3 * (2 * S.card : ℝ) * ((4 * q.β * CG + 1 + 1) / 1) * Y ^ (-(1 / 2 : ℝ)) := by
    rw [hng, hnS, hidx_eq]
    refine le_trans ?_ hT4
    apply div_le_div_of_nonneg_right _ hY0.le
    apply mul_le_mul_of_nonneg_left _ hNK
    rw [div_one]
    have hx : 0 ≤ 4 * q.β * Gh := mul_nonneg h4b hGh0
    have hw0 : (0 : ℝ) ≤ ((wm : ℕ) : ℝ) := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have e : (2 : ℝ) * S.card * (((wm : ℕ) : ℝ) * (4 * q.β * Gh + 1)) ≤
        1 * (2 * S.card) * ((((wm : ℕ) : ℝ) + 1) * (4 * q.β * Gh + 1 + 1)) := by
      have h1 : ((wm : ℕ) : ℝ) * (4 * q.β * Gh + 1) ≤
          (((wm : ℕ) : ℝ) + 1) * (4 * q.β * Gh + 1 + 1) := by linarith only [hx, hw0]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * S.card)
      linarith only [this]
    exact e
  simp only [hppD]
  have hsplit : ∀ A B : ℝ, N ^ (csmp3K0 q.β s : ℝ) * (A + B) / Y =
      N ^ (csmp3K0 q.β s : ℝ) * A / Y + N ^ (csmp3K0 q.β s : ℝ) * B / Y := fun A B => by ring
  rw [hsplit]
  linarith only [hT3', hT4', hE1, hE3]

end CQuadData

end GelfondSarnak.PisotNumeration
