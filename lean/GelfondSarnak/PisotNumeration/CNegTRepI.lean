import GelfondSarnak.PisotNumeration.CNegTRepAux

/-!
# Case (B) sampling: one long Type I box

Paper, Proposition `c:arithmetic-sampling`, case (B), Type I (`g = 1`, `Y = X/m_1`): the
analogue of `csmp4_typeI_long`. A long box `[A, A + L)` contained in the summation interval
`J` (up to one point) is represented with the local representation of case (B), given the
tests of case (B) for its data (`CNegLocalHyp`) and the translation error. Besides the errors
of case (P) (positive grid cells, terminal changes), there are the negative grid cells
(`cnegT_grid_neg`, from a lower bound of the negative frequencies), and the changes of the
frozen index of the deep reading at the label `J_-` (`cnegT_idx_card`, `cnegT_T4`), where
`Y^{1/4} ≤ ρ^{J_- W} X^s ≤ Y^{1/4} N^ε`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type I: one long box represented on `J`. -/
theorem cnegT_typeI_long (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (lam : ℝ → ℤ) (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (k : ℕ) {υ Lstar sB Cd C1 CF : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (m₁ : ℕ)
    (hm₁ : 1 ≤ m₁) {ε X Y N : ℝ} (hN : N = Y ^ csmp3Zeta1 β P.natDegree) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hXY : X = m₁ * Y) (hY1 : 1 ≤ Y) (hXY2 : X ≤ Y ^ 2)
    (J : Finset ℕ) (Anat L : ℕ) (hAY : Y ≤ Anat) (hLY : (L : ℝ) ≤ Y)
    (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hDst1 : 1 ≤ csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N))
    (bad : Finset ℤ) {Cbox : ℝ}
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - (Y : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ ⌊N ^ 2⌋₊ (csampT β ε N)
              (csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N))
              (csmp4WI β P.natDegree N ((Anat : ℤ) + n)) F ((Anat : ℤ) + n)‖ ≤
        Cbox * N ^ (-2 : ℝ))
    (hYnn : 0 ≤ Y) (hw : ∀ y u, 0 ≤ csmp4WI β P.natDegree N y u)
    (hPLH : CNegLocalHyp
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF hυ hL) ε N
      (csmp2Data (cnegTPPI P hP1 hlead S jstar υ Lstar sB Cd C1 CF hυ hL b m₁ hm₁ _ hDst1)
        (csmp3Jg (Anat : ℤ) L bad) ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ Y hYnn
        (csmp4WI β P.natDegree N) hw))
    {Cw' cw : ℝ} (hCw' : 0 ≤ Cw') (hcw : 0 < cw)
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊))
    (hvol : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε N ^ (-cw)))
    (hread : ∀ g ∉ cellBad, ∀ q ∈ ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε N), κ.word.drop (csampW β ε N) = read g)
    {κ L₀ cξ Cξ : ℝ} (hκ : 0 < κ) (hcξ : 0 < cξ) (hCξ : 0 < Cξ)
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ P.natDegree →
      ∀ (c : ℝ) (B : ℕ),
      |(1 / c) / β ^ B * V.coeff P.natDegree| * Cξ * R ≤
        (L : ℝ) ^ (-(csmp3Zeta1 β P.natDegree / 4)) →
      (L : ℝ) ^ (csmp3Zeta1 β P.natDegree / 4 - P.natDegree) * (R : ℝ) ^ (dimP β - 1) ≤
        |(1 / c) / β ^ B * V.coeff P.natDegree| * cξ →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈ cellBad)).card
          : ℝ) ≤ 64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)))
    {κN L₀N : ℝ} (hκN : 0 < κN)
    (hcellN : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀N ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ P.natDegree →
      (∀ n : ℕ, ∃ m : ℤ, V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) = m) → ∀ j : ℕ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        (L : ℝ) ^ (csmp3Zeta1 β P.natDegree / 4 - P.natDegree) ≤
          ‖cnegFreq β k j‖ * |V.coeff P.natDegree| ∧
        ‖cnegFreq β k j‖ * |V.coeff P.natDegree| ≤
          (L : ℝ) ^ (-(csmp3Zeta1 β P.natDegree / 4))) →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)).card : ℝ) ≤
        64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κN)))
    {δsp : ℝ} (hδsp : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) →
      hornerR β l ≠ hornerR β l' → δsp ≤ |hornerR β l - hornerR β l'|)
    {x₀ : ℝ} (hRmono : ∀ x x', x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
          csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hx₀Y : x₀ ≤ Y) {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    {JS : ℝ} (hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS) (hJSY : JS ≤ Y)
    (hTN : (csampT β ε N : ℝ) ≤ N)
    (hDstN : ((csmp4Bp P * (calgL0 (1 : Fld β) * calgNβ β ^ csampM0 β ε N) : ℕ) : ℝ) ≤
        N ^ 2)
    (hA1H : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hQ2 : 2 ≤ csampQ β ε N) (hQN : csampQ β ε N ≤ N ^ ε) (hNQ : N ^ ε ≤ β * csampQ β ε N)
    (hNHW : N ≤ β ^ (csampH β ε N * csampW β ε N))
    (hHW : (((csampH β ε N + 1) * csampW β ε N : ℕ) : ℝ) ≤
        ((P.natDegree : ℝ) - 1 / 100) * Real.logb β X)
    (hUW : ((P.natDegree : ℝ) - 1 / 100) * Real.logb β X ≤
      ((csampUpperCount β Lstar ε N * csampW β ε N : ℕ) : ℝ))
    {Ccnt : ℝ} (hcnt : (clocUpperCount
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF hυ hL) ε
        N : ℝ) ≤ Ccnt)
    (hL₀ : L₀ ≤ Y) (hL₀N : L₀N ≤ Y)
    (hbig1 : 8 * (2 * ((csmp4A P P.natDegree : ℝ) / (csmp4Bp P * ((1 : Fld β) : ℝ)))) * Cξ ≤
      Y ^ (csmp3Zeta1 β P.natDegree / 4))
    (hbig2 : 1 ≤ (csmp4A P P.natDegree : ℝ) / (csmp4Bp P * ((1 : Fld β) : ℝ)) / 2 ^ dimP β *
      cξ * Y ^ (csmp3Zeta1 β P.natDegree / 4))
    (hwmY : 3 * N ^ (3 : ℝ) * Y ^ (2 * csmp3Tau P.natDegree) ≤ Y)
    (hζ0 : 0 < csmp3Zeta1 β P.natDegree) (hζ1 : csmp3Zeta1 β P.natDegree ≤ 1 / 100)
    (hζK : csmp3Zeta1 β P.natDegree * ((csmp3K0 β P.natDegree : ℝ) + 5) ≤ csmp3Tau P.natDegree)
    (hτ : csmp3Tau P.natDegree ≤ 1 / 200)
    (hεd : 10 * ε * (dimP β : ℝ) * csmp3Zeta1 β P.natDegree ≤ csmp3Zeta1 β P.natDegree / 100)
    (hεκ : 10 * ε * (dimP β : ℝ) * csmp3Zeta1 β P.natDegree ≤ min κ 1 / 2)
    (hεκN : 10 * ε * (dimP β : ℝ) * csmp3Zeta1 β P.natDegree ≤ min κN 1 / 2)
    (hms : (m₁ : ℝ) ^ P.natDegree ≤ N ^ (1 / 1000 : ℝ))
    (hWdec : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ csampW β ε N)
    (hAm : csampA1 β ≤ cnegHm β ε N)
    (Jm : ℕ) (hHm : cnegHm β ε N ≤ Jm) (hJmU : Jm ≤ csampUpperCount β Lstar ε N)
    (hJlo : Y ^ (1 / 4 : ℝ) ≤ csampRho β ^ (Jm * csampW β ε N) * X ^ P.natDegree)
    (hJhi : csampRho β ^ (Jm * csampW β ε N) * X ^ P.natDegree ≤ Y ^ (1 / 4 : ℝ) * N ^ ε)
    {x₁ : ℝ} (hRlow : ∀ x : ℝ, x₁ ≤ x →
      x ^ P.natDegree / (2 * csmp4Bp P) ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hx₁ : x₁ ≤ X) (hentry : 2 * (⌊β⌋₊ / (1 - csampRho β)) < Y ^ (1 / 4 : ℝ) / (2 * csmp4Bp P))
    (hfreq : ∀ jj : ℕ, (cnegHm β ε N - 1) * csampW β ε N ≤ jj →
      jj ≤ (Jm - 1) * csampW β ε N → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
        (‖k‖ : ℝ) ≤ (⌈csampQ β ε N ^ (10 : ℕ)⌉₊ : ℕ) →
        csampRho β ^ (Jm * csampW β ε N) * Y ^ (-(1 / 8 : ℝ)) ≤ ‖cnegFreq β k jj‖)
    (hrhoH : csampRho β ^ ((cnegHm β ε N - 1) * csampW β ε N) ≤ N ^ (-1 : ℝ))
    (hbig3 : 1 ≤ (csmp4A P P.natDegree : ℝ) / csmp4Bp P *
      Y ^ (1 / 8 - csmp3Zeta1 β P.natDegree / 4))
    (hbig4 : 2 * csampQ β ε N ^ 10 * cnegSDualM β * N ^ (-1 : ℝ) *
      ((csmp4A P P.natDegree : ℝ) / csmp4Bp P * N ^ (1 / 1000 : ℝ)) ≤
        (2 * Y) ^ (-(csmp3Zeta1 β P.natDegree / 4)))
    {CcntN : ℝ} (hcntN : (cnegUpperCount
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF hυ hL) ε
        N : ℝ) ≤ CcntN) :
    CNegLocalRep (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF
        hυ hL) ε N k θ (ccharEnum S) Y
      (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) J
      (Cbox * N ^ (-2 : ℝ) +
        2 * (S.card : ℝ) * Ccnt * 64 ^ dimP β * Cw' * (2 * β ^ cw + 2 ^ (dimP β + 1)) *
          (Y ^ (-(csmp3Zeta1 β P.natDegree * ε * cw)) + Y ^ (-(min κ 1 / 2))) +
        2 * (S.card : ℝ) * CcntN * 64 ^ dimP β * Cw' * (2 * β ^ cw + 2 ^ (dimP β + 1)) *
          (Y ^ (-(csmp3Zeta1 β P.natDegree * ε * cw)) + Y ^ (-(min κN 1 / 2))) +
        3 * (S.card : ℝ) * ((2 * CR * 5 ^ P.natDegree / ((1 : Fld β) : ℝ) + 1 + δsp) / δsp) *
          Y ^ (-(1 / 2 : ℝ)) +
        3 * (S.card : ℝ) * (dimP β : ℝ) * (2 * CR * 5 ^ P.natDegree * cnegSDualM β + 1) *
          Y ^ (-(1 / 2 : ℝ)) + 1 / Y) := by
  have hβ : 1 < β := hP.2.1
  set c : Fld β := 1 with hcdef
  have hc1 : ((c : Fld β) : ℝ) = 1 := by simp [hcdef]
  have hc : 0 < (c : ℝ) := by rw [hc1]; exact one_pos
  have hβ0 : 0 < β := by linarith
  set s := P.natDegree with hs_def
  set ζ := csmp3Zeta1 β s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set W := csampW β ε N with hW_def
  set H := csampH β ε N with hH_def
  set sh := ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF hυ hL with hsh
  set Dst := csmp4Bp P * (calgL0 c * calgNβ β ^ csampM0 β ε N) with hDst_def
  set pp := cnegTPPI P hP1 hlead S jstar υ Lstar sB Cd C1 CF hυ hL b m₁ hm₁ Dst hDst1 with hpp
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow hY1 hζ0.le
  have hN0 : 0 < N := by linarith
  have hX0 : 0 < X := by rw [hXY]; have : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
                         positivity
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hW1 : 1 ≤ W := hW0
  have hQ1 : 1 ≤ csampQ β ε N := by linarith
  have hQ0 : 0 < csampQ β ε N := by linarith
  obtain ⟨Jt, hHJ, hJU, hJt1, hJt2⟩ := csmp4_Jt hβ hX0 hW1 hHW hUW
  have hQ10 : (1024 : ℝ) ≤ csampQ β ε N ^ (10 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 10
    norm_num at this ⊢; linarith
  have hR16 : 16 ≤ ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := by
    have : (16 : ℝ) ≤ ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  have hR0 : 0 < ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := by omega
  have hRle : (⌈csampQ β ε N ^ (10 : ℕ)⌉₊ : ℝ) ≤ 2 * csampQ β ε N ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ csampQ β ε N ^ (10 : ℕ) by positivity)
    linarith
  have hVeq : ∀ i j (z : ℝ), csmp4V pp i j z = csmp2PolyR s (csmp4A P) (csmp4Bp P)
      ((m₁ : ℝ) * z + (ccharEnum S j : ℝ)) + (b (ccharEnum S j) : ℝ) := fun i j z => by
    simp only [csmp4V, hpp, cnegTPPI, Int.cast_natCast]
    rfl
  have htoNat : ∀ n : ℕ, ((Anat : ℤ) + n).toNat = Anat + n := fun n => by
    rw [show ((Anat : ℤ) + n) = ((Anat + n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hGact : ∀ n < L, (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y))
      ((Anat : ℤ) + n).toNat =
      cnegSAct lam sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
        (((Anat : ℤ) + n : ℤ) : ℝ) := by
    intro n _
    simp only
    rw [htoNat, show (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) by push_cast; ring]
    exact cnegT_actI lam P hPI hP1 hlead S jstar hυ hL b θ Q₀ m₁ hm₁ Dst hDst1
      (fun x hx => (hRmono x x hx le_rfl).1) (Anat + n)
      (by push_cast; linarith only [hx₀Y, hAY, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hmono : ∀ i j (z z' : ℤ), (Anat : ℤ) ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) / (c : ℝ) ∧
        csmp4V pp i j (z : ℝ) / (c : ℝ) ≤ csmp4V pp i j (z' : ℝ) / (c : ℝ) := by
    intro i j z z' hz hzz'
    rw [hVeq, hVeq]
    have hz' : (Anat : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hzz : (z : ℝ) ≤ (z' : ℝ) := by exact_mod_cast hzz'
    have hj : (0 : ℝ) ≤ ccharEnum S j := Nat.cast_nonneg _
    have hz0 : (0 : ℝ) ≤ z := by linarith
    have hmz : (z : ℝ) ≤ (m₁ : ℝ) * z := le_mul_of_one_le_left hz0 hm₁r
    have hx : x₀ ≤ (m₁ : ℝ) * z + ccharEnum S j := by linarith
    have hxx : (m₁ : ℝ) * z + ccharEnum S j ≤ (m₁ : ℝ) * z' + ccharEnum S j := by
      have := mul_le_mul_of_nonneg_left hzz (show (0 : ℝ) ≤ m₁ by linarith)
      linarith
    obtain ⟨h0, h1⟩ := hRmono _ _ hx hxx
    have hb0 : (0 : ℝ) ≤ b (ccharEnum S j) := Nat.cast_nonneg _
    exact ⟨div_nonneg (by linarith) hc.le, div_le_div_of_nonneg_right (by linarith) hc.le⟩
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
  have hGb : ∀ i j, csmp4V pp i j (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) / (c : ℝ) -
      csmp4V pp i j ((Anat : ℤ) : ℝ) / (c : ℝ) ≤ 2 * CR * (5 * X) ^ s / (c : ℝ) := by
    intro i j
    rw [hVeq, hVeq, ← sub_div]
    apply div_le_div_of_nonneg_right _ hc.le
    set x1 : ℝ := (m₁ : ℝ) * (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) + ccharEnum S j
    set x2 : ℝ := (m₁ : ℝ) * (((Anat : ℤ) : ℤ) : ℝ) + ccharEnum S j
    have hj : (0 : ℝ) ≤ ccharEnum S j := Nat.cast_nonneg _
    have hA1 : (1 : ℝ) ≤ Anat := le_trans hY1 hAY
    have hx2 : 1 ≤ x2 := by
      simp only [x2]; push_cast
      have : (1 : ℝ) ≤ m₁ * Anat := one_le_mul_of_one_le_of_one_le hm₁r hA1
      linarith
    have hLw : (0 : ℝ) ≤ L + wm := by positivity
    have hx12 : x2 ≤ x1 := by
      simp only [x1, x2]; push_cast
      have : (m₁ : ℝ) * Anat ≤ m₁ * (Anat + (L + wm)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hx1 : x1 ≤ 5 * X := by
      simp only [x1]; push_cast
      have h0 := hjjJ j
      have h1 : (Anat : ℝ) + (L + wm) ≤ 4 * Y := by linarith
      have h2 : (m₁ : ℝ) * (Anat + (L + wm)) ≤ m₁ * (4 * Y) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : Y ≤ m₁ * Y := le_mul_of_one_le_left hY0.le hm₁r
      rw [hXY]; linarith
    have hp1 : x1 ^ s ≤ (5 * X) ^ s := pow_le_pow_left₀ (by linarith) hx1 s
    have hp2 : x2 ^ s ≤ x1 ^ s := pow_le_pow_left₀ (by linarith) hx12 s
    have e1 := hCR x1 (by linarith)
    have e2 := hCR x2 hx2
    have e1' := (abs_le.mp e1).2
    have e2' := (abs_le.mp e2).1
    have f1 := mul_le_mul_of_nonneg_left hp1 hCR0
    have f2 := mul_le_mul_of_nonneg_left hp2 hCR0
    linarith
  have hmonoB : ∀ i j (z z' : ℤ), (Anat : ℤ) ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) ∧ csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ) := by
    intro i j z z' hz hzz
    have := hmono i j z z' hz hzz
    rwa [hc1, div_one, div_one] at this
  have hGbB : ∀ i j, csmp4V pp i j (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) -
      csmp4V pp i j ((Anat : ℤ) : ℝ) ≤ 2 * CR * (5 * X) ^ s := by
    intro i j
    have := hGb i j
    rwa [hc1, div_one, div_one, div_one] at this
  have hdivB : ∀ x : ℤ, (pp.Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), pp.a l * x ^ l :=
    csmp4_hint hPI
  have hintB : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → ∃ v : ℤ, 0 ≤ v ∧ csmp4V pp i j (z : ℝ) = v := by
    intro i j z hz
    obtain ⟨v, hv⟩ := cnegT_V_int pp hdivB i j z
    refine ⟨v, ?_, hv⟩
    have := (hmonoB i j z z hz le_rfl).1
    rw [hv] at this; exact_mod_cast this
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  have hBp0 : (0 : ℝ) < csmp4Bp P := by exact_mod_cast csmp4Bp_pos P
  have hentB : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      Jm * W ≤ ccharEntryIndex β (csmp4V pp i j (z : ℝ)) := by
    intro i j z hz
    obtain ⟨v, hv0, hv⟩ := hintB i j z hz
    rw [hv]
    apply cnegS_entry_ge hP hd hv0
    have hz' : (Anat : ℝ) ≤ z := by exact_mod_cast hz
    have hj0 : (0 : ℝ) ≤ ccharEnum S j := Nat.cast_nonneg _
    have hxX : X ≤ (m₁ : ℝ) * z + ccharEnum S j := by
      rw [hXY]
      have := mul_le_mul_of_nonneg_left (hAY.trans hz') (by positivity : (0 : ℝ) ≤ m₁)
      linarith only [this, hj0]
    have hR := hRlow _ (hx₁.trans hxX)
    have hvge : X ^ s / (2 * csmp4Bp P) ≤ (v : ℝ) := by
      rw [← hv, hVeq]
      have h1 : X ^ s ≤ ((m₁ : ℝ) * z + ccharEnum S j) ^ s :=
        pow_le_pow_left₀ hX0.le hxX s
      have hb0 : (0 : ℝ) ≤ b (ccharEnum S j) := Nat.cast_nonneg _
      have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * csmp4Bp P)
      linarith only [this, hR, hb0]
    exact cnegT_entry_lt hentry hJlo hvge (pow_nonneg hρ0.le _) hBp0
  have hJm : Jm < cnegHm β ε N + cnegUpperCount sh ε N := by
    show Jm < cnegHm β ε N + (csampUpperCount β Lstar ε N + 1 - cnegHm β ε N)
    omega
  -- the representation
  have hG : ∀ n, ‖(fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) n‖ ≤ 1 :=
    fun n => le_of_eq (by simp only [cnegF, eR_eq_e, norm_e])
  have hJ' : Jt ≤ H + clocUpperCount sh ε N := by
    show Jt ≤ H + (csampUpperCount β Lstar ε N - H)
    omega
  have hrep := cnegT_rep_boxJ (k := k) (θ := θ) hP hd hcode hδsp hsp lam hYnn hY0 pp Q₀ hQ₀
    (Anat : ℤ) (by positivity) L bad U (csmp4WI β s N) hw (Wmax := N ^ (csmp3K0 β s : ℝ))
    (fun y u => csmp4_WI_le hN1 y u) hPLH htr hR0 read cellBad hread hWdec Jt Jm hA1H hAm hW0
    hr₀ hHJ hJ' hHm hJm hintB hentB hmonoB hGbB (fun m => cnegT_upV_le hρ0.le _ m) _ hG hGact
    J hsub
  refine cnegS_rep_mono hrep ?_
  -- the grid-bad error
  have hng : ((sh.ng : ℕ) : ℝ) = 1 := by simp [hsh, ccharShape]
  have hnS : ((sh.nS : ℕ) : ℝ) = S.card := by simp [hsh, ccharShape]
  have hLc1 : (1 : ℝ) ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Y⌋₊]
  have hLc2 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Y := by push_cast; linarith [Nat.floor_le hY0.le]
  have hβB : ∀ kk : Fin (clocUpperCount sh ε N), H + 1 + (kk : ℕ) ≤ Jt →
      N * csampQ β ε N ^ 2 ≤ β ^ (clocUpperB (β := β) ε N kk) ∧
        β ^ (clocUpperB (β := β) ε N kk) ≤ X ^ ((sh.s : ℝ) - 1 / 100) := by
    intro kk hkk
    have hB : clocUpperB (β := β) ε N kk = (H + 1 + kk + 1) * W := rfl
    constructor
    · have h1 : β ^ ((H + 2) * W) ≤ β ^ (clocUpperB (β := β) ε N kk) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      have h2 : β ^ ((H + 2) * W) = β ^ (H * W) * csampQ β ε N ^ 2 := by
        rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
      have h3 : N * csampQ β ε N ^ 2 ≤ β ^ (H * W) * csampQ β ε N ^ 2 :=
        mul_le_mul_of_nonneg_right hNHW (by positivity)
      linarith
    · have h1 : β ^ (clocUpperB (β := β) ε N kk) ≤ β ^ ((Jt + 1) * W) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      exact h1.trans hJt1
  have hgb := csmp4_gridI pp c hc hR0 hR16 cellBad hCw' hvol hcell hCξ hcξ Jt (Anat : ℤ) L
    (m := (m₁ : ℝ)) (fun i => by simp [hpp, cnegTPPI]) hm₁r hY1 hN hζ0 hζ1 hXY hms hQ1 hQN hε
    hε1 (by linarith) hRle hβB (by push_cast; linarith [Nat.lt_floor_add_one Y])
    (by have : L ≤ ⌊Y⌋₊ := Nat.le_floor hLY
        omega) hbig1 hbig2 (csmp4_A_pos hlead)
  rw [hng, hnS] at hgb
  have hT2 := csmp4_T2 (d := dimP β) (nS := (S.card : ℝ)) hY1 hQ1 hcw (Real.rpow_nonneg hβ0.le cw)
    (csmp4_Qneg hY1 hN hζ0.le hε.le hQ0 hNQ hβ0 hcw.le) (Nat.cast_nonneg ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)
    (csmp4_Rpow (Nat.cast_nonneg ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) hRle hQ0.le hQN hY0.le hN) hLc1 hLc2 hκ hεκ
    (Nat.cast_nonneg _) hcnt (Nat.cast_nonneg S.card) hCw'
  have hE1 : 2 * (((Finset.range L).filter
      (fun n : ℕ => csmp4GridBad pp c ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (S.card : ℝ) * Ccnt * 64 ^ dimP β * Cw' * (2 * β ^ cw + 2 ^ (dimP β + 1)) *
        (Y ^ (-(ζ * ε * cw)) + Y ^ (-(min κ 1 / 2))) := by
    refine le_trans ?_ hT2
    apply div_le_div_of_nonneg_right _ hY0.le
    linarith
  -- the terminal error
  have hβJ0 : 0 < β ^ (Jt * W) := pow_pos hβ0 _
  have hβJ : X ^ ((s : ℝ) - 1 / 100) ≤ β ^ (Jt * W) * csampQ β ε N ^ 2 := by
    have : β ^ ((Jt + 2) * W) = β ^ (Jt * W) * csampQ β ε N ^ 2 := by
      rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
    rw [← this]; exact hJt2
  have hXd : X ^ s = X ^ ((s : ℝ) - 1 / 100) * X ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hX0]; congr 1; ring
  have hXs : X ^ s / β ^ (Jt * W) ≤ csampQ β ε N ^ 2 * X ^ (1 / 100 : ℝ) := by
    rw [div_le_iff₀ hβJ0, hXd]
    calc X ^ ((s : ℝ) - 1 / 100) * X ^ (1 / 100 : ℝ)
        ≤ (β ^ (Jt * W) * csampQ β ε N ^ 2) * X ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hβJ (Real.rpow_nonneg hX0.le _)
      _ = csampQ β ε N ^ 2 * X ^ (1 / 100 : ℝ) * β ^ (Jt * W) := by ring
  have hQ2N : csampQ β ε N ^ 2 ≤ N ^ (2 * ε) := by
    have h1 : csampQ β ε N ^ 2 ≤ (N ^ ε) ^ 2 := pow_le_pow_left₀ hQ0.le hQN 2
    have h2 : (N ^ ε) ^ 2 = N ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    linarith
  have hXY' : X ^ (1 / 100 : ℝ) ≤ Y ^ (2 * (1 / 100 : ℝ)) := by
    have h1 : X ^ (1 / 100 : ℝ) ≤ (Y ^ 2) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow hX0.le hXY2 (by norm_num)
    have h2 : (Y ^ 2) ^ (1 / 100 : ℝ) = Y ^ (2 * (1 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    linarith
  set CG : ℝ := 2 * CR * 5 ^ s / (c : ℝ) with hCG
  have hCG0 : 0 ≤ CG := div_nonneg (by positivity) hc.le
  set Gh : ℝ := 2 * CR * (5 * X) ^ s / (c : ℝ) / β ^ (Jt * W) with hGh_def
  have hGh_eq : Gh = CG * (X ^ s / β ^ (Jt * W)) := by
    rw [hGh_def, hCG, mul_pow]; ring
  have hGh0 : 0 ≤ Gh := by
    rw [hGh_eq]; exact mul_nonneg hCG0 (div_nonneg (pow_nonneg hX0.le _) hβJ0.le)
  have hGh : Gh ≤ CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε) := by
    rw [hGh_eq]
    have h1 : X ^ s / β ^ (Jt * W) ≤ N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ)) :=
      hXs.trans (mul_le_mul hQ2N hXY' (Real.rpow_nonneg hX0.le _)
        (Real.rpow_nonneg hN0.le _))
    calc CG * (X ^ s / β ^ (Jt * W)) ≤ CG * (N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hCG0
      _ = _ := by ring
  have hexp3 : ζ * ((csmp3K0 β s : ℝ) + 3 + 2 * ε) + 2 * τ + 2 * (1 / 100 : ℝ) ≤ 1 / 2 := by
    have : ζ * ((csmp3K0 β s : ℝ) + 3 + 2 * ε) ≤ ζ * ((csmp3K0 β s : ℝ) + 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hζ0.le
    linarith
  have hT3 := csmp4_T3 (wm := (wm : ℝ)) (nS := (S.card : ℝ)) (K0 := (csmp3K0 β s : ℝ))
    hY1 hN hζ0.le (Nat.cast_nonneg _) hwm hGh0 hGh hδsp (Nat.cast_nonneg _) hCG0 hε.le
    (by norm_num) (Nat.cast_nonneg _) hexp3
  have hE3 : ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y
      ≤ 1 / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    exact_mod_cast hdiff
  -- the negative grid-bad error
  have hlc0 : (0 : ℝ) < (csmp4A P s : ℝ) / csmp4Bp P :=
    div_pos (by exact_mod_cast csmp4_A_pos hlead) hBp0
  have hlc : ∀ i, |(pp.a sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| =
      (csmp4A P s : ℝ) / csmp4Bp P * (m₁ : ℝ) ^ s := by
    intro i
    show |(csmp4A P s : ℝ) / csmp4Bp P * (((m₁ : ℤ) : ℝ)) ^ s| = _
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
  have hM := cnegS_dualM_nonneg (β := β)
  have hupN : ∀ i, ((⌈csampQ β ε N ^ (10 : ℕ)⌉₊ : ℕ) : ℝ) * cnegSDualM β *
      csampRho β ^ ((cnegHm β ε N - 1) * W) *
        |(pp.a sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤
        ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ^ (-(ζ / 4)) := by
    intro i
    rw [hlc i]
    exact cnegT_upN (Nat.cast_nonneg _) hRle hM (pow_nonneg hρ0.le _) hrhoH hlc0.le
      (Nat.cast_nonneg _) hms hbig4 (lt_of_lt_of_le one_pos hLc1) hLc2 hζ0.le
  have hlowN : ∀ i, ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ^ (ζ / 4 - sh.s) ≤
      csampRho β ^ (Jm * W) * Y ^ (-(1 / 8 : ℝ)) *
        |(pp.a sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| := by
    intro i
    rw [hlc i]
    have hLcY : Y ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [Nat.lt_floor_add_one Y]
    exact cnegT_lowN hY0 hP1 hXY hLcY hζ1 hlc0.le hbig3 hJlo
  have hgbN := cnegT_grid_neg hP hd pp (η := ζ / 4) hR0 hR16 cellBad hCw' hvol hcellN hdivB Jm
    (Anat : ℤ) L (⌊Y⌋₊ + 1) (Nat.le_succ_of_le (Nat.le_floor hLY))
    (by push_cast; linarith only [Nat.lt_floor_add_one Y, hL₀N]) hfreq hupN hlowN
  rw [hng, hnS] at hgbN
  have hT2N := csmp4_T2 (d := dimP β) (nS := (S.card : ℝ)) hY1 hQ1 hcw
    (Real.rpow_nonneg hβ0.le cw) (csmp4_Qneg hY1 hN hζ0.le hε.le hQ0 hNQ hβ0 hcw.le)
    (Nat.cast_nonneg ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)
    (csmp4_Rpow (Nat.cast_nonneg ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) hRle hQ0.le hQN hY0.le hN) hLc1
    hLc2 hκN hεκN (Nat.cast_nonneg _) hcntN (Nat.cast_nonneg S.card) hCw'
  have hE1N : 2 * (((Finset.range L).filter
      (fun n : ℕ => cnegTNegBad pp ε N hR0 cellBad Jm ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (S.card : ℝ) * CcntN * 64 ^ dimP β * Cw' * (2 * β ^ cw + 2 ^ (dimP β + 1)) *
        (Y ^ (-(ζ * ε * cw)) + Y ^ (-(min κN 1 / 2))) := by
    refine le_trans ?_ hT2N
    apply div_le_div_of_nonneg_right _ hY0.le
    linarith only [hgbN]
  -- the frozen-index error
  have hCUG0 : 0 ≤ 2 * CR * 5 ^ s * cnegSDualM β :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCR0) (by positivity)) hM
  have hUG0 : 0 ≤ csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (5 * X) ^ s) :=
    mul_nonneg (mul_nonneg (pow_nonneg hρ0.le _) hM)
      (mul_nonneg (mul_nonneg (by norm_num) hCR0) (pow_nonneg (by linarith only [hX0]) _))
  have hUG : csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (5 * X) ^ s) ≤
      (2 * CR * 5 ^ s * cnegSDualM β) * Y ^ (1 / 4 : ℝ) * N ^ ε := by
    have e : csampRho β ^ (Jm * W) * cnegSDualM β * (2 * CR * (5 * X) ^ s) =
        (2 * CR * 5 ^ s * cnegSDualM β) * (csampRho β ^ (Jm * W) * X ^ s) := by
      rw [mul_pow]; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left hJhi hCUG0).trans (le_of_eq (by ring))
  have hexp4 : ζ * ((csmp3K0 β s : ℝ) + 3 + ε) + 2 * τ + 1 / 4 ≤ 1 / 2 := by
    have : ζ * ((csmp3K0 β s : ℝ) + 3 + ε) ≤ ζ * ((csmp3K0 β s : ℝ) + 5) :=
      mul_le_mul_of_nonneg_left (by linarith only [hε1]) hζ0.le
    linarith only [this, hζK, hτ]
  have hT4 := cnegT_T4 (wm := (wm : ℝ)) (nS := (S.card : ℝ)) (d := (dimP β : ℝ))
    (K0 := (csmp3K0 β s : ℝ)) hY1 hN hζ0.le (Nat.cast_nonneg _) hwm hUG0 hUG
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hCUG0 (by norm_num) hε.le
    (Nat.cast_nonneg _) hexp4
  have hGhB : 2 * CR * (5 * X) ^ s / β ^ (Jt * W) = Gh := by rw [hGh_def, hc1, div_one]
  have hppD : pp.Dst = Dst := rfl
  rw [hng, hnS, hGhB]
  simp only [hppD]
  linarith only [hE1, hE1N, hT3, hT4, hE3]

end GelfondSarnak.PisotNumeration
