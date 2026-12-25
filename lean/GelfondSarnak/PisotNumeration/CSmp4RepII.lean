import GelfondSarnak.PisotNumeration.CSmp4RepI

/-!
# The Type II local representation of one good pair

Paper, Proposition `c:arithmetic-sampling`, Type II: for a pair `(m₁, m₂)` that is good for
the multiplier stage (`csmp4_typeII_box`) and every interval `J ⊆ [Y, 2Y)`, the normalized sum
of `f(m₁ y) conj f(m₂ y)` admits the local representation with error
`C N^{−2} + 2 gb(m₁, m₂)/Y + C' Y^{−1/2} + 1/Y`, where `gb(m₁, m₂)` counts the `y ∈ [Y, 2Y)`
for which some used upper coordinate of `R_j(m_i y)` lies in a bad grid cell
(`csmp4GB`); these counts are averaged over the pairs in `CSmp4BadW`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csmp4_R0 {ε N : ℝ} (hQ2 : 2 ≤ csampQ β ε N) : 0 < ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := by
  have h1 : (1 : ℝ) ≤ csampQ β ε N ^ (10 : ℕ) := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := h1.trans (Nat.le_ceil _)
  exact_mod_cast h2

theorem csmp4_mult_pos (Bm : ℤ) (hBm : 1 ≤ Bm) (n : ℕ × ℕ) (i : Fin 2) :
    1 ≤ csmp2Mult Bm n i := by
  fin_cases i <;> simp [csmp2Mult] <;> omega

/-- The Type II polynomial data: two groups with multipliers `B_m + n₁, B_m + n₂`. -/
def csmp4PPII (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (jstar : Fin S.card) (υ Lstar : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (b : ℕ → ℕ) (Bm : ℤ) (hBm : 1 ≤ Bm) (n : ℕ × ℕ)
    (Dst : ℕ) (hDst : 1 ≤ Dst) :
    CSmp2Poly (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
    where
  a := csmp4A P
  Bp := csmp4Bp P
  Bp_pos := (csmp4Bp_pos P).ne'
  lead_ne := (csmp4_A_pos hlead).ne'
  jj := ccharEnum S
  bsh := b
  mm := fun i => csmp2Mult Bm n ⟨i.val, i.isLt⟩
  mm_ne := fun i => by have := csmp4_mult_pos Bm hBm n ⟨i.val, i.isLt⟩; omega
  Dst := Dst
  Dst_pos := hDst

/-- Some used upper coordinate of some copy `R_j(w) = R(w + j) + b_j` lies in a bad cell. -/
def csmp4GB (sh : CSampLocalShape β) (a : ℕ → ℤ) (Bp : ℕ) (jj : Fin sh.nS → ℕ)
    (bsh : ℕ → ℕ) (c : ℝ) (ε N : ℝ) {R : ℕ} (hR : 0 < R)
    (cellBad : Set (Fin (dimP β) → Fin R)) (Jt : ℕ) (w : ℝ) : Prop :=
  ∃ j, ∃ k : Fin (clocUpperCount sh ε N), csampH β ε N + 1 + (k : ℕ) ≤ Jt ∧
    csmp4GridIdx R hR (physPoint β (-(((csmp2PolyR sh.s a Bp (w + jj j) + bsh (jj j)) / c) /
      β ^ (clocUpperB (β := β) ε N k)))) ∈ cellBad

theorem csmp4_gridBad_GB {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (c : Fld β) (ε N : ℝ)
    {R : ℕ} (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jt : ℕ) (y : ℤ)
    (h : csmp4GridBad pp c ε N hR cellBad Jt y) :
    ∃ i, csmp4GB sh pp.a pp.Bp pp.jj pp.bsh (c : ℝ) ε N hR cellBad Jt ((pp.mm i : ℝ) * y) := by
  obtain ⟨i, j, k, hk, hin⟩ := h
  exact ⟨i, j, k, And.intro hk hin⟩

/-- Paper: c:arithmetic-sampling, Type II: short intervals (empty data measure). -/
theorem csmp4_typeII_short (c : Fld β) (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (m₁ m₂ : ℕ) {ε Y N C cerr ζ : ℝ} (hN : N = Y ^ ζ)
    (hY1 : 1 ≤ Y) (hQ : 0 < csampQ β ε N) (Jf : Finset ℕ)
    (hcard : (Jf.card : ℝ) ≤ N ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) + 1)
    (hζ0 : 0 ≤ ζ) (hζK : ζ * (csmp3K0 β P.natDegree : ℝ) ^ 11 ≤ 1 / 2)
    (hC : 2 ≤ C) (hcerr : cerr ≤ 1 / 2) :
    CCharLocalRep c (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε N k θ (ccharEnum S) Y
      (fun y => ccharF β c P S b θ Q₀ (m₁ * y) * conj (ccharF β c P S b θ Q₀ (m₂ * y))) Jf
      (C * Y ^ (-cerr)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hG : ∀ n, ‖(fun y => ccharF β c P S b θ Q₀ (m₁ * y) *
      conj (ccharF β c P S b θ Q₀ (m₂ * y))) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [ccharF, eR_eq_e, norm_mul, Complex.norm_conj, norm_e, mul_one])
  have hplh := csmp4_plh_empty c
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num) hQ
  have h0 : CCharLocalRep c
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N k θ
      (ccharEnum S) Y (fun y => ccharF β c P S b θ Q₀ (m₁ * y) *
        conj (ccharF β c P S b θ Q₀ (m₂ * y))) Jf (Jf.card / Y) :=
    csmp4_rep_empty hplh hY0 hG
  refine csmp4_rep_mono h0 ?_
  have h1 := csmp4_short hY1 hN hζ0 (by positivity) hcard hζK
  have h2 : (2 : ℝ) * Y ^ (-cerr) ≤ C * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hY0.le _)
  have h3 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 hcerr
  linarith only [h1, h2, h3]

theorem csmp4_mult_eq (M m₁ m₂ : ℕ) (h₁ : M ≤ m₁) (h₂ : M ≤ m₂) :
    csmp2Mult (M : ℤ) (m₁ - M, m₂ - M) 0 = m₁ ∧ csmp2Mult (M : ℤ) (m₁ - M, m₂ - M) 1 = m₂ := by
  simp only [csmp2Mult, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  constructor <;> omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, Type II: one long box of a good pair represented on `J`;
the grid-bad points are bounded by the pair count `gb(m₁, m₂)` over `[Y, 2Y)`. -/
theorem csmp4_typeII_long (hP : IsPisot β) (hcode : CTorCodeStatement β) (c : Fld β)
    (hc : 0 < (c : ℝ)) (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (M m₁ m₂ Yn : ℕ)
    (hM : 1 ≤ M) (hM₁ : M ≤ m₁) (hM₂ : M ≤ m₂) (hm₁ : m₁ < 2 * M) (hm₂ : m₂ < 2 * M)
    {ε N ζ δ : ℝ} (hN : N = (Yn : ℝ) ^ ζ) (hε : 0 < ε) (hY1 : 1 ≤ (Yn : ℝ))
    (J : Finset ℕ) (hJY : ∀ y ∈ J, Yn ≤ y ∧ y < 2 * Yn) (Anat L : ℕ) (hAY : (Yn : ℝ) ≤ Anat)
    (hLY : (L : ℝ) ≤ Yn) (hAL : (Anat : ℝ) + L ≤ 2 * Yn + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hDst1 : 1 ≤ csmp4Bp P * (calgL0 c * calgNβ β ^ csampM0 β ε N))
    (bad : Finset ℤ) {Cbox : ℝ}
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖((Yn : ℝ) : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - ((Yn : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ ⌊N ^ 2⌋₊
              (csampT β ε N) (csmp4Bp P * (calgL0 c * calgNβ β ^ csampM0 β ε N))
              (csmp4WII β P.natDegree N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))
                ((Anat : ℤ) + n)) F ((Anat : ℤ) + n)‖ ≤ Cbox * N ^ (-2 : ℝ))
    (hYnn : 0 ≤ (Yn : ℝ))
    (hw : ∀ y u, 0 ≤ csmp4WII β P.natDegree N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M)) y u)
    (hPLH : PisotLocalHypotheses c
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
    (hT1 : 1 ≤ csampT β ε N) (hTN : (csampT β ε N : ℝ) ≤ N)
    (hDstN : ((csmp4Bp P * (calgL0 c * calgNβ β ^ csampM0 β ε N) : ℕ) : ℝ) ≤ N ^ 2)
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
    (hτ : csmp3Tau P.natDegree ≤ 1 / 200) (hε1 : ε ≤ 1 / 100) :
    CCharLocalRep c (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε N k θ (ccharEnum S) Yn
      (fun y => ccharF β c P S b θ Q₀ (m₁ * y) * conj (ccharF β c P S b θ Q₀ (m₂ * y))) J
      (Cbox * N ^ (-2 : ℝ) +
        2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
            hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b (c : ℝ) ε N
            (csmp4_R0 hQ2) cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
            hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b (c : ℝ) ε N
            (csmp4_R0 hQ2) cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) / Yn +
        3 * (2 * S.card : ℝ) * ((2 * CR * 9 ^ P.natDegree / (c : ℝ) + 1 + δsp) / δsp) *
          (Yn : ℝ) ^ (-(1 / 2 : ℝ)) + 1 / Yn) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set Y : ℝ := (Yn : ℝ) with hYdef
  set s := P.natDegree with hs_def
  set τ := csmp3Tau s with hτ_def
  set W := csampW β ε N with hW_def
  set H := csampH β ε N with hH_def
  set sh := ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL with hsh
  set Dst := csmp4Bp P * (calgL0 c * calgNβ β ^ csampM0 β ε N) with hDst_def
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
  have hGact : ∀ n < L, (fun y => ccharF β c P S b θ Q₀ (m₁ * y) *
      conj (ccharF β c P S b θ Q₀ (m₂ * y))) ((Anat : ℤ) + n).toNat =
      csmp4Act c sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
        (((Anat : ℤ) + n : ℤ) : ℝ) := by
    intro n _
    have h := csmp4_act_two (sh := sh) rfl c P hPI S b θ Q₀ pp rfl rfl (fun j => rfl) rfl rfl
      rfl m₁ m₂ (Anat + n) hmm0 hmm1 (hpos m₁ (le_trans hM hM₁) n)
      (hpos m₂ (le_trans hM hM₂) n)
    simp only
    rw [htoNat, show (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) by push_cast; ring, h]
  have hmono : ∀ i j (z z' : ℤ), (Anat : ℤ) ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) / (c : ℝ) ∧
        csmp4V pp i j (z : ℝ) / (c : ℝ) ≤ csmp4V pp i j (z' : ℝ) / (c : ℝ) := by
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
    exact ⟨div_nonneg (by linarith) hc.le, div_le_div_of_nonneg_right (by linarith) hc.le⟩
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
  have hYΛ : Y ≤ Λ := le_mul_of_one_le_left hY0.le hMr
  have hGb : ∀ i j, csmp4V pp i j (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) / (c : ℝ) -
      csmp4V pp i j ((Anat : ℤ) : ℝ) / (c : ℝ) ≤ 2 * CR * (9 * Λ) ^ s / (c : ℝ) := by
    intro i j
    rw [hVeq, hVeq, ← sub_div]
    apply div_le_div_of_nonneg_right _ hc.le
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
  have hG : ∀ n, ‖(fun y => ccharF β c P S b θ Q₀ (m₁ * y) *
      conj (ccharF β c P S b θ Q₀ (m₂ * y))) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [ccharF, eR_eq_e, norm_mul, Complex.norm_conj, norm_e, mul_one])
  have hrep := csmp4_rep_boxJ (k := k) (θ := θ) hβ hcode hδsp hsp hYnn hY0 pp Q₀ hQ₀
    (Anat : ℤ) (by positivity) L bad U (csmp4WII β s N (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))) hw
    (Wmax := N ^ (csmp3K0 β s : ℝ)) (fun y u => csmp4_WII_le hN1 _ y u) hPLH htr hR0 read
    cellBad hread Jt hA1H hW0 hr₀ hHJ hJU hmono hGb _ hG hGact J hsub
  refine csmp4_rep_mono hrep ?_
  have hng : ((sh.ng : ℕ) : ℝ) = 2 := by simp [hsh, ccharShape]
  have hnS : ((sh.nS : ℕ) : ℝ) = S.card := by simp [hsh, ccharShape]
  -- the grid-bad error
  have hgb : (((Finset.range L).filter
      (fun n : ℕ => csmp4GridBad pp c ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card : ℝ) ≤
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b (c : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b (c : ℝ) ε N
            hR0 cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) := by
    have hinj : Set.InjOn (fun n : ℕ => Anat + n)
        ((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR0 cellBad Jt ((Anat : ℤ) + n)) : Set ℕ) :=
      fun x _ y _ hxy => by simpa using hxy
    have hle : ((Finset.range L).filter
        (fun n : ℕ => csmp4GridBad pp c ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card ≤
        ((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b (c : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b (c : ℝ) ε N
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
      obtain ⟨i, hi⟩ := csmp4_gridBad_GB pp c ε N hR0 cellBad Jt _ hbadn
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
  set CG : ℝ := 2 * CR * 9 ^ s / (c : ℝ) with hCG
  have hCG0 : 0 ≤ CG := div_nonneg (by positivity) hc.le
  set Gh : ℝ := 2 * CR * (9 * Λ) ^ s / (c : ℝ) / β ^ (Jt * W) with hGh_def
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
  have hE1 : 2 * (((Finset.range L).filter
      (fun n : ℕ => csmp4GridBad pp c ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b (c : ℝ) ε N
            hR0 cellBad Jt ((m₁ : ℝ) * y) ∨
          csmp4GB sh (csmp4A P) (csmp4Bp P) (ccharEnum S) b (c : ℝ) ε N
            hR0 cellBad Jt ((m₂ : ℝ) * y))).card : ℝ) / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    linarith
  have hppD : pp.Dst = Dst := rfl
  have hT3' : N ^ (csmp3K0 β s : ℝ) * ((sh.ng : ℕ) * (sh.nS : ℕ) * (((wm : ℕ) + 1 : ℝ) *
      ((Gh + 1) / δsp + 1))) / Y ≤
      3 * (2 * S.card : ℝ) * ((CG + 1 + δsp) / δsp) * Y ^ (-(1 / 2 : ℝ)) := by
    rw [hng, hnS]
    have e : (2 : ℝ) * S.card = 1 * (2 * S.card) := by ring
    rw [show (2 : ℝ) * (S.card : ℝ) * (((wm : ℕ) + 1 : ℝ) * ((Gh + 1) / δsp + 1)) =
      1 * (2 * S.card) * (((wm : ℕ) + 1 : ℝ) * ((Gh + 1) / δsp + 1)) by ring]
    exact hT3
  simp only [hppD]
  linarith only [hT3', hE1, hE3]

end GelfondSarnak.PisotNumeration
