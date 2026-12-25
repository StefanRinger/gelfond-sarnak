import GelfondSarnak.PisotNumeration.CQLocBoxJ
import GelfondSarnak.PisotNumeration.CSmp4RepI

/-!
# Paired quadratic words: the Type I local representations of a long box

Paper, proof of Proposition `c:quadratic-sampling`, Type I, as `csmp4_typeI_long`: one long box
`[A, A+L)` of `J ⊆ [Y, 2Y)`, `Y = X/m₁`, is represented by the paired local data with error
`≪ Y^{−c}`. The bad cells are those of the positive reading and of the mirror readings at the
labels `H+1, …, J_t` (`cqlocBadU`, of volume `≤ (#labels + 1) · C Q^{−c}`, `cqloc_vol_union`);
the frozen-index changes are counted like the terminal changes (`csmp4_T3` with spacing `1`).

* `cqlocBadU`, `cqloc_vol_union`, `cqloc_gridBad_sub`, `CQuadData.cqloc_typeI_long`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

/-- The positive bad cells joined to the mirror bad cells of the labels `r ∈ I`. -/
def cqlocBadU {d R : ℕ} (badP : Set (Fin d → Fin R)) (badM : ℕ → Set (Fin d → Fin R))
    (I : Finset ℕ) : Set (Fin d → Fin R) :=
  badP ∪ {g | ∃ r ∈ I, g ∈ badM r}

theorem cqloc_vol_union {d R : ℕ} (badP : Set (Fin d → Fin R))
    (badM : ℕ → Set (Fin d → Fin R)) (I : Finset ℕ) {V : ℝ} (hV : 0 ≤ V)
    (hP : volume (⋃ g ∈ badP, ctorCell R g) ≤ ENNReal.ofReal V)
    (hM : ∀ r ∈ I, volume (⋃ g ∈ badM r, ctorCell R g) ≤ ENNReal.ofReal V) :
    volume (⋃ g ∈ cqlocBadU badP badM I, ctorCell R g) ≤
      ENNReal.ofReal (V * ((I.card : ℝ) + 1)) := by
  have hsub : (⋃ g ∈ cqlocBadU badP badM I, ctorCell R g) ⊆
      (⋃ g ∈ badP, ctorCell R g) ∪ ⋃ r ∈ I, ⋃ g ∈ badM r, ctorCell R g := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨g, hg, hx⟩ := hx
    rcases hg with hg | ⟨r, hr, hg⟩
    · exact Or.inl (Set.mem_biUnion hg hx)
    · exact Or.inr (Set.mem_biUnion hr (Set.mem_biUnion hg hx))
  calc volume (⋃ g ∈ cqlocBadU badP badM I, ctorCell R g)
      ≤ volume ((⋃ g ∈ badP, ctorCell R g) ∪ ⋃ r ∈ I, ⋃ g ∈ badM r, ctorCell R g) :=
        measure_mono hsub
    _ ≤ volume (⋃ g ∈ badP, ctorCell R g) +
          volume (⋃ r ∈ I, ⋃ g ∈ badM r, ctorCell R g) := measure_union_le _ _
    _ ≤ ENNReal.ofReal V + ∑ r ∈ I, volume (⋃ g ∈ badM r, ctorCell R g) :=
        add_le_add hP (measure_biUnion_finset_le _ _)
    _ ≤ ENNReal.ofReal V + ∑ _r ∈ I, ENNReal.ofReal V :=
        add_le_add le_rfl (Finset.sum_le_sum hM)
    _ = ENNReal.ofReal (V * ((I.card : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hV (by positivity)]
        congr 1; ring

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A paired grid-bad point is grid-bad for the joined bad cells of the labels `H+1, …, J_t`. -/
theorem cqloc_gridBad_sub {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (ε N : ℝ) {R : ℕ}
    (hR : 0 < R) (badP : Set (Fin (dimP β) → Fin R)) (badM : ℕ → Set (Fin (dimP β) → Fin R))
    (Jt : ℕ) (y : ℤ) (h : cqlocGridBad pp ε N hR badP badM Jt y) :
    csmp4GridBad pp 1 ε N hR (cqlocBadU badP badM (Finset.Icc (csampH β ε N + 1) Jt)) Jt y := by
  obtain ⟨i, j, k, hk, hb⟩ := h
  refine ⟨i, j, k, hk, ?_⟩
  rw [cqloc_one_div]
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr ⟨_, Finset.mem_Icc.mpr ⟨by omega, hk⟩, hb⟩

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

namespace CQuadData

variable (q : CQuadData)

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:quadratic-sampling, Type I: one long box represented on `J` by the paired
local data. -/
theorem cqloc_typeI_long (hcode : CTorCodeStatement q.β) (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu q.β < Lstar) (jstar : Fin S.card)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (m₁ : ℕ)
    (hm₁ : 1 ≤ m₁) {ε X Y N : ℝ} (hN : N = Y ^ csmp3Zeta1 q.β P.natDegree) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hXY : X = m₁ * Y)
    (hY1 : 1 ≤ Y) (hXY2 : X ≤ Y ^ 2)
    (J : Finset ℕ) (Anat L : ℕ) (hAY : Y ≤ Anat) (hLY : (L : ℝ) ≤ Y)
    (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hDst1 : 1 ≤ csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^
      csampM0 q.β ε (N)))
    (bad : Finset ℤ) {Cbox : ℝ}
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - (Y : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊
              ⌊(N) ^ 2⌋₊
              (csampT q.β ε (N))
              (csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^
                csampM0 q.β ε (N)))
              (csmp4WI q.β P.natDegree (N) ((Anat : ℤ) + n)) F
              ((Anat : ℤ) + n)‖ ≤
        Cbox * (N) ^ (-2 : ℝ))
    (hYnn : 0 ≤ Y)
    (hw : ∀ y u, 0 ≤ csmp4WI q.β P.natDegree (N) y u)
    (hPLH : PisotLocalHypotheses (1 : Fld q.β)
      (ccharShape q.β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε
      (N)
      (csmp2Data (csmp4PPI P hP1 hlead S jstar υ Lstar hυ hL b m₁ hm₁ _ hDst1)
        (csmp3Jg (Anat : ℤ) L bad) ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ Y hYnn
        (csmp4WI q.β P.natDegree (N)) hw))
    {Cw' cw : ℝ} (hCw' : 0 ≤ Cw') (hcw : 0 < cw)
    (readP : (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (badP : Set (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊))
    (hvolP : volume (⋃ g ∈ badP, ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ q.β ε N ^ (-cw)))
    (hreadP : ∀ g ∉ badP, ∀ x ∈ ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding q.β x (2 * csampW q.β ε N), κ.word.drop (csampW q.β ε N) = readP g)
    (readM : ℕ → (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (badM : ℕ → Set (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊))
    (hvolM : ∀ r, csampH q.β ε N + 1 ≤ r →
      volume (⋃ g ∈ badM r, ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g) ≤
        ENNReal.ofReal (Cw' * csampQ q.β ε N ^ (-cw)))
    (hreadM : ∀ r g, g ∉ badM r → ∀ v : ℕ,
      ctorProj (physPoint q.β (-((v : ℝ) / q.β ^ ((r + 1) * csampW q.β ε N)))) ∈
        ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g →
      readM r g = cqlocMirWord q.β v r (csampW q.β ε N))
    {κ L₀ cξ Cξ : ℝ} (hκ : 0 < κ) (hcξ : 0 < cξ) (hCξ : 0 < Cξ)
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP q.β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ P.natDegree →
      ∀ (c : ℝ) (B : ℕ),
      |(1 / c) / q.β ^ B * V.coeff P.natDegree| * Cξ * R ≤
        (L : ℝ) ^ (-(csmp3Zeta1 q.β P.natDegree / 4)) →
      (L : ℝ) ^ (csmp3Zeta1 q.β P.natDegree / 4 - P.natDegree) * (R : ℝ) ^ (dimP q.β - 1) ≤
        |(1 / c) / q.β ^ B * V.coeff P.natDegree| * cξ →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (physPoint q.β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / q.β ^ B))) ∈ cellBad)).card
          : ℝ) ≤ 64 ^ dimP q.β * Vb * (L + (R : ℝ) ^ dimP q.β * (L : ℝ) ^ (1 - κ)))
    {δsp : ℝ} (hδsp : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊q.β⌋₊) → (∀ d ∈ l', d ≤ ⌊q.β⌋₊) →
      hornerR q.β l ≠ hornerR q.β l' → δsp ≤ |hornerR q.β l - hornerR q.β l'|)
    {x₀ : ℝ} (hRmono : ∀ x x', x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
          csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hx₀Y : x₀ ≤ Y) {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    {JS : ℝ} (hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS) (hJSY : JS ≤ Y)
    (hT1 : 1 ≤ csampT q.β ε (N))
    (hTN : (csampT q.β ε (N) : ℝ) ≤ N)
    (hDstN : ((csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^
      csampM0 q.β ε (N)) : ℕ) : ℝ) ≤
        (N) ^ 2)
    (hA1 : 1 ≤ csampA1 q.β) (hA1H : csampA1 q.β ≤ csampH q.β ε (N))
    (htail : (⌊q.β⌋₊ : ℝ) * ((1 / q.β) ^ csampW q.β ε N / (1 - 1 / q.β)) ≤ 1 / 2)
    (hW0 : 0 < csampW q.β ε (N))
    (hr₀ : ∃ r₀, csampA1 q.β < r₀ ∧ r₀ ≤ csampH q.β ε (N) ∧
      r₀ * csampW q.β ε (N) =
        csampK q.β ε (N) + csampW q.β ε (N))
    (hQ2 : 2 ≤ csampQ q.β ε (N))
    (hQN : csampQ q.β ε (N) ≤ (N) ^ ε)
    (hNQ : (N) ^ ε ≤ q.β * csampQ q.β ε (N))
    (hNHW : N ≤ q.β ^ (csampH q.β ε (N) *
      csampW q.β ε (N)))
    (hHW : (((csampH q.β ε (N) + 1 + 1) *
      csampW q.β ε (N) : ℕ) : ℝ) ≤
        ((P.natDegree : ℝ) - 1 / 100) * Real.logb q.β X)
    (hUW : ((P.natDegree : ℝ) - 1 / 100) * Real.logb q.β X ≤
      ((csampUpperCount q.β Lstar ε (N) *
        csampW q.β ε (N) : ℕ) : ℝ))
    {Ccnt : ℝ} (hcnt : (clocUpperCount
      (ccharShape q.β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε
        (N) : ℝ) ≤ Ccnt)
    (hL₀ : L₀ ≤ Y)
    (hbig1 : 8 * (2 * ((csmp4A P P.natDegree : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)))) * Cξ ≤
      Y ^ (csmp3Zeta1 q.β P.natDegree / 4))
    (hbig2 : 1 ≤ (csmp4A P P.natDegree : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)) / 2 ^ dimP q.β * cξ *
      Y ^ (csmp3Zeta1 q.β P.natDegree / 4))
    (hwmY : 3 * (N) ^ (3 : ℝ) * Y ^ (2 * csmp3Tau P.natDegree) ≤ Y)
    (hζ0 : 0 < csmp3Zeta1 q.β P.natDegree) (hζ1 : csmp3Zeta1 q.β P.natDegree ≤ 1 / 100)
    (hζK : csmp3Zeta1 q.β P.natDegree * ((csmp3K0 q.β P.natDegree : ℝ) + 5) ≤ csmp3Tau P.natDegree)
    (hτ : csmp3Tau P.natDegree ≤ 1 / 200)
    (hεd : 10 * ε * (dimP q.β : ℝ) * csmp3Zeta1 q.β P.natDegree ≤ csmp3Zeta1 q.β P.natDegree / 100)
    (hεκ : 10 * ε * (dimP q.β : ℝ) * csmp3Zeta1 q.β P.natDegree ≤ min κ 1 / 2)
    (hms : (m₁ : ℝ) ^ P.natDegree ≤ (N) ^ (1 / 1000 : ℝ)) :
    CQuadLocalRep (ccharShape q.β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (N) k θ (ccharEnum S) Y
      (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y)) J
      (Cbox * (N) ^ (-2 : ℝ) +
        2 * (S.card : ℝ) * Ccnt * 64 ^ dimP q.β * (Cw' * (Ccnt + 1)) *
          (2 * q.β ^ cw + 2 ^ (dimP q.β + 1)) *
          (Y ^ (-(csmp3Zeta1 q.β P.natDegree * ε * cw)) + Y ^ (-(min κ 1 / 2))) +
        (3 * (S.card : ℝ) * ((2 * CR * 5 ^ P.natDegree + 1 + δsp) / δsp) +
          3 * (S.card : ℝ) * ((4 * q.β * (2 * CR * 5 ^ P.natDegree) + 1 + 1) / 1)) *
          Y ^ (-(1 / 2 : ℝ)) + 1 / Y) := by
  have hβ : 1 < q.β := q.one_lt
  have hβ0 : 0 < q.β := by linarith
  set s := P.natDegree with hs_def
  set ζ := csmp3Zeta1 q.β s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set W := csampW q.β ε N with hW_def
  set H := csampH q.β ε N with hH_def
  set sh := ccharShape q.β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL with hsh
  set Dst := csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^ csampM0 q.β ε N) with hDst_def
  set pp := csmp4PPI P hP1 hlead S jstar υ Lstar hυ hL b m₁ hm₁ Dst hDst1 with hpp
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow hY1 hζ0.le
  have hN0 : 0 < N := by linarith
  have hX0 : 0 < X := by rw [hXY]; have : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
                         positivity
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hW1 : 1 ≤ W := hW0
  have hQ1 : 1 ≤ csampQ q.β ε N := by linarith
  have hQ0 : 0 < csampQ q.β ε N := by linarith
  -- the last upper window
  obtain ⟨Jt, hHJ, hJU, hJt1, hJt2⟩ := csmp4_Jt hβ hX0 hW1 (H := H + 1) hHW hUW
  -- the grid denominator
  have hQ10 : (1024 : ℝ) ≤ csampQ q.β ε N ^ (10 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 10
    norm_num at this ⊢; linarith
  have hR16 : 16 ≤ ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ := by
    have : (16 : ℝ) ≤ ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  have hR0 : 0 < ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ := by omega
  have hRle : (⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ : ℝ) ≤ 2 * csampQ q.β ε N ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ csampQ q.β ε N ^ (10 : ℕ) by positivity)
    linarith
  -- the copies
  have hVeq : ∀ i j (z : ℝ), csmp4V pp i j z = csmp2PolyR s (csmp4A P) (csmp4Bp P)
      ((m₁ : ℝ) * z + (ccharEnum S j : ℝ)) + (b (ccharEnum S j) : ℝ) := fun i j z => by
    simp only [csmp4V, hpp, csmp4PPI, Int.cast_natCast]
    rfl
  have htoNat : ∀ n : ℕ, ((Anat : ℤ) + n).toNat = Anat + n := fun n => by
    rw [show ((Anat : ℤ) + n) = ((Anat + n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hGact : ∀ n < L, (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y)) ((Anat : ℤ) + n).toNat =
      cqlocAct sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
        (((Anat : ℤ) + n : ℤ) : ℝ) := by
    intro n _
    have h := cqloc_act_one (sh := sh) rfl P hPI S b θ Q₀ pp rfl rfl (fun j => rfl) rfl rfl
      rfl m₁ (Anat + n) rfl (fun j _ => (hRmono _ _ (by
        have : (Anat : ℝ) ≤ ((m₁ * (Anat + n) : ℕ) : ℝ) := by
          have : Anat ≤ m₁ * (Anat + n) := le_trans (Nat.le_add_right _ _)
            (Nat.le_mul_of_pos_left _ hm₁)
          exact_mod_cast this
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith) le_rfl).1)
    simp only
    rw [htoNat, show (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) by push_cast; ring, h]
  have hmono : ∀ i j (z z' : ℤ), (Anat : ℤ) ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) ∧ csmp4V pp i j (z : ℝ) ≤ csmp4V pp i j (z' : ℝ) := by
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
    exact ⟨by linarith, by linarith⟩
  have hnat : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → ∃ n : ℕ, csmp4V pp i j (z : ℝ) = n := by
    intro i j z hz
    have hz0 : 0 ≤ z := le_trans (by positivity) hz
    obtain ⟨zn, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    rw [hVeq]
    have hcast : (m₁ : ℝ) * (((zn : ℤ) : ℝ)) + (ccharEnum S j : ℝ) =
        ((m₁ * zn + ccharEnum S j : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    refine cqloc_V_nat hPI (b (ccharEnum S j)) _ (hRmono _ _ ?_ le_rfl).1
    have h1 : (Anat : ℝ) ≤ zn := by exact_mod_cast hz
    have h2 : (zn : ℝ) ≤ ((m₁ * zn + ccharEnum S j : ℕ) : ℝ) := by
      have : zn ≤ m₁ * zn + ccharEnum S j :=
        le_trans (Nat.le_mul_of_pos_left _ hm₁) (Nat.le_add_right _ _)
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
  have hGb : ∀ i j, csmp4V pp i j (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) -
      csmp4V pp i j ((Anat : ℤ) : ℝ) ≤ 2 * CR * (5 * X) ^ s := by
    intro i j
    rw [hVeq, hVeq]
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
  -- the representation
  have hG : ∀ n, ‖(fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y)) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [cnegF, eR_eq_e, norm_e])
  have hJ' : Jt ≤ H + clocUpperCount sh ε N := by
    show Jt ≤ H + (csampUpperCount q.β Lstar ε N - H)
    omega
  have hrep := q.cqloc_rep_boxJ (k := k) (θ := θ) hcode hδsp hsp hYnn hY0 pp Q₀ hQ₀
    (Anat : ℤ) (by positivity) L bad U (csmp4WI q.β s N) hw (Wmax := N ^ (csmp3K0 q.β s : ℝ))
    (fun y u => csmp4_WI_le hN1 y u) hPLH htr hR0 readP badP hreadP readM badM hreadM Jt hA1
    hA1H hW0 hr₀ hHJ hJ' htail hnat hmono hGb _ hG hGact J hsub
  refine cqloc_rep_mono hrep ?_
  -- the grid-bad error
  have hng : ((sh.ng : ℕ) : ℝ) = 1 := by simp [hsh, ccharShape]
  have hnS : ((sh.nS : ℕ) : ℝ) = S.card := by simp [hsh, ccharShape]
  have hLc1 : (1 : ℝ) ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Y⌋₊]
  have hLc2 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Y := by push_cast; linarith [Nat.floor_le hY0.le]
  have hβB : ∀ kk : Fin (clocUpperCount sh ε N), H + 1 + (kk : ℕ) ≤ Jt →
      N * csampQ q.β ε N ^ 2 ≤ q.β ^ (clocUpperB (β := q.β) ε N kk) ∧
        q.β ^ (clocUpperB (β := q.β) ε N kk) ≤ X ^ ((sh.s : ℝ) - 1 / 100) := by
    intro kk hkk
    have hB : clocUpperB (β := q.β) ε N kk = (H + 1 + kk + 1) * W := rfl
    constructor
    · have h1 : q.β ^ ((H + 2) * W) ≤ q.β ^ (clocUpperB (β := q.β) ε N kk) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      have h2 : q.β ^ ((H + 2) * W) = q.β ^ (H * W) * csampQ q.β ε N ^ 2 := by
        rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
      have h3 : N * csampQ q.β ε N ^ 2 ≤ q.β ^ (H * W) * csampQ q.β ε N ^ 2 :=
        mul_le_mul_of_nonneg_right hNHW (by positivity)
      linarith
    · have h1 : q.β ^ (clocUpperB (β := q.β) ε N kk) ≤ q.β ^ ((Jt + 1) * W) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      exact h1.trans hJt1
  -- the bad cells of the positive and mirror readings
  have hCc0 : 0 ≤ Ccnt := le_trans (Nat.cast_nonneg _) hcnt
  have hCw'' : 0 ≤ Cw' * (Ccnt + 1) := mul_nonneg hCw' (by linarith)
  set cellBad := cqlocBadU badP badM (Finset.Icc (H + 1) Jt) with hcellBad
  have hvol : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * (Ccnt + 1) * csampQ q.β ε N ^ (-cw)) := by
    have hV0 : 0 ≤ Cw' * csampQ q.β ε N ^ (-cw) :=
      mul_nonneg hCw' (Real.rpow_nonneg hQ0.le _)
    refine (cqloc_vol_union badP badM (Finset.Icc (H + 1) Jt) hV0 hvolP
      (fun r hr => hvolM r (Finset.mem_Icc.mp hr).1)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((Finset.Icc (H + 1) Jt).card : ℝ) ≤ Ccnt := by
      rw [Nat.card_Icc]
      have : Jt + 1 - (H + 1) ≤ clocUpperCount sh ε N := by omega
      exact le_trans (by exact_mod_cast this) hcnt
    have := mul_le_mul_of_nonneg_left (show ((Finset.Icc (H + 1) Jt).card : ℝ) + 1 ≤ Ccnt + 1
      by linarith) hV0
    calc Cw' * csampQ q.β ε N ^ (-cw) * (((Finset.Icc (H + 1) Jt).card : ℝ) + 1)
        ≤ Cw' * csampQ q.β ε N ^ (-cw) * (Ccnt + 1) := this
      _ = Cw' * (Ccnt + 1) * csampQ q.β ε N ^ (-cw) := by ring
  have hgbsub : ((Finset.range L).filter
      (fun n : ℕ => cqlocGridBad pp ε N hR0 badP badM Jt ((Anat : ℤ) + n))).card ≤
      ((Finset.range L).filter
      (fun n : ℕ => csmp4GridBad pp 1 ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card := by
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, cqloc_gridBad_sub pp ε N hR0 badP badM Jt _ hn.2⟩
  have hgb := csmp4_gridI pp 1 (by simp) hR0 hR16 cellBad hCw'' hvol hcell hCξ hcξ Jt
    (Anat : ℤ) L
    (m := (m₁ : ℝ)) (fun i => by simp [hpp, csmp4PPI]) hm₁r hY1 hN hζ0 hζ1 hXY hms hQ1 hQN hε
    hε1 (by linarith) hRle hβB (by push_cast; linarith [Nat.lt_floor_add_one Y])
    (by have : L ≤ ⌊Y⌋₊ := Nat.le_floor hLY
        omega) hbig1 hbig2 (csmp4_A_pos hlead)
  rw [hng, hnS] at hgb
  have hT2 := csmp4_T2 (d := dimP q.β) (nS := (S.card : ℝ)) hY1 hQ1 hcw (Real.rpow_nonneg hβ0.le cw)
    (csmp4_Qneg hY1 hN hζ0.le hε.le hQ0 hNQ hβ0 hcw.le) (Nat.cast_nonneg ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊)
    (csmp4_Rpow (Nat.cast_nonneg ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) hRle hQ0.le hQN hY0.le hN) hLc1 hLc2 hκ hεκ
    (Nat.cast_nonneg _) hcnt (Nat.cast_nonneg S.card) hCw''
  have hE1 : 2 * (((Finset.range L).filter
      (fun n : ℕ => cqlocGridBad pp ε N hR0 badP badM Jt ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (S.card : ℝ) * Ccnt * 64 ^ dimP q.β * (Cw' * (Ccnt + 1)) *
        (2 * q.β ^ cw + 2 ^ (dimP q.β + 1)) *
        (Y ^ (-(ζ * ε * cw)) + Y ^ (-(min κ 1 / 2))) := by
    refine le_trans ?_ hT2
    apply div_le_div_of_nonneg_right _ hY0.le
    have : (((Finset.range L).filter
        (fun n : ℕ => cqlocGridBad pp ε N hR0 badP badM Jt ((Anat : ℤ) + n))).card : ℝ) ≤
        (((Finset.range L).filter
        (fun n : ℕ => csmp4GridBad pp 1 ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card : ℝ) := by
      exact_mod_cast hgbsub
    linarith
  -- the terminal error
  have hβJ0 : 0 < q.β ^ (Jt * W) := pow_pos hβ0 _
  have hβJ : X ^ ((s : ℝ) - 1 / 100) ≤ q.β ^ (Jt * W) * csampQ q.β ε N ^ 2 := by
    have : q.β ^ ((Jt + 2) * W) = q.β ^ (Jt * W) * csampQ q.β ε N ^ 2 := by
      rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
    rw [← this]; exact hJt2
  have hXd : X ^ s = X ^ ((s : ℝ) - 1 / 100) * X ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hX0]; congr 1; ring
  have hXs : X ^ s / q.β ^ (Jt * W) ≤ csampQ q.β ε N ^ 2 * X ^ (1 / 100 : ℝ) := by
    rw [div_le_iff₀ hβJ0, hXd]
    calc X ^ ((s : ℝ) - 1 / 100) * X ^ (1 / 100 : ℝ)
        ≤ (q.β ^ (Jt * W) * csampQ q.β ε N ^ 2) * X ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hβJ (Real.rpow_nonneg hX0.le _)
      _ = csampQ q.β ε N ^ 2 * X ^ (1 / 100 : ℝ) * q.β ^ (Jt * W) := by ring
  have hQ2N : csampQ q.β ε N ^ 2 ≤ N ^ (2 * ε) := by
    have h1 : csampQ q.β ε N ^ 2 ≤ (N ^ ε) ^ 2 := pow_le_pow_left₀ hQ0.le hQN 2
    have h2 : (N ^ ε) ^ 2 = N ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    linarith
  have hXY' : X ^ (1 / 100 : ℝ) ≤ Y ^ (2 * (1 / 100 : ℝ)) := by
    have h1 : X ^ (1 / 100 : ℝ) ≤ (Y ^ 2) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow hX0.le hXY2 (by norm_num)
    have h2 : (Y ^ 2) ^ (1 / 100 : ℝ) = Y ^ (2 * (1 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    linarith
  set CG : ℝ := 2 * CR * 5 ^ s with hCG
  have hCG0 : 0 ≤ CG := by positivity
  set Gh : ℝ := 2 * CR * (5 * X) ^ s / q.β ^ (Jt * W) with hGh_def
  have hGh_eq : Gh = CG * (X ^ s / q.β ^ (Jt * W)) := by
    rw [hGh_def, hCG, mul_pow]; ring
  have hGh0 : 0 ≤ Gh := by
    rw [hGh_eq]; exact mul_nonneg hCG0 (div_nonneg (pow_nonneg hX0.le _) hβJ0.le)
  have hGh : Gh ≤ CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε) := by
    rw [hGh_eq]
    have h1 : X ^ s / q.β ^ (Jt * W) ≤ N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ)) :=
      hXs.trans (mul_le_mul hQ2N hXY' (Real.rpow_nonneg hX0.le _)
        (Real.rpow_nonneg hN0.le _))
    calc CG * (X ^ s / q.β ^ (Jt * W)) ≤ CG * (N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hCG0
      _ = _ := by ring
  have hexp3 : ζ * ((csmp3K0 q.β s : ℝ) + 3 + 2 * ε) + 2 * τ + 2 * (1 / 100 : ℝ) ≤ 1 / 2 := by
    have : ζ * ((csmp3K0 q.β s : ℝ) + 3 + 2 * ε) ≤ ζ * ((csmp3K0 q.β s : ℝ) + 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hζ0.le
    linarith
  have hT3 := csmp4_T3 (wm := (wm : ℝ)) (nS := (S.card : ℝ)) (K0 := (csmp3K0 q.β s : ℝ))
    hY1 hN hζ0.le (Nat.cast_nonneg _) hwm hGh0 hGh hδsp (Nat.cast_nonneg _) hCG0 hε.le
    (by norm_num) (Nat.cast_nonneg _) hexp3
  -- the frozen-index error
  have h4b : (0 : ℝ) ≤ 4 * q.β := by positivity
  have hGh4 : 4 * q.β * Gh ≤ 4 * q.β * CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε) := by
    have := mul_le_mul_of_nonneg_left hGh h4b
    calc 4 * q.β * Gh ≤ 4 * q.β * (CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε)) := this
      _ = _ := by ring
  have hT4 := csmp4_T3 (wm := (wm : ℝ)) (nS := (S.card : ℝ)) (K0 := (csmp3K0 q.β s : ℝ))
    (Gh := 4 * q.β * Gh) (δsp := 1) (CG := 4 * q.β * CG)
    hY1 hN hζ0.le (Nat.cast_nonneg _) hwm (mul_nonneg h4b hGh0) hGh4 one_pos
    (Nat.cast_nonneg _) (mul_nonneg h4b hCG0) hε.le (by norm_num) (Nat.cast_nonneg _) hexp3
  have hJW1 : 1 ≤ Jt * W := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hpowJ : q.β ^ (Jt * W) = q.β ^ (Jt * W - 1) * q.β := by
    rw [← pow_succ, Nat.sub_add_cancel hJW1]
  have hidx_eq : 4 * (2 * CR * (5 * X) ^ s) / q.β ^ (Jt * W - 1) = 4 * q.β * Gh := by
    rw [hGh_def, hpowJ]
    have : q.β ^ (Jt * W - 1) ≠ 0 := pow_ne_zero _ hβ0.ne'
    field_simp
  have hidx : (1 : ℝ) * S.card * ((wm : ℝ) * (4 * (2 * CR * (5 * X) ^ s) /
      q.β ^ (Jt * W - 1) + 1)) ≤ 1 * S.card * (((wm : ℝ) + 1) * ((4 * q.β * Gh + 1) / 1 + 1)) := by
    rw [hidx_eq, div_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hx : 0 ≤ 4 * q.β * Gh := mul_nonneg h4b hGh0
    have hw0 : (0 : ℝ) ≤ wm := Nat.cast_nonneg _
    linarith only [hx, hw0]
  have hNK : 0 ≤ N ^ (csmp3K0 q.β s : ℝ) := Real.rpow_nonneg hN0.le _
  have hE4 : N ^ (csmp3K0 q.β s : ℝ) * ((1 : ℝ) * S.card * ((wm : ℝ) * (4 * (2 * CR * (5 * X) ^ s) /
      q.β ^ (Jt * W - 1) + 1))) / Y ≤
      3 * (S.card : ℝ) * ((4 * q.β * CG + 1 + 1) / 1) * Y ^ (-(1 / 2 : ℝ)) := by
    refine le_trans ?_ hT4
    apply div_le_div_of_nonneg_right _ hY0.le
    exact mul_le_mul_of_nonneg_left hidx hNK
  have hE3 : ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y
      ≤ 1 / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    exact_mod_cast hdiff
  have hppD : pp.Dst = Dst := rfl
  rw [hng, hnS]
  simp only [hppD]
  have hsplit : ∀ A B : ℝ, N ^ (csmp3K0 q.β s : ℝ) * (A + B) / Y =
      N ^ (csmp3K0 q.β s : ℝ) * A / Y + N ^ (csmp3K0 q.β s : ℝ) * B / Y := fun A B => by ring
  rw [hsplit]
  linarith


end CQuadData

end GelfondSarnak.PisotNumeration
