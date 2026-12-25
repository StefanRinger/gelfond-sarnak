import GelfondSarnak.LocalLaws.MixedLargeQSLongB
import GelfondSarnak.LocalLaws.MixedLargeQFB
import GelfondSarnak.LocalLaws.MixedLargeQRootII
import GelfondSarnak.PisotNumeration.COstSFinal

/-!
# The parameters of case Q and the split of the sampling statement

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Q: the fixed parameters chosen before `ε` and the two halves (Type I, Type II) of
`MixedSamplingStatementQ` with these parameters. Modelled on `MixedLargeSParams` (case Z).

* `mixedQZeta1 s = 1/K^{12}` (`K = mixedK 1 (s+1)`, the row-independence exponent of the
  translation with `s' = s + 1` constrained degrees), `mixedQBexp = min(1/8, ζ₁/(8000 s))`,
  `mixedQZeta2 = b ζ₁`, the height budget `mixedQLstar`, the root exponent
  `mixedQUps = min(1/20, κ_s/8)` (`κ_s = csmp3Kappa s`, needed by the Type II root test
  `MixedQRootTypeIIStatement`), the band constant `mixedQCA` (the maximum of the constants of
  `mixedQFrame_holds` for one and two groups) and the shape constants `mixedQCSq`;
* `mixedQ_frameOK_cs`: the frame of case Q satisfies the hypotheses of `c:upper-tree` with the
  constants `mixedQCSq`, and the root bound, for one and two groups;
* `MixedSamplingTypeIQ`, `MixedSamplingTypeIIQ`: the two halves of `MixedSamplingStatementQ`;
* `mixedSamplingQ_of`: both halves give `MixedSamplingStatementQ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic

open scoped ComplexConjugate

/-! ## The parameters -/

/-- `ζ₁ = 1/K^{12}`, `K = mixedK 1 (s + 1)`. -/
def mixedQZeta1 (s : ℕ) : ℝ := 1 / (mixedK 1 (s + 1) : ℝ) ^ 12

/-- The cutoff exponent `b = min(1/8, ζ₁/(8000 s))`. -/
def mixedQBexp (s : ℕ) : ℝ := min (1 / 8) (mixedQZeta1 s / (8000 * s))

/-- `ζ₂ = b ζ₁`. -/
def mixedQZeta2 (s : ℕ) : ℝ := mixedQBexp s * mixedQZeta1 s

/-- The height budget `L_* = max(2(s+2)/ζ₁, (s+3)/(b ζ₂)) + 3`. -/
def mixedQLstar (s : ℕ) : ℝ :=
  max (2 * ((s : ℝ) + 2) / mixedQZeta1 s) (((s : ℝ) + 3) / (mixedQBexp s * mixedQZeta2 s)) + 3

/-- The root exponent `υ = min(1/20, κ_s/8)`. -/
def mixedQUps (s : ℕ) : ℝ := min (1 / 20) (csmp3Kappa s / 8)

theorem mixedQ_K_ge (s : ℕ) : (2 : ℝ) ≤ mixedK 1 (s + 1) := by
  have : 2 ≤ mixedK 1 (s + 1) := by
    unfold mixedK
    have h1 : 1 ≤ (s + 1 + 1 + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 4 ^ (s + 1) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  exact_mod_cast this

theorem mixedQZeta1_pos (s : ℕ) : 0 < mixedQZeta1 s := by
  unfold mixedQZeta1
  have := mixedQ_K_ge s
  positivity

theorem mixedQZeta1_le (s : ℕ) : mixedQZeta1 s ≤ 1 / 2 := by
  unfold mixedQZeta1
  have hK := mixedQ_K_ge s
  have h12 : (2 : ℝ) ≤ (mixedK 1 (s + 1) : ℝ) ^ 12 :=
    hK.trans (le_self_pow₀ (by linarith) (by norm_num))
  exact one_div_le_one_div_of_le (by norm_num) h12

theorem mixedQBexp_pos {s : ℕ} (hs : 1 ≤ s) : 0 < mixedQBexp s := by
  unfold mixedQBexp
  have := mixedQZeta1_pos s
  have : (0 : ℝ) < s := by exact_mod_cast hs
  exact lt_min (by norm_num) (by positivity)

theorem mixedQBexp_le (s : ℕ) : mixedQBexp s ≤ 1 / 8 := min_le_left _ _

theorem mixedQZeta2_pos {s : ℕ} (hs : 1 ≤ s) : 0 < mixedQZeta2 s :=
  mul_pos (mixedQBexp_pos hs) (mixedQZeta1_pos s)

theorem mixedQLstar_ge (s : ℕ) : 4 * ((s : ℝ) + 2) + 3 ≤ mixedQLstar s := by
  unfold mixedQLstar
  have hζ := mixedQZeta1_pos s
  have hζ2 := mixedQZeta1_le s
  have h1 : 4 * ((s : ℝ) + 2) ≤ 2 * ((s : ℝ) + 2) / mixedQZeta1 s := by
    rw [le_div_iff₀ hζ]
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  have h2 := le_max_left (2 * ((s : ℝ) + 2) / mixedQZeta1 s)
    (((s : ℝ) + 3) / (mixedQBexp s * mixedQZeta2 s))
  linarith

theorem mixedQLstar_ge5 (s : ℕ) : (s : ℝ) + 5 ≤ mixedQLstar s := by
  have := mixedQLstar_ge s
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  linarith

theorem mixedQUps_spec {s : ℕ} (hs : 1 ≤ s) : 0 < mixedQUps s ∧ mixedQUps s ≤ 1 / 20 :=
  ⟨lt_min (by norm_num) (by have := csmp3Kappa_pos hs; positivity), min_le_left _ _⟩

theorem mixedQUps_le_kappa (s : ℕ) : mixedQUps s ≤ csmp3Kappa s / 8 := min_le_right _ _

/-- The band constant: the larger of the constants of `mixedQFrame_holds` for one and two
groups at the height budget `mixedQLstar s`. -/
def mixedQCA (s : ℕ) (hs : 1 ≤ s) (q : ℕ) (hq : 2 ≤ q) : ℝ :=
  max (Classical.choose (mixedQFrame_holds q hq s hs 1 le_rfl (by norm_num) (mixedQLstar s)
      (mixedQLstar_ge5 s)))
    (Classical.choose (mixedQFrame_holds q hq s hs 2 (by norm_num) le_rfl (mixedQLstar s)
      (mixedQLstar_ge5 s)))

theorem mixedQCA_nonneg (s : ℕ) (hs : 1 ≤ s) (q : ℕ) (hq : 2 ≤ q) : 0 ≤ mixedQCA s hs q hq :=
  le_max_of_le_left (Classical.choose_spec (mixedQFrame_holds q hq s hs 1 le_rfl (by norm_num)
    (mixedQLstar s) (mixedQLstar_ge5 s))).1

theorem mixedQLstar_pos (s : ℕ) : 0 < mixedQLstar s + 1 := by
  have := mixedQLstar_ge5 s
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  linarith

/-- The shape constants of case Q. -/
def mixedQCSq (s : ℕ) (hs : 1 ≤ s) (q : ℕ) (hq : 2 ≤ q) : MixedShapeConsts :=
  mixedQCS (mixedQUps s) (mixedQUps_spec hs) (mixedQCA s hs q hq) (mixedQLstar s)
    (mixedQCA_nonneg s hs q hq) (mixedQLstar_pos s)

/-- The frame statement of case Q at a band constant `CA`: for small `ε` and large `N` the frame
of case Q (`ng` groups, height budget `mixedQLstar s`) has labels, satisfies the hypotheses of
`c:upper-tree` (`C₀ = 0`, band constant `CA`, `c_grid = 1/2`, `L_b = L_* + 1`), and its
coordinates satisfy the root bound `R_0^s |k · v_b| ≤ N^{-6/10}` for `|k| ≤ N^υ`, `υ ≤ 1/10`. -/
def MixedQFrameAt (s q ng : ℕ) (CA : ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∃ hne : Nonempty (MixedQLab ng (mixedQnO q s (mixedQLstar s) ε N)
    (mixedQnZ q s (mixedQLstar s) ε N)),
    MixedFrameOK (mixedQFrame ng q s (mixedQLstar s) ε N hne) N (mixedQRadix q ε N : ℝ) ε 0
      CA (1 / 2) (mixedQLstar s + 1) ∧
    ∀ υ : ℝ, 0 ≤ υ → υ ≤ 1 / 10 → ∀ (b : (mixedQFrame ng q s (mixedQLstar s) ε N hne).L)
      (k : Fin 2 → ℤ), (∀ m, |(k m : ℝ)| ≤ N ^ υ) →
      (mixedQR0 q s ε N : ℝ) ^ s *
        |cupRow k ((mixedQFrame ng q s (mixedQLstar s) ε N hne).v b)| ≤
        N ^ (-(6 / 10 : ℝ))

/-- The frame statement is monotone in the band constant (`mixeds_band_mono`). -/
theorem mixedQ_frameAt_mono {s q ng : ℕ} {CA CA' : ℝ} (h : MixedQFrameAt s q ng CA)
    (hCA : CA ≤ CA') : MixedQFrameAt s q ng CA' := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h ε hε hεε
  refine ⟨max N₀ 0, fun N hN => ?_⟩
  obtain ⟨hne, hok, hroot⟩ := hN₀ N (le_of_max_le_left hN)
  exact ⟨hne, ⟨mixeds_band_mono hok.band (le_of_max_le_right hN) (Nat.cast_nonneg _) hCA
    le_rfl, hok.card, hok.grid⟩, hroot⟩

/-- Paper: `cllt:jointtree` and `cllt:jointroot`, case Q: for one and two groups the frame of
case Q satisfies the hypotheses of `c:upper-tree` with the constants `mixedQCSq` and the root
bound (`mixedQFrame_holds` and `mixedQ_frameAt_mono`). -/
theorem mixedQ_frameOK_cs {s : ℕ} (hs : 1 ≤ s) {q : ℕ} (hq : 2 ≤ q) {ng : ℕ} (hng1 : 1 ≤ ng)
    (hng2 : ng ≤ 2) : MixedQFrameAt s q ng (mixedQCA s hs q hq) := by
  interval_cases ng
  · have hsp := Classical.choose_spec (mixedQFrame_holds q hq s hs 1 le_rfl (by norm_num)
      (mixedQLstar s) (mixedQLstar_ge5 s))
    exact mixedQ_frameAt_mono hsp.2 (le_max_left _ _)
  · have hsp := Classical.choose_spec (mixedQFrame_holds q hq s hs 2 (by norm_num) le_rfl
      (mixedQLstar s) (mixedQLstar_ge5 s))
    exact mixedQ_frameAt_mono hsp.2 (le_max_right _ _)

/-! ## The two halves -/

/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Q, Type I with the fixed
parameters `b = mixedQBexp`, `ζ₁ = mixedQZeta1`, constants `mixedQCSq`. -/
def MixedSamplingTypeIQ : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ q : ℕ, ∀ hq : 2 ≤ q, ∀ k : ℕ,
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (θ α : ℝ) (D : Polynomial ℝ), D.natDegree ≤ k →
    ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * mixedQBexp P.natDegree) →
    ∀ J : SummationInterval (X / m₁),
      MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
          (mixedQCSq P.natDegree hP1 q hq))
        ε ((X / m₁) ^ mixedQZeta1 P.natDegree) k α (X / m₁)
        (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
          (fun _ _ => α) D (m₁ * y)) J.indices (Cerr * (X / m₁) ^ (-cerr))

/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Q, Type II with the fixed
parameters `b = mixedQBexp`, `ζ₂ = mixedQZeta2`, constants `mixedQCSq`. -/
def MixedSamplingTypeIIQ : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ q : ℕ, ∀ hq : 2 ≤ q, ∀ k : ℕ,
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (θ α : ℝ) (D : Polynomial ℝ), D.natDegree ≤ k →
    ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ mixedQBexp P.natDegree / 2 < (M : ℝ) →
      X ^ mixedQBexp P.natDegree / 2 < (Y : ℝ) → X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl)
                (mixedQCSq P.natDegree hP1 q hq))
              ε ((Y : ℝ) ^ mixedQZeta2 P.natDegree) k α Y
              (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
                  (fun _ _ => α) D (m₁ * y) *
                conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
                  (fun _ _ => α) D (m₂ * y)))
              J.indices (e m₁ m₂)

/-- The two halves give `MixedSamplingStatementQ`. -/
theorem mixedSamplingQ_of (hI : MixedSamplingTypeIQ) (hII : MixedSamplingTypeIIQ) :
    MixedSamplingStatementQ := by
  intro P hP hP1 hlead q hq k
  have hb := mixedQBexp_pos hP1
  refine ⟨mixedQBexp P.natDegree, hb, mixedQBexp_le _, mixedQZeta1 P.natDegree,
    mixedQZeta2 P.natDegree, mixedQZeta1_pos _, mixedQZeta2_pos hP1,
    mixedQCSq P.natDegree hP1 q hq, ?_⟩
  obtain ⟨ε₁, hε₁, h1⟩ := hI P hP hP1 hlead q hq k
  obtain ⟨ε₂, hε₂, h2⟩ := hII P hP hP1 hlead q hq k
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεε => ?_⟩
  obtain ⟨C1, c1, X1, hC1, hc1, hX1, g1⟩ := h1 ε hε (lt_of_lt_of_le hεε (min_le_left _ _))
  obtain ⟨C2, c2, X2, hC2, hc2, hX2, g2⟩ := h2 ε hε (lt_of_lt_of_le hεε (min_le_right _ _))
  refine ⟨max C1 C2, min c1 c2, max X1 X2, lt_min hc1 hc2,
    fun X hX θ α D hD => ⟨?_, ?_⟩⟩
  · -- Type I
    intro m₁ hm₁ hm₁X J
    have hXX : X1 ≤ X := le_trans (le_max_left _ _) hX
    have hX1' : 1 ≤ X := le_trans hX1 hXX
    refine mixedQ_rep_mono (g1 X hXX θ α D hD m₁ hm₁ hm₁X J) ?_
    have hm₁r : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    have hb8 : mixedQBexp P.natDegree ≤ 1 / 8 := mixedQBexp_le _
    have hmX : (m₁ : ℝ) ≤ X := by
      refine hm₁X.trans ?_
      calc X ^ (2 * mixedQBexp P.natDegree) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
        _ = X := Real.rpow_one X
    have hY1 : 1 ≤ X / m₁ := by rw [le_div_iff₀ hm₁r]; linarith
    have h' := costs_err_mono (Z := 1) hY1 hC1 (le_max_left C1 C2) (min_le_left c1 c2)
      zero_le_one
    simpa only [mul_one] using h'
  · -- Type II
    intro M Y hM hY hXM hXY hMY1 hMY2
    obtain ⟨bad, hbad, e, he0, hesum, hrep⟩ :=
      g2 X (le_trans (le_max_right _ _) hX) θ α D hD M Y hM hY hXM hXY hMY1 hMY2
    have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hmono := costs_err_mono (Z := (M : ℝ) ^ 2) hY1 hC2 (le_max_right C1 C2)
      (min_le_right c1 c2) (sq_nonneg _)
    exact ⟨bad, hbad.trans hmono, e, he0, hesum.trans hmono, hrep⟩

end GelfondSarnak.LocalLaws
