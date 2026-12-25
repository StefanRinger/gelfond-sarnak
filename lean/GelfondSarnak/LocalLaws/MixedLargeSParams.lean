import GelfondSarnak.LocalLaws.MixedLargeSAct

/-!
# The parameters of case Z and the split of the sampling statement

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z: the fixed
parameters chosen before `ε`, and the two halves (Type I, Type II) of
`MixedSamplingStatementZ` with these parameters.

* `mixedsZeta1 r s = τ/K^{12}` (`K = mixedK r s`, `τ = csmp3Tau s`), `mixedsBexp`,
  `mixedsZeta2 = b ζ₁`, the height budget `mixedsLstar`, the band constant `mixedsCA` (of
  `PisotNumeration.COst.costl_band 1`, at least one) and the shape constants `mixedsCS`;
* `MixedSamplingTypeIZ`, `MixedSamplingTypeIIZ`: the Type I and the Type II half of
  `MixedSamplingStatementZ` for these parameters;
* `mixedSamplingZ_of`: both halves give `MixedSamplingStatementZ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic GelfondSarnak.Transfer

open scoped ComplexConjugate

/-! ## The parameters -/

/-- `ζ₁ = τ / K^{12}`, `K = mixedK r s`. -/
def mixedsZeta1 (r s : ℕ) : ℝ := csmp3Tau s / (mixedK r s : ℝ) ^ 12

/-- The cutoff exponent `b = min(1/8, ζ₁/(4000 s))`. -/
def mixedsBexp (r s : ℕ) : ℝ := min (1 / 8) (mixedsZeta1 r s / (4000 * s))

/-- `ζ₂ = b ζ₁`. -/
def mixedsZeta2 (r s : ℕ) : ℝ := mixedsBexp r s * mixedsZeta1 r s

/-- The height budget `L_* = max(2(s+2)/ζ₁, (s+3)/(b ζ₂)) + 3`. -/
def mixedsLstar (r s : ℕ) : ℝ :=
  max (2 * ((s : ℝ) + 2) / mixedsZeta1 r s) (((s : ℝ) + 3) / (mixedsBexp r s * mixedsZeta2 r s)) + 3

/-- The band constant: that of `costl_band 1`, at least one. -/
def mixedsCA : ℝ := max (Classical.choose (costl_band 1)) 1

theorem mixedsZeta1_pos (r s : ℕ) : 0 < mixedsZeta1 r s := by
  unfold mixedsZeta1
  have := csmp3Tau_pos s
  have : (0 : ℝ) < mixedK r s := by exact_mod_cast (mixeds_K_facts r s).2.1
  positivity

theorem mixedsBexp_pos (r : ℕ) {s : ℕ} (hs : 1 ≤ s) : 0 < mixedsBexp r s := by
  unfold mixedsBexp
  have := mixedsZeta1_pos r s
  have : (0 : ℝ) < s := by exact_mod_cast hs
  exact lt_min (by norm_num) (by positivity)

theorem mixedsZeta2_pos (r : ℕ) {s : ℕ} (hs : 1 ≤ s) : 0 < mixedsZeta2 r s :=
  mul_pos (mixedsBexp_pos r hs) (mixedsZeta1_pos r s)

theorem mixedsLstar_ge (r s : ℕ) : 3 ≤ mixedsLstar r s := by
  unfold mixedsLstar
  have h1 : 0 ≤ 2 * ((s : ℝ) + 2) / mixedsZeta1 r s := by
    have := mixedsZeta1_pos r s; positivity
  have h2 := le_max_left (2 * ((s : ℝ) + 2) / mixedsZeta1 r s)
    (((s : ℝ) + 3) / (mixedsBexp r s * mixedsZeta2 r s))
  linarith

theorem mixedsCA_ge : 1 ≤ mixedsCA := le_max_right _ _

/-- The shape constants of case Z. -/
def mixedsCS (r s : ℕ) (hs : 1 ≤ s) (q : Fin r → ℕ) : MixedShapeConsts :=
  mixedsConsts r s hs q mixedsCA (mixedsLstar r s) (by have := mixedsCA_ge; linarith)
    (by have := mixedsLstar_ge r s; linarith)

/-! ## The two halves -/

/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Z, Type I with the fixed
parameters `b = mixedsBexp`, `ζ₁ = mixedsZeta1`, constants `mixedsCS`. -/
def MixedSamplingTypeIZ : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
  ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
  (2 ≤ P.natDegree ∨ Sz.card = 1) → ∀ k : ℕ,
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ), D.natDegree ≤ k →
  ∀ jstar : Fin (mixedPositions Sz S).card, ccharEnum (mixedPositions Sz S) jstar ∈ Sz →
    ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * mixedsBexp r P.natDegree) →
    ∀ J : SummationInterval (X / m₁),
      MixedCharLocalRepZ
        (mixedZShapeOf P.natDegree hP1 1 (Or.inl rfl) _ (mixedZc Sz S) jstar
          (mixedsCS r P.natDegree hP1 q))
        ε ((X / m₁) ^ mixedsZeta1 r P.natDegree) k (θ (ccharEnum (mixedPositions Sz S) jstar))
        (X / m₁) (fun y => mixedPhase P q Sz S θ α D (m₁ * y)) J.indices
        (Cerr * (X / m₁) ^ (-cerr))

/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Z, Type II with the fixed
parameters `b = mixedsBexp`, `ζ₂ = mixedsZeta2`, constants `mixedsCS`. -/
def MixedSamplingTypeIIZ : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
  ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
  (2 ≤ P.natDegree ∨ Sz.card = 1) → ∀ k : ℕ,
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ), D.natDegree ≤ k →
  ∀ jstar : Fin (mixedPositions Sz S).card, ccharEnum (mixedPositions Sz S) jstar ∈ Sz →
    ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ mixedsBexp r P.natDegree / 2 < (M : ℝ) →
      X ^ mixedsBexp r P.natDegree / 2 < (Y : ℝ) → X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            MixedCharLocalRepZ
              (mixedZShapeOf P.natDegree hP1 2 (Or.inr rfl) _ (mixedZc Sz S) jstar
                (mixedsCS r P.natDegree hP1 q))
              ε ((Y : ℝ) ^ mixedsZeta2 r P.natDegree) k
              (θ (ccharEnum (mixedPositions Sz S) jstar)) Y
              (fun y => mixedPhase P q Sz S θ α D (m₁ * y) *
                conj (mixedPhase P q Sz S θ α D (m₂ * y)))
              J.indices (e m₁ m₂)

/-- The two halves give `MixedSamplingStatementZ`. -/
theorem mixedSamplingZ_of (hI : MixedSamplingTypeIZ) (hII : MixedSamplingTypeIIZ) :
    MixedSamplingStatementZ := by
  intro P hP hP1 hlead r q hq hqi Sz S hSz hS hsz k
  have hb := mixedsBexp_pos r hP1
  refine ⟨mixedsBexp r P.natDegree, hb, min_le_left _ _, mixedsZeta1 r P.natDegree,
    mixedsZeta2 r P.natDegree, mixedsZeta1_pos r _, mixedsZeta2_pos r hP1,
    mixedsCS r P.natDegree hP1 q, ?_⟩
  obtain ⟨ε₁, hε₁, h1⟩ := hI P hP hP1 hlead r q hq hqi Sz S hSz hS hsz k
  obtain ⟨ε₂, hε₂, h2⟩ := hII P hP hP1 hlead r q hq hqi Sz S hSz hS hsz k
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεε => ?_⟩
  obtain ⟨C1, c1, X1, hC1, hc1, hX1, g1⟩ := h1 ε hε (lt_of_lt_of_le hεε (min_le_left _ _))
  obtain ⟨C2, c2, X2, hC2, hc2, hX2, g2⟩ := h2 ε hε (lt_of_lt_of_le hεε (min_le_right _ _))
  refine ⟨max C1 C2, min c1 c2, max X1 X2, lt_min hc1 hc2,
    fun X hX θ α D hD jstar hj => ⟨?_, ?_⟩⟩
  · -- Type I
    intro m₁ hm₁ hm₁X J
    have hXX : X1 ≤ X := le_trans (le_max_left _ _) hX
    have hX1' : 1 ≤ X := le_trans hX1 hXX
    refine mixeds_rep_mono (g1 X hXX θ α D hD jstar hj m₁ hm₁ hm₁X J) ?_
    have hm₁r : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    have hb8 : mixedsBexp r P.natDegree ≤ 1 / 8 := min_le_left _ _
    have hmX : (m₁ : ℝ) ≤ X := by
      refine hm₁X.trans ?_
      calc X ^ (2 * mixedsBexp r P.natDegree) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
        _ = X := Real.rpow_one X
    have hY1 : 1 ≤ X / m₁ := by rw [le_div_iff₀ hm₁r]; linarith
    have h' := costs_err_mono (Z := 1) hY1 hC1 (le_max_left C1 C2) (min_le_left c1 c2)
      zero_le_one
    simpa only [mul_one] using h'
  · -- Type II
    intro M Y hM hY hXM hXY hMY1 hMY2
    obtain ⟨bad, hbad, e, he0, hesum, hrep⟩ :=
      g2 X (le_trans (le_max_right _ _) hX) θ α D hD jstar hj M Y hM hY hXM hXY hMY1 hMY2
    have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hmono := costs_err_mono (Z := (M : ℝ) ^ 2) hY1 hC2 (le_max_right C1 C2)
      (min_le_right c1 c2) (sq_nonneg _)
    exact ⟨bad, hbad.trans hmono, e, he0, hesum.trans hmono, hrep⟩

end GelfondSarnak.LocalLaws
