import GelfondSarnak.LocalLaws.MixedLargeSIIBox

/-!
# Case Z, Type II: one long box of a retained pair

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z, Type II: for a
retained pair `(m₁, m₂) ∈ [M, 2M)²` and a box `[A₀, A₀ + L) ⊆ J ⊆ [Y, 2Y)` (missing at most one
point of `J`), the box data of `mixedsII_box`, the Zeckendorf grid readings of the upper windows
`H < r ≤ J_t`, the exact ordinary readout (all values below `Q_a^{M_a}`) and the constant high
words give the representation `MixedCharLocalRepZ` of
`Y^{-1} ∑_{y ∈ J} f(m₁ y) conj f(m₂ y)` with error
`C N^{-2} + 2 #{y ∈ [Y, 2Y) : m₁ y or m₂ y grid-bad}/Y + O(Y^{-ζε}) + 1/Y`
(`mixedsII_long`).

Modelled on `PisotNumeration.COst.costs_typeII_long` (file `PisotNumeration/COstSTypeII.lean`); the
representation in one box is `mixeds_box_rep`

* `mixedsIIPP`: the polynomial data of the pair (frame shape, no shift);
* `mixedsIIGB`: grid-bad points of the single copy (Zeckendorf part);
* `mixedsII_tc_err`: the high-word error with the step `B_p D_0 u` (copy of
  `PisotNumeration.COst.costs_tc_err` with the factor `D_0 ≤ N^{2r}` in the inner range);
* `mixedsII_long`: one long box.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open scoped ComplexConjugate

/-- The polynomial data of the pair `(m₁ y, m₂ y)` in the frame shape of case Z (no shift). -/
abbrev mixedsIIPP (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {r : ℕ} (Sz : Finset ℕ) (S : Fin r → Finset ℕ) (jstar : Fin (mixedPositions Sz S).card)
    (M m₁ m₂ : ℕ) (hM : 1 ≤ M) :
    COstSPoly (mixedsShF P.natDegree hP1 2 (Or.inr rfl) (mixedPositions Sz S).card jstar r) :=
  costsPP2 P hP1 hlead (mixedPositions Sz S) jstar (min (1 / 10) (costsKappa P.natDegree / 8))
    (mixedsLstar r P.natDegree) (mixeds_upsilon _ hP1) (mixedsLstar_gt r _) (fun _ => 0)
    M m₁ m₂ hM

/-- Grid-bad at the point `w` for the single copy `w ↦ P(w + j)` (Zeckendorf upper windows). -/
abbrev mixedsIIGB (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {r : ℕ} (Sz : Finset ℕ) (S : Fin r → Finset ℕ) (jstar : Fin (mixedPositions Sz S).card)
    (ε N : ℝ) (R Jt : ℕ) (w : ℤ) : Prop :=
  costsGBw mixedZeckA P hP1 hlead (mixedPositions Sz S) jstar
    (min (1 / 10) (costsKappa P.natDegree / 8)) (mixedsLstar r P.natDegree)
    (mixeds_upsilon _ hP1) (mixedsLstar_gt r _) (fun _ => 0) ε N R Jt w

/-- The high-word error with the inner range `Z ≤ (1 + B_p) Y^{2τ + 2ζ + 2rζ}` (copy of
`PisotNumeration.COst.costs_tc_err`). -/
theorem mixedsII_tc_err {Y W TC Z D nS Bp cD ζ ε τ Kw ρ : ℝ} (hY1 : 1 ≤ Y) (hζ : 0 < ζ)
    (hε1 : ε ≤ 1 / 2) (hKw : ζ * (Kw + ρ + 3) ≤ τ) (hτ : τ ≤ 1 / 200)
    (hW : W ≤ Y ^ (ζ * Kw))
    (hTC0 : 0 ≤ TC) (hTC : TC ≤ nS * (Z * D)) (hnS : 0 ≤ nS)
    (hZ : Z ≤ (1 + Bp) * Y ^ (2 * τ + 2 * ζ + ρ * ζ)) (hD0 : 0 ≤ D)
    (hD : D ≤ cD * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ)) (hBp : 0 ≤ Bp) (hcD : 0 ≤ cD) :
    W * TC / Y ≤ nS * (1 + Bp) * cD * Y ^ (-(ζ * ε)) := by
  have hY0 : 0 < Y := by linarith
  have hTC' : TC ≤ nS * ((1 + Bp) * Y ^ (2 * τ + 2 * ζ + ρ * ζ) *
      (cD * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ))) :=
    hTC.trans (mul_le_mul_of_nonneg_left (mul_le_mul hZ hD hD0 (by positivity)) hnS)
  have key : Y ^ (ζ * Kw) * (Y ^ (2 * τ + 2 * ζ + ρ * ζ) * (Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ))) /
      Y ≤ Y ^ (-(ζ * ε)) := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0, ← Real.rpow_add hY0, div_eq_mul_inv,
      ← Real.rpow_neg_one Y, ← Real.rpow_add hY0]
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have : ζ * ε ≤ ζ * (1 / 2) := mul_le_mul_of_nonneg_left hε1 hζ.le
    nlinarith
  calc W * TC / Y ≤ Y ^ (ζ * Kw) * (nS * ((1 + Bp) * Y ^ (2 * τ + 2 * ζ + ρ * ζ) *
        (cD * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ)))) / Y := by
        apply div_le_div_of_nonneg_right _ hY0.le
        exact mul_le_mul hW hTC' hTC0 (by positivity)
    _ = nS * (1 + Bp) * cD *
        (Y ^ (ζ * Kw) * (Y ^ (2 * τ + 2 * ζ + ρ * ζ) * (Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ))) / Y) := by
        ring
    _ ≤ nS * (1 + Bp) * cD * Y ^ (-(ζ * ε)) :=
        mul_le_mul_of_nonneg_left key (by positivity)

/-- The copies with Zeckendorf digit are exactly the copies whose position lies in `S_z`. -/
theorem mixedsII_zc_iff {r : ℕ} (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (jstar : Fin (mixedPositions Sz S).card) (hj : ccharEnum (mixedPositions Sz S) jstar ∈ Sz)
    (j : Fin (mixedPositions Sz S).card) :
    j ∈ insert jstar (mixedZc Sz S) ↔ ccharEnum (mixedPositions Sz S) j ∈ Sz := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; exact hj
    · exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

set_option maxHeartbeats 1600000 in
open Classical in
/-- Paper: `cllt:mixed-translation`, case Z, Type II: one long box of a retained pair. -/
theorem mixedsII_long {A : ℕ} (hb : Bounded mixedZeckA A) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {r : ℕ} (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a) (Sz : Finset ℕ) (S : Fin r → Finset ℕ) (k : ℕ)
    (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (jstar : Fin (mixedPositions Sz S).card) (hjs : ccharEnum (mixedPositions Sz S) jstar ∈ Sz)
    (M m₁ m₂ Yn : ℕ)
    (hM : 1 ≤ M) (hM₁ : M ≤ m₁) (hM₂ : M ≤ m₂) (hm₁ : m₁ < 2 * M) (hm₂ : m₂ < 2 * M)
    {ε ζ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) (hζ0 : 0 < ζ)
    (hζKw : ζ * ((mixedK r P.natDegree : ℝ) + 2 * r + 3) ≤ csmp3Tau P.natDegree)
    (hY1 : 1 ≤ (Yn : ℝ))
    (hXL : ((M : ℝ) * Yn) ^ P.natDegree ≤ (Yn : ℝ) ^ (ζ * mixedsLstar r P.natDegree))
    {C x₀ CR JS : ℝ} (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hRL : CR * (9 * ((M : ℝ) * Yn)) ^ P.natDegree <
      (Yn : ℝ) ^ (ζ * mixedsLstar r P.natDegree))
    (hJS1 : 1 ≤ JS) (hjjJ : ∀ j, (ccharEnum (mixedPositions Sz S) j : ℝ) ≤ JS)
    (hqN : ∀ a, (q a : ℝ) ≤ ((Yn : ℝ) ^ ζ) ^ (ε / 2))
    (eQ : ((A : ℝ) + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (ζ * ε))
    (ex₀ : 2 * (x₀ + JS + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (1 : ℝ))
    (eZ : (1 + csmp4Bp P) * (Yn : ℝ) ^ (2 * csmp3Tau P.natDegree + 2 * ζ + (2 * r : ℝ) * ζ) ≤
      (Yn : ℝ) ^ (1 : ℝ))
    (eT : 2 * (Yn : ℝ) ^ (ζ / 10) ≤ (Yn : ℝ) ^ ζ)
    (J : Finset ℕ) (hJY : ∀ y ∈ J, Yn ≤ y ∧ y < 2 * Yn) (Anat L : ℕ)
    (hAY : (Yn : ℝ) ≤ Anat) (hAL : (Anat : ℝ) + L ≤ 2 * Yn + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (bad : Finset ℤ)
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖((Yn : ℝ) : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - ((Yn : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ ⌊((Yn : ℝ) ^ ζ) ^ 2⌋₊
              (costlT ε ((Yn : ℝ) ^ ζ)) (csmp4Bp P * mixedsD0 q ε ((Yn : ℝ) ^ ζ))
              (mixedsWII P.natDegree ((Yn : ℝ) ^ ζ) (mixedsD0 q ε ((Yn : ℝ) ^ ζ))
                (costsMM M m₁ m₂) ((Anat : ℤ) + n)) F
              ((Anat : ℤ) + n)‖ ≤ C * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ))
    (hYnn : 0 ≤ (Yn : ℝ))
    (hw : ∀ y u, 0 ≤ mixedsWII P.natDegree ((Yn : ℝ) ^ ζ) (mixedsD0 q ε ((Yn : ℝ) ^ ζ))
      (costsMM M m₁ m₂) y u)
    (hyp : ∀ hne, MixedLocalHypZ
      (mixedsSh P.natDegree hP1 2 (Or.inr rfl) _ (mixedZc Sz S) jstar r q)
      (mixedsFr P.natDegree hP1 2 (Or.inr rfl) _ jstar r q ε ((Yn : ℝ) ^ ζ) hne) ε
      ((Yn : ℝ) ^ ζ)
      (mixedsData mixedZeckA (mixedsPPost (mixedZc Sz S) q
          (mixedsIIPP P hP1 hlead Sz S jstar M m₁ m₂ hM))
        (csmp3Jg (Anat : ℤ) L bad) ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ Yn hYnn
        (mixedsWII P.natDegree ((Yn : ℝ) ^ ζ) (mixedsD0 q ε ((Yn : ℝ) ^ ζ)) (costsMM M m₁ m₂))
        hw (mixedsD0 q ε ((Yn : ℝ) ^ ζ)) (mixedsD0_pos hq ε ((Yn : ℝ) ^ ζ)))) :
    MixedCharLocalRepZ
      (mixedZShapeOf P.natDegree hP1 2 (Or.inr rfl) _ (mixedZc Sz S) jstar
        (mixedsCS r P.natDegree hP1 q))
      ε ((Yn : ℝ) ^ ζ) k (θ (ccharEnum (mixedPositions Sz S) jstar)) Yn
      (fun y => mixedPhase P q Sz S θ α Q₀ (m₁ * y) *
        conj (mixedPhase P q Sz S θ α Q₀ (m₂ * y))) J
      (C * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ) +
        2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          mixedsIIGB P hP1 hlead Sz S jstar ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊
            (costsJt2 ε ζ (mixedsLstar r P.natDegree) P.natDegree M Yn)
            ((m₁ * y : ℕ) : ℤ) ∨
          mixedsIIGB P hP1 hlead Sz S jstar ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊
            (costsJt2 ε ζ (mixedsLstar r P.natDegree) P.natDegree M Yn)
            ((m₂ * y : ℕ) : ℤ))).card : ℝ) / Yn +
        costsCTC2 A (2 * (mixedPositions Sz S).card) (csmp4Bp P) P.natDegree CR *
          (Yn : ℝ) ^ (-(ζ * ε)) +
        1 / Yn) := by
  -- notation
  set s := P.natDegree with hs_def
  set Lstar := mixedsLstar r s with hLstar_def
  set Y : ℝ := (Yn : ℝ) with hYdef
  set τ := csmp3Tau s with hτ_def
  set N : ℝ := Y ^ ζ with hN_def
  set Q : ℝ := costlQ ε N with hQ_def
  set H := costlH ε with hH_def
  set Mu := costlM Lstar ε with hMu_def
  set sh := mixedsShF s hP1 2 (Or.inr rfl) (mixedPositions Sz S).card jstar r with hsh
  set pp := mixedsIIPP P hP1 hlead Sz S jstar M m₁ m₂ hM with hpp
  set D₀ := mixedsD0 q ε N with hD₀_def
  have hL : 2 < Lstar := mixedsLstar_gt r s
  have hL3 : 3 ≤ Lstar := mixedsLstar_ge r s
  -- basic facts
  have hK0 : (0 : ℝ) ≤ mixedK r s := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hζτ : ζ ≤ τ := by nlinarith
  have hτ1 : τ ≤ 1 / 200 := csmp3Tau_le hP1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hY0 : 0 < Y := by linarith only [hY1]
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hζ0.le
  have hN0 : 0 < N := by linarith only [hN1]
  have hQY : Q = Y ^ (ζ * ε) := by rw [hQ_def, costlQ, hN_def, ← Real.rpow_mul hY0.le]
  rw [Real.rpow_zero, mul_one] at eQ ex₀
  rw [Real.rpow_one] at ex₀ eZ
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hA1 : (1 : ℝ) ≤ A := by
    have := (hb.pos 1 le_rfl).trans (hb.le 1 le_rfl)
    exact_mod_cast this
  have hQA : (A : ℝ) + 1 < Q := by rw [hQY]; linarith only [eQ]
  have hQ2 : 2 ≤ Q := by rw [hQY]; linarith only [eQ, hA0]
  have hQ1 : 1 < Q := by linarith only [hQ2]
  have hQ0 : 0 < Q := by linarith only [hQ2]
  have hN1' : 1 < N := by
    by_contra h
    push Not at h
    have : Q ≤ 1 := by
      rw [hQ_def, costlQ]
      exact Real.rpow_le_one (by linarith) h hε.le
    linarith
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
  have hYX : Y ≤ Xr := by rw [hXr]; nlinarith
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
  -- the ordinary parameters
  have hε1' : ε ≤ 1 := by linarith only [hε1]
  have hof := fun a => mixedsII_ord_facts (hq a) hε hε1' hN1' (hqN a) (Lstar := Lstar)
    (by linarith only [hL3])
  have hD₀1 : 1 ≤ D₀ := mixedsD0_pos hq ε N
  have hD₀N : (D₀ : ℝ) ≤ N ^ (2 * r) := mixedsII_D0_le hq hε hε1' hN1' hqN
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
      have : ζ * ε * H ≤ 2 * ζ := by nlinarith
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
    · have : (z : ℝ) ≤ (pp.mm i : ℝ) * z := by nlinarith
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
  set G : ℕ → ℂ := fun y => mixedPhase P q Sz S θ α Q₀ (m₁ * y) *
    conj (mixedPhase P q Sz S θ α Q₀ (m₂ * y)) with hG_def
  have hGn : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hG_def]
    rw [norm_mul, Complex.norm_conj]
    have h1 : ‖mixedPhase P q Sz S θ α Q₀ (m₁ * n)‖ = 1 := by
      simp only [mixedPhase]; rw [eR_eq_e, GelfondSarnak.norm_e]
    have h2 : ‖mixedPhase P q Sz S θ α Q₀ (m₂ * n)‖ = 1 := by
      simp only [mixedPhase]; rw [eR_eq_e, GelfondSarnak.norm_e]
    rw [h1, h2]; norm_num
  have hng2 : sh.ng = 2 := rfl
  have hGact : ∀ n < L, G ((Anat : ℤ) + n).toNat =
      mixedsAct pp q Sz S θ α Q₀ ((Anat : ℤ) + n) := by
    intro n _
    rw [mixeds_act_prod, mixeds_act_two (sh := sh) hng2]
    have hzr : Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, hAY]
    have hmz : ∀ i : Fin 2, x₀ ≤ ((costsMM M m₁ m₂ i : ℤ) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
      intro i
      have h0 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by linarith only [hzr, hY0]
      have hmi : (1 : ℝ) ≤ ((costsMM M m₁ m₂ i : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ costsMM M m₁ m₂ i := le_trans (by exact_mod_cast hM) (hmmge i)
        exact_mod_cast this
      have : (((Anat : ℤ) + n : ℤ) : ℝ) ≤
          ((costsMM M m₁ m₂ i : ℤ) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by nlinarith
      linarith only [this, hzr, hx₀Y]
    have hmi0 : ∀ i : Fin 2, 0 ≤ costsMM M m₁ m₂ i := fun i =>
      le_trans (Int.natCast_nonneg _) (hmmge i)
    have h0 := mixeds_copy hPI hP1 hlead q Sz S (ng := 2) (Or.inr rfl) jstar
      (υ := min (1 / 10) (costsKappa s / 8)) (Lstar := Lstar) (sB := 1) (C₁ := 20)
      (mixeds_upsilon s hP1) hL θ α Q₀ (costsMM M m₁ m₂) (costsMM_ne hM m₁ m₂)
      (fun x hx => (hRmono x x hx le_rfl).1) 0 (hmi0 0)
      ((Anat : ℤ) + n) (by positivity) (hmz 0)
    have h1 := mixeds_copy hPI hP1 hlead q Sz S (ng := 2) (Or.inr rfl) jstar
      (υ := min (1 / 10) (costsKappa s / 8)) (Lstar := Lstar) (sB := 1) (C₁ := 20)
      (mixeds_upsilon s hP1) hL θ α Q₀ (costsMM M m₁ m₂) (costsMM_ne hM m₁ m₂)
      (fun x hx => (hRmono x x hx le_rfl).1) 1 (hmi0 1)
      ((Anat : ℤ) + n) (by positivity) (hmz 1)
    refine Eq.trans ?_ (congrArg₂ (fun u v => u * conj v) h0 h1).symm
    simp only [hG_def]
    rw [hmm0, hmm1, Int.toNat_natCast, Int.toNat_natCast]
  -- the exact ordinary readout
  have hlt : ∀ n < L, ∀ i j a, ((costsVN pp i j ((Anat : ℤ) + n) : ℕ) : ℤ) <
      ((mixedsOQ (q a) ε N : ℕ) : ℤ) ^ mixedsOM (q a) Lstar ε N := by
    intro n hn i j a
    have hz : (Anat : ℤ) ≤ (Anat : ℤ) + n := by omega
    obtain ⟨hz1, -⟩ := hpos i j _ hz
    have hv := hVN i j _ hz
    set x : ℝ := (pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) + pp.jj j with hx
    have hVR : costsVR pp i j (((Anat : ℤ) + n : ℤ) : ℝ) ≤ CR * x ^ s := by
      show csmp2PolyR s (csmp4A P) (csmp4Bp P) x + (((fun _ => 0) : ℕ → ℕ) (pp.jj j) : ℝ) ≤ _
      simp only [Nat.cast_zero, add_zero]
      exact (le_abs_self _).trans (hCR x (hY1.trans hz1))
    have hmi2 : (pp.mm i : ℝ) ≤ 2 * M := by
      have : pp.mm i ≤ 2 * (M : ℤ) := hmmle i
      exact_mod_cast this
    have hmi0 : (0 : ℝ) ≤ (pp.mm i : ℝ) := by
      have : (0 : ℤ) ≤ pp.mm i := le_trans (Int.natCast_nonneg _) (hmmge i)
      exact_mod_cast this
    have hx9 : x ≤ 9 * Xr := by
      have hnL : (n : ℝ) < L := by exact_mod_cast hn
      have h4 : (((Anat : ℤ) + n : ℤ) : ℝ) ≤ 4 * Y := by
        push_cast; linarith only [hAL, hnL, hY1]
      have h40 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by push_cast; positivity
      have h5 : (pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) ≤ 2 * M * (4 * Y) :=
        mul_le_mul hmi2 h4 h40 (by positivity)
      have hjj : (pp.jj j : ℝ) ≤ JS := hjjJ j
      rw [hx, hXr]
      have h6 : Y ≤ Xr := hYX
      rw [hXr] at h6
      linarith only [h5, hjj, hJSY, h6, hY0]
    have hx0 : 0 ≤ x := by linarith only [hz1, hY0]
    have hxs : CR * x ^ s ≤ CR * (9 * Xr) ^ s :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx9 s) hCR0
    have hNL : N ^ Lstar ≤ (mixedsOQ (q a) ε N : ℝ) ^ mixedsOM (q a) Lstar ε N :=
      (hof a).2.2.2.2.1
    have hNL' : N ^ Lstar = Y ^ (ζ * Lstar) := hNp Lstar
    have hreal : ((costsVN pp i j ((Anat : ℤ) + n) : ℕ) : ℝ) <
        (mixedsOQ (q a) ε N : ℝ) ^ mixedsOM (q a) Lstar ε N := by
      rw [hv]
      calc costsVR pp i j (((Anat : ℤ) + n : ℤ) : ℝ) ≤ CR * (9 * Xr) ^ s := hVR.trans hxs
        _ < Y ^ (ζ * Lstar) := hRL
        _ = N ^ Lstar := hNL'.symm
        _ ≤ _ := hNL
    exact_mod_cast hreal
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
    mixedsIIGB P hP1 hlead Sz S jstar ε N R Jt ((m₁ * y : ℕ) : ℤ) ∨
    mixedsIIGB P hP1 hlead Sz S jstar ε N R Jt ((m₂ * y : ℕ) : ℤ)) with hG12s
  have hGB : (((range L).filter (fun n : ℕ =>
      costsGridBad mixedZeckA pp ε N R Jt ((Anat : ℤ) + n))).card : ℝ) ≤ (G12s.card : ℝ) := by
    have hle : ((range L).filter (fun n : ℕ =>
        costsGridBad mixedZeckA pp ε N R Jt ((Anat : ℤ) + n))).card ≤ G12s.card := by
      refine Finset.card_le_card_of_injOn (fun n => Anat + n) ?_ ?_
      · intro n hn
        have hn' : n ∈ (range L).filter (fun n : ℕ =>
            costsGridBad mixedZeckA pp ε N R Jt ((Anat : ℤ) + n)) := hn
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
        obtain ⟨i, hi⟩ := costs_gridBad_pair P hP1 hlead (mixedPositions Sz S) jstar
          (min (1 / 10) (costsKappa s / 8)) Lstar (mixeds_upsilon s hP1) hL (fun _ => 0)
          M m₁ m₂ hM ε N R Jt _ hgb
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
  set T := costlT ε N with hT_def
  set Z := ⌊N ^ 2⌋₊ + pp.Bp * D₀ * U * T with hZ_def
  obtain ⟨hZb, -⟩ := costs_Z_bound (csmp4Bp P) hY1 hζ0 hε hε1 (csmp3Tau_pos s).le eT
  have hZ0b : ((⌊N ^ 2⌋₊ + csmp4Bp P * U * T : ℕ) : ℝ) ≤ (1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ) :=
    hZb
  have hZD : Z ≤ D₀ * (⌊N ^ 2⌋₊ + csmp4Bp P * U * T) := by
    have hB : pp.Bp = csmp4Bp P := rfl
    rw [hZ_def, hB, Nat.mul_add]
    have h1 : ⌊N ^ 2⌋₊ ≤ D₀ * ⌊N ^ 2⌋₊ := Nat.le_mul_of_pos_left _ hD₀1
    have h2 : csmp4Bp P * D₀ * U * T = D₀ * (csmp4Bp P * U * T) := by ring
    omega
  have hN2r : (N : ℝ) ^ (2 * r) = Y ^ ((2 * r : ℝ) * ζ) := by
    rw [hN_def, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; push_cast; ring_nf
  have hZb' : (Z : ℝ) ≤ (1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ + (2 * r : ℝ) * ζ) := by
    have h1 : (Z : ℝ) ≤ (D₀ : ℝ) * ((⌊N ^ 2⌋₊ + csmp4Bp P * U * T : ℕ) : ℝ) := by
      exact_mod_cast hZD
    have h2 : (D₀ : ℝ) * ((⌊N ^ 2⌋₊ + csmp4Bp P * U * T : ℕ) : ℝ) ≤
        N ^ (2 * r) * ((1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ)) :=
      mul_le_mul hD₀N hZ0b (Nat.cast_nonneg _) (by positivity)
    have e : N ^ (2 * r) * ((1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ)) =
        (1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ + (2 * r : ℝ) * ζ) := by
      rw [hN2r, Real.rpow_add hY0 (2 * τ + 2 * ζ)]; ring
    linarith only [h1, h2, e]
  have hZY : (Z : ℝ) ≤ Y := hZb'.trans eZ
  set Lp := costlh mixedZeckA ε N Jt with hLp_def
  have hJt1 : 1 ≤ Jt := by omega
  obtain ⟨hqLp, hLp1⟩ := costs_q_high hb hQ1 hJt1
  have hmono : ∀ i j, Monotone (fun n : ℕ => costsVN pp i j ((Anat : ℤ) + n)) := fun i j =>
    costs_VN_mono pp rfl rfl rfl (fun x x' hx hxx' => (hRmono x x' hx hxx').2) i j _
      (le_trans (Int.natCast_nonneg _) (hmmge i)) (hx₀Y.trans (hpos i j _ le_rfl).1)
  set Dmax := ⌊2 * CR * (9 * Xr) ^ s⌋₊ with hDmax
  have hD : ∀ i j, costsVN pp i j ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) ≤
      costsVN pp i j (Anat : ℤ) + Dmax := by
    intro i j
    have hz1 := hpos i j (Anat : ℤ) le_rfl
    have hz2 := hpos i j ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (by omega)
    have hmi0 : (0 : ℝ) ≤ (pp.mm i : ℝ) := by
      have : (0 : ℤ) ≤ pp.mm i := le_trans (Int.natCast_nonneg _) (hmmge i)
      exact_mod_cast this
    have hmi2 : (pp.mm i : ℝ) ≤ 2 * M := by
      have : pp.mm i ≤ 2 * (M : ℤ) := hmmle i
      exact_mod_cast this
    have hLZ0 : (0 : ℝ) ≤ ((L + Z : ℕ) : ℝ) := Nat.cast_nonneg _
    refine (costs_VN_incr pp rfl rfl rfl (fun x hx => (hRmono x x hx le_rfl).1) hCR i j
      (Anat : ℤ) ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (hx₀Y.trans hz1.1) (hY1.trans hz1.1) ?_
      (hVN i j _ le_rfl) (hVN i j _ (by omega))).trans
      (Nat.add_le_add_left (Nat.floor_mono ?_) _)
    · have : (((Anat : ℤ) : ℤ) : ℝ) ≤ (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; push_cast at hLZ0; linarith only [hLZ0]
      have := mul_le_mul_of_nonneg_left this hmi0
      linarith only [this]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by linarith only [hz2.1, hY0])
      have hjj : (pp.jj j : ℝ) ≤ JS := hjjJ j
      have h4 : (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) ≤ 4 * Y := by
        push_cast; linarith only [hAL, hZY, hY1]
      have h40 : (0 : ℝ) ≤ (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; positivity
      have h5 : (pp.mm i : ℝ) * (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) ≤ 2 * M * (4 * Y) :=
        mul_le_mul hmi2 h4 (by push_cast; positivity) (by positivity)
      have h6 : Y ≤ Xr := hYX
      rw [hXr] at h6 ⊢
      linarith only [h5, hjj, hJSY, h6, hY0]
  have hTCc := costs_termchange_card hb pp (Anat : ℤ) L Lp Z hLp1 hmono Dmax hD
  have hDm : (Dmax : ℝ) ≤ (2 * CR * 9 ^ s) * Xr ^ s := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_); rw [mul_pow]; ring
  have hq1 : (COst.q mixedZeckA Lp : ℝ) ≤ ((A : ℝ) + 1) * COst.q mixedZeckA (Lp - 1) := by
    have := cost_q_succ_le hb (Lp - 1)
    rw [Nat.sub_add_cancel hLp1] at this
    exact_mod_cast this
  have hDb := costs_D_bound (Dm := (Dmax : ℝ)) (q0 := (COst.q mixedZeckA (Lp - 1) : ℝ))
    (q1 := (COst.q mixedZeckA Lp : ℝ))
    (Q := Q) (QJ := Q ^ Jt) (Tst := Tstar) (Xs := Xr ^ s) (Y := Y) (CR5 := 2 * CR * 9 ^ s)
    (A := (A : ℝ)) hA0 (by positivity) hqLp hq1 hTQJ rfl hY1 hQ1.le hDm (by positivity)
  have hD' : (((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1 ≤
      (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ) := by
    have h1 : (((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) ≤
        ((Dmax : ℝ) + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := Dmax + COst.q mixedZeckA Lp)
        (n := COst.q mixedZeckA (Lp - 1))
      push_cast at this; exact this
    have hQY1 : 1 ≤ Q * Y ^ (1 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hQ1.le (Real.one_le_rpow hY1 (by norm_num))
    rw [← hQY]
    calc (((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1
        ≤ (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 1) * Q * Y ^ (1 / 100 : ℝ) +
          Q * Y ^ (1 / 100 : ℝ) := by linarith only [h1, hDb, hQY1]
      _ = (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) * Q * Y ^ (1 / 100 : ℝ) := by ring
  have hW : ∀ y u, mixedsWII s N D₀ (costsMM M m₁ m₂) y u ≤ N ^ (mixedK r s : ℝ) :=
    fun y u => mixedsW_le (g := 2) le_rfl r s (Finset.Icc 1 s) le_rfl hN1 D₀ _ _ (y : ℝ) u
  have hTCerr := mixedsII_tc_err (W := N ^ (mixedK r s : ℝ))
    (TC := ((sh.ng * sh.nS : ℕ) : ℝ) *
      ((Z : ℝ) * ((((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1)))
    (Z := (Z : ℝ)) (D := (((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1)
    (nS := ((sh.ng * sh.nS : ℕ) : ℝ)) (Bp := (csmp4Bp P : ℝ))
    (cD := 2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) (ζ := ζ) (ε := ε) (τ := τ)
    (Kw := (mixedK r s : ℝ)) (ρ := (2 * r : ℝ)) hY1 hζ0 (by linarith only [hε1])
    (by linarith only [hζKw])
    hτ1 (le_of_eq (hNp _)) (by positivity) le_rfl (Nat.cast_nonneg _) hZb'
    (by positivity) hD' (Nat.cast_nonneg _) (by positivity)
  -- the representation
  have hne : 0 < costlUpperCount sh ε := mixeds_upperCount_pos sh hε hε1' hL3
  have hfr := mixedsII_frameOK r s hP1 2 (Or.inr rfl) (mixedPositions Sz S).card jstar q hq hε hε1' hN1' hqN hne
  have hzc : ∀ j, j ∈ insert jstar (mixedZc Sz S) ↔ pp.jj j ∈ Sz :=
    mixedsII_zc_iff Sz S jstar hjs
  have hQ1' : ((1 : ℕ) : ℝ) + 1 < costlQ ε N := by
    have : ((1 : ℕ) : ℝ) + 1 ≤ (A : ℝ) + 1 := by push_cast; linarith only [hA1]
    linarith only [this, hQA]
  have hH1 : 1 ≤ costlH ε := by omega
  have hrep := mixeds_box_rep (zc := mixedZc Sz S) (k := k) q pp Sz S θ α hzc hq
    (fun a => (hof a).1) (fun a => (hof a).2.2.2.1) hQ1' hH1 hHJ hJM hne hfr hYnn Q₀ hQ₀
    (Anat : ℤ) (Int.natCast_nonneg _) L bad U (mixedsWII s N D₀ (costsMM M m₁ m₂)) hw hW
    (hyp hne) htr hRpos hVN hlt G hGn hGact
  have h2 := mixeds_rep_insert hrep hsub hY0 hGn
  refine mixeds_rep_mono h2 ?_
  have hCTC : costsCTC2 A (2 * (mixedPositions Sz S).card) (csmp4Bp P) s CR = ((sh.ng * sh.nS : ℕ) : ℝ) *
      (1 + (csmp4Bp P : ℝ)) * (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) := rfl
  have hWm : 0 ≤ N ^ (mixedK r s : ℝ) := by positivity
  have e1 : 2 * (((Finset.range L).filter (fun n : ℕ =>
      costsGridBad mixedZeckA pp ε N R Jt ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (G12s.card : ℝ) / Y := by gcongr
  have hTCc' : (((Finset.range L).filter (fun n : ℕ => costsTermChange mixedZeckA pp
      (costlh mixedZeckA ε N Jt) Z ((Anat : ℤ) + n))).card : ℝ) ≤
      ((sh.ng * sh.nS : ℕ) : ℝ) *
        ((Z : ℝ) * ((((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1)) := by
    have := hTCc
    push_cast at this ⊢
    exact this
  have e2 : N ^ (mixedK r s : ℝ) * (((Finset.range L).filter (fun n : ℕ =>
      costsTermChange mixedZeckA pp (costlh mixedZeckA ε N Jt) Z ((Anat : ℤ) + n))).card : ℝ) /
      Y ≤ N ^ (mixedK r s : ℝ) * (((sh.ng * sh.nS : ℕ) : ℝ) *
        ((Z : ℝ) * ((((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1))) / Y := by
    gcongr
  have e3 : ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y ≤
      1 / Y := by
    gcongr
    exact_mod_cast hdiff
  show C * N ^ (-2 : ℝ) + 2 * (((Finset.range L).filter (fun n : ℕ =>
      costsGridBad mixedZeckA pp ε N R Jt ((Anat : ℤ) + n))).card : ℝ) / Y +
      N ^ (mixedK r s : ℝ) * (((Finset.range L).filter (fun n : ℕ => costsTermChange mixedZeckA pp
        (costlh mixedZeckA ε N Jt) Z ((Anat : ℤ) + n))).card : ℝ) / Y +
      ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y ≤
    C * N ^ (-2 : ℝ) + 2 * (G12s.card : ℝ) / Y +
      costsCTC2 A (2 * (mixedPositions Sz S).card) (csmp4Bp P) s CR * Y ^ (-(ζ * ε)) + 1 / Y
  rw [hCTC]
  linarith only [e1, e2, e3, hTCerr]

end GelfondSarnak.LocalLaws
