import GelfondSarnak.PisotNumeration.CXFtuTbl
import GelfondSarnak.PisotNumeration.CFOrbOrbit

/-!
# The block estimate for the double table

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
"Lemma `c:ray-tori` through the finite negative band: the double table is constant off
`H^{C}` affine hyperplanes on each class of the common torus of denominator `D₊D₋`". The block
estimate of `cfOrb_block_glue`, from Dirichlet GRH through `a:polynomial-twist` for
the double table `cxftuTbl` at the common torus point `x_v = p_R(v/(D₊D₋))`, with the complexity
exponent `C_n` assembled from the positive table (`c:ray-tori`, part 4) and the negative table
(`cxftu_negTab_piecewise`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- The complexity of the double table as a power of `H`. -/
theorem cxftu_pw_bound {H NP NN : ℝ} {a b DP DN m nS : ℕ} (hH : 2 ≤ H) (_hNP0 : 0 ≤ NP)
    (hNP : NP ≤ H ^ a) (_hNN0 : 0 ≤ NN) (hNN : NN ≤ H ^ b) :
    (nS : ℝ) * ((NP * (DN : ℝ) ^ m + m * (DN : ℝ)) + (NN * (DP : ℝ) ^ m + m * (DP : ℝ))) ≤
      H ^ (a + b + nS * (DN ^ m + m * DN + DP ^ m + m * DP) + 1) := by
  have hH1 : 1 ≤ H := by linarith
  set K0 := nS * (DN ^ m + m * DN + DP ^ m + m * DP) with hK0
  have hab : 1 ≤ H ^ (a + b) := one_le_pow₀ hH1
  have ha : NP ≤ H ^ (a + b) := hNP.trans (pow_le_pow_right₀ hH1 (by omega))
  have hb : NN ≤ H ^ (a + b) := hNN.trans (pow_le_pow_right₀ hH1 (by omega))
  have h1 : (nS : ℝ) * ((NP * (DN : ℝ) ^ m + m * (DN : ℝ)) + (NN * (DP : ℝ) ^ m + m * (DP : ℝ)))
      ≤ H ^ (a + b) * K0 := by
    rw [hK0]; push_cast
    have e1 : NP * (DN : ℝ) ^ m ≤ H ^ (a + b) * (DN : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have e2 : (m : ℝ) * DN ≤ H ^ (a + b) * (m * DN) := le_mul_of_one_le_left (by positivity) hab
    have e3 : NN * (DP : ℝ) ^ m ≤ H ^ (a + b) * (DP : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have e4 : (m : ℝ) * DP ≤ H ^ (a + b) * (m * DP) := le_mul_of_one_le_left (by positivity) hab
    have hS : (0 : ℝ) ≤ nS := Nat.cast_nonneg _
    nlinarith
  have h2 : (K0 : ℝ) ≤ H ^ (K0 + 1) := by
    have h3 : (K0 : ℝ) < 2 ^ K0 := by exact_mod_cast Nat.lt_two_pow_self
    have h4 : (2 : ℝ) ^ K0 ≤ H ^ K0 := pow_le_pow_left₀ (by norm_num) hH K0
    have h5 : H ^ K0 ≤ H ^ (K0 + 1) := pow_le_pow_right₀ hH1 (by omega)
    linarith
  calc _ ≤ H ^ (a + b) * K0 := h1
    _ ≤ H ^ (a + b) * H ^ (K0 + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = H ^ (a + b + K0 + 1) := by rw [← pow_add]; ring_nf

theorem cxftu_rpow_le_pow {H C : ℝ} (hH : 1 ≤ H) : H ^ C ≤ H ^ ⌈C⌉₊ := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hH (Nat.le_ceil C)

set_option maxHeartbeats 1000000 in
/-- Paper: c:full-automata (quantitative evaluation): the block estimate for the
double table at the common torus point of denominator `D₊D₋`. -/
theorem cxftu_glue_inst (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hP : IsPisot β)
    (hβ : ∀ m : ℤ, β ≠ m) (FrP FrN : PisotFrame (lowFirst M) β) (B : CTermBox β) {t₀ : ℝ}
    (ht₀ : t₀ ∈ ZInv β) (rad : S → S) (o : S → ℝ → ℂ) (ho : ∀ s x, ‖o s x‖ ≤ 1) (A₄ : ℕ)
    (P : Polynomial ℚ) (hint : IntegerValued P) (hdeg : 1 ≤ P.natDegree) (k : ℕ) :
    ∃ (Cβc Cn : ℕ) (Kc c0 : ℝ) (A EM ET : ℕ), 0 < Cβc ∧ 1 ≤ Cn ∧ 0 < Kc ∧ 0 < c0 ∧
      ∀ w : ℕ, 1 ≤ w → 2 ≤ β ^ w → ∀ X : ℝ, 2 ≤ X →
        ((P.natDegree.factorial * (Cβc * (FrP.D0 (Nat.succ_pos _) * FrN.D0 (Nat.succ_pos _)) *
          cTermNβ β ^ (cTermR β P.natDegree w)) : ℕ) : ℝ) * (β ^ w) ^ ET ≤ X ^ (1 / 8 : ℝ) →
        ∀ (b cls W₁ : ℕ) (D : FrN.FQ × FrN.V0 × ℝ) (Fb : ℕ → ℂ), (∀ n, ‖Fb n‖ ≤ 1) →
        ∀ (lb hb m : ℕ) (a : ℕ → ℕ) (E Fail : Finset ℕ), 1 ≤ lb → (hb : ℝ) ≤ X + 1 →
          Monotone a → a 0 ≤ lb → hb ≤ a m →
          (∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, ∀ n' ∈ cfOrbPiece a lb hb j, n ∉ E → n' ∉ E →
            cTermImage FrP P.natDegree w W₁ (((intEval P n + b : ℤ) : ℝ) / 1) =
              cTermImage FrP P.natDegree w W₁ (((intEval P n' + b : ℤ) : ℝ) / 1)) →
        ∀ (N : ℕ), (N : ℝ) ≤ X → ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
        ∀ (cut : ProgressionCut) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
        (∀ n ∈ cut.indices N, n ∉ Fail → Fb n =
          cxftuTbl FrP FrN B t₀ P.natDegree rad o A₄ w cls W₁ D
            (cTermImage FrP P.natDegree w W₁ (((intEval P n + b : ℤ) : ℝ) / 1))
            (cTermPt β 1 (FrP.D0 (Nat.succ_pos _) * FrN.D0 (Nat.succ_pos _))
              (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))) →
        ‖∑ n ∈ Ico lb hb, (if n ∈ cut.indices N then
            (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * Fb n else 0)‖ ≤
          2 * ((Fail.card : ℝ) + E.card) +
            2 * cfOrbCH (Fintype.card (Fin P.natDegree × Fin (dimP β - 1))) *
              ((β ^ w) ^ (6 * Cn))⁻¹ * ((Ico lb hb).card : ℝ) +
            m * (((P.natDegree.factorial * (Cβc * (FrP.D0 (Nat.succ_pos _) *
              FrN.D0 (Nat.succ_pos _)) * cTermNβ β ^ (cTermR β P.natDegree w)) : ℕ) : ℝ) *
              ((β ^ w) ^ EM * (Kc * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A))) := by
  set s := P.natDegree with hs
  have hd : 2 ≤ dimP β := two_le_dimP (fun n h => hβ n h.symm)
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  obtain ⟨Cβc, Csize, hCβc, hrt, hpw4⟩ := cTermRayTori_holds β hP hβ 1 ⟨1, by simp⟩ one_pos
  set StP : CTermSetup β M := ⟨FrP, B, t₀, 1, s, 1⟩ with hStP
  set StN : CTermSetup β M := ⟨FrN, B, t₀, 1, s, 1⟩ with hStN
  obtain ⟨CP, hCP⟩ := hpw4 S M StP rfl P hint rfl
  have hbound : ∀ D R : ℕ, 0 < D → ∀ (a : Fin (dimP β) → ℤ)
      (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ), (∀ k, physPoint β (-((1 / 1) / ((D : ℝ) * β ^ R))) k =
      ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (Cβc * D * cTermNβ β ^ R : ℕ)) →
      ∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R) := by
    intro D R hD a U hrep k p
    obtain ⟨a', U', h1, -, h3, -⟩ := hrt D R hD
    have hM : 0 < Cβc * D * cTermNβ β ^ R :=
      Nat.mul_pos (Nat.mul_pos hCβc hD) (pow_pos (calgNβ_pos (β := β) hβ0) R)
    rw [cterm_rep_unique hM _ a a' U U' hrep h1]
    exact h3 k p
  obtain ⟨CN, hCN⟩ := cxftu_negTab_piecewise hP Cβc Csize hbound StN P hint rfl rad o A₄
  set DP := FrP.D0 (Nat.succ_pos _) with hDP
  set DN := FrN.D0 (Nat.succ_pos _) with hDN
  have hDP0 : 0 < DP := FrP.D0_pos _
  have hDN0 : 0 < DN := FrN.D0_pos _
  set mm := Fintype.card (Fin s × Fin (dimP β - 1)) with hmm
  set Cn := ⌈CP⌉₊ + ⌈CN⌉₊ + Fintype.card S * (DN ^ mm + mm * DN + DP ^ mm + mm * DP) + 1
    with hCn
  obtain ⟨Kc, c0, A, EM, ET, hKc, hc0, hglue⟩ := cfOrb_block_glue (β := β) hGRH s hdeg hd Cn
    (by omega) k
  refine ⟨Cβc, Cn, Kc, c0, A, EM, ET, hCβc, by omega, hKc, hc0, ?_⟩
  intro w hw hH2 X hX hTH b cls W₁ D Fb hFb lb hb m a E Fail hlb hhb ha ha0 ham hU N hN u hu
    cut Q₀ hQ₀ hgood
  set H := β ^ w with hH
  have hH1 : 1 ≤ H := by linarith
  set R := cTermR β s w with hR
  obtain ⟨aR, UR, hid, -, -, h2R, -⟩ := hrt (DP * DN) R (Nat.mul_pos hDP0 hDN0)
  obtain ⟨AR, hAR, hclR⟩ := h2R P hint 0
  set Mw := Cβc * (DP * DN) * cTermNβ β ^ R with hMw
  set T := s.factorial * Mw with hTdef
  have hTpos : 0 < T := by
    rw [hTdef, hMw]
    have := Nat.factorial_pos s
    have := pow_pos (calgNβ_pos (β := β) hβ0) R
    positivity
  have hAR' : ∀ n : ℕ, ((s.factorial : ℕ) : ℚ) * (P.eval (n : ℚ) - P.eval 0) =
      ∑ l : Fin s, (AR l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) := by
    intro n
    have := hAR n
    simp only [Nat.add_zero, Nat.cast_zero] at this
    exact this
  have hidP := cxftu_rep_mul (Cβc := Cβc) (D₁ := DP) (D₂ := DN) hDN0 aR UR hid
  have hidN := cxftu_rep_mul (Cβc := Cβc) (D₁ := DN) (D₂ := DP) hDP0 aR UR
    (by rw [Nat.mul_comm DN DP]; exact hid)
  set TP : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → (Fin (dimP β) → ℝ) := fun r =>
    cTermTorusPt aR UR Mw (intEval P (r + 0) + (b : ℤ)) (intEval P 0 + (b : ℤ)) AR with hTP
  set tbl : Finset (S → S) → (Fin (dimP β) → ℝ) → ℂ := fun V =>
    cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁ D V with htbl
  have hpw : ∀ V, ∀ r < T, CTermPiecewise (fun θ => tbl V (TP r θ)) (H ^ Cn) := by
    intro V r _
    have h := cxftu_tbl_piecewise hW hP FrP FrN B ht₀ s rad o A₄ w cls W₁ D V aR UR
      (intEval P (r + 0) + (b : ℤ)) (intEval P 0 + (b : ℤ)) AR
      (fun q => hCP w hw aR UR hidP AR hAR' (b : ℤ) (r + 0) (cxftsCyl M q) V W₁)
      (fun q => hCN w hw aR UR hidN AR hAR' (b : ℤ) (r + 0) cls D q)
    refine cfOrb_piecewise_mono h ?_
    exact cxftu_pw_bound (by simpa [hH] using hH2) (by positivity) (cxftu_rpow_le_pow hH1)
      (by positivity) (cxftu_rpow_le_pow hH1)
  have hxT : ∀ n, 1 ≤ n → ∃ z : Fin (dimP β) → ℤ,
      cTermPt β 1 (DP * DN) R ((intEval P n + b : ℤ) : ℝ) =
        TP (n % T) (cTermParam β s T n) + fun k => (z k : ℝ) := by
    intro n _
    obtain ⟨z, hz⟩ := hclR (b : ℤ) (n % T) n (Nat.mod_modEq n T).symm
    exact ⟨z, funext fun k => hz k⟩
  exact hglue X H T hX hH2 hTpos hTH Fb
    (fun n => cTermImage FrP s w W₁ (((intEval P n + b : ℤ) : ℝ) / 1)) tbl TP
    (fun n => cTermPt β 1 (DP * DN) R ((intEval P n + b : ℤ) : ℝ)) hFb
    (fun V y => cxftu_tbl_norm_le FrP FrN B t₀ s rad o ho A₄ w cls W₁ D V y)
    (fun V y z => cxftu_tbl_add_int hW hP FrP FrN B ht₀ s rad o A₄ w cls W₁ D V y z) hpw hxT
    lb hb m a E Fail hlb hhb ha ha0 ham hU N hN u hu cut Q₀ hQ₀ hgood

end GelfondSarnak.PisotNumeration
