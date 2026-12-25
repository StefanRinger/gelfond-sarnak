import GelfondSarnak.LocalLaws.MixedLargeQSIIPair
import GelfondSarnak.LocalLaws.MixedLargeQSTypeIF
import GelfondSarnak.LocalLaws.MixedLargeSIIEv

/-!
# Case Q, Type II: parameters, scales and the statements used in the assembly

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, Type II
(`M, Y > X^b/2`, `X/4 < MY < 2X`, `N = Y^{ζ₂}`, `ζ₂ = b ζ₁`):

* `mixedQII_params`: the inequalities between `b`, `ζ₂`, `ζ₁`, `K` and `L_*`;
* `mixedQII_Nev`, `mixedQII_Yev`, `mixedQII_Xev`: the eventual conditions in `N`, `Y`, `X`;
* `MixedQIITransAll`, `MixedQIIRootAll`, `MixedQIISlAll`: the bodies of
  `mixedQ_typeII_translation`, `mixedQII_root_count` and `mixedQII_slope_pairs` after their
  constants.

Modelled on `mixedQ_typeI_params`, `mixedQ_typeI_Nev` (`MixedLargeQSTypeIE.lean`) and on
`mixedsII_param_facts`, `mixedsII_ev` (`MixedLargeSIIEv.lean`, case Z).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Filter

/-- The parameter inequalities of Type II, case Q: `ζ = ζ₂ = b ζ₁`, `K = mixedK 1 (s+1)`. -/
theorem mixedQII_params {s : ℕ} (hs : 1 ≤ s) :
    0 < mixedQZeta2 s ∧
    mixedQZeta2 s * (mixedK 1 (s + 1) : ℝ) ^ 11 ≤ 1 - mixedQZeta2 s * (mixedK 1 (s + 1) : ℝ) ∧
    mixedQZeta2 s * ((mixedK 1 (s + 1) : ℝ) + s + 6 + (mixedK 1 (s + 1) : ℝ) ^ 11) < 1 / 4 ∧
    2 * mixedQZeta2 s ≤ 1 ∧
    ((s : ℝ) + 1) / mixedQBexp s ≤ mixedQZeta2 s * mixedQLstar s ∧
    3 * mixedQZeta2 s < 1 / 100 ∧
    mixedQZeta2 s * (mixedK 1 (s + 1) : ℝ) ^ 11 = mixedQBexp s / (mixedK 1 (s + 1) : ℝ) ∧
    mixedQBexp s / (mixedK 1 (s + 1) : ℝ) < mixedQBexp s ∧
    mixedQZeta2 s ≤ mixedQZeta1 s := by
  have hb0 := mixedQBexp_pos hs
  have hb8 := mixedQBexp_le s
  have hζ₁0 := mixedQZeta1_pos s
  obtain ⟨-, p2, -, -, -, p6⟩ := mixedQ_typeI_params hs (ε := 1 / 20000) (by norm_num) le_rfl
  have hK := mixedQ_K_ge s
  have hζK := mixedQ_zeta_K11 s
  set K : ℝ := (mixedK 1 (s + 1) : ℝ) with hKd
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hζ2 : mixedQZeta2 s = mixedQBexp s * mixedQZeta1 s := rfl
  have hζ20 : 0 < mixedQZeta2 s := by rw [hζ2]; positivity
  have hζζ₁ : mixedQZeta2 s ≤ mixedQZeta1 s := by rw [hζ2]; nlinarith
  have hK11 : K ≤ K ^ 11 := le_self_pow₀ hK1 (by norm_num)
  have h1K : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK
  have hζ₁K : mixedQZeta1 s * K ≤ 1 / K := by
    rw [← hζK]; exact mul_le_mul_of_nonneg_left hK11 hζ₁0.le
  have hg : mixedQZeta2 s * K ^ 11 = mixedQBexp s / K := by
    rw [hζ2, mul_assoc, hζK]; ring
  refine ⟨hζ20, ?_, ?_, ?_, ?_, ?_, hg, div_lt_self hb0 (by linarith), hζζ₁⟩
  · have h1 : mixedQZeta2 s * K ≤ mixedQBexp s * (1 / K) := by
      rw [hζ2, mul_assoc]; exact mul_le_mul_of_nonneg_left hζ₁K hb0.le
    have h3 : mixedQBexp s * (1 / K) ≤ 1 / 16 := by
      calc mixedQBexp s * (1 / K) ≤ 1 / 8 * (1 / 2) :=
            mul_le_mul hb8 h1K (by positivity) (by norm_num)
        _ = 1 / 16 := by norm_num
    have h2 : mixedQBexp s / K ≤ 1 / 16 := by rw [div_eq_mul_one_div]; exact h3
    rw [hg]; linarith
  · have hE0 : 0 ≤ mixedQZeta1 s * (K + s + 6 + K ^ 11) := by positivity
    rw [hζ2, mul_assoc]
    calc mixedQBexp s * (mixedQZeta1 s * (K + s + 6 + K ^ 11)) ≤
          1 * (mixedQZeta1 s * (K + s + 6 + K ^ 11)) :=
          mul_le_mul_of_nonneg_right (by linarith) hE0
      _ < 1 / 4 := by linarith
  · linarith
  · have hL : ((s : ℝ) + 3) / (mixedQBexp s * mixedQZeta2 s) + 3 ≤ mixedQLstar s := by
      unfold mixedQLstar
      linarith [le_max_right (2 * ((s : ℝ) + 2) / mixedQZeta1 s)
        (((s : ℝ) + 3) / (mixedQBexp s * mixedQZeta2 s))]
    have h1 : mixedQZeta2 s * (((s : ℝ) + 3) / (mixedQBexp s * mixedQZeta2 s)) =
        ((s : ℝ) + 3) / mixedQBexp s := by
      field_simp
    have h2 : ((s : ℝ) + 3) / mixedQBexp s ≤ mixedQZeta2 s * mixedQLstar s := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left (by linarith) hζ20.le
    have h3 : ((s : ℝ) + 1) / mixedQBexp s ≤ ((s : ℝ) + 3) / mixedQBexp s :=
      div_le_div_of_nonneg_right (by linarith) hb0.le
    linarith
  · linarith

/-- The conditions of Type II at the scale `N` alone. -/
theorem mixedQII_Nev {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) (s : ℕ)
    (Bp BA lc Ca N₀ : ℝ) :
    ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∀ N : ℝ, N₁ ≤ N →
      MixedQScaleOK q ε N ∧ (2 : ℝ) < mixedQRadix q ε N ∧ Bp ≤ N ∧ 100 ≤ N ∧
      ((s : ℝ) + 1) ^ 4 * Ca * 48 ^ s ≤ N ∧ BA ≤ N ∧ lc ≤ N ∧ N₀ ≤ N := by
  obtain ⟨Ns, hNs⟩ := mixedQ_scale hq hε 3 (by norm_num)
  refine ⟨max (max (max Ns 100) (max Bp (((s : ℝ) + 1) ^ 4 * Ca * 48 ^ s)))
    (max (max BA lc) (max N₀ 1)), ?_, fun N hN => ?_⟩
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := hN
  obtain ⟨hNgt, hQX, hqN⟩ := hNs N h1
  exact ⟨mixedQ_scaleOK hq hε hNgt (by linarith) hqN, by linarith, h3, h2, h4, h5, h6, h7⟩

/-- The eventual conditions of Type II in `Y`. -/
theorem mixedQII_Yev {s : ℕ} {ζ b : ℝ} (ζE : ℝ) (hζE : ζE < 1 / 4) (h3 : 3 * ζ < 1 / 100)
    (hb0 : 0 < b) (CR' x₀ L₀ : ℝ) :
    ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y →
      4 * Y ^ ζE ≤ Y ^ (1 / 4 : ℝ) ∧
      (CR' * 9 ^ s + 1) * ((2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b)) * Y ^ ((s : ℝ) / b) ≤
        Y ^ (((s : ℝ) + 1) / b) ∧
      96 * Y ^ (3 * ζ) ≤ Y ^ (1 / 100 : ℝ) ∧ x₀ ≤ Y ∧ L₀ ≤ Y := by
  obtain ⟨Y₂, hY₂⟩ := eventually_atTop.mp ((csamp_ev_mul_le 4 hζE).and
    ((csamp_ev_mul_le ((CR' * 9 ^ s + 1) * ((2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b)))
      (div_lt_div_of_pos_right (by linarith) hb0 : (s : ℝ) / b < ((s : ℝ) + 1) / b)).and
    ((csamp_ev_mul_le 96 h3).and ((eventually_ge_atTop x₀).and (eventually_ge_atTop L₀)))))
  exact ⟨max Y₂ 1, le_max_right _ _, fun Y hY => hY₂ Y (le_trans (le_max_left _ _) hY)⟩

/-- The eventual condition of Type II in `X`: `2 (2X)^{b/K} ≤ X^b`. -/
theorem mixedQII_Xev {b bK : ℝ} (h : bK < b) :
    ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X → 2 * (2 * X) ^ bK ≤ X ^ b := by
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    ((csamp_ev_mul_le (2 * 2 ^ bK) h).and (eventually_ge_atTop (0 : ℝ)))
  refine ⟨max X₂ 1, le_max_right _ _, fun X hX => ?_⟩
  obtain ⟨h1, h2⟩ := hX₂ X (le_trans (le_max_left _ _) hX)
  rw [Real.mul_rpow (by norm_num) h2]
  linarith

/-- The body of `mixedQ_typeII_translation` (`r = 1`, budget constant `1`) after its
constants. -/
def MixedQIITransAll (s : ℕ) (C N₀ : ℝ) : Prop :=
  ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ ((mixedK 1 (s + 1) : ℝ) ^ 11) ≤ M → ∀ Bm : ℤ,
    ∃ good : Finset (ℕ × ℕ), good ⊆ Finset.range M ×ˢ Finset.range M ∧
      (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(10 * (mixedK 1 (s + 1) : ℝ))) ∧
      ∀ n ∈ good, MixedQIITrans s C N (csmp2Mult Bm n)

theorem mixedQII_transAll (s : ℕ) (hs : 1 ≤ s) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ MixedQIITransAll s C N₀ :=
  mixedQ_typeII_translation 1 s hs zero_le_one

open Classical in
/-- The body of `mixedQII_root_count` after its constant `N₀`. -/
def MixedQIIRootAll (s : ℕ) (A₀ : ℝ) (q : ℕ) (ε : ℝ) (nL : ℕ) (N₀ : ℝ) : Prop :=
  ∀ N : ℝ, N₀ ≤ N → ∀ υ : ℝ, 0 ≤ υ → υ ≤ csmp3Kappa s / 8 →
    ∀ (Lb : Type) [Fintype Lb], Fintype.card Lb ≤ nL → ∀ w : Lb → Fin 2 → ℝ,
      (∀ b (k : Fin 2 → ℤ), (∀ m, |(k m : ℝ)| ≤ N ^ υ) →
        (mixedQR0 q s ε N : ℝ) ^ s * |cupRow k (w b)| ≤ N ^ (-(6 / 10 : ℝ))) →
    ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ, 1 ≤ Bm →
      (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ ∀ (i : Fin 2) (b : Lb),
        CUpRootTest s (mixedQR0 q s ε N) N υ
          (fun m => A₀ * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s * w b m)
          (fun _ : Fin 1 => A₀ * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s /
            (mixedQTstar q s ε N : ℝ)))).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s / 4))

theorem mixedQII_rootAll (s : ℕ) (hs : 1 ≤ s) (A₀ : ℝ) (hA₀ : 0 < A₀) (q : ℕ) (hq : 2 ≤ q)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (nL : ℕ) :
    ∃ N₀ : ℝ, MixedQIIRootAll s A₀ q ε nL N₀ :=
  mixedQII_root_count s hs A₀ hA₀ q hq ε hε hε1 nL

open Classical in
/-- The body of `mixedQII_slope_pairs` after its constants `C, N₀`. -/
def MixedQIISlAll (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (q : ℕ) (hq : 2 ≤ q)
    (cs : MixedShapeConsts) (ε C N₀ : ℝ) : Prop :=
  ∀ N : ℝ, N₀ ≤ N →
    ∀ M : ℕ, N ^ 2 ≤ (M : ℝ) → ∀ Y U : ℕ, N ^ 2 ≤ (Y : ℝ) → 1 ≤ U →
    ∀ Gd : ℕ → ℕ → Finset ℤ, (∀ m₁ m₂, Gd m₁ m₂ ⊆ Finset.Ico (Y : ℤ) (2 * Y)) →
    ∀ W : ℕ → ℕ → ℤ → ℤ → ℝ, (∀ m₁ m₂ y u, 0 ≤ W m₁ m₂ y u) →
    (∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), ∀ y ∈ Gd m₁ m₂, ∀ β : ℚ,
      (β * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (W m₁ m₂ y u : ℂ) * eR ((u : ℝ) * β)) -
        (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ)) →
    (((Finset.Ico M (2 * M) ×ˢ Finset.Ico M (2 * M)).filter (fun p : ℕ × ℕ =>
      ((mixedQRadix q ε N : ℝ))⁻¹ < mixedQIIFailAvg (mixedQShapeOf P.natDegree hP1 q hq 2
        (Or.inr rfl) cs) P (csmp4Bp P) (mixedQD0 q P.natDegree ε N)
        (![(p.1 : ℤ), (p.2 : ℤ)] : Fin 2 → ℤ) ε N Y U (Gd p.1 p.2) (W p.1 p.2))).card : ℝ) ≤
      C * (M : ℝ) ^ 2 * ((mixedQRadix q ε N : ℝ)) ^ (-9 : ℝ)

theorem mixedQII_slAll {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (cs : MixedShapeConsts) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ C N₀ : ℝ, 0 ≤ C ∧
      MixedQIISlAll P hP1 q hq cs ε C N₀ :=
  mixedQII_slope_pairs hP1 hlead hq cs

end GelfondSarnak.LocalLaws
