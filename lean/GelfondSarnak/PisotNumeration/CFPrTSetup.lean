import GelfondSarnak.PisotNumeration.CFPrTCl3
import GelfondSarnak.PisotNumeration.CFPrTFail
import GelfondSarnak.PisotNumeration.CTermMarkerFailure
import GelfondSarnak.PisotNumeration.CTermRayTori
import GelfondSarnak.PisotNumeration.CTermTerminal
import GelfondSarnak.PisotNumeration.CFPrmTermStatement

/-!
# The table and failure laws on prescribed high words (clause 2)

Paper, Theorem `c:finite-state-primes`, proof of `c:terminal-calibration`: on integer
intervals `[N₁, N₂)` at comparable scales on which the orbit expectation `F̄` agrees with the
table `𝒯_ι(x_v)` off the lower failure set `E` (prescribed high words), the class-`r` means of
`F̄` are within `2δ(r) + ε` of the class law `∫𝒯_ι dν_{r,M}` and those of the failure
indicator are at most `δ(r) + ε`, `δ(r) = ν_{r,M}(fail)`; both class means converge by
`cfprt_class_tendsto`, and "subtraction of prefixes at comparable scales" (`cfprm_avg_mean`)
passes to the intervals.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata Finset

/-- Paper: c:finite-state-primes (proof of `c:terminal-calibration`), the interval laws. -/
theorem cfprt_cl2 {Fb G : ℕ → ℂ} {E : Set ℕ} (hFb : ∀ v, ‖Fb v‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    {M : ℕ} (hM : 1 ≤ M) (r : ZMod M) {I₀ : ℂ} {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀)
    (h1 : Tendsto (progressionMean G M r) atTop (𝓝 I₀))
    (h2 : Tendsto (progressionMean (cfprmInd E) M r) atTop (𝓝 (δ₀ : ℂ)))
    (hphw : ∃ θ : ℝ, 0 < θ ∧ ∀ N₀ : ℕ, ∃ N₁ N₂ : ℕ, N₀ ≤ N₁ ∧ (N₁ : ℝ) + θ * N₂ ≤ N₂ ∧
      ∀ v ∈ Finset.Ico N₁ N₂, v ∉ E → Fb v = G v) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (N₀ : ℕ) (ε : ℝ), 0 < ε → ∃ N₁ N₂ : ℕ, N₀ ≤ N₁ ∧
      (N₁ : ℝ) + θ * N₂ ≤ N₂ ∧ ‖cfprmAvg Fb M r N₁ N₂ - I₀‖ ≤ 2 * δ₀ + ε ∧
        ‖cfprmAvg (cfprmInd E) M r N₁ N₂‖ ≤ 2 * δ₀ + ε := by
  classical
  obtain ⟨θ, hθ, hint⟩ := hphw
  refine ⟨θ, hθ, fun N₀ ε hε => ?_⟩
  obtain ⟨Na, hNa⟩ := cfprm_avg_mean hM h1 hθ (ε / 3) (by positivity)
  obtain ⟨Nb, hNb⟩ := cfprm_avg_mean hM h2 hθ (ε / 3) (by positivity)
  obtain ⟨N₁, N₂, hN₁, hN₂, hagree⟩ := hint (max N₀ (max Na Nb))
  have hNa' : Na ≤ N₁ := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN₁
  have hNb' : Nb ≤ N₁ := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hN₁
  refine ⟨N₁, N₂, le_trans (le_max_left _ _) hN₁, hN₂, ?_, ?_⟩
  · have hind : ‖cfprmAvg (cfprmInd E) M r N₁ N₂‖ ≤ δ₀ + ε / 3 := by
      have := hNb N₁ N₂ hNb' hN₂
      calc ‖cfprmAvg (cfprmInd E) M r N₁ N₂‖ ≤
            ‖cfprmAvg (cfprmInd E) M r N₁ N₂ - (δ₀ : ℂ)‖ + ‖(δ₀ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ ε / 3 + δ₀ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ0]; linarith
        _ = δ₀ + ε / 3 := by ring
    set g' : ℕ → ℂ := fun v => if v ∈ Finset.Ico N₁ N₂ then Fb v - G v else 0 with hg'
    have hg'b : ∀ v, ‖g' v‖ ≤ 2 * cfprmIndR E v := by
      intro v
      simp only [hg']
      split_ifs with hv
      · by_cases hvE : v ∈ E
        · have : cfprmIndR E v = 1 := by unfold cfprmIndR; rw [if_pos hvE]
          rw [this]
          exact (norm_sub_le _ _).trans (by linarith [hFb v, hG v])
        · rw [hagree v hv hvE, sub_self, norm_zero]
          exact mul_nonneg (by norm_num) (cfprm_indR_nonneg E v)
      · rw [norm_zero]; exact mul_nonneg (by norm_num) (cfprm_indR_nonneg E v)
    have hg'avg : cfprmAvg g' M r N₁ N₂ = cfprmAvg Fb M r N₁ N₂ - cfprmAvg G M r N₁ N₂ := by
      rw [cfprm_avg_sub]
      unfold cfprmAvg
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [hg', if_pos (Finset.mem_filter.1 hv).1]
    have hoff := cfprm_avg_off hg'b M r N₁ N₂
    rw [hg'avg] at hoff
    have hGa := hNa N₁ N₂ hNa' hN₂
    calc ‖cfprmAvg Fb M r N₁ N₂ - I₀‖ ≤
          ‖cfprmAvg Fb M r N₁ N₂ - cfprmAvg G M r N₁ N₂‖ + ‖cfprmAvg G M r N₁ N₂ - I₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (δ₀ + ε / 3) + ε / 3 := add_le_add (hoff.trans (by linarith)) hGa
      _ = 2 * δ₀ + ε := by ring
  · have := hNb N₁ N₂ hNb' hN₂
    calc ‖cfprmAvg (cfprmInd E) M r N₁ N₂‖ ≤
          ‖cfprmAvg (cfprmInd E) M r N₁ N₂ - (δ₀ : ℂ)‖ + ‖(δ₀ : ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / 3 + δ₀ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ0]; linarith
      _ ≤ 2 * δ₀ + ε := by linarith

end GelfondSarnak.PisotNumeration

/-!
# The terminal objects of `CFPrmTerminalHyp` and its prime estimate

Paper, Theorem `c:finite-state-primes`, proof. The objects at the size `w` (level
`R' = (A₃+1)w` of Section `c:terminal`) for a terminal setup `St` (frame, marker box of
`c:terminal`, the cylinder width):

* `cfprtE St w`: the lower failure set (failure of the three low requirements);
* `cfprtPt St w v = x_v`, the torus point of the input `v`;
* `cfprtPHW … ι`: the table `ι = (U, t)` occurs on prescribed high words: there are integer
  intervals at arbitrarily large comparable scales on which, off `E`, the orbit expectation
  `F̄_L^{orb}(v)` is the table `𝒯_{U,t,w}(x_v)` (proof of `c:terminal-calibration`);
* `cfprtI … ι r = ∫ 𝒯_ι dν_{r,M}` (class law at `x_r + Ut`), `cfprtDelta … r = ν_{r,M}(fail)`.

`CFPrTBoxSpec` is the conclusion of `CTermTerminal` for a box. `CFPrTPrimeHyp` is the main part of
clause 4 of `CFPrmTerminalHyp`: the evaluation of the `Λ`-weighted orbit expectation by the class
modes of the tables on prescribed high words. It is reduced to `CFPrTReachPHW` and `CFPrTModeEval`
in `PisotNumeration/CFPrTFinal.lean`; these are proved there and in `PisotNumeration/CFPrUFinal.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- The lower failure set at the size `w`. -/
def cfprtE (St : CTermSetup β M) (w : ℕ) : Set ℕ :=
  {v | ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w (v : ℝ)}

/-- The torus point `x_v` at the level `R' = (A₃+1)w`. -/
def cfprtPt (St : CTermSetup β M) (w v : ℕ) : Fin (dimP β) → ℝ :=
  cTermPt β St.c St.D0 (cTermR β St.s w) (v : ℝ)

/-- Paper: c:finite-state-primes (proof of `c:terminal-calibration`): the table `ι = (U, t)`
occurs on prescribed high words. -/
def cfprtPHW (c : Fld β) (St : CTermSetup β M) (o : S → ℂ) (Φ : (Fin St.h₀ → ℂ) → ℂ)
    (D₁ w : ℕ) (ι : Finset (S → S) × ℕ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ N₀ : ℕ, ∃ N₁ N₂ : ℕ, N₀ ≤ N₁ ∧ (N₁ : ℝ) + θ * N₂ ≤ N₂ ∧
    ∀ v ∈ Finset.Ico N₁ N₂, v ∉ cfprtE St w →
      cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁ (cTermL β St.s w) (v : ℝ) =
        St.table (cylTable M o Φ) ι.1 ι.2 w (cfprtPt St w v)

/-- The class law of the table `ι` at the class `r`: `∫ 𝒯_ι dν_{r,M}`. -/
def cfprtI (St : CTermSetup β M) (o : S → ℂ) (Φ : (Fin St.h₀ → ℂ) → ℂ) (w : ℕ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (x₁ : Fin (dimP β) → ℝ) {Mod : ℕ}
    (ι : Finset (S → S) × ℕ) (r : ZMod Mod) : ℂ :=
  cfprtLaw U (St.table (cylTable M o Φ) ι.1 ι.2 w) (fun k => (r.val : ℝ) * x₁ k)

/-- The failure mass `δ(r) = ν_{r,M}(fail)`. -/
def cfprtDelta (St : CTermSetup β M) (w : ℕ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (x₁ : Fin (dimP β) → ℝ) {Mod : ℕ} (r : ZMod Mod) : ℝ :=
  (cfprtLaw U (fun y => ((cfprtFail St w y : ℝ) : ℂ)) (fun k => (r.val : ℝ) * x₁ k)).re

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-- The conclusion of `CTermTerminal` (Paper, Section `c:terminal`) for the marker data
`(B, t₀, v₀, c_min)`. -/
def CFPrTBoxSpec (β : ℝ) [Fact (IsIntegral ℤ β)] (c : ℝ) (B : CTermBox β) (t₀ v₀ cmin : ℝ) :
    Prop :=
  0 < B.ε ∧ 0 < v₀ ∧ t₀ ∈ ZInv β ∧
    B.P = physPoint β (-(t₀ + v₀ / β ^ B.J₀)) ∧ (∀ a ∈ caps β, cmin ≤ a) ∧ 2 * v₀ < cmin ∧
    ∀ h₀ : ℕ, ∃ w₀ : ℕ, ∀ s w : ℕ, w₀ ≤ w → ∀ D : ℕ, 0 < D → ∀ v : ℕ,
      (∀ l : ℕ, l + B.J₀ ≤ cTermR β s w →
        cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v) →
          Yh β ((v : ℝ) / c) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec D B.P
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v)) k : ℝ) *
              β ^ (k : ℕ)) ∧
          rh β ((v : ℝ) / c) l = chartRem β D B.P B.J₀ t₀
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v)) ∧
          v₀ / 2 < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < 2 * v₀ ∧
          ∀ i < l, digitAt β ((v : ℝ) / c) i = dg β (chartRem β D B.P B.J₀ t₀
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v))) (l - 1 - i)) ∧
      (∀ l ∈ cTermLowerBand β s w,
        cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v) →
          ∀ j < h₀, rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l) < cmin ∧
            (∀ i, l ≤ i → digitAt β (((v + j : ℕ) : ℝ) / c) i = digitAt β ((v : ℝ) / c) i) ∧
            rh β (((v + j : ℕ) : ℝ) / c) l = rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l)) ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
          (Φ : (Fin h₀ → ℂ) → ℂ) (word : ℕ → ℂ),
        (∀ u K : ℕ, (u : ℝ) / c < β ^ (K + 1) →
          word u = o (M.run (toLetters β (greedyDigitsAt β ((u : ℝ) / c) K)) M.initial)) →
        ∀ W₁ : ℕ, cTermL β s w ≤ W₁ → topPlace β ((v : ℝ) / c) ≤ W₁ →
          (∃ l ∈ cTermLowerBand β s w,
            cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v)) →
          Φ (fun j => word (v + j)) =
            cTermFinal M (cylTable M o Φ) c (cTermL β s w) W₁ v)

/-- The remaining part of clause 4 of `CFPrmTerminalHyp` (Paper, Theorem
`c:finite-state-primes`, proof; Lemmas `c:marker-failure` (3), `c:ray-tori`, `c:table-modes`,
`a:grh-progression`): for the product-machine rule of a high-first machine ignoring high zeros,
the marker box of Section `c:terminal` and the representation `x_1 = (a + Uα)/M'` at the level
`R' = (A₃+1)w`, `M' = C_{β,c}D₀N_β^{R'}`, uniformly for `β^w ≤ X^{ε₁}`, all `M = M'N_β^j`,
`T = s!M`, intervals `[m₁, m₂] ⊆ [1, X]` and shifts `b`: the `Λ`-weighted orbit expectation
along `P(n) + b` is `∑_k λ_k φ(T)⁻¹ ∑_{(u,T)=1} ∫𝒯_{ι_k} dν_{P(u)+b, M}` for tables `ι_k`
occurring on prescribed high words, with `λ_k ≥ 0` and `|∑λ_k − |I||` and the difference at most
`K(X log(2X) H^{−c₂} + X^{1−η})`, `H = β^w`. -/
def CFPrTPrimeHyp : Prop :=
  WeakFiniteness → LambertDigits.PrimeInputs.Transcendence.GRHDirichlet →
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ),
    M.step 0 M.initial = M.initial →
  ∀ (St : CTermSetup β M) (v₀ cmin : ℝ), St.c = (c : ℝ) →
    CFPrTBoxSpec β (c : ℝ) St.B St.t₀ v₀ cmin →
  ∀ (Φ : (Fin St.h₀ → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → P.natDegree = St.s → 1 ≤ St.s →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ D₁ Cβc : ℕ, 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) → 0 < Cβc →
  ∃ (ε₁ η K c₂ : ℝ) (w₀ : ℕ), 0 < ε₁ ∧ 0 < η ∧ 0 < c₂ ∧ ∀ w : ℕ, w₀ ≤ w →
  ∀ (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
    (∀ k, physPoint β (-((1 / (c : ℝ)) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))) k =
      ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) /
        (Cβc * St.D0 * cTermNβ β ^ (cTermR β St.s w) : ℕ)) →
  ∀ j Mod : ℕ, Mod = Cβc * St.D0 * cTermNβ β ^ (cTermR β St.s w + j) → ∀ X : ℝ, 2 ≤ X → β ^ w ≤ X ^ ε₁ → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
    ∃ (m : ℕ) (lam : Fin m → ℝ) (ιs : Fin m → Finset (S → S) × ℕ),
      (∀ k, cfprtPHW c St o Φ D₁ w (ιs k)) ∧ (∀ k, 0 ≤ lam k) ∧
      |∑ k, lam k - ((Finset.Icc m₁ m₂).card : ℝ)| ≤
        K * (X * Real.log (2 * X) * (β ^ w) ^ (-c₂) + X ^ (1 - η)) ∧
      ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁ (cTermL β St.s w)
            (((intEval P n + b : ℤ) : ℝ)) -
        ∑ k, (lam k : ℂ) *
          (((Nat.totient (St.s.factorial * Mod) : ℕ) : ℂ)⁻¹ *
          ∑ u ∈ (Finset.range (St.s.factorial * Mod)).filter
              (fun u => Nat.Coprime u (St.s.factorial * Mod)),
            cfprtI St o Φ w U (physPoint β (-((1 / (c : ℝ)) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))))
              (ιs k) ((intEval P u + b : ℤ) : ZMod Mod))‖ ≤
        K * (X * Real.log (2 * X) * (β ^ w) ^ (-c₂) + X ^ (1 - η))

end GelfondSarnak.PisotNumeration
