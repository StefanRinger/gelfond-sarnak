import GelfondSarnak.PisotNumeration.CFPrTCl3Fin
import GelfondSarnak.PisotNumeration.CFOrbInterval

/-!
# The terminal input `CFPrmTerminalHyp`, assembled

Paper, Theorem `c:finite-state-primes`, proof: the terminal objects at the level `R`
(`w = ⌊R/(A₃+1)⌋`, `R' = (A₃+1)w ≤ R`, `M = M₀N_β^R = N_β^{R−R'}M'`, `M₀ = C_{β,c}D₀`) are those
of `CFPrTSetup.lean` for the marker box of Section `c:terminal`: the cut `L = A₃w + ⌊w/3⌋`, the
product-machine rule, the lower failure set, the tables occurring on prescribed high words with
their class laws, and the failure masses. Clauses 1–3 and the failure part of clause 4 are proved
here; the evaluation of the `Λ`-weighted orbit expectation (the second part of clause 4) is the
hypothesis `CFPrTPrimeHyp`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

/-- `(β^{⌊R/(A+1)⌋})^{−c} ≤ β^c β^{−(c/(A+1))R}`. -/
theorem cfprt_pow_conv {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 ≤ c) (A R : ℕ) :
    (β ^ (R / (A + 1))) ^ (-c) ≤ β ^ c * β ^ (-(c / ((A : ℝ) + 1) * R)) := by
  have hβ0 : 0 < β := by linarith
  set w := R / (A + 1) with hw
  have hlt : R < (A + 1) * (w + 1) := by
    have := Nat.lt_div_mul_add (a := R) (b := A + 1) (by omega)
    rw [hw]; linarith
  have hA : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hlt' : (R : ℝ) / ((A : ℝ) + 1) ≤ w + 1 := by
    rw [div_le_iff₀ hA]
    have : (R : ℝ) < ((A + 1) * (w + 1) : ℕ) := by exact_mod_cast hlt
    push_cast at this; linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le, ← Real.rpow_add hβ0]
  refine Real.rpow_le_rpow_of_exponent_le hβ.le ?_
  have : c * ((R : ℝ) / ((A : ℝ) + 1)) ≤ c * (w + 1) := mul_le_mul_of_nonneg_left hlt' hc
  have e : c / ((A : ℝ) + 1) * R = c * ((R : ℝ) / ((A : ℝ) + 1)) := by ring
  rw [e]
  nlinarith

theorem cfprt_decay_le {β : ℝ} (hβ : 1 < β) {c₀ c₂ : ℝ} (hc₀ : 0 ≤ c₀) (A R : ℕ)
    (hc₂ : c₂ ≤ c₀ / ((A : ℝ) + 1)) :
    (β ^ (R / (A + 1))) ^ (-c₀) ≤ β ^ c₀ * β ^ (-(c₂ * R)) := by
  have hβ0 : 0 < β := by linarith
  refine (cfprt_pow_conv hβ hc₀ A R).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hβ0.le _)
  refine Real.rpow_le_rpow_of_exponent_le hβ.le ?_
  have : c₂ * (R : ℝ) ≤ c₀ / ((A : ℝ) + 1) * R :=
    mul_le_mul_of_nonneg_right hc₂ (Nat.cast_nonneg _)
  linarith

/-- The errors at the size `w = ⌊R/(A+1)⌋` are errors at the level `R`. -/
theorem cfprt_err_le {β : ℝ} (hβ : 1 < β) {K₀ c₀ c₂ η X K : ℝ} (hc₀ : 0 ≤ c₀) (hX : 1 ≤ X)
    (A R : ℕ) (hc₂ : c₂ ≤ c₀ / ((A : ℝ) + 1)) (hK : max K₀ 0 * β ^ c₀ ≤ K) :
    K₀ * (X * Real.log (2 * X) * (β ^ (R / (A + 1))) ^ (-c₀) + X ^ (1 - η)) ≤
      cfprmErr β K c₂ η X R := by
  have hβ0 : 0 < β := by linarith
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hXl : 0 ≤ X * Real.log (2 * X) := mul_nonneg hX0.le hlog
  have hd := cfprt_decay_le hβ hc₀ A R hc₂
  have hpX : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hX0.le _
  have hpw : 0 ≤ (β ^ (R / (A + 1))) ^ (-c₀) := Real.rpow_nonneg (by positivity) _
  have hpR : 0 ≤ β ^ (-(c₂ * (R : ℝ))) := Real.rpow_nonneg hβ0.le _
  have hbr0 : 0 ≤ X * Real.log (2 * X) * (β ^ (R / (A + 1))) ^ (-c₀) + X ^ (1 - η) :=
    add_nonneg (mul_nonneg hXl hpw) hpX
  have hb1 : 1 ≤ β ^ c₀ := Real.one_le_rpow hβ.le hc₀
  have hK'0 : 0 ≤ max K₀ 0 := le_max_right _ _
  unfold cfprmErr
  calc K₀ * (X * Real.log (2 * X) * (β ^ (R / (A + 1))) ^ (-c₀) + X ^ (1 - η))
      ≤ max K₀ 0 * (X * Real.log (2 * X) * (β ^ (R / (A + 1))) ^ (-c₀) + X ^ (1 - η)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hbr0
    _ ≤ max K₀ 0 * (β ^ c₀ * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η))) := by
        apply mul_le_mul_of_nonneg_left _ hK'0
        have h1 : X * Real.log (2 * X) * (β ^ (R / (A + 1))) ^ (-c₀) ≤
            X * Real.log (2 * X) * (β ^ c₀ * β ^ (-(c₂ * (R : ℝ)))) :=
          mul_le_mul_of_nonneg_left hd hXl
        have h2 : X ^ (1 - η) ≤ β ^ c₀ * X ^ (1 - η) := le_mul_of_one_le_left hpX hb1
        nlinarith
    _ = (max K₀ 0 * β ^ c₀) * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η)) := by
        ring
    _ ≤ K * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η)) :=
        mul_le_mul_of_nonneg_right hK (add_nonneg (mul_nonneg hXl hpR) hpX)

/-- `β^w ≤ X^{ε'}` for `w ≤ R ≤ ε log_β X`, `ε ≤ ε'`. -/
theorem cfprt_pow_le_rpow {β : ℝ} (hβ : 1 < β) {X ε ε' : ℝ} (hX : 1 ≤ X) {w R : ℕ}
    (hwR : w ≤ R) (hR : (R : ℝ) ≤ ε * Real.logb β X) (hε : ε ≤ ε') : β ^ w ≤ X ^ ε' := by
  have hβ0 : 0 < β := by linarith
  have hX0 : 0 < X := by linarith
  calc β ^ w ≤ β ^ R := pow_le_pow_right₀ hβ.le hwR
    _ = β ^ (R : ℝ) := (Real.rpow_natCast β R).symm
    _ ≤ β ^ (ε * Real.logb β X) := Real.rpow_le_rpow_of_exponent_le hβ.le hR
    _ = X ^ ε := by
        rw [mul_comm, Real.rpow_mul hβ0.le, Real.rpow_logb hβ0 hβ.ne' hX0]
    _ ≤ X ^ ε' := Real.rpow_le_rpow_of_exponent_le hX hε

/-- The `Λ`-weighted failure along `P(n) + b` on `[m₁, m₂] ⊆ [1, X]` is at most
`log(2X)` times the failure count on `[1, 2X]`. -/
theorem cfprt_fail_sum {E : Set ℕ} {P : Polynomial ℚ} (b : ℕ) (fail : ℕ → Prop)
    [DecidablePred fail]
    (hE : ∀ n : ℕ, 1 ≤ n → cfprmIndR E (intEval P n + b).toNat = if fail n then 1 else 0)
    {X : ℝ} (hX : 1 ≤ X) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : (m₂ : ℝ) ≤ X) :
    ∑ n ∈ Icc m₁ m₂, ArithmeticFunction.vonMangoldt n * cfprmIndR E (intEval P n + b).toNat ≤
      Real.log (2 * X) * ((((Icc 1 ⌊2 * X⌋₊).filter fail).card : ℕ) : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ Icc m₁ m₂, ArithmeticFunction.vonMangoldt n *
      cfprmIndR E (intEval P n + b).toNat ≤ Real.log (2 * X) * (if fail n then 1 else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := hm₁.trans (mem_Icc.1 hn).1
    have hnX : (n : ℝ) ≤ 2 * X := by
      have : (n : ℝ) ≤ m₂ := by exact_mod_cast (mem_Icc.1 hn).2
      linarith
    rw [hE n hn1]
    split_ifs
    · rw [mul_one, mul_one]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn1) hnX)
    · simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_boole]
  refine mul_le_mul_of_nonneg_left ?_ hlog
  have hsub : Icc m₁ m₂ ⊆ Icc 1 ⌊2 * X⌋₊ := Finset.Icc_subset_Icc hm₁
    (Nat.le_floor (by push_cast; linarith))
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)

end GelfondSarnak.PisotNumeration

/-!
# Clause 2 of `CFPrmTerminalHyp` at the size `w`

Paper, Theorem `c:finite-state-primes`, proof of `c:terminal-calibration`: for a table `ι`
occurring on prescribed high words and a class `r mod M` (`M = qM'`), the class-`r` means of the
orbit expectation and of the failure indicator on the prescribed intervals are within `2δ(r) + ε`
of `∫𝒯_ι dν_{r,M}`, resp. at most `2δ(r) + ε`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper: c:finite-state-primes (proof of `c:terminal-calibration`), clause 2 at the size
`w`. -/
theorem cfprt_cl2_level (hW : WeakFiniteness) (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m)
    (c : Fld β) (St : CTermSetup β M) (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c)
    (ht₀ : St.t₀ ∈ ZInv β) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N) (hw1 : 1 ≤ w)
    (hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4)
    (hwh : (St.h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀)
    (hmark : ∀ v : ℕ, ∀ l : ℕ, l + St.B.J₀ ≤ cTermR β St.s w →
      cTermMarkerTest St.B St.D0 (cTermR β St.s w) l
          (cTermPt β St.c St.D0 (cTermR β St.s w) v) →
        Yh β ((v : ℝ) / St.c) l = β ^ St.B.J₀ * (St.t₀ - ∑ k, (boxVec St.D0 St.B.P
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) k :
            ℝ) * β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / St.c) l = chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / St.c) l ∧ rh β ((v : ℝ) / St.c) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / St.c) i = dg β (chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)))
            (l - 1 - i))
    (o : S → ℂ) {Φ : (Fin St.h₀ → ℂ) → ℂ} (hΦ : ∀ u, ‖Φ u‖ ≤ 1) (D₁ : ℕ)
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M' q Mod : ℕ}
    (hM' : 0 < M') (hq : 0 < q) (hMod : Mod = q * M')
    (hrep : ∀ k, physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))) k =
      ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    (ι : {ι // cfprtPHW c St o Φ D₁ w ι}) (r : ZMod Mod) {K : ℝ} (hK : 2 ≤ K) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (N₀ : ℕ) (ε : ℝ), 0 < ε → ∃ N₁ N₂ : ℕ, N₀ ≤ N₁ ∧
      (N₁ : ℝ) + θ * N₂ ≤ N₂ ∧
      ‖cfprmAvg (fun v => cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁
          (cTermL β St.s w) (v : ℝ)) Mod r N₁ N₂ -
        cfprtI St o Φ w U (physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))))
          ι.1 r‖ ≤
        K * cfprtDelta St w U
          (physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w))))) r + ε ∧
      ‖cfprmAvg (cfprmInd (cfprtE St w)) Mod r N₁ N₂‖ ≤
        K * cfprtDelta St w U
          (physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w))))) r + ε := by
  have hβ1 : 1 < β := hP.2.1
  set x₁ := physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))) with hx₁
  have hMod1 : 1 ≤ Mod := by rw [hMod]; exact Nat.mul_pos hq hM'
  set g := St.table (cylTable M o Φ) ι.1.1 ι.1.2 w with hgdef
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := fun y =>
    cfOrb_table_norm_le St _ (cfOrb_cylTable_norm_le o hΦ) _ _ _ y
  have hgper : ∀ (y : Fin (dimP β) → ℝ) (zz : Fin (dimP β) → ℤ),
      g (y + fun k => (zz k : ℝ)) = g y := fun y zz =>
    St.cfOrb_table_add_int hW hP ht₀ _ _ _ _ y zz
  have hgpw : CFPrTAffPW g := cfprt_affPW_table St hβ1 hc _ ι.1.1 ι.1.2 w hw1
  have h1 := cfprt_class_tendsto hP hβZ hg1 hgper hgpw x₁ a U hM' hq hMod hrep r
  set fl : (Fin (dimP β) → ℝ) → ℂ := fun y => ((cfprtFail St w y : ℝ) : ℂ) with hfl
  have hf1 : ∀ y, ‖fl y‖ ≤ 1 := fun y => by
    simp only [hfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cfprt_fail_nonneg St w y)]
    exact cfprt_fail_le_one St w y
  have hfper : ∀ (y : Fin (dimP β) → ℝ) (zz : Fin (dimP β) → ℤ),
      fl (y + fun k => (zz k : ℝ)) = fl y := fun y zz => by
    simp only [hfl, cfprt_fail_add_int St hW hP ht₀]
  have hfpw : CFPrTAffPW fl := cfprt_affPW_fail St hβ1 hc w hw1
  have h2 := cfprt_class_tendsto hP hβZ hf1 hfper hfpw x₁ a U hM' hq hMod hrep r
  have hGeq : (fun v : ℕ => g (cfprtPt St w v)) = fun v : ℕ => g (fun k => (v : ℝ) * x₁ k) :=
    funext fun v => by rw [cfprt_pt_eq]
  have hIeq : cfprmInd (cfprtE St w) = fun v : ℕ => fl (fun k => (v : ℝ) * x₁ k) :=
    funext fun v => by
      rw [cfprt_ind_eq hW hP St hM0 hc hv₀ hcmin hN hwN hwh hmark v, cfprt_pt_eq]
  have hδ : ((cfprtDelta St w U x₁ r : ℝ) : ℂ) =
      cfprtLaw U fl (fun k => ((r.val : ℕ) : ℝ) * x₁ k) := by
    unfold cfprtDelta
    rw [hfl, cfprt_law_ofReal, Complex.ofReal_re]
  have hδ0 : 0 ≤ cfprtDelta St w U x₁ r := cfprt_law_re_nonneg U (cfprt_fail_nonneg St w) _
  obtain ⟨θ, hθ, hcl⟩ := cfprt_cl2
    (Fb := fun v => cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁ (cTermL β St.s w)
      (v : ℝ))
    (G := fun v => g (cfprtPt St w v)) (E := cfprtE St w)
    (fun v => cfOrb_norm_cfcmpOrb_le c M o St.Fr hΦ D₁ _ _) (fun v => hg1 _) hMod1 r
    (I₀ := cfprtI St o Φ w U x₁ ι.1 r) hδ0 (by rw [hGeq]; exact h1)
    (by rw [hIeq, hδ]; exact h2) ι.2
  refine ⟨θ, hθ, fun N₀ ε hε => ?_⟩
  obtain ⟨N₁, N₂, hN₁, hN₂, hc1, hc2⟩ := hcl N₀ ε hε
  have hKδ : 2 * cfprtDelta St w U x₁ r + ε ≤ K * cfprtDelta St w U x₁ r + ε := by
    have := mul_le_mul_of_nonneg_right hK hδ0
    linarith
  exact ⟨N₁, N₂, hN₁, hN₂, hc1.trans hKδ, hc2.trans hKδ⟩

open Classical in
/-- Paper: c:finite-state-primes (proof), the `Λ`-weighted failure along `P(n) + b` on
`[m₁, m₂] ⊆ [1, X]`, from the failure count of Lemma `c:marker-failure` (1). -/
theorem cfprt_cl4_fail {P : Polynomial ℚ} (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (St : CTermSetup β M) (hs : P.natDegree = St.s) (w b : ℕ) {X : ℝ} (hX : 1 ≤ X)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : (m₂ : ℝ) ≤ X) {Cmf c₀ η : ℝ}
    (hcnt : ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
          ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 P.natDegree w
            ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) ≤ Cmf * X * (β ^ w) ^ (-c₀))
    (hβ : 0 < β) :
    ∑ n ∈ Icc m₁ m₂, ArithmeticFunction.vonMangoldt n *
        cfprmIndR (cfprtE St w) (intEval P n + b).toNat ≤
      max Cmf 0 * (X * Real.log (2 * X) * (β ^ w) ^ (-c₀) + X ^ (1 - η)) := by
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hE : ∀ n : ℕ, 1 ≤ n → cfprmIndR (cfprtE St w) (intEval P n + b).toNat =
      if ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 P.natDegree w
        ((intEval P n + b : ℤ) : ℝ) then 1 else 0 := by
    intro n hn
    have hcast := cfOrb_cast_eval hnn hn b
    rw [Int.toNat_add_nat (cfOrb_intEval_nonneg hnn hn), hcast, hs]
    unfold cfprmIndR cfprtE
    simp only [Set.mem_setOf_eq]
  have hfs := cfprt_fail_sum b _ hE hX hm₁ hm₂
  have hpw : 0 ≤ (β ^ w) ^ (-c₀) := Real.rpow_nonneg (pow_nonneg hβ.le _) _
  have hcnt' : ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
          ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 P.natDegree w
            ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) ≤ max Cmf 0 * X * (β ^ w) ^ (-c₀) := by
    refine (le_of_eq (by congr 2)).trans (hcnt.trans ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hX0.le hpw)
  have hpX : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hX0.le _
  have hm0 : 0 ≤ max Cmf 0 := le_max_right _ _
  calc _ ≤ Real.log (2 * X) * ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
          ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 P.natDegree w
            ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) := hfs
    _ ≤ Real.log (2 * X) * (max Cmf 0 * X * (β ^ w) ^ (-c₀)) :=
        mul_le_mul_of_nonneg_left hcnt' hlog
    _ = max Cmf 0 * (X * Real.log (2 * X) * (β ^ w) ^ (-c₀)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpX) hm0

end GelfondSarnak.PisotNumeration
