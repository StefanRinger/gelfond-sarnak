import GelfondSarnak.PisotNumeration.CFPrTSetup
import GelfondSarnak.PisotNumeration.CFOrbSplit

/-!
# Auxiliary facts for the assembly of `CFPrmTerminalHyp`

* `cfprt_sum_periodic`: sums of a `T`-periodic function over `qT` consecutive integers;
* `cfprt_exists_coeff_ne`: the coefficients `a_l` of `s!(P(n) − P(0))` do not all vanish;
* `cfprt_indR_eq`: for large `w` the lower failure indicator of `v` is `fail(x_v)`;
* `cfprt_pt_eq`: `x_v = v x_1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

theorem cfprt_sum_periodic {f : ℕ → ℝ} {T : ℕ} (hf : ∀ u, f (u + T) = f u) (q : ℕ) :
    ∑ u ∈ range (q * T), f u = q * ∑ u ∈ range T, f u := by
  have hper : ∀ k u, f (k * T + u) = f u := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [show (k + 1) * T + u = (k * T + u) + T by ring, hf, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * T = q * T + T by ring, Finset.sum_range_add, ih]
    simp only [hper]
    push_cast
    ring

theorem cfprt_exists_coeff_ne {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree) {s : ℕ}
    (A : Fin s → ℤ)
    (hA : ∀ n : ℕ, ((s.factorial : ℕ) : ℚ) * (P.eval (n : ℚ) - P.eval 0) =
      ∑ l : Fin s, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) : ∃ l₀ : Fin s, A l₀ ≠ 0 := by
  by_contra h
  push Not at h
  have hc : ∀ n : ℕ, (P - Polynomial.C (P.eval 0)).IsRoot (n : ℚ) := by
    intro n
    have h1 := hA n
    simp only [h, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h1
    have h2 : P.eval (n : ℚ) - P.eval 0 = 0 := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact absurd h3 (by exact_mod_cast (Nat.factorial_pos s).ne')
      · exact h3
    simp [Polynomial.IsRoot, h2]
  have hinf : Set.Infinite {x : ℚ | (P - Polynomial.C (P.eval 0)).IsRoot x} :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective hc
  have h0 := Polynomial.eq_zero_of_infinite_isRoot _ hinf
  have : P = Polynomial.C (P.eval 0) := sub_eq_zero.1 h0
  have hd := congrArg Polynomial.natDegree this
  rw [Polynomial.natDegree_C] at hd
  omega

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

theorem cfprt_pt_eq (St : CTermSetup β M) (w v : ℕ) :
    cfprtPt St w v = fun k => (v : ℝ) *
      physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))) k := by
  funext k
  exact cterm_pt_eq_mul St.c St.D0 (cTermR β St.s w) (v : ℝ) k

/-- For large `w`, the lower failure indicator of `v` is `fail(x_v)`. -/
theorem cfprt_indR_eq (hW : WeakFiniteness) (hP : IsPisot β) (St : CTermSetup β M)
    (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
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
    (v : ℕ) : cfprmIndR (cfprtE St w) v = cfprtFail St w (cfprtPt St w v) := by
  classical
  unfold cfprmIndR cfprtFail cfprtPt
  by_cases hs : cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w (v : ℝ)
  · have hnE : v ∉ cfprtE St w := fun h => h hs
    rw [if_neg hnE, if_pos (cfprt_table_of_succ hW hP St hM0 hc hv₀ hcmin hN hwN hwh v
      (hmark v) hs)]
  · have hE : v ∈ cfprtE St w := hs
    rw [if_pos hE, if_neg]
    intro h1
    exact hs (cfprt_succ_of_table St v (fun l hl hm => (hmark v l hl hm).2.2.2.2) h1)

theorem cfprt_ind_eq (hW : WeakFiniteness) (hP : IsPisot β) (St : CTermSetup β M)
    (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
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
    (v : ℕ) : cfprmInd (cfprtE St w) v = ((cfprtFail St w (cfprtPt St w v) : ℝ) : ℂ) := by
  rw [cfprm_ind_eq, cfprt_indR_eq hW hP St hM0 hc hv₀ hcmin hN hwN hwh hmark v]

end GelfondSarnak.PisotNumeration

/-!
# Clause 3 of `CFPrmTerminalHyp` at the size `w`

Paper, Theorem `c:finite-state-primes`, proof of `c:averaged-calibration`: for the failure
masses `δ(r) = ν_{r,M}(fail)` at `M = qM'`, `T = s!M`,
`T⁻¹ ∑_{u<T} δ(P(u) + b) ≤ C H^{−c₀}`, `H = β^w`, from `cfprt_cl3_core` (the class modes),
the periodicity of `u ↦ ν_{P(u)+b}` modulo `s!M'` and the count of Lemma `c:marker-failure` (1).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- The class law at a residue is the class law at any integer representative. -/
theorem cfprt_law_val (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (a : Fin (dimP β) → ℤ)
    {M' : ℕ} (hM' : 0 < M') {x₁ : Fin (dimP β) → ℝ}
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    {g : (Fin (dimP β) → ℝ) → ℂ} (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y)
    (hpw : CFPrTAffPW g) {Mod : ℕ} (hMod0 : 0 < Mod) (hMod : M' ∣ Mod) (m : ℤ) :
    cfprtLaw U g (fun k => (((m : ZMod Mod).val : ℕ) : ℝ) * x₁ k) =
      cfprtLaw U g (fun k => (m : ℝ) * x₁ k) := by
  have : NeZero Mod := ⟨hMod0.ne'⟩
  have hdvd : (Mod : ℤ) ∣ (((m : ZMod Mod).val : ℕ) : ℤ) - m := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    exact (ZMod.natCast_zmod_val _).symm
  have hdvd' : (M' : ℤ) ∣ (((m : ZMod Mod).val : ℕ) : ℤ) - m :=
    (Int.natCast_dvd_natCast.2 hMod).trans hdvd
  have := cfprt_law_congr U a hM' hrep hg1 hper hpw (m₁ := m) (m₂ := (((m : ZMod Mod).val : ℕ) : ℤ))
    hdvd'
  simpa using this

open Classical in
/-- Paper: c:finite-state-primes (proof of `c:averaged-calibration`), clause 3 at the size
`w`: `T⁻¹ ∑_{u<T} δ(P(u) + b) ≤ C H^{−c₀}` for the failure masses `δ = cfprtDelta`, `M = qM'`,
`T = s!M`, from the count `C X H^{−c₀}` of Lemma `c:marker-failure` (1). -/
theorem cfprt_cl3_final (hW : WeakFiniteness) (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m)
    (St : CTermSetup β M) (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c)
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
    (P : Polynomial ℚ) (hint : IntegerValued P) (hs : P.natDegree = St.s) (hdeg : 1 ≤ St.s)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M' : ℕ} (hM' : 0 < M')
    (hrep : ∀ k, physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))) k =
      ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    (hct : ∃ A : Fin P.natDegree → ℤ,
      (∀ n : ℕ, ((P.natDegree.factorial : ℕ) : ℚ) * (P.eval ((n + 0 : ℕ) : ℚ) - P.eval ((0 : ℕ) : ℚ)) =
        ∑ l : Fin P.natDegree, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) ∧
      ∀ (bj : ℤ) (u n : ℕ), n ≡ u [MOD P.natDegree.factorial * M'] →
        ∃ z : Fin (dimP β) → ℤ, ∀ k,
          cTermPt β St.c St.D0 (cTermR β St.s w) ((intEval P (n + 0) + bj : ℤ) : ℝ) k =
            cTermTorusPt a U M' (intEval P (u + 0) + bj) (intEval P 0 + bj) A
              (cTermParam β P.natDegree (P.natDegree.factorial * M') n) k + z k)
    {Cmf c₀ : ℝ}
    (hmf : ∀ X : ℝ, 1 ≤ X → β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) →
      ∀ b : ℕ, ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
          ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 P.natDegree w
            ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) ≤ Cmf * X * (β ^ w) ^ (-c₀))
    {Mod q : ℕ} (hq : 0 < q) (hMod : Mod = q * M') (b : ℕ) :
    ((St.s.factorial * Mod : ℕ) : ℝ)⁻¹ * ∑ u ∈ range (St.s.factorial * Mod),
      cfprtDelta St w U (physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))))
        ((intEval P u + b : ℤ) : ZMod Mod) ≤ Cmf * (β ^ w) ^ (-c₀) := by
  classical
  have hβ1 : 1 < β := hP.2.1
  set x₁ := physPoint β (-((1 / St.c) / ((St.D0 : ℝ) * β ^ (cTermR β St.s w)))) with hx₁
  set F : (Fin (dimP β) → ℝ) → ℝ := cfprtFail St w with hFdef
  set g : (Fin (dimP β) → ℝ) → ℂ := fun y => ((F y : ℝ) : ℂ) with hg
  have hF0 : ∀ y, 0 ≤ F y := cfprt_fail_nonneg St w
  have hF1 : ∀ y, F y ≤ 1 := cfprt_fail_le_one St w
  have hFper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ),
      F (y + fun k => (z k : ℝ)) = F y := fun y z => cfprt_fail_add_int St hW hP ht₀ w y z
  have hgper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ),
      g (y + fun k => (z k : ℝ)) = g y := fun y z => by simp only [hg, hFper]
  have hpw : CFPrTAffPW g := cfprt_affPW_fail St hβ1 hc w hw1
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := fun y => by
    simp only [hg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF0 y)]; exact hF1 y
  have hMod0 : 0 < Mod := by rw [hMod]; exact Nat.mul_pos hq hM'
  set ℓ : ℕ → ℝ := fun u => (cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k)).re
    with hℓ
  -- the masses at the residues are the laws at the integers
  have hδ : ∀ u, cfprtDelta St w U x₁ ((intEval P u + b : ℤ) : ZMod Mod) = ℓ u := by
    intro u
    unfold cfprtDelta
    rw [cfprt_law_val U a hM' hrep hg1 hgper hpw hMod0 ⟨q, by rw [hMod]; ring⟩]
  simp only [hδ]
  -- periodicity modulo `s!M'`
  set T' := St.s.factorial * M' with hT'
  have hT'0 : 0 < T' := Nat.mul_pos (Nat.factorial_pos _) hM'
  have hper' : ∀ u, ℓ (u + T') = ℓ u := by
    intro u
    simp only [hℓ]
    have hd := cterm_intEval_modEq P hint 0 M' (n := u + T') (u := u) (by
      rw [hs]; exact Nat.add_mod_right u T')
    simp only [Nat.add_zero] at hd
    rw [cfprt_law_congr U a hM' hrep hg1 hgper hpw (m₁ := intEval P u + b)
      (m₂ := intEval P (u + T') + b) (by
        have : intEval P (u + T') + (b : ℤ) - (intEval P u + b) =
            intEval P (u + T') - intEval P u := by ring
        rw [this]; exact hd)]
  have hTq : St.s.factorial * Mod = q * T' := by rw [hMod, hT']; ring
  rw [hTq, cfprt_sum_periodic hper' q]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show ((q * T' : ℕ) : ℝ)⁻¹ * ((q : ℝ) * ∑ u ∈ range T', ℓ u) =
      ((T' : ℕ) : ℝ)⁻¹ * ∑ u ∈ range T', ℓ u by push_cast; field_simp]
  -- the class modes
  obtain ⟨A, hAid, hAct⟩ := hct
  have hAid' : ∀ n : ℕ, ((P.natDegree.factorial : ℕ) : ℚ) * (P.eval (n : ℚ) - P.eval 0) =
      ∑ l : Fin P.natDegree, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) := by
    intro n; have := hAid n; simpa using this
  obtain ⟨l₀, hl₀⟩ := cfprt_exists_coeff_ne (hs ▸ hdeg) A hAid'
  have hrep' : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M' := hrep
  have hcore := cfprt_cl3_core hP hβZ hF0 hF1 hFper hpw x₁ a U hM' hrep' P
    (s := P.natDegree) (hs ▸ hdeg) A l₀ hl₀ (b : ℤ) (fun u n hnu => by
      obtain ⟨z, hz⟩ := hAct (b : ℤ) u n hnu
      refine ⟨z, fun k => ?_⟩
      have h1 := hz k
      simp only [Nat.add_zero] at h1
      rw [← h1, hx₁]
      exact (cterm_pt_eq_mul St.c St.D0 (cTermR β St.s w) _ k).symm)
    (C₀ := Cmf * (β ^ w) ^ (-c₀)) ?_
  · rw [hT', ← hs]; exact hcore
  -- the count of the failures
  refine ⟨max 1 ((β ^ w) ^ ((100 : ℝ) * (cTermA3 β P.natDegree + 1))), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hβw : 0 < β ^ w := by positivity
  have hpos : (0 : ℝ) < 100 * (cTermA3 β P.natDegree + 1) := by positivity
  have hHX : β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) := by
    have h1 : (β ^ w) ^ ((100 : ℝ) * (cTermA3 β P.natDegree + 1)) ≤ X := (le_max_right _ _).trans hX
    calc β ^ w = ((β ^ w) ^ ((100 : ℝ) * (cTermA3 β P.natDegree + 1))) ^
          ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) := by
          rw [← Real.rpow_mul hβw.le, mul_one_div_cancel hpos.ne', Real.rpow_one]
      _ ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hcnt := hmf X hX1 hHX b
  refine le_trans ?_ (hcnt.trans (le_of_eq (by ring)))
  have hsub : ∀ n ∈ Icc 1 ⌊X⌋₊, F (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) =
      if ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 P.natDegree w
        ((intEval P n + b : ℤ) : ℝ) then 1 else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
    have hcast := cfOrb_cast_eval hnn hn1 b
    have := cfprt_indR_eq hW hP St hM0 hc hv₀ hcmin hN hwN hwh hmark ((intEval P n).toNat + b)
    rw [cfprt_pt_eq] at this
    simp only [hFdef]
    rw [hcast, ← this, hs]
    unfold cfprmIndR cfprtE
    simp only [Set.mem_setOf_eq]
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))))

end GelfondSarnak.PisotNumeration
