import GelfondSarnak.PisotNumeration.CRankHyper
import GelfondSarnak.PisotNumeration.CRankCore
import GelfondSarnak.PisotNumeration.CTermMarkerFailure
import GelfondSarnak.PisotNumeration.CTermRayTori
import GelfondSarnak.PisotNumeration.CTermPoly

/-!
# Good inputs, failures, and the reading on the common torus

Paper, Appendix `pisot.tex`, proof of Theorem `c:rank-character`: "Smooth this correction on
each common-torus class, using zero on failure, and pay the marker-failure cost."

* `crank_shift_poly`: the shifted polynomials `P(n + j)`;
* `crank_fail_uniform`: Lemma `c:marker-failure` (part 1) for the lower markers of all shifted
  inputs `P(n + j) + b_j`, `j ∈ S`, with uniform constants;
* `crank_phi_actual`: on an input with a lower marker, the reading is the actual correction
  (Section `c:terminal` and Lemma `c:rank-reading`);
* `crank_piecewise_prod`: products of readings are constant off the union of the arrangements;
* `crank_class_twist`: "each Fourier mode of the smoothing adds a twist of degree at most `s` and
  a progression to the case-(P) bound": on a class `n ≡ u (mod T)`, a mode `e(k·t_n)` against the
  case-(P) character is a twisted sum over the whole progression cut (the class is removed by
  additive characters), with the twist `Q + Q_{k,a}` of degree at most `max(k, s)`;
* `crank_sum_split`: the score sum is the smoothed class sum plus at most twice the weight of
  the failures ("using zero on failure").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Arithmetic Finset Polynomial

theorem crank_eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  unfold eR; push_cast; rw [mul_add, Complex.exp_add]

theorem crank_eR_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    eR (∑ i ∈ s, f i) = ∏ i ∈ s, eR (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eR]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, crank_eR_add, ih]

/-! ### Shifted polynomials -/

/-- The shifted polynomial `P(X + j)`. -/
theorem crank_shift_poly (P : Polynomial ℚ) (hPint : IntegerValued P) (hlead : 0 < P.leadingCoeff)
    (j : ℕ) :
    IntegerValued (P.comp (X + C (j : ℚ))) ∧ (P.comp (X + C (j : ℚ))).natDegree = P.natDegree ∧
      0 < (P.comp (X + C (j : ℚ))).leadingCoeff ∧
      ∀ n : ℕ, intEval (P.comp (X + C (j : ℚ))) n = intEval P (n + j) := by
  have hev : ∀ n : ℕ, (P.comp (X + C (j : ℚ))).eval (n : ℚ) = P.eval ((n + j : ℕ) : ℚ) := by
    intro n; rw [eval_comp]; simp
  have hdq : (X + C (j : ℚ)).natDegree = 1 := natDegree_X_add_C _
  refine ⟨fun n => ?_, ?_, ?_, fun n => ?_⟩
  · rw [hev]; exact hPint (n + j)
  · rw [natDegree_comp, hdq, mul_one]
  · rw [leadingCoeff_comp (by rw [hdq]; norm_num), leadingCoeff_X_add_C, one_pow, mul_one]
    exact hlead
  · unfold intEval; rw [hev]

/-- `P(n) ≥ 0` for all large `n`. -/
theorem crank_eventually_nonneg {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 0 ≤ intEval P n := by
  have hdegP : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hdeg)]
    exact_mod_cast hdeg
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P hdegP hlc.le).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 0)
  exact ⟨n0, fun n hn => by unfold intEval; exact Int.floor_nonneg.2 (hn0 n hn)⟩

/-! ### Lower-marker failures, uniformly over the shifts -/

open Classical in
/-- Paper: c:marker-failure (part 1), for the lower markers of the shifted inputs
`P(n + j) + b`, `j ∈ S`, with constants uniform in `j ∈ S` and `b ≥ 0`. -/
theorem crank_fail_uniform (hW : WeakFiniteness) {β : ℝ} [Fact (IsIntegral ℤ β)]
    (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m) (c : ℝ) (hcF : ∃ x : Fld β, (x : ℝ) = c)
    (hc : 0 < c) (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty) {Sa : Type} [Fintype Sa]
    [DecidableEq Sa] (M : Automaton (⌊β⌋₊ + 1) Sa) (Fr : PisotFrame (lowFirst M) β)
    (B : CTermBox β) (hB : 0 < B.ε) (D : ℕ) (hD : 0 < D) :
    ∃ c₀ Cf : ℝ, 0 < c₀ ∧ 0 ≤ Cf ∧ ∃ wF : ℕ, ∀ w : ℕ, wF ≤ w → ∀ X : ℝ, 1 ≤ X →
      β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) → ∀ j ∈ S, ∀ b : ℕ,
        ((((Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ ∃ l ∈ cTermLowerBand β P.natDegree w,
          cTermMarkerTest B D (cTermR β P.natDegree w) l
            (cTermPt β c D (cTermR β P.natDegree w) ((intEval P (n + j) + b : ℤ) : ℝ))).card :
            ℕ) : ℝ) ≤ Cf * X * (β ^ w) ^ (-c₀) := by
  classical
  have hβ1 : 1 < β := hP.2.1
  have key : ∀ j : ℕ, ∃ c₀ C : ℝ, 0 < c₀ ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ X : ℝ, 1 ≤ X →
      β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) → ∀ b : ℕ,
        ((((Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ ∃ l ∈ cTermLowerBand β P.natDegree w,
          cTermMarkerTest B D (cTermR β P.natDegree w) l
            (cTermPt β c D (cTermR β P.natDegree w) ((intEval P (n + j) + b : ℤ) : ℝ))).card :
            ℕ) : ℝ) ≤ C * X * (β ^ w) ^ (-c₀) := by
    intro j
    obtain ⟨hI, hdeg, hlc, hev⟩ := crank_shift_poly P hPint hlead j
    obtain ⟨c₀, c₁, C, hc₀, hc₁, w₀, hpart⟩ := cTermMarkerFailure_holds hW β hP hβZ c hcF hc
      (P.comp (X + C (j : ℚ))) hI (by rw [hdeg]; exact hP1) hlc Sa M Fr B hB D hD
    refine ⟨c₀, C, hc₀, w₀, fun w hw X hX hH b => ?_⟩
    have h1 := (hpart w hw).1 X hX (by rw [hdeg] at *; exact hH) b
    rw [hdeg] at h1
    refine le_trans ?_ h1
    refine Nat.cast_le.2 (card_le_card fun n hn => ?_)
    rw [mem_filter] at hn ⊢
    refine ⟨hn.1, fun hsucc => hn.2 ?_⟩
    have := hsucc.1
    simpa only [hev] using this
  choose c₀f Cf hc₀f w₀f hf using key
  set c₀ := S.inf' hS c₀f with hc₀
  set Cm := S.sup' hS fun j => max (Cf j) 0 with hCm
  have hc₀pos : 0 < c₀ := (Finset.lt_inf'_iff hS).2 fun j _ => hc₀f j
  have hCm0 : 0 ≤ Cm := (le_max_right _ _).trans (Finset.le_sup' (fun j => max (Cf j) 0) hS.choose_spec)
  refine ⟨c₀, Cm, hc₀pos, hCm0, S.sup w₀f, fun w hw X hX hH j hj b => ?_⟩
  have hwj : w₀f j ≤ w := (Finset.le_sup hj).trans hw
  refine (hf j w hwj X hX hH b).trans ?_
  have hH1 : (1 : ℝ) ≤ β ^ w := one_le_pow₀ hβ1.le
  have hpow : (β ^ w) ^ (-c₀f j) ≤ (β ^ w) ^ (-c₀) :=
    Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [Finset.inf'_le c₀f hj])
  have hCj : Cf j ≤ Cm := (le_max_left _ _).trans (Finset.le_sup' (fun j => max (Cf j) 0) hj)
  have hX0 : 0 ≤ X := by linarith
  have hp0 : 0 ≤ (β ^ w) ^ (-c₀f j) := by positivity
  calc Cf j * X * (β ^ w) ^ (-c₀f j) ≤ Cm * X * (β ^ w) ^ (-c₀f j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCj hX0) hp0
    _ ≤ Cm * X * (β ^ w) ^ (-c₀) := mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ### The reading on actual inputs, from the terminal data -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Sa : Type} [Fintype Sa] [DecidableEq Sa]
  {M : Automaton (⌊β⌋₊ + 1) Sa}

/-- Paper: c:rank-reading with Section `c:terminal`: on an actual input with a lower marker,
the torus reading of `x_v` is `e(θ(z_G(v) − z_+(v/c)))`. -/
theorem crank_phi_actual (St : CTermSetup β M) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : Fld β)
    (hSc : St.c = c) (v₀ : ℝ) (hv₀1 : 2 * v₀ < 1) (w : ℕ) (θ : ℝ) (v : ℕ) {l₁ : ℕ}
    (hl₁ : l₁ ≤ cTermA3 β St.s * w) (hJ : St.B.J₀ + cTermA3 β St.s * w + w / 5 ≤ St.R w)
    (hterm : ∀ l : ℕ, l + St.B.J₀ ≤ St.R w →
      cTermMarkerTest St.B St.D0 (St.R w) l (cTermPt β c St.D0 (St.R w) v) →
        rh β ((v : ℝ) / c) l = chartRem β St.D0 St.B.P St.B.J₀ St.t₀
            (Amul^[St.R w - l - St.B.J₀] (cTermPt β c St.D0 (St.R w) v)) ∧
          v₀ / 2 < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < 2 * v₀)
    (hread : ∀ l : ℕ, l₁ ≤ l → v₀ / 2 < rh β ((v : ℝ) / c) l → rh β ((v : ℝ) / c) l < 2 * v₀ →
      crankScore β m bstar v - (pisotScore β c v : ℤ) =
        crankPsi β m bstar c l (rh β ((v : ℝ) / c) l))
    (hmark : ∃ l ∈ cTermLowerBand β St.s w,
      cTermMarkerTest St.B St.D0 (St.R w) l (cTermPt β c St.D0 (St.R w) v)) :
    crankPhi St m bstar w θ (cTermPt β c St.D0 (St.R w) v) =
      eR (θ * ((crankScore β m bstar v - (pisotScore β c v : ℤ) : ℤ) : ℝ)) := by
  classical
  refine crank_phi_read St m bstar c hSc v₀ hv₀1 w θ v hl₁ (fun l hl hmk => ?_) hread ?_
  · have hlb := hl
    rw [cTermLowerBand, Finset.mem_Icc] at hlb
    obtain ⟨h1, h2, h3⟩ := hterm l (by omega) hmk
    exact ⟨h1, h2, h3⟩
  · obtain ⟨l, hl, hmk⟩ := hmark
    exact ⟨l, by unfold CTermSetup.lowerSet; exact Finset.mem_filter.2 ⟨hl, hmk⟩⟩

/-! ### Products of piecewise constant functions -/

theorem crank_piecewise_mono {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℂ} {N N' : ℝ}
    (h : CTermPiecewise f N) (hN : N ≤ N') : CTermPiecewise f N' := by
  obtain ⟨F, hF, hF0, hFf⟩ := h
  exact ⟨F, hF.trans hN, hF0, hFf⟩

theorem crank_piecewise_prod {ι : Type} [Fintype ι] (S : Finset ℕ) (g : ℕ → (ι → ℝ) → ℂ)
    (N : ℝ) (h : ∀ j ∈ S, CTermPiecewise (g j) N) :
    CTermPiecewise (fun t => ∏ j ∈ S, g j t) (S.card * N) := by
  classical
  choose! F hFc hF0 hFf using h
  refine ⟨S.biUnion F, ?_, fun p hp => ?_, fun t ht t' ht' hs => ?_⟩
  · calc ((S.biUnion F).card : ℝ) ≤ ∑ j ∈ S, ((F j).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _j ∈ S, N := sum_le_sum fun j hj => hFc j hj
      _ = S.card * N := by rw [sum_const, nsmul_eq_mul]
  · obtain ⟨j, hj, hp⟩ := Finset.mem_biUnion.1 hp
    exact hF0 j hj p hp
  · refine Finset.prod_congr rfl fun j hj => hFf j hj t ht t' ht' fun p hp => ?_
    exact hs p (Finset.mem_biUnion.2 ⟨j, hj, hp⟩)

theorem crank_prod_norm_le {ι : Type} (S : Finset ℕ) (g : ℕ → ι → ℂ) (h : ∀ j t, ‖g j t‖ ≤ 1)
    (t : ι) : ‖∏ j ∈ S, g j t‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => h j t

/-! ### The modes are twisted case-(P) sums; zero on failure -/

open Classical in
/-- Paper: c:rank-character (proof). A mode on a class against the twisted weight is bounded
by the twisted sums over the whole index set with twists of degree `≤ max(k, s)`. -/
theorem crank_class_twist (s : ℕ) (hs : 1 ≤ s) (k N : ℕ) (I : Finset ℕ) (hI : I ⊆ Icc 1 N)
    (wv : ℕ → ℝ) (ψ : ℕ → ℝ) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ k) (Bnd : ℝ)
    (hB : ∀ Q' : Polynomial ℝ, Q'.natDegree ≤ max k s →
      ‖∑ n ∈ I, (wv n : ℂ) * eR (Q'.eval (n : ℝ) + ψ n)‖ ≤ Bnd)
    (T : ℕ) (hT : 0 < T) (u : ℕ) (hu : u < T) (kk : Fin s × Fin (dimP β - 1) → ℤ) :
    ‖∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
        (if n ∈ I then (wv n : ℂ) * eR (Q.eval (n : ℝ) + ψ n) else 0) *
          ePhase (dotR kk (cTermParam β s T n))‖ ≤ Bnd := by
  have : NeZero T := ⟨hT.ne'⟩
  have hfil : (Icc 1 N).filter (fun n => n % T = u) =
      (Icc 1 N).filter (fun n : ℕ => (n : ZMod T) = (u : ZMod T)) := by
    ext n
    simp only [mem_filter, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]
  rw [hfil, progression_sum_eq_fourier, norm_mul, norm_inv, Complex.norm_natCast]
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hB0 : 0 ≤ Bnd := (norm_nonneg _).trans (hB 0 (by simp))
  -- each character gives a twisted sum over `I`
  have hinner : ∀ a : ZMod T,
      ‖∑ n ∈ Icc 1 N, (if n ∈ I then (wv n : ℂ) * eR (Q.eval (n : ℝ) + ψ n) else 0) *
          ePhase (dotR kk (cTermParam β s T n)) * e (((a.val : ℝ) / (T : ℝ)) * (n : ℝ))‖ ≤
        Bnd := by
    intro a
    set Q' := Q + ctermModePoly β s (dimP β - 1) T kk a.val with hQ'
    have hdeg : Q'.natDegree ≤ max k s := by
      refine (natDegree_add_le _ _).trans (max_le (hQ.trans (le_max_left _ _)) ?_)
      have hl0 : s - 1 < s := by omega
      refine (cterm_modePoly_natDegree s (dimP β - 1) T kk a.val ⟨s - 1, hl0⟩
        fun i hi => absurd hi (by have := i.1.2; simp only [Fin.lt_def]; omega)).trans ?_
      simp only
      omega
    refine le_of_eq_of_le ?_ (hB Q' hdeg)
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun n => n ∈ I)]
    have hzero : ∑ n ∈ (Icc 1 N).filter (fun n => n ∉ I),
        (if n ∈ I then (wv n : ℂ) * eR (Q.eval (n : ℝ) + ψ n) else 0) *
          ePhase (dotR kk (cTermParam β s T n)) * e (((a.val : ℝ) / (T : ℝ)) * (n : ℝ)) = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [if_neg (mem_filter.1 hn).2]; ring
    have hI' : (Icc 1 N).filter (fun n => n ∈ I) = I := by
      ext n; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hI h, h⟩⟩
    rw [hzero, add_zero, hI']
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [if_pos hn]
    have hmode := cterm_modePoly_eval (β := β) s (dimP β - 1) T kk a.val n
    have hph : ePhase (dotR kk (cTermParam β s T n)) * e (((a.val : ℝ) / (T : ℝ)) * (n : ℝ)) =
        eR ((ctermModePoly β s (dimP β - 1) T kk a.val).eval (n : ℝ)) := by
      rw [cterm_ePhase_eq_e, ← e_add, cchar_eR_eq_e, ← hmode]
      rfl
    rw [mul_assoc, hph, hQ', eval_add, add_right_comm, crank_eR_add (_ + ψ n)]
    ring
  calc (T : ℝ)⁻¹ * ‖∑ a : ZMod T, ZMod.stdAddChar (-(a * (u : ZMod T))) *
        ∑ n ∈ Icc 1 N, (if n ∈ I then (wv n : ℂ) * eR (Q.eval (n : ℝ) + ψ n) else 0) *
          ePhase (dotR kk (cTermParam β s T n)) * e (((a.val : ℝ) / (T : ℝ)) * (n : ℝ))‖
      ≤ (T : ℝ)⁻¹ * ∑ _a : ZMod T, Bnd := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_))
          (by positivity)
        rw [norm_mul]
        have h1 : ‖(ZMod.stdAddChar (-(a * (u : ZMod T))) : ℂ)‖ = 1 := by
          simp [ZMod.stdAddChar_apply]
        rw [h1, one_mul]
        exact hinner a
    _ = Bnd := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hTR.ne',
          one_mul]

open Classical in
/-- Paper: c:rank-character (proof), "using zero on failure": off the failure set the
summand is the case-(P) summand times the reading on the class of `n`. -/
theorem crank_sum_split {ι : Type} (N T : ℕ) (hT : 0 < T) (I : Finset ℕ) (hI : I ⊆ Icc 1 N)
    (wv : ℕ → ℝ) (φ : ℕ → ℝ) (a : ℕ → ℂ) (f : ℕ → (ι → ℝ) → ℂ) (hf1 : ∀ u θ, ‖f u θ‖ ≤ 1)
    (t : ℕ → ι → ℝ) (Bad : Finset ℕ)
    (ha : ∀ n ∈ I, n ∉ Bad → a n = (wv n : ℂ) * eR (φ n) * f (n % T) (t n))
    (ha1 : ∀ n, ‖a n‖ ≤ |wv n|) :
    ‖∑ n ∈ I, a n‖ ≤
      ∑ u ∈ range T, ‖∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
        (if n ∈ I then (wv n : ℂ) * eR (φ n) else 0) * f u (t n)‖ +
      2 * ∑ n ∈ I.filter (fun n => n ∈ Bad), |wv n| := by
  have hsplit : ∑ n ∈ I, a n = ∑ n ∈ I, (wv n : ℂ) * eR (φ n) * f (n % T) (t n) +
      ∑ n ∈ I, (a n - (wv n : ℂ) * eR (φ n) * f (n % T) (t n)) := by
    rw [← Finset.sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have h1 : ∑ n ∈ I, (wv n : ℂ) * eR (φ n) * f (n % T) (t n) =
      ∑ u ∈ range T, ∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
        (if n ∈ I then (wv n : ℂ) * eR (φ n) else 0) * f u (t n) := by
    have e1 : ∑ n ∈ I, (wv n : ℂ) * eR (φ n) * f (n % T) (t n) =
        ∑ n ∈ Icc 1 N, (if n ∈ I then (wv n : ℂ) * eR (φ n) else 0) * f (n % T) (t n) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun n => n ∈ I)]
      have hI' : (Icc 1 N).filter (fun n => n ∈ I) = I := by
        ext n; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hI h, h⟩⟩
      rw [hI', Finset.sum_eq_zero (s := (Icc 1 N).filter (fun n => n ∉ I))
        (fun n hn => by rw [if_neg (mem_filter.1 hn).2, zero_mul]), add_zero]
      exact sum_congr rfl fun n hn => by rw [if_pos hn]
    rw [e1, ← sum_fiberwise_of_maps_to (g := fun n => n % T) (t := range T)
      (fun n _ => mem_range.2 (Nat.mod_lt _ hT))]
    refine sum_congr rfl fun u _ => sum_congr rfl fun n hn => ?_
    rw [(mem_filter.1 hn).2]
  have h2 : ‖∑ n ∈ I, (a n - (wv n : ℂ) * eR (φ n) * f (n % T) (t n))‖ ≤
      2 * ∑ n ∈ I.filter (fun n => n ∈ Bad), |wv n| := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun n => n ∈ Bad)]
    rw [Finset.sum_eq_zero (s := I.filter (fun n => n ∉ Bad)) (fun n hn => by
      rw [mem_filter] at hn; rw [ha n hn.1 hn.2, sub_self]), add_zero, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖(wv n : ℂ) * eR (φ n) * f (n % T) (t n)‖ ≤ |wv n| := by
      rw [norm_mul, norm_mul, cchar_norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc |wv n| * ‖f (n % T) (t n)‖ ≤ |wv n| * 1 :=
            mul_le_mul_of_nonneg_left (hf1 _ _) (abs_nonneg _)
        _ = |wv n| := mul_one _
    linarith [ha1 n]
  rw [h1]
  calc _ ≤ ‖∑ u ∈ range T, ∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
        (if n ∈ I then (wv n : ℂ) * eR (φ n) else 0) * f u (t n)‖ +
        ‖∑ n ∈ I, (a n - (wv n : ℂ) * eR (φ n) * f (n % T) (t n))‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_sum_le _ _) h2

end GelfondSarnak.PisotNumeration
