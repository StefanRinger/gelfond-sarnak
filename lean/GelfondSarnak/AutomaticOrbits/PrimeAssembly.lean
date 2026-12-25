import GelfondSarnak.AutomaticOrbits.PrimeSum

/-!
# Assembly of Theorem `thm:automatic-prime` and Corollary `cor:automatic-prime-rate`

Paper, Theorem `thm:automatic-prime`, Corollary `cor:automatic-prime-rate`, proof in
Appendix `integer-automata.tex` (§`b:orbit-points`).

From the inputs

* `PrimeShiftLevelStatement` (`PrimeBasic.lean`, proved in `PrimeLevel.lean` from
  `b:z1-comparison`),
* `AutCylinderStatement` ("Its cylinder sequence is automatic by simultaneous low-first addition
  of the fixed integers `0, …, H−1`"),
* `AutPrimitiveCylMeansStatement` (`b:aut-primitive-means` with Lemma `c:primitive-means`),

and the proved `autNormalForm_holds`, this file derives

* `coordPrimeRate_of_level`: the coordinate part of `cor:automatic-prime-rate` for one presentation;
* `primitiveCylPrimeRate_of`: the cylinder part of `cor:automatic-prime-rate` for primitive
  presentations ("The cylinder factor map sends `X_a` into the orbit closure of this cylinder
  sequence by continuity and shift equivariance");
* `primeCont_of_cyl`: continuous observables by uniform cylinder approximation ("Continuous
  observables follow by uniform approximation using `∑_{n ≤ X} Λ(n) = O(X)`, with constants
  converging uniformly by the same estimate");
* `automaticPrimeRate_of_level`, `automaticPrime_of_level`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped BigOperators

/-! ### The cylinder factor map -/

/-- The cylinder factor map `x ↦ (Φ(x_v, …, x_{v+h−1}))_v`. -/
def cylMap {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (x : ℕ → ℂ) : ℕ → ℂ := fun v => Φ fun j => x (v + j)

/-- The cylinder factor map sends `X_a` into the orbit closure of the cylinder sequence. -/
theorem cylMap_mem {a : ℕ → ℂ} (ha : (Set.range a).Finite) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ)
    {x : ℕ → ℂ} (hx : x ∈ cfOrbClosure a) : cylMap Φ x ∈ cfOrbClosure (cfprmCyl a Φ) := by
  refine mem_cfOrbClosure_of_prefix fun N => ?_
  obtain ⟨b, hb⟩ := cfOrb_prefix ha hx (N + h)
  refine ⟨b, fun i hi => ?_⟩
  unfold cylMap cfprmCyl
  congr 1
  funext j
  rw [hb (i + j) (by have := j.2; omega), Nat.add_assoc]

theorem cylMap_apply {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (x : ℕ → ℂ) (m : ℕ) :
    cylMap Φ x m = cfOrbCyl Φ (cfOrbShift m x) := rfl

/-! ### The coordinate part of Corollary `cor:automatic-prime-rate` -/

/-- The values of a point of the orbit closure are bounded by any bound for the sequence. -/
theorem closure_norm_le {a : ℕ → ℂ} (ha : (Set.range a).Finite) {A : ℝ} (hA : ∀ n, ‖a n‖ ≤ A)
    {x : ℕ → ℂ} (hx : x ∈ cfOrbClosure a) (i : ℕ) : ‖x i‖ ≤ A := by
  obtain ⟨n, hn⟩ := cfOrb_mem_range ha hx i
  rw [← hn]
  exact hA n

/-- Paper: Corollary `cor:automatic-prime-rate`, coordinate part, for one presentation:
from the shift level estimate. -/
theorem coordPrimeRate_of_level (hL : PrimeShiftLevelStatement) (p : AutPres)
    (hmeans : ∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R, HasProgressionMean p.seq R r)
    (P : Polynomial ℚ) (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) :
    ∃ c : (ℕ → ℂ) → ℂ, ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure p.seq,
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          x (intEval P n).toNat - (X : ℂ) * c x‖ ≤ K * X ^ (1 - η) ∧
      ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, x (intEval P n).toNat -
          (primeCount ⌊X⌋₊ : ℂ) * c x‖ ≤ K * X ^ (1 - η) / Real.log X := by
  obtain ⟨S, hS, hdec, M, o, -, hzero, hseq⟩ := autNormalForm_holds p
  have hq := p.q_ge_two
  have hseq' : M.lsdOutput hq o = p.seq := funext hseq
  obtain ⟨η₁, K₁, hη₁, hlev⟩ := hL p.q hq S M o hzero (by rw [hseq']; exact hmeans) P hP hdeg hPn
    ((2 * P.natDegree + 2 : ℕ) : ℝ) (by positivity)
  rw [hseq'] at hlev
  set A : ℝ := ∑ s : S, ‖o s‖ with hAdef
  have hA : ∀ n, ‖p.seq n‖ ≤ A := by
    intro n
    rw [← hseq n]
    unfold Automaton.lsdOutput
    exact Finset.single_le_sum (f := fun s => ‖o s‖) (fun s _ => norm_nonneg _)
      (Finset.mem_univ _)
  have hfin : (Set.range p.seq).Finite := by
    rw [← hseq']; exact lsdOutput_range_finite M hq o
  obtain ⟨C, hC⟩ := smallReps_of_lsd M hq o hzero
  rw [hseq'] at hC
  obtain ⟨c, η, K, hη, hrate⟩ := primeCoordRate_of_level p.seq hA ⟨C, hC⟩ P
    ⟨η₁, K₁, hη₁, hlev⟩
  obtain ⟨η', K', hη', hprime⟩ := primeSum_of_mangoldt A K η hη
  refine ⟨c, min η η', max K K', lt_min hη hη', fun X hX x hx => ⟨?_, ?_⟩⟩
  · have hX1 : 1 ≤ X := by linarith
    have h1 := hrate X hX x hx
    have hK0 : 0 ≤ K := by
      have : 0 ≤ K * X ^ (1 - η) := (norm_nonneg _).trans h1
      exact nonneg_of_mul_nonneg_left this (by positivity)
    calc _ ≤ K * X ^ (1 - η) := h1
      _ ≤ max K K' * X ^ (1 - min η η') := by
          apply mul_le_mul (le_max_left _ _) _ (by positivity) (le_max_of_le_left hK0)
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left η η'])
  · have hX1 : 1 ≤ X := by linarith
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    have h2 := hprime (fun n => x (intEval P n).toNat) (c x)
      (fun n => closure_norm_le hfin hA hx _) (fun Y hY => hrate Y hY x hx) X hX
    have hK'0 : 0 ≤ K' := by
      have h0 : 0 ≤ K' * X ^ (1 - η') / Real.log X := (norm_nonneg _).trans h2
      have h1 : 0 ≤ K' * X ^ (1 - η') := by
        have := mul_nonneg h0 hlog.le
        rwa [div_mul_cancel₀ _ hlog.ne'] at this
      exact nonneg_of_mul_nonneg_left h1 (by positivity)
    calc _ ≤ K' * X ^ (1 - η') / Real.log X := h2
      _ ≤ max K K' * X ^ (1 - min η η') / Real.log X := by
          apply div_le_div_of_nonneg_right _ hlog.le
          apply mul_le_mul (le_max_right _ _) _ (by positivity) (le_max_of_le_right hK'0)
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right η η'])

/-! ### The cylinder part of Corollary `cor:automatic-prime-rate` -/

/-- Paper: Corollary `cor:automatic-prime-rate`, fixed cylinders of a primitive
presentation, from the cylinder automaton (`AutCylinderStatement`) and the
progression means of its output (`AutPrimitiveCylMeansStatement`). -/
theorem primitiveCylPrimeRate_of (hL : PrimeShiftLevelStatement) (hCyl : AutCylinderStatement)
    (hMeans : AutPrimitiveCylMeansStatement) (p : AutPres) (hdir : p.dir = .highFirst)
    (hprim : p.machine.PrimitivePresentation)
    (P : Polynomial ℚ) (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) :
    ∃ c : (ℕ → ℂ) → ℂ, ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure p.seq,
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) - (X : ℂ) * c x‖ ≤ K * X ^ (1 - η) ∧
      ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) -
          (primeCount ⌊X⌋₊ : ℂ) * c x‖ ≤ K * X ^ (1 - η) / Real.log X := by
  obtain ⟨p', -, hp'⟩ := hCyl p h Φ
  have hm : ∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R, HasProgressionMean p'.seq R r := by
    intro R hR r
    rw [hp']
    exact hMeans p hdir hprim h Φ R hR r
  obtain ⟨c, η, K, hη, hrate⟩ := coordPrimeRate_of_level hL p' hm P hP hdeg hPn
  obtain ⟨S, hS, hdec, M, o, -, hzero, hseq⟩ := autNormalForm_holds p
  have hfin : (Set.range p.seq).Finite := by
    rw [← funext hseq]; exact lsdOutput_range_finite M p.q_ge_two o
  refine ⟨fun x => c (cylMap Φ x), η, K, hη, fun X hX x hx => ?_⟩
  have hy : cylMap Φ x ∈ cfOrbClosure p'.seq := by
    rw [hp']; exact cylMap_mem hfin Φ hx
  exact hrate X hX (cylMap Φ x) hy

/-! ### Continuous observables -/

/-- Paper: proof of `thm:automatic-prime`, last step for primitive `a`: "Continuous observables
follow by uniform approximation using `∑_{n≤X} Λ(n) = O(X)`, with constants converging uniformly
by the same estimate." -/
theorem primeCont_of_cyl {a : ℕ → ℂ} (ha : (Set.range a).Finite) (P : Polynomial ℚ)
    (hcyl : ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), ∃ c : (ℕ → ℂ) → ℂ, ∃ η K : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure a,
        ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) - (X : ℂ) * c x‖ ≤ K * X ^ (1 - η))
    (F : (ℕ → ℂ) → ℂ) (hF : ContinuousOn F (cfOrbClosure a)) :
    ∃ c : (ℕ → ℂ) → ℂ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ x ∈ cfOrbClosure a,
        ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
            F (cfOrbShift (intEval P n).toNat x) - (X : ℂ) * c x‖ ≤ ε * X := by
  obtain ⟨B, hB⟩ := (cfOrb_isCompact ha).exists_bound_of_continuousOn hF
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hB' : ∀ x ∈ cfOrbClosure a, ‖F x‖ ≤ max B 0 := fun x hx => (hB x hx).trans (le_max_left _ _)
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by simp only [ε]; positivity
  have happ : ∀ k : ℕ, ∃ (H : ℕ) (Φ : (Fin H → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ max B 0) ∧
      ∀ x ∈ cfOrbClosure a, ‖F x - cfOrbCyl Φ x‖ ≤ ε k :=
    fun k => cfOrb_cyl_approx ha hF hB' hB0 (hε0 k)
  choose H Φ _hΦb hΦ using happ
  have hrates := fun k => hcyl (H k) (Φ k)
  choose c η K hη hrate using hrates
  set Cψ : ℝ := Real.log 4 + 4 with hCψ
  have hCψ0 : 0 < Cψ := by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); linarith
  -- the error of the cylinder approximation along the sums
  have happrox : ∀ k, ∀ x ∈ cfOrbClosure a, ∀ X : ℝ, 0 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          F (cfOrbShift (intEval P n).toNat x) -
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfOrbCyl (Φ k) (cfOrbShift (intEval P n).toNat x)‖ ≤ ε k * (Cψ * X) := by
    intro k x hx X hX
    rw [← Finset.sum_sub_distrib]
    have := norm_mangoldt_sum_le_psi
      (fun n => F (cfOrbShift (intEval P n).toNat x) -
        cfOrbCyl (Φ k) (cfOrbShift (intEval P n).toNat x))
      (fun n => hΦ k _ (cfOrb_shift_mem hx _)) hX
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine Finset.sum_congr rfl fun n _ => by ring
  -- the constants are uniformly Cauchy
  have hcauchy : ∀ x ∈ cfOrbClosure a, ∀ k j, ‖c k x - c j x‖ ≤ (ε k + ε j) * Cψ := by
    intro x hx k j
    have hbound : ∀ X : ℝ, 2 ≤ X →
        ‖c k x - c j x‖ ≤ K k * X ^ (-η k) + K j * X ^ (-η j) + (ε k + ε j) * Cψ := by
      intro X hX
      have hX0 : 0 < X := by linarith
      set SF := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          F (cfOrbShift (intEval P n).toNat x)
      set Sk := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfOrbCyl (Φ k) (cfOrbShift (intEval P n).toNat x)
      set Sj := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfOrbCyl (Φ j) (cfOrbShift (intEval P n).toNat x)
      have h1 := hrate k X hX x hx
      have h2 := hrate j X hX x hx
      have h3 := happrox k x hx X hX0.le
      have h4 := happrox j x hx X hX0.le
      have hX' : ‖(X : ℂ) * (c k x - c j x)‖ ≤
          K k * X ^ (1 - η k) + K j * X ^ (1 - η j) + (ε k + ε j) * (Cψ * X) := by
        have heq : (X : ℂ) * (c k x - c j x) =
            (Sj - (X : ℂ) * c j x) - (Sk - (X : ℂ) * c k x) - (SF - Sk) + (SF - Sj) := by ring
        rw [heq]
        calc _ ≤ ‖(Sj - (X : ℂ) * c j x) - (Sk - (X : ℂ) * c k x) - (SF - Sk)‖ + ‖SF - Sj‖ :=
              norm_add_le _ _
          _ ≤ ‖Sj - (X : ℂ) * c j x‖ + ‖Sk - (X : ℂ) * c k x‖ + ‖SF - Sk‖ + ‖SF - Sj‖ := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ K j * X ^ (1 - η j) + K k * X ^ (1 - η k) + ε k * (Cψ * X) + ε j * (Cψ * X) := by
              gcongr
          _ = _ := by ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0] at hX'
      have hpow : ∀ e : ℝ, X ^ (1 - e) = X * X ^ (-e) := fun e => by
        rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
      rw [hpow, hpow] at hX'
      have : X * ‖c k x - c j x‖ ≤
          X * (K k * X ^ (-η k) + K j * X ^ (-η j) + (ε k + ε j) * Cψ) := by
        nlinarith
      exact le_of_mul_le_mul_left this hX0
    have ht : Tendsto (fun X : ℝ => K k * X ^ (-η k) + K j * X ^ (-η j) + (ε k + ε j) * Cψ)
        atTop (𝓝 (K k * 0 + K j * 0 + (ε k + ε j) * Cψ)) :=
      (((tendsto_rpow_neg_atTop (hη k)).const_mul _).add
        ((tendsto_rpow_neg_atTop (hη j)).const_mul _)).add tendsto_const_nhds
    simp only [mul_zero, zero_add] at ht
    exact ge_of_tendsto ht (eventually_atTop.mpr ⟨2, hbound⟩)
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the limit constant
  have hlim : ∀ x ∈ cfOrbClosure a, ∃ l : ℂ, Tendsto (fun k => c k x) atTop (𝓝 l) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨N, hN⟩ := (hεt.eventually (gt_mem_nhds (by positivity : 0 < δ / (2 * Cψ)))).exists_forall_of_atTop
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have h1 := hcauchy x hx k N
    have h2 := hN k hk
    have h3 := hN N le_rfl
    calc ‖c k x - c N x‖ ≤ (ε k + ε N) * Cψ := h1
      _ < (δ / (2 * Cψ) + δ / (2 * Cψ)) * Cψ := by gcongr
      _ = δ := by field_simp; ring
  let cl : (ℕ → ℂ) → ℂ := fun x => if hx : x ∈ cfOrbClosure a then (hlim x hx).choose else 0
  have hcl : ∀ x ∈ cfOrbClosure a, ∀ k, ‖c k x - cl x‖ ≤ ε k * Cψ := by
    intro x hx k
    have ht : Tendsto (fun j => c j x) atTop (𝓝 (cl x)) := by
      simp only [cl, dif_pos hx]; exact (hlim x hx).choose_spec
    have hnorm : Tendsto (fun j => ‖c k x - c j x‖) atTop (𝓝 ‖c k x - cl x‖) :=
      (tendsto_const_nhds.sub ht).norm
    have hbd : Tendsto (fun j => (ε k + ε j) * Cψ) atTop (𝓝 ((ε k + 0) * Cψ)) :=
      (tendsto_const_nhds.add hεt).mul_const _
    rw [add_zero] at hbd
    exact le_of_tendsto_of_tendsto' hnorm hbd fun j => hcauchy x hx k j
  refine ⟨cl, fun δ hδ => ?_⟩
  obtain ⟨k, hk⟩ := (hεt.eventually (gt_mem_nhds (by positivity : 0 < δ / (4 * Cψ)))).exists
  have hdecay : Tendsto (fun X : ℝ => K k * X ^ (-η k)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (hη k)).const_mul (K k)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hdecay.eventually (gt_mem_nhds (by positivity : 0 < δ / 2)))
  refine ⟨max X₁ 2, fun X hX x hx => ?_⟩
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have h1 := happrox k x hx X hX0.le
  have h2 := hrate k X hX2 x hx
  have h3 := hcl x hx k
  have h4 := hX₁ X ((le_max_left _ _).trans hX)
  have hpow : X ^ (1 - η k) = X * X ^ (-η k) := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  set SF := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
      F (cfOrbShift (intEval P n).toNat x)
  set Sk := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
      cfOrbCyl (Φ k) (cfOrbShift (intEval P n).toNat x)
  have heq : SF - (X : ℂ) * cl x = (SF - Sk) + (Sk - (X : ℂ) * c k x) + (X : ℂ) * (c k x - cl x) := by
    ring
  rw [heq]
  have hXc : ‖(X : ℂ) * (c k x - cl x)‖ ≤ X * (ε k * Cψ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0]
    exact mul_le_mul_of_nonneg_left h3 hX0.le
  calc ‖(SF - Sk) + (Sk - (X : ℂ) * c k x) + (X : ℂ) * (c k x - cl x)‖
      ≤ ‖SF - Sk‖ + ‖Sk - (X : ℂ) * c k x‖ + ‖(X : ℂ) * (c k x - cl x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε k * (Cψ * X) + X * (K k * X ^ (-η k)) + X * (ε k * Cψ) := by
        have h2' : ‖Sk - (X : ℂ) * c k x‖ ≤ X * (K k * X ^ (-η k)) := by
          rw [show X * (K k * X ^ (-η k)) = K k * X ^ (1 - η k) by rw [hpow]; ring]
          exact h2
        exact add_le_add (add_le_add h1 h2') hXc
    _ = X * (2 * (ε k * Cψ) + K k * X ^ (-η k)) := by ring
    _ ≤ X * (2 * (δ / (4 * Cψ) * Cψ) + δ / 2) := by
        gcongr
    _ = δ * X := by field_simp; ring

/-! ### The theorems -/

/-- Paper: Corollary `cor:automatic-prime-rate`, from the inputs listed in the module
docstring. -/
theorem automaticPrimeRate_of_level (hL : PrimeShiftLevelStatement)
    (hCyl : AutCylinderStatement) (hMeans : AutPrimitiveCylMeansStatement) :
    AutomaticPrimeRateStatement :=
  ⟨fun p hmeans P hP hdeg hPn => coordPrimeRate_of_level hL p hmeans P hP hdeg hPn,
    fun p hdir hprim P hP hdeg hPn h Φ =>
      primitiveCylPrimeRate_of hL hCyl hMeans p hdir hprim P hP hdeg hPn h Φ⟩

/-- Qualitative form of a power rate. -/
theorem qual_of_rate {a : ℕ → ℂ} {G : (ℕ → ℂ) → ℝ → ℂ} {c : (ℕ → ℂ) → ℂ} {η K : ℝ}
    (hη : 0 < η)
    (hrate : ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure a, ‖G x X - (X : ℂ) * c x‖ ≤ K * X ^ (1 - η)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure a,
      ‖G x X - (X : ℂ) * c x‖ ≤ ε * X := by
  intro ε hε
  have hdecay : Tendsto (fun X : ℝ => K * X ^ (-η)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hη).const_mul K
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hdecay.eventually (gt_mem_nhds hε))
  refine ⟨max X₁ 2, fun X hX x hx => ?_⟩
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have h := hrate X hX2 x hx
  have hpow : X ^ (1 - η) = X * X ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  have h4 := hX₁ X ((le_max_left _ _).trans hX)
  calc _ ≤ K * X ^ (1 - η) := h
    _ = X * (K * X ^ (-η)) := by rw [hpow]; ring
    _ ≤ X * ε := mul_le_mul_of_nonneg_left h4.le hX0.le
    _ = ε * X := by ring

/-- Paper: Theorem `thm:automatic-prime`, from the inputs listed in the module docstring. -/
theorem automaticPrime_of_level (hL : PrimeShiftLevelStatement)
    (hCyl : AutCylinderStatement) (hMeans : AutPrimitiveCylMeansStatement) :
    AutomaticPrimeStatement := by
  refine ⟨fun p hmeans P hP hdeg hPn => ?_, fun p hdir hprim P hP hdeg hPn F hF => ?_⟩
  · obtain ⟨c, η, K, hη, hrate⟩ := coordPrimeRate_of_level hL p hmeans P hP hdeg hPn
    exact ⟨c, qual_of_rate (G := fun x X => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * x (intEval P n).toNat) hη
      (fun X hX x hx => (hrate X hX x hx).1)⟩
  · obtain ⟨S, hS, hdec, M, o, -, hzero, hseq⟩ := autNormalForm_holds p
    have hfin : (Set.range p.seq).Finite := by
      rw [← funext hseq]; exact lsdOutput_range_finite M p.q_ge_two o
    refine primeCont_of_cyl hfin P (fun h Φ => ?_) F hF
    obtain ⟨c, η, K, hη, hrate⟩ :=
      primitiveCylPrimeRate_of hL hCyl hMeans p hdir hprim P hP hdeg hPn h Φ
    exact ⟨c, η, K, hη, fun X hX x hx => (hrate X hX x hx).1⟩

end GelfondSarnak.AutomaticOrbits
