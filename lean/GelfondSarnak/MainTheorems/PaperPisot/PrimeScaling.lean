import GelfondSarnak.PisotNumeration.CFPrVStmt
import GelfondSarnak.PisotNumeration.CFPrmCauchy
import GelfondSarnak.PisotNumeration.CXTwoRange

/-!
# Prime means of arbitrary fixed cylinders

`master:C` (iii) asserts the power-saving prime means for every fixed cylinder `F`; the proved
cylinder clause `PisotNumeration.CXStmtPrmCylUnif` is stated for cylinder functions `Φ` with
`|Φ| ≤ 1`. For a sequence with finitely many values the windows of the sequence and of the
points of its orbit closure take finitely many values, so a cylinder function is a bounded
multiple of a cylinder function of modulus at most one on all of them. Every quantity of the
clause (progression means, the reduced-class averages `C_R(b)`, von Mangoldt sums and prime
averages) is linear in `Φ`, so the clause holds for all `Φ`.

* `CPrimeCylStatement`: the cylinder clause for an arbitrary cylinder function, with the
  modulus constant `M₀` fixed before the cylinder.
* `cprimeCyl_of_unif`: it follows from `PisotNumeration.CXStmtPrmCylUnif` for a sequence with finite
  range in a base of norm `N ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.PaperPisot

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata Filter Topology

/-- Paper: `master:C` (iii), cylinder clause (eq:main-pisot-prime-constant and
`c:finite-state-primes`), for an arbitrary cylinder function `Φ`: one modulus constant `M₀`
for all cylinders; if the ordinary progression means of the cylinder exist, the reduced-class
averages `C_R(b)` converge uniformly in `b` (and are constant in `R` for a unit base), the von
Mangoldt sums and the prime averages at `P(p) + b` have the limit `C(b)` with a power saving,
and `C(b) = Ψ(T^b a)` for a function `Ψ` continuous on `X_a` that is the prime mean of the
cylinder at every point of `X_a`, with a power saving uniform in the point. -/
def CPrimeCylStatement (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ M₀ : ℕ, 0 < M₀ ∧
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ),
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean (cfprmCyl a Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ C : ℕ → ℂ,
    TendstoUniformly (fun R b => cfprmCR (cfprmCyl a Φ) P M₀ N R b) C atTop ∧
    (N = 1 → ∀ R b : ℕ, cfprmCR (cfprmCyl a Φ) P M₀ N R b = C b) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖cfprmSum (cfprmCyl a Φ) P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * C b‖ ≤
        K * X ^ (1 - η)) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℕ,
      ‖cfprmPrimeAvg (fun p => cfprmCyl a Φ (intEval P p + b).toNat) X - C b‖ ≤
        K * X ^ (-η)) ∧
    (∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure a) ∧
      (∀ b : ℕ, Ψ (cfprmShift b a) = C b) ∧
      ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ x ∈ cfprmClosure a,
          ‖cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤
              K * X ^ (-η) ∧
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
                cfprmObs Φ (cfprmShift (intEval P n).toNat x) -
              ((Finset.Icc m₁ m₂).card : ℂ) * Ψ x‖ ≤ K * X ^ (1 - η))

/-! ## Linearity of the quantities in the cylinder function -/

theorem progressionMean_const_mul (k : ℂ) (f : ℕ → ℂ) (M : ℕ) (r : ZMod M) (n : ℕ) :
    progressionMean (fun v => k * f v) M r n = k * progressionMean f M r n := by
  unfold progressionMean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem tendsto_progressionMean_const_mul {f : ℕ → ℂ} {M : ℕ} {r : ZMod M} {c : ℂ} (k : ℂ)
    (h : Tendsto (progressionMean f M r) atTop (𝓝 c)) :
    Tendsto (progressionMean (fun v => k * f v) M r) atTop (𝓝 (k * c)) := by
  rw [show progressionMean (fun v => k * f v) M r = fun n => k * progressionMean f M r n from
    funext (progressionMean_const_mul k f M r)]
  exact h.const_mul k

theorem hasProgressionMean_const_mul {f : ℕ → ℂ} {M : ℕ} {r : ZMod M} (k : ℂ)
    (h : HasProgressionMean f M r) : HasProgressionMean (fun v => k * f v) M r := by
  obtain ⟨c, hc⟩ := h
  exact ⟨k * c, tendsto_progressionMean_const_mul k hc⟩

theorem cfprmMean_const_mul {f : ℕ → ℂ} {M : ℕ} {r : ZMod M} (k : ℂ)
    (h : HasProgressionMean f M r) :
    cfprmMean (fun v => k * f v) M r = k * cfprmMean f M r := by
  obtain ⟨c, hc⟩ := h
  unfold cfprmMean
  rw [hc.limUnder_eq, (tendsto_progressionMean_const_mul k hc).limUnder_eq]

theorem cfprmCR_const_mul {f : ℕ → ℂ} (P : Polynomial ℚ) {M₀ N : ℕ} (hM₀ : 1 ≤ M₀)
    (hN : 1 ≤ N) (k : ℂ) (h : ∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean f M r)
    (R b : ℕ) :
    cfprmCR (fun v => k * f v) P M₀ N R b = k * cfprmCR f P M₀ N R b := by
  unfold cfprmCR
  rw [Finset.sum_congr rfl fun u _ => cfprmMean_const_mul k (h _ (cfprmM_pos hM₀ hN R) _),
    ← Finset.mul_sum]
  ring

theorem cfprmSum_const_mul (f : ℕ → ℂ) (P : Polynomial ℚ) (k : ℂ) (b m₁ m₂ : ℕ) :
    cfprmSum (fun v => k * f v) P b m₁ m₂ = k * cfprmSum f P b m₁ m₂ := by
  unfold cfprmSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem cfprmPrimeAvg_const_mul (g : ℕ → ℂ) (k : ℂ) (X : ℝ) :
    cfprmPrimeAvg (fun p => k * g p) X = k * cfprmPrimeAvg g X := by
  unfold cfprmPrimeAvg
  rw [← Finset.mul_sum]
  ring

theorem vonMangoldtSum_const_mul (g : ℕ → ℂ) (k : ℂ) (m₁ m₂ : ℕ) :
    ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) * (k * g n) =
      k * ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) * g n := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem norm_const_mul_sub {B : ℝ} (hB : 0 ≤ B) (z w : ℂ) :
    ‖(B : ℂ) * z - (B : ℂ) * w‖ = B * ‖z - w‖ := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB]

theorem tendstoUniformly_const_mul {F : ℕ → ℕ → ℂ} {f : ℕ → ℂ} {B : ℝ} (hB : 0 < B)
    (h : TendstoUniformly F f atTop) :
    TendstoUniformly (fun n x => (B : ℂ) * F n x) (fun x => (B : ℂ) * f x) atTop := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε / B) (div_pos hε hB)] with n hn x
  have hx := hn x
  rw [dist_eq_norm] at hx ⊢
  rw [norm_const_mul_sub hB.le]
  calc B * ‖f x - F n x‖ < B * (ε / B) := mul_lt_mul_of_pos_left hx hB
    _ = ε := by field_simp

/-! ## Removing the normalization of the cylinder function -/

/-- The points all of whose coordinates are values of `a`; it contains the orbit closure. -/
theorem cfprmClosure_subset_values (a : ℕ → ℂ) (ha : (Set.range a).Finite) :
    cfprmClosure a ⊆ {x : ℕ → ℂ | ∀ i, x i ∈ Set.range a} := by
  refine closure_minimal ?_ ?_
  · rintro _ ⟨b, rfl⟩ i
    exact ⟨b + i, rfl⟩
  · have e : {x : ℕ → ℂ | ∀ i, x i ∈ Set.range a} =
        ⋂ i, (fun x : ℕ → ℂ => x i) ⁻¹' Set.range a := by
      ext x
      simp
    rw [e]
    exact isClosed_iInter fun i => ha.isClosed.preimage (continuous_apply i)

/-- For a sequence with finitely many values, in a base of norm `N ≥ 1`, the cylinder clause
for cylinder functions of modulus at most one gives the clause for all cylinder functions. -/
theorem cprimeCyl_of_unif {a : ℕ → ℂ} {N : ℕ} (ha : (Set.range a).Finite) (hN : 1 ≤ N)
    (H : CXStmtPrmCylUnif a N) : CPrimeCylStatement a N := by
  classical
  obtain ⟨M₀, hM₀, H⟩ := H
  refine ⟨M₀, hM₀, fun h Φ hmeans P hPint hdeg hPnn => ?_⟩
  set T : Set (Fin h → ℂ) := Set.univ.pi fun _ => Set.range a with hTdef
  have hT : T.Finite := Set.Finite.pi fun _ => ha
  set B : ℝ := 1 + ∑ u ∈ hT.toFinset, ‖Φ u‖ with hBdef
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hB0 : 0 < B := by linarith
  have hBne : (B : ℂ) ≠ 0 := by exact_mod_cast hB0.ne'
  have hΦB : ∀ u ∈ T, ‖Φ u‖ ≤ B := by
    intro u hu
    have := Finset.single_le_sum (f := fun u => ‖Φ u‖) (fun _ _ => norm_nonneg _)
      (hT.mem_toFinset.2 hu)
    linarith
  set Φ' : (Fin h → ℂ) → ℂ := fun u => if u ∈ T then Φ u / (B : ℂ) else 0 with hΦ'def
  have hΦ' : ∀ u, ‖Φ' u‖ ≤ 1 := by
    intro u
    by_cases hu : u ∈ T
    · simp only [Φ', hu, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hB0.le]
      rw [div_le_one hB0]
      exact hΦB u hu
    · simp [Φ', hu]
  have hrec : ∀ u ∈ T, Φ u = (B : ℂ) * Φ' u := by
    intro u hu
    simp only [Φ', hu, ↓reduceIte]
    field_simp
  have hwin : ∀ x : ℕ → ℂ, (∀ i, x i ∈ Set.range a) → (fun j : Fin h => x j) ∈ T :=
    fun x hx j _ => hx j
  have hcyl : cfprmCyl a Φ = fun v => (B : ℂ) * cfprmCyl a Φ' v :=
    funext fun v => hrec _ (hwin (fun i => a (v + i)) fun i => ⟨v + i, rfl⟩)
  have hcyl' : cfprmCyl a Φ' = fun v => (B : ℂ)⁻¹ * cfprmCyl a Φ v := by
    funext v
    rw [hcyl]
    field_simp
  have hmeans' : ∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean (cfprmCyl a Φ') M r := by
    intro M hM r
    rw [hcyl']
    exact hasProgressionMean_const_mul _ (hmeans M hM r)
  have hobs : ∀ x ∈ cfprmClosure a, ∀ m : ℕ,
      cfprmObs Φ (cfprmShift m x) = (B : ℂ) * cfprmObs Φ' (cfprmShift m x) := by
    intro x hx m
    exact hrec _ (hwin _ fun i => cfprmClosure_subset_values a ha hx (m + i))
  have hCR : ∀ R b : ℕ, cfprmCR (cfprmCyl a Φ) P M₀ N R b =
      (B : ℂ) * cfprmCR (cfprmCyl a Φ') P M₀ N R b := by
    intro R b
    rw [hcyl]
    exact cfprmCR_const_mul P hM₀ hN _ hmeans' R b
  obtain ⟨C, hunif, hN1, ⟨η₁, K₁, hη₁, hsum⟩, ⟨η₂, K₂, hη₂, havg⟩,
    ⟨Ψ, hΨc, hΨb, η₃, K₃, hη₃, hΨ⟩⟩ := H h Φ' hΦ' hmeans' P hPint hdeg hPnn
  refine ⟨fun b => (B : ℂ) * C b, ?_, ?_, ⟨η₁, B * K₁, hη₁, ?_⟩, ⟨η₂, B * K₂, hη₂, ?_⟩,
    ⟨fun x => (B : ℂ) * Ψ x, continuousOn_const.mul hΨc, fun b => by simp only [hΨb], η₃, B * K₃,
      hη₃, ?_⟩⟩
  · simp_rw [hCR]
    exact tendstoUniformly_const_mul hB0 hunif
  · intro hN' R b
    rw [hCR, hN1 hN' R b]
  · intro X hX b m₁ m₂ hm₁ hm₂
    rw [hcyl, cfprmSum_const_mul, mul_left_comm, norm_const_mul_sub hB0.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum X hX b m₁ m₂ hm₁ hm₂) hB0.le
  · intro X hX b
    rw [hcyl, cfprmPrimeAvg_const_mul, norm_const_mul_sub hB0.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (havg X hX b) hB0.le
  · intro X hX x hx
    obtain ⟨h1, h2⟩ := hΨ X hX x hx
    refine ⟨?_, fun m₁ m₂ hm₁ hm₂ => ?_⟩
    · rw [show (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) =
          fun p => (B : ℂ) * cfprmObs Φ' (cfprmShift (intEval P p).toNat x) from
          funext fun p => hobs x hx _, cfprmPrimeAvg_const_mul, norm_const_mul_sub hB0.le,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hB0.le
    · rw [Finset.sum_congr rfl fun n _ => by rw [hobs x hx], vonMangoldtSum_const_mul,
        mul_left_comm, norm_const_mul_sub hB0.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2 m₁ m₂ hm₁ hm₂) hB0.le

end GelfondSarnak.MainTheorems.PaperPisot
