import GelfondSarnak.PisotNumeration.CXStmtTwoSided
import GelfondSarnak.PisotNumeration.CFOrbDensity

/-!
# The occurrence argument on the two-sided system

Paper, Main Theorem `master:C` (ii) (`sections/pisot.tex`): "These assertions include the
two-sided language systems and their continuous factors." The argument is written out for the
Bergman machine (`appendices/pisot-laws.tex`, the paragraph after the proof of
`c:finite-state-orbit` there): "fix a cylinder with coordinate support `[-a,b]` and a finite
sample with `0 ≤ P(n) ≤ M`. The finite block of a two-sided point on `[-a,M+b]` occurs in the
original one-sided sequence. Its occurrence realizes the entire sample exactly as a forward
cylinder of width `a+b+1` on a one-sided shift. The uniform bound for that forward cylinder
therefore gives the same bound for this sample at the two-sided point."

* `cxtwoRight lo x = (x_{lo+i})_{i ≥ 0}`, the right half of a two-sided point from `lo`;
  `cxtwo_right_mem`: it lies in the one-sided orbit closure `X_a` (every prefix occurs in `a`).
* `cxtwo_shiftZ_mem`: `X_a^±` is shift invariant.
* `cxtwo_cyl_sample` (the occurrence lemma): a finite sample of a two-sided cylinder at a
  two-sided point is a sample of the forward cylinder at a one-sided shift `T^b a`.
* `cxtwo_twoPowerZ`: the power clause on `X_a^±` from the one-sided power clause (no finiteness
  of the value set needed).
* `cxtwo_factorPower`: the power clause for cylinders of sliding block codes (a cylinder of a
  sliding block code is a wider cylinder, `cxtwo_cyl_slide`).
* `cxtwo_factorQual`: the qualitative clause on continuous factors by pullback
  (`cxtwo_iterate_factor`: `T_Y^k(π x) = π(T^k x)`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Targets Filter Topology

variable {a : ℕ → ℂ}

/-- The right half `(x_{lo+i})_{i ≥ 0}` of a two-sided sequence. -/
def cxtwoRight (lo : ℤ) (x : ℤ → ℂ) : ℕ → ℂ := fun i => x (lo + i)

theorem cxtwo_intEval_nonneg {P : Polynomial ℚ} (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ intEval P n :=
  Int.floor_nonneg.mpr (hPn n hn)

theorem cxtwo_intEval_toNat {P : Polynomial ℚ} (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    {n : ℕ} (hn : 1 ≤ n) : (((intEval P n).toNat : ℕ) : ℤ) = intEval P n :=
  Int.toNat_of_nonneg (cxtwo_intEval_nonneg hPn hn)

/-- A one-sided sequence all of whose prefixes occur in `a` lies in the orbit closure. -/
theorem cxtwo_mem_closure_of_prefix {y : ℕ → ℂ}
    (hy : ∀ N : ℕ, ∃ b : ℕ, ∀ i < N, y i = a (b + i)) : y ∈ cfOrbClosure a := by
  choose b hb using hy
  refine mem_closure_of_tendsto (f := fun N => cfOrbShift (b N) a) (b := atTop) ?_
    (Eventually.of_forall fun N => ⟨b N, rfl⟩)
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop i] with N hN
  exact (hb N i hN).symm

/-- The right half of a point of the two-sided language system lies in the one-sided orbit
closure. -/
theorem cxtwo_right_mem {x : ℤ → ℂ} (hx : x ∈ cxstmtLangZ a) (lo : ℤ) :
    cxtwoRight lo x ∈ cfOrbClosure a := by
  refine cxtwo_mem_closure_of_prefix fun N => ?_
  obtain ⟨n, hn⟩ := hx lo N
  exact ⟨n, fun i hi => hn i hi⟩

theorem cxtwo_shiftZ_shiftZ (m m' : ℤ) (x : ℤ → ℂ) :
    cxstmtShiftZ m (cxstmtShiftZ m' x) = cxstmtShiftZ (m' + m) x := by
  funext i
  simp only [cxstmtShiftZ, add_assoc]

theorem cxtwo_shiftZ_zero (x : ℤ → ℂ) : cxstmtShiftZ 0 x = x := by
  funext i
  simp [cxstmtShiftZ]

/-- The two-sided language system is shift invariant. -/
theorem cxtwo_shiftZ_mem {x : ℤ → ℂ} (hx : x ∈ cxstmtLangZ a) (m : ℤ) :
    cxstmtShiftZ m x ∈ cxstmtLangZ a := by
  intro lo len
  obtain ⟨n, hn⟩ := hx (m + lo) len
  refine ⟨n, fun i hi => ?_⟩
  simp only [cxstmtShiftZ, ← add_assoc]
  exact hn i hi

/-- Paper: master:C (ii), the occurrence argument (appendix `pisot-laws.tex`, two-sided
paragraph). For a two-sided point `x`, a window start `lo` and a finite sample of nonnegative
times `s n`, `n ∈ I`, the block of `x` covering the sample occurs in `a` at some `b`; the sample
of the two-sided cylinder at `x` is the sample of the forward cylinder at `T^b a`. -/
theorem cxtwo_cyl_sample {x : ℤ → ℂ} (hx : x ∈ cxstmtLangZ a) (lo : ℤ) (I : Finset ℕ)
    (s : ℕ → ℤ) (hs : ∀ n ∈ I, 0 ≤ s n) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) :
    ∃ b : ℕ, ∀ n ∈ I, cxstmtCylZ lo Φ (cxstmtShiftZ (s n) x) =
      cfOrbCyl Φ (cfOrbShift (s n).toNat (cfOrbShift b a)) := by
  obtain ⟨b, hb⟩ := hx lo (∑ n ∈ I, ((s n).toNat + h))
  refine ⟨b, fun n hn => ?_⟩
  have hle : (s n).toNat + h ≤ ∑ n ∈ I, ((s n).toNat + h) :=
    Finset.single_le_sum (f := fun n => (s n).toNat + h) (fun _ _ => Nat.zero_le _) hn
  have hsn := Int.toNat_of_nonneg (hs n hn)
  unfold cxstmtCylZ cfOrbCyl
  refine congrArg Φ (funext fun j => ?_)
  have hj := hb ((s n).toNat + j) (by have := j.2; omega)
  simp only [cxstmtShiftZ, cfOrbShift]
  rw [← hj]
  congr 1
  push_cast
  omega

/-- Paper: master:C (ii), eq:main-pisot-orbit on the two-sided language system: the
one-sided power clause for `a` gives the power clause on `X_a^±` with the same constants. -/
theorem cxtwo_twoPowerZ (hpow : CXStmtOrbPower a) : CXStmtTwoPowerZ a := by
  intro lo h Φ P hP hPn k
  obtain ⟨η, C, hη, hb⟩ := hpow h Φ P hP hPn k
  refine ⟨η, C, hη, fun X hX x hx u hu cut hcut Q₀ hQ => ?_⟩
  have hI : ∀ n ∈ cut.indices ⌊X⌋₊, 1 ≤ n := fun n hn =>
    (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
  obtain ⟨b, hb'⟩ := cxtwo_cyl_sample hx lo (cut.indices ⌊X⌋₊) (fun n => intEval P n)
    (fun n hn => cxtwo_intEval_nonneg hPn (hI n hn)) Φ
  have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        cxstmtCylZ lo Φ (cxstmtShiftZ (intEval P n) x) =
      ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        cfOrbCyl Φ (cfOrbShift (intEval P n).toNat (cfOrbShift b a)) :=
    Finset.sum_congr rfl fun n hn => by rw [hb' n hn]
  rw [hsum]
  exact hb X hX (cfOrbShift b a) (cfOrb_self_mem b) u hu cut hcut Q₀ hQ

/-! ### Subshift factors and continuous factors -/

/-- The local rule of the composite of a cylinder with a sliding block code: a cylinder of
width `h + h'`. -/
def cxtwoSlideRule {h h' : ℕ} (Φ : (Fin h → ℂ) → ℂ) (g : (Fin h' → ℂ) → ℂ) :
    (Fin (h + h') → ℂ) → ℂ :=
  fun w => Φ fun j => g fun j' => w ⟨j + j', by omega⟩

/-- A cylinder of a sliding block code is a cylinder of the original point. -/
theorem cxtwo_cyl_slide (lo lo' : ℤ) {h h' : ℕ} (Φ : (Fin h → ℂ) → ℂ)
    (g : (Fin h' → ℂ) → ℂ) (y : ℤ → ℂ) :
    cxstmtCylZ lo Φ (cxstmtSlide lo' g y) = cxstmtCylZ (lo + lo') (cxtwoSlideRule Φ g) y := by
  unfold cxstmtCylZ cxstmtSlide cxtwoSlideRule
  refine congrArg Φ (funext fun j => congrArg g (funext fun j' => congrArg y ?_))
  push_cast
  ring

/-- Paper: master:C (ii), subshift factors: the power clause for every cylinder of every
sliding block code image of `X_a^±`, from the power clause on `X_a^±`. -/
theorem cxtwo_factorPower (h2 : CXStmtTwoPowerZ a) : CXStmtFactorPower a := by
  intro lo' h' g lo h Φ P hP hPn k
  obtain ⟨η, C, hη, hb⟩ := h2 (lo + lo') (h + h') (cxtwoSlideRule Φ g) P hP hPn k
  refine ⟨η, C, hη, fun X hX x hx u hu cut hcut Q₀ hQ => ?_⟩
  simp only [cxtwo_cyl_slide]
  exact hb X hX x hx u hu cut hcut Q₀ hQ

/-- Iterates of the factor map: `T_Y^k(π x) = π(T^k x)` on `X_a^±`. -/
theorem cxtwo_iterate_factor {Y : Type} (TY : Y → Y) (π : (ℤ → ℂ) → Y)
    (hint : ∀ x ∈ cxstmtLangZ a, π (cxstmtShiftZ 1 x) = TY (π x)) {x : ℤ → ℂ}
    (hx : x ∈ cxstmtLangZ a) : ∀ k : ℕ, TY^[k] (π x) = π (cxstmtShiftZ (k : ℤ) x)
  | 0 => by simp [cxtwo_shiftZ_zero]
  | k + 1 => by
    rw [Function.iterate_succ_apply', cxtwo_iterate_factor TY π hint hx k,
      ← hint _ (cxtwo_shiftZ_mem hx _), cxtwo_shiftZ_shiftZ]
    push_cast
    rfl

/-- Paper: master:C (ii), continuous factors (qualitative): the qualitative clause on every
continuous factor of `X_a^±`, by pullback of the observable along the factor map. -/
theorem cxtwo_factorQual {W : (ℕ → ℂ) → Prop} (hq : CXStmtTwoQualZW W a) :
    CXStmtFactorQualW W a := by
  intro Y _ TY π hπ hint P hP hPn u hu F hF ε hε
  have hFπ : ContinuousOn (F ∘ π) (cxstmtLangZ a) := hF.comp hπ (Set.mapsTo_image _ _)
  obtain ⟨X₀, hX₀⟩ := hq P hP hPn u hu (F ∘ π) hFπ ε hε
  refine ⟨X₀, fun X hX y hy m₁ m₂ hm₁ hm₂ => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  have hsum : ∑ n ∈ Finset.Icc m₁ m₂, u n * F (TY^[(intEval P n).toNat] (π x)) =
      ∑ n ∈ Finset.Icc m₁ m₂, u n * (F ∘ π) (cxstmtShiftZ (intEval P n) x) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans hm₁ (Finset.mem_Icc.1 hn).1
    rw [cxtwo_iterate_factor TY π hint hx, cxtwo_intEval_toNat hPn hn1]
    rfl
  rw [hsum]
  exact hX₀ X hX x hx m₁ m₂ hm₁ hm₂

end GelfondSarnak.PisotNumeration
