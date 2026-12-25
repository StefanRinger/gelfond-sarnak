import GelfondSarnak.PisotNumeration.CXTwoBasic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.Pi

/-!
# Uniform cylinder approximation on `X_a^±`

Paper, Main Theorem `master:C` (ii), the two-sided paragraph of the appendix `pisot-laws.tex`:
"Uniform approximation by cylinders then gives the stated qualitative conclusion for continuous
observables on either compact system."

For a sequence `a` with finitely many values (every finite-state output):

* `cxtwo_langZ_isCompact`: `X_a^±` is compact (closed in the compact product of the value set);
* `cxtwo_window_unif`, `cxtwo_cyl_approx`: an observable continuous on `X_a^±` is uniformly
  approximated there by a two-sided cylinder;
* `cxtwo_cyl_continuousOn`: a forward cylinder is continuous on the one-sided orbit closure;
* `cxtwo_twoQualZW`: the qualitative clause on `X_a^±` from the one-sided qualitative clause,
  for any class of bounded weights;
* `cxtwo_conclW_of`, `cxtwo_concl_of`: the one-sided conclusions of master:C (ii) for `a` give
  the two-sided and factor conclusions `CXStmtTwoSidedConclW W a` (`CXStmtTwoSidedConcl a`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Targets Filter Topology Uniformity

variable {a : ℕ → ℂ}

theorem cxtwo_langZ_mem_range {x : ℤ → ℂ} (hx : x ∈ cxstmtLangZ a) (i : ℤ) :
    x i ∈ Set.range a := by
  obtain ⟨n, hn⟩ := hx i 1
  exact ⟨n + 0, by simpa using (hn 0 one_pos).symm⟩

/-- For finitely many values, `X_a^±` is closed. -/
theorem cxtwo_langZ_isClosed (ha : (Set.range a).Finite) : IsClosed (cxstmtLangZ a) := by
  have hset : cxstmtLangZ a = ⋂ lo : ℤ, ⋂ len : ℕ,
      (fun x : ℤ → ℂ => fun j : Fin len => x (lo + j)) ⁻¹'
        Set.range (fun n : ℕ => fun j : Fin len => a (n + j)) := by
    ext x
    simp only [cxstmtLangZ, Set.mem_iInter, Set.mem_preimage, Set.mem_range]
    refine forall_congr' fun lo => forall_congr' fun len => exists_congr fun n => ?_
    constructor
    · intro h
      funext j
      exact (h j j.2).symm
    · intro h i hi
      exact (congrFun h ⟨i, hi⟩).symm
  rw [hset]
  refine isClosed_iInter fun lo => isClosed_iInter fun len => ?_
  have hfin : (Set.range (fun n : ℕ => fun j : Fin len => a (n + j))).Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin len => Set.range a) fun _ => ha).subset ?_
    rintro _ ⟨n, rfl⟩ j _
    exact ⟨n + j, rfl⟩
  exact hfin.isClosed.preimage (continuous_pi fun j => continuous_apply _)

/-- For finitely many values, `X_a^±` is compact. -/
theorem cxtwo_langZ_isCompact (ha : (Set.range a).Finite) : IsCompact (cxstmtLangZ a) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : ℤ => Set.range a) :=
    isCompact_univ_pi fun _ => ha.isCompact
  exact hK.of_isClosed_subset (cxtwo_langZ_isClosed ha) fun x hx i _ => cxtwo_langZ_mem_range hx i

/-- Uniform continuity on a compact set of two-sided sequences: points agreeing on a large
window `[-L, L)` have close values. -/
theorem cxtwo_window_unif {Z : Set (ℤ → ℂ)} (hZ : IsCompact Z) {F : (ℤ → ℂ) → ℂ}
    (hF : ContinuousOn F Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ x ∈ Z, ∀ y ∈ Z, (∀ i : ℕ, i < 2 * L → x (-(L : ℤ) + i) = y (-(L : ℤ) + i)) →
      ‖F x - F y‖ < ε := by
  have hu := hZ.uniformContinuousOn_of_continuous hF
  have h1 := hu (Metric.dist_mem_uniformity hε)
  rw [Filter.mem_map, Filter.mem_inf_principal, Pi.uniformity, Filter.mem_iInf] at h1
  obtain ⟨I, hI, V, hV, hEq⟩ := h1
  refine ⟨hI.toFinset.sup (fun i => i.natAbs) + 1, fun x hx y hy hxy => ?_⟩
  set L := hI.toFinset.sup (fun i => i.natAbs) + 1 with hL
  have hagree : ∀ i ∈ I, x i = y i := by
    intro i hi
    have hle : i.natAbs ≤ hI.toFinset.sup (fun i => i.natAbs) :=
      Finset.le_sup (f := fun i : ℤ => i.natAbs) (hI.mem_toFinset.2 hi)
    have h := hxy (i + L).toNat (by omega)
    have e : -(L : ℤ) + ((i + L).toNat : ℕ) = i := by omega
    rwa [e] at h
  have hmem : (x, y) ∈ ⋂ i, V i := by
    rw [Set.mem_iInter]
    intro i
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 (hV i)
    refine hts ?_
    show (x i, y i) ∈ t
    rw [hagree i i.2]
    exact refl_mem_uniformity ht
  rw [← hEq] at hmem
  have h2 := hmem (Set.mk_mem_prod hx hy)
  rw [← dist_eq_norm]
  exact h2

/-- Paper: master:C (ii) (appendix `pisot-laws.tex`, two-sided paragraph), "uniform
approximation by cylinders": for finitely many values, an observable continuous on `X_a^±` is
uniformly approximated on `X_a^±` by a two-sided cylinder. -/
theorem cxtwo_cyl_approx (ha : (Set.range a).Finite) {F : (ℤ → ℂ) → ℂ}
    (hF : ContinuousOn F (cxstmtLangZ a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (lo : ℤ) (H : ℕ) (Φ : (Fin H → ℂ) → ℂ),
      ∀ x ∈ cxstmtLangZ a, ‖F x - cxstmtCylZ lo Φ x‖ ≤ ε := by
  classical
  obtain ⟨L, hL⟩ := cxtwo_window_unif (cxtwo_langZ_isCompact ha) hF hε
  set Z := cxstmtLangZ a
  let Φ : (Fin (2 * L) → ℂ) → ℂ := fun w =>
    if h : ∃ y ∈ Z, (fun j : Fin (2 * L) => y (-(L : ℤ) + j)) = w then F h.choose else 0
  refine ⟨-(L : ℤ), 2 * L, Φ, fun x hx => ?_⟩
  have hex : ∃ y ∈ Z, (fun j : Fin (2 * L) => y (-(L : ℤ) + j)) =
      fun j : Fin (2 * L) => x (-(L : ℤ) + j) := ⟨x, hx, rfl⟩
  have hΦ : cxstmtCylZ (-(L : ℤ)) Φ x = F hex.choose := by
    simp only [cxstmtCylZ, Φ, hex, ↓reduceDIte]
  rw [hΦ]
  refine (hL x hx _ hex.choose_spec.1 fun i hi => ?_).le
  exact (congrFun hex.choose_spec.2 ⟨i, hi⟩).symm

/-- For finitely many values, every forward cylinder is continuous on the one-sided orbit
closure (it is locally constant there). -/
theorem cxtwo_cyl_continuousOn (ha : (Set.range a).Finite) {H : ℕ} (Φ : (Fin H → ℂ) → ℂ) :
    ContinuousOn (cfOrbCyl Φ) (cfOrbClosure a) := by
  set Wset : Set (Fin H → ℂ) := Set.pi Set.univ fun _ => Set.range a
  have hfin : Wset.Finite := Set.Finite.pi (t := fun _ : Fin H => Set.range a) fun _ => ha
  have hΦ : ContinuousOn Φ Wset := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Finite Wset := hfin.to_subtype
    exact continuous_of_discreteTopology
  have hw : Continuous fun y : ℕ → ℂ => fun j : Fin H => y j :=
    continuous_pi fun j => continuous_apply _
  exact hΦ.comp hw.continuousOn fun y hy j _ => cfOrb_mem_range ha hy j

/-- The sample of a two-sided cylinder along nonnegative times is the sample of the forward
cylinder at the right half. -/
theorem cxtwo_cyl_right (lo : ℤ) {H : ℕ} (Φ : (Fin H → ℂ) → ℂ) (x : ℤ → ℂ) (k : ℕ) :
    cfOrbCyl Φ (cfOrbShift k (cxtwoRight lo x)) = cxstmtCylZ lo Φ (cxstmtShiftZ (k : ℤ) x) := by
  unfold cfOrbCyl cxstmtCylZ cfOrbShift cxtwoRight cxstmtShiftZ
  refine congrArg Φ (funext fun j => congrArg x ?_)
  push_cast
  ring

/-- Paper: master:C (ii), the qualitative clause on the two-sided language system: for
finitely many values and a class `W` of bounded weights, the one-sided qualitative clause gives
the qualitative clause on `X_a^±` (uniform cylinder approximation, then the one-sided clause for
the forward cylinder at the right halves). -/
theorem cxtwo_twoQualZW (ha : (Set.range a).Finite) {W : (ℕ → ℂ) → Prop}
    (hW : ∀ u, W u → Morphic.BoundedSeq u) (hq : CXStmtOrbQualW W a) : CXStmtTwoQualZW W a := by
  intro P hP hPn u hu F hF ε hε
  obtain ⟨B, hB⟩ := hW u hu
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  set ε' : ℝ := ε / (2 * (B + 1)) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨lo, H, Φ, hΦ⟩ := cxtwo_cyl_approx ha hF hε'0
  obtain ⟨X₀, hX₀⟩ := hq P hP hPn u hu (cfOrbCyl Φ) (cxtwo_cyl_continuousOn ha Φ) (ε / 2)
    (by linarith)
  refine ⟨X₀, fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have h1 := hX₀ X hX (cxtwoRight lo x) (cxtwo_right_mem hx lo) m₁ m₂ hm₁ hm₂
  set I := Finset.Icc m₁ m₂
  have hsplit : ∑ n ∈ I, u n * F (cxstmtShiftZ (intEval P n) x) =
      ∑ n ∈ I, u n * cfOrbCyl Φ (cfOrbShift (intEval P n).toNat (cxtwoRight lo x)) +
      ∑ n ∈ I, u n * (F (cxstmtShiftZ (intEval P n) x) -
        cxstmtCylZ lo Φ (cxstmtShiftZ (intEval P n) x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans hm₁ (Finset.mem_Icc.1 hn).1
    rw [cxtwo_cyl_right, cxtwo_intEval_toNat hPn hn1]
    ring
  have herr : ‖∑ n ∈ I, u n * (F (cxstmtShiftZ (intEval P n) x) -
      cxstmtCylZ lo Φ (cxstmtShiftZ (intEval P n) x))‖ ≤ I.card * (B * ε') := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ I, ‖u n * (F (cxstmtShiftZ (intEval P n) x) -
          cxstmtCylZ lo Φ (cxstmtShiftZ (intEval P n) x))‖ ≤ ∑ _n ∈ I, B * ε' := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hB n) (hΦ _ (cxtwo_shiftZ_mem hx _)) (norm_nonneg _) hB0
      _ = I.card * (B * ε') := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (I.card : ℝ) ≤ X := by
    have : I.card ≤ m₂ := by simp only [I, Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast this) hm₂
  have hX0 : 0 ≤ X := le_trans (Nat.cast_nonneg _) hm₂
  have hBε : B * ε' ≤ ε / 2 := by
    rw [hε', mul_div_assoc']
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  rw [hsplit]
  calc ‖∑ n ∈ I, u n * cfOrbCyl Φ (cfOrbShift (intEval P n).toNat (cxtwoRight lo x)) +
        ∑ n ∈ I, u n * (F (cxstmtShiftZ (intEval P n) x) -
          cxstmtCylZ lo Φ (cxstmtShiftZ (intEval P n) x))‖
      ≤ ε / 2 * X + I.card * (B * ε') := (norm_add_le _ _).trans (add_le_add h1 herr)
    _ ≤ ε / 2 * X + X * (ε / 2) := by
        gcongr
    _ = ε * X := by ring

/-! ### The general transfer -/

/-- Paper: master:C (ii), "These assertions include the two-sided language systems and their
continuous factors": for a sequence with finitely many values and a class `W` of bounded
weights, the one-sided power and qualitative clauses give the two-sided and factor clauses. -/
theorem cxtwo_conclW_of (ha : (Set.range a).Finite) {W : (ℕ → ℂ) → Prop}
    (hW : ∀ u, W u → Morphic.BoundedSeq u) (hpow : CXStmtOrbPower a)
    (hq : CXStmtOrbQualW W a) : CXStmtTwoSidedConclW W a :=
  ⟨cxtwo_twoPowerZ hpow, cxtwo_twoQualZW ha hW hq, cxtwo_factorQual (cxtwo_twoQualZW ha hW hq),
    cxtwo_factorPower (cxtwo_twoPowerZ hpow)⟩

/-- The general weights are bounded. -/
theorem cxtwo_genWeight_bounded (u : ℕ → ℂ) (hu : cxstmtGenWeight u) : Morphic.BoundedSeq u :=
  hu.2.1

/-- Möbius and Liouville are bounded by `1`. -/
theorem cxtwo_mlWeight_bounded (u : ℕ → ℂ) (hu : cxstmtMLWeight u) : Morphic.BoundedSeq u := by
  obtain ⟨w, hw, rfl⟩ := hu
  refine ⟨1, fun n => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases hw with rfl | rfl
  · simp only [ArithmeticWeight.value]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp only [ArithmeticWeight.value]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ArithmeticFunction.liouville_apply hn]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Paper: master:C (ii): the one-sided conclusion `CXStmtPartTwoConcl a` (general weights)
gives the two-sided and factor clauses for a finitely-valued `a`. -/
theorem cxtwo_concl_of (ha : (Set.range a).Finite) (h : CXStmtPartTwoConcl a) :
    CXStmtTwoSidedConcl a :=
  cxtwo_conclW_of ha cxtwo_genWeight_bounded h.1 ((cxstmt_orbQual_iff a).1 h.2)

/-- Paper: master:C (ii), full-preperiod readings: the one-sided power clause and the
qualitative clause for Möbius and Liouville give the two-sided and factor clauses (continuous
conclusion for Möbius and Liouville) for a finitely-valued `a`. -/
theorem cxtwo_conclML_of (ha : (Set.range a).Finite)
    (h : CXStmtOrbPower a ∧ CXStmtOrbQualW cxstmtMLWeight a) :
    CXStmtTwoSidedConclW cxstmtMLWeight a :=
  cxtwo_conclW_of ha cxtwo_mlWeight_bounded h.1 h.2

end GelfondSarnak.PisotNumeration
