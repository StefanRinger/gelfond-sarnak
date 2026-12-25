import GelfondSarnak.PisotNumeration.CXStmtMaster
import GelfondSarnak.Pisot.ParamCount
import GelfondSarnak.PisotNumeration.CRankObj
import GelfondSarnak.PisotNumeration.CNegSAlg
import GelfondSarnak.PisotNumeration.CQuadRem

/-!
# The sequences of the systems have finitely many values

Paper, Main Theorem `master:C` (ii): the sequences are finite-state outputs ("a fixed
finite-state output"), so the one-sided and the two-sided orbit closures are compact ("either
compact system", appendix `pisot-laws.tex`, two-sided paragraph). This is what the uniform
cylinder approximation on `X_a^±` needs (`CXTwoApprox.lean`).

* `cxtwo_range_digits`, `cxtwo_range_addr`, `cxtwo_range_ost`, `cxtwo_range_quad`,
  `cxtwo_range_morphic`: the output takes values in a finite set (the outputs of the finitely
  many states, end vertices and terminal choices; the output alphabet of the morphism).
* `cxtwo_range_rank`: the terminal cap lies in the finite set of reachable caps (`caps_finite`)
  and the copy is below the multiplicity of the cap (`crank_mem`).
* `cxtwo_entry_finite`, `cxtwo_range_pre`: Lemma `c:preperiod-entry`, "The entry states `C(v)`
  belong to a fixed finite set" (the periodic greedy remainders of nonnegative integers are
  algebraic integers of `ℚ(β)` with bounded conjugates); hence the finite-preperiod readings
  have finitely many values.
* `cxtwo_range_sysTwo`: every sequence of `CXStmtSysTwo` has finitely many values.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-- A prescribed value at zero keeps the value set finite. -/
theorem cxtwo_range_prescribe {a : ℕ → ℂ} (ha : (Set.range a).Finite) (z : Option ℂ) :
    (Set.range (cxstmtPrescribe a z)).Finite := by
  refine (ha.insert (z.getD (a 0))).subset ?_
  rintro _ ⟨v, rfl⟩
  unfold cxstmtPrescribe
  split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨v, rfl⟩

/-- A sequence with values in a finite set has finitely many values. -/
theorem cxtwo_range_of_mem {a : ℕ → ℂ} {T : Set ℂ} (hT : T.Finite) (h : ∀ v, a v ∈ T) :
    (Set.range a).Finite :=
  hT.subset (by rintro _ ⟨v, rfl⟩; exact h v)

/-- Positive genuine digits: finitely many values. -/
theorem cxtwo_range_digits {a : ℕ → ℂ} {N : ℕ} (h : CXStmtIsDigits a N) :
    (Set.range a).Finite := by
  obtain ⟨β, -, -, -, c, -, S, _, _, A, o, dir, z, rfl⟩ := h
  refine cxtwo_range_of_mem ((Set.finite_range o).insert (z.getD (o A.initial))) fun v => ?_
  unfold creadSeq creadOutput
  split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨_, rfl⟩

/-- Regular trace-address systems: finitely many values (states, end vertices and terminal
choices are finite). -/
theorem cxtwo_range_addr {a : ℕ → ℂ} {N : ℕ} (h : CXStmtIsAddr a N) : (Set.range a).Finite := by
  obtain ⟨β, -, -, -, L, A, S, _, _, s₀, δ, dir, out, a', z, hyp, rfl⟩ := h
  refine cxtwo_range_prescribe ?_ z
  have hT : (⋃ s : S, ⋃ y : A.V, (out s y) '' (↑(A.term y) : Set ℤ)).Finite :=
    Set.finite_iUnion fun s => Set.finite_iUnion fun y => (A.term y).finite_toSet.image _
  refine cxtwo_range_of_mem hT fun v => ?_
  obtain ⟨l, y, b, hadr⟩ := hyp.2.1 v
  rw [← hyp.2.2 v l y b hadr]
  exact Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨y, ⟨b, hadr.2.1, rfl⟩⟩⟩

/-- Trace-rank systems: finitely many values (reachable caps are finite, copies are below the
multiplicity). -/
theorem cxtwo_range_rank {a : ℕ → ℂ} {N : ℕ} (h : CXStmtIsRank a N) : (Set.range a).Finite := by
  obtain ⟨β, hβ, -, -, m, hm, c, -, -, S, _, _, δ, s₀, dir, o, z, rfl⟩ := h
  have : Fact (IsIntegral ℤ β) := ⟨hβ.1⟩
  refine cxtwo_range_prescribe ?_ z
  have hT : (⋃ s : S, ⋃ cap ∈ caps β, (o s cap) '' Set.Iio (m cap)).Finite :=
    Set.finite_iUnion fun s => (caps_finite hβ).biUnion fun cap _ => (Set.finite_Iio _).image _
  refine cxtwo_range_of_mem hT fun v => ?_
  have hmem := List.mem_of_getElem? (crank_objOf_get hβ.2.1 hm v)
  obtain ⟨-, hleg, hcap, hcopy⟩ := crank_mem _ _ _ hmem
  have hcaps : (crankObjOf β m v).2.1 ∈ caps β := ⟨_, hleg, hcap.symm⟩
  exact Set.mem_iUnion.2 ⟨_, Set.mem_iUnion₂.2 ⟨_, hcaps, ⟨_, hcopy, rfl⟩⟩⟩

/-- Eventually periodic Ostrowski systems: finitely many values. -/
theorem cxtwo_range_ost {a : ℕ → ℂ} (h : CXStmtIsOst a) : (Set.range a).Finite := by
  obtain ⟨p, A, -, -, S, _, _, δ, s₀, dir, o, z, rfl⟩ := h
  exact cxtwo_range_prescribe (cxtwo_range_of_mem (Set.finite_range o) fun v => ⟨_, rfl⟩) z

/-- Complete finite quadratic-unit expansions: finitely many values. -/
theorem cxtwo_range_quad {a : ℕ → ℂ} (h : CXStmtIsQuad a) : (Set.range a).Finite := by
  obtain ⟨q, S, _, _, δ, s₀, dir, o, z, rfl⟩ := h
  exact cxtwo_range_prescribe (cxtwo_range_of_mem (Set.finite_range o) fun v => ⟨_, rfl⟩) z

/-- Morphic words: the values lie in the finite output alphabet. -/
theorem cxtwo_range_morphic {a : ℕ → ℂ} {N : ℕ} (h : CXStmtIsMorphic a N) :
    (Set.range a).Finite := by
  obtain ⟨P, β, -, -, -, -, rfl⟩ := h
  exact cxtwo_range_of_mem P.outputAlphabet.finite_toSet fun v => P.word_mem_outputAlphabet v

/-- Every sequence of part (ii) with the general weights has finitely many values. -/
theorem cxtwo_range_sysTwo {a : ℕ → ℂ} (h : CXStmtSysTwo a) : (Set.range a).Finite := by
  rcases h with ⟨N, h⟩ | ⟨N, h⟩ | ⟨N, h⟩ | h | h | ⟨N, h⟩
  · exact cxtwo_range_digits h
  · exact cxtwo_range_addr h
  · exact cxtwo_range_rank h
  · exact cxtwo_range_ost h
  · exact cxtwo_range_quad h
  · exact cxtwo_range_morphic h

/-! ### Entry states (Lemma `c:preperiod-entry`) -/

section Entry

variable {β : ℝ}

/-- The periodic greedy remainders `r_{−J}(v)` of nonnegative integers. -/
def cxtwoPerRem (β : ℝ) : Set ℝ :=
  {x | ∃ v J : ℕ, x = ccharRemNeg β (v : ℝ) J ∧ ∃ p : ℕ, 0 < p ∧ (betaMap β)^[p] x = x}

theorem cxtwo_remNeg_mem (hβ : 1 < β) (v J : ℕ) :
    0 ≤ ccharRemNeg β (v : ℝ) J ∧ ccharRemNeg β (v : ℝ) J < 1 := by
  have h := cqRem_mem hβ (Nat.cast_nonneg (α := ℝ) v) (-(J : ℤ))
  rwa [cqRem_neg_eq hβ (Nat.cast_nonneg v)] at h

variable [Fact (IsIntegral ℤ β)]

/-- Paper: c:preperiod-entry ("The entry states `C(v)` belong to a fixed finite set"): the
periodic remainders of nonnegative integers are algebraic integers of `ℚ(β)` with bounded
conjugates, hence finitely many. -/
theorem cxtwo_perRem_finite (hP : IsPisot β) (hd : 2 ≤ dimP β) : (cxtwoPerRem β).Finite := by
  have hβ : 1 < β := hP.2.1
  have hρ := csep_rho_lt_one hP hd
  set C : ℝ := 1 + ⌊β⌋₊ / (1 - csampRho β) with hC
  refine ((finite_integral_bounded (β := β) C).image (fun u : Fld β => (u : ℝ))).subset ?_
  rintro x ⟨v, J, rfl, p, hp, hper⟩
  refine ⟨cnegSRemE (v : ℤ) J, ⟨cnegS_remE_integral _ _, fun σ => ?_⟩, ?_⟩
  · by_cases hσ : σ = realEmb β
    · rw [hσ, realEmb_apply, Complex.norm_real, Real.norm_eq_abs,
        cnegS_remE_coe hβ (Int.natCast_nonneg v)]
      have hm := cxtwo_remNeg_mem hβ v J
      rw [Int.cast_natCast, abs_of_nonneg hm.1]
      have : 0 ≤ ⌊β⌋₊ / (1 - csampRho β) := div_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith [hm.2]
    · have hs := norm_emb_gen_lt_one hP σ hσ
      have hle := csep_le_rho hσ
      have h1 := cnegS_remE_periodic_conj hβ (Int.natCast_nonneg v) hp
        (by simpa using hper) σ hs
      have h2 : ⌊β⌋₊ / (1 - ‖σ (gen β)‖) ≤ ⌊β⌋₊ / (1 - csampRho β) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
      linarith
  · simp [cnegS_remE_coe hβ (Int.natCast_nonneg v)]

/-- The entry state of a nonnegative integer is a periodic remainder. -/
theorem cxtwo_entry_mem (hP : IsPisot β) (hd : 2 ≤ dimP β) (v : ℕ) :
    ccharEntryState β (v : ℝ) ∈ cxtwoPerRem β := by
  have hne : {j : ℕ | ∃ p : ℕ, 0 < p ∧
      (betaMap β)^[p] (ccharRemNeg β (v : ℝ) j) = ccharRemNeg β (v : ℝ) j}.Nonempty := by
    obtain ⟨j, p, hp, h⟩ := cnegS_exists_periodic hP hd (v := (v : ℤ)) (Int.natCast_nonneg v)
    exact ⟨j, p, hp, by simpa using h⟩
  exact ⟨v, _, rfl, Nat.sInf_mem hne⟩

end Entry

/-- Paper: c:preperiod-entry: the entry states of the nonnegative integers form a finite
set. -/
theorem cxtwo_entry_finite {β : ℝ} (hP : IsPisot β) (hnint : ∀ m : ℤ, β ≠ m) :
    (Set.range fun v : ℕ => ccharEntryState β (v : ℝ)).Finite := by
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hd : 2 ≤ dimP β := two_le_dimP fun n h => hnint n h.symm
  refine (cxtwo_perRem_finite hP hd).subset ?_
  rintro _ ⟨v, rfl⟩
  exact cxtwo_entry_mem hP hd v

/-- Finite-preperiod readings with the entry state as a terminal symbol: finitely many
values. -/
theorem cxtwo_range_pre {a : ℕ → ℂ} (h : CXStmtIsPre a) : (Set.range a).Finite := by
  obtain ⟨β, hP, hnint, S, _, _, δ, s₀, dir, o, z, rfl⟩ := h
  refine cxtwo_range_prescribe ?_ z
  have hE := cxtwo_entry_finite hP hnint
  have hT : (⋃ s : S, (o s) '' Set.range fun v : ℕ => ccharEntryState β (v : ℝ)).Finite :=
    Set.finite_iUnion fun s => hE.image _
  refine cxtwo_range_of_mem hT fun v => ?_
  exact Set.mem_iUnion.2 ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩⟩

end GelfondSarnak.PisotNumeration
