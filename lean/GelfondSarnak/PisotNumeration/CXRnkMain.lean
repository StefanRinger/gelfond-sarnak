import GelfondSarnak.PisotNumeration.CXRnkSys

/-!
# Case 2 (trace-rank systems) reduced to case 1

Paper, Appendix `pisot.tex`, Theorem `c:finite-state-orbit`, case 2 ("a rank object
satisfying (c:rank-trace), with its terminal cap and copy available to the automaton"; "deletion
of leading zeros [is] allowed"), Theorem `c:finite-state-primes`, and Main Theorem `master:C`
(ii)/(iii) for the trace-rank systems eq:main-trace-ranks.

The rank system is the regular trace-address system `cxrnkSys` (`CXRnkSys.lean`) with costs
`j·G_i = Tr(jcβ^i)` (`i ≥ i₀`, c:rank-trace). Every `v ≥ 0` has an address (the rank object of
`v` with its leading zeros deleted, `crank_rank`), and every address of `v` is the rank object of
`v` up to leading zeros (`cxrnk_objOf_of_address`: the converse of `crank_mem` and
`crank_lead_zero`). An automaton reading the rank digits (leading zeros deleted, either
direction) with the terminal cap and the copy is therefore an automaton on the addresses
(`cxrnk_hyp`), and Theorem `c:trace-address` with the bridge to case 1 (`cxadr_of_hyp`) applies.
Deviation from the paper: the paper's proof unranks at the lower marker (`c:rank-reading`); the
statement is the same.

* `cxrnk_of_rank`: every property of all case-1 sequences in the base `β` holds for every
  trace-rank sequence, with any prescribed value at zero.
* `cxstmt_rankTwo_of : FiniteStateOrbitCase1 → FiniteStateOrbitQualCase1 → CXStmtRankTwo`,
  `cxstmt_rankThree_of : FiniteStatePrimesCase1 → CXStmtRankThree`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {m : ℝ → ℕ}

/-- Reading the image of a word under a letter map. -/
theorem cxrnk_read_map {E F S : Type} (g : E → F) (δ : F → S → S) (s₀ : S) (dir : CReadDir)
    (l : List E) : cxstmtRead (fun e => δ (g e)) s₀ dir l = cxstmtRead δ s₀ dir (l.map g) := by
  cases dir
  · simp [cxstmtRead, List.foldl_map]
  · simp [cxstmtRead, List.foldr_map]

section Sys

variable [Fintype ↥(caps β)]

/-- Paper: c:ranks ("Every nonnegative integer `v` therefore has a unique rank object up to
leading zeros"): every address of `v` in the rank system is the rank object of `v` with leading
zeros deleted, its end vertex carries the terminal cap and its terminal choice is the copy. -/
theorem cxrnk_objOf_of_address (hβ : 1 < β) (hm : ∀ a ∈ caps β, 0 < m a) {v : ℕ}
    {l : List (cxrnkSys β m).E} {y : CXRnkV β} {b : ℤ} (h : (cxrnkSys β m).IsAddress v l y b) :
    ∃ k : ℕ, crankObjOf β m v = (List.replicate k 0 ++ cxrnkDigits l, cxrnkCap y, b.toNat) ∧
      ∀ j ∈ (cxrnkDigits l).head?, j ≠ 0 := by
  obtain ⟨hp, hb, hv⟩ := h
  obtain ⟨p, rfl⟩ : ∃ p, y = some p := by
    cases y with
    | none => exact absurd hb (by simp [cxrnkTerm])
    | some p => exact ⟨p, rfl⟩
  obtain ⟨f, a, hx, hl, hcap, hf⟩ := cxrnk_decode l _ _ hp (by simp)
  simp only [cxrnkStart, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  have hf' := hf rfl
  have hb' : 0 ≤ b ∧ b < m p.2 := by simpa [cxrnkTerm] using hb
  rw [cxrnk_pathValue] at hv
  generalize cxrnkDigits l = w at hl hcap hf' hv ⊢
  have hcap' : (p.2 : ℝ) = capAfter β 1 w := hcap
  have hbn : b.toNat < m (capAfter β 1 w) := by rw [← hcap']; omega
  have hget := cxrnk_get_of_legal (m := m) w 1 b.toNat hl hbn
  have hval : v = b.toNat + crankRankW β m w := by omega
  have hlen : w.length ≤ v := by
    rw [hval]
    rcases w with _ | ⟨j, w''⟩
    · simp
    · exact cxrnk_len_le hβ hm w'' (hf' j rfl) _
  rw [← hval] at hget
  have hpad := cxrnk_pad hβ hget (v + 1 - w.length)
  rw [show w.length + (v + 1 - w.length) = v + 1 by omega, crank_objOf_get hβ hm v] at hpad
  refine ⟨v + 1 - w.length, ?_, hf'⟩
  rw [Option.some.inj hpad]
  simp [cxrnkCap, hcap']

/-- Paper: c:finite-state-orbit, case 2, as case 3: the hypotheses of `c:trace-address` for
the rank system and the automaton reading the rank digits (leading zeros deleted, either
direction) with the terminal cap and the copy. -/
theorem cxrnk_hyp (hβ : 1 < β) (hm : ∀ a ∈ caps β, 0 < m a) (c : Fld β)
    {hI : Fact (IsIntegral ℤ β)} (htr : @CRankTrace β hI m c) {S : Type}
    (δ : Fin (⌊β⌋₊ + 1) → S → S) (s₀ : S) (dir : CReadDir) (o : S → ℝ → ℕ → ℂ) :
    CXStmtAdrHyp β (cxrnkSys β m) s₀ (fun e => δ e.2) dir
      (fun s y b => o s (cxrnkCap y) b.toNat) (cxstmtRankSeq β m δ s₀ dir o) := by
  refine ⟨?_, fun v => ?_, fun v l y b h => ?_⟩
  · -- (c:address-trace): `j·G_i = Tr(jcβ^i)`
    obtain ⟨i₀, hG⟩ := htr
    refine ⟨i₀, fun e => (((e.2 : ℕ) : Fld β)) * c, fun e i hi => ?_⟩
    have hG' : (crankG β m i : ℚ) = Algebra.trace ℚ (Fld β) (c * gen β ^ i) := by
      exact_mod_cast hG i hi
    have htrc : Algebra.trace ℚ (Fld β) (((e.2 : ℕ) : Fld β) * c * gen β ^ i) =
        ((e.2 : ℕ) : ℚ) * Algebra.trace ℚ (Fld β) (c * gen β ^ i) := by
      rw [mul_assoc, ← nsmul_eq_mul ((e.2 : ℕ)) (c * gen β ^ i), map_nsmul, nsmul_eq_mul]
    show (((((e.2 : ℕ) : ℤ) * (crankG β m i : ℤ) : ℤ)) : ℚ) = _
    rw [htrc, ← hG']
    push_cast
    ring
  · -- every `v` has an address: the rank object of `v` without its leading zeros
    have hget := crank_objOf_get hβ hm v
    obtain ⟨-, hleg, hcap, hcopy⟩ := crank_mem (v + 1) 1 _ (List.mem_of_getElem? hget)
    have hrank := crank_rank (v + 1) 1 v _ hget
    obtain ⟨k, w', hw, hw'⟩ := cxrnk_split_zeros (crankObjOf β m v).1
    rw [hw] at hleg hcap hrank
    rw [legalFrom_append, cxrnk_capAfter_zeros hβ] at hleg
    rw [capAfter_append, cxrnk_capAfter_zeros hβ] at hcap
    rw [cxrnk_rankW_zeros] at hrank
    obtain ⟨p, hp, hpc⟩ := cxrnk_isPath_of_legal (m := m) hβ w' false ⟨1, one_mem_caps β⟩
      hleg.2 (fun _ => hw')
    refine ⟨cxrnkPath β (cxrnkStart β) w', some p, ((crankObjOf β m v).2.2 : ℤ), hp, ?_, ?_⟩
    · have h1 : (p.2 : ℝ) = (crankObjOf β m v).2.1 := by rw [hpc, hcap]
      simp only [cxrnkTerm, Finset.mem_Ico]
      rw [h1]
      exact ⟨by positivity, by exact_mod_cast hcopy⟩
    · rw [cxrnk_pathValue, cxrnk_digits_path _ _
        (cxrnk_digit_le hβ w' 1 one_pos le_rfl hleg.2)]
      exact_mod_cast hrank
  · -- every address of `v` gives `a(v)`
    obtain ⟨k, hobj, hf⟩ := cxrnk_objOf_of_address hβ hm h
    have hq : ∀ j ∈ cxrnkDigits l, j ≤ ⌊β⌋₊ := by
      intro j hj
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hj
      exact Nat.lt_succ_iff.1 e.2.2
    simp only [cxstmtRankSeq, cxstmtRankWord, hobj]
    rw [cxrnk_dropWhile ⌊β⌋₊ _ hf hq k, cxrnk_letters, ← cxrnk_read_map]

end Sys

/-- Paper: c:finite-state-orbit, case 2, reduced by c:trace-address to case 1 with
`c = 1/m`: every property of all case-1 sequences in a nonintegral Pisot base `β` holds for
every trace-rank sequence (c:rank-trace), with any prescribed value at zero. -/
theorem cxrnk_of_rank {Pred : (ℕ → ℂ) → Prop} (hβ : IsPisot β) (hnint : ∀ n : ℤ, (n : ℝ) ≠ β)
    (hP : CXRedAllCase1 β Pred) (hm : ∀ a ∈ caps β, 0 < m a) (c : Fld β)
    {hI : Fact (IsIntegral ℤ β)} (htr : @CRankTrace β hI m c) {S : Type} [Fintype S]
    [DecidableEq S] (δ : Fin (⌊β⌋₊ + 1) → S → S) (s₀ : S) (dir : CReadDir)
    (o : S → ℝ → ℕ → ℂ) (z : Option ℂ) :
    Pred (cxstmtPrescribe (cxstmtRankSeq β m δ s₀ dir o) z) := by
  have : Fintype ↥(caps β) := (caps_finite hβ).fintype
  exact cxadr_of_hyp hβ (fun n h => hnint n h.symm) hP (cxrnk_hyp hβ.2.1 hm c htr δ s₀ dir o) z

/-- Paper: master:C (ii) and c:finite-state-orbit, case 2: the trace-rank systems
eq:main-trace-ranks satisfy the power estimate and the qualitative clause, from case 1. -/
theorem cxstmt_rankTwo_of (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1) :
    CXStmtRankTwo := by
  rintro a N ⟨β, hβ, hnint, -, m, hm, c, -, htr, S, _, _, δ, s₀, dir, o, z, rfl⟩
  exact cxrnk_of_rank hβ hnint (cxred_allCase1_partTwo hβ (fun n h => hnint n h.symm) h1 h1q)
    hm c htr δ s₀ dir o z

/-- Paper: master:C (iii) and c:finite-state-primes for the trace-rank systems, from case 1. -/
theorem cxstmt_rankThree_of (h3 : FiniteStatePrimesCase1) : CXStmtRankThree := by
  rintro a N ⟨β, hβ, hnint, rfl, m, hm, c, -, htr, S, _, _, δ, s₀, dir, o, z, rfl⟩
  exact cxrnk_of_rank hβ hnint (cxred_allCase1_partThree hβ (fun n h => hnint n h.symm) h3)
    hm c htr δ s₀ dir o z

end GelfondSarnak.PisotNumeration
