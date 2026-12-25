import GelfondSarnak.PisotOrbits.Statements
import GelfondSarnak.PisotNumeration.CXMorPrune
import GelfondSarnak.Pisot.TraceForm

/-!
# The trace criterion on the reachable letters

Paper, Theorem `c:trace-address` ("In particular" clause and its proof) and Corollary
`c:pisot-morphic`: the criterion `M^{i₀}f(M)u = 0` on the reachable letters

* is the recurrence of `f` for the reachable output lengths beyond `i₀`
  (`ccrit_iff_recurrence`);
* can be tested with `i₀ ≤` the number of reachable letters (`cTraceCriterionBound_holds`,
  "The kernels of powers of `M` stabilize by the reachable alphabet dimension");
* is equivalent, for the minimal polynomial of a Pisot number, to exact eventual traces of the
  reachable output lengths (`cTraceCriterionTrace_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Polynomial Module

open Classical

variable (P : Morphic.MorphicPresentation)

/-! ### The restricted incidence matrix -/

/-- The incidence matrix acts on reachable letters as on all letters. -/
theorem creach_mulVec (g : P.Letter → ℤ) (b : CReach P) :
    (creachInc P).mulVec (fun c => g c.1) b = (P.incidence.mulVec g) b.1 := by
  simp only [Matrix.mulVec, dotProduct, creachInc]
  rw [← Fintype.sum_subtype_add_sum_subtype (cxstmtMorReachable P)
    (fun c => P.incidence b.1 c * g c)]
  have h0 : ∑ c : {c // ¬ cxstmtMorReachable P c}, P.incidence b.1 c.1 * g c.1 = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc : c.1 ∉ P.subst b.1 := fun hm => c.2 (cxmor_reach_subst P b.2 hm)
    simp [Morphic.MorphicPresentation.incidence, List.count_eq_zero_of_not_mem hc]
  rw [h0, add_zero]

/-- Powers of the restricted incidence matrix act as powers of the full one. -/
theorem creach_pow_mulVec (i : ℕ) (g : P.Letter → ℤ) :
    ((creachInc P) ^ i).mulVec (fun c => g c.1) =
      fun b : CReach P => ((P.incidence ^ i).mulVec g) b.1 := by
  induction i with
  | zero => funext b; simp
  | succ i ih =>
    funext b
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, creach_mulVec, pow_succ',
      ← Matrix.mulVec_mulVec]

/-- `M^i u` on the reachable letters is the vector of output lengths `|πτ^i(b)|`. -/
theorem creach_pow_len (i : ℕ) :
    ((creachInc P) ^ i).mulVec (creachLen P) = fun b : CReach P => P.tileLen i b.1 := by
  rw [show creachLen P = fun b : CReach P => P.tileLen 0 b.1 from rfl, creach_pow_mulVec,
    ← Morphic.MorphicPresentation.tileLen_eq_pow_mulVec]

/-- Expansion of `A^i f(A) v` as `∑_k f_k A^{i+k} v`. -/
theorem cmat_pow_aeval_mulVec {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (f : Polynomial ℤ) (i : ℕ) (v : n → ℤ) :
    (A ^ i * aeval A f).mulVec v =
      ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • (A ^ (i + k)).mulVec v := by
  rw [aeval_eq_sum_range, Finset.mul_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, Matrix.smul_mulVec, ← pow_add]

/-- The recurrence sum `∑_k f_k |πτ^{i+k}(b)|`. -/
def crecSum (f : Polynomial ℤ) (i : ℕ) (b : P.Letter) : ℤ :=
  ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * P.tileLen (i + k) b

/-- `M^i f(M) u` on the reachable letters is the recurrence sum. -/
theorem creach_crit_apply (f : Polynomial ℤ) (i : ℕ) (b : CReach P) :
    ((creachInc P) ^ i * aeval (creachInc P) f).mulVec (creachLen P) b = crecSum P f i b.1 := by
  rw [cmat_pow_aeval_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [creach_pow_len, Pi.smul_apply, smul_eq_mul]

/-- The criterion at `i₀` is the recurrence at `i₀` on the reachable letters. -/
theorem ccrit_iff (f : Polynomial ℤ) (i0 : ℕ) :
    CTraceCriterion P f i0 ↔ ∀ b : P.Letter, cxstmtMorReachable P b → crecSum P f i0 b = 0 := by
  classical
  constructor
  · intro h b hb
    have := congrFun h ⟨b, hb⟩
    rwa [creach_crit_apply] at this
  · intro h
    funext b
    exact (creach_crit_apply P f i0 b).trans (h b.1 b.2)

/-- The criterion propagates to all larger indices. -/
theorem ccrit_mono (f : Polynomial ℤ) {i0 i : ℕ} (hi : i0 ≤ i) (h : CTraceCriterion P f i0) :
    CTraceCriterion P f i := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold CTraceCriterion at h ⊢
  rw [add_comm i0 r, pow_add, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_zero]

/-- Paper: proof of c:trace-address: the criterion is the recurrence of `f` for every
reachable scalar length sequence beyond `i₀`. -/
theorem ccrit_iff_recurrence (f : Polynomial ℤ) (i0 : ℕ) :
    CTraceCriterion P f i0 ↔
      ∀ b : P.Letter, cxstmtMorReachable P b → ∀ i, i0 ≤ i → crecSum P f i b = 0 :=
  ⟨fun h b hb i hi => (ccrit_iff P f i).1 (ccrit_mono P f hi h) b hb,
    fun h => (ccrit_iff P f i0).2 fun b hb => h b hb i0 le_rfl⟩

/-! ### The bound for `i₀` -/

/-- Over `ℤ`, a vector is killed by `A^m` exactly when its image over `ℚ` is. -/
theorem cmat_pow_mulVec_eq_zero_iff {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (m : ℕ) (w : n → ℤ) :
    (A ^ m).mulVec w = 0 ↔
      (fun j => (w j : ℚ)) ∈ LinearMap.ker ((Matrix.toLin' (A.map (Int.cast : ℤ → ℚ))) ^ m) := by
  rw [LinearMap.mem_ker, ← Matrix.toLin'_pow, Matrix.toLin'_apply]
  have hmap : (A.map (Int.cast : ℤ → ℚ)) ^ m = (A ^ m).map (Int.castRingHom ℚ) := by
    rw [← RingHom.mapMatrix_apply, map_pow]; rfl
  rw [hmap]
  constructor
  · intro h
    funext j
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (A ^ m) w j
    rw [h] at this
    simpa [Function.comp_def] using this.symm
  · intro h
    funext j
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (A ^ m) w j
    have h2 : (((A ^ m).map (Int.castRingHom ℚ)).mulVec (Int.castRingHom ℚ ∘ w)) j = 0 := by
      have := congrFun h j
      simpa [Function.comp_def] using this
    rw [h2, eq_intCast] at this
    exact_mod_cast this

/-- Kernels of powers of an integer matrix stabilize at the dimension. -/
theorem cmat_pow_ker_stable {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (m : ℕ) (w : n → ℤ) (hm : (A ^ m).mulVec w = 0) : (A ^ (Fintype.card n)).mulVec w = 0 := by
  rcases le_or_gt m (Fintype.card n) with h | h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    rw [hr, add_comm m r, pow_add, ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_zero]
  · rw [cmat_pow_mulVec_eq_zero_iff] at hm ⊢
    have hfr : finrank ℚ (n → ℚ) = Fintype.card n := Module.finrank_fintype_fun_eq_card ℚ
    have := Module.End.ker_pow_eq_ker_pow_finrank_of_le
      (f := Matrix.toLin' (A.map (Int.cast : ℤ → ℚ))) (m := m) (by rw [hfr]; exact h.le)
    rw [this, hfr] at hm
    exact hm

/-- Paper: c:trace-address ("If such an `i₀` exists, it can be chosen no larger than the
number of reachable letters"), c:pisot-morphic ("The finite test need only try `i₀` up to the
number of reachable letters"). -/
theorem cTraceCriterionBound_holds : CTraceCriterionBoundStatement := by
  intro P f
  classical
  constructor
  · rintro ⟨i0, h⟩
    refine ⟨Fintype.card (CReach P), (Nat.card_eq_fintype_card).ge, ?_⟩
    unfold CTraceCriterion at h ⊢
    rw [← Matrix.mulVec_mulVec] at h ⊢
    convert cmat_pow_ker_stable (creachInc P) i0 _ h
  · rintro ⟨i0, -, h⟩
    exact ⟨i0, h⟩

/-! ### Criterion and exact traces -/

/-- Paper: proof of c:trace-address: for a Pisot number with minimal polynomial `f`, the
criterion on the reachable letters is equivalent to exact eventual traces of the reachable
output lengths. -/
theorem cTraceCriterionTrace_holds : CTraceCriterionTraceStatement := by
  intro P β hP
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  constructor
  · rintro ⟨i0, h⟩
    rw [ccrit_iff_recurrence] at h
    have hc : ∀ b : P.Letter, ∃ c : Fld β, cxstmtMorReachable P b → ∀ i, i0 ≤ i →
        (((P.tile i b).length : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (c * gen β ^ i) := by
      intro b
      by_cases hb : cxstmtMorReachable P b
      · obtain ⟨c, hc⟩ := exists_trace_coeff hβ0 (fun i => ((P.tile i b).length : ℚ)) i0
          (fun i hi => by
            have := h b hb i hi
            unfold crecSum Morphic.MorphicPresentation.tileLen at this
            exact_mod_cast this)
        exact ⟨c, fun _ i hi => by push_cast; exact hc i hi⟩
      · exact ⟨0, fun h' => absurd h' hb⟩
    choose c hc using hc
    exact ⟨i0, c, fun b hb i hi => hc b hb i hi⟩
  · rintro ⟨i0, c, hc⟩
    refine ⟨i0, (ccrit_iff_recurrence P _ i0).2 fun b hb i hi => ?_⟩
    have h1 := trace_recurrence (β := β) (c b) i
    have h2 : ∀ k ∈ Finset.range ((minpoly ℤ β).natDegree + 1),
        ((minpoly ℤ β).coeff k : ℚ) * Algebra.trace ℚ (Fld β) (c b * gen β ^ (i + k)) =
          (((minpoly ℤ β).coeff k * P.tileLen (i + k) b : ℤ) : ℚ) := by
      intro k _
      rw [← hc b hb (i + k) (by omega)]
      simp [Morphic.MorphicPresentation.tileLen]
    rw [Finset.sum_congr rfl h2] at h1
    unfold crecSum
    exact_mod_cast h1

end GelfondSarnak.PisotOrbits
