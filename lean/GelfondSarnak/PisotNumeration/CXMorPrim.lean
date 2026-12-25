import GelfondSarnak.PisotNumeration.CXMorPrune

/-!
# Primitive morphic words, prime limits

Paper, Appendix `pisot.tex`, Corollary `c:pisot-morphic`: "If `τ` is primitive, including for
the possibly erasing word morphism `π` above, it also has the prime limits in Theorem
`c:finite-state-primes`", with Lemma `c:primitive-means` ("Primitive progression means").

The morphic word `w = π σ^∞(a_*)` is the image under the output morphism `π` of the source
fixed point `σ^∞(a_*)` (`cxmorSrc`, defined also for erasing substitutions: the source iterates
have unbounded lengths because their outputs do, `cxmor_exists_iter_gt`). The source fixed point
is a one-sided point of the substitution subshift (`cxmor_subshift`), `w` is its image
(`cxmor_isOutput`), and `π` is not empty on every letter (`cxmor_out_ne`). So for a primitive
substitution Lemma `c:primitive-means` (`cxstmt_prmMeans_holds`, from
`primitive_progression_means`) gives the progression means of every cylinder (`cxmor_means`),
and the prime limits follow from case 1 through Theorem `c:trace-address` (`cxmor_of_trace`).

* `cxstmt_morThree_of : FiniteStatePrimesCase1 → CXStmtMorThree`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Filter

variable (P : Morphic.MorphicPresentation)

/-! ### The source fixed point -/

theorem cxmor_flatMap_length_le {α γ : Type} (f : α → List γ) (B : ℕ)
    (hB : ∀ x, (f x).length ≤ B) (l : List α) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hB a
    omega

/-- The source iterates `σ^k(a_*)` have unbounded lengths (the substitution may erase). -/
theorem cxmor_exists_iter_gt (n : ℕ) : ∃ k, n < (P.iter k).length := by
  by_contra h
  push Not at h
  set B := Finset.univ.sup fun a => (P.out a).length
  have hB : ∀ a, (P.out a).length ≤ B := fun a =>
    Finset.le_sup (f := fun a => (P.out a).length) (Finset.mem_univ a)
  obtain ⟨k, hk⟩ := P.exists_outWord_length_gt (n * B)
  have h1 : (P.outWord k).length ≤ (P.iter k).length * B :=
    cxmor_flatMap_length_le P.out B hB (P.iter k)
  have h2 : (P.iter k).length * B ≤ n * B := Nat.mul_le_mul_right B (h k)
  omega

/-- The source fixed point `σ^∞(a_*)`. -/
def cxmorSrc (n : ℕ) : P.Letter :=
  (P.iter (Nat.find (cxmor_exists_iter_gt P n))).getD n P.start

theorem cxmorSrc_eq {n k : ℕ} (hk : n < (P.iter k).length) :
    cxmorSrc P n = (P.iter k).getD n P.start := by
  unfold cxmorSrc
  set k₀ := Nat.find (cxmor_exists_iter_gt P n)
  have h₀ : n < (P.iter k₀).length := Nat.find_spec (cxmor_exists_iter_gt P n)
  rcases le_total k₀ k with hle | hle
  · obtain ⟨t, ht⟩ := P.iter_prefix hle
    rw [← ht, List.getD_append _ _ _ _ h₀]
  · obtain ⟨t, ht⟩ := P.iter_prefix hle
    rw [← ht, List.getD_append _ _ _ _ hk]

theorem cxmor_factor_eq {i m k : ℕ} (h : i + m ≤ (P.iter k).length) :
    cprimFactor (cxmorSrc P) i m = ((P.iter k).drop i).take m := by
  apply List.ext_getElem
  · simp only [cprimFactor, List.length_map, List.length_range, List.length_take,
      List.length_drop]
    omega
  · intro j h1 h2
    simp only [cprimFactor, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    have hj : i + j < (P.iter k).length := by
      simp only [cprimFactor, List.length_map, List.length_range] at h1
      omega
    rw [cxmorSrc_eq P hj, List.getD_eq_getElem _ _ hj]

/-- The source fixed point is a point of the substitution subshift. -/
theorem cxmor_subshift : CPrimSubshift P.subst (cxmorSrc P) := by
  intro i m
  obtain ⟨k, hk⟩ := cxmor_exists_iter_gt P (i + m)
  refine ⟨k, P.start, ?_⟩
  rw [cxmor_factor_eq P hk.le]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- The morphic word is the output of the source fixed point. -/
theorem cxmor_isOutput : CPrimIsOutput P.out (cxmorSrc P) P.word := by
  intro m i hi
  obtain ⟨k, hk⟩ := cxmor_exists_iter_gt P m
  have hpre : cprimOutPrefix P.out (cxmorSrc P) m <+: P.outWord k := by
    unfold cprimOutPrefix
    rw [cxmor_factor_eq P (by simpa using hk.le), List.drop_zero]
    unfold Morphic.MorphicPresentation.outWord
    conv_rhs => rw [← List.take_append_drop m (P.iter k)]
    rw [List.flatMap_append]
    exact List.prefix_append _ _
  have hi' : i < (P.outWord k).length := lt_of_lt_of_le hi hpre.length_le
  rw [P.word_eq_getD hi', List.getD_eq_getElem _ _ hi']
  exact (hpre.getElem hi).symm

/-- The output morphism is not empty on every letter. -/
theorem cxmor_out_ne : ∃ l, P.out l ≠ [] := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := P.exists_outWord_length_gt 0
  have h0 : P.outWord k = [] := by
    unfold Morphic.MorphicPresentation.outWord
    simp [h]
  rw [h0] at hk
  simp at hk

/-- Paper: c:pisot-morphic with c:primitive-means: for a primitive substitution every cylinder
of the morphic word has progression means. -/
theorem cxmor_means (hprim : P.Primitive) :
    ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl P.word Φ) M r :=
  fun h Φ M hM r => cxstmt_prmMeans_holds P.word P.Letter P.subst hprim P.out (cxmor_out_ne P)
    (cxmorSrc P) (cxmor_subshift P) (cxmor_isOutput P) h Φ M hM r

/-- Paper: c:pisot-morphic ("If `τ` is primitive [...] it also has the prime limits in
Theorem c:finite-state-primes"): for a primitive morphic word with exact eventual traces on the
reachable letters in a nonintegral Pisot number, the progression means exist and the prime
limits hold, from case 1 of c:finite-state-primes. -/
theorem cxstmt_morThree_of (h3 : FiniteStatePrimesCase1) : CXStmtMorThree := by
  rintro a N ⟨P, β, hβ, hnint, rfl, htr, hprim, rfl⟩
  exact ⟨cxmor_means P hprim, cxmor_of_trace P hβ hnint
    (cxred_allCase1_partThree hβ (fun n h => hnint n h.symm) h3) htr⟩

end GelfondSarnak.PisotNumeration
