import GelfondSarnak.PisotOrbits.PisotMorphic
import GelfondSarnak.Morphic.ActiveTiles
import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Irreducible Pisot substitutions are primitive (Paper, Corollary `c:pisot-morphic`)

Paper, Corollary `c:pisot-morphic`: "It applies to every irreducible Pisot substitution [...]".
For a morphic presentation whose incidence matrix `M` has a characteristic polynomial `χ` that is
irreducible over `ℚ` and has a nonintegral Pisot root `β`:

* `cirr_charpoly_eq_minpoly`: `χ = minpoly ℤ β`;
* `cirr_strongly_connected`: the letter graph is strongly connected; otherwise `M` is block
  triangular for the set of letters reachable from one letter, and `χ` is the product of the
  two block polynomials (`Matrix.BlockTriangular.charpoly`), both of positive degree;
* `cirr_primitive`: `M` is primitive. Let `S` be the set of lengths of closed walks at one letter
  `a₀` and `g` its gcd. If `g = 1`, all large lengths are in `S`
  (`Nat.exists_mem_span_nat_finset_of_ge`), and walks through `a₀` reach every letter from every
  letter in one common number of steps. If `g ≥ 2`, the walk length from `a₀` modulo `g` is a
  cyclic grading, `c ∈ σ(b) ⇒ e(c) ≡ e(b) + 1`; with `ω = e^{2πi/g}` the vector
  `w_b = ω^{e(b)} v_b` is an eigenvector for `ωβ` whenever `v` is one for `β`
  ("Periodenverdrehung"), so `ωβ ≠ β` is a root of `minpoly ℤ β` of modulus `β > 1`,
  contradicting the Pisot property;
* `cPisotMorphicIrreducible_holds`: the corollary for irreducible Pisot substitutions, from
  `cPisotMorphicSpectral_holds` with `e = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Polynomial Finset

variable (P : Morphic.MorphicPresentation)

theorem cirr_walk_trans {a b c : P.Letter} {m n : ℕ} (h1 : b ∈ P.letterIter m a)
    (h2 : c ∈ P.letterIter n b) : c ∈ P.letterIter (n + m) a := by
  rw [P.letterIter_add n m a, List.mem_flatMap]
  exact ⟨b, h1, h2⟩

theorem cirr_walk_one {a b : P.Letter} : b ∈ P.letterIter 1 a ↔ b ∈ P.subst a := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, P.letterIter_succ' 0 a, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hb⟩
    rw [P.mem_letterIter_zero] at hc
    subst hc
    exact hb
  · intro h
    exact ⟨a, P.mem_letterIter_zero.mpr rfl, h⟩

theorem cirr_mem_subst_of_incidence {a b : P.Letter} (h : P.incidence a b ≠ 0) :
    b ∈ P.subst a := by
  unfold Morphic.MorphicPresentation.incidence at h
  have : 0 < (P.subst a).count b := by
    rcases Nat.eq_zero_or_pos ((P.subst a).count b) with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  exact List.count_pos_iff.mp this

/-- `χ = minpoly ℤ β`. -/
theorem cirr_charpoly_eq_minpoly (β : ℝ) (hP : IsPisot β)
    (hirr : Irreducible (P.incidence.charpoly.map (Int.castRingHom ℚ)))
    (hroot : aeval β P.incidence.charpoly = 0) : P.incidence.charpoly = minpoly ℤ β := by
  have h1 : P.incidence.charpoly.map (Int.castRingHom ℚ) = minpoly ℚ β := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ ((Matrix.charpoly_monic _).map _)
    rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    exact hroot
  have h2 : minpoly ℚ β = (minpoly ℤ β).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hP.1
  rw [h2, algebraMap_int_eq] at h1
  exact Polynomial.map_injective _ (RingHom.injective_int _) h1

/-- A block of positive size contributes a nonunit factor over `ℚ`. -/
theorem cirr_block_not_unit {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℤ) : ¬ IsUnit (A.charpoly.map (Int.castRingHom ℚ)) := by
  intro h
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit h
  rw [(Matrix.charpoly_monic A).natDegree_map, Matrix.charpoly_natDegree_eq_dim] at h0
  exact (Fintype.card_pos (α := n)).ne' h0

/-- The letter graph of an irreducible incidence polynomial is strongly connected. -/
theorem cirr_strongly_connected
    (hirr : Irreducible (P.incidence.charpoly.map (Int.castRingHom ℚ))) :
    ∀ a b : P.Letter, ∃ n, b ∈ P.letterIter n a := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a₀, b₀, hb₀⟩ := hcon
  set T : P.Letter → Bool := fun c => decide (∃ n, c ∈ P.letterIter n a₀) with hT
  have hTa : T a₀ = true := by
    simp only [hT, decide_eq_true_eq]; exact ⟨0, P.mem_letterIter_zero.mpr rfl⟩
  have hTb : T b₀ = false := by
    simp only [hT, decide_eq_false_iff_not]; push Not; exact hb₀
  have hblock : P.incidence.BlockTriangular T := by
    intro i j hij
    have hi : T i = true := by
      rcases h : T i
      · rw [h] at hij; exact absurd hij (by simp)
      · rfl
    have hj : T j = false := by
      rcases h : T j
      · rfl
      · rw [h, hi] at hij; exact absurd hij (by simp)
    by_contra hne
    have hsub := cirr_mem_subst_of_incidence P hne
    simp only [hT, decide_eq_true_eq] at hi
    obtain ⟨n, hn⟩ := hi
    simp only [hT, decide_eq_false_iff_not] at hj
    exact hj ⟨1 + n, cirr_walk_trans P hn ((cirr_walk_one P).mpr hsub)⟩
  have hchar := hblock.charpoly
  have himg : image T univ = {false, true} := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro _; cases x <;> simp
    · rintro (rfl | rfl)
      exacts [⟨b₀, hTb⟩, ⟨a₀, hTa⟩]
  rw [himg, prod_pair (by decide)] at hchar
  rw [hchar, Polynomial.map_mul] at hirr
  have : Nonempty {i // T i = false} := ⟨⟨b₀, hTb⟩⟩
  have : Nonempty {i // T i = true} := ⟨⟨a₀, hTa⟩⟩
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · exact cirr_block_not_unit _ h
  · exact cirr_block_not_unit _ h

/-- An eigenvalue of `M` over `ℂ` is a root of `χ`, and conversely. -/
theorem cirr_root_iff (z : ℂ) :
    aeval z P.incidence.charpoly = 0 ↔
      (Matrix.scalar P.Letter z - P.incidence.map (Int.cast : ℤ → ℂ)).det = 0 := by
  have e1 : (P.incidence.map (Int.cast : ℤ → ℂ)) = P.incidence.map (Int.castRingHom ℂ) := rfl
  rw [← Matrix.eval_charpoly, e1, Matrix.charpoly_map, Polynomial.eval_map,
    Polynomial.aeval_def, algebraMap_int_eq]

/-- Paper, Corollary `c:pisot-morphic`: an irreducible Pisot substitution is primitive. -/
theorem cirr_primitive (β : ℝ) (hP : IsPisot β) (hn : ∀ n : ℤ, (n : ℝ) ≠ β)
    (hirr : Irreducible (P.incidence.charpoly.map (Int.castRingHom ℚ)))
    (hroot : aeval β P.incidence.charpoly = 0) : P.Primitive := by
  classical
  have hsc := cirr_strongly_connected P hirr
  have hχ := cirr_charpoly_eq_minpoly P β hP hirr hroot
  choose len hlen using hsc
  set a₀ : P.Letter := P.start with ha₀
  set S : Set ℕ := {n | a₀ ∈ P.letterIter n a₀} with hS
  have hS0 : 0 ∈ S := P.mem_letterIter_zero.mpr rfl
  have hSadd : ∀ m n, m ∈ S → n ∈ S → m + n ∈ S := fun m n hm hn' => by
    have := cirr_walk_trans P hn' hm
    simpa [hS, add_comm] using this
  have hSmul : ∀ c x, x ∈ S → c * x ∈ S := by
    intro c x hx
    induction c with
    | zero => simpa using hS0
    | succ c ih => rw [add_mul, one_mul]; exact hSadd _ _ ih hx
  -- a closed walk of positive length
  have hSpos : ∃ n ∈ S, n ≠ 0 := by
    by_cases hall : ∀ b : P.Letter, b = a₀
    · exfalso
      have : Unique P.Letter := ⟨⟨a₀⟩, hall⟩
      have hc : P.incidence.charpoly = X - C (P.incidence a₀ a₀) := by
        rw [Matrix.charpoly, Matrix.det_unique, show (default : P.Letter) = a₀ from hall _,
          Matrix.charmatrix_apply_eq]
      rw [hc] at hroot
      rw [map_sub, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast] at hroot
      exact hn (P.incidence a₀ a₀) (by linarith)
    · push Not at hall
      obtain ⟨b, hb⟩ := hall
      refine ⟨len b a₀ + len a₀ b, cirr_walk_trans P (hlen a₀ b) (hlen b a₀), ?_⟩
      intro h0
      have : len a₀ b = 0 := by omega
      have h1 := hlen a₀ b
      rw [this, P.mem_letterIter_zero] at h1
      exact hb h1
  -- the gcd of the closed walk lengths
  set g := Nat.setGcd S with hg
  have hg0 : g ≠ 0 := by
    intro h0
    obtain ⟨n, hnS, hn0⟩ := hSpos
    have := (Nat.setGcd_eq_zero_iff.mp h0) hnS
    exact hn0 (by simpa using this)
  have hgdvd : ∀ n ∈ S, g ∣ n := fun n hn' => Nat.setGcd_dvd_of_mem hn'
  by_cases hg1 : g = 1
  · -- primitive
    obtain ⟨t, N, hts, hN⟩ := Nat.exists_mem_span_nat_finset_of_ge S
    let IS : Ideal ℕ :=
      { carrier := S
        add_mem' := fun {a b} ha hb => hSadd a b ha hb
        zero_mem' := hS0
        smul_mem' := fun c x hx => by rw [smul_eq_mul]; exact hSmul c x hx }
    have hspan : Ideal.span (t : Set ℕ) ≤ IS := Ideal.span_le.mpr hts
    have hall : ∀ m, N ≤ m → m ∈ S := fun m hm =>
      hspan (hN m hm (by rw [← hg, hg1]; exact one_dvd m))
    set I := univ.sup fun a : P.Letter => len a a₀ with hI
    set J := univ.sup fun b : P.Letter => len a₀ b with hJ
    refine ⟨N + I + J + 1, by omega, fun a b => ?_⟩
    have hIa : len a a₀ ≤ I := le_sup (f := fun a : P.Letter => len a a₀) (mem_univ a)
    have hJb : len a₀ b ≤ J := le_sup (f := fun b : P.Letter => len a₀ b) (mem_univ b)
    have hm := hall (N + I + J + 1 - len a a₀ - len a₀ b) (by omega)
    have hw := cirr_walk_trans P (cirr_walk_trans P (hlen a a₀) hm) (hlen a₀ b)
    rwa [show len a₀ b + (N + I + J + 1 - len a a₀ - len a₀ b + len a a₀) = N + I + J + 1 by
      omega] at hw
  · -- the cyclic grading contradicts the Pisot property
    exfalso
    have hg2 : 1 < g := by omega
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / g) with hω
    have hprim : IsPrimitiveRoot ω g := Complex.isPrimitiveRoot_exp g hg0
    have hω1 : ω ≠ 1 := hprim.ne_one hg2
    have hωn : ‖ω‖ = 1 := hprim.norm'_eq_one hg0
    have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hωn; exact zero_ne_one hωn
    have hωdvd : ∀ n, g ∣ n → ω ^ n = 1 := fun n ⟨q, hq⟩ => by
      rw [hq, pow_mul, hprim.pow_eq_one, one_pow]
    set e : P.Letter → ℕ := fun b => len a₀ b with he
    have hgrade : ∀ b c : P.Letter, c ∈ P.subst b → ω ^ e c = ω ^ (1 + e b) := by
      intro b c hbc
      have w1 : len c a₀ + (1 + e b) ∈ S :=
        cirr_walk_trans P (cirr_walk_trans P (hlen a₀ b) ((cirr_walk_one P).mpr hbc)) (hlen c a₀)
      have w2 : len c a₀ + e c ∈ S := cirr_walk_trans P (hlen a₀ c) (hlen c a₀)
      have h1 := hωdvd _ (hgdvd _ w1)
      have h2 := hωdvd _ (hgdvd _ w2)
      rw [pow_add] at h1 h2
      exact mul_left_cancel₀ (pow_ne_zero _ hω0) (h2.trans h1.symm)
    -- an eigenvector for `β`
    set Mc := P.incidence.map (Int.cast : ℤ → ℂ) with hMc
    have hβroot : aeval ((β : ℂ)) P.incidence.charpoly = 0 := by
      have := congrArg (algebraMap ℝ ℂ) hroot
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at this
      exact this
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ((cirr_root_iff P _).mp hβroot)
    have hMv : ∀ b, (Mc.mulVec v) b = (β : ℂ) * v b := by
      intro b
      have := congrFun hv b
      rw [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Matrix.mulVec_diagonal] at this
      simp only [Pi.zero_apply] at this
      linear_combination -this
    -- the twisted vector
    set w : P.Letter → ℂ := fun b => ω ^ e b * v b with hw
    have hw0 : w ≠ 0 := by
      intro h
      apply hv0
      funext b
      have := congrFun h b
      simp only [hw, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h1 | h1
      · exact absurd h1 (pow_ne_zero _ hω0)
      · exact h1
    have hMw : ∀ b, (Mc.mulVec w) b = (ω * β) * w b := by
      intro b
      have hterm : ∀ c, Mc b c * w c = ω ^ (1 + e b) * (Mc b c * v c) := by
        intro c
        by_cases hbc : P.incidence b c = 0
        · simp [hMc, hbc]
        · rw [hw]; dsimp only
          rw [hgrade b c (cirr_mem_subst_of_incidence P hbc)]; ring
      have : (Mc.mulVec w) b = ω ^ (1 + e b) * (Mc.mulVec v) b := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => hterm c
      rw [this, hMv b, hw]; dsimp only
      rw [pow_add, pow_one]; ring
    have hdet : (Matrix.scalar P.Letter (ω * β) - Mc).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, ?_⟩
      funext b
      rw [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
      simp only [Pi.zero_apply]
      rw [hMw b]; ring
    have hroot' : aeval (ω * β) (minpoly ℤ β) = 0 := by
      rw [← hχ]; exact (cirr_root_iff P _).mpr hdet
    have hβ1 := hP.2.1
    have hne : ω * (β : ℂ) ≠ (β : ℂ) := by
      intro h
      have hβ0 : (β : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero]; linarith
      exact hω1 (by
        have := mul_right_cancel₀ hβ0 (h.trans (one_mul _).symm)
        exact this)
    have hlt := hP.2.2 _ hroot' hne
    rw [norm_mul, hωn, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      at hlt
    linarith

/-- Paper: Corollary `c:pisot-morphic`, "It applies to every irreducible Pisot substitution
and every fixed word morphism of its fixed point with infinite output, including erasure." -/
theorem cPisotMorphicIrreducible_holds : CPisotMorphicIrreducibleStatement := by
  intro P β hP hn hirr hroot
  have hχ := cirr_charpoly_eq_minpoly P β hP hirr hroot
  have hprim := cirr_primitive P β hP hn hirr hroot
  exact cPisotMorphicSpectral_holds P β hP hn hprim 0 (by rw [pow_zero, mul_one]; exact hχ)

end GelfondSarnak.PisotOrbits
