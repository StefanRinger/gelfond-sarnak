import GelfondSarnak.PisotResidues.Statements

/-!
# Arithmetic of the rank counts in the standard convention

Paper, Proposition `c:rank-resonance`, proof of the criterion: "For the criterion, the
recurrence from `f` shows both that every common divisor of all `G_i − 1` divides `f(1)` and that
a divisor of `D` and the first `d` differences divides every difference. This proves the gcd
identity. Formula (c:rank-value) gives `z_G(v) ≡ v (mod H₀)`."

* `rk_G_zero`: `G_0 = 1`;
* `rk_recurrence`: `∑_{k ≤ d} f_k G_{i+k} = 0` from (c:rank-trace) at all `i ≥ 0`;
* `rk_dvd_iff`: a natural number divides every `G_i − 1` iff it divides `H₀`;
* `rk_score_modEq`: `z_G(v) ≡ v (mod H₀)`;
* `rk_rankW_modEq`: for a high-first word, `∑_k d_k G_{n−1−k} ≡ ∑_k d_k` modulo any common
  divisor of the `G_i − 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
/-- `G_0 = 1` in the standard convention. -/
theorem rk_G_zero : crankG β (fun _ => 1) 0 = 1 := by
  simp [crankG, crankObjs]

omit [Fact (IsIntegral ℤ β)] in
/-- The minimal polynomial relation in `ℚ(β)`. -/
theorem rk_minpoly_gen :
    ∑ k ∈ range ((minpoly ℤ β).natDegree + 1),
      (((minpoly ℤ β).coeff k : ℤ) : Fld β) * gen β ^ k = 0 := by
  apply Subtype.val_injective
  have h := minpoly.aeval ℤ β
  rw [Polynomial.aeval_eq_sum_range] at h
  simp only [zsmul_eq_mul] at h
  push_cast
  simpa [coe_gen] using h

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:rank-resonance (proof), "the recurrence from `f`": under (c:rank-trace) from
`i₀ = 0`, `∑_{k ≤ d} f_k G_{i+k} = 0` for every `i ≥ 0`. -/
theorem rk_recurrence {m : ℝ → ℕ} (c : Fld β)
    (htr : ∀ i : ℕ, (crankG β m i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    (i : ℕ) :
    ∑ k ∈ range ((minpoly ℤ β).natDegree + 1),
      (minpoly ℤ β).coeff k * (crankG β m (i + k) : ℤ) = 0 := by
  have h0 := congrArg (fun y : Fld β => Algebra.trace ℚ (Fld β) (c * gen β ^ i * y))
    (rk_minpoly_gen (β := β))
  simp only [mul_zero, map_zero, Finset.mul_sum] at h0
  rw [map_sum] at h0
  have h1 : ∀ k ∈ range ((minpoly ℤ β).natDegree + 1),
      Algebra.trace ℚ (Fld β) (c * gen β ^ i * ((((minpoly ℤ β).coeff k : ℤ) : Fld β) *
        gen β ^ k)) =
      (((minpoly ℤ β).coeff k : ℤ) : ℚ) * Algebra.trace ℚ (Fld β) (c * gen β ^ (i + k)) := by
    intro k _
    have e : c * gen β ^ i * ((((minpoly ℤ β).coeff k : ℤ) : Fld β) * gen β ^ k) =
        (((minpoly ℤ β).coeff k : ℤ) : ℚ) • (c * gen β ^ (i + k)) := by
      rw [pow_add, Algebra.smul_def]
      simp only [map_intCast]
      ring
    rw [e, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl h1] at h0
  have h2 : (∑ k ∈ range ((minpoly ℤ β).natDegree + 1),
      ((minpoly ℤ β).coeff k : ℝ) * (crankG β m (i + k) : ℝ)) = 0 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h0
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [htr]
  exact_mod_cast h2

omit [Fact (IsIntegral ℤ β)] in
/-- `f(1) = ∑_k f_k`. -/
theorem rk_eval_one : (minpoly ℤ β).eval 1 =
    ∑ k ∈ range ((minpoly ℤ β).natDegree + 1), (minpoly ℤ β).coeff k := by
  rw [Polynomial.eval_eq_sum_range]
  simp

omit [Fact (IsIntegral ℤ β)] in
/-- The relation `∑_k f_k (G_{i+k} − 1) = −f(1)`. -/
theorem rk_recurrence_sub {m : ℝ → ℕ} (c : Fld β)
    (htr : ∀ i : ℕ, (crankG β m i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    (i : ℕ) :
    ∑ k ∈ range ((minpoly ℤ β).natDegree + 1),
      (minpoly ℤ β).coeff k * ((crankG β m (i + k) : ℤ) - 1) = -(minpoly ℤ β).eval 1 := by
  rw [rk_eval_one]
  have h := rk_recurrence c htr i
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h, zero_sub]

/-- The monic minimal polynomial has positive degree. -/
theorem rk_natDegree_pos : 0 < (minpoly ℤ β).natDegree :=
  minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)

/-- The leading coefficient of the minimal polynomial is `1`. -/
theorem rk_coeff_natDegree : (minpoly ℤ β).coeff (minpoly ℤ β).natDegree = 1 :=
  (minpoly.monic (Fact.out : IsIntegral ℤ β)).coeff_natDegree

omit [Fact (IsIntegral ℤ β)] in
/-- `G_i ≥ 1` in the standard convention. -/
theorem rk_G_pos (hβ : 1 < β) (i : ℕ) : 1 ≤ crankG β (fun _ => 1) i :=
  le_trans (Nat.le_add_left 1 i) (crank_G_ge hβ (fun _ _ => Nat.one_pos) i)

omit [Fact (IsIntegral ℤ β)] in
/-- The cast of `G_i − 1` (natural subtraction). -/
theorem rk_cast_sub (hβ : 1 < β) (i : ℕ) :
    ((crankG β (fun _ => 1) i - 1 : ℕ) : ℤ) = (crankG β (fun _ => 1) i : ℤ) - 1 := by
  have := rk_G_pos hβ i
  omega

/-- Paper: c:rank-resonance, the gcd identity `H₀ = gcd_{i≥0}(G_i − 1) = gcd(D, G_1 − 1, …,
G_{d−1} − 1)`: in the standard convention with (c:rank-trace) from `i₀ = 0`, a natural number
divides every `G_i − 1` iff it divides `H₀`. -/
theorem rk_dvd_iff (hβ : 1 < β) (c : Fld β)
    (htr : ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ)) (g : ℕ) :
    (∀ i : ℕ, (g : ℤ) ∣ (crankG β (fun _ => 1) i : ℤ) - 1) ↔ g ∣ rankH0Std β := by
  set d := (minpoly ℤ β).natDegree with hd
  constructor
  · intro hdiv
    have hD : g ∣ resonanceD β := by
      have h := rk_recurrence_sub c htr 0
      simp only [zero_add] at h
      have h2 : (g : ℤ) ∣ -(minpoly ℤ β).eval 1 := by
        rw [← h]
        exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (hdiv k) _
      rw [dvd_neg] at h2
      unfold resonanceD
      exact Int.natCast_dvd.1 h2 |>.trans (by simp)
    have hI : g ∣ (Finset.Ico 1 d).gcd fun i => crankG β (fun _ => 1) i - 1 := by
      refine Finset.dvd_gcd fun i _ => ?_
      have := hdiv i
      rw [← rk_cast_sub hβ i] at this
      exact_mod_cast this
    exact Nat.dvd_gcd hD hI
  · intro hg
    have hD : (g : ℤ) ∣ (minpoly ℤ β).eval 1 := by
      have : g ∣ resonanceD β := hg.trans (Nat.gcd_dvd_left _ _)
      unfold resonanceD at this
      exact Int.natCast_dvd.2 this
    have hI : ∀ i, 1 ≤ i → i < d → (g : ℤ) ∣ (crankG β (fun _ => 1) i : ℤ) - 1 := by
      intro i hi1 hid
      have h1 : g ∣ crankG β (fun _ => 1) i - 1 :=
        (hg.trans (Nat.gcd_dvd_right _ _)).trans
          (Finset.gcd_dvd (Finset.mem_Ico.2 ⟨hi1, hid⟩))
      rw [← rk_cast_sub hβ i]
      exact_mod_cast h1
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; rw [rk_G_zero]; simp
      rcases Nat.lt_or_ge i d with hlt | hge
      · exact hI i hpos hlt
      · -- the recurrence at `i − d`
        have h := rk_recurrence_sub c htr (i - d)
        rw [Finset.sum_range_succ, rk_coeff_natDegree, one_mul,
          show i - d + d = i by omega] at h
        have hrest : (g : ℤ) ∣ ∑ k ∈ range d,
            (minpoly ℤ β).coeff k * ((crankG β (fun _ => 1) (i - d + k) : ℤ) - 1) :=
          Finset.dvd_sum fun k hk => Dvd.dvd.mul_left (ih _ (by
            have := Finset.mem_range.1 hk
            have := rk_natDegree_pos (β := β)
            omega)) _
        have e : (crankG β (fun _ => 1) i : ℤ) - 1 = -(minpoly ℤ β).eval 1 -
            ∑ k ∈ range d,
              (minpoly ℤ β).coeff k * ((crankG β (fun _ => 1) (i - d + k) : ℤ) - 1) := by
          rw [← h]; ring
        rw [e]
        exact dvd_sub (dvd_neg.2 hD) hrest

omit [Fact (IsIntegral ℤ β)] in
/-- For a high-first word, `∑_k d_k G_{n−1−k} ≡ ∑_k d_k` modulo any common divisor of the
`G_i − 1`. -/
theorem rk_rankW_modEq {g : ℤ} (hg : ∀ i : ℕ, g ∣ (crankG β (fun _ => 1) i : ℤ) - 1) :
    ∀ w : List ℕ, (crankRankW β (fun _ => 1) w : ℤ) ≡ (w.sum : ℤ) [ZMOD g]
  | [] => by simp [crankRankW]
  | j :: w => by
    have ih := rk_rankW_modEq hg w
    have hj : ((j * crankG β (fun _ => 1) w.length : ℕ) : ℤ) ≡ (j : ℤ) [ZMOD g] := by
      have := (Int.modEq_iff_dvd.2 (hg w.length)).symm
      push_cast
      simpa using this.mul_left (j : ℤ)
    simp only [crankRankW, List.sum_cons, Nat.cast_add]
    exact hj.add ih

/-- Paper: c:rank-resonance, "Formula (c:rank-value) gives `z_G(v) ≡ v (mod H₀)`" (standard
convention, (c:rank-trace) from `i₀ = 0`). -/
theorem rk_score_modEq (hβ : 1 < β) (c : Fld β)
    (htr : ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ)) (v : ℕ) :
    crankScore β (fun _ => 1) (fun _ _ => 0) v ≡ v [ZMOD rankH0Std β] := by
  have hg : ∀ i : ℕ, ((rankH0Std β : ℕ) : ℤ) ∣ (crankG β (fun _ => 1) i : ℤ) - 1 :=
    (rk_dvd_iff hβ c htr (rankH0Std β)).2 dvd_rfl
  have hget := crank_objOf_get hβ (m := fun _ => 1) (fun _ _ => Nat.one_pos) v
  have hrank := crank_rank (v + 1) 1 v _ hget
  have hmem := crank_mem (v + 1) 1 _ (List.mem_of_getElem? hget)
  have hcopy : (crankObjOf β (fun _ => 1) v).2.2 = 0 := by
    have := hmem.2.2.2
    omega
  rw [hcopy, zero_add] at hrank
  unfold crankScore
  simp only [Nat.cast_nonneg, ite_true, Int.toNat_natCast, crankObjScore, zero_add]
  have := rk_rankW_modEq hg (crankObjOf β (fun _ => 1) v).1
  rw [← hrank] at this
  exact this.symm

end GelfondSarnak.PisotResidues
