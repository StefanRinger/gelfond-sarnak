import GelfondSarnak.Baker.ParityJets
import GelfondSarnak.Baker.ArithHouse
import LambertDigits.Transcendence.LinearForms.ValueGap

/-!
# The root field `K(√u, √v, √w)` and the algebraic half-lattice jet

Paper: `cllt:sparse` (Baker core). CW 1977, §4, Lemma 10 (p. 188): the half-lattice
values of the auxiliary function lie in the field `K(√u, √v, √w)`, of degree at most `8d` over
`ℚ`, uniformly in the varying third number `w`.

Replaces `ValueGapField.lean` of `LambertDigits` (field `ℚ(√u, √v)` of fixed degree). Here the
field is the intermediate field `K⟮√u, √v, √w⟯` of `ℝ / K`; it is spanned over `K` by the eight
root products `√u^{e₁} √v^{e₂} √w^{e₃}`, so `[K⟮√u, √v, √w⟯ : K] ≤ 8` and
`[K⟮√u, √v, √w⟯ : ℚ] ≤ 8d`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Polynomial

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms
open Height

/-! ## The field -/

/-- The three square roots. -/
def tripleRootSet (b : BakerPair) (w : b.K) : Set ℝ :=
  {Real.sqrt (b.u : ℝ), Real.sqrt (b.v : ℝ), Real.sqrt (w : ℝ)}

/-- The root field `K⟮√u, √v, √w⟯ ⊆ ℝ`. -/
def tripleRootField (b : BakerPair) (w : b.K) : IntermediateField b.K ℝ :=
  IntermediateField.adjoin b.K (tripleRootSet b w)

theorem isIntegral_of_sq_eq (K : Subfield ℝ) (x : ℝ) (a : K) (h : x ^ 2 = (a : ℝ)) :
    IsIntegral K x := by
  refine ⟨X ^ 2 - C a, monic_X_pow_sub_C a two_ne_zero, ?_⟩
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  rw [h]
  exact sub_self _

theorem sqrt_sq_of_pos {x : ℝ} (hx : 0 < x) : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le

theorem tripleRootSet_isIntegral (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) :
    ∀ x ∈ tripleRootSet b w, IsIntegral b.K x := by
  intro x hx
  simp only [tripleRootSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact isIntegral_of_sq_eq b.K _ b.u (sqrt_sq_of_pos (bakerPair_u_pos b))
  · exact isIntegral_of_sq_eq b.K _ b.v (sqrt_sq_of_pos (bakerPair_v_pos b))
  · exact isIntegral_of_sq_eq b.K _ w (sqrt_sq_of_pos hw)

/-- Monomials in the three roots. -/
def tripleMonomials (b : BakerPair) (w : b.K) : Submonoid ℝ where
  carrier := {x | ∃ i j k : ℕ,
    Real.sqrt (b.u : ℝ) ^ i * Real.sqrt (b.v : ℝ) ^ j * Real.sqrt (w : ℝ) ^ k = x}
  mul_mem' := by
    rintro _ _ ⟨i, j, k, rfl⟩ ⟨i', j', k', rfl⟩
    exact ⟨i + i', j + j', k + k', by ring⟩
  one_mem' := ⟨0, 0, 0, by simp⟩

theorem sqrt_pow_eq (x : ℝ) (hx : 0 < x) (i : ℕ) :
    Real.sqrt x ^ i = x ^ (i / 2) * Real.sqrt x ^ (i % 2) := by
  conv_lhs => rw [← Nat.div_add_mod i 2, pow_add, pow_mul, sqrt_sq_of_pos hx]

/-- The `K`-span of the eight root products. -/
def tripleRootSpan (b : BakerPair) (w : b.K) : Submodule b.K ℝ :=
  Submodule.span b.K (Set.range (tripleRootProduct b w))

theorem tripleMonomials_subset_span (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) :
    (tripleMonomials b w : Set ℝ) ⊆ tripleRootSpan b w := by
  rintro _ ⟨i, j, k, rfl⟩
  let e : TripleParity := (⟨i % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨j % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩)
  have hmem : tripleRootProduct b w e ∈ tripleRootSpan b w :=
    Submodule.subset_span ⟨e, rfl⟩
  have hsm := Submodule.smul_mem (tripleRootSpan b w)
    (b.u ^ (i / 2) * b.v ^ (j / 2) * w ^ (k / 2)) hmem
  rw [SetLike.mem_coe]
  convert hsm using 1
  rw [Subfield.smul_def, smul_eq_mul]
  push_cast
  simp only [tripleRootProduct, e]
  rw [sqrt_pow_eq _ (bakerPair_u_pos b) i, sqrt_pow_eq _ (bakerPair_v_pos b) j,
    sqrt_pow_eq _ hw k]
  ring

/-- `[K⟮√u, √v, √w⟯ : K] ≤ 8`. -/
theorem tripleRootField_finrank_le (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) :
    Module.finrank b.K (tripleRootField b w) ≤ 8 := by
  have hint := tripleRootSet_isIntegral b w hw
  have halg : ∀ x ∈ tripleRootSet b w, IsAlgebraic b.K x := fun x hx => (hint x hx).isAlgebraic
  have hcl : (Submonoid.closure (tripleRootSet b w) : Set ℝ) ⊆ tripleRootSpan b w := by
    refine subset_trans ?_ (tripleMonomials_subset_span b w hw)
    apply Submonoid.closure_le.mpr
    intro x hx
    simp only [tripleRootSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩
  have hfin : Module.Finite b.K (tripleRootSpan b w) :=
    FiniteDimensional.span_of_finite b.K (Set.finite_range _)
  calc
    Module.finrank b.K (tripleRootField b w) =
        Module.finrank b.K (tripleRootField b w).toSubalgebra :=
      (IntermediateField.finrank_eq_finrank_subalgebra _).symm
    _ = Module.finrank b.K (Algebra.adjoin b.K (tripleRootSet b w)) := by
      rw [tripleRootField, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    _ = Module.finrank b.K (Subalgebra.toSubmodule (Algebra.adjoin b.K (tripleRootSet b w))) :=
      (Subalgebra.finrank_toSubmodule _).symm
    _ = Module.finrank b.K (Submodule.span b.K
        (Submonoid.closure (tripleRootSet b w) : Set ℝ)) := by
      rw [Algebra.adjoin_eq_span]
    _ ≤ Module.finrank b.K (tripleRootSpan b w) :=
      Submodule.finrank_mono (Submodule.span_le.mpr hcl)
    _ ≤ Fintype.card TripleParity := finrank_range_le_card (R := b.K) (tripleRootProduct b w)
    _ = 8 := by simp

theorem tripleRootField_finiteDimensional (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) :
    FiniteDimensional b.K (tripleRootField b w) := by
  have : Finite (tripleRootSet b w) :=
    ((Set.finite_singleton _).insert _ |>.insert _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin (tripleRootSet_isIntegral b w hw)

theorem tripleRootField_numberField (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) :
    NumberField (tripleRootField b w) := by
  have := tripleRootField_finiteDimensional b w hw
  have : FiniteDimensional ℚ (tripleRootField b w) := Module.Finite.trans b.K _
  exact {}

/-- `[K⟮√u, √v, √w⟯ : ℚ] ≤ 8d`. -/
theorem tripleRootField_finrank_rat_le (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) :
    Module.finrank ℚ (tripleRootField b w) ≤ 8 * b.degree := by
  have := tripleRootField_finiteDimensional b w hw
  rw [← Module.finrank_mul_finrank ℚ b.K (tripleRootField b w), b.degree_eq]
  have h := tripleRootField_finrank_le b w hw
  calc
    b.degree * Module.finrank b.K (tripleRootField b w) ≤ b.degree * 8 :=
      Nat.mul_le_mul_left _ h
    _ = 8 * b.degree := by ring

/-! ## The three roots as field elements -/

def tripleRootU (b : BakerPair) (w : b.K) : tripleRootField b w :=
  ⟨Real.sqrt (b.u : ℝ), IntermediateField.subset_adjoin b.K _ (by simp [tripleRootSet])⟩

def tripleRootV (b : BakerPair) (w : b.K) : tripleRootField b w :=
  ⟨Real.sqrt (b.v : ℝ), IntermediateField.subset_adjoin b.K _ (by simp [tripleRootSet])⟩

def tripleRootW (b : BakerPair) (w : b.K) : tripleRootField b w :=
  ⟨Real.sqrt (w : ℝ), IntermediateField.subset_adjoin b.K _ (by simp [tripleRootSet])⟩

@[simp] theorem tripleRootU_coe (b : BakerPair) (w : b.K) :
    (tripleRootU b w : ℝ) = Real.sqrt (b.u : ℝ) := rfl

@[simp] theorem tripleRootV_coe (b : BakerPair) (w : b.K) :
    (tripleRootV b w : ℝ) = Real.sqrt (b.v : ℝ) := rfl

@[simp] theorem tripleRootW_coe (b : BakerPair) (w : b.K) :
    (tripleRootW b w : ℝ) = Real.sqrt (w : ℝ) := rfl

theorem tripleRootField_algebraMap_coe (b : BakerPair) (w : b.K) (x : b.K) :
    ((algebraMap b.K (tripleRootField b w) x : tripleRootField b w) : ℝ) = (x : ℝ) := rfl

theorem tripleRoot_sq_eq (b : BakerPair) (w : b.K) (x : b.K) (ρ : tripleRootField b w)
    (h : (ρ : ℝ) ^ 2 = (x : ℝ)) : ρ ^ 2 = algebraMap b.K (tripleRootField b w) x := by
  apply Subtype.ext
  change ((ρ ^ 2 : tripleRootField b w) : ℝ) = (x : ℝ)
  rw [IntermediateField.coe_pow, h]

theorem tripleRootU_sq (b : BakerPair) (w : b.K) :
    tripleRootU b w ^ 2 = algebraMap b.K (tripleRootField b w) b.u :=
  tripleRoot_sq_eq b w b.u _ (sqrt_sq_of_pos (bakerPair_u_pos b))

theorem tripleRootV_sq (b : BakerPair) (w : b.K) :
    tripleRootV b w ^ 2 = algebraMap b.K (tripleRootField b w) b.v :=
  tripleRoot_sq_eq b w b.v _ (sqrt_sq_of_pos (bakerPair_v_pos b))

theorem tripleRootW_sq (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) :
    tripleRootW b w ^ 2 = algebraMap b.K (tripleRootField b w) w :=
  tripleRoot_sq_eq b w w _ (sqrt_sq_of_pos hw)

/-! ## The algebraic half-lattice jet -/

/-- The half-lattice jet of stage `J` at `s/2` as an element of `K⟮√u, √v, √w⟯`. -/
def tripleHalfJetAlgebraic (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ s : ℕ) (c : TripleCoefficients P) : tripleRootField b w :=
  ((2 : tripleRootField b w) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, ∑ l, (c t i j l : tripleRootField b w) *
      (((Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := tripleRootField b w) P.R P.M t)).eval
        ((s : tripleRootField b w) / (2 : tripleRootField b w) ^ (J + 1))) *
      (((i : ℕ) : tripleRootField b w) -
        ((l : ℕ) : tripleRootField b w) * ((b₁ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₁ *
      (((j : ℕ) : tripleRootField b w) -
        ((l : ℕ) : tripleRootField b w) * ((b₂ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₂ *
      (tripleRootU b w ^ ((i : ℕ) * s) * tripleRootV b w ^ ((j : ℕ) * s) *
        tripleRootW b w ^ ((l : ℕ) * s))

theorem exp_three_logs_nat_half (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (i j l s : ℕ) :
    Real.exp (((i : ℝ) * Real.log u + (j : ℝ) * Real.log v + (l : ℝ) * Real.log w) *
      ((s : ℝ) / 2)) = Real.sqrt u ^ (i * s) * Real.sqrt v ^ (j * s) * Real.sqrt w ^ (l * s) := by
  rw [add_mul, add_mul, Real.exp_add, Real.exp_add, exp_log_nat_half u hu,
    exp_log_nat_half v hv, exp_log_nat_half w hw]

/-- The embedding into `ℝ` gives exactly the real half-lattice jet of `tripleValueGap`. -/
theorem tripleHalfJetAlgebraic_coe (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (b₁ b₂ : ℤ) (N J r k₁ k₂ s : ℕ) (c : TripleCoefficients P) :
    (tripleHalfJetAlgebraic b w P b₁ b₂ N J r k₁ k₂ s c : ℝ) =
      tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2) := by
  have harg : (s : ℝ) / (2 : ℝ) ^ (J + 1) = ((s : ℝ) / 2) / (2 : ℝ) ^ J := by
    rw [div_div, pow_succ']
  change algebraMap (tripleRootField b w) ℝ (tripleHalfJetAlgebraic b w P b₁ b₂ N J r k₁ k₂ s c) = _
  simp only [tripleHalfJetAlgebraic, tripleJet, map_mul, map_inv₀, map_pow, map_ofNat, map_sum,
    map_intCast, map_sub, map_natCast, map_div₀, map_eval_iterate_derivative_dyadicFeldmanBasis,
    IntermediateField.algebraMap_apply, tripleRootU_coe, tripleRootV_coe, tripleRootW_coe, harg,
    exp_three_logs_nat_half _ _ _ (bakerPair_u_pos b) (bakerPair_v_pos b) hw]

end GelfondSarnak.Baker
