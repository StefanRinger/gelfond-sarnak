import GelfondSarnak.Baker.ParitySlices
import LambertDigits.Transcendence.LinearForms.KummerCoefficients

/-!
# The Kummer parity step for three logarithms

Paper: `cllt:sparse` (Baker core). Proof of the statement
`tripleKummerParitySeparation` of `GelfondSarnak/Baker/Plan.lean`: CW 1977, §4, Step 2, Kummer
part (pp. 189–190), and CW Lemma 5 (affine moments, pp. 181–182), here in two directions.

Generalizes `LambertDigits/Transcendence/LinearForms/KummerJets.lean` (two indices, one
direction) to three indices `i, j, l` and two directions `α = i − l b₁/N`, `β = j − l b₂/N`.
At an odd half-integer the jet of stage `J` is the `K`-linear combination of the eight root
products `√u^{e₁} √v^{e₂} √w^{e₃}` with moments in `K` as coefficients; the Kummer condition
`KummerTriple b w` separates them, and the inverse affine change `(x, y) ↦ (2x + a₁, 2y + a₂)`
turns each separated moment into an integer jet of stage `J + 1` of the corresponding parity
slice.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms

/-! ## Affine moments in two directions -/

/-- Two-direction version of `weighted_moments_affine_zero` of `LambertDigits` (CW Lemma 5): if all
moments `∑ wt (a x + b₁)^{n₁} (a y + b₂)^{n₂}` with `n₁ ≤ k₁`, `n₂ ≤ k₂` vanish, so does
`∑ wt x^{k₁} y^{k₂}`. -/
theorem weighted_moments_affine_zero_two {ι F : Type*} [Fintype ι] [Field F]
    (wt x y : ι → F) (a b₁ b₂ : F) (ha : a ≠ 0) (k₁ k₂ : ℕ)
    (h : ∀ n₁ : ℕ, n₁ ≤ k₁ → ∀ n₂ : ℕ, n₂ ≤ k₂ →
      ∑ i, wt i * (a * x i + b₁) ^ n₁ * (a * y i + b₂) ^ n₂ = 0) :
    ∑ i, wt i * x i ^ k₁ * y i ^ k₂ = 0 := by
  have hstep : ∀ n₂ : ℕ, n₂ ≤ k₂ → ∑ i, (wt i * x i ^ k₁) * (a * y i + b₂) ^ n₂ = 0 := by
    intro n₂ hn₂
    have h1 := weighted_moments_affine_zero (fun i => wt i * (a * y i + b₂) ^ n₂) x a b₁ ha k₁
      (fun n₁ hn₁ => by
        rw [← h n₁ hn₁ n₂ hn₂]
        exact Finset.sum_congr rfl (fun i _ => by ring))
    rw [← h1]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  exact weighted_moments_affine_zero (fun i => wt i * x i ^ k₁) y a b₂ ha k₂ hstep

/-! ## Algebraic weights and moments in the field `K` -/

/-- The weight of a summand; it does not depend on the directional orders. -/
def tripleAlgebraicWeight (b : BakerPair) (w : b.K) (P : TripleParameters) (J r s : ℕ)
    (c : TripleCoefficients P) (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1))
    (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) : b.K :=
  (c t i j l : b.K) *
    (((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := b.K) P.R P.M t)).eval ((s : b.K) / (2 : b.K) ^ J)) *
    b.u ^ ((i : ℕ) * s) * b.v ^ ((j : ℕ) * s) * w ^ ((l : ℕ) * s)

/-- Affine algebraic moments in the two directions `α = i − l b₁/N`, `β = j − l b₂/N`, as
elements of the fixed field `K` (`cwAlgebraicMoment` of `LambertDigits`, two directions). -/
def tripleAlgebraicMoment (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ s : ℕ) (c : TripleCoefficients P) (a sh₁ sh₂ : b.K) : b.K :=
  ∑ t, ∑ i, ∑ j, ∑ l, tripleAlgebraicWeight b w P J r s c t i j l *
    (a * (((i : ℕ) : b.K) - ((l : ℕ) : b.K) * ((b₁ : b.K) / (N : b.K))) + sh₁) ^ k₁ *
    (a * (((j : ℕ) : b.K) - ((l : ℕ) : b.K) * ((b₂ : b.K) / (N : b.K))) + sh₂) ^ k₂

theorem tripleAlgebraicWeight_coe (b : BakerPair) (w : b.K) (P : TripleParameters)
    (J r s : ℕ) (c : TripleCoefficients P) (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1))
    (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) :
    (tripleAlgebraicWeight b w P J r s c t i j l : ℝ) =
      (c t i j l : ℝ) *
        (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval ((s : ℝ) / (2 : ℝ) ^ J)) *
        (b.u : ℝ) ^ ((i : ℕ) * s) * (b.v : ℝ) ^ ((j : ℕ) * s) * (w : ℝ) ^ ((l : ℕ) * s) := by
  change b.K.subtype (tripleAlgebraicWeight b w P J r s c t i j l) = _
  simp only [tripleAlgebraicWeight, map_mul, map_pow, map_intCast, Subfield.subtype_apply,
    subfield_eval_iterate_derivative_dyadicFeldmanBasis]

theorem tripleAlgebraicMoment_coe (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N J r k₁ k₂ s : ℕ) (c : TripleCoefficients P) (a sh₁ sh₂ : b.K) :
    (tripleAlgebraicMoment b w P b₁ b₂ N J r k₁ k₂ s c a sh₁ sh₂ : ℝ) =
      ∑ t, ∑ i, ∑ j, ∑ l,
        ((c t i j l : ℝ) *
          (((Polynomial.derivative^[r])
            (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval ((s : ℝ) / (2 : ℝ) ^ J)) *
          (b.u : ℝ) ^ ((i : ℕ) * s) * (b.v : ℝ) ^ ((j : ℕ) * s) * (w : ℝ) ^ ((l : ℕ) * s)) *
        ((a : ℝ) * (((i : ℕ) : ℝ) - ((l : ℕ) : ℝ) * ((b₁ : ℝ) / (N : ℝ))) + (sh₁ : ℝ)) ^ k₁ *
        ((a : ℝ) * (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ) * ((b₂ : ℝ) / (N : ℝ))) + (sh₂ : ℝ)) ^ k₂ := by
  change b.K.subtype (tripleAlgebraicMoment b w P b₁ b₂ N J r k₁ k₂ s c a sh₁ sh₂) = _
  simp only [tripleAlgebraicMoment, map_sum, map_mul, map_pow, map_add, map_sub, map_div₀,
    map_natCast, map_intCast, Subfield.subtype_apply, tripleAlgebraicWeight_coe]

/-- The two-direction affine moment transfer for the actual weights. -/
theorem tripleAlgebraicMoment_affine_zero (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N J r k₁ k₂ s : ℕ) (c : TripleCoefficients P) (a sh₁ sh₂ : b.K) (ha : a ≠ 0)
    (h : ∀ n₁ : ℕ, n₁ ≤ k₁ → ∀ n₂ : ℕ, n₂ ≤ k₂ →
      tripleAlgebraicMoment b w P b₁ b₂ N J r n₁ n₂ s c a sh₁ sh₂ = 0) :
    tripleAlgebraicMoment b w P b₁ b₂ N J r k₁ k₂ s c 1 0 0 = 0 := by
  classical
  let I := (Fin P.R × Fin P.M) × (Fin (P.L₁ + 1) × Fin (P.L₂ + 1) × Fin (P.L₃ + 1))
  let wt : I → b.K := fun z => tripleAlgebraicWeight b w P J r s c z.1 z.2.1 z.2.2.1 z.2.2.2
  let x : I → b.K := fun z =>
    ((z.2.1 : ℕ) : b.K) - ((z.2.2.2 : ℕ) : b.K) * ((b₁ : b.K) / (N : b.K))
  let y : I → b.K := fun z =>
    ((z.2.2.1 : ℕ) : b.K) - ((z.2.2.2 : ℕ) : b.K) * ((b₂ : b.K) / (N : b.K))
  have hm : ∀ n₁ : ℕ, n₁ ≤ k₁ → ∀ n₂ : ℕ, n₂ ≤ k₂ →
      ∑ z : I, wt z * (a * x z + sh₁) ^ n₁ * (a * y z + sh₂) ^ n₂ = 0 := by
    intro n₁ hn₁ n₂ hn₂
    simpa only [I, wt, x, y, Fintype.sum_prod_type, tripleAlgebraicMoment] using h n₁ hn₁ n₂ hn₂
  have hz := weighted_moments_affine_zero_two wt x y a sh₁ sh₂ ha k₁ k₂ hm
  simpa only [I, wt, x, y, Fintype.sum_prod_type, tripleAlgebraicMoment, one_mul, add_zero]
    using hz

/-! ## Jets at natural points and at odd half-integers -/

theorem exp_three_logs_nat (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (i j l s : ℕ) :
    Real.exp (((i : ℝ) * Real.log u + (j : ℝ) * Real.log v + (l : ℝ) * Real.log w) * (s : ℝ)) =
      u ^ (i * s) * v ^ (j * s) * w ^ (l * s) := by
  rw [show ((i : ℝ) * Real.log u + (j : ℝ) * Real.log v + (l : ℝ) * Real.log w) * (s : ℝ) =
      ((i * s : ℕ) : ℝ) * Real.log u + ((j * s : ℕ) : ℝ) * Real.log v +
        ((l * s : ℕ) : ℝ) * Real.log w by push_cast; ring]
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hu, Real.exp_log hv, Real.exp_log hw]

/-- The three base factors on the odd half-lattice, grouped by `K`-factor and root product. -/
theorem exp_odd_half_parity_three (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (i j l ε₁ ε₂ ε₃ m : ℕ) :
    Real.exp ((((2 * i + ε₁ : ℕ) : ℝ) * Real.log u + ((2 * j + ε₂ : ℕ) : ℝ) * Real.log v +
      ((2 * l + ε₃ : ℕ) : ℝ) * Real.log w) * (((2 * m + 1 : ℕ) : ℝ) / 2)) =
      (u ^ (i * (2 * m + 1)) * v ^ (j * (2 * m + 1)) * w ^ (l * (2 * m + 1))) *
        (u ^ (ε₁ * m) * v ^ (ε₂ * m) * w ^ (ε₃ * m)) *
        ((Real.sqrt u) ^ ε₁ * (Real.sqrt v) ^ ε₂ * (Real.sqrt w) ^ ε₃) := by
  rw [add_mul, add_mul, Real.exp_add, Real.exp_add, exp_odd_half_parity u hu,
    exp_odd_half_parity v hv, exp_odd_half_parity w hw]
  ring

theorem bakerPair_u_pos (b : BakerPair) : 0 < (b.u : ℝ) := by linarith [b.u_gt_one]

theorem bakerPair_v_pos (b : BakerPair) : 0 < (b.v : ℝ) := by linarith [b.v_gt_one]

/-- The actual jet at a natural point is the cast of the ordinary moment. -/
theorem tripleJet_nat_eq_algebraicMoment (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (b₁ b₂ : ℤ) (N J r k₁ k₂ s : ℕ) (c : TripleCoefficients P) :
    tripleJet b w P b₁ b₂ N J r k₁ k₂ c (s : ℝ) =
      ((2 : ℝ) ^ (J * r))⁻¹ *
        (tripleAlgebraicMoment b w P b₁ b₂ N J r k₁ k₂ s c 1 0 0 : ℝ) := by
  rw [tripleAlgebraicMoment_coe]
  unfold tripleJet
  congr 1
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  rw [exp_three_logs_nat _ _ _ (bakerPair_u_pos b) (bakerPair_v_pos b) hw]
  simp only [Subfield.coe_one, Subfield.coe_zero, one_mul, add_zero]
  ring

/-- The direction shift of a parity class: `a₁ = ε₁ − ε₃ b₁/N`, `a₂ = ε₂ − ε₃ b₂/N`. -/
def tripleShift (b : BakerPair) (β : ℤ) (N ε δ : ℕ) : b.K :=
  (ε : b.K) - (δ : b.K) * ((β : b.K) / (N : b.K))

/-- The `K`-coefficient of the root product `√u^{e₁} √v^{e₂} √w^{e₃}` in the half-lattice jet. -/
def tripleParityCoefficient (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ m : ℕ) (c : TripleCoefficients P) (e : TripleParity) : b.K :=
  b.u ^ ((e.1 : ℕ) * m) * b.v ^ ((e.2.1 : ℕ) * m) * w ^ ((e.2.2 : ℕ) * m) *
    tripleAlgebraicMoment b w P b₁ b₂ N (J + 1) r k₁ k₂ (2 * m + 1) (tripleParitySlice P c e) 2
      (tripleShift b b₁ N e.1 e.2.2) (tripleShift b b₂ N e.2.1 e.2.2)

/-- The root product of a parity class. -/
def tripleRootProduct (b : BakerPair) (w : b.K) (e : TripleParity) : ℝ :=
  Real.sqrt (b.u : ℝ) ^ (e.1 : ℕ) * Real.sqrt (b.v : ℝ) ^ (e.2.1 : ℕ) *
    Real.sqrt (w : ℝ) ^ (e.2.2 : ℕ)

/-- Exact decomposition of a half-lattice jet into the eight root products. -/
theorem tripleJet_half_eq_parity_moments (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (b₁ b₂ : ℤ) (N J r k₁ k₂ m : ℕ) (c : TripleCoefficients P) :
    tripleJet b w P b₁ b₂ N J r k₁ k₂ c (((2 * m + 1 : ℕ) : ℝ) / 2) =
      ((2 : ℝ) ^ (J * r))⁻¹ *
        ∑ e : TripleParity, (tripleParityCoefficient b w P b₁ b₂ N J r k₁ k₂ m c e : ℝ) *
          tripleRootProduct b w e := by
  classical
  unfold tripleJet
  congr 1
  let W : (Fin P.R × Fin P.M) → ℕ → ℕ → ℕ → ℝ := fun t i j l =>
    (((Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval
        ((((2 * m + 1 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ J)) *
      ((i : ℝ) - (l : ℝ) * ((b₁ : ℝ) / (N : ℝ))) ^ k₁ *
      ((j : ℝ) - (l : ℝ) * ((b₂ : ℝ) / (N : ℝ))) ^ k₂ *
      Real.exp (((i : ℝ) * Real.log (b.u : ℝ) + (j : ℝ) * Real.log (b.v : ℝ) +
        (l : ℝ) * Real.log (w : ℝ)) * (((2 * m + 1 : ℕ) : ℝ) / 2))
  have hsum := triple_sum_parity_slices P c W
  calc
    _ = ∑ t, ∑ i : Fin (P.L₁ + 1), ∑ j : Fin (P.L₂ + 1), ∑ l : Fin (P.L₃ + 1),
        (c t i j l : ℝ) * W t (i : ℕ) (j : ℕ) (l : ℕ) := by
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro l _
      simp only [W]
      ring
    _ = _ := hsum
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      have hpoint : (((2 * m + 1 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ J =
          ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (J + 1) := by
        rw [div_div, ← pow_succ']
      have h2 : ((2 : b.K) : ℝ) = 2 := by
        change b.K.subtype (2 : b.K) = (2 : ℝ)
        exact map_ofNat b.K.subtype 2
      rw [tripleParityCoefficient, Subfield.coe_mul, tripleAlgebraicMoment_coe]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro l _
      simp only [W]
      rw [exp_odd_half_parity_three _ _ _ (bakerPair_u_pos b) (bakerPair_v_pos b) hw, hpoint]
      simp only [tripleShift, tripleRootProduct, h2]
      push_cast
      ring

/-- The Kummer condition separates the eight moment equations. -/
theorem tripleAlgebraicMoment_parity_zero (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (hK : KummerTriple b w) (P : TripleParameters) (b₁ b₂ : ℤ) (N J r k₁ k₂ m : ℕ)
    (c : TripleCoefficients P)
    (hjet : tripleJet b w P b₁ b₂ N J r k₁ k₂ c (((2 * m + 1 : ℕ) : ℝ) / 2) = 0)
    (e : TripleParity) :
    tripleAlgebraicMoment b w P b₁ b₂ N (J + 1) r k₁ k₂ (2 * m + 1) (tripleParitySlice P c e) 2
      (tripleShift b b₁ N e.1 e.2.2) (tripleShift b b₂ N e.2.1 e.2.2) = 0 := by
  classical
  let A : TripleParity → b.K := fun e => tripleParityCoefficient b w P b₁ b₂ N J r k₁ k₂ m c e
  have hs : ∑ e : TripleParity, A e • tripleRootProduct b w e = 0 := by
    rw [tripleJet_half_eq_parity_moments b w hw] at hjet
    have hfactor : ((2 : ℝ) ^ (J * r))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
    have hz := (mul_eq_zero.mp hjet).resolve_left hfactor
    simpa only [A, Subfield.smul_def, smul_eq_mul] using hz
  have hc := (Fintype.linearIndependent_iff.mp hK) A hs e
  have hu : b.u ≠ 0 := fun h => by
    have h' := bakerPair_u_pos b; rw [h] at h'; simp at h'
  have hv : b.v ≠ 0 := fun h => by
    have h' := bakerPair_v_pos b; rw [h] at h'; simp at h'
  have hw0 : w ≠ 0 := fun h => by
    have h' := hw; rw [h] at h'; simp at h'
  exact (mul_eq_zero.mp hc).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)) (pow_ne_zero _ hw0))

/-- Every parity slice satisfies all integer jet equations of the next stage. -/
theorem tripleParitySlice_integerJets (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (hK : KummerTriple b w) (P : TripleParameters) (b₁ b₂ : ℤ) (N J : ℕ)
    (c : TripleCoefficients P) (hhalf : tripleHalfIntegerJets b w P b₁ b₂ N J c)
    (e : TripleParity) :
    tripleIntegerJets b w P b₁ b₂ N (J + 1) (tripleParitySlice P c e) := by
  intro r k₁ k₂ s hord hs hodd
  obtain ⟨m, rfl⟩ := hodd
  have hm : ∀ n₁ : ℕ, n₁ ≤ k₁ → ∀ n₂ : ℕ, n₂ ≤ k₂ →
      tripleAlgebraicMoment b w P b₁ b₂ N (J + 1) r n₁ n₂ (2 * m + 1)
        (tripleParitySlice P c e) 2
        (tripleShift b b₁ N e.1 e.2.2) (tripleShift b b₂ N e.2.1 e.2.2) = 0 := by
    intro n₁ hn₁ n₂ hn₂
    have horder : (r + n₁ + n₂) * 2 ^ (J + 1) < P.T :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hord
    exact tripleAlgebraicMoment_parity_zero b w hw hK P b₁ b₂ N J r n₁ n₂ m c
      (hhalf r n₁ n₂ (2 * m + 1) horder hs (odd_two_mul_add_one m)) e
  have hz := tripleAlgebraicMoment_affine_zero b w P b₁ b₂ N (J + 1) r k₁ k₂ (2 * m + 1)
    (tripleParitySlice P c e) 2 _ _ (by norm_num) hm
  rw [tripleJet_nat_eq_algebraicMoment b w hw, hz, Subfield.coe_zero, mul_zero]

/-- **Proof of `tripleKummerParitySeparation`** (Paper: `cllt:sparse`, Baker core; CW 1977,
§4, Step 2, Kummer part, and Lemma 5), without any additional hypothesis. -/
theorem tripleKummerParitySeparation_holds : tripleKummerParitySeparation := by
  intro b w hw hK P b₁ b₂ N _hN J c K hsupport hc hbound hhalf
  obtain ⟨e, hs, hn, hb⟩ := triple_exists_nonzero_parity_slice P J c K hsupport hc hbound
  exact ⟨tripleParitySlice P c e, hs, hn, hb,
    tripleParitySlice_integerJets b w hw hK P b₁ b₂ N J c hhalf e⟩

end GelfondSarnak.Baker
