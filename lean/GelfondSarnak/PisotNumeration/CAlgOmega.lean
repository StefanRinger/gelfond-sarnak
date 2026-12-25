import GelfondSarnak.PisotNumeration.CAlgPow

/-!
# The lattice coordinates of `ω_c` (Paper, parameter block of Section `c:pisot-lower`)

"Put `ν = log_β(1/ρ)`. In lattice coordinates choose integral `A'`, integral `d` by `d − 1`
matrix `B`, and `L_0 > 0` with `ω_c := (−1/c, 0) = (A' + Bα)/L_0`, `α = (β, …, β^{d−1})^t`.
For a rational row `t`, `tB = 0` if and only if `ξ(t)/c ∈ ℚ`, and
`|(ξ(t)/c)^σ − ξ(t)/c| ≪ |tB|`. The matrix `B` has rank `d − 1`, and every column has nonzero
physical component."  (pisot.tex, before the parameter choices of Section `c:pisot-lower`.)

For `c ∈ ℚ(β)`, `c ≠ 0` (an element `c : Fld β`), with `Q_{km}` the power-basis coordinates of
`−β^∨_k/c`:

* `calgL0 c`, `calgAp c`, `calgB c`: `L_0`, `A'`, `B`;
* `calg_omega_decomp`: `physPoint(−1/c) = (A' + Bα)/L_0` coordinatewise;
* `calg_omega_char`: for an integral character row `k`,
  `−ξ(k)/c = (k·A' + (kB)·α)/L_0`;
* `calg_rowB_eq_zero_iff`: `kB = 0 ↔ ξ(k)/c ∈ ℚ`;
* `calg_rowB_bound`: `|(ξ(k)/c)^σ − ξ(k)/c| ≤ C |kB|`;
* `calg_B_rank`: the columns of `B` are linearly independent over `ℚ` (rank `d − 1`);
* `calg_B_col_phys_ne_zero`: every column of `B` has nonzero physical component.

Rows are integral here; a rational row is an integral row divided by a positive integer, which
changes neither side of the two statements beyond a fixed factor.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial Module Matrix

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

theorem calg_dimP_pos : 0 < dimP β := by
  rw [dimP_eq]; exact minpoly.natDegree_pos hβ.out

variable (β) in
/-- The index `0` of the power basis. -/
def calgIdx0 : Fin (dimP β) := ⟨0, calg_dimP_pos⟩

variable (β) in
/-- The index `i + 1` of the power basis, `i < d − 1`. -/
def calgIdxS (i : Fin (dimP β - 1)) : Fin (dimP β) := ⟨i + 1, by have := i.2; omega⟩

/-- Splitting a sum over the power basis into the constant term and the terms `β^{i+1}`. -/
theorem calg_sum_split {R : Type*} [AddCommMonoid R] (f : Fin (dimP β) → R) :
    ∑ m, f m = f (calgIdx0 β) + ∑ i : Fin (dimP β - 1), f (calgIdxS β i) := by
  classical
  have hpos := calg_dimP_pos (β := β)
  let g : ℕ → R := fun m => if h : m < dimP β then f ⟨m, h⟩ else 0
  have h1 : ∑ m, f m = ∑ m ∈ Finset.range (dimP β), g m := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [g, m.2]
  have h2 : ∑ i : Fin (dimP β - 1), f (calgIdxS β i) =
      ∑ m ∈ Finset.range (dimP β - 1), g (m + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => g (m + 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (i : ℕ) + 1 < dimP β := by have := i.2; omega
    simp only [g, this, dite_true]
    rfl
  have hr : Finset.range (dimP β) = Finset.range (dimP β - 1 + 1) := by
    rw [Nat.sub_add_cancel hpos]
  rw [h1, h2, hr, Finset.sum_range_succ', add_comm]
  congr 1
  simp only [g, hpos, dite_true]
  rfl

/-- Clearing a denominator: `L/den(q) · num(q)`. -/
def calgClear (L : ℕ) (q : ℚ) : ℤ := ((L / q.den : ℕ) : ℤ) * q.num

theorem calgClear_cast {L : ℕ} {q : ℚ} (h : q.den ∣ L) : ((calgClear L q : ℤ) : ℚ) = L * q := by
  unfold calgClear
  obtain ⟨m, rfl⟩ := h
  rw [Nat.mul_div_cancel_left m q.den_pos]
  have := Rat.den_mul_eq_num q
  push_cast
  rw [mul_comm (q.den : ℚ) (m : ℚ), mul_assoc, this]

variable (c : Fld β)

/-- `Q_{km}`: the power-basis coordinates of `−β^∨_k/c`. -/
def calgQ (k m : Fin (dimP β)) : ℚ := (pbasis β).basis.repr (-(dualB β k) / c) m

/-- Paper: parameter block of c:pisot-lower. The common denominator `L_0 > 0`. -/
def calgL0 : ℕ := ∏ k, ∏ m, (calgQ c k m).den

theorem calgL0_pos : 0 < calgL0 c :=
  Finset.prod_pos fun k _ => Finset.prod_pos fun m _ => (calgQ c k m).den_pos

theorem calg_den_dvd_L0 (k m : Fin (dimP β)) : (calgQ c k m).den ∣ calgL0 c :=
  (Finset.dvd_prod_of_mem _ (Finset.mem_univ m)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ m, (calgQ c k m).den) (Finset.mem_univ k))

/-- Paper: parameter block of c:pisot-lower. The integral vector `A'`. -/
def calgAp (k : Fin (dimP β)) : ℤ := calgClear (calgL0 c) (calgQ c k (calgIdx0 β))

/-- Paper: parameter block of c:pisot-lower. The integral `d × (d − 1)` matrix `B`. -/
def calgB : Matrix (Fin (dimP β)) (Fin (dimP β - 1)) ℤ :=
  Matrix.of fun k i => calgClear (calgL0 c) (calgQ c k (calgIdxS β i))

theorem calgAp_cast (k : Fin (dimP β)) :
    ((calgAp c k : ℤ) : ℚ) = calgL0 c * calgQ c k (calgIdx0 β) :=
  calgClear_cast (calg_den_dvd_L0 c _ _)

theorem calgB_cast (k : Fin (dimP β)) (i : Fin (dimP β - 1)) :
    ((calgB c k i : ℤ) : ℚ) = calgL0 c * calgQ c k (calgIdxS β i) :=
  calgClear_cast (calg_den_dvd_L0 c _ _)

theorem calg_real_eq_sum_repr (x : Fld β) :
    ((x : Fld β) : ℝ) = ∑ m, ((pbasis β).basis.repr x m : ℝ) * β ^ (m : ℕ) := by
  conv_lhs => rw [← (pbasis β).basis.sum_repr x]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pbasis_apply, Rat.smul_def]
  push_cast
  rfl

theorem calg_emb_eq_sum_repr (σ : Emb β) (x : Fld β) :
    σ x = ∑ m, ((pbasis β).basis.repr x m : ℂ) * σ (gen β) ^ (m : ℕ) := by
  conv_lhs => rw [← (pbasis β).basis.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pbasis_apply, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, eq_ratCast]

/-- Paper: parameter block of c:pisot-lower. `ω_c = (−1/c, 0) = (A' + Bα)/L_0` in lattice
coordinates, `α = (β, …, β^{d−1})`. -/
theorem calg_omega_decomp (k : Fin (dimP β)) :
    physPoint β (-1 / (c : ℝ)) k =
      ((calgAp c k : ℝ) + ∑ i, (calgB c k i : ℝ) * β ^ ((i : ℕ) + 1)) / calgL0 c := by
  have hL : (0 : ℝ) < calgL0 c := by exact_mod_cast calgL0_pos c
  have h1 : physPoint β (-1 / (c : ℝ)) k = ((-(dualB β k) / c : Fld β) : ℝ) := by
    simp only [physPoint, Pisot.eta]
    push_cast
    ring
  rw [h1, calg_real_eq_sum_repr, calg_sum_split, eq_div_iff hL.ne', add_mul, Finset.sum_mul]
  have hA : ((calgAp c k : ℤ) : ℝ) = calgL0 c * calgQ c k (calgIdx0 β) := by
    exact_mod_cast calgAp_cast c k
  have hB : ∀ i, ((calgB c k i : ℤ) : ℝ) = calgL0 c * calgQ c k (calgIdxS β i) := fun i => by
    exact_mod_cast calgB_cast c k i
  rw [hA]
  simp_rw [hB]
  congr 1
  · simp [calgIdx0, calgQ]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [calgIdxS, calgQ]
    ring

/-! ### Rows `kB` -/

theorem calg_repr_calgXi_div (k : Fin (dimP β) → ℤ) (m : Fin (dimP β)) :
    (pbasis β).basis.repr (calgXi β k / c) m = -∑ j, (k j : ℚ) * calgQ c j m := by
  have : calgXi β k / c = -∑ j, ((k j : ℚ)) • (-(dualB β j) / c) := by
    rw [calgXi_eq_sum_smul, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_div_assoc, neg_div, smul_neg, neg_neg]
  rw [this, map_neg, map_sum]
  simp [calgQ]

/-- The entries of `kB` are `−L_0` times the coordinates of `ξ(k)/c` at `β^{i+1}`. -/
theorem calg_rowB_apply (k : Fin (dimP β) → ℤ) (i : Fin (dimP β - 1)) :
    (((k ᵥ* calgB c) i : ℤ) : ℚ) =
      -(calgL0 c * (pbasis β).basis.repr (calgXi β k / c) (calgIdxS β i)) := by
  rw [calg_repr_calgXi_div]
  simp only [vecMul, dotProduct, calgB, Matrix.of_apply]
  push_cast
  rw [mul_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [calgClear_cast (calg_den_dvd_L0 c _ _)]
  ring

theorem calg_mem_rat_iff (x : Fld β) :
    (∃ q : ℚ, x = algebraMap ℚ (Fld β) q) ↔
      ∀ i : Fin (dimP β - 1), (pbasis β).basis.repr x (calgIdxS β i) = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ i
    have h1 : algebraMap ℚ (Fld β) q = q • (pbasis β).basis (calgIdx0 β) := by
      rw [pbasis_apply]; simp [calgIdx0, Algebra.smul_def]
    rw [h1, map_smul, Basis.repr_self]
    simp [calgIdx0, calgIdxS, Fin.ext_iff]
  · intro h
    refine ⟨(pbasis β).basis.repr x (calgIdx0 β), ?_⟩
    conv_lhs => rw [← (pbasis β).basis.sum_repr x]
    rw [calg_sum_split]
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero]
    rw [pbasis_apply]
    simp [calgIdx0, Algebra.smul_def]

/-- Paper: parameter block of c:pisot-lower. `kB = 0` if and only if `ξ(k)/c ∈ ℚ`. -/
theorem calg_rowB_eq_zero_iff (k : Fin (dimP β) → ℤ) :
    k ᵥ* calgB c = 0 ↔ ∃ q : ℚ, calgXi β k / c = algebraMap ℚ (Fld β) q := by
  have hL : (calgL0 c : ℚ) ≠ 0 := by exact_mod_cast (calgL0_pos c).ne'
  rw [calg_mem_rat_iff]
  constructor
  · intro h i
    have := calg_rowB_apply c k i
    rw [h, Pi.zero_apply, Int.cast_zero, zero_eq_neg, mul_eq_zero] at this
    exact this.resolve_left hL
  · intro h
    funext i
    have := calg_rowB_apply c k i
    rw [h i, mul_zero, neg_zero] at this
    exact_mod_cast this

/-- Paper: parameter block of c:pisot-lower. `|(ξ(k)/c)^σ − ξ(k)/c| ≤ C |kB|`. -/
theorem calg_rowB_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin (dimP β) → ℤ) (σ : Emb β),
      ‖σ (calgXi β k / c) - (((calgXi β k / c : Fld β) : ℝ) : ℂ)‖ ≤ C * ‖k ᵥ* calgB c‖ := by
  set M : ℝ := ∑ τ : Emb β, ‖τ (gen β)‖ + 1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ τ : Emb β, ‖τ (gen β)‖ := by positivity
    simp only [M]; linarith
  have hMσ : ∀ σ : Emb β, ‖σ (gen β)‖ ≤ M := fun σ => calg_norm_emb_gen_le σ
  have hMβ : |β| ≤ M := by
    have := hMσ (realEmb β)
    rwa [realEmb_apply, coe_gen, Complex.norm_real, Real.norm_eq_abs] at this
  have hL : (1 : ℝ) ≤ calgL0 c := by exact_mod_cast calgL0_pos c
  refine ⟨2 * (dimP β) * M ^ dimP β + 1, by positivity, fun k σ => ?_⟩
  set x : Fld β := calgXi β k / c
  have hr : ∀ i, |((pbasis β).basis.repr x (calgIdxS β i) : ℝ)| ≤ ‖k ᵥ* calgB c‖ := fun i => by
    have h1 := calg_rowB_apply c k i
    have h2 : (((k ᵥ* calgB c) i : ℤ) : ℝ) =
        -(calgL0 c * ((pbasis β).basis.repr x (calgIdxS β i) : ℝ)) := by exact_mod_cast h1
    have h3 := calg_abs_le_norm (k ᵥ* calgB c) i
    rw [h2, abs_neg, abs_mul, abs_of_pos (by linarith)] at h3
    have h4 : 0 ≤ |((pbasis β).basis.repr x (calgIdxS β i) : ℝ)| := abs_nonneg _
    nlinarith
  have hdiff : σ x - ((x : ℝ) : ℂ) = ∑ i : Fin (dimP β - 1),
      (((pbasis β).basis.repr x (calgIdxS β i) : ℝ) : ℂ) *
        (σ (gen β) ^ ((i : ℕ) + 1) - ((β ^ ((i : ℕ) + 1) : ℝ) : ℂ)) := by
    rw [calg_emb_eq_sum_repr σ x, calg_real_eq_sum_repr x, calg_sum_split, calg_sum_split]
    push_cast
    simp only [calgIdx0, calgIdxS, pow_zero, mul_one]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin (dimP β - 1), ‖(((pbasis β).basis.repr x (calgIdxS β i) : ℝ) : ℂ) *
      (σ (gen β) ^ ((i : ℕ) + 1) - ((β ^ ((i : ℕ) + 1) : ℝ) : ℂ))‖ ≤
      ‖k ᵥ* calgB c‖ * (2 * M ^ dimP β) := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hr i) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    have hi : (i : ℕ) + 1 ≤ dimP β := by have := i.2; omega
    have e1 : ‖σ (gen β) ^ ((i : ℕ) + 1)‖ ≤ M ^ dimP β := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hMσ σ) _).trans (pow_le_pow_right₀ hM1 hi)
    have e2 : ‖(((β ^ ((i : ℕ) + 1) : ℝ)) : ℂ)‖ ≤ M ^ dimP β := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hMβ _).trans (pow_le_pow_right₀ hM1 hi)
    linarith
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((dimP β - 1 : ℕ) : ℝ) ≤ dimP β := by exact_mod_cast Nat.sub_le _ _
  have h0 : 0 ≤ ‖k ᵥ* calgB c‖ * (2 * M ^ dimP β) := by positivity
  have h00 : 0 ≤ ‖k ᵥ* calgB c‖ := norm_nonneg _
  nlinarith

/-- Paper: parameter block of c:pisot-lower. The character `k` at `ω_c`:
`−ξ(k)/c = (k·A' + (kB)·α)/L_0`. -/
theorem calg_omega_char (k : Fin (dimP β) → ℤ) :
    -(xiF β k / (c : ℝ)) =
      (((k ⬝ᵥ calgAp c : ℤ) : ℝ) + ∑ i, (((k ᵥ* calgB c) i : ℤ) : ℝ) * β ^ ((i : ℕ) + 1)) /
        calgL0 c := by
  have hL : (0 : ℝ) < calgL0 c := by exact_mod_cast calgL0_pos c
  rw [eq_div_iff hL.ne']
  have h := calg_dot_physPoint (β := β) k (-1 / (c : ℝ))
  have h' : -(xiF β k / (c : ℝ)) * calgL0 c = ∑ i, (k i : ℝ) *
      ((calgAp c i : ℝ) + ∑ j, (calgB c i j : ℝ) * β ^ ((j : ℕ) + 1)) := by
    rw [show -(xiF β k / (c : ℝ)) = -1 / (c : ℝ) * xiF β k by ring, ← h, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [calg_omega_decomp c i, mul_assoc, div_mul_cancel₀ _ hL.ne']
  rw [h']
  simp only [dotProduct, vecMul]
  push_cast
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Paper: parameter block of c:pisot-lower. `B` has rank `d − 1`: its columns are linearly
independent over `ℚ`. -/
theorem calg_B_rank (hc : c ≠ 0) (y : Fin (dimP β - 1) → ℚ)
    (hy : (calgB c).map (Int.cast : ℤ → ℚ) *ᵥ y = 0) : y = 0 := by
  have hL : (calgL0 c : ℚ) ≠ 0 := by exact_mod_cast (calgL0_pos c).ne'
  have hQ : ∀ k, ∑ i, calgQ c k (calgIdxS β i) * y i = 0 := fun k => by
    have := congrFun hy k
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
    simp_rw [calgB, Matrix.of_apply, calgClear_cast (calg_den_dvd_L0 c _ _), mul_assoc,
      ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left hL
  funext i0
  -- write `β^{i0+1}` in the basis `−β^∨_k/c`
  set x : Fld β := (pbasis β).basis (calgIdxS β i0)
  set a : Fin (dimP β) → ℚ := fun k => (dualB β).repr (-(c * x)) k
  have hx : x = ∑ k, a k • (-(dualB β k) / c) := by
    have h1 := (dualB β).sum_repr (-(c * x))
    have : ∑ k, a k • (-(dualB β k) / c) = -(∑ k, a k • dualB β k) / c := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_div_assoc, neg_div, smul_neg]
    rw [this, h1, neg_neg, mul_div_cancel_left₀ _ hc]
  have hrepr : ∀ m, (pbasis β).basis.repr x m = ∑ k, a k * calgQ c k m := fun m => by
    conv_lhs => rw [hx]
    rw [map_sum]
    simp [calgQ]
  have key : ∑ i, (pbasis β).basis.repr x (calgIdxS β i) * y i = 0 := by
    simp_rw [hrepr, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hQ, mul_zero, Finset.sum_const_zero]
  simp only [x, Basis.repr_self, Finsupp.single_apply] at key
  rw [Finset.sum_eq_single i0 (fun j _ hj => by
      rw [ite_eq_right_iff.2 (fun h => absurd
        (Fin.ext (by simp [calgIdxS, Fin.ext_iff] at h; omega) : j = i0) hj), zero_mul])
      (by simp)] at key
  simpa using key

/-- Paper: parameter block of c:pisot-lower. Every column of `B` has nonzero physical
component. -/
theorem calg_B_col_phys_ne_zero (hc : c ≠ 0) (i : Fin (dimP β - 1)) :
    ∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ) ≠ 0 := by
  intro h
  have h0 := int_coords_eq_zero (fun k => calgB c k i) h
  have := calg_B_rank c hc (Pi.single i 1) (by
    funext k
    have hk := congrFun h0 k
    simp only [Pi.zero_apply] at hk
    simp [mulVec, dotProduct, Pi.single_apply, hk])
  have h1 := congrFun this i
  simp at h1

end GelfondSarnak.PisotNumeration
