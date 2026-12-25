import GelfondSarnak.Pisot.MarkerAux

/-!
# The companion action and changes of level (Appendix C, Section `c:geometry`)

* a coordinate vector is recovered from its physical value and its conjugates
  (`coord_eq_sum_conjF`, `eq_zero_of_conjF`);
* the integral matrix `A` of multiplication by `β` in the power basis (`Amul` on `ℝ^d`, `AmulZ`
  on `ℤ^d`): `phys(Aλ) = β·phys(λ)`, `σ(Aλ) = σ(β)·σ(λ)`, `A ℤ^d ⊆ ℤ^d`;
* `A·physPoint(s) = physPoint(βs)`; hence the points of the physical ray at the levels `h ≤ R`
  are images of the level-`R` point: `physPoint(−x/β^h) = A^{R−h} physPoint(−x/β^R)`
  (`physPoint_level`). This is `A p_{h+1} = p_h` in the definition of the solenoid.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem conjF_realEmb (l : Fin (dimP β) → ℝ) : conjF β (realEmb β) l = (phys β l : ℂ) := by
  unfold conjF phys
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realEmb_apply, coe_gen]

/-- A coordinate vector is recovered from its conjugates: `λ_j = ∑_σ σ(λ) σ(β^∨_j)`. -/
theorem coord_eq_sum_conjF (l : Fin (dimP β) → ℝ) (j : Fin (dimP β)) :
    ((l j : ℝ) : ℂ) = ∑ σ : Emb β, conjF β σ l * σ (dualB β j) := by
  unfold conjF
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ k : Fin (dimP β), ∑ σ : Emb β, ((l k : ℝ) : ℂ) * σ (gen β) ^ (k : ℕ) *
      σ (dualB β j) = ((l k : ℝ) : ℂ) * (if k = j then 1 else 0) := by
    intro k
    have ht := trace_eq_sum (β := β) (dualB β j * gen β ^ (k : ℕ))
    rw [trace_dualB_mul] at ht
    rw [show (if k = j then (1 : ℂ) else 0) = ((if k = j then (1 : ℚ) else 0 : ℚ) : ℂ) by
      split_ifs <;> simp, ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_pow]
    ring
  simp_rw [h]
  simp

theorem eq_zero_of_conjF {l : Fin (dimP β) → ℝ} (hl : ∀ σ : Emb β, conjF β σ l = 0) : l = 0 := by
  funext j
  have := coord_eq_sum_conjF l j
  simp only [hl, zero_mul, Finset.sum_const_zero] at this
  exact_mod_cast this

theorem eq_of_conjF {l m : Fin (dimP β) → ℝ} (h : ∀ σ : Emb β, conjF β σ l = conjF β σ m) :
    l = m := by
  have := eq_zero_of_conjF (l := l - m) fun σ => by rw [conjF_sub, h σ, sub_self]
  exact sub_eq_zero.1 this

/-! ### The companion action -/

omit [Fact (IsIntegral ℤ β)] in
theorem pow_succ_mem_adjoin (k : ℕ) : β ^ (k + 1) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  have hb : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.subset_adjoin rfl
  exact Subalgebra.pow_mem _ hb _

/-- The integer coordinates of `β^{k+1}`: the `k`-th column of the companion matrix. -/
def compCol (k : Fin (dimP β)) : Fin (dimP β) → ℤ :=
  (exists_int_coords (β := β) (pow_succ_mem_adjoin (β := β) k)).choose

theorem compCol_spec (k : Fin (dimP β)) :
    β ^ ((k : ℕ) + 1) = ∑ i, (compCol k i : ℝ) * β ^ (i : ℕ) :=
  (exists_int_coords (β := β) (pow_succ_mem_adjoin (β := β) k)).choose_spec

theorem ofCoords_compCol (k : Fin (dimP β)) : ofCoords β (compCol k) = gen β ^ ((k : ℕ) + 1) := by
  apply Subtype.val_injective
  show ((ofCoords β (compCol k) : Fld β) : ℝ) = ((gen β ^ ((k : ℕ) + 1) : Fld β) : ℝ)
  rw [coe_ofCoords, ← compCol_spec]
  push_cast
  rfl

/-- Multiplication by `β` on coordinate vectors. -/
def Amul (l : Fin (dimP β) → ℝ) : Fin (dimP β) → ℝ :=
  fun i => ∑ k, (compCol k i : ℝ) * l k

/-- Multiplication by `β` on integer coordinate vectors. -/
def AmulZ (c : Fin (dimP β) → ℤ) : Fin (dimP β) → ℤ :=
  fun i => ∑ k, compCol k i * c k

theorem Amul_intCast (c : Fin (dimP β) → ℤ) :
    Amul (fun k => (c k : ℝ)) = fun i => ((AmulZ c i : ℤ) : ℝ) := by
  funext i
  unfold Amul AmulZ
  push_cast
  rfl

theorem Amul_add (l m : Fin (dimP β) → ℝ) : Amul (l + m) = Amul l + Amul m := by
  funext i
  unfold Amul
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem phys_Amul (l : Fin (dimP β) → ℝ) : phys β (Amul l) = β * phys β l := by
  unfold phys Amul
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := compCol_spec (β := β) k
  calc ∑ i, (compCol k i : ℝ) * l k * β ^ (i : ℕ) = l k * ∑ i, (compCol k i : ℝ) * β ^ (i : ℕ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = β * (l k * β ^ (k : ℕ)) := by rw [← this, pow_succ]; ring

theorem conjF_Amul (σ : Emb β) (l : Fin (dimP β) → ℝ) :
    conjF β σ (Amul l) = σ (gen β) * conjF β σ l := by
  unfold conjF Amul
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := conjF_intVec σ (compCol (β := β) k)
  rw [ofCoords_compCol, map_pow] at h
  unfold conjF at h
  calc ∑ i, (compCol k i : ℂ) * (l k : ℂ) * σ (gen β) ^ (i : ℕ) =
      (l k : ℂ) * ∑ i, ((compCol k i : ℝ) : ℂ) * σ (gen β) ^ (i : ℕ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
    _ = σ (gen β) * ((l k : ℂ) * σ (gen β) ^ (k : ℕ)) := by rw [h, pow_succ]; ring

/-- `A·physPoint(s) = physPoint(βs)`. -/
theorem Amul_physPoint (s : ℝ) : Amul (physPoint β s) = physPoint β (β * s) := by
  refine eq_of_conjF fun σ => ?_
  by_cases hσ : σ = realEmb β
  · subst hσ
    rw [conjF_realEmb, conjF_realEmb, phys_Amul, phys_physPoint, phys_physPoint]
  · rw [conjF_Amul, conjF_physPoint σ hσ, conjF_physPoint σ hσ, mul_zero]

theorem Amul_iterate_physPoint (s : ℝ) (m : ℕ) :
    Amul^[m] (physPoint β s) = physPoint β (β ^ m * s) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Amul_physPoint, ih, pow_succ, mul_assoc]

/-- The point of the physical ray at the level `h ≤ R` is the image of the level-`R` point under
`A^{R−h}`. -/
theorem physPoint_level (hβ : 1 < β) (x : ℝ) {h R : ℕ} (hhR : h ≤ R) :
    physPoint β (-(x / β ^ h)) = Amul^[R - h] (physPoint β (-(x / β ^ R))) := by
  rw [Amul_iterate_physPoint]
  congr 1
  have : β ^ R = β ^ (R - h) * β ^ h := by rw [← pow_add, Nat.sub_add_cancel hhR]
  rw [this]
  have : β ^ h ≠ 0 := pow_ne_zero _ (by linarith)
  have : β ^ (R - h) ≠ 0 := pow_ne_zero _ (by linarith)
  field_simp

theorem Amul_iterate_intCast (c : Fin (dimP β) → ℤ) (m : ℕ) :
    Amul^[m] (fun k => (c k : ℝ)) = fun i => (((AmulZ^[m] c) i : ℤ) : ℝ) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Amul_intCast, ih, Function.iterate_succ_apply]

end

end GelfondSarnak.Pisot
