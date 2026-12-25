import GelfondSarnak.Pisot.Companion
import GelfondSarnak.Pisot.Marker
import GelfondSarnak.Pisot.FrameXi

/-!
# Lift of the high word (Appendix C, Lemma `c:quotient-lift`)

With `D₀ = ord Ξ(1)` and the point `x_v = p_R(v/D₀)` at the level `R`, the actual point at a level
`h ≤ R` is `D₀ A^{R−h} x_v` (`physPoint_level_scaled`). Replacing `x_v` by a lattice translate
changes `D₀ A^{R−h} x_v` by `D₀ ℤ^d`, since `A` is integral. At a marker the forced lift
`Y_{h−J₀} = β^{J₀}(t − ∑ c_k β^k)` is therefore determined modulo `D₀ ℤ[β]` by any lift of the torus
point, and so is `Ξ(Y_{h−J₀})`; the remainder `r_{h−J₀}` is an affine function of the chart
(`quotientLift`). "Thus `x_v` and its marker chart recover `Y_l mod D₀𝒪`."
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem physPoint_mul (a s : ℝ) : physPoint β (a * s) = a • physPoint β s := by
  funext k
  simp only [physPoint, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem Amul_smul (a : ℝ) (l : Fin (dimP β) → ℝ) : Amul (a • l) = a • Amul l := by
  funext i
  unfold Amul
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem Amul_iterate_smul (a : ℝ) (l : Fin (dimP β) → ℝ) (m : ℕ) :
    Amul^[m] (a • l) = a • Amul^[m] l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Amul_smul, ih, Function.iterate_succ_apply]

theorem Amul_iterate_add (l l' : Fin (dimP β) → ℝ) (m : ℕ) :
    Amul^[m] (l + l') = Amul^[m] l + Amul^[m] l' := by
  induction m generalizing l l' with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Amul_add, ih, Function.iterate_succ_apply,
      Function.iterate_succ_apply]

/-- The actual point at the level `h ≤ R` is `D A^{R−h}` applied to the point `p_R(x/D)`. -/
theorem physPoint_level_scaled (hβ : 1 < β) (x : ℝ) {D : ℝ} (hD : D ≠ 0) {h R : ℕ}
    (hhR : h ≤ R) :
    physPoint β (-(x / β ^ h)) = D • Amul^[R - h] (physPoint β (-(x / (D * β ^ R)))) := by
  rw [← Amul_iterate_smul, ← physPoint_mul]
  have hR : β ^ R ≠ 0 := pow_ne_zero _ (by linarith)
  have : D * -(x / (D * β ^ R)) = -(x / β ^ R) := by field_simp
  rw [this, physPoint_level hβ x hhR]

/-- A lattice translate of the lift moves the image by an integer vector. -/
theorem Amul_iterate_lift (y : Fin (dimP β) → ℝ) (m : Fin (dimP β) → ℤ) (j : ℕ) :
    Amul^[j] (y + fun k => (m k : ℝ)) = Amul^[j] y + fun k => ((AmulZ^[j] m) k : ℝ) := by
  rw [Amul_iterate_add, Amul_iterate_intCast]

omit [Fact (IsIntegral ℤ β)] in
theorem adjoin_le_zinv (hP : IsPisot β) : Algebra.adjoin ℤ ({β} : Set ℝ) ≤ ZInv β :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem_zinv_self hP.1 (by linarith [hP.2.1])))

omit [Fact (IsIntegral ℤ β)] in
theorem intSum_mem_adjoin {ι : Type} [Fintype ι] (c : ι → ℤ) (e : ι → ℕ) :
    ∑ k, (c k : ℝ) * β ^ e k ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  have hb : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.subset_adjoin rfl
  exact Subalgebra.sum_mem _ fun k _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.pow_mem _ hb _)

variable {q : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

/-- The quotient modulus `D₀ = ord Ξ(1)`. -/
def D0 (hq : 0 < q) : ℕ := orderOf (F.xi hq 1)

omit [Fact (IsIntegral ℤ β)] in
theorem D0_pos (hq : 0 < q) : 0 < F.D0 hq := orderOf_pos _

omit [Fact (IsIntegral ℤ β)] in
theorem xi_add_order (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) (hq : 0 < q)
    {Y z : ℝ} (hY : Y ∈ ZInv β) (hz : z ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    F.xi hq (Y + (F.D0 hq : ℝ) * z) = F.xi hq Y := by
  have hz' : (F.D0 hq : ℝ) * z ∈ ZInv β :=
    adjoin_le_zinv hP (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) hz)
  rw [F.xi_add hW hP hqβ hq hY hz', D0, F.xi_order hW hP hqβ hq hz, mul_one]

/-- Paper, Appendix C, Lemma `c:quotient-lift` (lift of the high word). Let `J₀, t, v, ε` be the
data of the affine marker (`marker`), `D₀ = ord Ξ(1)` and `x_v = p_R(x/D₀)`. If a lattice translate
`x_v + m` of the point satisfies the marker condition at the level `h` with the integer vector
`c`, i.e. `D₀A^{R−h}(x_v + m)` lies within `ε` of `p(t + vβ^{−J₀}) + c`, then
`Ξ(Y_{h−J₀}) = Ξ(β^{J₀}(t − ∑ c_k β^k))` and the remainder is the affine function
`r_{h−J₀} = −β^{J₀}(phys(D₀A^{R−h}(x_v + m) − c) + t)` of the chart, with `v/2 < r_{h−J₀} < 2v`. -/
theorem quotientLift (hW : WeakFiniteness) (hP : IsPisot β) (hqβ : ⌊β⌋₊ < q) (hq : 0 < q)
    {J₀ : ℕ} {t v ε : ℝ}
    (hmk : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v)
    {x : ℝ} (hx : 0 ≤ x) {h R : ℕ} (hJh : J₀ ≤ h) (hhR : h ≤ R) (m c : Fin (dimP β) → ℤ)
    (hc : ∀ k, |((F.D0 hq : ℝ) • Amul^[R - h]
        (physPoint β (-(x / ((F.D0 hq : ℝ) * β ^ R))) + fun k => (m k : ℝ))) k -
        physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) :
    F.xi hq (Yh β x (h - J₀)) = F.xi hq (β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ))) ∧
    rh β x (h - J₀) = -(β ^ J₀ * (phys β ((F.D0 hq : ℝ) • Amul^[R - h]
        (physPoint β (-(x / ((F.D0 hq : ℝ) * β ^ R))) + fun k => (m k : ℝ)) -
          fun k => (c k : ℝ)) + t)) ∧
    v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v := by
  have hβ : 1 < β := hP.2.1
  set D : ℕ := F.D0 hq with hDdef
  have hD : (D : ℝ) ≠ 0 := by have := F.D0_pos hq; positivity
  set y := physPoint β (-(x / ((D : ℝ) * β ^ R))) with hy
  set P := physPoint β (-(x / β ^ h)) with hP'
  set mv : Fin (dimP β) → ℤ := fun k => (D : ℤ) * (AmulZ^[R - h] m) k with hmv
  -- the lifted point is the actual point plus an integer vector
  have hL : (D : ℝ) • Amul^[R - h] (y + fun k => (m k : ℝ)) = P + fun k => (mv k : ℝ) := by
    rw [Amul_iterate_lift, smul_add, hP', physPoint_level_scaled hβ x hD hhR]
    congr 1
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, hmv]
    push_cast
    ring
  set ca : Fin (dimP β) → ℤ := c - mv with hca
  have hca' : ∀ k, |P k - physPoint β (-(t + v / β ^ J₀)) k - ca k| < ε := by
    intro k
    have := hc k
    rw [hL] at this
    simp only [Pi.add_apply] at this
    convert this using 2
    simp only [hca, Pi.sub_apply]
    push_cast
    ring
  obtain ⟨hY, hr1, hr2⟩ := hmk x hx h hJh ca hca'
  refine ⟨?_, ?_, hr1, hr2⟩
  · -- `Ξ` only sees `c` modulo `D₀`
    have hsplit : β ^ J₀ * (t - ∑ k, (ca k : ℝ) * β ^ (k : ℕ)) =
        β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) +
          (D : ℝ) * ∑ k, ((AmulZ^[R - h] m) k : ℝ) * β ^ ((k : ℕ) + J₀) := by
      simp only [hca, hmv, Pi.sub_apply]
      push_cast
      have e1 : ∑ k : Fin (dimP β), ((c k : ℝ) - (D : ℝ) * ((AmulZ^[R - h] m) k : ℝ)) * β ^ (k : ℕ) =
          ∑ k : Fin (dimP β), (c k : ℝ) * β ^ (k : ℕ) -
            ∑ k : Fin (dimP β), (D : ℝ) * ((AmulZ^[R - h] m) k : ℝ) * β ^ (k : ℕ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      have e2 : β ^ J₀ * ∑ k : Fin (dimP β), (D : ℝ) * ((AmulZ^[R - h] m) k : ℝ) * β ^ (k : ℕ) =
          (D : ℝ) * ∑ k : Fin (dimP β), ((AmulZ^[R - h] m) k : ℝ) * β ^ ((k : ℕ) + J₀) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
      rw [e1, mul_sub, mul_sub, e2]
      ring
    have hz := intSum_mem_adjoin (β := β) (AmulZ^[R - h] m) (fun k => (k : ℕ) + J₀)
    have hYmem : Yh β x (h - J₀) ∈ ZInv β := adjoin_le_zinv hP (Yh_mem x _)
    have hY'mem : β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∈ ZInv β := by
      have e : β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) = Yh β x (h - J₀) +
          (-1 : ℤ) * ((D : ℝ) * ∑ k, ((AmulZ^[R - h] m) k : ℝ) * β ^ ((k : ℕ) + J₀)) := by
        rw [hY, hsplit]; push_cast; ring
      rw [e]
      refine Subalgebra.add_mem _ hYmem (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_)
      exact adjoin_le_zinv hP (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) hz)
    rw [hY, hsplit, F.xi_add_order hW hP hqβ hq hY'mem hz]
  · -- the remainder in the chart
    have hvec : (D : ℝ) • Amul^[R - h] (y + fun k => (m k : ℝ)) - (fun k => (c k : ℝ)) =
        P - fun k => (ca k : ℝ) := by
      rw [hL]
      funext k
      simp only [Pi.add_apply, Pi.sub_apply, hca]
      push_cast
      ring
    rw [hvec, phys_sub, hP', phys_physPoint, phys_intVec]
    unfold rh
    rw [hY]
    have hpow : β ^ h = β ^ (h - J₀) * β ^ J₀ := by rw [← pow_add, Nat.sub_add_cancel hJh]
    have h1 : β ^ (h - J₀) ≠ 0 := pow_ne_zero _ (by linarith)
    have h2 : β ^ J₀ ≠ 0 := pow_ne_zero _ (by linarith)
    rw [hpow]
    field_simp
    ring

end PisotFrame

end

end GelfondSarnak.Pisot
