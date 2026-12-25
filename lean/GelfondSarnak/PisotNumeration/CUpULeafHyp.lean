import GelfondSarnak.PisotNumeration.CUpULeaf

/-!
# The leaf hypotheses of c:upper-tree

Paper: c:upper-tree, c:leaf-linearization and c:tent-draw: the leaf claims give the
linearization hypothesis of the leaf system for all leaf values in the doubled ranges, and the
tent laws give the displacement `≤ 2 b' Q^{-24}` of every slope at all future values.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ) (F₀ : ℝ)

/-- The datum of the leaf system. -/
def data (T : ℕ) (tw : MvPolynomial (Fin 2) ℝ) (f : D.ι → Fin p.nS → (Fin p.d → ℝ) → ℂ) :
    CUpTData D.ι p.ng p.nS p.d :=
  ⟨T, D.dst, tw, D.P, D.grp, D.v, f⟩

theorem zO_leaf (ι0 : D.IntV) (y : Fin p.K → ℤ) (e : Fin p.K) (he : y e = 0) :
    D.zO τL ι0 y (p.leafNode e) = D.Xint τL ι0 + ∑ e', D.Dn τL ι0 (p.leafNode e') * y e' := by
  rw [zO_eq, Tv_leaf, he, mul_zero, sub_zero, Xp_split]

/-- Paper: c:leaf-linearization. The leaf claims give the linearization hypothesis. -/
theorem leaf_hlin (hht : ∀ b, 0 ≤ D.ht b ∧ D.ht b ≤ p.Lstar) {T : ℕ} {δ : Fin p.n → ℝ}
    (hcl : ∀ i, D.Claim τL T (fun e => 2 * (D.Yl F₀ e : ℝ)) δ i)
    (tw : MvPolynomial (Fin 2) ℝ) (f : D.ι → Fin p.nS → (Fin p.d → ℝ) → ℂ) :
    let L := D.leafSys τL F₀
    let Dt := D.data T tw f
    ∀ (e : Fin L.K) (b : D.ι), L.leafOf b = e → ∀ (j : Fin p.nS) (ι0 : L.Int),
      L.intLaw.weight ι0 ≠ 0 → ∀ u : Fin L.K → ℤ, u e = 0 → (∀ e', |u e'| ≤ 2 * (L.Y e' : ℤ)) →
      ∀ t : ℤ, 1 ≤ t → t ≤ Dt.T → ∀ i, 2 ≤ i → i ≤ p.s → ∀ m,
        circleNorm ((L.S ι0 e : ℝ) ^ i * (Polynomial.hasseDeriv i (Dt.P (Dt.grp b) j)).eval
          (((L.Xint ι0 + ∑ e', L.S ι0 e' * u e' : ℤ) : ℝ) + (Dt.dst : ℝ) * t) * Dt.v b m) ≤
          δ (p.leafNode e) := by
  intro L Dt e b hb j ι0 _ u he hu t ht1 htT i hi2 his m
  have hband : D.inBand b (p.leafNode e) := by
    have := D.leafOf_spec hht b
    change D.leafOf b = e at hb
    rwa [hb] at this
  have hy : ∀ e', |(u e' : ℝ)| ≤ 2 * (D.Yl F₀ e' : ℝ) := by
    intro e'
    have := hu e'
    have : |u e'| ≤ 2 * (D.Yl F₀ e' : ℤ) := this
    exact_mod_cast this
  have hord : (p.nd (p.leafNode e)).order + 1 ≤ i := by
    have := p.leaf_order (e : Fin p.K); omega
  have h := hcl (p.leafNode e) ι0 u hy t ht1 htT b hband j i hord his m
  rw [D.zO_leaf τL ι0 u e he] at h
  exact h

/-- The inputs `(t, y_{e'})` of the slope polynomial; the earlier leaves get input `0`. -/
def linp (e : Fin p.K) (yv : Fin p.K → ℤ) (t : ℤ) : Fin (1 + p.K) → ℤ :=
  fun q => if hq : q.val = 0 then t else
    if e.val < q.val - 1 then yv ⟨q.val - 1, by have := q.isLt; omega⟩ else 0

theorem lsteps_sum (ι0 : D.IntV) (e : Fin p.K) (yv : Fin p.K → ℤ) (t : ℤ) :
    ∑ q, D.lsteps τL ι0 e q * ((linp e yv t q : ℤ) : ℝ) =
      (((∑ e' ∈ Finset.univ.filter (fun e' : Fin p.K => e.val < e'.val),
        D.Dn τL ι0 (p.leafNode e') * yv e' : ℤ)) : ℝ) + (D.dst : ℝ) * t := by
  have hsplit := Fin.sum_univ_succ (n := p.K)
    (fun q : Fin (p.K + 1) => D.lsteps τL ι0 e (Fin.cast (Nat.add_comm _ _) q) *
      ((linp e yv t (Fin.cast (Nat.add_comm _ _) q) : ℤ) : ℝ))
  have hre : ∑ q, D.lsteps τL ι0 e q * ((linp e yv t q : ℤ) : ℝ) =
      ∑ q : Fin (p.K + 1), D.lsteps τL ι0 e (Fin.cast (Nat.add_comm _ _) q) *
        ((linp e yv t (Fin.cast (Nat.add_comm _ _) q) : ℤ) : ℝ) :=
    (Fintype.sum_equiv (finCongr (Nat.add_comm _ _)) _ _ (fun q => by
      simp [finCongr])).trans rfl
  rw [hre, hsplit]
  have h0 : D.lsteps τL ι0 e (Fin.cast (Nat.add_comm _ _) 0) *
      ((linp e yv t (Fin.cast (Nat.add_comm _ _) 0) : ℤ) : ℝ) = (D.dst : ℝ) * t := by
    unfold lsteps linp; simp
  rw [h0, add_comm]
  congr 1
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e' _
  unfold lsteps linp
  simp only [Fin.coe_cast, Fin.val_succ, Nat.add_one_ne_zero, dif_neg,
    Nat.add_sub_cancel, not_false_eq_true]
  split_ifs with h
  · rfl
  · simp

/-- Paper: c:tent-draw and c:upper-tree. The displacement of the leaf returns. -/
theorem leaf_hret (hP : ∀ g j, (D.P g j).natDegree ≤ p.s) (hQ : 2 ≤ D.Q) {T : ℕ}
    (hT : ∀ e, (T : ℝ) ≤ D.Ul F₀ e) (hU : ∀ e, 1 ≤ D.Ul F₀ e)
    (hY : ∀ e e' : Fin p.K, e.val < e'.val → (D.Yl F₀ e' : ℝ) ≤ D.Ul F₀ e)
    (e : Fin p.K) (b : D.ι) (j : Fin p.nS) (ι0 : D.IntV) (z : ℤ) (q q' : Fin (D.Bl F₀ e))
    (hq : (D.lawOf τL F₀ e b j ι0 z).weight q ≠ 0) (hq' : (D.lawOf τL F₀ e b j ι0 z).weight q' ≠ 0)
    (yv : Fin p.K → ℤ) (hyv : ∀ e', 1 ≤ yv e' ∧ yv e' ≤ D.Yl F₀ e') (t : ℤ) (ht1 : 1 ≤ t)
    (htT : t ≤ T) (m : Fin p.d) :
    circleNorm ((((1 : ℕ) : ℝ) * ((q.val : ℝ) - q'.val)) * ((D.Dn τL ι0 (p.leafNode e) : ℝ) *
        (Polynomial.hasseDeriv 1 (D.P (D.grp b) j)).eval
          (((z + ∑ e' ∈ Finset.univ.filter (fun e' : Fin p.K => e.val < e'.val),
            D.Dn τL ι0 (p.leafNode e') * yv e' : ℤ) : ℝ) + (D.dst : ℝ) * t) * D.v b m)) ≤
      ((1 + p.K + (p.s - 1)).choose (p.s - 1) : ℝ) * 2 * (D.Q ^ 24)⁻¹ := by
  have hspec := cupUTent_spec (D.Bl_pos F₀ e) p.s (D.slopeList τL ι0 e b j z) hQ (hU e)
  have hdisp := hspec.1 q q' hq hq'
  set ρ := cupLeafRadius D.Q (D.Ul F₀ e) p.s with hρ
  have hρpos : 0 < ρ := cupLeafRadius_pos (by linarith) (hU e) p.s
  have hcoef := formalCoefficientList_controls_all (one_le_s (p := p)) (D.slope τL ι0 e b j z)
    (fun m' => by
      unfold slope
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact formalDerivativePolynomial_degree _ (hP _ _) _ _ _ _)
    (scale := ((q.val : ℝ) - q'.val)) (gap := 2 * ρ) (by positivity)
    (fun i => by rw [mul_comm]; exact hdisp i) m
  have hz : ∀ i, |((linp e yv t i : ℤ) : ℝ)| ≤ D.Ul F₀ e := by
    intro i
    unfold linp
    split_ifs with h0 h1
    · rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ t))]
      exact le_trans (by exact_mod_cast htT) (hT e)
    · have := hyv ⟨i.val - 1, by have := i.isLt; omega⟩
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ _))]
      exact le_trans (by exact_mod_cast this.2) (hY e _ h1)
    · simp only [Int.cast_zero, abs_zero]; linarith [hU e]
  have heval := Local.formal_return_eval_le (degree := p.s - 1) (D.slope τL ι0 e b j z m)
    (by
      unfold slope
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact formalDerivativePolynomial_degree _ (hP _ _) _ _ _ _)
    (linp e yv t) (hU e) (by positivity) hz hcoef
  unfold slope at heval
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, formalDerivativePolynomial_eval,
    cupU_dividedDerivative_eq, D.lsteps_sum τL ι0 e yv t] at heval
  have hval : ((1 + p.K + (p.s - 1)).choose (p.s - 1) : ℝ) * D.Ul F₀ e ^ (p.s - 1) * (2 * ρ) =
      ((1 + p.K + (p.s - 1)).choose (p.s - 1) : ℝ) * 2 * (D.Q ^ 24)⁻¹ := by
    rw [hρ]; unfold cupLeafRadius
    have : D.Ul F₀ e ^ (p.s - 1) ≠ 0 := by have := hU e; positivity
    field_simp
  rw [hval] at heval
  refine le_trans (le_of_eq ?_) heval
  congr 1
  push_cast
  ring_nf

end CUpUDat

end GelfondSarnak.PisotNumeration
