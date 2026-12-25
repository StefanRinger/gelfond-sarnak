import GelfondSarnak.PisotNumeration.CUpTLeafPts
import GelfondSarnak.PisotNumeration.CUpTBlock
import GelfondSarnak.Probability.Moments
import GelfondSarnak.Probability.CoordinateFubini

/-!
# The stage integrands of the leaf iteration

Paper: c:upper-tree, "Cancellation and marginal laws". At stage `k` the labels of the leaves
`< k` are removed; the cube of the first `k` leaves carries the remaining factors
`G_k = e(tw) ∏ F_l ∏_{leaf(b) ≥ k} f_b`. The final cube vertex is the history point.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

/-! ## Means -/

theorem cupT_sum_Icc_one (F : ℕ → ℂ) :
    ∀ T : ℕ, ∑ n ∈ Finset.Icc 1 T, F n = ∑ n ∈ Finset.range T, F (n + 1)
  | 0 => by simp
  | T + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, cupT_sum_Icc_one F T]

/-- The uniform mean over `[T]` as a uniform law on `Fin T`. -/
theorem cupT_cupMean_eq (T : ℕ) (hT : 0 < T) (F : ℤ → ℂ) :
    letI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    cupMean T F = (FiniteLaw.uniform (Fin T)).complex (fun t => F ((t.val : ℤ) + 1)) := by
  letI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [FiniteLaw.uniform_complex, Fintype.card_fin, cupMean,
    cupT_sum_Icc_one (fun n => F (n : ℤ)) T]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun n => F ((n : ℤ) + 1))]
  simp

/-- The interval mean on `[1, Y]` as a uniform law on `Fin Y`. -/
theorem cupT_intervalMean_eq (Y : ℕ) (hY : 0 < Y) (F : ℤ → ℂ) :
    letI : Nonempty (Fin Y) := ⟨⟨0, hY⟩⟩
    intervalMean 1 Y F = (FiniteLaw.uniform (Fin Y)).complex (fun n => F ((n.val : ℤ) + 1)) := by
  letI : Nonempty (Fin Y) := ⟨⟨0, hY⟩⟩
  rw [FiniteLaw.uniform_complex, Fintype.card_fin, intervalMean, intervalSum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun n => F ((n : ℤ) + 1))]
  refine Finset.sum_congr rfl (fun n _ => by rw [add_comm])

theorem cupT_complex_commute {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (q : FiniteLaw β) (f : α → β → ℂ) :
    p.complex (fun x => q.complex (f x)) = q.complex (fun y => p.complex (fun x => f x y)) := by
  simp only [FiniteLaw.complex, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by ring))

/-! ## Block sums -/

theorem cupT_block_sum (c d₀ : ℕ) (F : ℕ → ℤ) :
    ∀ n, ∑ k ∈ Finset.range (cupTOff c d₀ n), F k =
      ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (cupTA c d₀ (cupTOff c d₀ e)),
        F (cupTOff c d₀ e + j)
  | 0 => by simp [cupTOff]
  | n + 1 => by
    rw [cupTOff_succ, Finset.sum_range_add, cupT_block_sum c d₀ F n, Finset.sum_range_succ]

/-- Data of the original mean. -/
structure CUpTData (ι : Type) (ng nS d : ℕ) where
  T : ℕ
  dst : ℕ
  tw : MvPolynomial (Fin 2) ℝ
  P : Fin ng → Fin nS → Polynomial ℝ
  grp : ι → Fin ng
  v : ι → Fin d → ℝ
  f : ι → Fin nS → (Fin d → ℝ) → ℂ

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)
variable {ng d : ℕ} (Dt : CUpTData ι ng nS d) (Fl : Fin ng → Fin nS → ℝ → ℂ)

/-- The lower factors at a point. -/
def lowerF (z t : ℤ) : ℂ := ∏ i, ∏ j, Fl i j ((Dt.P i j).eval ((z : ℝ) + Dt.dst * t))

/-- The factor of one label at a point. -/
def labelF (b : ι) (z t : ℤ) : ℂ :=
  ∏ j, Dt.f b j (fun m => (Dt.P (Dt.grp b) j).eval ((z : ℝ) + Dt.dst * t) * Dt.v b m)

/-- The factors remaining at stage `k`. -/
def G (k : ℕ) (z t : ℤ) : ℂ :=
  e (MvPolynomial.eval ![(z : ℝ), (t : ℝ)] Dt.tw) * lowerF Dt Fl z t *
    ∏ b ∈ Finset.univ.filter (fun b => k ≤ (L.leafOf b).val), labelF Dt b z t

/-- The stage integrand: the cube of the first `k` leaves. -/
def V (k : ℕ) (ι0 : L.Int) (ω : L.LeafV) (pre : List (Fin L.B × Fin L.B)) : ℂ :=
  cupMean Dt.T (fun t => ∏ σ : Fin (L.off d₀ k) → Bool,
    cupConj σ (L.G Dt Fl k (L.pt d₀ k ι0 (L.yvals ω) pre σ) t))

/-- The final lower mean. -/
def lowerAt (ι0 : L.Int) (ω : L.LeafV) (pairs : List (Fin L.B × Fin L.B)) : ℝ :=
  cupLowerMean Dt.T Dt.dst Dt.P Fl (fun σ => L.pt d₀ L.K ι0 (L.yvals ω) pairs σ)

/-- The remaining history expectation at stage `k`. -/
def W (k : ℕ) (ι0 : L.Int) (ω : L.LeafV) (pre : List (Fin L.B × Fin L.B)) : ℝ :=
  L.leafLaw.real (fun ω' => cupSeqMean (L.AT d₀ - L.off d₀ k)
    (fun l => L.histLaw d₀ (ι0, L.mergeL k ω ω') (pre ++ l))
    (fun l => L.lowerAt d₀ Dt Fl ι0 (L.mergeL k ω ω') (pre ++ l)))

/-- The final cube vertex. -/
theorem pt_K (ι0 : L.Int) (yv : Fin L.K → ℤ) (pre : List (Fin L.B × Fin L.B))
    (σ : Fin (L.AT d₀) → Bool) :
    L.pt d₀ L.K ι0 yv pre σ = (L.Xint ι0 + ∑ e, L.S ι0 e * yv e) +
      ∑ k : Fin (L.AT d₀), if σ k = true then
        L.S ι0 (L.leafFin d₀ k) * L.r (L.leafFin d₀ k) * cupTPd pre k.val else 0 := by
  unfold pt
  simp only [mul_add, Finset.sum_add_distrib, add_assoc]
  congr 2
  let F : ℕ → ℤ := fun k => if h : k < L.AT d₀ then (if σ ⟨k, h⟩ = true then
    L.S ι0 (L.leafFin d₀ k) * L.r (L.leafFin d₀ k) * cupTPd pre k else 0) else 0
  have h1 : ∑ k : Fin (L.AT d₀), (if σ k = true then
      L.S ι0 (L.leafFin d₀ k) * L.r (L.leafFin d₀ k) * cupTPd pre k.val else 0) =
      ∑ k ∈ Finset.range (L.AT d₀), F k := by
    rw [← Fin.sum_univ_eq_sum_range F]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [F, dif_pos k.isLt]
  rw [h1, cupT_block_sum, ← Fin.sum_univ_eq_sum_range (fun e => ∑ j ∈ Finset.range
    (cupTA (L.cc) d₀ (cupTOff (L.cc) d₀ e)), F (cupTOff (L.cc) d₀ e + j))]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold ptShift
  rw [dif_pos e.isLt, ← Fin.sum_univ_eq_sum_range (fun j => F (cupTOff (L.cc) d₀ e + j)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hlt := L.off_block d₀ e.isLt j j.isLt
  simp only [F, dif_pos hlt, L.leafFin_block d₀ e j j.isLt]
  split_ifs <;> ring

end CUpTLeaf

end GelfondSarnak.PisotNumeration
