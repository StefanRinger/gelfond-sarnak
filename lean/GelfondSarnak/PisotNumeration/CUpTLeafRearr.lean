import GelfondSarnak.PisotNumeration.CUpTLeafW

/-!
# The stage integrand as an interval mean in the current leaf

Paper: c:upper-tree. At stage `e` the value `y_e` of the current leaf becomes the inner
variable; the later leaf values and `t` form the future. The factors of the labels of leaf `e`
are separated from the retained rest.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)
variable {ng d : ℕ} (Dt : CUpTData ι ng nS d) (Fl : Fin ng → Fin nS → ℝ → ℂ)

/-- The index type of the factors removed at leaf `e`. -/
abbrev Fac (e : Fin L.K) := ι × Fin nS × (Fin (L.off d₀ e) → Bool)

/-- The factors removed at leaf `e`. -/
def assigned (e : Fin L.K) : Finset (L.Fac d₀ e) :=
  Finset.univ.filter (fun i => L.leafOf i.1 = e)

/-- The vertex at stage `e` with the current leaf value `y`. -/
def vert (e : Fin L.K) (ι0 : L.Int) (ω : L.LeafV) (pre : List (Fin L.B × Fin L.B))
    (ω'' : L.LeafV) (y : ℤ) (σ : Fin (L.off d₀ e) → Bool) : ℤ :=
  L.pt d₀ e ι0 (Function.update (L.yvals (L.mergeL e.val ω ω'')) e y) pre σ

/-- The retained rest. -/
def Rt (e : Fin L.K) (ι0 : L.Int) (ω : L.LeafV) (pre : List (Fin L.B × Fin L.B))
    (q : L.LeafV × Fin Dt.T) (y : ℤ) : ℂ :=
  ∏ σ : Fin (L.off d₀ e) → Bool,
    cupConj σ (L.G Dt Fl (e.val + 1) (L.vert d₀ e ι0 ω pre q.1 y σ) ((q.2.val : ℤ) + 1))

/-- The conjugated factor. -/
def fac (e : Fin L.K) (i : L.Fac d₀ e) : (Fin d → ℝ) → ℂ :=
  fun x => cupConj i.2.2 (Dt.f i.1 i.2.1 x)

/-- The phase of a factor. -/
def phase (e : Fin L.K) (ι0 : L.Int) (ω : L.LeafV) (pre : List (Fin L.B × Fin L.B))
    (i : L.Fac d₀ e) (q : L.LeafV × Fin Dt.T) (y : ℤ) : Fin d → ℝ :=
  fun m => (Dt.P (Dt.grp i.1) i.2.1).eval (((L.vert d₀ e ι0 ω pre q.1 y i.2.2 : ℤ) : ℝ) +
    Dt.dst * (((q.2.val : ℤ) + 1 : ℤ) : ℝ)) * Dt.v i.1 m

theorem G_split (e : Fin L.K) (z t : ℤ) :
    L.G Dt Fl e.val z t = L.G Dt Fl (e.val + 1) z t *
      ∏ b ∈ Finset.univ.filter (fun b => L.leafOf b = e), labelF Dt b z t := by
  have hprod : ∏ b ∈ Finset.univ.filter (fun b => e.val ≤ (L.leafOf b).val), labelF Dt b z t =
      (∏ b ∈ Finset.univ.filter (fun b => e.val + 1 ≤ (L.leafOf b).val), labelF Dt b z t) *
      ∏ b ∈ Finset.univ.filter (fun b => L.leafOf b = e), labelF Dt b z t := by
    rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    by_cases h1 : L.leafOf b = e
    · subst h1; simp
    · have : (e.val ≤ (L.leafOf b).val) ↔ (e.val + 1 ≤ (L.leafOf b).val) := by
        constructor
        · intro h; have : (L.leafOf b).val ≠ e.val := fun h' => h1 (Fin.ext h'); omega
        · intro h; omega
      by_cases h2 : e.val + 1 ≤ (L.leafOf b).val
      · simp [h1, h2, this.mpr h2]
      · have h3 : ¬ e.val ≤ (L.leafOf b).val := fun h => h2 (this.mp h)
        rw [if_neg h3, if_neg h2, if_neg h1, mul_one]
  unfold G
  rw [hprod]
  ring

theorem prod_assigned (e : Fin L.K) (g : L.Fac d₀ e → ℂ) :
    ∏ i ∈ L.assigned d₀ e, g i = ∏ σ : Fin (L.off d₀ e) → Bool,
      ∏ b ∈ Finset.univ.filter (fun b => L.leafOf b = e), ∏ j, g (b, j, σ) := by
  calc ∏ i ∈ L.assigned d₀ e, g i
      = ∏ b : ι, ∏ j : Fin nS, ∏ σ : Fin (L.off d₀ e) → Bool,
          (if L.leafOf b = e then g (b, j, σ) else 1) := by
        unfold assigned
        rw [Finset.prod_filter, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl (fun b _ => ?_)
        rw [Fintype.prod_prod_type]
    _ = ∏ b : ι, (if L.leafOf b = e then ∏ j : Fin nS, ∏ σ : Fin (L.off d₀ e) → Bool,
          g (b, j, σ) else 1) := by
        refine Finset.prod_congr rfl (fun b _ => ?_)
        split_ifs <;> simp
    _ = ∏ b ∈ Finset.univ.filter (fun b => L.leafOf b = e), ∏ j : Fin nS,
          ∏ σ : Fin (L.off d₀ e) → Bool, g (b, j, σ) := (Finset.prod_filter _ _).symm
    _ = _ := (Finset.prod_congr rfl (fun b _ => Finset.prod_comm)).trans Finset.prod_comm

/-- The cube of stage `e` splits into the retained rest and the removed factors. -/
theorem cube_split (e : Fin L.K) (Z : (Fin (L.off d₀ e) → Bool) → ℤ) (t : ℤ) :
    ∏ σ : Fin (L.off d₀ e) → Bool, cupConj σ (L.G Dt Fl e.val (Z σ) t) =
      (∏ σ : Fin (L.off d₀ e) → Bool, cupConj σ (L.G Dt Fl (e.val + 1) (Z σ) t)) *
      ∏ i ∈ L.assigned d₀ e, L.fac d₀ Dt e i (fun m =>
        (Dt.P (Dt.grp i.1) i.2.1).eval (((Z i.2.2 : ℤ) : ℝ) + Dt.dst * ((t : ℤ) : ℝ)) *
          Dt.v i.1 m) := by
  rw [prod_assigned, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun σ _ => ?_)
  rw [G_split, cupConj_mul, cupConj_prod]
  congr 1
  refine Finset.prod_congr rfl (fun b _ => ?_)
  unfold labelF
  rw [cupConj_prod]
  rfl

/-- Paper: c:upper-tree, the stage integrand as a future mean of an interval mean in the
current leaf value. -/
theorem stage_rearrange (hT : 0 < Dt.T) (e : Fin L.K) (ι0 : L.Int) (ω : L.LeafV)
    (pre : List (Fin L.B × Fin L.B)) :
    letI : Nonempty (Fin Dt.T) := ⟨⟨0, hT⟩⟩
    L.leafLaw.complex (fun ω' => L.V d₀ Dt Fl e.val ι0 (L.mergeL e.val ω ω') pre) =
      (L.leafLaw.prod (FiniteLaw.uniform (Fin Dt.T))).complex (fun q =>
        intervalMean 1 (L.Y e) (fun y => L.Rt d₀ Dt Fl e ι0 ω pre q y *
          ∏ i ∈ L.assigned d₀ e, L.fac d₀ Dt e i (L.phase d₀ Dt e ι0 ω pre i q y))) := by
  letI : Nonempty (Fin Dt.T) := ⟨⟨0, hT⟩⟩
  rw [FiniteLaw.prod_complex]
  unfold leafLaw
  rw [FiniteLaw.independentPi_resample_complex _ e]
  congr 1; funext ω'
  simp_rw [cupT_intervalMean_eq (L.Y e) (L.hY e)]
  rw [cupT_complex_commute]
  congr 1; funext n
  rw [mergeL_update_right]
  unfold V
  rw [yvals_update, cupT_cupMean_eq _ hT]
  congr 1; funext t
  rw [cube_split]
  rfl

end CUpTLeaf

end GelfondSarnak.PisotNumeration
