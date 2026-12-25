import GelfondSarnak.PisotNumeration.CLowBad

/-!
# Strips pulled back to the central torus

Paper, c:pisot-lower-elimination (proof), central word: "Parametrize by
`x = w_c v_i t ∈ [0,1)^{d−1}`. At height `l`, a lift is a bounded point plus
`N_β^{b_0} A^{-l} B x`. … its first column has physical component at least a constant times
`Q^{-(A_1+1)}`. There are `O(Q^{2d(A_1+1)})` possible lattice translates in the chart. Slicing in
the first variable bounds each preimage strip."

* `clow_volume_affine_slice`: `λ{x ∈ (0,1]^n : α·x + c ∈ T} ≤ λ(T)/|α_0|` (a shear of
  determinant `α_0`);
* `clow_pull_strip`: for the affine map `Φ(x) = P + Gx` (`G` integral) and a trial depth `e`,
  the Haar measure of the `x ∈ 𝕋^n` whose lifted trial point
  `lift_b(A^e π Φ(x))` lies in a strip set `{y ∈ box(a, ε/2) : phys y ∈ T}` is at most
  `#Nset · λ(T)/|β^e phys(G e_0)|`, where `Nset` contains all admissible lattice translates.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

/-- Paper, c:pisot-lower-elimination (proof): slicing in the first variable. -/
theorem clow_volume_affine_slice {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) (hα : α ⟨0, hn⟩ ≠ 0)
    (c : ℝ) (T : Set ℝ) :
    volume {x : Fin n → ℝ | (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) ∧ ∑ i, α i * x i + c ∈ T} ≤
      ENNReal.ofReal |(α ⟨0, hn⟩)⁻¹| * volume T := by
  classical
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  set Mt : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = i0 then α j else if i = j then 1 else 0
    with hMt
  have hMv0 : ∀ y, (Mt *ᵥ y) i0 = ∑ i, α i * y i := by
    intro y
    simp only [Matrix.mulVec, dotProduct, hMt, if_true]
  have hMv : ∀ y i, i ≠ i0 → (Mt *ᵥ y) i = y i := by
    intro y i hi
    simp only [Matrix.mulVec, dotProduct, hMt, if_neg hi, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hupper : Mt.BlockTriangular id := by
    intro i j hji
    simp only [id] at hji
    have hi : i ≠ i0 := by
      intro h
      rw [h] at hji
      exact absurd hji (by simp [Fin.lt_def, hi0])
    simp only [hMt, if_neg hi, if_neg (ne_of_gt hji)]
  have hdet : Mt.det = α i0 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    rw [Finset.prod_eq_one fun i hi => by
      have : i ≠ i0 := Finset.ne_of_mem_erase hi
      simp [hMt, this]]
    simp [hMt]
  set s : Fin n → Set ℝ := fun i => if i = i0 then (fun z => z + c) ⁻¹' T else Set.Ioc 0 1
  have hsub : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) ∧ ∑ i, α i * x i + c ∈ T} ⊆
      (Matrix.toLin' Mt) ⁻¹' (Set.univ.pi s) := by
    rintro y ⟨hy, hp⟩
    simp only [Set.mem_preimage, Matrix.toLin'_apply, Set.mem_univ_pi]
    intro i
    by_cases hi : i = i0
    · subst hi; simp only [s, if_true, Set.mem_preimage]; rw [hMv0]; exact hp
    · simp only [s, if_neg hi]
      rw [hMv y i hi]
      exact hy i
  have hdetL : LinearMap.det (Matrix.toLin' Mt) = α i0 := by rw [LinearMap.det_toLin', hdet]
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_preimage_linearMap _ (by rw [hdetL]; exact hα), hdetL, volume_pi_pi]
  gcongr
  calc ∏ i, volume (s i) ≤ ∏ i, (if i = i0 then volume T else 1) := by
        refine Finset.prod_le_prod' fun i _ => ?_
        by_cases hi : i = i0
        · simp only [s, hi, if_true]
          rw [measure_preimage_add_right]
        · simp only [s, if_neg hi, Real.volume_Ioc]
          exact ENNReal.ofReal_le_one.2 (by linarith)
    _ = volume T := by simp

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem clow_phys_mulVec {n : ℕ} (G : Matrix (Fin (dimP β)) (Fin n) ℤ) (x : Fin n → ℝ) :
    phys β ((G.map (fun z : ℤ => (z : ℝ))) *ᵥ x) =
      ∑ i, (∑ k, (G k i : ℝ) * β ^ (k : ℕ)) * x i := by
  unfold phys
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Paper, c:pisot-lower-elimination (proof): a strip set at a trial pulled back to the
central torus. -/
theorem clow_pull_strip {n : ℕ} (hn : 0 < n) (P : Fin (dimP β) → ℝ)
    (G : Matrix (Fin (dimP β)) (Fin n) ℤ) (e : ℕ) (a b : Fin (dimP β) → ℝ) (ε : ℝ) (T : Set ℝ)
    (hG : ∑ k, (G k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ) ≠ 0) (hβ : 0 < β)
    (Nset : Finset (Fin (dimP β) → ℤ))
    (hN : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) → ∀ m : Fin (dimP β) → ℤ,
      (Amul^[e] (P + (G.map (fun z : ℤ => (z : ℝ))) *ᵥ x) - fun k => (m k : ℝ)) ∈
        ctorBox a (ε / 2) → m ∈ Nset) :
    volume {x : UnitAddTorus (Fin n) | ctorLift b ((ctorA β)^[e]
        (ctorProj (P + (G.map (fun z : ℤ => (z : ℝ))) *ᵥ ctorLift 0 x))) ∈
          {y | y ∈ ctorBox a (ε / 2) ∧ phys β y ∈ T}} ≤
      Nset.card * (ENNReal.ofReal |(β ^ e * ∑ k, (G k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| *
        volume T) := by
  classical
  set Gr := G.map (fun z : ℤ => (z : ℝ)) with hGr
  set α : Fin n → ℝ := fun i => β ^ e * ∑ k, (G k i : ℝ) * β ^ (k : ℕ) with hα
  have hα0 : α ⟨0, hn⟩ ≠ 0 := mul_ne_zero (pow_pos hβ _).ne' hG
  set U : (Fin (dimP β) → ℤ) → Set (Fin n → ℝ) := fun m =>
    {x | (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) ∧
      ∑ i, α i * x i + (β ^ e * phys β P - phys β (fun k => (m k : ℝ))) ∈ T} with hU
  have hsub : {x : UnitAddTorus (Fin n) | ctorLift b ((ctorA β)^[e]
        (ctorProj (P + Gr *ᵥ ctorLift 0 x))) ∈ {y | y ∈ ctorBox a (ε / 2) ∧ phys β y ∈ T}} ⊆
      ctorLift 0 ⁻¹' ⋃ m ∈ Nset, U m := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨hbox, hT⟩ := hx
    set xt := ctorLift 0 x with hxt
    have hxt1 : ∀ i, xt i ∈ Set.Ioc (0 : ℝ) 1 := fun i => by
      have := ctorTor_lift_mem 0 x i
      simpa using this
    rw [ctorA_iterate_proj] at hbox hT
    set z := Amul^[e] (P + Gr *ᵥ xt) with hz
    have hp := ctorTor_proj_lift b (ctorProj z)
    obtain ⟨m', hm'⟩ := ctorProj_eq_iff.1 hp
    set m : Fin (dimP β) → ℤ := -m' with hm
    have hy : ctorLift b (ctorProj z) = z - fun k => (m k : ℝ) := by
      rw [hm']
      funext k
      simp [hm, sub_eq_add_neg]
    rw [hy] at hbox hT
    simp only [Set.mem_preimage, Set.mem_iUnion]
    refine ⟨m, hN xt hxt1 m hbox, hxt1, ?_⟩
    have hph : phys β (z - fun k => (m k : ℝ)) =
        ∑ i, α i * xt i + (β ^ e * phys β P - phys β (fun k => (m k : ℝ))) := by
      rw [phys_sub, hz, ctorTor_phys_Amul_iter, phys_add, clow_phys_mulVec, mul_add,
        Finset.mul_sum]
      have e1 : ∀ i, β ^ e * ((∑ k, (G k i : ℝ) * β ^ (k : ℕ)) * xt i) = α i * xt i :=
        fun i => by rw [hα]; ring
      simp_rw [e1]
      ring
    rw [← hph]
    exact hT
  refine (measure_mono hsub).trans ?_
  refine (ctorTor_volume_lift_preimage 0 _).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ m ∈ Nset, volume (U m) ≤ ∑ _m ∈ Nset,
        ENNReal.ofReal |(α ⟨0, hn⟩)⁻¹| * volume T :=
        Finset.sum_le_sum fun m _ => clow_volume_affine_slice hn α hα0 _ T
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end GelfondSarnak.PisotNumeration
