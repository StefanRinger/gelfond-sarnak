import GelfondSarnak.PisotNumeration.CUpTLeafDefs

/-!
# The cube vertices of a leaf system

Paper: c:upper-tree. Identities for the vertex `pt e` of the cube of the first `e` leaves:
linearity in the current leaf value, the copy point, concatenation with the directions of the
current leaf, the size of the shifts, and the final form `X' + ∑_k σ_k D_k (p_k - p'_k)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)

theorem yvals_update (ω : L.LeafV) (e : Fin L.K) (n : Fin (L.Y e)) :
    L.yvals (Function.update ω e n) = Function.update (L.yvals ω) e ((n.val : ℤ) + 1) := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [yvals]
  · simp [yvals, Function.update_of_ne h]

theorem mergeL_update_right (e : Fin L.K) (ω ω' : L.LeafV) (n : Fin (L.Y e)) :
    L.mergeL e.val ω (Function.update ω' e n) = Function.update (L.mergeL e.val ω ω') e n := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [mergeL]
  · simp only [mergeL, Function.update_of_ne h]

theorem mergeL_succ_update (e : Fin L.K) (ω ω' : L.LeafV) (n : Fin (L.Y e)) :
    L.mergeL (e.val + 1) (Function.update ω e n) ω' =
      Function.update (L.mergeL e.val ω ω') e n := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [mergeL]
  · have : e'.val ≠ e.val := fun h' => h (Fin.ext h')
    simp only [mergeL, Function.update_of_ne h]
    by_cases h1 : e'.val < e.val
    · simp [h1, show e'.val < e.val + 1 by omega]
    · simp [h1, show ¬ e'.val < e.val + 1 by omega]

theorem mergeL_K (ω ω' : L.LeafV) : L.mergeL L.K ω ω' = ω := by
  funext e'; simp [mergeL, e'.isLt]

theorem mergeL_zero (ω ω' : L.LeafV) : L.mergeL 0 ω ω' = ω' := by
  funext e'; simp [mergeL]

theorem ptShift_of_le (e : ℕ) (pre : List (Fin L.B × Fin L.B)) (σ : Fin (L.off d₀ e) → Bool)
    (e' : Fin L.K) (h : e ≤ e'.val) : L.ptShift d₀ e pre σ e' = 0 := by
  unfold ptShift; rw [dif_neg (by omega)]

/-- The vertex is affine in the current leaf value. -/
theorem pt_update (e : Fin L.K) (ι0 : L.Int) (yv : Fin L.K → ℤ) (pre : List (Fin L.B × Fin L.B))
    (σ : Fin (L.off d₀ e.val) → Bool) (y : ℤ) :
    L.pt d₀ e.val ι0 (Function.update yv e y) pre σ =
      L.pt d₀ e.val ι0 (Function.update yv e 0) pre σ + L.S ι0 e * y := by
  unfold pt
  rw [add_assoc]; congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e), ← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
  have hrest : ∑ x ∈ Finset.univ.erase e, L.S ι0 x * (Function.update yv e y x +
      L.ptShift d₀ e.val pre σ x) = ∑ x ∈ Finset.univ.erase e, L.S ι0 x *
      (Function.update yv e 0 x + L.ptShift d₀ e.val pre σ x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx), Function.update_of_ne
      (Finset.ne_of_mem_erase hx)]
  rw [hrest, L.ptShift_of_le d₀ e.val pre σ e le_rfl]
  simp

/-- The vertex with the current leaf value zero is the copy point plus the later leaves. -/
theorem pt_zero_eq (e : Fin L.K) (ι0 : L.Int) (yv : Fin L.K → ℤ) (pre : List (Fin L.B × Fin L.B))
    (σ : Fin (L.off d₀ e.val) → Bool) :
    L.pt d₀ e.val ι0 (Function.update yv e 0) pre σ = L.zc d₀ e ι0 yv pre σ +
      ∑ e' ∈ Finset.univ.filter (fun e' : Fin L.K => e.val < e'.val), L.S ι0 e' * yv e' := by
  unfold pt zc
  rw [add_assoc]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e' : Fin L.K => e'.val < e.val)]
  congr 1
  · refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx' : x ≠ e := by
      intro h; subst h; simp at hx
    rw [Function.update_of_ne hx']
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter
      (fun e' : Fin L.K => ¬ e'.val < e.val)) (fun e' : Fin L.K => e'.val = e.val)]
    have h1 : ∑ x ∈ (Finset.univ.filter (fun e' : Fin L.K => ¬ e'.val < e.val)).filter
        (fun e' : Fin L.K => e'.val = e.val),
        L.S ι0 x * (Function.update yv e 0 x + L.ptShift d₀ e.val pre σ x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Finset.mem_filter] at hx
      have : x = e := Fin.ext hx.2
      subst this
      rw [L.ptShift_of_le d₀ x.val pre σ x le_rfl]; simp
    rw [h1, zero_add, Finset.filter_filter]
    refine Finset.sum_congr ?_ (fun x hx => ?_)
    · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Finset.mem_filter] at hx
      have hx' : x ≠ e := fun h => by subst h; simp at hx
      rw [Function.update_of_ne hx', L.ptShift_of_le d₀ e.val pre σ x (by omega), add_zero]

/-- The copy point only depends on the earlier leaf values. -/
theorem zc_congr_yv (e : Fin L.K) (ι0 : L.Int) (yv yv' : Fin L.K → ℤ)
    (pre : List (Fin L.B × Fin L.B)) (σ : Fin (L.off d₀ e.val) → Bool)
    (h : ∀ e' : Fin L.K, e'.val < e.val → yv e' = yv' e') :
    L.zc d₀ e ι0 yv pre σ = L.zc d₀ e ι0 yv' pre σ := by
  unfold zc
  congr 1
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [Finset.mem_filter] at hx
  rw [h x hx.2]

theorem ptShift_append (e : ℕ) (pre l : List (Fin L.B × Fin L.B)) (hpre : L.off d₀ e ≤ pre.length)
    (σ : Fin (L.off d₀ e) → Bool) (e' : Fin L.K) :
    L.ptShift d₀ e (pre ++ l) σ e' = L.ptShift d₀ e pre σ e' := by
  unfold ptShift
  split_ifs with h
  · congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [cupTPd_append_left _ _ (by have := L.off_block d₀ h j j.isLt; omega)]
  · rfl

theorem zc_append (e : Fin L.K) (ι0 : L.Int) (yv : Fin L.K → ℤ)
    (pre l : List (Fin L.B × Fin L.B)) (hpre : L.off d₀ e.val ≤ pre.length)
    (σ : Fin (L.off d₀ e.val) → Bool) :
    L.zc d₀ e ι0 yv (pre ++ l) σ = L.zc d₀ e ι0 yv pre σ := by
  unfold zc
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [L.ptShift_append d₀ e.val pre l hpre]

/-- The shifts of the next stage. -/
theorem ptShift_succ (e : Fin L.K) (pre new : List (Fin L.B × Fin L.B))
    (hpre : pre.length = L.off d₀ e.val)
    (τ : Fin (L.off d₀ (e.val + 1)) → Bool) (e' : Fin L.K) :
    L.ptShift d₀ (e.val + 1) (pre ++ new) τ e' =
      if e'.val < e.val then L.ptShift d₀ e.val pre
        (fun i => τ (Fin.castAdd (L.na d₀ e.val) i)) e'
      else if e' = e then (L.r e : ℤ) * ∑ j : Fin (L.na d₀ e.val),
        (if τ (Fin.natAdd (L.off d₀ e.val) j) = true then cupTPd new j.val else 0)
      else 0 := by
  unfold ptShift
  by_cases h1 : e'.val < e.val
  · rw [dif_pos (by omega), if_pos h1, dif_pos h1]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hlt := L.off_block d₀ h1 j j.isLt
    rw [cupTPd_append_left _ _ (by omega)]
    rfl
  · by_cases h2 : e' = e
    · subst h2
      rw [dif_pos (by omega), if_neg h1, if_pos rfl]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h' : cupTPd (pre ++ new) (L.off d₀ e'.val + j.val) = cupTPd new j.val := by
        rw [← hpre, cupTPd_append_right]
      rw [h']; rfl
    · have h3 : ¬ e'.val < e.val + 1 := by
        intro h; apply h2; apply Fin.ext; omega
      rw [dif_neg h3, if_neg h1, if_neg h2]

/-- Concatenation of the cube of the first `e` leaves with the directions of leaf `e`. -/
theorem pt_succ (e : Fin L.K) (ι0 : L.Int) (yv : Fin L.K → ℤ) (y : ℤ)
    (pre new : List (Fin L.B × Fin L.B)) (hpre : pre.length = L.off d₀ e.val)
    (τ : Fin (L.off d₀ (e.val + 1)) → Bool) :
    L.pt d₀ (e.val + 1) ι0 (Function.update yv e y) (pre ++ new) τ =
      L.pt d₀ e.val ι0 (Function.update yv e (y + (L.r e : ℤ) * ∑ j : Fin (L.na d₀ e.val),
        (if τ (Fin.natAdd (L.off d₀ e.val) j) = true then cupTPd new j.val else 0))) pre
        (fun i => τ (Fin.castAdd (L.na d₀ e.val) i)) := by
  unfold pt
  congr 1
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  rw [L.ptShift_succ d₀ e pre new hpre τ e']
  by_cases h1 : e'.val < e.val
  · have hne : e' ≠ e := fun h => by subst h; omega
    rw [if_pos h1, Function.update_of_ne hne, Function.update_of_ne hne]
  · by_cases h2 : e' = e
    · subst h2
      rw [if_neg h1, if_pos rfl, Function.update_self, Function.update_self,
        L.ptShift_of_le d₀ e'.val pre _ e' le_rfl]
      ring
    · rw [if_neg h1, if_neg h2, Function.update_of_ne h2, Function.update_of_ne h2,
        L.ptShift_of_le d₀ e.val pre _ e' (by omega)]

/-- Admissible prefixes: every pair lies below the draw range of its leaf. -/
def Adm (pre : List (Fin L.B × Fin L.B)) : Prop :=
  ∀ k (h : k < pre.length), (pre[k]).1.val < L.Bl (L.leafFin d₀ k) ∧
    (pre[k]).2.val < L.Bl (L.leafFin d₀ k)

theorem cupTPd_abs_le (pre : List (Fin L.B × Fin L.B)) (hadm : L.Adm d₀ pre) (k : ℕ) :
    |cupTPd pre k| ≤ L.Bl (L.leafFin d₀ k) := by
  unfold cupTPd
  by_cases hk : k < pre.length
  · rw [List.getElem?_eq_getElem hk]
    simp only [Option.map_some, Option.getD_some]
    have := hadm k hk
    rw [abs_le]; constructor <;> omega
  · rw [List.getElem?_eq_none (by omega)]; simp

theorem ptShift_abs_le (e : ℕ) (pre : List (Fin L.B × Fin L.B)) (hadm : L.Adm d₀ pre)
    (σ : Fin (L.off d₀ e) → Bool) (e' : Fin L.K) :
    |L.ptShift d₀ e pre σ e'| ≤ (L.r e' : ℤ) * L.na d₀ e'.val * L.Bl e' := by
  unfold ptShift
  split_ifs with h
  · rw [abs_mul, Nat.abs_cast, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |∑ j : Fin (L.na d₀ e'), (if σ ⟨L.off d₀ e' + j, L.off_block d₀ h j j.isLt⟩ = true then
          cupTPd pre (L.off d₀ e' + j) else 0)|
        ≤ ∑ j : Fin (L.na d₀ e'), |(if σ ⟨L.off d₀ e' + j, L.off_block d₀ h j j.isLt⟩ = true then
          cupTPd pre (L.off d₀ e' + j) else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (L.na d₀ e'), (L.Bl e' : ℤ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          split_ifs
          · have := L.cupTPd_abs_le d₀ pre hadm (L.off d₀ e' + j)
            rwa [L.leafFin_block d₀ e' j j.isLt] at this
          · simp
      _ = _ := by simp
  · simp only [abs_zero]; positivity

theorem adm_append (pre : List (Fin L.B × Fin L.B)) (hadm : L.Adm d₀ pre) (e : Fin L.K)
    (hpre : pre.length = L.off d₀ e.val) (v : Fin (L.na d₀ e.val) → Fin (L.Bl e) × Fin (L.Bl e)) :
    L.Adm d₀ (pre ++ List.ofFn (fun j => (Fin.castLE (L.hBl e) (v j).1,
      Fin.castLE (L.hBl e) (v j).2))) := by
  intro k hk
  by_cases h : k < pre.length
  · rw [List.getElem_append_left h]; exact hadm k h
  · rw [List.getElem_append_right (by omega)]
    simp only [List.length_append, List.length_ofFn] at hk
    have hj : k - pre.length < L.na d₀ e.val := by omega
    have hk' : k = L.off d₀ e.val + (k - pre.length) := by omega
    have hleaf : L.leafFin d₀ k = e := by
      rw [hk']; exact L.leafFin_block d₀ e _ hj
    simp only [List.getElem_ofFn, Fin.coe_castLE, hleaf]
    exact ⟨(v _).1.isLt, (v _).2.isLt⟩

theorem adm_nil : L.Adm d₀ [] := fun k hk => absurd hk (by simp)

end CUpTLeaf

end GelfondSarnak.PisotNumeration
