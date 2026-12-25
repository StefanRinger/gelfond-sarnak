import GelfondSarnak.Pisot.Trials
import GelfondSarnak.Pisot.QuotientLift

/-!
# Separated trials on translated meshes (Appendix E, proof of Lemma `d:pisot-trial`)

"On every translated mesh `p^{−1}ℤ^d/ℤ^d` its failure proportion is at most `2η` for large `p`,
uniformly in the translate [...]. If `p ∤ |Norm β|`, multiplication by `p` on `𝒮` has `p^d`
points in every fiber [...]; its kernel projects bijectively to this mesh because `A` is invertible
modulo `p`. Multiplication by `q` permutes it. Thus in any such fiber each translated test list
fails on at most `2η` of the points, with no independence assumption."

* `sum_ePhase_mesh`, `mesh_fejer_sum`: on a translated mesh `y₀ + c/p` the product Fejér kernel,
  composed with a linear map with integer transpose, averages exactly to its mean, when no
  nonzero frequency of degree at most `K` is divisible by `p` after transposition.
* `mesh_visits_le`: the number of mesh points in a set is controlled by the grid points near it
  (no residual term, unlike `visits_le` for linear flows).
* `mesh_trials`: for a box at `T` levels `ig₀` below a top coordinate, the proportion of mesh
  points failing every level is at most `η`, for every large `p`, uniformly in the translate.
* `inv_mod_p`, `dvd_of_dvd_AmulZ`, `mesh_trials_deep`: `β` is invertible modulo every large
  prime `p`; hence `A^n` permutes the mesh, and the same bound holds for the levels `n + ig₀`
  with arbitrary depth `n`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

/-! ### Character sums over meshes -/

theorem sum_ePhase_mesh (p : ℕ) (hp : 0 < p) (m : ℤ) :
    ∑ c : Fin p, ePhase ((m : ℝ) * ((c : ℕ) : ℝ) / p) = if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have e : ∀ c : Fin p, ePhase ((((p : ℤ) * t : ℤ) : ℝ) * ((c : ℕ) : ℝ) / p) = 1 := by
      intro c
      have : (((p : ℤ) * t : ℤ) : ℝ) * ((c : ℕ) : ℝ) / p = ((t * (c : ℕ) : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, ePhase_intCast]
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · have e1 : ∀ c : Fin p, ePhase ((m : ℝ) * ((c : ℕ) : ℝ) / p) = ePhase (m / p) ^ (c : ℕ) := by
      intro c; rw [← ePhase_nat_mul]; congr 1; ring
    simp_rw [e1]
    rw [Fin.sum_univ_eq_sum_range (fun c => ePhase (m / p) ^ c) p]
    have hne : ePhase (m / p) ≠ 1 := by
      intro h1
      obtain ⟨j, hj⟩ := (ePhase_eq_one_iff _).1 h1
      apply h
      refine ⟨j, ?_⟩
      have : (m : ℝ) = p * j := by field_simp at hj; linarith
      exact_mod_cast this
    rw [geom_sum_eq hne, ← ePhase_nat_mul]
    have : (p : ℝ) * (m / p) = (m : ℝ) := by field_simp
    rw [this, ePhase_intCast, sub_self, zero_div]

theorem sum_ePhase_mesh_pi {d : ℕ} (p : ℕ) (hp : 0 < p) (m : Fin d → ℤ) :
    ∑ c : Fin d → Fin p, ePhase (∑ l, (m l : ℝ) * ((c l : ℕ) : ℝ) / p) =
      if ∀ l, (p : ℤ) ∣ m l then (p : ℂ) ^ d else 0 := by
  classical
  have e : ∀ c : Fin d → Fin p, ePhase (∑ l, (m l : ℝ) * ((c l : ℕ) : ℝ) / p) =
      ∏ l, (fun l (j : Fin p) => ePhase ((m l : ℝ) * ((j : ℕ) : ℝ) / p)) l (c l) := by
    intro c
    rw [← ePhase_sum]
  simp_rw [e]
  rw [show (∑ c : Fin d → Fin p, ∏ l, ePhase ((m l : ℝ) * ((c l : ℕ) : ℝ) / p)) =
      ∏ l, ∑ j : Fin p, ePhase ((m l : ℝ) * ((j : ℕ) : ℝ) / p) from
    (Fintype.prod_sum (fun l (j : Fin p) => ePhase ((m l : ℝ) * ((j : ℕ) : ℝ) / p))).symm]
  simp_rw [sum_ePhase_mesh p hp]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun l _ => if_pos (h l), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · push Not at h
    obtain ⟨l, hl⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)

/-! ### Fejér kernels on meshes -/

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The mesh point `y₀ + c/p`. -/
def meshV {d : ℕ} (p : ℕ) (y₀ : Fin d → ℝ) (c : Fin d → Fin p) : Fin d → ℝ :=
  fun l => y₀ l + ((c l : ℕ) : ℝ) / p

/-- On a translated mesh, the product Fejér kernel composed with a map `Φ` with integer
transpose `Tr` averages exactly to its mean, when no nonzero frequency of degree at most `K`
becomes divisible by `p` after transposition. -/
theorem mesh_fejer_sum {d K p : ℕ} (hp : 0 < p) (Φ : (Fin d → ℝ) → X → ℝ)
    (Tr : (X → ℤ) → Fin d → ℤ) (hΦ : ∀ k y, dotR k (Φ y) = ∑ l, (Tr k l : ℝ) * y l)
    (hTr0 : Tr 0 = 0)
    (hres : ∀ ι : X → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 → ∃ l, ¬ (p : ℤ) ∣ Tr (freqF ι) l)
    (y₀ : Fin d → ℝ) (g : X → ℝ) :
    ∑ c : Fin d → Fin p, fejerD K (Φ (meshV p y₀ c) - g) = (p : ℝ) ^ d := by
  classical
  have hC : ∑ c : Fin d → Fin p, ((fejerD K (Φ (meshV p y₀ c) - g) : ℝ) : ℂ) =
      (((p : ℝ) ^ d : ℝ) : ℂ) := by
    simp_rw [fejerD_expand]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have e : ∀ ι : X → Fin (K + 1) × Fin (K + 1),
        ∑ c : Fin d → Fin p, ePhase (dotR (freqF ι) (Φ (meshV p y₀ c) - g)) =
        ePhase (∑ l, (Tr (freqF ι) l : ℝ) * y₀ l - dotR (freqF ι) g) *
          (if ∀ l, (p : ℤ) ∣ Tr (freqF ι) l then (p : ℂ) ^ d else 0) := by
      intro ι
      rw [← sum_ePhase_mesh_pi p hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← ePhase_add, dotR_sub, hΦ]
      congr 1
      unfold meshV
      simp only [mul_add, Finset.sum_add_distrib, mul_div_assoc]
      ring
    simp_rw [e]
    have e2 : ∀ ι : X → Fin (K + 1) × Fin (K + 1),
        ePhase (∑ l, (Tr (freqF ι) l : ℝ) * y₀ l - dotR (freqF ι) g) *
          (if ∀ l, (p : ℤ) ∣ Tr (freqF ι) l then (p : ℂ) ^ d else 0) =
        (p : ℂ) ^ d * (if freqF ι = 0 then 1 else 0) := by
      intro ι
      by_cases h0 : freqF ι = 0
      · have h1 : ∀ l, Tr (freqF ι) l = 0 := by intro l; rw [h0, hTr0]; rfl
        rw [if_pos h0, if_pos (fun l => by rw [h1 l]; exact dvd_zero _)]
        have hs : ∑ l, (Tr (freqF ι) l : ℝ) * y₀ l - dotR (freqF ι) g = 0 := by
          simp only [h0, hTr0, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero,
            dotR_zero_left, sub_self]
        rw [hs, ePhase_zero]
        ring
      · obtain ⟨l, hl⟩ := hres ι h0
        rw [if_neg (fun h => hl (h l)), if_neg h0]
        ring
    simp_rw [e2]
    rw [← Finset.mul_sum, card_freqF_zero]
    have hK : ((K : ℂ) + 1) ≠ 0 := by
      rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring]
      exact_mod_cast K.succ_ne_zero
    push_cast
    rw [show ((K : ℂ) + 1)⁻¹ ^ Fintype.card X * ((p : ℂ) ^ d * ((K : ℂ) + 1) ^ Fintype.card X) =
      (p : ℂ) ^ d * (((K : ℂ) + 1)⁻¹ ^ Fintype.card X * ((K : ℂ) + 1) ^ Fintype.card X) by ring,
      ← mul_pow, inv_mul_cancel₀ hK, one_pow, mul_one]
  exact_mod_cast hC

open Classical in
/-- The Fejér majorant of a set at a point of the set. -/
theorem fejer_majorant {K G : ℕ} (hKG : K < G) {ρ : ℝ} (hρ : 0 < ρ) (E : Set (X → ℝ))
    {y : X → ℝ} (hy : y ∈ E) :
    1 - (Fintype.card X : ℝ) / (4 * (K + 1) * ρ ^ 2) ≤
      ((G : ℝ) ^ Fintype.card X)⁻¹ * ∑ c ∈ (univ : Finset (X → Fin G)).filter
        (fun c => ∃ e ∈ E, Near ρ e (gridPt G c)), fejerD K (y - gridPt G c) := by
  classical
  have hG : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  set S := (univ : Finset (X → Fin G)).filter (fun c => ∃ e ∈ E, Near ρ e (gridPt G c)) with hS
  set τ := (Fintype.card X : ℝ) / (4 * (K + 1) * ρ ^ 2) with hτ
  have hsum := fejerD_grid_sum hKG y
  have hfar := fejerD_far_sum hKG hρ y
  have hsplit : ∑ c : X → Fin G, fejerD K (y - gridPt G c) ≤
      ∑ c ∈ S, fejerD K (y - gridPt G c) +
        ∑ c : X → Fin G, (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => Near ρ y (gridPt G c))]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => fejerD_nonneg _ _
      intro c hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, (Finset.mem_filter.1 hc).2⟩
    · rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => Near ρ y (gridPt G c))
        (fun c => if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c))]
      have h0 : ∑ c ∈ univ.filter (fun c => Near ρ y (gridPt G c)),
          (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) = 0 :=
        Finset.sum_eq_zero fun c hc => by rw [if_pos (Finset.mem_filter.1 hc).2]
      rw [h0, zero_add]
      exact le_of_eq (Finset.sum_congr rfl fun c hc => by
        rw [if_neg (Finset.mem_filter.1 hc).2])
  rw [hsum] at hsplit
  rw [le_inv_mul_iff₀ (by positivity)]
  have : (G : ℝ) ^ Fintype.card X * τ =
      (Fintype.card X : ℝ) * (G : ℝ) ^ Fintype.card X / (4 * (K + 1) * ρ ^ 2) := by
    rw [hτ]; ring
  nlinarith

open Classical in
/-- Visits of a translated mesh to a set are controlled by the grid points near the set. -/
theorem mesh_visits_le {d K G p : ℕ} (hKG : K < G) (hp : 0 < p) {ρ : ℝ} (hρ : 0 < ρ)
    (Φ : (Fin d → ℝ) → X → ℝ) (Tr : (X → ℤ) → Fin d → ℤ)
    (hΦ : ∀ k y, dotR k (Φ y) = ∑ l, (Tr k l : ℝ) * y l) (hTr0 : Tr 0 = 0)
    (hres : ∀ ι : X → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 → ∃ l, ¬ (p : ℤ) ∣ Tr (freqF ι) l)
    (y₀ : Fin d → ℝ) (E : Set (X → ℝ)) :
    (1 - (Fintype.card X : ℝ) / (4 * (K + 1) * ρ ^ 2)) *
        (((univ : Finset (Fin d → Fin p)).filter (fun c => Φ (meshV p y₀ c) ∈ E)).card : ℝ) ≤
      (p : ℝ) ^ d * ((((univ : Finset (X → Fin G)).filter
        (fun c => ∃ e ∈ E, Near ρ e (gridPt G c))).card : ℝ) / (G : ℝ) ^ Fintype.card X) := by
  classical
  have hG : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  set S := (univ : Finset (X → Fin G)).filter (fun c => ∃ e ∈ E, Near ρ e (gridPt G c)) with hS
  set τ := (Fintype.card X : ℝ) / (4 * (K + 1) * ρ ^ 2) with hτ
  set Mf : (X → ℝ) → ℝ := fun y => ((G : ℝ) ^ Fintype.card X)⁻¹ *
    ∑ c ∈ S, fejerD K (y - gridPt G c) with hMf
  have hM0 : ∀ y, 0 ≤ Mf y := fun y =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => fejerD_nonneg _ _)
  have hcount : (1 - τ) * (((univ : Finset (Fin d → Fin p)).filter
      (fun c => Φ (meshV p y₀ c) ∈ E)).card : ℝ) ≤ ∑ c : Fin d → Fin p, Mf (Φ (meshV p y₀ c)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs with h
    · rw [mul_one]; exact fejer_majorant hKG hρ E h
    · exact hM0 _
  refine hcount.trans (le_of_eq ?_)
  rw [hMf]
  simp only
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [mesh_fejer_sum hp Φ Tr hΦ hTr0 hres y₀]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### The transpose of the companion action -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The transpose of multiplication by `β` on integer frequency vectors. -/
def AmulT (k : Fin (dimP β) → ℤ) : Fin (dimP β) → ℤ :=
  fun l => ∑ i, compCol l i * k i

theorem dot_Amul (k : Fin (dimP β) → ℤ) (y : Fin (dimP β) → ℝ) :
    ∑ i, (k i : ℝ) * Amul y i = ∑ l, (AmulT k l : ℝ) * y l := by
  unfold Amul AmulT
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem dot_Amul_iterate (n : ℕ) (k : Fin (dimP β) → ℤ) (y : Fin (dimP β) → ℝ) :
    ∑ i, (k i : ℝ) * (Amul^[n] y) i = ∑ l, ((AmulT^[n] k) l : ℝ) * y l := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', dot_Amul, ih, Function.iterate_succ_apply]

theorem AmulT_zero : AmulT (0 : Fin (dimP β) → ℤ) = 0 := by
  funext l; simp [AmulT]

theorem AmulT_iterate_zero (n : ℕ) : AmulT^[n] (0 : Fin (dimP β) → ℤ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, AmulT_zero]

theorem xiF_AmulT_iterate (n : ℕ) (k : Fin (dimP β) → ℤ) :
    xiF β (AmulT^[n] k) = β ^ n * xiF β k := by
  have h := dot_Amul_iterate n k (physPoint β 1)
  rw [Amul_iterate_physPoint] at h
  unfold xiF
  have e1 : ∑ i, (k i : ℝ) * physPoint β (β ^ n * 1) i = β ^ n * ∑ j, (k j : ℝ) * eta β j := by
    unfold physPoint; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ l, ((AmulT^[n] k) l : ℝ) * physPoint β 1 l =
      ∑ j, ((AmulT^[n] k) j : ℝ) * eta β j := by
    unfold physPoint; simp
  rw [← e2, ← h, e1]

/-! ### Mesh trials -/

/-- The stacked levels `A^{ig₀}`. -/
def stackA (T g₀ : ℕ) (y : Fin (dimP β) → ℝ) : Fin T × Fin (dimP β) → ℝ :=
  fun x => (Amul^[(x.1 : ℕ) * g₀] y) x.2

/-- Its integer transpose. -/
def stackT (T g₀ : ℕ) (k : Fin T × Fin (dimP β) → ℤ) : Fin (dimP β) → ℤ :=
  ∑ i : Fin T, AmulT^[(i : ℕ) * g₀] (fun j => k (i, j))

theorem dotR_stackA (T g₀ : ℕ) (k : Fin T × Fin (dimP β) → ℤ) (y : Fin (dimP β) → ℝ) :
    dotR k (stackA T g₀ y) = ∑ l, (stackT T g₀ k l : ℝ) * y l := by
  unfold dotR stackA stackT
  rw [Fintype.sum_prod_type]
  simp_rw [dot_Amul_iterate]
  simp only [Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem stackT_zero (T g₀ : ℕ) : stackT (β := β) T g₀ 0 = 0 := by
  unfold stackT
  simp only [Pi.zero_apply]
  rw [show (fun _ : Fin (dimP β) => (0 : ℤ)) = 0 from rfl]
  simp [AmulT_iterate_zero]

theorem xiF_stackT (T g₀ : ℕ) (k : Fin T × Fin (dimP β) → ℤ) :
    xiF β (stackT T g₀ k) = ∑ i : Fin T, β ^ ((i : ℕ) * g₀) * xiF β (fun j => k (i, j)) := by
  have hlin : ∀ (s : Finset (Fin T)) (f : Fin T → Fin (dimP β) → ℤ),
      xiF β (∑ i ∈ s, f i) = ∑ i ∈ s, xiF β (f i) := by
    intro s f
    unfold xiF
    simp only [Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold stackT
  rw [hlin]
  exact Finset.sum_congr rfl fun i _ => xiF_AmulT_iterate _ _

/-- Separated levels: no nonzero bounded frequency of the stack is annihilated. -/
theorem stackT_ne_zero (hβ : 1 < β) (K T : ℕ) : ∃ g₀ : ℕ, ∀ k : Fin T × Fin (dimP β) → ℤ,
    (∀ x, |k x| ≤ K) → k ≠ 0 → stackT T g₀ k ≠ 0 := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨μ, Mx, hμ, hMx, hb⟩ := exists_xiF_bounds (β := β) K
  obtain ⟨g₀, hg₀⟩ := pow_unbounded_of_one_lt ((T : ℝ) * Mx / μ + 1) hβ
  refine ⟨g₀, fun k hk hk0 h0 => ?_⟩
  have hrow : ∃ i : Fin T, (fun j => k (i, j)) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hk0
    funext x
    exact congrFun (hc x.1) x.2
  classical
  set A := (univ : Finset (Fin T)).filter (fun i => (fun j => k (i, j)) ≠ 0) with hA
  have hAne : A.Nonempty := by
    obtain ⟨i, hi⟩ := hrow
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  set i₀ := A.max' hAne with hi₀
  have hi₀A := A.max'_mem hAne
  have hki₀ : (fun j => k (i₀, j)) ≠ 0 := (Finset.mem_filter.1 hi₀A).2
  have hbd : ∀ i : Fin T, ∀ j, |k (i, j)| ≤ K := fun i j => hk (i, j)
  have hsum := xiF_stackT (β := β) T g₀ k
  rw [h0] at hsum
  have hx0 : xiF β (0 : Fin (dimP β) → ℤ) = 0 := by simp [xiF]
  rw [hx0] at hsum
  -- terms above `i₀` vanish
  have hzero : ∀ i : Fin T, i₀ < i → xiF β (fun j => k (i, j)) = 0 := by
    intro i hi
    have : (fun j => k (i, j)) = 0 := by
      by_contra hc
      have := A.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      exact absurd hi (not_lt.2 this)
    rw [this, hx0]
  have hsplit : ∑ i : Fin T, β ^ ((i : ℕ) * g₀) * xiF β (fun j => k (i, j)) =
      β ^ ((i₀ : ℕ) * g₀) * xiF β (fun j => k (i₀, j)) +
        ∑ i ∈ (univ : Finset (Fin T)).filter (fun i => i < i₀),
          β ^ ((i : ℕ) * g₀) * xiF β (fun j => k (i, j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((univ : Finset (Fin T)).erase i₀)
      (fun i => i < i₀)]
    have h2 : ∑ i ∈ ((univ : Finset (Fin T)).erase i₀).filter (fun i => ¬ i < i₀),
        β ^ ((i : ℕ) * g₀) * xiF β (fun j => k (i, j)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have hne := Finset.ne_of_mem_erase hi1
      have : i₀ < i := lt_of_le_of_ne (not_lt.1 hi2) (Ne.symm hne)
      rw [hzero i this, mul_zero]
    rw [h2, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨ne_of_lt h, h⟩
  rw [hsplit] at hsum
  have hbig : μ * β ^ ((i₀ : ℕ) * g₀) ≤ |β ^ ((i₀ : ℕ) * g₀) * xiF β (fun j => k (i₀, j))| := by
    rw [abs_mul, abs_of_pos (pow_pos hβ0 _)]
    have := (hb _ (hbd i₀)).2 hki₀
    nlinarith [pow_pos hβ0 ((i₀ : ℕ) * g₀)]
  have hsmall : |∑ i ∈ (univ : Finset (Fin T)).filter (fun i => i < i₀),
      β ^ ((i : ℕ) * g₀) * xiF β (fun j => k (i, j))| ≤
      T * Mx * β ^ ((i₀ : ℕ) * g₀ - g₀) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ (univ : Finset (Fin T)).filter (fun i => i < i₀),
        |β ^ ((i : ℕ) * g₀) * xiF β (fun j => k (i, j))| ≤ Mx * β ^ ((i₀ : ℕ) * g₀ - g₀) := by
      intro i hi
      have hlt := (Finset.mem_filter.1 hi).2
      rw [abs_mul, abs_of_pos (pow_pos hβ0 _), mul_comm]
      refine mul_le_mul (hb _ (hbd i)).1 (pow_le_pow_right₀ hβ.le ?_) (by positivity) hMx
      have h1 : (i : ℕ) + 1 ≤ (i₀ : ℕ) := hlt
      have : ((i : ℕ) + 1) * g₀ ≤ (i₀ : ℕ) * g₀ := Nat.mul_le_mul_right _ h1
      rw [add_mul, one_mul] at this
      omega
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((univ : Finset (Fin T)).filter (fun i => i < i₀)).card : ℝ) ≤ T := by
      have := Finset.card_filter_le (univ : Finset (Fin T)) (fun i => i < i₀)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have : 0 ≤ Mx * β ^ ((i₀ : ℕ) * g₀ - g₀) := by positivity
    nlinarith
  have hpow : β ^ ((i₀ : ℕ) * g₀) = β ^ ((i₀ : ℕ) * g₀ - g₀) * β ^ g₀ := by
    rw [← pow_add]
    congr 1
    have : 1 ≤ (i₀ : ℕ) := by
      by_contra h
      push Not at h
      have hi0 : (i₀ : ℕ) = 0 := by omega
      have := hsum
      rw [show (univ : Finset (Fin T)).filter (fun i => i < i₀) = ∅ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact Fin.le_def.2 (by omega)] at this
      rw [Finset.sum_empty, add_zero] at this
      have h' := this.symm
      rw [mul_eq_zero] at h'
      rcases h' with h' | h'
      · exact absurd h' (pow_ne_zero _ hβ0.ne')
      · exact (xiF_ne_zero hki₀) h'
    have : g₀ ≤ (i₀ : ℕ) * g₀ := by nlinarith
    omega
  have heq : |β ^ ((i₀ : ℕ) * g₀) * xiF β (fun j => k (i₀, j))| =
      |∑ i ∈ (univ : Finset (Fin T)).filter (fun i => i < i₀),
        β ^ ((i : ℕ) * g₀) * xiF β (fun j => k (i, j))| := by
    rw [show β ^ ((i₀ : ℕ) * g₀) * xiF β (fun j => k (i₀, j)) =
      -∑ i ∈ (univ : Finset (Fin T)).filter (fun i => i < i₀),
        β ^ ((i : ℕ) * g₀) * xiF β (fun j => k (i, j)) by linarith, abs_neg]
  have hP0 : 0 < β ^ ((i₀ : ℕ) * g₀ - g₀) := pow_pos hβ0 _
  have hgμ : (T : ℝ) * Mx < μ * β ^ g₀ := by
    have h1 : (T : ℝ) * Mx / μ < β ^ g₀ := by linarith
    rw [div_lt_iff₀ hμ] at h1
    linarith
  have : μ * (β ^ ((i₀ : ℕ) * g₀ - g₀) * β ^ g₀) ≤ T * Mx * β ^ ((i₀ : ℕ) * g₀ - g₀) := by
    rw [← hpow]; linarith
  nlinarith

/-- Bounded frequencies of the stack have bounded transposes. -/
theorem stackT_bdd (T g₀ K : ℕ) : ∃ C : ℕ, ∀ k : Fin T × Fin (dimP β) → ℤ,
    (∀ x, |k x| ≤ K) → ∀ l, |stackT T g₀ k l| ≤ C := by
  set A : Set (Fin T × Fin (dimP β) → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-(K : ℤ)) K
  have hAf : A.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hBf := (hAf.image fun k => ∑ l, |stackT (β := β) T g₀ k l|)
  obtain ⟨M, hM⟩ := hBf.bddAbove
  refine ⟨M.toNat, fun k hk l => ?_⟩
  have hkA : k ∈ A := fun x _ => abs_le.1 (hk x)
  have h1 : ∑ l, |stackT (β := β) T g₀ k l| ≤ M := hM ⟨k, hkA, rfl⟩
  have h2 : |stackT (β := β) T g₀ k l| ≤ ∑ l, |stackT (β := β) T g₀ k l| :=
    Finset.single_le_sum (f := fun l => |stackT (β := β) T g₀ k l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h3 : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
  omega

open Classical in
/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: for a box `dZ(· − ctr) < ε` tested at
`T` levels `ig₀` below a top coordinate, the proportion of the points of any translated mesh
`y₀ + p^{−1}ℤ^d` failing every level is at most `η`, for every large `p`. -/
theorem mesh_trials (hβ : 1 < β) (ctr : Fin (dimP β) → ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {η : ℝ} (hη : 0 < η) : ∃ T g₀ p₁ : ℕ, ∀ p : ℕ, p₁ < p → ∀ y₀ : Fin (dimP β) → ℝ,
      ((((univ : Finset (Fin (dimP β) → Fin p)).filter fun c =>
        ∀ i : Fin T, ∃ j, ε ≤ dZ ((Amul^[(i : ℕ) * g₀] (meshV p y₀ c)) j - ctr j)).card : ℕ) : ℝ) ≤
        η * (p : ℝ) ^ dimP β := by
  set q : ℝ := (ε / 2) ^ dimP β with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity)
    (show 1 - q < 1 by linarith)
  set ρ : ℝ := ε / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((T : ℝ) * dimP β) / (4 * ρ ^ 2))
  obtain ⟨g₀, hg₀⟩ := stackT_ne_zero (β := β) hβ K T
  obtain ⟨C, hC⟩ := stackT_bdd (β := β) T g₀ K
  refine ⟨T, g₀, C, fun p hp y₀ => ?_⟩
  have hp0 : 0 < p := by omega
  set G : ℕ := max (K + 1) (⌈4 / ε⌉₊ + 1) with hG
  have hKG : K < G := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)
  have hG0 : 0 < G := by omega
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG0
  have hGε : 4 / ε ≤ G := by
    have h1 : (⌈4 / ε⌉₊ : ℝ) ≤ G := by exact_mod_cast (le_max_right _ _).trans' (Nat.le_succ _)
    exact (Nat.le_ceil _).trans h1
  -- mesh nonresonance
  have hres : ∀ ι : Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 →
      ∃ l, ¬ (p : ℤ) ∣ stackT T g₀ (freqF ι) l := by
    intro ι hι
    have hbd : ∀ x, |freqF ι x| ≤ K := by
      intro x
      unfold freqF
      have h1 := (ι x).1.isLt
      have h2 := (ι x).2.isLt
      rw [abs_le]
      constructor <;> omega
    have hne := hg₀ _ hbd hι
    obtain ⟨l, hl⟩ : ∃ l, stackT T g₀ (freqF ι) l ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    refine ⟨l, fun hdvd => hl ?_⟩
    have hb := hC _ hbd l
    have hpC : (C : ℤ) < p := by exact_mod_cast hp
    exact Int.eq_zero_of_abs_lt_dvd hdvd (by omega)
  set E : Set (Fin T × Fin (dimP β) → ℝ) := {y | ∀ i, ∃ j, ε ≤ dZ (y (i, j) - ctr j)} with hE
  have hvis := mesh_visits_le hKG hp0 hρ0 (stackA T g₀) (stackT T g₀) (dotR_stackA T g₀)
    (stackT_zero T g₀) hres y₀ E
  have hsubE : (univ : Finset (Fin (dimP β) → Fin p)).filter (fun c =>
        ∀ i : Fin T, ∃ j, ε ≤ dZ ((Amul^[(i : ℕ) * g₀] (meshV p y₀ c)) j - ctr j)) ⊆
      (univ : Finset (Fin (dimP β) → Fin p)).filter
        (fun c => stackA T g₀ (meshV p y₀ c) ∈ E) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, by simpa [hE, stackA] using hc.2⟩
  have hcardE := Finset.card_le_card hsubE
  have hq1' : 0 ≤ 2 * (ε - ρ) - 2 / G := by
    have : 2 / (G : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hGr]
      have := mul_le_mul_of_nonneg_left hGε hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at this
      linarith
    rw [hρ]; linarith
  have hgrid := grid_fail_le hG0 ctr (show 0 < ε - ρ by rw [hρ]; linarith)
    (show 2 * (ε - ρ) ≤ 1 by rw [hρ]; linarith) hq1' E (fun e he => he)
  have hqq : 1 - (2 * (ε - ρ) - 2 / G) ^ dimP β ≤ 1 - q := by
    have : ε / 2 ≤ 2 * (ε - ρ) - 2 / G := by
      have : 2 / (G : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hGr]
        have := mul_le_mul_of_nonneg_left hGε hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at this
        linarith
      rw [hρ]; linarith
    have := pow_le_pow_left₀ (by positivity) this (dimP β)
    linarith
  have hq1'' : 0 ≤ 1 - (2 * (ε - ρ) - 2 / G) ^ dimP β := by
    have : 2 * (ε - ρ) - 2 / G ≤ 1 := by
      have : 0 ≤ 2 / (G : ℝ) := by positivity
      rw [hρ]; linarith
    have := pow_le_one₀ hq1' this (n := dimP β)
    linarith
  have hfrac : (((univ : Finset (Fin T × Fin (dimP β) → Fin G)).filter
        fun c => ∃ e ∈ E, Near ρ e (gridPt G c)).card : ℝ) /
      (G : ℝ) ^ Fintype.card (Fin T × Fin (dimP β)) ≤ η / 4 :=
    hgrid.trans ((pow_le_pow_left₀ hq1'' hqq T).trans hT.le)
  have hτ : (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2) ≤ 1 / 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hK
    push_cast
    nlinarith
  have hpd : 0 ≤ (p : ℝ) ^ dimP β := by positivity
  have h1 := hvis.trans (mul_le_mul_of_nonneg_left (by convert hfrac using 4) hpd)
  have h2 : (1 - (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2)) *
      ((((univ : Finset (Fin (dimP β) → Fin p)).filter
        (fun c => stackA T g₀ (meshV p y₀ c) ∈ E)).card : ℕ) : ℝ) ≤ (p : ℝ) ^ dimP β * (η / 4) := by
    convert h1 using 3
    congr 1
    ext c
    simp only [Finset.mem_filter]
  have hcnt0 : (0 : ℝ) ≤ ((((univ : Finset (Fin (dimP β) → Fin p)).filter
        (fun c => stackA T g₀ (meshV p y₀ c) ∈ E)).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hE' : ((((univ : Finset (Fin (dimP β) → Fin p)).filter
        (fun c => stackA T g₀ (meshV p y₀ c) ∈ E)).card : ℕ) : ℝ) ≤ η * (p : ℝ) ^ dimP β := by
    nlinarith
  exact (Nat.cast_le.2 hcardE).trans hE'

/-! ### Invertibility of `β` modulo large primes -/

omit [Fact (IsIntegral ℤ β)] in
/-- `β` is invertible modulo every large prime: `βy = 1 + pv` with `y ∈ ℤ[β]`. -/
theorem inv_mod_p (hP : IsPisot β) : ∃ N₀ : ℕ, ∀ p : ℕ, p.Prime → N₀ < p →
    ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  set f := minpoly ℤ β with hf
  set a₀ := f.coeff 0 with ha₀
  have hmap : minpoly ℚ β = f.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hP.1
  have ha₀ne : a₀ ≠ 0 := by
    have h := minpoly.coeff_zero_ne_zero (isIntegral_rat (β := β) (hβ := ⟨hP.1⟩)) hβ0
    rw [hmap, Polynomial.coeff_map] at h
    intro h0
    apply h
    rw [← ha₀, h0, map_zero]
  have hroot : β * Polynomial.aeval β (Polynomial.divX f) + a₀ = 0 := by
    have h1 := congrArg (Polynomial.aeval β) (Polynomial.X_mul_divX_add f)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, minpoly.aeval] at h1
    simpa using h1
  refine ⟨a₀.natAbs, fun p hp hpN => ?_⟩
  have hndvd : ¬ (p : ℤ) ∣ a₀ := by
    intro h
    have := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.2 ha₀ne) this
    omega
  have hcop : IsCoprime a₀ (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    rcases Int.gcd_dvd_right a₀ (p : ℤ) |> fun h => (Nat.dvd_prime hp).1 (by
      have := Int.gcd_dvd_right a₀ (p : ℤ)
      exact Int.natCast_dvd_natCast.1 (by simpa using this)) with h | h
    · exact h
    · exfalso
      apply hndvd
      have := Int.gcd_dvd_left a₀ (p : ℤ)
      rw [h] at this
      exact this
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨-(u : ℝ) * Polynomial.aeval β (Polynomial.divX f), ?_, -v, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.intCast_mem _ _)) ?_
    exact Polynomial.aeval_mem_adjoin_singleton ℤ β
  · have huv' : (u : ℝ) * a₀ + v * p = 1 := by exact_mod_cast huv
    have : β * (-(u : ℝ) * Polynomial.aeval β (Polynomial.divX f)) = (u : ℝ) * a₀ := by
      have h2 : β * Polynomial.aeval β (Polynomial.divX f) = -a₀ := by linarith
      calc β * (-(u : ℝ) * Polynomial.aeval β (Polynomial.divX f)) =
          -(u : ℝ) * (β * Polynomial.aeval β (Polynomial.divX f)) := by ring
        _ = (u : ℝ) * a₀ := by rw [h2]; ring
    rw [this]
    push_cast
    linarith

theorem phys_cast_AmulZ_iterate (n : ℕ) (c : Fin (dimP β) → ℤ) :
    ∑ i, (((AmulZ^[n] c) i : ℤ) : ℝ) * β ^ (i : ℕ) = β ^ n * ∑ k, (c k : ℝ) * β ^ (k : ℕ) := by
  have h1 : ∀ l : Fin (dimP β) → ℝ, phys β (Amul^[n] l) = β ^ n * phys β l := by
    intro l
    induction n generalizing l with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', phys_Amul, ih, pow_succ]; ring
  have h2 := h1 (fun k => (c k : ℝ))
  rw [Amul_iterate_intCast] at h2
  exact h2

/-- `A^n` is injective modulo `p` when `β` is invertible modulo `p`. -/
theorem dvd_of_dvd_AmulZ {p : ℕ} (hinv : ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ,
    β * y = 1 + p * v) (n : ℕ) (c : Fin (dimP β) → ℤ) (hc : ∀ i, (p : ℤ) ∣ (AmulZ^[n] c) i) :
    ∀ i, (p : ℤ) ∣ c i := by
  obtain ⟨y, hy, v, hyv⟩ := hinv
  choose e he using hc
  set lam : ℝ := ∑ k, (c k : ℝ) * β ^ (k : ℕ) with hlam
  have hmu : β ^ n * lam = p * ∑ i, (e i : ℝ) * β ^ (i : ℕ) := by
    rw [← phys_cast_AmulZ_iterate, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i]; push_cast; ring
  -- `(1 + pv)^n = 1 + p w`
  have hpow : ∀ m : ℕ, ∃ w : ℤ, (1 + (p : ℝ) * v) ^ m = 1 + p * w := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w + v + p * w * v, ?_⟩
      rw [pow_succ, hw]; push_cast; ring
  obtain ⟨w, hw⟩ := hpow n
  have hb : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.subset_adjoin rfl
  have hlamA : lam ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := intSum_mem_adjoin c (fun k => (k : ℕ))
  have hmuA : ∑ i, (e i : ℝ) * β ^ (i : ℕ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) :=
    intSum_mem_adjoin e (fun k => (k : ℕ))
  set ν := y ^ n * ∑ i, (e i : ℝ) * β ^ (i : ℕ) - w * lam with hν
  have hνA : ν ∈ Algebra.adjoin ℤ ({β} : Set ℝ) :=
    Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hy _) hmuA)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) hlamA)
  have hlamν : lam = p * ν := by
    have h1 : (β * y) ^ n * lam = y ^ n * (p * ∑ i, (e i : ℝ) * β ^ (i : ℕ)) := by
      rw [mul_pow, mul_comm (β ^ n), mul_assoc, hmu]
    rw [hyv, hw] at h1
    rw [hν]
    linarith
  obtain ⟨e', he'⟩ := exists_int_coords hνA
  have hz : ∑ k, ((c k - p * e' k : ℤ) : ℝ) * β ^ (k : ℕ) = 0 := by
    have : ∑ k, ((c k - p * e' k : ℤ) : ℝ) * β ^ (k : ℕ) = lam - p * ν := by
      rw [he', Finset.mul_sum, hlam, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [this, hlamν, sub_self]
  have h0 := int_coords_eq_zero _ hz
  intro i
  have := congrFun h0 i
  simp only [Pi.zero_apply] at this
  exact ⟨e' i, by linarith⟩

/-- The reduction of `A^n c` modulo `p`. -/
def redA (p : ℕ) [NeZero p] (n : ℕ) (c : Fin (dimP β) → Fin p) : Fin (dimP β) → Fin p :=
  fun i => ⟨((AmulZ^[n] (fun j => ((c j : ℕ) : ℤ))) i % p).toNat, by
    have hp : (0 : ℤ) < p := by exact_mod_cast (NeZero.pos p)
    have h1 := Int.emod_nonneg ((AmulZ^[n] (fun j => ((c j : ℕ) : ℤ))) i) hp.ne'
    have h2 := Int.emod_lt_of_pos ((AmulZ^[n] (fun j => ((c j : ℕ) : ℤ))) i) hp
    omega⟩

theorem AmulZ_iterate_sub (n : ℕ) (a b : Fin (dimP β) → ℤ) :
    AmulZ^[n] (a - b) = AmulZ^[n] a - AmulZ^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : AmulZ (a - b) = AmulZ a - AmulZ b := by
      funext i; simp only [AmulZ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [this, ih]

theorem redA_injective {p : ℕ} [NeZero p] (hinv : ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ),
    ∃ v : ℤ, β * y = 1 + p * v) (n : ℕ) : Function.Injective (redA (β := β) p n) := by
  intro c c' h
  have hdvd : ∀ i, (p : ℤ) ∣ (AmulZ^[n] (fun j => ((c j : ℕ) : ℤ) - ((c' j : ℕ) : ℤ))) i := by
    intro i
    have hi := congrArg (fun f => ((f i : ℕ) : ℤ)) h
    simp only [redA] at hi
    have hp : (0 : ℤ) < p := by exact_mod_cast (NeZero.pos p)
    have h1 := Int.emod_nonneg ((AmulZ^[n] (fun j => ((c j : ℕ) : ℤ))) i) hp.ne'
    have h2 := Int.emod_nonneg ((AmulZ^[n] (fun j => ((c' j : ℕ) : ℤ))) i) hp.ne'
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hi
    have e : (fun j => ((c j : ℕ) : ℤ) - ((c' j : ℕ) : ℤ)) =
        (fun j => ((c j : ℕ) : ℤ)) - (fun j => ((c' j : ℕ) : ℤ)) := rfl
    rw [e, AmulZ_iterate_sub]
    exact Int.ModEq.dvd hi.symm
  have h2 := dvd_of_dvd_AmulZ hinv n _ hdvd
  funext j
  have hj := h2 j
  have hlt1 := (c j).isLt
  have hlt2 := (c' j).isLt
  have hz : ((c j : ℕ) : ℤ) - ((c' j : ℕ) : ℤ) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hj ?_
    rw [abs_lt]; constructor <;> omega
  exact Fin.ext (by omega)

theorem Amul_iterate_meshV {p : ℕ} [NeZero p] (n : ℕ) (y₀ : Fin (dimP β) → ℝ)
    (c : Fin (dimP β) → Fin p) :
    ∃ m : Fin (dimP β) → ℤ, Amul^[n] (meshV p y₀ c) =
      meshV p (Amul^[n] y₀) (redA p n c) + fun j => (m j : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (NeZero.pos p)
  have hpz : (0 : ℤ) < p := by exact_mod_cast (NeZero.pos p)
  have e1 : meshV p y₀ c = y₀ + (1 / (p : ℝ)) • (fun j => (((fun j => ((c j : ℕ) : ℤ)) j : ℤ) : ℝ)) := by
    funext l; simp [meshV]; ring
  rw [e1, Amul_iterate_add, Amul_iterate_smul, Amul_iterate_intCast]
  set a := AmulZ^[n] (fun j => ((c j : ℕ) : ℤ)) with ha
  refine ⟨fun j => a j / p, ?_⟩
  funext j
  simp only [meshV, redA, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := Int.emod_nonneg (a j) hpz.ne'
  rw [← ha]
  have hcast : (((a j % p).toNat : ℕ) : ℝ) = ((a j % p : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
  rw [hcast]
  have hdiv : (a j : ℝ) = (a j % p : ℤ) + p * (a j / p : ℤ) := by
    have := Int.mul_ediv_add_emod (a j) p
    have h' : (a j : ℝ) = ((p * (a j / p) + a j % p : ℤ) : ℝ) := by rw [this]
    rw [h']; push_cast; ring
  rw [hdiv]
  field_simp
  ring

open Classical in
/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: as `mesh_trials` for the levels
`n + ig₀` of arbitrary depth `n` below the mesh coordinate, for every large prime `p` modulo
which `β` is invertible: `A^n` permutes the mesh. -/
theorem mesh_trials_deep (hβ : 1 < β) (ctr : Fin (dimP β) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {η : ℝ} (hη : 0 < η) : ∃ T g₀ p₁ : ℕ, ∀ p : ℕ, p₁ < p →
      (∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ), ∃ v : ℤ, β * y = 1 + p * v) →
      ∀ (n : ℕ) (y₀ : Fin (dimP β) → ℝ),
      ((((univ : Finset (Fin (dimP β) → Fin p)).filter fun c =>
        ∀ i : Fin T, ∃ j, ε ≤ dZ ((Amul^[n + (i : ℕ) * g₀] (meshV p y₀ c)) j - ctr j)).card : ℕ) :
          ℝ) ≤ η * (p : ℝ) ^ dimP β := by
  obtain ⟨T, g₀, p₁, h⟩ := mesh_trials (β := β) hβ ctr hε hε1 hη
  refine ⟨T, g₀, p₁, fun p hp hinv n y₀ => ?_⟩
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨hp0.ne'⟩
  have hbij : Function.Bijective (redA (β := β) p n) :=
    (Finite.injective_iff_bijective).1 (redA_injective hinv n)
  have hsub : ((univ : Finset (Fin (dimP β) → Fin p)).filter fun c =>
      ∀ i : Fin T, ∃ j, ε ≤ dZ ((Amul^[n + (i : ℕ) * g₀] (meshV p y₀ c)) j - ctr j)).map
        ⟨redA p n, hbij.1⟩ ⊆ (univ : Finset (Fin (dimP β) → Fin p)).filter fun c =>
      ∀ i : Fin T, ∃ j, ε ≤ dZ ((Amul^[(i : ℕ) * g₀] (meshV p (Amul^[n] y₀) c)) j - ctr j) := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hc'
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hc.2 i
    refine ⟨j, ?_⟩
    obtain ⟨m, hm⟩ := Amul_iterate_meshV (β := β) n y₀ c
    rw [add_comm n, Function.iterate_add_apply, hm, Amul_iterate_add,
      Amul_iterate_intCast] at hj
    simp only [Function.Embedding.coeFn_mk, Pi.add_apply] at hj ⊢
    rwa [show (Amul^[(i : ℕ) * g₀] (meshV p (Amul^[n] y₀) (redA p n c))) j +
      ((AmulZ^[(i : ℕ) * g₀] m j : ℤ) : ℝ) - ctr j =
      ((Amul^[(i : ℕ) * g₀] (meshV p (Amul^[n] y₀) (redA p n c))) j - ctr j) +
        ((AmulZ^[(i : ℕ) * g₀] m j : ℤ) : ℝ) by ring, dZ_add_int] at hj
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_map] at h1
  exact (Nat.cast_le.2 h1).trans (h p hp (Amul^[n] y₀))

end

end GelfondSarnak.Pisot
