import GelfondSarnak.Pisot.RayTori
import GelfondSarnak.Pisot.Marker

/-!
# Separated trials (Appendix C, Lemmas `c:separated-trials` and `c:marker-failure`, first part)

The tests of a fixed box at finitely many separated levels `h_1 < ⋯ < h_T` along the inputs
`v = an + b` are the visits of one linear flow on the joint torus `(ℝ/ℤ)^{T×d}`: the level-`h`
point `p_h(v) = −vβ^{−h}η` is linear in `n`. A character `k = (k_i)` of the joint torus has
frequency `−a ∑_i β^{−h_i} ξ(k_i)` with `ξ(k) = ∑_j k_j η_j ≠ 0` for `k ≠ 0`; for characters of
bounded degree this frequency is small and nonzero when the levels are high and their gaps large
("In a pair of distinct centers the lower-height frequency dominates, by their diverging
separation"; `trials_nonres`). The grid majorant of `Fejer.lean` then bounds the proportion of
inputs failing every test by `(1 − (2ε)^d)^T + η` (`trials_fail`), uniformly in `b`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

theorem pow_sub_pow_le_mul {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    ∀ n : ℕ, x ^ n - y ^ n ≤ n * (x - y)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_le_mul hy hyx hx n
    have h1 : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + y ^ n * (x - y) := by ring
    have hxn : 0 ≤ x ^ n - y ^ n := sub_nonneg.2 (pow_le_pow_left₀ hy hyx n)
    have hyn : y ^ n ≤ 1 := pow_le_one₀ hy (hyx.trans hx)
    have hxy : 0 ≤ x - y := sub_nonneg.2 hyx
    rw [h1]
    push_cast
    have e1 : x * (x ^ n - y ^ n) ≤ x ^ n - y ^ n := by nlinarith
    have e2 : y ^ n * (x - y) ≤ x - y := by nlinarith
    linarith

/-- At least `2ε'G − 2` grid points `c/G` lie within `ε'` of `p` modulo `1`. -/
theorem card_near_ge {G : ℕ} (hG : 0 < G) (p : ℝ) {ε' : ℝ} (hε' : 0 < ε') (hε1 : 2 * ε' ≤ 1) :
    2 * ε' * G - 2 ≤
      (((univ : Finset (Fin G)).filter fun c : Fin G => dZ (((c : ℕ) : ℝ) / (G : ℝ) - p) < ε').card : ℝ) := by
  classical
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  set a0 : ℤ := ⌊(G : ℝ) * p - G * ε'⌋ + 1 with ha0
  set n : ℕ := ⌊2 * ε' * G⌋₊ - 1 with hn
  have hn1 : 2 * ε' * G - 2 ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌊2 * ε' * G⌋₊ with h0 | h0
    · have := Nat.floor_eq_zero.1 h0
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    · have h1 : ((⌊2 * ε' * G⌋₊ - 1 : ℕ) : ℝ) = (⌊2 * ε' * G⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hn, h1]
      have := Nat.lt_floor_add_one (2 * ε' * G)
      linarith
  have hnG : n < G := by
    have : (⌊2 * ε' * G⌋₊ : ℝ) ≤ G := by
      have := Nat.floor_le (show 0 ≤ 2 * ε' * G by positivity)
      nlinarith
    have : ⌊2 * ε' * G⌋₊ ≤ G := by exact_mod_cast this
    omega
  set f : ℕ → Fin G := fun j => ⟨((a0 + j) % (G : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (a0 + j) (show (G : ℤ) ≠ 0 by exact_mod_cast hG.ne')
    have h2 := Int.emod_lt_of_pos (a0 + j) (show (0 : ℤ) < G by exact_mod_cast hG)
    omega⟩ with hf
  have hfv : ∀ j : ℕ, (((f j : ℕ) : ℤ)) = (a0 + j) % (G : ℤ) := by
    intro j
    simp only [hf]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hG.ne'))
  have hmaps : ∀ j ∈ range n, f j ∈ (univ : Finset (Fin G)).filter
      (fun c : Fin G => dZ (((c : ℕ) : ℝ) / (G : ℝ) - p) < ε') := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hq : (((f j : ℕ) : ℝ)) = ((a0 + j : ℤ) : ℝ) - G * (((a0 + j) / (G : ℤ) : ℤ) : ℝ) := by
      have := hfv j
      have e : (a0 + j) % (G : ℤ) = (a0 + j) - G * ((a0 + j) / G) := Int.emod_def _ _
      rw [e] at this
      have : (((f j : ℕ) : ℤ) : ℝ) = (((a0 + j) - G * ((a0 + j) / G) : ℤ) : ℝ) := by rw [this]
      push_cast at this ⊢
      linarith
    have e2 : ((f j : ℕ) : ℝ) / G - p = (((a0 + j : ℤ) : ℝ) / G - p) +
        ((-((a0 + j) / (G : ℤ)) : ℤ) : ℝ) := by
      rw [hq]; push_cast; field_simp; ring
    rw [e2, dZ_add_int]
    refine lt_of_le_of_lt (dZ_le _ 0) ?_
    simp only [Int.cast_zero, sub_zero]
    rw [abs_lt]
    have hlo : (G : ℝ) * p - G * ε' < a0 := by
      rw [ha0]; push_cast; exact Int.lt_floor_add_one _
    have hhi : ((a0 + j : ℤ) : ℝ) < G * p + G * ε' := by
      have h1 : (a0 : ℝ) ≤ G * p - G * ε' + 1 := by
        rw [ha0]; push_cast; linarith [Int.floor_le ((G : ℝ) * p - G * ε')]
      have h2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj'
      have h3 : (n : ℝ) + 1 ≤ 2 * ε' * G := by
        rcases Nat.eq_zero_or_pos ⌊2 * ε' * G⌋₊ with h0 | h0
        · rw [hn, h0] at hj'; omega
        · have h1' : ((⌊2 * ε' * G⌋₊ - 1 : ℕ) : ℝ) = (⌊2 * ε' * G⌋₊ : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          rw [hn, h1']
          have := Nat.floor_le (show 0 ≤ 2 * ε' * G by positivity)
          linarith
      push_cast
      nlinarith
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hGr]; push_cast; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hGr]; push_cast at hhi ⊢; nlinarith
  have hinj : Set.InjOn f (range n : Set ℕ) := by
    intro j hj j' hj' hjj
    have h1 := hfv j
    have h2 := hfv j'
    rw [hjj] at h1
    have hmod : (a0 + j) % (G : ℤ) = (a0 + j') % (G : ℤ) := h1.symm.trans h2
    have hdvd : (G : ℤ) ∣ ((j : ℤ) - j') := by
      have := Int.emod_emod_of_dvd
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      have e1 : (j : ℤ) % G = (a0 + j - a0) % G := by ring_nf
      have e2 : (j' : ℤ) % G = (a0 + j' - a0) % G := by ring_nf
      rw [e1, e2, Int.sub_emod (a0 + j), Int.sub_emod (a0 + j'), hmod]
      simp
    have hjn := Finset.mem_coe.1 hj
    have hjn' := Finset.mem_coe.1 hj'
    rw [Finset.mem_range] at hjn hjn'
    have habs : |(j : ℤ) - j'| < G := by rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd habs
    omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hcard
  have : (n : ℝ) ≤ (((univ : Finset (Fin G)).filter
      fun c : Fin G => dZ (((c : ℕ) : ℝ) / (G : ℝ) - p) < ε').card : ℝ) := by exact_mod_cast hcard
  linarith

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- `ξ(m) = ∑_j m_j η_j`, the trace-dual frequency (c:trace-dual) of the character `m` along the
physical ray. -/
def xiF (m : Fin (dimP β) → ℤ) : ℝ := ∑ j, (m j : ℝ) * eta β j

/-- `ξ(m) ≠ 0` for `m ≠ 0`: the trace-dual basis is linearly independent over `ℚ`. -/
theorem xiF_ne_zero {m : Fin (dimP β) → ℤ} (hm : m ≠ 0) : xiF β m ≠ 0 := by
  intro h
  apply hm
  have hli := (dualB β).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have h' : (∑ j, ((m j : ℚ)) • dualB β j : Fld β) = 0 := by
    apply Subtype.val_injective
    rw [IntermediateField.coe_zero, ← h]
    unfold xiF eta
    simp only [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.smul_def]
    push_cast
    rfl
  funext j
  have := hli (fun j => (m j : ℚ)) h' j
  exact_mod_cast this

theorem card_filter_rows {T : ℕ} {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (Q : (Y → Z) → Prop) [DecidablePred Q] :
    ((univ : Finset (Fin T × Y → Z)).filter fun c => ∀ i, Q (fun y => c (i, y))).card =
      ((univ : Finset (Y → Z)).filter Q).card ^ T := by
  have h1 : ((univ : Finset (Fin T × Y → Z)).filter fun c => ∀ i, Q (fun y => c (i, y))).card =
      (Fintype.piFinset fun _ : Fin T => (univ : Finset (Y → Z)).filter Q).card := by
    refine Finset.card_equiv (Equiv.curry (Fin T) Y Z) fun c => ?_
    simp [Fintype.mem_piFinset, Equiv.curry]
    rfl
  rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem card_filter_cols {d G : ℕ} (R : Fin d → Fin G → Prop) [∀ j, DecidablePred (R j)] :
    ((univ : Finset (Fin d → Fin G)).filter fun f => ∀ j, R j (f j)).card =
      ∏ j, ((univ : Finset (Fin G)).filter (R j)).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext f
  simp [Fintype.mem_piFinset]

theorem exists_xiF_bounds (K : ℕ) : ∃ μ Mx : ℝ, 0 < μ ∧ 0 ≤ Mx ∧
    ∀ m : Fin (dimP β) → ℤ, (∀ j, |m j| ≤ K) → |xiF β m| ≤ Mx ∧ (m ≠ 0 → μ ≤ |xiF β m|) := by
  set A : Set (Fin (dimP β) → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-(K : ℤ)) K with hA
  have hAf : A.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  obtain ⟨μ, hμ, -, hμle⟩ := exists_pos_le_of_finite (hAf.image fun m => |xiF β m|)
  refine ⟨μ, K * ∑ j, |eta β j|, hμ, by positivity, fun m hm => ⟨?_, fun hm0 => ?_⟩⟩
  · unfold xiF
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    have : |(m j : ℝ)| ≤ K := by exact_mod_cast hm j
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  · refine hμle _ ⟨m, ?_, rfl⟩ (abs_pos.2 (xiF_ne_zero hm0))
    intro j _
    exact abs_le.1 (hm j)

variable (β) in
/-- The direction `θ_{i,j} = −aβ^{−h_i}η_j` of the joint flow of the tests at the levels
`h_i`. -/
def thetaT {T : ℕ} (a : ℝ) (lev : Fin T → ℕ) : Fin T × Fin (dimP β) → ℝ :=
  fun x => -(a / β ^ lev x.1) * eta β x.2

theorem dotR_thetaT {T : ℕ} (a : ℝ) (lev : Fin T → ℕ) (k : Fin T × Fin (dimP β) → ℤ) :
    dotR k (thetaT β a lev) = -a * ∑ i, xiF β (fun j => k (i, j)) / β ^ lev i := by
  unfold dotR thetaT xiF
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Paper, Appendix C, Lemma `c:separated-trials` (nonresonance): for characters of degree at
most `K` of the joint torus, the frequency `−a ∑_i β^{−h_i} ξ(k_i)` is not an integer once the
levels are above `H₀` with gaps at least `g₀`: the lowest level with `k_i ≠ 0` dominates. -/
theorem trials_nonres (hβ : 1 < β) {a : ℝ} (ha : 0 < a) (K T : ℕ) :
    ∃ g0 H0 : ℕ, ∀ lev : Fin T → ℕ, (∀ i j, i < j → lev i + g0 ≤ lev j) → (∀ i, H0 ≤ lev i) →
      ∀ k : Fin T × Fin (dimP β) → ℤ, (∀ x, |k x| ≤ K) → k ≠ 0 →
        ePhase (dotR k (thetaT β a lev)) ≠ 1 := by
  classical
  have hβ0 : 0 < β := by linarith
  obtain ⟨μ, Mx, hμ, hMx, hb⟩ := exists_xiF_bounds (β := β) K
  obtain ⟨g0, hg0⟩ := pow_unbounded_of_one_lt (T * Mx / (μ / 2)) hβ
  obtain ⟨H0, hH0⟩ := pow_unbounded_of_one_lt (a * T * Mx) hβ
  refine ⟨g0, H0, fun lev hgap hH k hk hk0 => ?_⟩
  set row : Fin T → Fin (dimP β) → ℤ := fun i j => k (i, j) with hrow
  have hrowb : ∀ i j, |row i j| ≤ K := fun i j => hk (i, j)
  set s : Fin T → ℝ := fun i => xiF β (row i) / β ^ lev i with hs
  have hsle : ∀ i, |s i| ≤ Mx / β ^ lev i := by
    intro i
    rw [hs, abs_div, abs_of_pos (pow_pos hβ0 _)]
    exact div_le_div_of_nonneg_right (hb _ (hrowb i)).1 (pow_pos hβ0 _).le
  have hsH : ∀ i, |s i| ≤ Mx / β ^ H0 := by
    intro i
    refine (hsle i).trans (div_le_div_of_nonneg_left hMx (pow_pos hβ0 _)
      (pow_le_pow_right₀ hβ.le (hH i)))
  rw [Ne, ePhase_eq_one_iff]
  rintro ⟨z, hz⟩
  rw [dotR_thetaT] at hz
  -- the total is small
  have hsum_small : |∑ i, s i| < 1 / a := by
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hsH i) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, lt_div_iff₀ ha]
    have hp := pow_pos hβ0 H0
    rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_one hp]
    linarith
  have hz0 : z = 0 := by
    have : |(z : ℝ)| < 1 := by
      rw [← hz, abs_mul, abs_neg, abs_of_pos ha]
      have := mul_lt_mul_of_pos_left hsum_small ha
      rwa [mul_one_div_cancel ha.ne'] at this
    have : |z| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.mp this
  have hsum0 : ∑ i, s i = 0 := by
    rw [hz0, Int.cast_zero] at hz
    rcases mul_eq_zero.1 hz with h | h
    · linarith
    · exact h
  -- the lowest nonzero row dominates
  have hne : ((univ : Finset (Fin T)).filter fun i => row i ≠ 0).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    apply hk0
    funext x
    have := hcon (Finset.mem_univ x.1)
    push_neg at this
    exact congrFun this x.2
  set i0 := ((univ : Finset (Fin T)).filter fun i => row i ≠ 0).min' hne with hi0
  have hi0mem := Finset.min'_mem _ hne
  rw [← hi0, Finset.mem_filter] at hi0mem
  have hlow : ∀ i, i < i0 → row i = 0 := by
    intro i hi
    by_contra hne'
    have hmem : i ∈ (univ : Finset (Fin T)).filter fun i => row i ≠ 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hne'⟩
    have := Finset.min'_le _ i hmem
    rw [← hi0] at this
    exact absurd hi (not_lt.2 this)
  have hs0 : μ / β ^ lev i0 ≤ |s i0| := by
    rw [hs, abs_div, abs_of_pos (pow_pos hβ0 _)]
    exact div_le_div_of_nonneg_right ((hb _ (hrowb i0)).2 hi0mem.2) (pow_pos hβ0 _).le
  have hothers : ∀ i ∈ (univ : Finset (Fin T)).erase i0, |s i| ≤ Mx / β ^ (lev i0 + g0) := by
    intro i hi
    have hii0 := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hii0 with hlt | hgt
    · have : s i = 0 := by
        rw [hs]; simp only [hlow i hlt]
        simp [xiF]
      rw [this, abs_zero]; positivity
    · refine (hsle i).trans (div_le_div_of_nonneg_left hMx (pow_pos hβ0 _)
        (pow_le_pow_right₀ hβ.le (hgap i0 i hgt)))
  have hsplit := Finset.add_sum_erase (univ : Finset (Fin T)) s (Finset.mem_univ i0)
  rw [hsum0] at hsplit
  have hrest : |∑ i ∈ (univ : Finset (Fin T)).erase i0, s i| ≤ T * (Mx / β ^ (lev i0 + g0)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hothers).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Finset.card_erase_le (s := (univ : Finset (Fin T))) (a := i0)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hTb : T * (Mx / β ^ (lev i0 + g0)) < μ / β ^ lev i0 := by
    rw [pow_add, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (pow_pos hβ0 _)]
    have hp := pow_pos hβ0 (lev i0)
    have : T * Mx < μ / 2 * β ^ g0 := by
      rw [div_lt_iff₀ (by positivity)] at hg0; linarith
    have hg : 0 < β ^ g0 := pow_pos hβ0 g0
    have h2 : T * Mx < μ * β ^ g0 := by nlinarith
    calc (T : ℝ) * Mx * β ^ lev i0 < μ * β ^ g0 * β ^ lev i0 := mul_lt_mul_of_pos_right h2 hp
      _ = μ * (β ^ lev i0 * β ^ g0) := by ring
  have : |s i0| = |∑ i ∈ (univ : Finset (Fin T)).erase i0, s i| := by
    rw [show s i0 = -∑ i ∈ (univ : Finset (Fin T)).erase i0, s i by linarith, abs_neg]
  linarith

open Classical in
/-- The grid majorant of the failure set: at most a proportion `(1 − q^d)^T`,
`q = 2(ε − ρ) − 2/G`, of the grid points of `(ℝ/ℤ)^{T×d}` lies within `ρ` of a point failing the
test `dZ(· − p) < ε` in every row. -/
theorem grid_fail_le {T d G : ℕ} (hG : 0 < G) (p : Fin d → ℝ) {ε ρ : ℝ} (hερ : 0 < ε - ρ)
    (hε1 : 2 * (ε - ρ) ≤ 1) (hq1 : 0 ≤ 2 * (ε - ρ) - 2 / G) (E : Set (Fin T × Fin d → ℝ))
    (hE : ∀ e ∈ E, ∀ i, ∃ j, ε ≤ dZ (e (i, j) - p j)) :
    (((univ : Finset (Fin T × Fin d → Fin G)).filter
        fun c => ∃ e ∈ E, Near ρ e (gridPt G c)).card : ℝ) /
      (G : ℝ) ^ Fintype.card (Fin T × Fin d) ≤ (1 - (2 * (ε - ρ) - 2 / G) ^ d) ^ T := by
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  set q1 : ℝ := 2 * (ε - ρ) - 2 / G with hq1def
  set Q : (Fin d → Fin G) → Prop :=
    fun f => ∃ j, ε - ρ ≤ dZ (((f j : ℕ) : ℝ) / G - p j) with hQ
  -- step 1: the majorant set lies in the product set
  have hsub : ((univ : Finset (Fin T × Fin d → Fin G)).filter
      fun c => ∃ e ∈ E, Near ρ e (gridPt G c)) ⊆
      (univ : Finset (Fin T × Fin d → Fin G)).filter fun c => ∀ i, Q (fun j => c (i, j)) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    obtain ⟨-, e, he, hnear⟩ := hc
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hE e he i
    refine ⟨j, ?_⟩
    have h1 := hnear (i, j)
    have h2 := dZ_add_le (e (i, j) - gridPt G c (i, j)) (gridPt G c (i, j) - p j)
    rw [show e (i, j) - gridPt G c (i, j) + (gridPt G c (i, j) - p j) = e (i, j) - p j by ring] at h2
    simp only [gridPt] at h1 h2
    linarith
  -- step 2: rows
  have hrows := card_filter_rows (T := T) Q
  -- step 3: one row
  have hrow : (((univ : Finset (Fin d → Fin G)).filter Q).card : ℝ) ≤ (G : ℝ) ^ d * (1 - q1 ^ d) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin d → Fin G))) Q
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsplit
    have hneg : (univ : Finset (Fin d → Fin G)).filter (fun f => ¬ Q f) =
        (univ : Finset (Fin d → Fin G)).filter
          (fun f => ∀ j, dZ (((f j : ℕ) : ℝ) / G - p j) < ε - ρ) := by
      refine Finset.filter_congr fun f _ => ?_
      simp only [hQ, not_exists, not_le]
    rw [hneg, card_filter_cols (fun j (g : Fin G) => dZ (((g : ℕ) : ℝ) / G - p j) < ε - ρ)] at hsplit
    have hprod : (G : ℝ) ^ d * q1 ^ d ≤
        ∏ j : Fin d, ((((univ : Finset (Fin G)).filter
          fun g : Fin G => dZ (((g : ℕ) : ℝ) / G - p j) < ε - ρ).card : ℕ) : ℝ) := by
      have e : (G : ℝ) ^ d * q1 ^ d = ∏ _j : Fin d, ((G : ℝ) * q1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      rw [e]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => ?_)
      have := card_near_ge hG (p j) hερ hε1
      rw [hq1def, mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hGr.ne']
      linarith
    have hcast : (((univ : Finset (Fin d → Fin G)).filter Q).card : ℝ) +
        ∏ j : Fin d, ((((univ : Finset (Fin G)).filter
          fun g : Fin G => dZ (((g : ℕ) : ℝ) / G - p j) < ε - ρ).card : ℕ) : ℝ) = (G : ℝ) ^ d := by
      exact_mod_cast hsplit
    nlinarith
  calc (((univ : Finset (Fin T × Fin d → Fin G)).filter
        fun c => ∃ e ∈ E, Near ρ e (gridPt G c)).card : ℝ) / (G : ℝ) ^ Fintype.card (Fin T × Fin d)
      ≤ (((univ : Finset (Fin d → Fin G)).filter Q).card : ℝ) ^ T / ((G : ℝ) ^ d) ^ T := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, pow_mul]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := Finset.card_le_card hsub
        rw [hrows] at this
        exact_mod_cast this
    _ ≤ ((G : ℝ) ^ d * (1 - q1 ^ d)) ^ T / ((G : ℝ) ^ d) ^ T :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrow T) (by positivity)
    _ = (1 - q1 ^ d) ^ T := by
        rw [mul_pow, mul_div_assoc, mul_div_cancel₀]
        positivity

open Classical in
/-- Paper, Appendix C, Lemma `c:separated-trials` (failure of all trials): for the fixed box
`dZ(p_h(x) − p) < ε` in every coordinate, the proportion of `n < N` for which the input
`x = an + b` fails the box at every one of `T` levels `h_1 < ⋯ < h_T` above `H₀` with gaps
`≥ g₀` is at most `η` for all large `N`, uniformly in `b`. -/
theorem trials_fail (hβ : 1 < β) {a : ℝ} (ha : 0 < a) (p : Fin (dimP β) → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ T g0 H0 : ℕ, ∀ lev : Fin T → ℕ, (∀ i j, i < j → lev i + g0 ≤ lev j) →
      (∀ i, H0 ≤ lev i) → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ b : ℝ,
        (((range N).filter fun n : ℕ =>
          ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j - p j)).card : ℝ) ≤ η * N := by
  have hβ0 : 0 < β := by linarith
  set q : ℝ := (ε / 2) ^ dimP β with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity)
    (show 1 - q < 1 by linarith)
  set ρ : ℝ := ε / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((T : ℝ) * dimP β) / (4 * ρ ^ 2))
  obtain ⟨g0, H0, hnr⟩ := trials_nonres (β := β) hβ ha K T
  refine ⟨T, g0, H0, fun lev hgap hH => ?_⟩
  set θ := thetaT β a lev with hθ
  set G : ℕ := max (K + 1) (⌈4 / ε⌉₊ + 1) with hG
  have hKG : K < G := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)
  have hG0 : 0 < G := by omega
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG0
  have hGε : 4 / ε ≤ G := by
    have h1 : (⌈4 / ε⌉₊ : ℝ) ≤ G := by exact_mod_cast (le_max_right _ _).trans' (Nat.le_succ _)
    exact (Nat.le_ceil _).trans h1
  have hres : ∀ ι : Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 →
      ePhase (dotR (freqF ι) θ) ≠ 1 := by
    intro ι hι
    refine hnr lev hgap hH _ (fun x => ?_) hι
    unfold freqF
    have h1 := (ι x).1.isLt
    have h2 := (ι x).2.isLt
    rw [abs_le]
    constructor <;> omega
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * Cres K θ / η)
  refine ⟨N0, fun N hN b => ?_⟩
  set E : Set (Fin T × Fin (dimP β) → ℝ) := {y | ∀ i, ∃ j, ε ≤ dZ (y (i, j) - p j)} with hE
  set γ : Fin T × Fin (dimP β) → ℝ := fun x => -(b / β ^ lev x.1) * eta β x.2 with hγ
  have hvis := visits_le hKG hρ0 θ hres E γ N
  have hfilt : (range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ E) =
      (range N).filter (fun n : ℕ =>
        ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j - p j)) := by
    refine Finset.filter_congr fun n _ => ?_
    have e : ∀ i j, (n : ℝ) * (-(a / β ^ lev i) * eta β j) + -(b / β ^ lev i) * eta β j =
        -((a * n + b) / β ^ lev i) * eta β j := by
      intro i j; ring
    simp only [hE, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθ, hγ, thetaT, e]
  -- the grid majorant
  have hq1 : 0 ≤ 2 * (ε - ρ) - 2 / G := by
    have : 2 / (G : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hGr]
      have := mul_le_mul_of_nonneg_left hGε hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at this
      linarith
    rw [hρ]; linarith
  have hgrid := grid_fail_le hG0 p (show 0 < ε - ρ by rw [hρ]; linarith)
    (show 2 * (ε - ρ) ≤ 1 by rw [hρ]; linarith) hq1 E (fun e he => he)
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
  have hq1' : 0 ≤ 1 - (2 * (ε - ρ) - 2 / G) ^ dimP β := by
    have : 2 * (ε - ρ) - 2 / G ≤ 1 := by
      have : 0 ≤ 2 / (G : ℝ) := by positivity
      rw [hρ]; linarith
    have := pow_le_one₀ hq1 this (n := dimP β)
    linarith
  have hfrac : (((univ : Finset (Fin T × Fin (dimP β) → Fin G)).filter
        fun c => ∃ e ∈ E, Near ρ e (gridPt G c)).card : ℝ) /
      (G : ℝ) ^ Fintype.card (Fin T × Fin (dimP β)) ≤ η / 4 :=
    hgrid.trans ((pow_le_pow_left₀ hq1' hqq T).trans hT.le)
  -- the smoothing loss
  have hτ : (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2) ≤ 1 / 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hK
    push_cast
    nlinarith
  set cnt : ℝ := (((range N).filter fun n : ℕ =>
          ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j - p j)).card : ℝ) with hcnt
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  have hNr : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hC : 4 * Cres K θ < η * N := by
    rw [div_lt_iff₀ hη] at hN0
    nlinarith
  have hNfrac := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg N)
  have hvis' : (1 - (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2)) * cnt ≤
      N * ((((univ : Finset (Fin T × Fin (dimP β) → Fin G)).filter
        (fun c => ∃ e ∈ E, Near ρ e (gridPt G c))).card : ℝ) /
          (G : ℝ) ^ Fintype.card (Fin T × Fin (dimP β))) + Cres K θ := by
    rw [hcnt, ← hfilt]
    convert hvis using 4
    ext n
    simp only [Finset.mem_filter]
  have hloss : cnt / 2 ≤ (1 - (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2)) * cnt := by
    nlinarith
  linarith

theorem dZ_eq_abs {x : ℝ} (hx : |x| < 1 / 2) : dZ x = |x| := by
  unfold dZ
  have : round x = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    rw [abs_lt] at hx
    constructor <;> push_cast <;> linarith
  rw [this, Int.cast_zero, sub_zero]

/-- Paper, Appendix C, Lemma `c:separated-trials` (quantitative nonresonance): for characters
of degree at most `K`, the frequency of the joint flow is at least `c₀β^{−H}` modulo `1` when all
levels are at most `H`. -/
theorem trials_freq (hβ : 1 < β) {a : ℝ} (ha : 0 < a) (K T : ℕ) :
    ∃ (g0 H0 : ℕ) (c0 : ℝ), 0 < c0 ∧ ∀ lev : Fin T → ℕ,
      (∀ i j, i < j → lev i + g0 ≤ lev j) → (∀ i, H0 ≤ lev i) → ∀ Hmax : ℕ,
      (∀ i, lev i ≤ Hmax) → ∀ k : Fin T × Fin (dimP β) → ℤ, (∀ x, |k x| ≤ K) → k ≠ 0 →
        c0 / β ^ Hmax ≤ dZ (dotR k (thetaT β a lev)) := by
  classical
  have hβ0 : 0 < β := by linarith
  obtain ⟨μ, Mx, hμ, hMx, hb⟩ := exists_xiF_bounds (β := β) K
  obtain ⟨g0, hg0⟩ := pow_unbounded_of_one_lt (T * Mx / (μ / 2)) hβ
  obtain ⟨H0, hH0⟩ := pow_unbounded_of_one_lt (2 * a * T * Mx) hβ
  refine ⟨g0, H0, a * μ / 2, by positivity, fun lev hgap hH Hmax hHmax k hk hk0 => ?_⟩
  set row : Fin T → Fin (dimP β) → ℤ := fun i j => k (i, j) with hrow
  have hrowb : ∀ i j, |row i j| ≤ K := fun i j => hk (i, j)
  set s : Fin T → ℝ := fun i => xiF β (row i) / β ^ lev i with hs
  have hsle : ∀ i, |s i| ≤ Mx / β ^ lev i := by
    intro i
    rw [hs, abs_div, abs_of_pos (pow_pos hβ0 _)]
    exact div_le_div_of_nonneg_right (hb _ (hrowb i)).1 (pow_pos hβ0 _).le
  have hsH : ∀ i, |s i| ≤ Mx / β ^ H0 := by
    intro i
    refine (hsle i).trans (div_le_div_of_nonneg_left hMx (pow_pos hβ0 _)
      (pow_le_pow_right₀ hβ.le (hH i)))
  have hdot : dotR k (thetaT β a lev) = -a * ∑ i, s i := by
    rw [dotR_thetaT]
  have hsum_small : |∑ i, s i| < 1 / (2 * a) := by
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hsH i) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      lt_div_iff₀ (by positivity)]
    have hp := pow_pos hβ0 H0
    rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_one hp]
    linarith
  have hsmall : |dotR k (thetaT β a lev)| < 1 / 2 := by
    rw [hdot, abs_mul, abs_neg, abs_of_pos ha]
    have := mul_lt_mul_of_pos_left hsum_small ha
    rw [show a * (1 / (2 * a)) = 1 / 2 by field_simp] at this
    exact this
  rw [dZ_eq_abs hsmall, hdot, abs_mul, abs_neg, abs_of_pos ha]
  -- the lowest nonzero row dominates
  have hne : ((univ : Finset (Fin T)).filter fun i => row i ≠ 0).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    apply hk0
    funext x
    have := hcon (Finset.mem_univ x.1)
    push_neg at this
    exact congrFun this x.2
  set i0 := ((univ : Finset (Fin T)).filter fun i => row i ≠ 0).min' hne with hi0
  have hi0mem := Finset.min'_mem _ hne
  rw [← hi0, Finset.mem_filter] at hi0mem
  have hlow : ∀ i, i < i0 → row i = 0 := by
    intro i hi
    by_contra hne'
    have hmem : i ∈ (univ : Finset (Fin T)).filter fun i => row i ≠ 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hne'⟩
    have := Finset.min'_le _ i hmem
    rw [← hi0] at this
    exact absurd hi (not_lt.2 this)
  have hs0 : μ / β ^ lev i0 ≤ |s i0| := by
    rw [hs, abs_div, abs_of_pos (pow_pos hβ0 _)]
    exact div_le_div_of_nonneg_right ((hb _ (hrowb i0)).2 hi0mem.2) (pow_pos hβ0 _).le
  have hothers : ∀ i ∈ (univ : Finset (Fin T)).erase i0, |s i| ≤ Mx / β ^ (lev i0 + g0) := by
    intro i hi
    have hii0 := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hii0 with hlt | hgt
    · have : s i = 0 := by
        rw [hs]; simp only [hlow i hlt]
        simp [xiF]
      rw [this, abs_zero]; positivity
    · refine (hsle i).trans (div_le_div_of_nonneg_left hMx (pow_pos hβ0 _)
        (pow_le_pow_right₀ hβ.le (hgap i0 i hgt)))
  have hsplit := Finset.add_sum_erase (univ : Finset (Fin T)) s (Finset.mem_univ i0)
  have hrest : |∑ i ∈ (univ : Finset (Fin T)).erase i0, s i| ≤ T * (Mx / β ^ (lev i0 + g0)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hothers).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Finset.card_erase_le (s := (univ : Finset (Fin T))) (a := i0)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hTb : T * (Mx / β ^ (lev i0 + g0)) ≤ μ / 2 / β ^ lev i0 := by
    rw [pow_add, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (pow_pos hβ0 _)]
    have hp := pow_pos hβ0 (lev i0)
    have : T * Mx < μ / 2 * β ^ g0 := by
      rw [div_lt_iff₀ (by positivity)] at hg0; linarith
    have hg : 0 < β ^ g0 := pow_pos hβ0 g0
    calc (T : ℝ) * Mx * β ^ lev i0 ≤ μ / 2 * β ^ g0 * β ^ lev i0 :=
          mul_le_mul_of_nonneg_right this.le hp.le
      _ = μ / 2 * (β ^ lev i0 * β ^ g0) := by ring
  have hlow2 : μ / 2 / β ^ lev i0 ≤ |∑ i, s i| := by
    rw [← hsplit]
    set Rr := ∑ i ∈ (univ : Finset (Fin T)).erase i0, s i
    have h1 : |s i0| ≤ |s i0 + Rr| + |Rr| := by
      calc |s i0| = |(s i0 + Rr) + (-Rr)| := by ring_nf
        _ ≤ |s i0 + Rr| + |-Rr| := abs_add_le _ _
        _ = |s i0 + Rr| + |Rr| := by rw [abs_neg]
    have h2 : μ / β ^ lev i0 = μ / 2 / β ^ lev i0 + μ / 2 / β ^ lev i0 := by ring
    linarith
  have hlev : μ / 2 / β ^ Hmax ≤ μ / 2 / β ^ lev i0 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hβ0 _)
      (pow_le_pow_right₀ hβ.le (hHmax i0))
  have := mul_le_mul_of_nonneg_left (hlev.trans hlow2) ha.le
  calc a * μ / 2 / β ^ Hmax = a * (μ / 2 / β ^ Hmax) := by ring
    _ ≤ a * |∑ i, s i| := this

open Classical in
theorem Cres_le {X : Type} [Fintype X] [DecidableEq X] (K : ℕ) (θ : X → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ ι : X → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 → c ≤ dZ (dotR (freqF ι) θ)) :
    Cres K θ ≤ (Fintype.card (X → Fin (K + 1) × Fin (K + 1)) : ℝ) * (1 / (2 * c)) := by
  unfold Cres
  calc (∑ ι : X → Fin (K + 1) × Fin (K + 1), if ePhase (dotR (freqF ι) θ) = 1 then (0 : ℝ)
        else 2 / ‖ePhase (dotR (freqF ι) θ) - 1‖)
      ≤ ∑ _ι : X → Fin (K + 1) × Fin (K + 1), 1 / (2 * c) := by
        refine Finset.sum_le_sum fun ι _ => ?_
        split_ifs with he
        · positivity
        · by_cases hf : freqF ι = 0
          · exfalso
            rw [hf, dotR_zero_left, ePhase_zero] at he
            exact he rfl
          · have h1 := h ι hf
            have h2 := norm_ePhase_sub_one_ge (dotR (freqF ι) θ)
            have h3 : 0 < ‖ePhase (dotR (freqF ι) θ) - 1‖ := by linarith
            rw [div_le_div_iff₀ h3 (by positivity)]
            linarith
    _ = (Fintype.card (X → Fin (K + 1) × Fin (K + 1)) : ℝ) * (1 / (2 * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Classical in
/-- Paper, Appendix C, Lemma `c:separated-trials` (failure of all trials, finite form for
moving levels): as `trials_fail`, with the explicit residual `C β^H` for levels at most `H`
instead of a limit in `N`. For the fixed box
`dZ(p_h(x) − p) < ε` in every coordinate, the proportion of `n < N` for which the input
`x = an + b` fails the box at every one of `T` levels `h_1 < ⋯ < h_T` above `H₀` with gaps
`≥ g₀` is at most `η` for all large `N`, uniformly in `b`. -/
theorem trials_count_le (hβ : 1 < β) {a : ℝ} (ha : 0 < a) (p : Fin (dimP β) → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ (T g0 H0 : ℕ) (C : ℝ), ∀ lev : Fin T → ℕ, (∀ i j, i < j → lev i + g0 ≤ lev j) →
      (∀ i, H0 ≤ lev i) → ∀ Hmax : ℕ, (∀ i, lev i ≤ Hmax) → ∀ (N : ℕ) (b : ℝ),
        (((range N).filter fun n : ℕ =>
          ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j - p j)).card : ℝ) ≤
          η * N + C * β ^ Hmax := by
  have hβ0 : 0 < β := by linarith
  set q : ℝ := (ε / 2) ^ dimP β with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity)
    (show 1 - q < 1 by linarith)
  set ρ : ℝ := ε / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((T : ℝ) * dimP β) / (4 * ρ ^ 2))
  obtain ⟨g0, H0, c0, hc0, hfr⟩ := trials_freq (β := β) hβ ha K T
  refine ⟨T, g0, H0, 2 * ((Fintype.card (Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) : ℝ) *
    (1 / (2 * c0))), fun lev hgap hH Hmax hHmax N b => ?_⟩
  set θ := thetaT β a lev with hθ
  set G : ℕ := max (K + 1) (⌈4 / ε⌉₊ + 1) with hG
  have hKG : K < G := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)
  have hG0 : 0 < G := by omega
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG0
  have hGε : 4 / ε ≤ G := by
    have h1 : (⌈4 / ε⌉₊ : ℝ) ≤ G := by exact_mod_cast (le_max_right _ _).trans' (Nat.le_succ _)
    exact (Nat.le_ceil _).trans h1
  have hbound : ∀ (ι : Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) x,
      |freqF ι x| ≤ (K : ℤ) := by
    intro ι x
    unfold freqF
    have h1 := (ι x).1.isLt
    have h2 := (ι x).2.isLt
    rw [abs_le]
    constructor <;> omega
  have hres : ∀ ι : Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 →
      ePhase (dotR (freqF ι) θ) ≠ 1 := by
    intro ι hι h1
    have hpos := hfr lev hgap hH Hmax hHmax _ (hbound ι) hι
    rw [ePhase_eq_one_iff] at h1
    obtain ⟨z, hz⟩ := h1
    rw [hz, dZ_intCast] at hpos
    have : 0 < c0 / β ^ Hmax := by positivity
    linarith
  have hCres : Cres K θ ≤ (Fintype.card (Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) : ℝ) *
      (1 / (2 * (c0 / β ^ Hmax))) := by
    exact Cres_le K θ (by positivity) fun ι hι => hfr lev hgap hH Hmax hHmax _ (hbound ι) hι
  set E : Set (Fin T × Fin (dimP β) → ℝ) := {y | ∀ i, ∃ j, ε ≤ dZ (y (i, j) - p j)} with hE
  set γ : Fin T × Fin (dimP β) → ℝ := fun x => -(b / β ^ lev x.1) * eta β x.2 with hγ
  have hvis := visits_le hKG hρ0 θ hres E γ N
  have hfilt : (range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ E) =
      (range N).filter (fun n : ℕ =>
        ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j - p j)) := by
    refine Finset.filter_congr fun n _ => ?_
    have e : ∀ i j, (n : ℝ) * (-(a / β ^ lev i) * eta β j) + -(b / β ^ lev i) * eta β j =
        -((a * n + b) / β ^ lev i) * eta β j := by
      intro i j; ring
    simp only [hE, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθ, hγ, thetaT, e]
  -- the grid majorant
  have hq1 : 0 ≤ 2 * (ε - ρ) - 2 / G := by
    have : 2 / (G : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hGr]
      have := mul_le_mul_of_nonneg_left hGε hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at this
      linarith
    rw [hρ]; linarith
  have hgrid := grid_fail_le hG0 p (show 0 < ε - ρ by rw [hρ]; linarith)
    (show 2 * (ε - ρ) ≤ 1 by rw [hρ]; linarith) hq1 E (fun e he => he)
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
  have hq1' : 0 ≤ 1 - (2 * (ε - ρ) - 2 / G) ^ dimP β := by
    have : 2 * (ε - ρ) - 2 / G ≤ 1 := by
      have : 0 ≤ 2 / (G : ℝ) := by positivity
      rw [hρ]; linarith
    have := pow_le_one₀ hq1 this (n := dimP β)
    linarith
  have hfrac : (((univ : Finset (Fin T × Fin (dimP β) → Fin G)).filter
        fun c => ∃ e ∈ E, Near ρ e (gridPt G c)).card : ℝ) /
      (G : ℝ) ^ Fintype.card (Fin T × Fin (dimP β)) ≤ η / 4 :=
    hgrid.trans ((pow_le_pow_left₀ hq1' hqq T).trans hT.le)
  -- the smoothing loss
  have hτ : (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2) ≤ 1 / 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hK
    push_cast
    nlinarith
  set cnt : ℝ := (((range N).filter fun n : ℕ =>
          ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j - p j)).card : ℝ) with hcnt
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  have hCres' : Cres K θ ≤ (Fintype.card (Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) : ℝ) *
      (1 / (2 * c0)) * β ^ Hmax := by
    have e : (Fintype.card (Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) : ℝ) *
        (1 / (2 * (c0 / β ^ Hmax))) = (Fintype.card (Fin T × Fin (dimP β) →
          Fin (K + 1) × Fin (K + 1)) : ℝ) * (1 / (2 * c0)) * β ^ Hmax := by
      field_simp
    exact hCres.trans_eq e
  have hNfrac := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg N)
  have hvis' : (1 - (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2)) * cnt ≤
      N * ((((univ : Finset (Fin T × Fin (dimP β) → Fin G)).filter
        (fun c => ∃ e ∈ E, Near ρ e (gridPt G c))).card : ℝ) /
          (G : ℝ) ^ Fintype.card (Fin T × Fin (dimP β))) + Cres K θ := by
    rw [hcnt, ← hfilt]
    convert hvis using 4
    ext n
    simp only [Finset.mem_filter]
  have hloss : cnt / 2 ≤ (1 - (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2)) * cnt := by
    nlinarith
  have hηN : 0 ≤ η * N := by positivity
  have e1 : (N : ℝ) * (η / 4) = η * N / 4 := by ring
  linarith


end

end GelfondSarnak.Pisot
