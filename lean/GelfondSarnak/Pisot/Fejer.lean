import GelfondSarnak.Pisot.Weyl

/-!
# Fejér kernels on a fixed grid

The smoothing used in Appendix E (proof of `d:pisot-pair`: "convolve with product Fejér kernels of
a fixed sufficiently large degree") and in Lemma `d:low-boundary` ("Cover by a fixed fine grid;
take the discrepancy limit first, then its mesh to zero"), in a discrete form that needs no
integration: for `K < G` the translates `G^{−m} F_K(y − c/G)` over the grid points `c/G` form a
partition of unity by nonnegative trigonometric polynomials of degree `K`
(`fejerD_grid_sum`), whose mass away from `y` is at most `m/(4(K+1)ρ²)` (`fejerD_far_sum`).

* `fejerApprox`: the grid average `G^{−m} ∑_c Φ(c/G) F_K(y − c/G)` of a function bounded by `B` is
  bounded by `B`, is within `2Bm/(4(K+1)ρ²)` of `Φ(y)` where `Φ` is constant near `y`, and along
  a linear flow is a trigonometric polynomial in `n` with the fixed frequencies
  `(j − l)·θ`, `0 ≤ j, l ≤ K` (`fejerApprox_flow`).
* `visits_le`: if no nonzero frequency of degree at most `K` is resonant for the flow
  `n ↦ nθ + γ`, the number of visits to any set `E` before `N` is at most
  `(1 − m/(4(K+1)ρ²))⁻¹ (N · (proportion of grid points near E) + C)` with `C` independent of `E`,
  `γ`, `N` and `G`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

/-! ### Distance to the integers -/

/-- The distance to the nearest integer. -/
def dZ (x : ℝ) : ℝ := |x - round x|

theorem dZ_nonneg (x : ℝ) : 0 ≤ dZ x := abs_nonneg _

theorem dZ_le_half (x : ℝ) : dZ x ≤ 1 / 2 := abs_sub_round x

theorem dZ_le (x : ℝ) (m : ℤ) : dZ x ≤ |x - m| := round_le x m

theorem dZ_intCast (m : ℤ) : dZ m = 0 := le_antisymm (by simpa using dZ_le (m : ℝ) m) (dZ_nonneg _)

theorem dZ_add_int (x : ℝ) (m : ℤ) : dZ (x + m) = dZ x := by
  unfold dZ; rw [round_add_intCast]; push_cast; ring_nf

theorem dZ_neg (x : ℝ) : dZ (-x) = dZ x := by
  apply le_antisymm
  · calc dZ (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := dZ_le _ _
      _ = dZ x := by unfold dZ; push_cast; rw [← abs_neg]; ring_nf
  · calc dZ x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := dZ_le _ _
      _ = dZ (-x) := by unfold dZ; push_cast; rw [← abs_neg]; ring_nf

theorem dZ_add_le (x y : ℝ) : dZ (x + y) ≤ dZ x + dZ y := by
  calc dZ (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := dZ_le _ _
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ dZ x + dZ y := abs_add_le _ _

theorem dZ_sub_comm (x y : ℝ) : dZ (x - y) = dZ (y - x) := by
  rw [← dZ_neg, neg_sub]

theorem norm_ePhase_sub_one_ge (u : ℝ) : 4 * dZ u ≤ ‖ePhase u - 1‖ := by
  set v := u - round u with hv
  have hev : ePhase u = ePhase v := by
    rw [hv, sub_eq_add_neg, ← Int.cast_neg, ePhase_add_int]
  have hv2 : |v| ≤ 1 / 2 := abs_sub_round u
  rw [hev, ePhase_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hsin : 2 * |v| ≤ |Real.sin (2 * Real.pi * v / 2)| := by
    rw [show 2 * Real.pi * v / 2 = Real.pi * v by ring]
    rcases le_total 0 v with h0 | h0
    · have h1 : Real.pi * v ≤ Real.pi / 2 := by
        have := abs_le.1 hv2; nlinarith [Real.pi_pos]
      have := Real.mul_le_sin (by positivity) h1
      rw [abs_of_nonneg h0]
      calc 2 * v = 2 / Real.pi * (Real.pi * v) := by field_simp
        _ ≤ Real.sin (Real.pi * v) := this
        _ ≤ |Real.sin (Real.pi * v)| := le_abs_self _
    · have h1 : Real.pi * -v ≤ Real.pi / 2 := by
        have := abs_le.1 hv2; nlinarith [Real.pi_pos]
      have := Real.mul_le_sin (by nlinarith [Real.pi_pos]) h1
      rw [abs_of_nonpos h0]
      calc 2 * -v = 2 / Real.pi * (Real.pi * -v) := by field_simp
        _ ≤ Real.sin (Real.pi * -v) := this
        _ = -Real.sin (Real.pi * v) := by rw [mul_neg, Real.sin_neg]
        _ ≤ |Real.sin (Real.pi * v)| := neg_le_abs _
  unfold dZ
  rw [← hv, abs_mul, abs_two]
  linarith

/-! ### The one-dimensional Fejér kernel -/

/-- The Fejér kernel `F_K(x) = |∑_{j ≤ K} e(jx)|²/(K + 1)`. -/
def fejer (K : ℕ) (x : ℝ) : ℝ := ‖∑ j ∈ range (K + 1), ePhase (j * x)‖ ^ 2 / (K + 1)

theorem fejer_nonneg (K : ℕ) (x : ℝ) : 0 ≤ fejer K x := by unfold fejer; positivity

theorem fejer_expand (K : ℕ) (x : ℝ) :
    (fejer K x : ℂ) = ((K : ℂ) + 1)⁻¹ *
      ∑ p : Fin (K + 1) × Fin (K + 1), ePhase ((((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) : ℤ) * x) := by
  unfold fejer
  push_cast
  rw [div_eq_inv_mul, ← Complex.mul_conj', map_sum]
  congr 1
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l => ePhase (j * x) * (starRingEnd ℂ) (ePhase (l * x)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ePhase_conj, ← ePhase_add]
  congr 1
  push_cast
  ring

theorem sum_ePhase_grid (G : ℕ) (hG : 0 < G) (k : ℤ) (hk : |k| < G) :
    ∑ c ∈ range G, ePhase (k * c / G) = if k = 0 then (G : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp [ePhase_zero]
  · have hG' : (G : ℝ) ≠ 0 := by positivity
    have e1 : ∀ c : ℕ, ePhase (k * c / G) = ePhase (k / G) ^ c := by
      intro c; rw [← ePhase_nat_mul]; congr 1; ring
    simp_rw [e1]
    have hne : ePhase (k / G) ≠ 1 := by
      intro h
      obtain ⟨j, hj⟩ := (ePhase_eq_one_iff _).1 h
      have hkj : (k : ℝ) = j * G := by field_simp at hj; linarith
      have hkj' : k = j * G := by exact_mod_cast hkj
      have hj0 : j ≠ 0 := by rintro rfl; simp at hkj'; exact h0 hkj'
      have : (G : ℤ) ≤ |k| := by
        rw [hkj', abs_mul]
        have : 1 ≤ |j| := Int.one_le_abs hj0
        have hG0 : (0 : ℤ) ≤ G := by positivity
        rw [abs_of_nonneg hG0]; nlinarith
      omega
    rw [geom_sum_eq hne, ← ePhase_nat_mul]
    have : (G : ℝ) * (k / G) = (k : ℝ) := by field_simp
    rw [this, ePhase_intCast, sub_self, zero_div]

/-- The grid translates of `F_K` sum to `G` when `K < G`. -/
theorem fejer_grid_sum {K G : ℕ} (hKG : K < G) (x : ℝ) :
    ∑ c : Fin G, fejer K (x - (c : ℝ) / G) = G := by
  have hG : 0 < G := by omega
  have hc : (∑ c : Fin G, (fejer K (x - (c : ℝ) / G) : ℂ)) = (G : ℂ) := by
    simp_rw [fejer_expand]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ p : Fin (K + 1) × Fin (K + 1),
        ∑ c : Fin G, ePhase ((((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) : ℤ) * (x - (c : ℝ) / G)) =
          if p.1 = p.2 then (G : ℂ) else 0 := by
      intro p
      have e : ∀ c : Fin G, ePhase ((((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) : ℤ) * (x - (c : ℝ) / G)) =
          ePhase ((((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) : ℤ) * x) *
            ePhase ((((p.2 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ) : ℤ) * (c : ℕ) / G) := by
        intro c; rw [← ePhase_add]; congr 1; push_cast; ring
      simp_rw [e]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
        (fun c => ePhase ((((p.2 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ) : ℤ) * (c : ℕ) / G)),
        sum_ePhase_grid G hG]
      · by_cases hp : p.1 = p.2
        · rw [if_pos (by rw [hp]; ring), if_pos hp, hp, sub_self, Int.cast_zero, zero_mul,
            ePhase_zero, one_mul]
        · have : ((p.2 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ) ≠ 0 := by
            intro h; apply hp; ext; omega
          rw [if_neg this, if_neg hp, mul_zero]
      · have h1 := p.1.2; have h2 := p.2.2
        rw [abs_lt]; constructor <;> omega
    simp_rw [this]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  exact_mod_cast hc

theorem norm_sum_ePhase_mul_le (K : ℕ) {u : ℝ} (hu : 0 < dZ u) :
    ‖∑ j ∈ range (K + 1), ePhase (j * u)‖ ≤ 1 / (2 * dZ u) := by
  have hne : ePhase u ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := (ePhase_eq_one_iff u).1 h
    rw [hm, dZ_intCast] at hu; exact lt_irrefl _ hu
  have h1 := norm_sum_ePhase_le hne (K + 1)
  have h2 := norm_ePhase_sub_one_ge u
  have h3 : 2 / ‖ePhase u - 1‖ ≤ 2 / (4 * dZ u) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  calc _ ≤ 2 / ‖ePhase u - 1‖ := h1
    _ ≤ 2 / (4 * dZ u) := h3
    _ = 1 / (2 * dZ u) := by field_simp; ring

theorem fejer_le_far (K : ℕ) {u : ℝ} (hu : 0 < dZ u) :
    fejer K u ≤ 1 / (4 * (K + 1) * dZ u ^ 2) := by
  unfold fejer
  have h := norm_sum_ePhase_mul_le K hu
  have h0 := norm_nonneg (∑ j ∈ range (K + 1), ePhase (j * u))
  have : ‖∑ j ∈ range (K + 1), ePhase (j * u)‖ ^ 2 ≤ (1 / (2 * dZ u)) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (1 / (2 * dZ u)) ^ 2 := this
    _ = 1 / (4 * (K + 1) * dZ u ^ 2) * (K + 1) := by field_simp; ring

theorem fejer_far_sum {K G : ℕ} (hG : 0 < G) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ∑ c : Fin G, (if ρ ≤ dZ (x - (c : ℝ) / G) then fejer K (x - (c : ℝ) / G) else 0) ≤
      G / (4 * (K + 1) * ρ ^ 2) := by
  have h : ∀ c : Fin G, (if ρ ≤ dZ (x - (c : ℝ) / G) then fejer K (x - (c : ℝ) / G) else 0) ≤
      1 / (4 * (K + 1) * ρ ^ 2) := by
    intro c
    split_ifs with hc
    · refine (fejer_le_far K (lt_of_lt_of_le hρ hc)).trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      have : ρ ^ 2 ≤ dZ (x - (c : ℝ) / G) ^ 2 := pow_le_pow_left₀ hρ.le hc 2
      have : (0 : ℝ) < 4 * (K + 1) := by positivity
      nlinarith
    · positivity
  calc _ ≤ ∑ _c : Fin G, 1 / (4 * (K + 1) * ρ ^ 2) := Finset.sum_le_sum fun c _ => h c
    _ = G / (4 * (K + 1) * ρ ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Product kernels on `ℝ^X` (finite index type `X`, `m = |X|`) -/

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The product Fejér kernel. -/
def fejerD (K : ℕ) (y : X → ℝ) : ℝ := ∏ i, fejer K (y i)

/-- The grid point `c/G`. -/
def gridPt (G : ℕ) (c : X → Fin G) : X → ℝ := fun i => ((c i : ℕ) : ℝ) / G

/-- `y` and `z` are within `ρ` modulo `ℤ^m` in every coordinate. -/
def Near (ρ : ℝ) (y z : X → ℝ) : Prop := ∀ i, dZ (y i - z i) < ρ

theorem fejerD_nonneg (K : ℕ) (y : X → ℝ) : 0 ≤ fejerD K y :=
  Finset.prod_nonneg fun i _ => fejer_nonneg K _

theorem fejerD_grid_sum {K G : ℕ} (hKG : K < G) (y : X → ℝ) :
    ∑ c : X → Fin G, fejerD K (y - gridPt G c) = (G : ℝ) ^ Fintype.card X := by
  classical
  unfold fejerD gridPt
  simp only [Pi.sub_apply]
  rw [← Fintype.prod_sum (fun i (j : Fin G) => fejer K (y i - ((j : ℕ) : ℝ) / G))]
  simp_rw [fejer_grid_sum hKG]
  rw [Finset.prod_const, Finset.card_univ]

open Classical in
theorem fejerD_far_sum {K G : ℕ} (hKG : K < G) {ρ : ℝ} (hρ : 0 < ρ) (y : X → ℝ) :
    ∑ c : X → Fin G, (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) ≤
      (Fintype.card X : ℝ) * (G : ℝ) ^ Fintype.card X / (4 * (K + 1) * ρ ^ 2) := by
  classical
  have hG : 0 < G := by omega
  set f : X → Fin G → ℝ := fun i j => fejer K (y i - ((j : ℕ) : ℝ) / G) with hf
  -- union bound over the coordinates
  have h1 : ∀ c : X → Fin G, (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) ≤
      ∑ i, ∏ k, (if k = i then (if ρ ≤ dZ (y i - ((c i : ℕ) : ℝ) / G) then f i (c i) else 0)
        else f k (c k)) := by
    intro c
    split_ifs with hn
    · exact Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun k _ => by
        split_ifs <;> first | exact le_rfl | exact fejer_nonneg _ _
    · unfold Near at hn
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      have hprod : fejerD K (y - gridPt G c) = ∏ k, (if k = i then
          (if ρ ≤ dZ (y i - ((c i : ℕ) : ℝ) / G) then f i (c i) else 0) else f k (c k)) := by
        unfold fejerD
        refine Finset.prod_congr rfl fun k _ => ?_
        split_ifs with hk hk'
        · subst hk; rfl
        · exact absurd (by simpa [gridPt] using hi) hk'
        · rfl
      rw [hprod]
      exact Finset.single_le_sum (f := fun i' => ∏ k, (if k = i' then
          (if ρ ≤ dZ (y i' - ((c i' : ℕ) : ℝ) / G) then f i' (c i') else 0) else f k (c k)))
        (fun i' _ => Finset.prod_nonneg fun k _ => by
          split_ifs <;> first | exact le_rfl | exact fejer_nonneg _ _) (Finset.mem_univ i)
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ i : X, ∑ c : X → Fin G, ∏ k, (if k = i then
      (if ρ ≤ dZ (y i - ((c i : ℕ) : ℝ) / G) then f i (c i) else 0) else f k (c k)) ≤
        (G : ℝ) ^ Fintype.card X / (4 * (K + 1) * ρ ^ 2) := by
    intro i
    have e : ∀ c : X → Fin G, ∏ k, (if k = i then
        (if ρ ≤ dZ (y i - ((c i : ℕ) : ℝ) / G) then f i (c i) else 0) else f k (c k)) =
        ∏ k, (fun k (j : Fin G) => if k = i then
          (if ρ ≤ dZ (y k - ((j : ℕ) : ℝ) / G) then f k j else 0) else f k j) k (c k) := by
      intro c
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    simp_rw [e]
    rw [← Fintype.prod_sum (fun k (j : Fin G) => if k = i then
          (if ρ ≤ dZ (y k - ((j : ℕ) : ℝ) / G) then f k j else 0) else f k j)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [if_true]
    have hrest : ∏ k ∈ Finset.univ.erase i, ∑ j : Fin G, (if k = i then
        (if ρ ≤ dZ (y k - ((j : ℕ) : ℝ) / G) then f k j else 0) else f k j) = (G : ℝ) ^ (Fintype.card X - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => (G : ℝ)) fun k hk => by
        have hk' := Finset.ne_of_mem_erase hk
        simp only [hk', ↓reduceIte]
        exact fejer_grid_sum hKG (y k)]
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [hrest]
    have hfar := fejer_far_sum (K := K) hG hρ (y i)
    have hm : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨i⟩
    have hGm : (G : ℝ) ^ Fintype.card X = G * (G : ℝ) ^ (Fintype.card X - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hGm]
    calc (∑ j : Fin G, (if ρ ≤ dZ (y i - ((j : ℕ) : ℝ) / G) then f i j else 0)) *
          (G : ℝ) ^ (Fintype.card X - 1) ≤ G / (4 * (K + 1) * ρ ^ 2) * (G : ℝ) ^ (Fintype.card X - 1) :=
          mul_le_mul_of_nonneg_right hfar (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ _i : X, (G : ℝ) ^ Fintype.card X / (4 * (K + 1) * ρ ^ 2) := Finset.sum_le_sum fun i _ => h2 i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Expansion into characters -/

/-- The frequency of an index `ι = ((j_i, l_i))_i` of the product kernel: `(j_i − l_i)_i`. -/
def freqF {K : ℕ} (ι : X → Fin (K + 1) × Fin (K + 1)) : X → ℤ :=
  fun i => (((ι i).1 : ℕ) : ℤ) - (((ι i).2 : ℕ) : ℤ)

/-- The pairing `k·y`. -/
def dotR (k : X → ℤ) (y : X → ℝ) : ℝ := ∑ i, (k i : ℝ) * y i

theorem dotR_add (k : X → ℤ) (y z : X → ℝ) : dotR k (y + z) = dotR k y + dotR k z := by
  unfold dotR; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotR_sub (k : X → ℤ) (y z : X → ℝ) : dotR k (y - z) = dotR k y - dotR k z := by
  unfold dotR; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dotR_smul (k : X → ℤ) (a : ℝ) (y : X → ℝ) : dotR k (a • y) = a * dotR k y := by
  unfold dotR; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dotR_zero_left (y : X → ℝ) : dotR 0 y = 0 := by simp [dotR]

theorem fejerD_expand (K : ℕ) (y : X → ℝ) :
    (fejerD K y : ℂ) = ((K : ℂ) + 1)⁻¹ ^ Fintype.card X *
      ∑ ι : X → Fin (K + 1) × Fin (K + 1), ePhase (dotR (freqF ι) y) := by
  classical
  unfold fejerD
  push_cast
  simp_rw [fejer_expand]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum]
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [dotR, ePhase_sum]
  rfl

theorem card_freqF_zero (K : ℕ) :
    ∑ ι : X → Fin (K + 1) × Fin (K + 1), (if freqF ι = 0 then (1 : ℂ) else 0) =
      ((K : ℂ) + 1) ^ Fintype.card X := by
  classical
  have e : ∀ ι : X → Fin (K + 1) × Fin (K + 1), (if freqF ι = 0 then (1 : ℂ) else 0) =
      ∏ i, (fun i (p : Fin (K + 1) × Fin (K + 1)) => if p.1 = p.2 then (1 : ℂ) else 0) i (ι i) := by
    intro ι
    by_cases h : freqF ι = 0
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have := congrFun h i
      simp only [freqF, Pi.zero_apply] at this
      have h' : (((ι i).1 : ℕ) : ℤ) = (((ι i).2 : ℕ) : ℤ) := by linarith
      have h'' : (ι i).1 = (ι i).2 := Fin.ext (by exact_mod_cast h')
      show (if (ι i).1 = (ι i).2 then (1 : ℂ) else 0) = 1
      rw [ite_eq_left_iff]; intro hc; exact absurd h'' hc
    · rw [if_neg h]
      symm
      have : ∃ i, (ι i).1 ≠ (ι i).2 := by
        by_contra hc
        push Not at hc
        apply h
        funext i
        simp [freqF, hc i]
      obtain ⟨i, hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (_ : X) (p : Fin (K + 1) × Fin (K + 1)) =>
    if p.1 = p.2 then (1 : ℂ) else 0)]
  rw [Finset.prod_congr rfl (g := fun _ => ((K : ℂ) + 1)) fun i _ => by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring]
  rw [Finset.prod_const, Finset.card_univ]

/-! ### The grid approximation -/

/-- The grid average `G^{−m} ∑_c Φ(c/G) F_K(y − c/G)`. -/
def fejerApprox (K G : ℕ) (Φ : (X → ℝ) → ℂ) (y : X → ℝ) : ℂ :=
  ((G : ℂ) ^ Fintype.card X)⁻¹ * ∑ c : X → Fin G, Φ (gridPt G c) * (fejerD K (y - gridPt G c) : ℂ)

theorem norm_fejerApprox_le {K G : ℕ} (hKG : K < G) {Φ : (X → ℝ) → ℂ} {B : ℝ}
    (hB : ∀ z, ‖Φ z‖ ≤ B) (y : X → ℝ) : ‖fejerApprox K G Φ y‖ ≤ B := by
  have hG : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  unfold fejerApprox
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have h : ‖∑ c : X → Fin G, Φ (gridPt G c) * (fejerD K (y - gridPt G c) : ℂ)‖ ≤
      B * (G : ℝ) ^ Fintype.card X := by
    refine (norm_sum_le _ _).trans ?_
    rw [← fejerD_grid_sum hKG y, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerD_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (hB _) (fejerD_nonneg _ _)
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

open Classical in
theorem norm_fejerApprox_sub_le {K G : ℕ} (hKG : K < G) {ρ : ℝ} (hρ : 0 < ρ)
    {Φ : (X → ℝ) → ℂ} {B : ℝ} (hB : ∀ z, ‖Φ z‖ ≤ B) (y : X → ℝ)
    (hloc : ∀ c : X → Fin G, Near ρ y (gridPt G c) → Φ (gridPt G c) = Φ y) :
    ‖fejerApprox K G Φ y - Φ y‖ ≤ 2 * B * ((Fintype.card X : ℝ) / (4 * (K + 1) * ρ ^ 2)) := by
  classical
  have hG : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  have hsum := fejerD_grid_sum hKG y
  have hΦ : Φ y = ((G : ℂ) ^ Fintype.card X)⁻¹ *
      ∑ c : X → Fin G, Φ y * (fejerD K (y - gridPt G c) : ℂ) := by
    rw [← Finset.mul_sum]
    have : (∑ c : X → Fin G, (fejerD K (y - gridPt G c) : ℂ)) = (G : ℂ) ^ Fintype.card X := by
      exact_mod_cast hsum
    have hGc : (G : ℂ) ≠ 0 := by exact_mod_cast (show G ≠ 0 by omega)
    rw [this, mul_comm (Φ y), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hGc), one_mul]
  unfold fejerApprox
  rw [hΦ, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast]
  have h : ‖∑ c : X → Fin G, (Φ (gridPt G c) * (fejerD K (y - gridPt G c) : ℂ) -
      Φ y * (fejerD K (y - gridPt G c) : ℂ))‖ ≤
      2 * B * ∑ c : X → Fin G,
        (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs with hn
    · rw [hloc c hn, sub_self, norm_zero, mul_zero]
    · rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerD_nonneg _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (fejerD_nonneg _ _)
      calc ‖Φ (gridPt G c) - Φ y‖ ≤ ‖Φ (gridPt G c)‖ + ‖Φ y‖ := norm_sub_le _ _
        _ ≤ 2 * B := by linarith [hB (gridPt G c), hB y]
  have hfar := fejerD_far_sum hKG hρ y
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y)
  rw [inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ 2 * B * ∑ c : X → Fin G,
        (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) := h
    _ ≤ 2 * B * ((Fintype.card X : ℝ) * (G : ℝ) ^ Fintype.card X / (4 * (K + 1) * ρ ^ 2)) :=
        mul_le_mul_of_nonneg_left hfar (by positivity)
    _ = _ := by ring

/-- Along a linear flow the grid average is a trigonometric polynomial in `n` with the
frequencies `(j − l)·θ` and coefficients bounded by `B`. -/
theorem fejerApprox_flow {K G : ℕ} (hKG : K < G) {Φ : (X → ℝ) → ℂ} {B : ℝ}
    (hB : ∀ z, ‖Φ z‖ ≤ B) (θ γ : X → ℝ) :
    ∃ A : (X → Fin (K + 1) × Fin (K + 1)) → ℂ, (∀ ι, ‖A ι‖ ≤ B) ∧
      ∀ n : ℕ, fejerApprox K G Φ ((n : ℝ) • θ + γ) =
        ∑ ι, A ι * ePhase (n * dotR (freqF ι) θ) := by
  classical
  have hG : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  set A : (X → Fin (K + 1) × Fin (K + 1)) → ℂ := fun ι => ((G : ℂ) ^ Fintype.card X)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card X *
    ∑ c : X → Fin G, Φ (gridPt G c) * ePhase (dotR (freqF ι) (γ - gridPt G c)) with hA
  refine ⟨A, fun ι => ?_, fun n => ?_⟩
  · rw [hA, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow, norm_inv]
    have hK : ‖(K : ℂ) + 1‖ = K + 1 := by
      rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [hK]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have h1 : ‖∑ c : X → Fin G, Φ (gridPt G c) * ePhase (dotR (freqF ι) (γ - gridPt G c))‖ ≤
        B * (G : ℝ) ^ Fintype.card X := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _c : X → Fin G, B := Finset.sum_le_sum fun c _ => by
            rw [norm_mul, norm_ePhase, mul_one]; exact hB _
        _ = B * (G : ℝ) ^ Fintype.card X := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
    have h2 : ((K : ℝ) + 1)⁻¹ ^ Fintype.card X ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      rw [inv_le_one₀ (by positivity)]; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
    calc ((G : ℝ) ^ Fintype.card X)⁻¹ * ((K : ℝ) + 1)⁻¹ ^ Fintype.card X *
          ‖∑ c : X → Fin G, Φ (gridPt G c) * ePhase (dotR (freqF ι) (γ - gridPt G c))‖
        ≤ ((G : ℝ) ^ Fintype.card X)⁻¹ * 1 * (B * (G : ℝ) ^ Fintype.card X) := by gcongr
      _ = B := by field_simp
  · unfold fejerApprox
    simp_rw [fejerD_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [hA]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : dotR (freqF ι) ((n : ℝ) • θ + γ - gridPt G c) =
        dotR (freqF ι) (γ - gridPt G c) + n * dotR (freqF ι) θ := by
      rw [add_sub_assoc, dotR_add, dotR_smul]; ring
    rw [e, ePhase_add]
    ring

/-- Visits of a linear flow to a set are controlled by grid points near the set, when no
nonzero frequency of degree at most `K` is resonant. The constant `Cres K θ` does not depend on
the set, the starting point, `N` or `G`. -/
def Cres (K : ℕ) (θ : X → ℝ) : ℝ :=
  ∑ ι : X → Fin (K + 1) × Fin (K + 1),
    if ePhase (dotR (freqF ι) θ) = 1 then 0 else 2 / ‖ePhase (dotR (freqF ι) θ) - 1‖

open Classical in
theorem visits_le {K G : ℕ} (hKG : K < G) {ρ : ℝ} (hρ : 0 < ρ) (θ : X → ℝ)
    (hres : ∀ ι : X → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 →
      ePhase (dotR (freqF ι) θ) ≠ 1)
    (E : Set (X → ℝ)) (γ : X → ℝ) (N : ℕ) :
    (1 - (Fintype.card X : ℝ) / (4 * (K + 1) * ρ ^ 2)) *
        (((range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ E)).card : ℝ) ≤
      N * ((((univ : Finset (X → Fin G)).filter
        (fun c => ∃ e ∈ E, Near ρ e (gridPt G c))).card : ℝ) / (G : ℝ) ^ Fintype.card X) + Cres K θ := by
  classical
  have hG : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  set S := (univ : Finset (X → Fin G)).filter (fun c => ∃ e ∈ E, Near ρ e (gridPt G c)) with hS
  set τ := (Fintype.card X : ℝ) / (4 * (K + 1) * ρ ^ 2) with hτ
  -- the majorant
  set Mf : (X → ℝ) → ℝ := fun y => ((G : ℝ) ^ Fintype.card X)⁻¹ * ∑ c ∈ S, fejerD K (y - gridPt G c) with hMf
  have hM0 : ∀ y, 0 ≤ Mf y := fun y =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => fejerD_nonneg _ _)
  have hMge : ∀ y ∈ E, 1 - τ ≤ Mf y := by
    intro y hy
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
    rw [hMf]
    simp only
    rw [le_inv_mul_iff₀ (by positivity)]
    have : (G : ℝ) ^ Fintype.card X * τ = (Fintype.card X : ℝ) * (G : ℝ) ^ Fintype.card X / (4 * (K + 1) * ρ ^ 2) := by rw [hτ]; ring
    nlinarith
  -- counting visits
  have hcount : (1 - τ) * (((range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ E)).card : ℝ) ≤
      ∑ n ∈ range N, Mf ((n : ℝ) • θ + γ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with h
    · rw [mul_one]; exact hMge _ h
    · exact hM0 _
  -- the majorant along the flow is a trigonometric sum
  set b : (X → Fin (K + 1) × Fin (K + 1)) → ℂ := fun ι => ((G : ℂ) ^ Fintype.card X)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card X *
    ∑ c ∈ S, ePhase (dotR (freqF ι) (γ - gridPt G c)) with hb
  have hexp : ∀ n : ℕ, (Mf ((n : ℝ) • θ + γ) : ℂ) =
      ∑ ι, b ι * ePhase (n * dotR (freqF ι) θ) := by
    intro n
    rw [hMf]
    push_cast
    simp_rw [fejerD_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [hb]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : dotR (freqF ι) ((n : ℝ) • θ + γ - gridPt G c) =
        dotR (freqF ι) (γ - gridPt G c) + n * dotR (freqF ι) θ := by
      rw [add_sub_assoc, dotR_add, dotR_smul]; ring
    rw [e, ePhase_add]
    ring
  have hweyl := sum_trig_sub_le univ b (fun ι => dotR (freqF ι) θ) N
  have hconst : ∑ ι ∈ univ.filter (fun ι => ePhase (dotR (freqF ι) θ) = 1), b ι =
      ((S.card : ℂ) / (G : ℂ) ^ Fintype.card X) := by
    have hfil : univ.filter (fun ι : X → Fin (K + 1) × Fin (K + 1) =>
        ePhase (dotR (freqF ι) θ) = 1) = univ.filter (fun ι => freqF ι = 0) := by
      ext ι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; by_contra h'; exact hres ι h' h
      · intro h; rw [h, dotR_zero_left, ePhase_zero]
    rw [hfil, Finset.sum_filter]
    have e : ∀ ι : X → Fin (K + 1) × Fin (K + 1), (if freqF ι = 0 then b ι else 0) =
        ((G : ℂ) ^ Fintype.card X)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card X * (S.card : ℂ) * (if freqF ι = 0 then 1 else 0) := by
      intro ι
      split_ifs with h
      · rw [hb]; simp only [h, dotR_zero_left, ePhase_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      · rw [mul_zero]
    simp_rw [e]
    rw [← Finset.mul_sum, card_freqF_zero]
    have hK : ((K : ℂ) + 1) ≠ 0 := by
      rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast K.succ_ne_zero
    have h1 : ((K : ℂ) + 1)⁻¹ ^ Fintype.card X * ((K : ℂ) + 1) ^ Fintype.card X = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hK, one_pow]
    calc ((G : ℂ) ^ Fintype.card X)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card X * (S.card : ℂ) * ((K : ℂ) + 1) ^ Fintype.card X =
        (((K : ℂ) + 1)⁻¹ ^ Fintype.card X * ((K : ℂ) + 1) ^ Fintype.card X) * ((S.card : ℂ) / (G : ℂ) ^ Fintype.card X) := by ring
      _ = _ := by rw [h1, one_mul]
  have herr : ∑ ι ∈ univ.filter (fun ι => ePhase (dotR (freqF ι) θ) ≠ 1),
      2 * ‖b ι‖ / ‖ePhase (dotR (freqF ι) θ) - 1‖ ≤ Cres K θ := by
    have hC : Cres K θ = ∑ ι ∈ univ.filter (fun ι : X → Fin (K + 1) × Fin (K + 1) =>
        ePhase (dotR (freqF ι) θ) ≠ 1), 2 / ‖ePhase (dotR (freqF ι) θ) - 1‖ := by
      unfold Cres
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ι _ => ?_
      by_cases h : ePhase (dotR (freqF ι) θ) = 1 <;> simp [h]
    rw [hC]
    refine Finset.sum_le_sum fun ι hι => ?_
    have hne := (Finset.mem_filter.1 hι).2
    have hbι : ‖b ι‖ ≤ 1 := by
      rw [hb, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow, norm_inv]
      have hK : ‖(K : ℂ) + 1‖ = K + 1 := by
        rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      rw [hK]
      have h1 : ‖∑ c ∈ S, ePhase (dotR (freqF ι) (γ - gridPt G c))‖ ≤ (G : ℝ) ^ Fintype.card X := by
        refine (norm_sum_le _ _).trans ?_
        simp_rw [norm_ePhase]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have : S.card ≤ (univ : Finset (X → Fin G)).card := Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
        exact_mod_cast this
      have h2 : ((K : ℝ) + 1)⁻¹ ^ Fintype.card X ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        rw [inv_le_one₀ (by positivity)]; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
      calc ((G : ℝ) ^ Fintype.card X)⁻¹ * ((K : ℝ) + 1)⁻¹ ^ Fintype.card X *
            ‖∑ c ∈ S, ePhase (dotR (freqF ι) (γ - gridPt G c))‖
          ≤ ((G : ℝ) ^ Fintype.card X)⁻¹ * 1 * (G : ℝ) ^ Fintype.card X := by gcongr
        _ = 1 := by field_simp
    have hpos : 0 < ‖ePhase (dotR (freqF ι) θ) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [div_le_div_iff_of_pos_right hpos]
    linarith
  -- assemble
  have hreal : ∑ n ∈ range N, Mf ((n : ℝ) • θ + γ) ≤
      N * ((S.card : ℝ) / (G : ℝ) ^ Fintype.card X) + Cres K θ := by
    have h1 : ((∑ n ∈ range N, Mf ((n : ℝ) • θ + γ) : ℝ) : ℂ) =
        ∑ n ∈ range N, ∑ ι, b ι * ePhase (n * dotR (freqF ι) θ) := by
      push_cast; exact Finset.sum_congr rfl fun n _ => hexp n
    rw [hconst] at hweyl
    have h2 : ‖((∑ n ∈ range N, Mf ((n : ℝ) • θ + γ) : ℝ) : ℂ) -
        ((N * ((S.card : ℝ) / (G : ℝ) ^ Fintype.card X) : ℝ) : ℂ)‖ ≤ Cres K θ := by
      rw [h1]
      push_cast
      exact hweyl.trans herr
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [(abs_le.1 h2).2]
  linarith [hcount, hreal]

end

end GelfondSarnak.Pisot
