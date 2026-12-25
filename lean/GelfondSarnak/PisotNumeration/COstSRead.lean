import GelfondSarnak.PisotNumeration.COstSDigits

/-!
# Ostrowski sampling: the grid reading of an upper window

Paper, proof of Proposition `c:ostrowski-sampling`: "For `H<r≤J_0` replace the original word
on `[h_{r−1},h_r)` by a selected word in its square of denominator `⌈Q^5⌉`."

* `costsReadW`: the word of the torus cell (c:ostrowski-cell) containing a point of `ℝ²`;
* `costsReadSum lo h R p`: the word sum of the cell containing the centre of the grid square of
  denominator `R` of `p` (a grid function of `p`, `costs_read_grid`);
* `costs_read`: if `L_h x ≡ p (mod ℤ²)` and `p` is not `1/R`-near a cell frontier, the reading is
  the word sum of the circle digits of `x` on `[lo, h)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- The centre of the grid square `g` of denominator `R`. -/
def costsCenter (R : ℕ) (g : Fin 2 → Fin R) : Fin 2 → ℝ := fun m => (((g m : ℕ) : ℝ) + 1 / 2) / R

open Classical in
/-- The word of the cell containing `c`. -/
def costsReadW (a : ℕ → ℕ) (lo h : ℕ) (c : Fin 2 → ℝ) : ℕ :=
  if hc : ∃ M, M ∈ topWords a lo h ∧ ∃ n, c - castZ2 n ∈ torusCell a lo h M then
    Classical.choose hc else 0

/-- The reading of the window `[lo, h)` at the grid square of `p`. -/
def costsReadSum (a : ℕ → ℕ) (lo h R : ℕ) (hR : 0 < R) (p : Fin 2 → ℝ) : ℕ :=
  ∑ i ∈ Ico lo h, digit a i (costsReadW a lo h (costsCenter R (csmp4GridIdx R hR p)))

/-- Functions of the reading are grid functions. -/
theorem costs_read_grid (lo h R : ℕ) (hR : 0 < R) (G : ℕ → ℂ) :
    CUpGridFunction 2 R (fun p => G (costsReadSum a lo h R hR p)) :=
  csmp4_gridFun R hR (fun g => ∑ i ∈ Ico lo h, digit a i (costsReadW a lo h (costsCenter R g))) G

/-- The word of the cell containing `c` is the unique such word. -/
theorem costs_readW_eq (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    {c : Fin 2 → ℝ} {M : ℕ} (hM : M ∈ topWords a lo h) {n : Fin 2 → ℤ}
    (hc : c - castZ2 n ∈ torusCell a lo h M) : costsReadW a lo h c = M := by
  classical
  have htil := cost_det_cell_tiling a A hb lo h hlo hloh
  have hex : ∃ M, M ∈ topWords a lo h ∧ ∃ n, c - castZ2 n ∈ torusCell a lo h M :=
    ⟨M, hM, n, hc⟩
  unfold costsReadW
  rw [dif_pos hex]
  exact (htil.1 c).unique (Classical.choose_spec hex) ⟨hM, n, hc⟩

/-- The point `p` lies within `1/(2R)` of the centre of its grid square, up to `ℤ²`. -/
theorem costs_center_near (R : ℕ) (hR : 0 < R) (p : Fin 2 → ℝ) :
    ∃ n : Fin 2 → ℤ, ∀ m, |p m - n m - costsCenter R (csmp4GridIdx R hR p) m| ≤ 1 / (2 * R) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  refine ⟨fun m => ⌊(R : ℝ) * p m⌋ / (R : ℤ), fun m => ?_⟩
  show |p m - ((⌊(R : ℝ) * p m⌋ / (R : ℤ) : ℤ) : ℝ) - _| ≤ _
  set z := ⌊(R : ℝ) * p m⌋ with hz
  have hdiv := Int.mul_ediv_add_emod z (R : ℤ)
  have h1 := Int.emod_nonneg z (by exact_mod_cast hR.ne' : (R : ℤ) ≠ 0)
  have hfl1 : (z : ℝ) ≤ (R : ℝ) * p m := Int.floor_le _
  have hfl2 : (R : ℝ) * p m < z + 1 := Int.lt_floor_add_one _
  have hg : (((csmp4GridIdx R hR p m : Fin R) : ℕ) : ℝ) = ((z % (R : ℤ) : ℤ) : ℝ) := by
    simp only [csmp4GridIdx]
    rw [show (((z % (R : ℤ)).toNat : ℕ) : ℝ) = (((z % (R : ℤ)).toNat : ℤ) : ℝ) by norm_cast,
      Int.toNat_of_nonneg h1]
  have hzr : (z : ℝ) = ((z % (R : ℤ) : ℤ) : ℝ) + (R : ℝ) * ((z / (R : ℤ) : ℤ) : ℝ) := by
    have := congrArg (fun t : ℤ => (t : ℝ)) hdiv
    push_cast at this ⊢
    linarith
  unfold costsCenter
  rw [hg]
  have key : p m - ((z / (R : ℤ) : ℤ) : ℝ) - (((z % (R : ℤ) : ℤ) : ℝ) + 1 / 2) / R =
      ((R : ℝ) * p m - z - 1 / 2) / R := by
    field_simp
    rw [hzr]; ring
  rw [key, abs_div, abs_of_pos hR0, div_le_div_iff₀ hR0 (by positivity)]
  have habs : |(R : ℝ) * p m - z - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

/-- Paper: c:ostrowski-cell (reading). If `L_h x ≡ p (mod ℤ²)` and `p` is not `1/R`-near a
cell frontier, the reading at the grid square of `p` is the word sum of `x` on `[lo, h)`. -/
theorem costs_read (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h) {R : ℕ}
    (hR : 0 < R) (x : ℝ) (p : Fin 2 → ℝ) (n : Fin 2 → ℤ) (hp : x • lvec a h - p = castZ2 n)
    (hnear : p ∉ costlNearB a lo h (1 / R)) :
    (costlWord a lo h x).sum = costsReadSum a lo h R hR p := by
  classical
  have htil := cost_det_cell_tiling a A hb lo h hlo hloh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨M, ⟨hM, np, hnp⟩, -⟩ := htil.1 p
  set c := costsCenter R (csmp4GridIdx R hR p) with hc
  obtain ⟨n₃, hn₃⟩ := costs_center_near R hR p
  -- the centre, shifted, lies in the cell of `p`
  set y₁ := p - castZ2 np with hy₁
  set η : Fin 2 → ℝ := (c - castZ2 (np - n₃)) - y₁ with hη
  have hηn : ‖η‖ < 1 / R := by
    have hpos : (0 : ℝ) < 1 / R := by positivity
    refine (pi_norm_lt_iff hpos).2 fun m => ?_
    rw [Real.norm_eq_abs]
    have : η m = -(p m - n₃ m - c m) := by
      simp only [hη, hy₁, castZ2, Pi.sub_apply, Int.cast_sub]; ring
    rw [this, abs_neg]
    have h2 : 1 / (2 * (R : ℝ)) < 1 / R := by
      rw [div_lt_div_iff₀ (by positivity) hR0]; linarith
    exact lt_of_le_of_lt (hn₃ m) h2
  have hin : c - castZ2 (np - n₃) ∈ torusCell a lo h M := by
    by_contra hout
    have hout' : y₁ + η ∉ torusCell a lo h M := by
      rw [hη, add_sub_cancel]; exact hout
    obtain ⟨z, hzf, hz⟩ := costl_frontier_near hnp hout'
    apply hnear
    refine ⟨M, hM, np, Metric.mem_thickening_iff.2 ⟨z, hzf, ?_⟩⟩
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt hz hηn
  have hread : costsReadW a lo h c = M := costs_readW_eq hb hlo hloh hM hin
  -- the digits of `x`
  have hx : x • lvec a h - castZ2 (n + np) ∈ torusCell a lo h M := by
    have : x • lvec a h - castZ2 (n + np) = y₁ := by
      rw [hy₁, costl_castZ2_add, ← hp]; abel
    rw [this]; exact hnp
  have hdig := (htil.2 x M hM).1 ⟨_, hx⟩
  unfold costsReadSum
  rw [← hc, hread, costs_word_sum]
  exact sum_congr rfl fun i hi => by
    rw [mem_Ico] at hi
    exact hdig i hi.1 hi.2

end GelfondSarnak.PisotNumeration.COst
