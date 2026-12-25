import GelfondSarnak.PisotNumeration.COstSGtAct

/-!
# Block sampling: the grid reading of a whole window word

Paper, proof of Proposition `c:ostrowski-sampling`: "For `H<r≤J_0` replace the original word
on `[h_{r−1},h_r)` by a selected word in its square of denominator `⌈Q^5⌉`", used in Section
`cllt:block-transfer`: "The replacement by square-grid words at heights `H<r≤J_0` is made before
translation. [...] This is a word error, hence controls every internal score and endpoint
indicator."

`PisotNumeration.COst.costs_read` reads only the digit sum of the window; here the whole word is read.

* `bsampDigW a lo hi v`: the integer word `(d_{lo}(v), …, d_{hi−1}(v))` (Ostrowski digits);
* `bsampReadWord a lo h R hR p`: the word of the cell containing the centre of the grid square of
  denominator `R` of `p`; functions of it are grid functions (`bsamp_read_grid`);
* `bsamp_read`: copy of `PisotNumeration.COst.costs_read` for the word: if `L_h x ≡ p (mod ℤ²)` and `p`
  is not `1/R`-near a cell frontier, the reading is the circle word of `x` on `[lo, h)`;
* `bsamp_upper_read`: copy of `PisotNumeration.COst.costs_upper_read`: the reading at `v b_h` is the
  integer word of `v`;
* `bsamp_lower_word`: the lower window of `α v` is the integer word of `v`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- The integer word `(d_{lo}(v), …, d_{hi−1}(v))` of Ostrowski digits. -/
def bsampDigW (a : ℕ → ℕ) (lo hi v : ℕ) : List ℕ :=
  (List.range (hi - lo)).map fun j => digit a (lo + j) v

/-- The word of the window `[lo, h)` read at the grid square of denominator `R` of `p`. -/
def bsampReadWord (a : ℕ → ℕ) (lo h R : ℕ) (hR : 0 < R) (p : Fin 2 → ℝ) : List ℕ :=
  bsampDigW a lo h (costsReadW a lo h (costsCenter R (csmp4GridIdx R hR p)))

/-- Functions of the reading are grid functions. -/
theorem bsamp_read_grid (lo h R : ℕ) (hR : 0 < R) (G : List ℕ → ℂ) :
    CUpGridFunction 2 R (fun p => G (bsampReadWord a lo h R hR p)) :=
  csmp4_gridFun R hR (fun g => bsampDigW a lo h (costsReadW a lo h (costsCenter R g))) G

/-- Paper: c:ostrowski-cell (reading of the word). Copy of `PisotNumeration.COst.costs_read` for the
whole word: if `L_h x ≡ p (mod ℤ²)` and `p` is not `1/R`-near a cell frontier, the reading at
the grid square of `p` is the circle word of `x` on `[lo, h)`. -/
theorem bsamp_read (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h) {R : ℕ}
    (hR : 0 < R) (x : ℝ) (p : Fin 2 → ℝ) (n : Fin 2 → ℤ) (hp : x • lvec a h - p = castZ2 n)
    (hnear : p ∉ costlNearB a lo h (1 / R)) :
    costlWord a lo h x = bsampReadWord a lo h R hR p := by
  classical
  have htil := cost_det_cell_tiling a A hb lo h hlo hloh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨M, ⟨hM, np, hnp⟩, -⟩ := htil.1 p
  set c := costsCenter R (csmp4GridIdx R hR p) with hc
  obtain ⟨n₃, hn₃⟩ := costs_center_near R hR p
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
  have hx : x • lvec a h - castZ2 (n + np) ∈ torusCell a lo h M := by
    have : x • lvec a h - castZ2 (n + np) = y₁ := by
      rw [hy₁, costl_castZ2_add, ← hp]; abel
    rw [this]; exact hnp
  have hdig := (htil.2 x M hM).1 ⟨_, hx⟩
  unfold bsampReadWord bsampDigW
  rw [← hc, hread]
  unfold costlWord
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  exact hdig (lo + j) (by omega) (by omega)

/-- Paper: c:ostrowski-sampling. Copy of `PisotNumeration.COst.costs_upper_read` for the word: the grid
reading of a used upper window at `v b_{h}` is the integer word of `v`. -/
theorem bsamp_upper_read (hb : Bounded a A) {lo hi R : ℕ} (hR : 0 < R) (hlo : 1 ≤ lo)
    (hloh : lo < hi) (v : ℕ)
    (hnear : (v : ℝ) • bvec a hi ∉ costlNearB a lo hi (1 / R)) :
    bsampReadWord a lo hi R hR (fun m => (v : ℝ) * bvec a hi m) = bsampDigW a lo hi v := by
  obtain ⟨n, hn⟩ := costs_torus_lift' (a := a) hi (v : ℤ)
  have hp : (fun m => (v : ℝ) * bvec a hi m) = (v : ℝ) • bvec a hi := by
    funext m; simp [Pi.smul_apply, smul_eq_mul]
  rw [hp]
  have hn' : (alpha a * (v : ℝ)) • lvec a hi - (v : ℝ) • bvec a hi = castZ2 n := by
    simpa using hn
  rw [← bsamp_read hb hlo hloh hR _ _ n hn' hnear]
  unfold costlWord bsampDigW
  exact List.map_congr_left fun l _ => cost_circDigit_alpha hb v (lo + l)

/-- The lower window `[lo, hi)` of the circle point `α v` is the integer word of `v`. -/
theorem bsamp_lower_word (hb : Bounded a A) (lo hi v : ℕ) :
    costlWord a lo hi (alpha a * v) = bsampDigW a lo hi v := by
  unfold costlWord bsampDigW
  exact List.map_congr_left fun l _ => cost_circDigit_alpha hb v (lo + l)

end GelfondSarnak.LocalLaws
