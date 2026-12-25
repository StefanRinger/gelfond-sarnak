import GelfondSarnak.PisotNumeration.COstSRead
import GelfondSarnak.PisotNumeration.CSmp4GridCount
import GelfondSarnak.PisotNumeration.CTorEndo
import GelfondSarnak.PisotNumeration.COstBoundary

/-!
# Ostrowski sampling: the original grid-word error of one upper window

Paper, proof of Proposition `c:ostrowski-sampling`: "The total area of squares meeting its
cell boundaries is `O(Q^{−4})`, by \eqref{c:ostrowski-cell} and `q_{h_r}/q_{h_{r−1}} ≪ Q`. The
discrepancy of `P_{h_r}(F_{1j}(y))` is `O(X^{−2χ})` in Type I. … Lemma a:classical-weyl-log,
or the geometric sum in degree one, gives means `O(X^{−100χ})`. Fejér approximation through
`X^{6χ}` gives the claimed rectangular discrepancy."

* `costs_nearB_seq_count`: a finite family of points meets the `δ`-neighbourhood of the cell
  frontiers at most `C (q_h/q_lo)(δ + 1/n) n² K` times when every square of side `1/n`
  contains at most `K` of them (c:ostrowski-cell, thickened boundaries);
* `costs_square_count`: the points `V(A₀+x) b`, `x < L`, of a polynomial `V` whose leading
  coefficients `(k·b)V_s`, `0 < |k| ≤ K`, are intermediate (`csmp4_weyl_mid`) put at most
  `(4/(K+1))² (L + (K+1)² L^{1−κ})` points in each square (`csmp4_fejer_count`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration GelfondSarnak.Pisot Finset Polynomial MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

open Classical in
/-- Paper: c:ostrowski-cell. Points near the cell frontiers, counted by squares. -/
theorem costs_nearB_seq_count (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hlh : lo < h)
    {n : ℕ} (hn : 0 < n) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) {X : Type} (s : Finset X)
    (p : X → Fin 2 → ℝ)
    (hsq : ∀ k : Fin 2 → Fin n,
      ((s.filter (fun x => (fun i => Int.fract (p x i)) ∈ costlCube n k)).card : ℝ) ≤ K) :
    ((s.filter (fun x => p x ∈ costlNearB a lo h δ)).card : ℝ) ≤
      (88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 1 / n) * n ^ 2 * K := by
  set S := costlNearB a lo h δ with hS
  set pf : X → Fin 2 → ℝ := fun x i => Int.fract (p x i) with hpf
  set Bad := univ.filter (fun k : Fin 2 → Fin n => (costlCube n k ∩ S).Nonempty) with hBad
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (s.filter (fun x => p x ∈ S)).card ≤ (s.filter (fun x => pf x ∈ S)).card := by
    refine card_le_card fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨hx1, ?_⟩
    have := costl_nearB_periodic hx2 (fun i => ⌊p x i⌋)
    convert this using 1
    funext i; simp only [hpf, castZ2, Pi.sub_apply]; rfl
  have h2 := costl_count_cubes s hn pf (fun x => costl_fract_mem_unit _) S
  have hvol := costl_card_bad_cubes (ι := Fin 2) hn S
  have hvol2 : volume {y : Fin 2 → ℝ | y ∈ costlUnit ∧ ∃ z ∈ S, ∀ i, |y i - z i| < 1 / n} ≤
      ENNReal.ofReal ((88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 1 / n)) := by
    refine le_trans (measure_mono ?_) (cost_cell_boundary hb hlo hlh (by positivity))
    rintro y ⟨hy, z, hz, hyz⟩
    exact ⟨fun i => hy i (Set.mem_univ i), costl_nearB_mono hz hyz⟩
  have hBadR : (Bad.card : ℝ) * (1 / n) ^ 2 ≤
      (88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 1 / n) := by
    have := hvol.trans hvol2
    rw [Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have := cost_q_pos_real hb h; have := cost_q_pos_real hb lo; positivity)).1 this
  have hBad2 : (Bad.card : ℝ) ≤ (88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 1 / n) * n ^ 2 := by
    have e : (Bad.card : ℝ) = (Bad.card : ℝ) * (1 / n) ^ 2 * (n : ℝ) ^ 2 := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hBadR (by positivity)
  have hsum : ((s.filter (fun x => p x ∈ S)).card : ℝ) ≤ Bad.card * K := by
    have h12 : ((s.filter (fun x => p x ∈ S)).card : ℝ) ≤
        ∑ k ∈ Bad, ((s.filter (fun x => pf x ∈ costlCube n k)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    refine h12.trans ((sum_le_sum fun k _ => hsq k).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul]
  calc ((s.filter (fun x => p x ∈ S)).card : ℝ) ≤ Bad.card * K := hsum
    _ ≤ ((88 * (A + 7) + 1) * (q a h / q a lo) * (δ + 1 / n) * n ^ 2) * K :=
        mul_le_mul_of_nonneg_right hBad2 hK
    _ = _ := by ring

/-- `π(fract p) = π(p)`. -/
theorem costs_ctorProj_fract (p : Fin 2 → ℝ) :
    ctorProj (fun i => Int.fract (p i)) = ctorProj p := by
  have : (fun i => Int.fract (p i)) = p + fun i => (((-⌊p i⌋ : ℤ)) : ℝ) := by
    funext i
    simp only [Pi.add_apply, Int.cast_neg]
    rw [Int.fract]; ring
  rw [this, ctorProj_add_intVec]

open Classical in
/-- Paper: c:ostrowski-sampling. Square counts of `V(A₀ + x) b` from Weyl means. -/
theorem costs_square_count {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ (R K : ℕ), 0 < R → 8 * (K + 1) ≤ R →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ s → ∀ bv : Fin 2 → ℝ,
      (∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ m, |k m| ≤ K) →
        (L : ℝ) ^ (η - s) ≤ |cupRow k bv * V.coeff s| ∧
        |cupRow k bv * V.coeff s| ≤ (L : ℝ) ^ (-η)) →
      ∀ g : Fin 2 → Fin R,
      (((range L).filter (fun x : ℕ => (fun i => Int.fract
          ((V.eval ((A₀ + (x : ℤ) : ℤ) : ℝ) • bv) i)) ∈ costlCube R g)).card : ℝ) ≤
        (4 / ((K : ℝ) + 1)) ^ 2 * (L + ((K : ℝ) + 1) ^ 2 * (L : ℝ) ^ (1 - κ)) := by
  classical
  obtain ⟨κ, L₀, hκ, hW⟩ := csmp4_weyl_mid hs hη hη1
  refine ⟨κ, max L₀ 1, hκ, fun R K hR hK L hL A₀ V hV bv hlead g => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hfej := csmp4_fejer_count hR hK {g} L
    (fun x : ℕ => V.eval ((A₀ + (x : ℤ) : ℤ) : ℝ) • bv)
    (E := (L : ℝ) ^ (1 - κ)) (Real.rpow_nonneg hL0.le _) ?_
  · rw [Finset.card_singleton, Nat.cast_one, mul_one] at hfej
    refine le_trans (Nat.cast_le.mpr (card_le_card fun x hx => ?_)) hfej
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, g, Finset.mem_singleton_self _, ?_⟩
    rw [← costs_ctorProj_fract]
    exact ⟨_, fun i => by
      have := hx.2 i (Set.mem_univ i)
      exact ⟨this.1, by simpa [add_div] using this.2⟩, rfl⟩
  intro k hk hkK
  set γ : ℝ := cupRow k bv with hγ
  set φ : ℝ[X] := C γ * V with hφ
  have hφdeg : φ.natDegree ≤ s := (natDegree_C_mul_le γ V).trans hV
  have hφc : φ.coeff s = γ * V.coeff s := by rw [hφ, coeff_C_mul]
  obtain ⟨hlo, hhi⟩ := hlead k hk hkK
  have hlo' : (L : ℝ) ^ (η - s) ≤ |φ.coeff s| := by rw [hφc]; exact hlo
  have hhi' : |φ.coeff s| ≤ (L : ℝ) ^ (-η) := by rw [hφc]; exact hhi
  have hmean := hW L (le_trans (le_max_left _ _) hL) A₀ φ hφdeg hlo' hhi'
  have hsum : ∑ n ∈ range L, ePhase (dotR k (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) • bv)) =
      (L : ℂ) * intervalMean A₀ L (fun y => GelfondSarnak.e (φ.eval (y : ℝ))) := by
    unfold intervalMean intervalSum
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL0.ne'), one_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [csmp4_ePhase_eq_e]
    show _ = GelfondSarnak.e (eval _ (C γ * V))
    rw [eval_mul, eval_C, hγ]
    congr 1
    simp only [dotR, cupRow, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hsum, norm_mul, Complex.norm_natCast]
  calc (L : ℝ) * ‖intervalMean A₀ L (fun y => GelfondSarnak.e (φ.eval (y : ℝ)))‖ ≤
        L * (L : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_left hmean hL0.le
    _ = (L : ℝ) ^ (1 - κ) := by
        rw [Real.rpow_sub hL0, Real.rpow_one, Real.rpow_neg hL0.le]; field_simp

end GelfondSarnak.PisotNumeration.COst
