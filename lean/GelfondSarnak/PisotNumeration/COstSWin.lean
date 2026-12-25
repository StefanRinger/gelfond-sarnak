import GelfondSarnak.PisotNumeration.COstSGrid
import GelfondSarnak.PisotNumeration.CSmp4Cell

/-!
# Ostrowski sampling: the bad points of one upper window

Paper, proof of Proposition `c:ostrowski-sampling`: "The total area of squares meeting its
cell boundaries is `O(Q^{−4})`, by \eqref{c:ostrowski-cell} and `q_{h_r}/q_{h_{r−1}} ≪ Q`. …
A Fourier row `0<|k|≤X^{6χ}` has leading coefficient `η=A_0m'^s(k·b_h)` … Since
`N ≤ q_h ≪ X^{s−δ}` and `|k|<q_h`, \eqref{c:ostrowski-dual} gives `|η| ≪ m'^sX^{6χ}/N`,
`(X/m')^s|η| ≫ X^{δ−12χ}`."

* `costs_window_count`: at most `C_A (q_h/q_lo)(L/R + R L^{1−κ})` of the points
  `V(A₀ + x) b`, `x < L`, are `1/R`-near a cell frontier of level `(lo, h)`, when the leading
  coefficients `(k·b)V_s`, `0 < |k| < R/8`, are intermediate;
* `costs_dual_cupRow`: \eqref{c:ostrowski-dual} for `cupRow k b_h`;
* `costs_torus_lift'`: `L_h(αv) ≡ v b_h`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset Polynomial

variable {a : ℕ → ℕ} {A : ℕ}

/-- The constant of the window count. -/
def costsCA (A : ℕ) : ℝ := 8192 * (88 * ((A : ℝ) + 7) + 1)

theorem costsCA_pos (A : ℕ) : 0 < costsCA A := by unfold costsCA; positivity

open Classical in
/-- Paper: c:ostrowski-sampling. The bad points of one upper window. -/
theorem costs_window_count (hb : Bounded a A) {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ (lo h R : ℕ), 1 ≤ lo → lo < h → 16 ≤ R →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ s → ∀ bv : Fin 2 → ℝ,
      (∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ m, |k m| ≤ (R / 8 - 1 : ℕ)) →
        (L : ℝ) ^ (η - s) ≤ |cupRow k bv * V.coeff s| ∧
        |cupRow k bv * V.coeff s| ≤ (L : ℝ) ^ (-η)) →
      (((range L).filter (fun x : ℕ =>
          V.eval ((A₀ + (x : ℤ) : ℤ) : ℝ) • bv ∈ costlNearB a lo h (1 / R))).card : ℝ) ≤
        costsCA A * (q a h / q a lo) * (L / R + R * (L : ℝ) ^ (1 - κ)) := by
  classical
  obtain ⟨κ, L₀, hκ, hsq⟩ := costs_square_count hs hη hη1
  refine ⟨κ, L₀, hκ, fun lo h R hlo hlh hR L hL A₀ V hV bv hlead => ?_⟩
  have hR0 : 0 < R := by omega
  have hRr : (16 : ℝ) ≤ R := by exact_mod_cast hR
  set K : ℕ := R / 8 - 1 with hK
  have hK1 : K + 1 = R / 8 := by omega
  have hKR : 8 * (K + 1) ≤ R := by rw [hK1]; exact Nat.mul_div_le R 8
  have h16 := csmp4_div8_ge hR
  have hK1r : (R : ℝ) / 16 ≤ (K : ℝ) + 1 := by
    have : ((K + 1 : ℕ) : ℝ) = ((R / 8 : ℕ) : ℝ) := by rw [hK1]
    push_cast at this; linarith
  have hK1u : (K : ℝ) + 1 ≤ R / 8 := by
    have : ((K + 1 : ℕ) : ℝ) = ((R / 8 : ℕ) : ℝ) := by rw [hK1]
    have h2 : ((R / 8 : ℕ) : ℝ) ≤ (R : ℝ) / 8 := Nat.cast_div_le
    push_cast at this; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set Ksq : ℝ := (4 / ((K : ℝ) + 1)) ^ 2 * (L + ((K : ℝ) + 1) ^ 2 * (L : ℝ) ^ (1 - κ)) with hKsq
  have hKsq0 : 0 ≤ Ksq := by positivity
  have hcount := costs_nearB_seq_count hb hlo hlh hR0 (δ := 1 / R) (by positivity) hKsq0
    (range L) (fun x : ℕ => V.eval ((A₀ + (x : ℤ) : ℤ) : ℝ) • bv)
    (fun g => hsq R K hR0 hKR L hL A₀ V hV bv hlead g)
  refine hcount.trans ?_
  have hq : 0 ≤ (q a h : ℝ) / q a lo := by
    have := cost_q_pos_real hb h; have := cost_q_pos_real hb lo; positivity
  have hKsq' : Ksq ≤ 4096 * L / (R : ℝ) ^ 2 + 16 * (L : ℝ) ^ (1 - κ) := by
    have hk0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have e1 : (4 / ((K : ℝ) + 1)) ^ 2 ≤ 4096 / (R : ℝ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e2 : (4 / ((K : ℝ) + 1)) ^ 2 * ((K : ℝ) + 1) ^ 2 = 16 := by field_simp; norm_num
    rw [hKsq, mul_add, ← mul_assoc, e2]
    have : (4 / ((K : ℝ) + 1)) ^ 2 * L ≤ 4096 / (R : ℝ) ^ 2 * L :=
      mul_le_mul_of_nonneg_right e1 hL0
    have e4 : 4096 / (R : ℝ) ^ 2 * L = 4096 * L / (R : ℝ) ^ 2 := by ring
    linarith
  have hδ : (1 / (R : ℝ) + 1 / R) = 2 / R := by ring
  rw [hδ]
  have hLk : 0 ≤ (L : ℝ) ^ (1 - κ) := by positivity
  have hRpos : (0 : ℝ) < R := by linarith
  calc (88 * ((A : ℝ) + 7) + 1) * (q a h / q a lo) * (2 / R) * (R : ℝ) ^ 2 * Ksq
      ≤ (88 * ((A : ℝ) + 7) + 1) * (q a h / q a lo) * (2 / R) * (R : ℝ) ^ 2 *
          (4096 * L / (R : ℝ) ^ 2 + 16 * (L : ℝ) ^ (1 - κ)) := by
        gcongr
    _ = (88 * ((A : ℝ) + 7) + 1) * (q a h / q a lo) *
          (8192 * (L / R) + 32 * (R * (L : ℝ) ^ (1 - κ))) := by
        field_simp; ring
    _ ≤ (88 * ((A : ℝ) + 7) + 1) * (q a h / q a lo) *
          (8192 * (L / R + R * (L : ℝ) ^ (1 - κ))) := by
        have : 0 ≤ (R : ℝ) * (L : ℝ) ^ (1 - κ) := by positivity
        gcongr
        linarith
    _ = _ := by unfold costsCA; ring

/-- Paper: c:ostrowski-dual for `cupRow`: for `0 < ‖k‖ < q_h`,
`1/(8(A+1) q_h ‖k‖) ≤ |k·b_h| ≤ 2‖k‖/q_h`. -/
theorem costs_dual_cupRow (hb : Bounded a A) (h : ℕ) (k : Fin 2 → ℤ) (hk : k ≠ 0)
    (hkq : ‖k‖ < q a h) :
    1 / (8 * ((A : ℝ) + 1)) / (q a h * ‖k‖) ≤ |cupRow k (bvec a h)| ∧
      |cupRow k (bvec a h)| ≤ 2 * ‖k‖ / q a h := by
  have hd := (cost_dual hb h k hk hkq).2.1
  have he : cupRow k (bvec a h) = castZ2 k ⬝ᵥ bvec a h := by
    unfold cupRow castZ2 dotProduct; rfl
  refine ⟨he ▸ hd, ?_⟩
  have hbv := cost_norm_bvec_le hb h
  have hcomp : ∀ m, |bvec a h m| ≤ 1 / q a h := fun m =>
    (norm_le_pi_norm (bvec a h) m).trans hbv
  have hq : (0 : ℝ) < q a h := cost_q_pos_real hb h
  unfold cupRow
  rw [Fin.sum_univ_two]
  calc |(k 0 : ℝ) * bvec a h 0 + (k 1 : ℝ) * bvec a h 1|
      ≤ |(k 0 : ℝ)| * |bvec a h 0| + |(k 1 : ℝ)| * |bvec a h 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖k‖ * (1 / q a h) + ‖k‖ * (1 / q a h) :=
        add_le_add (mul_le_mul (cost_abs_le_norm k 0) (hcomp 0) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (cost_abs_le_norm k 1) (hcomp 1) (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖k‖ / q a h := by ring

/-- `L_h(αv) ≡ v b_h (mod ℤ²)` in the form used by `costs_read`. -/
theorem costs_torus_lift' (h : ℕ) (v : ℤ) :
    ∃ n : Fin 2 → ℤ, (alpha a * v) • lvec a h - (v : ℝ) • bvec a h = castZ2 n := by
  obtain ⟨n, hn⟩ := cost_torus_lift (a := a) h v
  refine ⟨-n, ?_⟩
  funext i
  have := congrFun hn i
  simp only [Pi.sub_apply, castZ2, Pi.neg_apply, Int.cast_neg] at this ⊢
  linarith

end GelfondSarnak.PisotNumeration.COst
